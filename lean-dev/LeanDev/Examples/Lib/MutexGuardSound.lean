import LeanDev.Examples.Lib.MutexGuardSpecs

/-!
# `Mutex<T>` & `MutexGuard<'a, T>` External Soundness Proofs (`Examples/Lib/MutexGuardSound.lean`)

Extracted Section 4 soundness proofs (`MutexExterns`) for all 6 `Mutex<T>` / `MutexGuard<'a, T>`
externals (`mutex3New_externFnBodySound`, `mutex3IntoInner_externFnBodySound`,
`mutex3Lock_externFnBodySound`, `guardDrop_externFnBodySound`,
`guardDerefMut_externFnBodySoundNested`, `guardDeref_externFnBodySound`), plus the shared
6-extern table `mgExternFuns`, `mgExternFuns_wf`, `mgExternFnEnv`, and `mgExternFuns_sound`.
-/

namespace LeanDev.LLBC.MutexGuardLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib hiding toLLBCTy_toSymbolicTy
open LeanDev.Examples.Lib.GhostKit
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 4: `ExternFnBodySound` for All 6 `Mutex<T>` / `MutexGuard<'a, T>` Externs -/

section MutexExterns

private theorem singletonGuardMap_get_empty (k : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.get? (M := NatMapF)
      (_root_.Iris.Std.PartialMap.empty : NatMapF Unit) k = none := by
  rw [show (_root_.Iris.Std.PartialMap.empty : NatMapF Unit) = ∅ from rfl,
    _root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF)]

private theorem singletonGuardMap_get_some {mgid k : _root_.Iris.GName} {v : Unit}
    (h : _root_.Iris.Std.PartialMap.get? (M := NatMapF) (singletonGuardMap mgid) k = some v) :
    k = mgid := by
  dsimp only [singletonGuardMap] at h
  by_cases hk : k = mgid
  · exact hk
  · rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) (Ne.symm hk)] at h
    rw [singletonGuardMap_get_empty] at h
    cases h

private theorem pcellN_cid_sub_diff_libSyncN (cid : LLBC.CellId) (tag id : Nat) {E : CoPset}
    (hsub : (↑LLBC.Iris.syncN : CoPset) ⊆ E) :
    (↑(LLBC.Iris.pcellN .@ cid) : CoPset) ⊆ E \ ↑((LLBC.Iris.libSyncN .@ tag) .@ id) := by
  intro x hx
  refine _root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨hsub x (LLBC.Iris.pcellN_cid_sub_syncN cid x hx), ?_⟩
  intro hbad
  have h1 : x ∈ (↑LLBC.Iris.pcellN : CoPset) := _root_.nclose_subseteq _ _ x hx
  have h2 : x ∈ (↑LLBC.Iris.libSyncN : CoPset) :=
    _root_.nclose_subseteq _ _ x (_root_.nclose_subseteq _ _ x hbad)
  exact LLBC.Iris.pcellN_disj_libSyncN x ⟨h1, h2⟩

mutual
  def llbcTyListHasNoRegions : LLBC.TyList → Bool
    | .nil => Bool.true
    | .cons hd tl => llbcTyHasNoRegions hd && llbcTyListHasNoRegions tl

  def llbcAdtHasNoRegions : LLBC.AdtSpec → Bool
    | .mk _ args _ _ _ rs _ => rs.isEmpty && llbcTyListHasNoRegions args

  def llbcTyHasNoRegions : LLBC.Ty → Bool
    | .bool | .int | .unit => Bool.true
    | .pair τ₀ τ₁ | .sum τ₀ τ₁ => llbcTyHasNoRegions τ₀ && llbcTyHasNoRegions τ₁
    | .ref _ _ | .refMut _ _ => Bool.false
    | .rawPtr τ | .unsafeCell τ => llbcTyHasNoRegions τ
    | .adt s => llbcAdtHasNoRegions s
end

private theorem eq_of_eqUpToRegions_of_hasNoRegions :
    ∀ τ₁ : LLBC.Ty, llbcTyHasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ := by
  exact @LLBC.Ty.rec
    (motive_1 := fun τs₁ => llbcTyListHasNoRegions τs₁ = Bool.true →
      ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
    (motive_2 := fun s₁ => llbcAdtHasNoRegions s₁ = Bool.true →
      ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
    (motive_3 := fun τ₁ => llbcTyHasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ihhd ihtl hnr _ h => by
      cases h with | cons hhd htl =>
      simp only [llbcTyListHasNoRegions, Bool.and_eq_true] at hnr
      rw [ihhd hnr.1 _ hhd, ihtl hnr.2 _ htl])
    (fun n args sz m f rs bms iha hnr _ h => by
      cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [llbcAdtHasNoRegions, Bool.and_eq_true, List.isEmpty_iff] at hnr
      rcases hnr with ⟨rfl, ha⟩
      have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hrs₂
      rw [iha ha _ hargs])
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ hnr _ h => by
      cases h with | pair h₀ h₁ =>
      simp only [llbcTyHasNoRegions, Bool.and_eq_true] at hnr
      rw [ih₀ hnr.1 _ h₀, ih₁ hnr.2 _ h₁])
    (fun _ _ ih₀ ih₁ hnr _ h => by
      cases h with | sum h₀ h₁ =>
      simp only [llbcTyHasNoRegions, Bool.and_eq_true] at hnr
      rw [ih₀ hnr.1 _ h₀, ih₁ hnr.2 _ h₁])
    (fun _ _ _ hnr _ _ => by simp [llbcTyHasNoRegions] at hnr)
    (fun _ _ _ hnr _ _ => by simp [llbcTyHasNoRegions] at hnr)
    (fun _ ih hnr _ h => by
      cases h with | rawPtr h₀ =>
      simp only [llbcTyHasNoRegions] at hnr
      rw [ih hnr _ h₀])
    (fun _ ih hnr _ h => by
      cases h with | unsafeCell h₀ =>
      simp only [llbcTyHasNoRegions] at hnr
      rw [ih hnr _ h₀])
    (fun _ ih hnr _ h => by
      cases h with | adt ha =>
      simp only [llbcTyHasNoRegions] at hnr
      rw [ih hnr _ ha])

private theorem mutexGuardSpec_eq_of_eqUpToRegions {ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {s_llbc : LLBC.AdtSpec}
    (heq : LLBC.AdtSpec.EqUpToRegions s_llbc (mutexGuardSpec ρ τ)) :
    ∃ ρ' : LLBC.RegionVar, s_llbc = mutexGuardSpec ρ' τ := by
  cases heq with
  | @mk nm args₁ args₂ sz m fl rs₁ rs₂ bms hlen hargs =>
    cases hargs with
    | @cons τ₀ _ τs₀ _ hτ₀ hnil =>
      cases hnil
      rcases rs₁ with _ | ⟨ρ', _ | _⟩ <;> simp at hlen
      have hτ_eq : τ₀ = τ := (eq_of_eqUpToRegions_of_hasNoRegions τ ht_nr τ₀ hτ₀.symm).symm
      subst hτ_eq
      exact ⟨ρ', rfl⟩

/-! ### `mutex_new` & `mutex_into_inner` Soundness -/

theorem mutex3New_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hsend : τ.isSend = Bool.true)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (mutex3NewExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (mutex3NewExternOf τ name) := by
  intro _ hm
  refine UnsafeAutomation.externFnBodySound_unary_plain' (ef := mutex3NewExternOf τ name)
    (fLean := mutex3NewFnOf τ name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ _ _
    hplain_in calleeEnv b_x localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  dsimp only [mutex3NewExternOf, ExternFun.ofFnLean, mutexNewPLDeclOf] at hlen_lb
  rcases localBlocks' with _ | _ <;> simp at hlen_lb
  have h_x : calleeEnv "x" = some b_x := by rw [henv]; rfl
  have h_ret : calleeEnv "ret" = some retBlock := by rw [henv]; rfl
  have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_arg_llbc (toDataVal (toSymbolicTy τ) x) := by
    simpa [toLLBCTy_toSymbolicTy] using (OwnPlainValTy.to_llbc.mp hplain_in)
  iintro #Hprog #Hall Hown_in Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl _
  iclear Hprog Hall
  have hconcr_len :
      LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
        ⌜vs_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in := by
    unfold LLBC.Iris.ownVal
    iintro ⟨Hconcr, Hno⟩
    icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
    have hvsz : v_arg_llbc.sizeof = τ.sizeof := by
      have h1 := hplain_in.sizeof_eq; rwa [toSymbolicTy_sizeof_eq] at h1
    isplitl []; · ipureintro; rw [hlen, hvsz]
    · iframe Hconcr Hno
  icases hconcr_len $$ Hown_in with ⟨%hlen_vs, Hown_in⟩
  ihave Hown_eval : (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_arg_llbc vs_in $$ [Hown_in]
  · iapply (LLBC.Iris.evalTySem_own_iff_ownVal (γt := γt) (vs := vs_in) hplain_llbc).mpr $$ Hown_in
  irevert Hbx_sz; rw [hlen_vs]; iintro Hbx_sz
  iapply LLBC.Iris.fupd_lwp
  imod (LLBC.Iris.pcell_alloc (GF := GF) [.lit (.int 0)]) with ⟨%cid_lk, Hauth_lk, Hfrag_lk, Hpark_lk⟩
  imod (_root_.Iris.ghost_map_alloc_empty (K := _root_.Iris.GName)
      (V := Unit) (H := NatMapF)) with ⟨%γ_rd, Hmap⟩
  imod (mutexPark_alloc (GF := GF)) with ⟨%γ_pk, Hpk⟩
  imod (mutex3Model_alloc (GF := GF) γ_rd (toDataVal (toSymbolicTy τ) x, 0)) with
    ⟨%mid, #HrdReg, Hm1, Hm2, Hlf1, Hlf2⟩
  irevert Hwp
  erw [cast_eq]
  dsimp only [mutex3NewFnOf]
  have hret_eq : Nat =
      LLBCSharp.EraseReturn (E := SpecE) (mutexNewSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, mutexNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, mutexSpec]
  erw [wpWithFail_cast_ret _ hret_eq]
  dsimp only [mutex3NewCore]
  iintro Hwp
  imod (wpWith_mutex3_unpack hm'
      (SpecCall.mk "mutex3" "new" [toDataVal (toSymbolicTy τ) x] (some (1, .bot τ))
        (.data (.adt "Mutex" .nat)))
      rfl (by simp)
      { Idx := DataVal,
        Pre := fun hv => iprop(⌜hv = toDataVal (toSymbolicTy τ) x ∧
          DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝),
        Post := fun hv res => iprop(∃ mid' : _root_.Iris.GName,
          ⌜res = mid'⌝ ∗ mutex3Model mid' (1 : _root_.Iris.Qp).half (hv, 0) ∗
          mutex3LockFlag mid' (1 : _root_.Iris.Qp).half false) }
      (by simp [mutex3LifeMagicSpec]))
      $$ Hwp with ⟨%hv_idx, ⟨%hhv_eq, _⟩, Hpost⟩
  subst hhv_eq
  ispecialize Hpost $$ %mid [Hm2 Hlf2]
  · iexists mid; isplitl []; · ipureintro; rfl
    · iframe Hm2 Hlf2
  imod Hpost with HΨ
  imodintro
  irevert Hret_sz Hret_sl
  dsimp only [mutex3NewExternOf, ExternFun.ofFnLean, mutexNewPLDeclOf]
  iintro Hret_sz Hret_sl
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_mutex3_new_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs_x := vs_in)
    (Φ := funSpecPost γt E i) τ.sizeof_pos hlen_vs h_x h_ret) $$ Hret_sz Hret_sl [Hbx_sz Hbx_sl]
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, hlen_vs]; iframe Hbx_sz Hbx_sl
  iintro !>
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  let ownAux : LLBC.ModelVal := .prod (.nat cid_lk) (.prod (.nat γ_rd) (.nat γ_pk))
  let v_ret_llbc : LLBC.Val := .adt (mutexSpec τ) (.nat mid) ownAux (.lit (.int 0) :: vs_in)
  have hplain_ret : OwnPlainValTy (.adt (mutexSpec τ)) v_ret_llbc (.adt "Mutex" (.nat mid)) := by
    refine OwnPlainValTy.adt (s := mutexSpec τ) (mv := .nat mid) (ownAux := ownAux)
      (vs := .lit (.int 0) :: vs_in) (.nat mid) ?_
    simp [mutexSpec_sizeof, hlen_vs]; omega
  have htm_ret : TyMatchesLLBC i.fd.retTy v_ret_llbc (.adt "Mutex" (.nat mid)) := by
    rw [hi_fd]
    refine .plain ?_ hplain_ret
    simp only [mutex3NewExternOf, ExternFun.ofFnLean, mutexNewSigOf, LLBC.FunSig.toSymbolicStub,
      toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
      mutexSpec, Bool.or_false, List.isEmpty_nil]
    rw [← LLBCSharp.toSymbolicTy_hasBorrows]; exact hnb
  have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [hi_fd, mutexNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, mutexSpec, hm_any, hnb_mut]
  have hlen_vs_ret : (.lit (.int 0) :: vs_in : PL.PLVal).length = i.fd.retTy.sizeof := by
    simp [hi_fd, mutexNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.sizeof, mutexSpec_sizeof, hlen_vs]; omega
  have hlen_v_ret : v_ret_llbc.sizeof = i.fd.retTy.sizeof := by
    rw [hi_fd]
    simp [v_ret_llbc, LLBC.Val.sizeof, mutexNewSigOf, LLBC.FunSig.toSymbolicStub,
      toSymbolicTy, LLBCSharp.Ty.sizeof, mutexSpec_sizeof]
  iapply (UnsafeAutomation.extern_post_plain v_ret_llbc (.adt "Mutex" (.nat mid)) hno_mut_sig hlen_vs_ret
    htm_ret.isLLBC htm_ret.hasOuterLoan_false hlen_v_ret htm_ret
    (by simp [hi_fd, mutexNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, llbcShrLeaves]))
      $$ [Hown_eval Hauth_lk Hfrag_lk Hpark_lk Hmap Hm1 Hlf1 Hpk] [HΨ] []
  · unfold LLBC.Iris.ownVal
    isplitl []
    · unfold LLBC.Iris.HasValConcretizes
      ipureintro
      refine ⟨rfl, ?_⟩
      simp [mutexSpec_sizeof, hlen_vs]; omega
    · unfold LLBC.Iris.ownValCellsNoAddr
      erw [hadt.1 τ]
      isplitl []
      · ipureintro; simp [mutexSpec_sizeof, hlen_vs]; omega
      dsimp only [mutex3SemAdtEntry, mutex3AdtOwn]
      ileft
      iexists mid, γ_rd, γ_pk, cid_lk, v_arg_llbc, (toDataVal (toSymbolicTy τ) x), γt, vs_in
      isplitl []
      · ipureintro
        refine ⟨rfl, rfl, rfl, hlen_vs, hplain_llbc, hsend,
          LLBC.Iris.evalTySem_send hsend, fun hs => LLBC.Iris.evalTySem_sync hs⟩
      iframe HrdReg Hauth_lk
      isplitl [Hpark_lk]; · iexists 1; iexact Hpark_lk
      iframe Hfrag_lk Hown_eval Hm1 Hlf1 Hmap Hpk
  · imodintro
    have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (mutexNewSigOf τ name).toSymbolicStub rfl mid
    dsimp only [mutexNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal,
      LLBC.toModelVal, LLBC.AdtSpec.model] at hwrap
    rw [show (mutexSpec τ).name = "Mutex" from rfl] at hwrap
    irevert HΨ
    erw [hwrap]; iintro $
  · rw [hi_fd]
    dsimp only [mutex3NewExternOf, ExternFun.ofFnLean]
    have hreg_nil : (mutexNewSigOf τ name).toSymbolicStub.regions = [] := rfl
    rw [hreg_nil, List.zip_nil_left]
    iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

theorem mutex3IntoInner_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (mutex3IntoInnerExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (mutex3IntoInnerExternOf τ name) := by
  intro _ hm
  refine UnsafeAutomation.externFnBodySound_unary_plain' (ef := mutex3IntoInnerExternOf τ name)
    (fLean := mutex3IntoInnerFnOf τ name) hfind_sem rfl rfl
    (by simpa [toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
      LLBC.TyList.hasBorrows, mutexSpec, LLBCSharp.toSymbolicTy_hasBorrows] using hnb)
    rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ hhvs_eq _
    hplain_in calleeEnv b_m localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  dsimp only [mutex3IntoInnerExternOf, ExternFun.ofFnLean, mutexIntoInnerPLDeclOf] at hlen_lb
  rcases localBlocks' with _ | _ <;> simp at hlen_lb
  have h_m : calleeEnv "m" = some b_m := by rw [henv]; rfl
  have h_ret : calleeEnv "ret" = some retBlock := by rw [henv]; rfl
  dsimp only [toSymbolicTy, toDataVal] at hplain_in hhvs_eq
  obtain ⟨mv_in, ownAux_in, vs_in', rfl, hhv_eq, hmv_in, hlen_in⟩ :=
    OwnPlainValTy.inv_adt hplain_in
  dsimp only [mutexSpec] at hmv_in
  let mid_x : Nat := x
  have hmid_eq : mv_in = .nat mid_x := by
    cases hmv_in with
    | nat n =>
      dsimp only [LLBC.toModelVal, LLBC.AdtSpec.model, mutexSpec] at hhv_eq
      injection hhv_eq with _ heq
      injection heq with heq'
      change x = n at heq'
      dsimp only [mid_x]
      rw [heq']
  subst hmid_eq
  iintro #Hprog #Hall Hown_in Hwp Hret_sz Hret_sl Hbm_sz Hbm_sl _
  iclear Hprog Hall
  have hadt_own :
      LLBC.Iris.ownVal (GF := GF) γt (.adt (mutexSpec τ) (.nat mid_x) ownAux_in vs_in') vs_in ⊢
        ⌜vs_in = vs_in'⌝ ∗ mutex3AdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt (.nat mid_x) ownAux_in vs_in' := by
    unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    erw [hadt.1 τ]
    dsimp only [mutex3SemAdtEntry]
    iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
    isplitl []; · ipureintro; exact hvs
    · iexact Hadt
  icases hadt_own $$ Hown_in with ⟨%hvs_eq, Hadt⟩
  subst hvs_eq
  have hret_eq : eraseTy (toSymbolicTy τ) =
      LLBCSharp.EraseReturn (E := SpecE) (mutexIntoInnerSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [hi_fd, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, mutexSpec, hm_any, hnb_mut]
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  erw [cast_eq]
  dsimp only [mutex3IntoInnerFnOf]
  erw [wpWithFail_cast_ret _ hret_eq]
  dsimp only [mutex3IntoInnerCore]
  rw [wpWithFail_bind_eq]
  iintro Hwp
  imod (wpWith_mutex3_unpack hm'
      (SpecCall.mk "mutex3" "into_inner" [.adt "Mutex" (.nat mid_x)] (some (1, .bot τ))
        (.data (eraseTyData (toSymbolicTy τ))))
      rfl (by simp)
      { Idx := Sum DataVal (Nat × DataVal),
        Pre := fun
          | .inl hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
              mutex3Model mid_x (1 : _root_.Iris.Qp).half (hv, 0) ∗
              mutex3LockFlag mid_x (1 : _root_.Iris.Qp).half false)
          | .inr (mgid, hv) => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
              mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
              mutexGuardCinvTok τ mid_x mgid),
        Post := fun
          | .inl hv, res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝)
          | .inr (_, hv), res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝) }
      (by
        simp [mutex3LifeMagicSpec]
        refine ⟨?_, ?_⟩
        · funext s; cases s <;> rfl
        · funext s _; cases s <;> rfl))
      $$ Hwp with ⟨%idx, Hpre, Hpost⟩
  irevert Hadt
  unfold mutex3AdtOwn
  iintro (Hu | Hleak)
  · icases Hu with ⟨%mid, %γ_rd, %γ_pk, %cid_lk, %v_out, %hv_out, %γt_src, %vs_v,
      ⟨%hr_eq, _, %hvs_app, %hlen_v, %hplain_out, %hsend_out, %hsem_out, _⟩,
      #HrdReg, _, _, _, Hown_out, Hm_mu, Hlf_mu, Hrd_map, _⟩
    injection hr_eq with hmid_eq; subst hmid_eq
    subst hvs_app
    have hlen_full : ([PL.Cell.lit (.int 0)] ++ vs_v).length = 1 + τ.sizeof := by
      simp [hlen_v]; omega
    irevert Hbm_sz; rw [hlen_full]; iintro Hbm_sz
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_out hv_out := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_out
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ihave %hhv_eq' : ⌜hv_out = match idx with | .inl hv => hv | .inr (_, hv) => hv⌝ $$ [Hpre Hrd_map Hm_mu]
    · cases idx with
      | inl hv_s =>
        icases Hpre with ⟨_, Hm_s, _⟩
        icases mutex3Model_agree $$ Hm_mu Hm_s with %heq_m
        injection heq_m with heq_hv _
        ipureintro; exact heq_hv
      | inr p =>
        rcases p with ⟨mgid_s, hv_s⟩
        icases Hpre with ⟨_, _, Htok⟩
        irevert Htok
        unfold mutexGuardCinvTok
        iintro ⟨%γ_rd', %γ_pk', %γ_sh_lk', %γ_m', %cid_lk', %a_m', %q_m',
          -, HrdReg', Hmg_frag', -, -⟩
        icases mutex3RdReg_agree $$ HrdReg HrdReg' with %hγ_rd
        subst hγ_rd
        icases _root_.Iris.ghost_map_lookup $$ Hrd_map Hmg_frag' with %hlook
        rw [singletonGuardMap_get_empty] at hlook
        cases hlook
    ispecialize Hpost $$ %z_out []
    · cases idx with
      | inl hv_s => dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
      | inr p => rcases p with ⟨mgid_s, hv_s⟩; dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
    imod Hpost with Hcont
    irevert Hcont; rw [wpWithFail_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    irevert Hret_sz Hret_sl
    dsimp only [mutex3IntoInnerExternOf, ExternFun.ofFnLean, mutexIntoInnerPLDeclOf]
    iintro Hret_sz Hret_sl
    iapply LLBC.Iris.lwp_of_wp
    iapply (wp_mutex3_into_inner_pl_body (st := st) (E := E) (sz := τ.sizeof)
      (flag := .lit (.int 0)) (vs_v := vs_v) (Φ := funSpecPost γt E i)
      τ.sizeof_pos hlen_v h_m h_ret) $$ Hret_sz Hret_sl [Hbm_sz Hbm_sl]
    · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil,
        show (PL.Cell.lit (.int 0) :: vs_v).length = 1 + τ.sizeof by simp [hlen_v]; omega,
        show PL.Cell.lit (.int 0) :: vs_v = [PL.Cell.lit (.int 0)] ++ vs_v from rfl]
      iframe Hbm_sz Hbm_sl
    iintro !>
    have htm_ret : TyMatchesLLBC i.fd.retTy v_out hv_out := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    have hlen_vs_ret : vs_v.length = i.fd.retTy.sizeof := by
      simpa [hi_fd, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        toSymbolicTy_sizeof_eq] using hlen_v
    have hv_sz : v_out.sizeof = i.fd.retTy.sizeof := by
      have h1 := hplain_sym.sizeof_eq
      simpa [hi_fd, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] using h1
    iapply (UnsafeAutomation.extern_post_plain v_out hv_out hno_mut_sig hlen_vs_ret
      htm_ret.isLLBC htm_ret.hasOuterLoan_false hv_sz htm_ret
      (by rw [hi_fd]; exact LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _))
        $$ [Hown_out] [HΨ] []
    · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_out).mp
      iapply (hsem_out hv_out v_out vs_v γt_src γt hplain_out) $$ Hown_out
    · imodintro
      have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (mutexIntoInnerSigOf τ name).toSymbolicStub rfl
        (dataToEraseTy (toSymbolicTy τ) z_out)
      dsimp only [mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · rw [hi_fd]
      dsimp only [mutex3IntoInnerExternOf, ExternFun.ofFnLean]
      have hreg_nil : (mutexIntoInnerSigOf τ name).toSymbolicStub.regions = [] := rfl
      rw [hreg_nil, List.zip_nil_left]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  · icases Hleak with ⟨%mid, %mgid, %γ_rd, %γ_pk, %cid_lk, %v_out, %hv_out, %γt_src, %vs_v,
      ⟨%hr_eq, _, %hvs_app, %hlen_v, %hplain_out, %hsend_out, %hsem_out, _⟩,
      #HrdReg, _, _, _, Hown_out, Hm_mu, Hlf_mu, Hrd_map, Hmg_mu, _⟩
    injection hr_eq with hmid_eq; subst hmid_eq
    subst hvs_app
    have hlen_full : ([PL.Cell.lit (.int 1)] ++ vs_v).length = 1 + τ.sizeof := by
      simp [hlen_v]; omega
    irevert Hbm_sz; rw [hlen_full]; iintro Hbm_sz
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_out hv_out := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_out
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ihave %hhv_eq' : ⌜hv_out = match idx with | .inl hv => hv | .inr (_, hv) => hv⌝ $$ [Hpre Hrd_map Hm_mu Hmg_mu]
    · cases idx with
      | inl hv_s =>
        icases Hpre with ⟨_, Hm_s, _⟩
        icases mutex3Model_agree $$ Hm_mu Hm_s with %heq_m
        exfalso; injection heq_m with _ hflag; cases hflag
      | inr p =>
        rcases p with ⟨mgid_s, hv_s⟩
        icases Hpre with ⟨_, Hmg_s, Htok⟩
        irevert Htok
        unfold mutexGuardCinvTok
        iintro ⟨%γ_rd', %γ_pk', %γ_sh_lk', %γ_m', %cid_lk', %a_m', %q_m',
          -, HrdReg', Hmg_frag', -, -⟩
        icases mutex3RdReg_agree $$ HrdReg HrdReg' with %hγ_rd
        subst hγ_rd
        icases _root_.Iris.ghost_map_lookup $$ Hrd_map Hmg_frag' with %hlook
        have hmg_eq : mgid_s = mgid := singletonGuardMap_get_some hlook
        subst hmg_eq
        icases mutexGuardModel_agree $$ Hmg_mu Hmg_s with %heq_mg
        ipureintro; exact heq_mg
    ispecialize Hpost $$ %z_out []
    · cases idx with
      | inl hv_s => dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
      | inr p => rcases p with ⟨mgid_s, hv_s⟩; dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
    imod Hpost with Hcont
    irevert Hcont; rw [wpWithFail_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    irevert Hret_sz Hret_sl
    dsimp only [mutex3IntoInnerExternOf, ExternFun.ofFnLean, mutexIntoInnerPLDeclOf]
    iintro Hret_sz Hret_sl
    iapply LLBC.Iris.lwp_of_wp
    iapply (wp_mutex3_into_inner_pl_body (st := st) (E := E) (sz := τ.sizeof)
      (flag := .lit (.int 1)) (vs_v := vs_v) (Φ := funSpecPost γt E i)
      τ.sizeof_pos hlen_v h_m h_ret) $$ Hret_sz Hret_sl [Hbm_sz Hbm_sl]
    · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil,
        show (PL.Cell.lit (.int 1) :: vs_v).length = 1 + τ.sizeof by simp [hlen_v]; omega,
        show PL.Cell.lit (.int 1) :: vs_v = [PL.Cell.lit (.int 1)] ++ vs_v from rfl]
      iframe Hbm_sz Hbm_sl
    iintro !>
    have htm_ret : TyMatchesLLBC i.fd.retTy v_out hv_out := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    have hlen_vs_ret : vs_v.length = i.fd.retTy.sizeof := by
      simpa [hi_fd, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        toSymbolicTy_sizeof_eq] using hlen_v
    have hv_sz : v_out.sizeof = i.fd.retTy.sizeof := by
      have h1 := hplain_sym.sizeof_eq
      simpa [hi_fd, mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] using h1
    iapply (UnsafeAutomation.extern_post_plain v_out hv_out hno_mut_sig hlen_vs_ret
      htm_ret.isLLBC htm_ret.hasOuterLoan_false hv_sz htm_ret
      (by rw [hi_fd]; exact LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _))
        $$ [Hown_out] [HΨ] []
    · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_out).mp
      iapply (hsem_out hv_out v_out vs_v γt_src γt hplain_out) $$ Hown_out
    · imodintro
      have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (mutexIntoInnerSigOf τ name).toSymbolicStub rfl
        (dataToEraseTy (toSymbolicTy τ) z_out)
      dsimp only [mutexIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · rw [hi_fd]
      dsimp only [mutex3IntoInnerExternOf, ExternFun.ofFnLean]
      have hreg_nil : (mutexIntoInnerSigOf τ name).toSymbolicStub.regions = [] := rfl
      rw [hreg_nil, List.zip_nil_left]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! ### `mutex_lock` Spin-CAS Helper, Projector Recovery, & Soundness -/

private theorem mutex3_cinvs_lk_acc {hlc : HasLC} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {a_m : PL.Addr} {cid_lk : LLBC.CellId}
    {mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName} {q_acc : _root_.Iris.Qp} :
    letI := I_T.timeless_own;
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a_m .int cid_lk γ_sh_lk) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q_acc -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m
        (P_mutex3 τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) -∗
      _root_.Iris.CancelableInvariant.own γ_m q_acc
        ={E, (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk)}=∗
        ∃ lk_val : Int,
          _root_.Iris.CancelableInvariant.own γ_m q_acc ∗
          (a_m ↦cell .lit (.int lk_val)) ∗
          (if lk_val = 0 then
            ∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (γt_src : LLBC.ThreadId)
              (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
              ⌜vs_v.length = τ.sizeof ∧ LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
              (a_m.shift 1 ↦slice vs_v) ∗
              I_T.own γt_src v vs_v ∗
              mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
              mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
              (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF Unit)) ∗
              mutexPark γ_pk 1 q_idle
          else
            ⌜lk_val = 1⌝ ∗
            ((∃ (mgid : _root_.Iris.GName) (hv_orig : LLBCSharp.DataVal) (q_m : _root_.Iris.Qp),
              mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
              mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
              (γ_rd ↪●MAP singletonGuardMap mgid) ∗
              mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half ∗
              _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
              _root_.Iris.CancelableInvariant.own γ_m q_m.half) ∨
            (∃ (mgid : _root_.Iris.GName) (v : LLBC.Val) (hv_cur : LLBCSharp.DataVal)
               (γt_src : LLBC.ThreadId) (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
              ⌜vs_v.length = τ.sizeof ∧ LLBC.OwnPlainValTyLLBC τ v hv_cur⌝ ∗
              (a_m.shift 1 ↦slice vs_v) ∗
              I_T.own γt_src v vs_v ∗
              mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 1) ∗
              mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
              (γ_rd ↪●MAP singletonGuardMap mgid) ∗
              mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
              mutexPark γ_pk 1 q_idle))) ∗
          (∀ lk' : Int, (a_m ↦cell .lit (.int lk')) -∗
            (if lk' = 0 then
              ∃ (v : LLBC.Val) (hv : LLBCSharp.DataVal) (γt_src : LLBC.ThreadId)
                (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
                ⌜vs_v.length = τ.sizeof ∧ LLBC.OwnPlainValTyLLBC τ v hv⌝ ∗
                (a_m.shift 1 ↦slice vs_v) ∗
                I_T.own γt_src v vs_v ∗
                mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 0) ∗
                mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
                (γ_rd ↪●MAP (_root_.Iris.Std.PartialMap.empty : NatMapF Unit)) ∗
                mutexPark γ_pk 1 q_idle
            else
              ⌜lk' = 1⌝ ∗
              ((∃ (mgid : _root_.Iris.GName) (hv_orig : LLBCSharp.DataVal) (q_m : _root_.Iris.Qp),
                mutex3Model mid (1 : _root_.Iris.Qp).half (hv_orig, 1) ∗
                mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
                (γ_rd ↪●MAP singletonGuardMap mgid) ∗
                mutexPark γ_pk (1 : _root_.Iris.Qp).half q_m.half ∗
                _root_.Iris.CancelableInvariant.own γ_sh_lk q_m.half ∗
                _root_.Iris.CancelableInvariant.own γ_m q_m.half) ∨
              (∃ (mgid : _root_.Iris.GName) (v : LLBC.Val) (hv_cur : LLBCSharp.DataVal)
                 (γt_src : LLBC.ThreadId) (vs_v : PL.PLVal) (q_idle : _root_.Iris.Qp),
                ⌜vs_v.length = τ.sizeof ∧ LLBC.OwnPlainValTyLLBC τ v hv_cur⌝ ∗
                (a_m.shift 1 ↦slice vs_v) ∗
                I_T.own γt_src v vs_v ∗
                mutex3Model mid (1 : _root_.Iris.Qp).half (hv_cur, 1) ∗
                mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ∗
                (γ_rd ↪●MAP singletonGuardMap mgid) ∗
                mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv_cur ∗
                mutexPark γ_pk 1 q_idle)))
              ={(E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk), E}=∗
            _root_.Iris.CancelableInvariant.own γ_sh_lk q_acc) := by
  have hsub_m : ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) ⊆ E :=
    CoPset.subseteq_trans (libSyncN_sub_syncN_idx 0 mid) hsub
  have hsub_p : ↑(LLBC.Iris.pcellN .@ cid_lk) ⊆ E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) :=
    pcellN_cid_sub_diff_libSyncN cid_lk 0 mid hsub
  haveI := P_mutex3_timeless (hlc := hlc) (GF := GF) τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk
  iintro #Hc_lk Ho_lk #Hc_m Ho_m
  imod (_root_.Iris.CancelableInvariant.acc hsub_m) $$ Hc_m Ho_m with ⟨>Hbody_m, Ho_m, Hclose_m⟩
  iunfold P_mutex3 at Hbody_m
  icases Hbody_m with (⟨%v₀, %hv₀, %γt₀, %vs₀, %q_idle₀, %hp₀, Hfrag_lk, Hsl₀, HI₀, Hmod₀, Hlf₀, Hrd₀, Hpk₀⟩ |
      ⟨%mgid₀, %hv₀, %q_m₀, Hfrag_lk, Hmod₀, Hlf₀, Hrd₀, Hpk₀, Ho_lk₀, Ho_m₀⟩ |
      ⟨%mgid₀, %v₀, %hv₀, %γt₀, %vs₀, %q_idle₀, %hp₀, Hfrag_lk, Hsl₀, HI₀, Hmod₀, Hlf₀, Hrd₀, Hmg₀, Hpk₀⟩)
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 0))).mp $$ Hsl with Hcell
    imodintro
    iexists 0
    iframe Ho_m Hcell
    isplitl [Hsl₀ HI₀ Hmod₀ Hlf₀ Hrd₀ Hpk₀]
    · simp only [↓reduceIte]
      iexists v₀, hv₀, γt₀, vs₀, q_idle₀
      isplitl []; · ipureintro; exact hp₀
      iframe Hsl₀ HI₀ Hmod₀ Hlf₀ Hrd₀ Hpk₀
    · iintro %lk' Hcell' Hbody'
      icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext
        unfold P_mutex3
        by_cases h0 : lk' = 0
        · subst h0
          irevert Hbody'; simp only [↓reduceIte]; iintro Hbody'
          ileft
          icases Hbody' with ⟨%v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁⟩
          iexists v₁, hv₁, γt₁, vs₁, q_idle₁
          isplitl []; · ipureintro; exact hp₁
          iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hpk₁
        · irevert Hbody'; simp only [h0, ↓reduceIte]; iintro ⟨%hlk1, (Hlk | Hleak)⟩
          · subst hlk1
            iright; ileft
            icases Hlk with ⟨%mgid₁, %hv₁, %q_m₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁, Ho_lk₁, Ho_m₁⟩
            iexists mgid₁, hv₁, q_m₁
            iframe Hfrag' Hmod₁ Hlf₁ Hrd₁ Hpk₁ Ho_lk₁ Ho_m₁
          · subst hlk1
            iright; iright
            icases Hleak with ⟨%mgid₁, %v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hmg₁, Hpk₁⟩
            iexists mgid₁, v₁, hv₁, γt₁, vs₁, q_idle₁
            isplitl []; · ipureintro; exact hp₁
            iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hmg₁ Hpk₁
      imodintro; iexact Ho_lk'
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 1))).mp $$ Hsl with Hcell
    imodintro
    iexists 1
    iframe Ho_m Hcell
    isplitl [Hmod₀ Hlf₀ Hrd₀ Hpk₀ Ho_lk₀ Ho_m₀]
    · have hne : ¬ ((1 : Int) = 0) := by decide
      simp only [hne, ↓reduceIte]
      isplitl []; · ipureintro; trivial
      ileft
      iexists mgid₀, hv₀, q_m₀
      iframe Hmod₀ Hlf₀ Hrd₀ Hpk₀ Ho_lk₀ Ho_m₀
    · iintro %lk' Hcell' Hbody'
      icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext
        unfold P_mutex3
        by_cases h0 : lk' = 0
        · subst h0
          irevert Hbody'; simp only [↓reduceIte]; iintro Hbody'
          ileft
          icases Hbody' with ⟨%v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁⟩
          iexists v₁, hv₁, γt₁, vs₁, q_idle₁
          isplitl []; · ipureintro; exact hp₁
          iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hpk₁
        · irevert Hbody'; simp only [h0, ↓reduceIte]; iintro ⟨%hlk1, (Hlk | Hleak)⟩
          · subst hlk1
            iright; ileft
            icases Hlk with ⟨%mgid₁, %hv₁, %q_m₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁, Ho_lk₁, Ho_m₁⟩
            iexists mgid₁, hv₁, q_m₁
            iframe Hfrag' Hmod₁ Hlf₁ Hrd₁ Hpk₁ Ho_lk₁ Ho_m₁
          · subst hlk1
            iright; iright
            icases Hleak with ⟨%mgid₁, %v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hmg₁, Hpk₁⟩
            iexists mgid₁, v₁, hv₁, γt₁, vs₁, q_idle₁
            isplitl []; · ipureintro; exact hp₁
            iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hmg₁ Hpk₁
      imodintro; iexact Ho_lk'
  · imod (LLBC.Iris.pcell_atomic_acc (τ := .int) hsub_p) $$ Hc_lk Ho_lk Hfrag_lk
      with ⟨%hlen, Hsl, Hclose_p⟩
    icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int 1))).mp $$ Hsl with Hcell
    imodintro
    iexists 1
    iframe Ho_m Hcell
    isplitl [Hsl₀ HI₀ Hmod₀ Hlf₀ Hrd₀ Hmg₀ Hpk₀]
    · have hne : ¬ ((1 : Int) = 0) := by decide
      simp only [hne, ↓reduceIte]
      isplitl []; · ipureintro; trivial
      iright
      iexists mgid₀, v₀, hv₀, γt₀, vs₀, q_idle₀
      isplitl []; · ipureintro; exact hp₀
      iframe Hsl₀ HI₀ Hmod₀ Hlf₀ Hrd₀ Hmg₀ Hpk₀
    · iintro %lk' Hcell' Hbody'
      icases (PL.Iris.pointsToSlice_singleton a_m (.own 1) (.lit (.int lk'))).mpr $$ Hcell' with Hsl'
      have hlen' : ([PL.Cell.lit (PL.Lit.int lk')] : PL.PLVal).length = LLBC.Ty.int.sizeof := rfl
      imod Hclose_p $$ %([.lit (.int lk')]) %hlen' Hsl' with ⟨Hfrag', Ho_lk'⟩
      imod Hclose_m $$ [Hfrag' Hbody'] with -
      · inext
        unfold P_mutex3
        by_cases h0 : lk' = 0
        · subst h0
          irevert Hbody'; simp only [↓reduceIte]; iintro Hbody'
          ileft
          icases Hbody' with ⟨%v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁⟩
          iexists v₁, hv₁, γt₁, vs₁, q_idle₁
          isplitl []; · ipureintro; exact hp₁
          iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hpk₁
        · irevert Hbody'; simp only [h0, ↓reduceIte]; iintro ⟨%hlk1, (Hlk | Hleak)⟩
          · subst hlk1
            iright; ileft
            icases Hlk with ⟨%mgid₁, %hv₁, %q_m₁, Hmod₁, Hlf₁, Hrd₁, Hpk₁, Ho_lk₁, Ho_m₁⟩
            iexists mgid₁, hv₁, q_m₁
            iframe Hfrag' Hmod₁ Hlf₁ Hrd₁ Hpk₁ Ho_lk₁ Ho_m₁
          · subst hlk1
            iright; iright
            icases Hleak with ⟨%mgid₁, %v₁, %hv₁, %γt₁, %vs₁, %q_idle₁, %hp₁, Hsl₁, HI₁, Hmod₁, Hlf₁, Hrd₁, Hmg₁, Hpk₁⟩
            iexists mgid₁, v₁, hv₁, γt₁, vs₁, q_idle₁
            isplitl []; · ipureintro; exact hp₁
            iframe Hfrag' Hsl₁ HI₁ Hmod₁ Hlf₁ Hrd₁ Hmg₁ Hpk₁
      imodintro; iexact Ho_lk'

private theorem wp_mutex3_spin_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {b_m b_cas : PL.BlockId} {a_m : PL.Addr} {cid_lk : LLBC.CellId}
    {mid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName} {q : _root_.Iris.Qp}
    (Φ_after : eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF) :
    let loopBody : PL.Iris.Expr :=
      .seq
        (.store (.val (.val [.ptr ⟨b_cas, 0⟩]))
          (.cas (.load (.val (.val [.ptr ⟨b_m, 0⟩])) 1)
            (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))))
        (.ite (.load (.val (.val [.ptr ⟨b_cas, 0⟩])) 1)
          (.val (.eff (.brk 0))) (.val (.eff (.cont 0))));
    let dt := eraseTyData (toSymbolicTy τ);
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a_m .int cid_lk γ_sh_lk) -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m
        (P_mutex3 τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) -∗
      (⟨b_m, 0⟩ ↦cell .ptr a_m) -∗
      (∃ c_cas : PL.Cell, ⟨b_cas, 0⟩ ↦cell c_cas) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q -∗
      _root_.Iris.CancelableInvariant.own γ_m q -∗
      ((|={E \ ↑LLBC.Iris.syncN, ∅}=>
          ∃ hv_log : LLBCSharp.DataVal,
            ⌜DataValHasTy hv_log dt⌝ ∗
            mutex3Model mid (1 : _root_.Iris.Qp).half (hv_log, 0) ∗
            mutex3LockFlag mid (1 : _root_.Iris.Qp).half false ∗
            (∀ r : eraseDataTy dt,
              ⌜toDataValD dt r = hv_log⌝ -∗
              mutex3LockFlag mid (1 : _root_.Iris.Qp).half true ={∅, E \ ↑LLBC.Iris.syncN}=∗
                |={E}=> Φ_after r)) ∨
       (∃ idx : Mutex3ScopeAcquireIdx GF mid,
          _root_.Iris.CancelableInvariant.cinv (userAmgN .@ mid) idx.γ_u
            (scopeMutexBody3 mid idx.P idx.L_inv) ∗
          _root_.Iris.CancelableInvariant.own idx.γ_u idx.q_u ∗
          idx.L_inv ∗
          (∀ r : eraseDataTy dt,
            ⌜DataValHasTy (toDataValD dt r) dt⌝ -∗
            _root_.Iris.CancelableInvariant.own idx.γ_u idx.q_u -∗
            idx.P (toDataValD dt r) ={E}=∗ Φ_after r))) -∗
      WP (PL.Iris.Expr.loop loopBody loopBody) @ st; E {{ w,
        ∃ (r : eraseDataTy dt)
          (v : LLBC.Val) (hv : LLBCSharp.DataVal) (γt_src : LLBC.ThreadId)
          (vs_v : PL.PLVal) (mgid : _root_.Iris.GName),
          ⌜w = .val [.lit .unit] ∧ vs_v.length = τ.sizeof ∧
            LLBC.OwnPlainValTyLLBC τ v hv ∧
            toDataValD dt r = hv⌝ ∗
          (⟨b_m, 0⟩ ↦cell .ptr a_m) ∗
          (⟨b_cas, 0⟩ ↦cell PL.Cell.true) ∗
          (a_m.shift 1 ↦slice vs_v) ∗
          I_T.own γt_src v vs_v ∗
          _root_.Iris.CancelableInvariant.own γ_sh_lk q.half ∗
          _root_.Iris.CancelableInvariant.own γ_m q.half ∗
          mutex3Model mid (1 : _root_.Iris.Qp).half (hv, 1) ∗
          mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q) ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
          mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
          mutex3GuardToken γ_rd mgid ∗
          mutex3GuardToken γ_rd mgid ∗
          mutexPark γ_pk (1 : _root_.Iris.Qp).half q.half ∗
          Φ_after r }} := by
  intro loopBody dt
  iintro #Hc_lk #Hc_m Hbm_c Hbcas_c Ho_lk Ho_m Hreq
  iloeb as IH
  icases Hbcas_c with ⟨%c_cas, Hbcas_c⟩
  dsimp only [loopBody]; pl_steps
  isplit_half Ho_lk with Ho_lk_acc Ho_lk_park
  isplit_half Ho_m with Ho_m_acc Ho_m_park
  iapply _root_.Iris.wp_atomic
  imod (mutex3_cinvs_lk_acc (τ := τ) (I_T := I_T) hsub) $$ Hc_lk Ho_lk_acc Hc_m Ho_m_acc
    with ⟨%lk_val, Ho_m_acc, Hcell_lk, Hbody, Hclose_lk⟩
  by_cases hlk : lk_val = 0
  · subst hlk
    simp only [↓reduceIte]
    icases Hbody with ⟨%v, %hv, %γt_src, %vs_v, %q_idle, ⟨%hlen_v, %hplain⟩,
      Hsl_v, HI_v, Hmod_inv, Hlf_inv, Hrd_map, Hpk_m⟩
    imod (mutexPark_park_split (γ_pk := γ_pk) (q_old := q_idle) (q_new := q.half)) $$ Hpk_m
      with ⟨Hpk_inv, Hpk_own⟩
    imod (mutexGuardState_alloc (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q) hv) with
      ⟨%mgid, #Hreg, Hmg1, Hmg2⟩
    imod (_root_.Iris.ghost_map_insert (H := NatMapF) mgid ()
        (singletonGuardMap_get_empty mgid)) $$ Hrd_map with ⟨Hrd_map', Hrd_full⟩
    irevert Hrd_map'
    rw [show (Std.insert (Std.empty : NatMapF Unit) mgid () : NatMapF Unit) = singletonGuardMap mgid from rfl]
    iintro Hrd_map'
    isplit_half Hrd_full with Hrd1 Hrd2
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v hv := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain
    obtain ⟨r_raw, hr_eq⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    icases Hreq with (Hau | Hsc)
    · have hsub_sync : E \ ↑LLBC.Iris.syncN ⊆
          (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk) := by
        intro x hx
        rcases _root_.Iris.Std.LawfulSet.mem_diff.mp hx with ⟨hxE, hxS⟩
        refine _root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨_root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨hxE, ?_⟩, ?_⟩
        · intro hxm; exact hxS (libSyncN_sub_syncN_idx 0 mid x hxm)
        · intro hxp; exact hxS (LLBC.Iris.pcellN_cid_sub_syncN cid_lk x hxp)
      imod fupd_mask_subseteq hsub_sync with Hback_sync
      imod Hau with ⟨%hv_log, %hdt_log, Hmod_cli, Hlf_cli, Hcommit⟩
      icases mutex3Model_agree $$ Hmod_inv Hmod_cli with %heq_hv
      injection heq_hv with heq_hv'
      subst heq_hv'
      imod (mutex3Model_update (by rw [_root_.Iris.Qp.half_add_half]) (hv, 1)) $$
        Hmod_inv Hmod_cli with ⟨Hmod_inv', Hmod_own'⟩
      imod (mutex3LockFlag_update (by rw [_root_.Iris.Qp.half_add_half]) true) $$
        Hlf_inv Hlf_cli with ⟨Hlf_inv', Hlf_own'⟩
      imodintro
      iapply (PL.Iris.wp_cas_eq (s := st) (E := ∅) (addr := a_m)
        (c := .lit (.int 0)) (c_exp := .lit (.int 0)) (c_des := .lit (.int 1)) rfl) $$ Hcell_lk
      iintro !> Hcell_lk'
      imod Hcommit $$ %r_raw [] Hlf_own' with HΦ
      · ipureintro; exact hr_eq
      imod Hback_sync
      imod Hclose_lk $$ %1 Hcell_lk' [Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park]
        with Ho_lk_acc'
      · have hne1 : ¬ ((1 : Int) = 0) := by decide
        simp only [hne1, ↓reduceIte]
        isplitl []; · ipureintro; trivial
        ileft
        iexists mgid, hv, q
        iframe Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park
      imod HΦ
      imodintro
      pl_steps
      iexists r_raw, v, hv, γt_src, vs_v, mgid
      isplit; · ipureintro; exact ⟨rfl, hlen_v, hplain, hr_eq⟩
      iframe Hbm_c Hbcas_c Hsl_v HI_v Ho_lk_acc' Ho_m_acc Hmod_own' Hreg Hmg1 Hmg2 Hrd1 Hrd2 Hpk_own HΦ
    · icases Hsc with ⟨%idx, #Hcu, Hou, HL, Hcommit⟩
      have hsub_u := userAmgN_sub_diff_mutex3 hsub mid cid_lk
      haveI := scopeMutexBody3_timeless mid idx.P idx.L_inv idx.hp_tl idx.hl_tl
      imod (_root_.Iris.CancelableInvariant.acc hsub_u) $$ Hcu Hou with ⟨>Hbody_u, Hou', Hclose_u⟩
      iunfold scopeMutexBody3 at Hbody_u
      icases Hbody_u with (Hleft | Hright)
      · icases Hleft with ⟨%hv_log, Hlf_u, Hmod_u, HP⟩
        icases mutex3Model_agree $$ Hmod_inv Hmod_u with %heq_hv
        injection heq_hv with heq_hv'
        subst heq_hv'
        imod (mutex3Model_update (by rw [_root_.Iris.Qp.half_add_half]) (hv, 1)) $$
          Hmod_inv Hmod_u with ⟨Hmod_inv', Hmod_own'⟩
        imod (mutex3LockFlag_update (by rw [_root_.Iris.Qp.half_add_half]) true) $$
          Hlf_inv Hlf_u with ⟨Hlf_inv', Hlf_u'⟩
        imod Hclose_u $$ [Hlf_u' HL] with -
        · inext
          unfold scopeMutexBody3
          iright
          iframe Hlf_u' HL
        imod (fupd_mask_subseteq
          (E1 := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk))
          (E2 := ∅) _root_.Iris.Std.LawfulSet.empty_subset) with Hback_mask
        imodintro
        iapply (PL.Iris.wp_cas_eq (s := st) (E := ∅) (addr := a_m)
          (c := .lit (.int 0)) (c_exp := .lit (.int 0)) (c_des := .lit (.int 1)) rfl) $$ Hcell_lk
        iintro !> Hcell_lk'
        imod Hback_mask
        imod Hclose_lk $$ %1 Hcell_lk' [Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park]
          with Ho_lk_acc'
        · have hne1 : ¬ ((1 : Int) = 0) := by decide
          simp only [hne1, ↓reduceIte]
          isplitl []; · ipureintro; trivial
          ileft
          iexists mgid, hv, q
          iframe Hmod_inv' Hlf_inv' Hrd_map' Hpk_inv Ho_lk_park Ho_m_park
        irevert HP; rw [← hr_eq]; iintro HP
        have hdt_r : LLBCSharp.DataValHasTy (LLBCSharp.toDataValD dt r_raw) dt := by
          rw [hr_eq]; exact hplain_sym.valHasType
        ihave HΦ : |={E}=> Φ_after r_raw $$ [Hcommit Hou' HP]
        · iapply Hcommit $$ %r_raw [] Hou' HP
          ipureintro; exact hdt_r
        imod HΦ
        imodintro
        pl_steps
        iexists r_raw, v, hv, γt_src, vs_v, mgid
        isplit; · ipureintro; exact ⟨rfl, hlen_v, hplain, hr_eq⟩
        irevert Hmod_own'; rw [← hr_eq]; iintro Hmod_own'
        iframe Hbm_c Hbcas_c Hsl_v HI_v Ho_lk_acc' Ho_m_acc Hmod_own' Hreg Hmg1 Hmg2 Hrd1 Hrd2 Hpk_own HΦ
      · icases Hright with ⟨Hlf_u, _⟩
        icases mutex3LockFlag_agree $$ Hlf_inv Hlf_u with %habs
        cases habs
  · have hne_cell : PL.Cell.lit (.int lk_val) ≠ PL.Cell.lit (.int 0) := by
      intro h; injection h with hl; exact hlk (by injection hl)
    imod (fupd_mask_subseteq
      (E1 := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid)) \ ↑(LLBC.Iris.pcellN .@ cid_lk))
      (E2 := ∅) _root_.Iris.Std.LawfulSet.empty_subset) with Hback_mask
    imodintro
    iapply (PL.Iris.wp_cas_ne (s := st) (E := ∅)
      (addr := a_m) (c := .lit (.int lk_val)) (c_exp := .lit (.int 0)) (c_des := .lit (.int 1)) hne_cell)
      $$ Hcell_lk
    iintro !> Hcell_lk'
    imod Hback_mask
    imod Hclose_lk $$ %lk_val Hcell_lk' [Hbody] with Ho_lk_acc'
    · simp only [hlk, ↓reduceIte]
      iexact Hbody
    icombine_half Ho_lk_acc' Ho_lk_park as Ho_lk'
    icombine_half Ho_m_acc Ho_m_park as Ho_m'
    imodintro
    pl_step; pl_step; pl_step; pl_step; pl_step; pl_step
    iapply PL.Iris.wp_loop_cont_zero
    iintro !>
    iapply IH $$ Hbm_c [Hbcas_c] Ho_lk' Ho_m' Hreq
    · iexists PL.Cell.false; iexact Hbcas_c

private theorem mutex3_lock_proj_recover {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [MutexGuardGpreS GF]
    {γt : LLBC.ThreadId} {E : CoPset} (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    (hadt_m : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexSpec τ) =
      mutex3SemAdtEntry τ I_T)
    (hadt_g : LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF))
      (mutexGuardSpec 0 τ) =
      mutexGuardSemAdtEntry 0 τ I_T)
    {mid mgid γ_rd γ_pk γ_sh_lk γ_m : _root_.Iris.GName} {cid_lk : LLBC.CellId}
    {a_m : PL.Addr} {q : _root_.Iris.Qp} {ℓ_m : LLBC.Loan} {F_m : LLBCSharp.IrisWP.PosFrac}
    {u_m : LLBC.Val} {ownAux_g : LLBC.ModelVal} :
    letI := I_T.timeless_own;
    ⊢@{IProp GF}
      (ℓ_m ↦addr a_m) -∗
      mutex3RdReg mid γ_rd -∗
      mutexGuardReg mgid (mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_lk) γ_sh_lk
        (LLBC.Iris.P_pcell a_m .int cid_lk γ_sh_lk) -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) γ_m
        (P_mutex3 τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) -∗
      ⌜u_m = LLBC.Val.adtShr (mutexSpec τ) (.nat mid)
        (.prod (.nat cid_lk) (.prod (.nat γ_rd) (.prod (.nat γ_pk)
          (.prod (.nat γ_sh_lk) (.nat γ_m))))) ∧
        τ.isSend = Bool.true ∧ LLBC.Iris.IsSemSend τ I_T ∧
        (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T)⌝ -∗
      ((ℓ_m ↦shr[γt]{q} u_m) -∗ LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_m F_m.toShrFrac u_m) -∗
      LLBCSharp.IrisWP.concreteProjShr γt 0
        [(LLBCSharp.Ty.adt (mutexGuardSpec 0 τ),
          LLBC.Val.adt (mutexGuardSpec 0 τ) (.prod (.nat mid) (.nat mgid)) ownAux_g [.ptr a_m])] ={E}=∗
      LLBCSharp.IrisWP.rawShrTokBag γt [(ℓ_m, F_m.toShrFrac, u_m)] := by
  iintro #Haddr #HrdReg #Hreg #Hc_lk #Hc_m ⟨%hum, %hsend, %hsem, %hsync⟩ Hrem Hproj
  irevert Hproj
  unfold LLBCSharp.IrisWP.concreteProjShr LLBCSharp.IrisWP.ProjResShr
  rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
  rw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 τ) = [0] from rfl]
  dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels]
  simp only [List.isEmpty_cons, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨⟨%_, Hadt_proj⟩, _⟩
  irevert Hadt_proj
  unfold LLBCSharp.IrisWP.adtProjListShr
  rw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 τ) = [0] from rfl]
  iintro Hadt_proj
  icases BI.BigSepL.bigSepL_singleton.mp $$ Hadt_proj with Hadt_proj
  irevert Hadt_proj
  rw [hadt_g]
  dsimp only [mutexGuardSemAdtEntry]
  unfold mutexGuardAdtProj
  simp only [beq_self_eq_true, ↓reduceIte]
  haveI : BI.Timeless (PROP := IProp GF)
      (P_mutex3 τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk) :=
    P_mutex3_timeless τ I_T a_m mid γ_rd γ_pk γ_sh_lk γ_m cid_lk
  iintro (Hd | Hf)
  · icases Hd with ⟨%mid', %mgid', %γ_rd', %γ_pk', %γ_sh_lk', %γ_m', %cid_lk', %a_m', %q',
      ⟨%hkey, -⟩, #Hreg', Ho_lk_full, Ho_m_full⟩
    injection hkey with hm1 hm2
    injection hm1 with hm1; injection hm2 with hm2
    subst hm1 hm2
    icases mutexGuardReg_agree $$ Hreg Hreg' with %heq_reg
    simp only [Prod.mk.injEq] at heq_reg
    rcases heq_reg with ⟨_, rfl, rfl, rfl, rfl, rfl, _, rfl⟩
    ihave Hshr_cells : LLBC.Iris.shrValCells (GF := GF) γt q a_m u_m $$ [Ho_lk_full Ho_m_full]
    · rw [hum]
      dsimp only [LLBC.Iris.shrValCells]
      rw [hadt_m]
      dsimp only [mutex3SemAdtEntry]
      unfold mutex3AdtShr
      iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
      isplitl []; · ipureintro; exact ⟨rfl, rfl, hsend, hsem, hsync⟩
      iframe HrdReg Hc_lk Ho_lk_full Hc_m Ho_m_full
    ihave Htok_in : LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_m F_m.toShrFrac u_m $$ [Hrem Hshr_cells]
    · iapply Hrem
      unfold LLBC.Iris.shrLoanTok
      iexists a_m; iframe Haddr Hshr_cells
    imodintro
    unfold LLBCSharp.IrisWP.rawShrTokBag LLBCSharp.IrisWP.rawShrTok
    isplitl [Htok_in]
    · iexists a_m; iframe Htok_in Haddr
    · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
  · icases Hf with ⟨%mid', %mgid', %γ_rd', %γ_pk', %γ_sh_lk', %γ_m', %cid_lk',
      %a_m', %q', %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hkey, _, %hlen_v, %hplain_v, _⟩,
      Hsl_v, HI_v, Ho_lk_h, Ho_m_h, Hmod_f, #Hreg', Hmg_f, Hrd_f, Hpk_h⟩
    injection hkey with hm1 hm2
    injection hm1 with hm1; injection hm2 with hm2
    subst hm1 hm2
    icases mutexGuardReg_agree $$ Hreg Hreg' with %heq_reg
    simp only [Prod.mk.injEq] at heq_reg
    rcases heq_reg with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hsub_m : ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ mid) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_sub_syncN_idx 0 mid) hsub
    imod (_root_.Iris.CancelableInvariant.acc hsub_m) $$ Hc_m Ho_m_h with ⟨>Hbody, Ho_m_h', Hclose_m⟩
    iunfold P_mutex3 at Hbody
    icases Hbody with (Hu | Hlk | Hleak)
    · icases Hu with ⟨%_, %_, %_, %_, %_, -, -, -, -, -, -, -, Hpk_u⟩
      iexfalso
      iapply (mutexPark_gt_one_false (by
        have : (1 : _root_.Iris.Qp).val = 1 := rfl
        have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
        grind)) $$ Hpk_u Hpk_h
    · icases Hlk with ⟨%mgid_lk, %hv_orig_lk, %q_lk, Hflk, Hmod_lk, Hlf_lk, Hrd_map, Hpk_lk, Ho_lk_lk, Ho_m_lk⟩
      icases _root_.Iris.ghost_map_lookup $$ Hrd_map Hrd_f with %hlook
      have hmg_eq : mgid = mgid_lk := singletonGuardMap_get_some hlook
      subst hmg_eq
      icases mutex3Model_agree $$ Hmod_lk Hmod_f with %heq_m
      injection heq_m with heq_hv _
      subst heq_hv
      imod (mutex3Model_update (by rw [_root_.Iris.Qp.half_add_half]) (hv_cur, 1)) $$
        Hmod_lk Hmod_f with ⟨Hmod_leak, _⟩
      icases mutexPark_agree $$ Hpk_h Hpk_lk with %hq_eq
      have hq_lk_eq : q_lk = q := Subtype.ext (by
        have h1 := _root_.Iris.Qp.val_half q
        have h2 := _root_.Iris.Qp.val_half q_lk
        have hv := congrArg (fun p : _root_.Iris.Qp => p.val) hq_eq
        grind)
      irevert Ho_lk_lk Ho_m_lk
      rw [hq_lk_eq]
      iintro Ho_lk_lk Ho_m_lk
      imod (mutexPark_unpark (q_idle := 1)) $$ Hpk_h Hpk_lk with Hpk_full
      imod Hclose_m $$ [Hflk Hsl_v HI_v Hmod_leak Hlf_lk Hrd_map Hmg_f Hpk_full] with -
      · inext
        unfold P_mutex3
        iright; iright
        iexists mgid, v_v, hv_cur, γt, vs_v, 1
        isplitl []; · ipureintro; exact ⟨hlen_v, hplain_v⟩
        iframe Hflk Hsl_v HI_v Hmod_leak Hlf_lk Hrd_map Hmg_f Hpk_full
      icombine_half Ho_lk_h Ho_lk_lk as Ho_lk_full
      icombine_half Ho_m_h' Ho_m_lk as Ho_m_full
      ihave Hshr_cells : LLBC.Iris.shrValCells (GF := GF) γt q a_m u_m $$ [Ho_lk_full Ho_m_full]
      · rw [hum]
        dsimp only [LLBC.Iris.shrValCells]
        rw [hadt_m]
        dsimp only [mutex3SemAdtEntry]
        unfold mutex3AdtShr
        iexists mid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk
        isplitl []; · ipureintro; exact ⟨rfl, rfl, hsend, hsem, hsync⟩
        iframe HrdReg Hc_lk Ho_lk_full Hc_m Ho_m_full
      ihave Htok_in : LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_m F_m.toShrFrac u_m $$ [Hrem Hshr_cells]
      · iapply Hrem
        unfold LLBC.Iris.shrLoanTok
        iexists a_m; iframe Haddr Hshr_cells
      imodintro
      unfold LLBCSharp.IrisWP.rawShrTokBag LLBCSharp.IrisWP.rawShrTok
      isplitl [Htok_in]
      · iexists a_m; iframe Htok_in Haddr
      · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
    · icases Hleak with ⟨%_, %_, %_, %_, %_, %_, -, -, -, -, -, -, -, -, Hpk_l⟩
      iexfalso
      iapply (mutexPark_gt_one_false (by
        have : (1 : _root_.Iris.Qp).val = 1 := rfl
        have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
        grind)) $$ Hpk_l Hpk_h

private theorem wp_callWrap_bind {hlc : HasLC} {s : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat}
    {e : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e @ s; E {{ v, WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val v)) @ s; E {{ w, Φ w }} }} -∗
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz e) @ s; E {{ w, Φ w }} := by
  iintro H
  have h : PL.Iris.Expr.callWrap lbs retBlock retSz e =
      (PL.Iris.EctxItem.callWrap lbs retBlock retSz).fillItem e := rfl
  rw [h]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap lbs retBlock retSz))
  iapply (_root_.Iris.wp_wand (e := e)
    (Φ := fun v => iprop(WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val v)) @ s; E {{ w, Φ w }})))
    $$ H
  iintro %v Hv
  dsimp only [PL.Iris.EctxItem.fillItem]
  iexact Hv


theorem mutex3Lock_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (mutex3LockExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (mutex3LockExternOf τ hnb name) := by
  intro _ hm
  refine UnsafeAutomation.externFnBodySound_unary_shr' (ef := mutex3LockExternOf τ hnb name)
    (fLean := mutex3LockFnOf τ hnb name) hfind_sem rfl rfl rfl ?_
    (by simpa [toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
      LLBC.TyList.hasBorrows, mutexSpec, LLBCSharp.toSymbolicTy_hasBorrows] using hnb)
  intro instGS γt E hsub i _ hi_fd x ℓ_m F_m q u_m a_m _ ha_llbcs hhvs_eq hx_shr
    hshr_plain _ calleeEnv b_m localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : @HasMutexGuardMagicSpecs hlc GF instGS instBase.invGS _ MSpecs :=
    hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  dsimp only [mutex3LockExternOf, ExternFun.ofFnLean, mutexLockPLDeclOf] at hlen_lb
  rcases localBlocks' with _ | ⟨b_cas, _ | _⟩
  · simp at hlen_lb
  rotate_left 1; · simp at hlen_lb
  have h_m : calleeEnv "m" = some b_m := by rw [henv]; rfl
  have h_cas : calleeEnv "cas_ok" = some b_cas := by rw [henv]; rfl
  have h_ret : calleeEnv "ret" = some retBlock := by rw [henv]; rfl
  dsimp only [toSymbolicTy, toDataVal] at hshr_plain hhvs_eq
  obtain ⟨mv_in, shrAux_in, rfl, hhv_eq, hmv_in⟩ :=
    LLBCSharp.IrisWP.ShrPlainValTy.inv_adt hshr_plain
  dsimp only [mutexSpec] at hmv_in
  let mid_x : Nat := x
  have hmid_eq : mv_in = .nat mid_x := by
    cases hmv_in with
    | nat n =>
      dsimp only [LLBC.toModelVal, LLBC.AdtSpec.model, mutexSpec] at hhv_eq
      injection hhv_eq with _ heq
      injection heq with heq'
      change x = n at heq'
      dsimp only [mid_x]; rw [heq']
  subst hmid_eq
  iintro #Hprog #Hall #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbm_sz Hbm_sl Hloc_blk
  iclear Hprog Hall
  irevert Hshr_cells
  dsimp only [LLBC.Iris.shrValCells]
  erw [hadt.1 τ]
  dsimp only [mutex3SemAdtEntry]
  unfold mutex3AdtShr
  iintro ⟨%mid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk,
    ⟨%hmv, %hshr_aux, %hsend, %hsem, %hsync⟩, #HrdReg, #Hc_lk, Ho_lk, #Hc_m, Ho_m⟩
  injection hmv with hmid_eq; subst hmid_eq
  have hum : LLBC.Val.adtShr (mutexSpec τ) (.nat x) shrAux_in =
      LLBC.Val.adtShr (mutexSpec τ) (.nat x)
        (.prod (.nat cid_lk) (.prod (.nat γ_rd) (.prod (.nat γ_pk)
          (.prod (.nat γ_sh_lk) (.nat γ_m))))) := by
    rw [hshr_aux]
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  erw [cast_eq]
  dsimp only [mutex3LockFnOf]
  have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have hret_eq : (Nat × Nat) =
      LLBCSharp.EraseReturn (E := SpecE) (mutexLockSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.hasNonStaticMutBorrows,
      LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, LLBC.AdtSpec.model,
      LLBC.ModelTy.LeanTy, mutexGuardSpec, mutexSpec, hm_any, LLBCSharp.eraseTy]
  erw [wpWithFail_cast_ret _ hret_eq]
  dsimp only [mutex3LockCore]
  rw [wpWithFail_bind_eq]
  iintro Hwp
  imod (wpWith_mutex3_lock_unpack hm'
      (SpecCall.mk "mutex3" "lock_enter" [.adt "Mutex" (.nat mid_x)] (some (1, .bot τ))
        (.data (eraseTyData (toSymbolicTy τ))))
      rfl (Or.inl rfl) _ rfl) $$ Hwp with Hlock_req
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  irevert Hloc_blk
  dsimp only [mutex3LockExternOf, ExternFun.ofFnLean, mutexLockPLDeclOf, List.map,
    List.zip, List.zipWith, PL.Iris.ownBlocks, List.replicate]
  iintro ⟨Hbcas_sz, Hbcas_sl, _⟩
  icases (PL.Iris.pointsToSlice_singleton ⟨b_m, 0⟩ (.own 1) (.ptr a_m)).mp $$ Hbm_sl with Hbm_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cas, 0⟩ (.own 1) .bot).mp $$ Hbcas_sl with Hbcas_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  iapply (wp_callWrap_bind (lbs := [b_m, b_cas]) (retBlock := retBlock) (retSz := 1))
  dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand,
    PL.Iris.toRuntimePlace]
  rw [h_m, h_cas, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  let Φ_after : eraseDataTy (eraseTyData (toSymbolicTy τ)) → IProp GF :=
    fun r =>
      LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E
        ((mutex3LockExternOf τ hnb name).fnLeanFailPost i.Φ_fail i.Ψ_itree)
        (SpecE.call "mutexguard" "new"
          [.adt "Mutex" (.nat mid_x), toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) r)]
          (.data (.adt "MutexGuard" (.prod .nat .nat))) (some (1, .bot τ)))
        (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData (mutexLockSigOf τ name).toSymbolicStub
          (cast (by simp [LLBCSharp.EraseReturn, mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
            LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
            LLBCSharp.Ty.hasNonStaticMutBorrows,
            LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, LLBC.AdtSpec.model,
            LLBC.ModelTy.LeanTy, mutexGuardSpec, mutexSpec, hm_any, LLBCSharp.eraseTy]) res))))
  ihave Hspin : WP (PL.Iris.Expr.loop
      (.seq (.store (.val (.val [.ptr ⟨b_cas, 0⟩]))
          (.cas (.load (.val (.val [.ptr ⟨b_m, 0⟩])) 1)
            (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))))
        (.ite (.load (.val (.val [.ptr ⟨b_cas, 0⟩])) 1)
          (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))))
      (.seq (.store (.val (.val [.ptr ⟨b_cas, 0⟩]))
          (.cas (.load (.val (.val [.ptr ⟨b_m, 0⟩])) 1)
            (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int 1)]))))
        (.ite (.load (.val (.val [.ptr ⟨b_cas, 0⟩])) 1)
          (.val (.eff (.brk 0))) (.val (.eff (.cont 0)))))) @ st; E {{ w,
      ∃ (r : eraseDataTy (eraseTyData (toSymbolicTy τ)))
        (v : LLBC.Val) (hv : LLBCSharp.DataVal) (γt_src : LLBC.ThreadId)
        (vs_v : PL.PLVal) (mgid : _root_.Iris.GName),
        ⌜w = .val [.lit .unit] ∧ vs_v.length = τ.sizeof ∧
          LLBC.OwnPlainValTyLLBC τ v hv ∧
          LLBCSharp.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝ ∗
        (⟨b_m, 0⟩ ↦cell .ptr a_m) ∗
        (⟨b_cas, 0⟩ ↦cell PL.Cell.true) ∗
        (a_m.shift 1 ↦slice vs_v) ∗
        (LLBC.Iris.evalTySem lp.adtEnv τ).own γt_src v vs_v ∗
        _root_.Iris.CancelableInvariant.own γ_sh_lk q.half ∗
        _root_.Iris.CancelableInvariant.own γ_m q.half ∗
        mutex3Model mid_x (1 : _root_.Iris.Qp).half (hv, 1) ∗
        mutexGuardReg mgid (mid_x, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q) ∗
        mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
        mutexGuardModel mgid (1 : _root_.Iris.Qp).half hv ∗
        mutex3GuardToken γ_rd mgid ∗
        mutex3GuardToken γ_rd mgid ∗
        mutexPark γ_pk (1 : _root_.Iris.Qp).half q.half ∗
        Φ_after r }} $$ [Hbm_c Hbcas_c Ho_lk Ho_m Hlock_req]
  · iapply (wp_mutex3_spin_loop (st := st) (b_cas := b_cas)
      (τ := τ) (I_T := LLBC.Iris.evalTySem lp.adtEnv τ) hsub Φ_after)
      $$ Hc_lk Hc_m Hbm_c [Hbcas_c] Ho_lk Ho_m [Hlock_req]
    · iexists PL.Cell.bot; iexact Hbcas_c
    · icases Hlock_req with (Hau | Hsc)
      · ileft
        rw [mutex3LockAtomicSpec_enter]
        imod Hau with ⟨%hv_log, ⟨⟨%_, %hdt_log⟩, Hmod_log, Hlf_log⟩, Hclose_log⟩
        imodintro
        iexists hv_log
        isplitl []
        · ipureintro; exact hdt_log
        isplitl [Hmod_log]
        · iexact Hmod_log
        isplitl [Hlf_log]
        · iexact Hlf_log
        iintro %r %hr Hlf_done
        imod Hclose_log $$ %r [Hlf_done] with Hwp_new
        · isplitl []; · ipureintro; exact hr
          · iexact Hlf_done
        dsimp only [Φ_after, mutex3LockExternOf, ExternFun.ofFnLean, mid_x]
        imodintro
        iexact Hwp_new
      · iright
        icases Hsc with ⟨%idx, ⟨%_, #Hcu, Hou, HL⟩, Hpost_sc⟩
        iexists idx
        isplitl []
        · iexact Hcu
        iframe Hou HL
        iintro %r %hdt_r Hou' HP
        imod Hpost_sc $$ %r [Hou' HP] with Hwp_new
        · isplitl []; · ipureintro; exact hdt_r
          · iframe Hou' HP
        dsimp only [Φ_after, mutex3LockExternOf, ExternFun.ofFnLean, mid_x]
        imodintro
        iexact Hwp_new
  iapply _root_.Iris.wp_wand_r
  isplitl [Hspin]
  · iexact Hspin
  iintro %w ⟨%r, %v_v, %hv, %γt_src, %vs_v, %mgid, ⟨%hw, %hlen_v, %hplain_v, %hr_eq⟩,
      Hbm_c, Hbcas_c, Hsl_v, HI_v, Ho_lk_h, Ho_m_h, Hmod_own, #Hreg, Hmg1, Hmg2,
      Hrd1, Hrd2, Hpk_own, Hwp_new⟩
  subst hw
  iintro !>
  have hv_eq : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) r) = hv := by
    rw [toDataVal_dataToEraseTy, hr_eq]
  irevert Hwp_new; dsimp only [Φ_after]; rw [hv_eq]; iintro Hwp_new
  iapply _root_.Iris.fupd_wp
  imod (wpWith_mutexguard_unpack hm'
      (SpecCall.mk "mutexguard" "new" [.adt "Mutex" (.nat mid_x), hv] (some (1, .bot τ))
        (.data (.adt "MutexGuard" (.prod .nat .nat))))
      rfl
      { Idx := Unit,
        Pre := fun _ => iprop(True),
        Post := fun _ (p : Nat × Nat) =>
          iprop(⌜p.1 = mid_x⌝ ∗ mutexGuardModel p.2 (1 : _root_.Iris.Qp).half hv ∗
            mutexGuardCinvTok τ mid_x p.2) }
      (by simp [mutexGuardMagicSpec])) $$ Hwp_new with ⟨%_, _, Hpost_new⟩
  ispecialize Hpost_new $$ %(mid_x, mgid) [Hmg2 Hrd2]
  · isplitl []
    · ipureintro; rfl
    iframe Hmg2
    unfold mutexGuardCinvTok
    iexists γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q
    iframe Hreg HrdReg Hrd2 Hc_lk Hc_m
  imod Hpost_new with HΨ
  imodintro
  pl_steps
  iintro !>
  let ownAux_g : LLBC.ModelVal :=
    .prod (.nat γ_rd) (.prod (.nat γ_pk) (.prod (.nat γ_sh_lk) (.prod (.nat γ_m) (.nat cid_lk))))
  let v_ret_llbc : LLBC.Val :=
    .adt (mutexGuardSpec 0 τ) (.prod (.nat x) (.nat mgid)) ownAux_g [.ptr a_m]
  let hv_ret : DataVal := .adt "MutexGuard" (.prod (.nat x) (.nat mgid))
  have htm_ret : TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret := by
    rw [hi_fd]
    refine .adt rfl ?_ ?_ (by simp [mutexGuardSpec_sizeof])
    · exact LLBC.AdtSpec.EqUpToRegions.refl _
    · dsimp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBC.toModelVal, LLBC.AdtSpec.model, mutexGuardSpec]
      exact .prod (.nat x) (.nat mgid)
  have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
    simp [hi_fd, mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
      LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, mutexSpec, hm_any]
  have hproj_sig : i.fd.hasProjSig = Bool.true := by
    rw [hi_fd]
    simp [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      LLBCSharp.Ty.hasProjTy, toSymbolicTy, mutexGuardSpec, LLBC.AdtSpec.regionArgs]
  have hlen_vs_ret : ([PL.Cell.ptr a_m] : PL.PLVal).length = i.fd.retTy.sizeof := by
    simp [hi_fd, mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.sizeof, mutexGuardSpec_sizeof]
  have hlen_v_ret : v_ret_llbc.sizeof = i.fd.retTy.sizeof := by
    rw [hi_fd]
    simp [v_ret_llbc, LLBC.Val.sizeof, mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
      toSymbolicTy, LLBCSharp.Ty.sizeof, mutexGuardSpec_sizeof]
  unfold LLBCSharp.IrisWP.funSpecPost
  simp only [hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut_sig, hproj_sig,
    Bool.false_eq_true, ↓reduceIte]
  iexists v_ret_llbc, hv_ret, [], []
  isplitl []
  · ipureintro
    refine ⟨hlen_vs_ret, rfl, rfl, hlen_v_ret, htm_ret, rfl, ?_⟩
    rw [hi_fd]
    dsimp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.IrisWP.llbcShrLeaves]
    simp
    exact .nil
  isplitl [Hsl_v HI_v Ho_lk_h Ho_m_h Hmod_own Hmg1 Hrd1 Hpk_own]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; exact ⟨rfl, by simp [mutexGuardSpec_sizeof]⟩
    erw [hadt.2 0 τ]
    isplitl []; · ipureintro; simp [mutexGuardSpec_sizeof]
    unfold mutexGuardSemAdtEntry mutexGuardAdtOwn
    iexists x, mgid, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q, v_v, hv, hv, vs_v
    isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, hlen_v, hplain_v, hsend, hsem, hsync⟩
    iframe Hsl_v Ho_lk_h Ho_m_h Hmod_own Hreg Hmg1 Hrd1 Hpk_own
    iapply (hsem hv v_v vs_v γt_src γt hplain_v) $$ HI_v
  isplitl []
  · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
  isplitl [HΨ]
  · have hwrap := UnsafeAutomation.wrapReturnData_eq_of_noMut (E := SpecE)
        (mutexLockSigOf τ name).toSymbolicStub
        (by simp [mutexLockSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, mutexSpec, hm_any])
        (x, mgid)
    dsimp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal,
      LLBC.toModelVal, LLBC.AdtSpec.model, LLBC.AdtSpec.name, mutexGuardSpec] at hwrap
    irevert HΨ; erw [hwrap]; dsimp only [LLBC.AdtSpec.name, hv_ret]; iintro HΨ; imodintro; iexact HΨ
  · rw [hi_fd]
    dsimp only [mutex3LockExternOf, ExternFun.ofFnLean]
    have hreg0 : (mutexLockSigOf τ name).toSymbolicStub.regions = [0] := rfl
    rw [hreg0, List.map_singleton, List.zip_cons_cons, List.zip_nil_left]
    iapply BI.BigSepL.bigSepL_singleton.mpr
    dsimp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBC.FunSig.emitBack, Bool.not_false]
    have hτ_hb : τ.hasBorrows = Bool.false := by
      simpa [LLBCSharp.toSymbolicTy_hasBorrows] using hnb
    have hgb_τ : LLBCSharp.giveBackDataTyLLBC? [0] τ = none :=
      giveBackDataTyLLBC?_none_of_hasBorrows_false [0] τ hτ_hb
    ihave Hrec_wand :=
      mutex3_lock_proj_recover (γt := γt) hsub (hadt.1 τ) (hadt.2 0 τ)
        (ownAux_g := ownAux_g) (mid := mid_x)
        (u_m := LLBC.Val.adtShr (mutexSpec τ) (.nat mid_x) shrAux_in) (F_m := F_m) $$
        Haddr HrdReg Hreg Hc_lk Hc_m [] Hrem
    · ipureintro; exact ⟨hum, hsend, hsem, hsync⟩
    irevert Hrec_wand; dsimp only [mutexGuardSpec, mutexSpec, mid_x]; iintro Hrec_wand
    unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
    rw [hx_shr, ha_llbcs]
    dsimp only [v_ret_llbc, List.zip, List.zipWith, List.flatMap, List.flatten, List.map]
    simp only [toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
      LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
      LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
      List.zipWith_cons_cons, List.zipWith_nil_left,
      List.map_cons, List.map_nil, List.append, List.append_nil,
      LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBC.AdtSpec.containsRegion,
      mutexGuardSpec, mutexSpec, giveBackDataTy?, LLBCSharp.combineAdtBackTys,
      LLBCSharp.giveBackDataTyList?, hgb_τ, LLBCSharp.combinePairBackTy,
      Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_true, ↓reduceIte,
      Option.isSome_none, Bool.false_eq_true, beq_self_eq_true, List.elem_cons,
      List.isEmpty_cons, List.filter, List.zip, List.foldl]
    isplit
    · iintro _ ⟨_, Hproj_in⟩
      imod Hrec_wand $$ Hproj_in with Hbag
      imodintro; isplitl [Hbag]; · iexact Hbag
      · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial
    · iintro %loanHVs %Φ_fail %Ψ %hlen_lh Hwp_u ⟨_, _, _, Hproj_in⟩
      have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
      subst hnil
      irevert Hwp_u
      dsimp only [LLBCSharp.IrisWP.unitBackITree]
      unfold wpMWithFail
      rw [wpWithFail_ret]
      iintro Hfupd_Ψ
      imod Hfupd_Ψ with HΨ_u
      imod Hrec_wand $$ Hproj_in with Hbag
      imodintro
      iexists []
      isplitl []; · ipureintro; rfl
      iframe HΨ_u Hbag
      isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.length, List.take]; ipureintro; trivial
      isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.length, List.drop]; ipureintro; trivial
      · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial

/-! ### `guard_drop`, `guard_deref_mut`, & `guard_deref` Soundness -/

private theorem singletonGuardMap_delete_eq (mgid : _root_.Iris.GName) :
    _root_.Iris.Std.PartialMap.delete (M := NatMapF) (singletonGuardMap mgid) mgid =
      (_root_.Iris.Std.PartialMap.empty : NatMapF Unit) := by
  apply (_root_.Iris.Std.LawfulPartialMap.equiv_iff_eq (M := NatMapF)).mp
  intro k
  by_cases hk : k = mgid
  · subst hk
    rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_eq (M := NatMapF) rfl,
      singletonGuardMap_get_empty]
  · rw [_root_.Iris.Std.LawfulPartialMap.get?_delete_ne (M := NatMapF) (Ne.symm hk)]
    dsimp only [singletonGuardMap]
    rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := NatMapF) (Ne.symm hk)]

private theorem tyMatches_adt_guard_inv {ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {v : LLBC.Val} {x : Nat × Nat}
    (h : TyMatchesLLBC (.adt (mutexGuardSpec ρ τ)) v
      (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ρ' : LLBC.RegionVar) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .adt (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux vs ∧
      vs.length = (mutexGuardSpec ρ' τ).sizeof := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | adt _ heq _ hlen =>
    obtain ⟨ρ', rfl⟩ := mutexGuardSpec_eq_of_eqUpToRegions ht_nr heq
    exact ⟨ρ', _, _, rfl, hlen⟩

private theorem tyMatches_mutProj_guard_inv {ρ_m ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {v : LLBC.Val} {x : Nat × Nat}
    (h : TyMatchesLLBC (.refMut ρ_m (.adt (mutexGuardSpec ρ τ))) v
      (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ℓ : LLBC.Loan) (ρ' : LLBC.RegionVar) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .borrowMut ℓ (.adt (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux vs) ∧
      vs.length = (mutexGuardSpec ρ' τ).sizeof := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | mutProj _ _ hsym =>
    cases hsym with
    | adt heq _ hlen _ =>
      obtain ⟨ρ', rfl⟩ := mutexGuardSpec_eq_of_eqUpToRegions ht_nr heq
      exact ⟨_, ρ', _, _, rfl, hlen⟩

private theorem symTyMatchesShr_adt_guard_inv {ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {u : LLBC.Val} {x : Nat × Nat}
    (h : LLBCSharp.IrisWP.SymTyMatchesShr (.adt (mutexGuardSpec ρ τ)) u
      (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ρ' : LLBC.RegionVar) (shrAux : LLBC.ModelVal),
      u = .adtShr (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) shrAux := by
  cases h with
  | adt heq _ _ =>
    obtain ⟨ρ', rfl⟩ := mutexGuardSpec_eq_of_eqUpToRegions ht_nr heq
    exact ⟨ρ', _, rfl⟩

private theorem cast_tuple_pair {α : Type} (h : α = (Nat × Nat)) (args : α) :
    args = cast h.symm (cast h args) := by
  subst h; rfl

theorem guardDrop_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_nr : llbcTyHasNoRegions τ = Bool.true := by rfl)
    {name : String} (hfind_sem : lp.fnEnv name = some (guardDropExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (guardDropExternOf τ hnb name) := by
  intro _ hm
  refine externFnBodySound_of_fnLean (ef := guardDropExternOf τ hnb name)
    (fLean := guardDropFnOf τ hnb name) hfind_sem rfl ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [guardDropExternOf, ExternFun.ofFnLean, guardDropSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_g, hvs_g⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_g, hv_g⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [guardDropExternOf, ExternFun.ofFnLean, guardDropSigOf, LLBC.FunSig.toSymbolicStub] using hl_llbc)
  have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have h_tys : (guardDropExternOf τ hnb name).sig.toSymbolicStub.params.map Prod.snd =
      [.adt (mutexGuardSpec 0 τ)] := by
    simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, mutexGuardSpec]
  let x : Nat × Nat := cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_tuple_pair (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))] := by
    rw [hargs_eq, hargs_cast]
    have hx : ∀ (ts : List LLBCSharp.Ty) (hts : ts = [.adt (mutexGuardSpec 0 τ)]) (x' : Nat × Nat),
        LLBCSharp.toDataTuple ts (cast (congrArg LLBCSharp.EraseTuple hts).symm x') =
          [.adt "MutexGuard" (.prod (.nat x'.1) (.nat x'.2))] := by
      intro ts hts x'; subst hts; rfl
    exact hx _ h_tys x
  rw [hv_g, hhvs_eq] at htm hshr
  simp only [guardDropExternOf, ExternFun.ofFnLean, guardDropSigOf, LLBC.FunSig.toSymbolicStub,
    toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    obtain ⟨ρ', ownAux_g, vs_g', hv_g_eq, _⟩ := tyMatches_adt_guard_inv ht_nr htm₀
    subst hv_g_eq
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    have hshr_nil : i.shrArgs = [] := LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hshr
    letI := (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).timeless_own
    iintro #Hprog #Hall Hargs _ Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    iclear Hprog Hall
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_g, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_g] using hlen_pb)
    rcases localBlocks' with _ | _ <;> simp [guardDropPLDeclOf] at hlen_lb
    have h_g : calleeEnv "g" = some b_g := by simpa [guardDropPLDeclOf] using henv "g"
    have h_ret : calleeEnv "ret" = some retBlock := by simpa [guardDropPLDeclOf] using henv "ret"
    irevert Hargs
    rw [hvs_g, hv_g]
    dsimp only [List.zip, List.zipWith]
    iintro Hargs
    icases BI.BigSepL.bigSepL_singleton.mp $$ Hargs with ⟨_, Hown_g⟩
    have hadt_g :
        LLBC.Iris.ownVal (GF := GF) γt
            (.adt (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux_g vs_g') vs_g ⊢
          ⌜vs_g = vs_g'⌝ ∗
          mutexGuardAdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt
            (.prod (.nat x.1) (.nat x.2)) ownAux_g vs_g' := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      erw [hadt.2 ρ' τ]
      dsimp only [mutexGuardSemAdtEntry]
      iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
      isplitl []; · ipureintro; exact hvs
      · iexact Hadt
    icases hadt_g $$ Hown_g with ⟨%hvs_eq, Hadt⟩
    subst hvs_eq
    irevert Hadt
    unfold mutexGuardAdtOwn
    iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m,
      %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs_m, %hlen_v, %hplain_v, %hsend_T, %hsem_T, %hsync_T⟩,
      Hsl_v, HI_v, Ho_lk_h, Ho_m_h, Hmod_g, #Hreg, Hmg_g, Hrd_g, Hpk_g⟩
    injection hmv with hm1 hm2
    injection hm1 with hmid_eq; injection hm2 with hmgid_eq
    subst hmid_eq hmgid_eq hvs_m haux
    irevert Hblocks
    simp only [List.cons_append, List.nil_append]
    rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbg_sz, Hbg_sl, _⟩
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    have hwp_rw : guardDropFnOf τ hnb name args =
        guardDropFnOf τ hnb name (cast (congrArg LLBCSharp.EraseTuple h_tys).symm x) := by
      rw [hargs_cast]; rfl
    rw [hwp_rw]
    erw [cast_eq]
    dsimp only [guardDropFnOf]
    have hret_eq : Unit =
        LLBCSharp.EraseReturn (E := SpecE) (guardDropSigOf τ name).toSymbolicStub := by
      simp [LLBCSharp.EraseReturn, guardDropSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.hasNonStaticMutBorrows,
        LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_any]
    erw [wpWithFail_cast_ret _ hret_eq]
    dsimp only [guardDropCore]
    rw [wpWithFail_bind_eq]
    iintro Hwp
    imod (wpWith_mutexguard_unpack hm'
        (SpecCall.mk "mutexguard" "drop" [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))]
          (some (1, .bot τ)) (.data (eraseTyData (toSymbolicTy τ))))
        rfl
        { Idx := DataVal,
          Pre := fun hv =>
            iprop(mutexGuardModel x.2 (1 : _root_.Iris.Qp).half hv ∗ mutexGuardCinvTok τ x.1 x.2),
          Post := fun hv r => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝) }
        (by simp [mutexGuardMagicSpec]; rfl))
        $$ Hwp with ⟨%hv_spec, ⟨Hmg_cli, Htok⟩, Hpost_drop⟩
    icases mutexGuardModel_agree $$ Hmg_g Hmg_cli with %heq_hv
    subst heq_hv
    icases mutexGuardCinvTok_agree $$ Htok Hreg with
      ⟨#HrdReg, Hrd_cli, #Hc_lk, #Hc_m⟩
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_v hv_cur := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_v
    obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost_drop $$ %z_cur []
    · ipureintro; exact hz_cur
    imod Hpost_drop with Hwp_exit
    have hv_z : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_cur) = hv_cur := by
      rw [toDataVal_dataToEraseTy]; exact hz_cur
    irevert Hwp_exit; rw [hv_z]; iintro Hwp_exit
    imod (wpWith_mutex3_lock_unpack hm'
        (SpecCall.mk "mutex3" "lock_exit" [.adt "Mutex" (.nat x.1), hv_cur]
          (some (1, .bot τ)) (.data .unit))
        rfl (Or.inr rfl) _ rfl) $$ Hwp_exit with Hexit_choice
    imodintro
    iapply LLBC.Iris.lwp_of_wp
    iapply _root_.Iris.wp_fupd
    dsimp only [guardDropExternOf, ExternFun.ofFnLean, guardDropPLDeclOf, List.replicate]
    icases (PL.Iris.pointsToSlice_singleton ⟨b_g, 0⟩ (.own 1) (.ptr a_m)).mp $$ Hbg_sl with Hbg_c
    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
    iapply (wp_callWrap_bind (lbs := [b_g]) (retBlock := retBlock) (retSz := 1))
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand,
      PL.Iris.toRuntimePlace]
    rw [h_g, h_ret]
    dsimp only
    iapply PL.Iris.wp_seq
    have hstore_eq :
        ((PL.Iris.Expr.val (PL.Iris.RtVal.val [.ptr ⟨b_g, 0⟩])).load 1).atomicStore
            (.val (.val [.lit (.int 0)])) =
          (PL.Iris.EctxItem.atomicStorePtrCtx (.val (.val [.lit (.int 0)]))).fillItem
            ((PL.Iris.Expr.val (PL.Iris.RtVal.val [.ptr ⟨b_g, 0⟩])).load 1) := rfl
    rw [hstore_eq]
    iapply (PL.Iris.wp_bind_fillItem (.atomicStorePtrCtx (.val (.val [.lit (.int 0)]))))
    iapply (PL.Iris.wp_load_cell (addr := ⟨b_g, 0⟩) (dq := .own 1) (c := .ptr a_m)) $$ Hbg_c
    iintro !> Hbg_c
    dsimp only [PL.Iris.EctxItem.fillItem]
    let Φ_exit : PL.Iris.RtVal → IProp GF := fun w => iprop(
      ⌜w = .val [.lit .unit]⌝ ∗
      _root_.Iris.CancelableInvariant.own γ_sh_lk q_m ∗
      _root_.Iris.CancelableInvariant.own γ_m q_m ∗
      i.Ψ_itree (.inl (LLBCSharp.wrapReturnData (guardDropSigOf τ name).toSymbolicStub
        (cast (by simp [LLBCSharp.EraseReturn, guardDropSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.hasNonStaticMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_any]) ()))))
    iapply (_root_.Iris.wp_wand_r (Φ := Φ_exit))
    isplitr [Hbg_sz Hbg_c Hret_sz Hret_c]
    · iapply (_root_.Iris.wp_atomic (E1 := E)
        (E2 := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ x.1)) \ ↑(LLBC.Iris.pcellN .@ cid_lk)))
      imod (mutex3_cinvs_lk_acc (τ := τ) (I_T := LLBC.Iris.evalTySem lp.adtEnv τ) hsub) $$
          Hc_lk Ho_lk_h Hc_m Ho_m_h with ⟨%lk_val, Ho_m_h, Hcell_lk, Hbody, Hclose_lk⟩
      by_cases hlk : lk_val = 0
      · subst hlk
        simp only [↓reduceIte]
        icases Hbody with ⟨%_, %_, %_, %_, %_, -, -, -, -, -, -, Hpk_u⟩
        iexfalso
        iapply (mutexPark_gt_one_false (by
          have : (1 : _root_.Iris.Qp).val = 1 := rfl
          have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
          grind)) $$ Hpk_u Hpk_g
      · simp only [hlk, ↓reduceIte]
        icases Hbody with ⟨%hlk1, (Hlk | Hleak)⟩
        · subst hlk1
          icases Hlk with ⟨%mgid_lk, %hv_orig_lk, %q_lk, Hmod_lk, Hlf_lk, Hrd_map, Hpk_lk, Ho_lk_lk, Ho_m_lk⟩
          icases _root_.Iris.ghost_map_lookup $$ Hrd_map Hrd_g with %hlook
          have hmg_eq : x.2 = mgid_lk := singletonGuardMap_get_some hlook
          subst hmg_eq
          icases mutex3Model_agree $$ Hmod_lk Hmod_g with %heq_m
          injection heq_m with heq_hv _
          subst heq_hv
          imod (mutex3Model_update (by rw [_root_.Iris.Qp.half_add_half]) (hv_cur, 0)) $$
            Hmod_lk Hmod_g with ⟨Hmod_u1, Hmod_u2⟩
          icases mutexPark_agree $$ Hpk_g Hpk_lk with %hq_pk
          imod (mutexPark_unpark (q_idle := 1)) $$ Hpk_g Hpk_lk with Hpk_full
          have hfrac := (_root_.Iris.ghost_map_elem_fractional (GF := GF) (H := NatMapF)
            γ_rd x.2 ()).fractional (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half
          rw [_root_.Iris.Qp.half_add_half] at hfrac
          ihave Hrd_full : (γ_rd ↪◯MAP[x.2] ()) $$ [Hrd_g Hrd_cli]
          · iapply hfrac.mpr; iframe Hrd_g Hrd_cli
          imod (_root_.Iris.ghost_map_delete x.2 ()) $$ Hrd_map Hrd_full with Hrd_empty
          irevert Hrd_empty; rw [singletonGuardMap_delete_eq x.2]; iintro Hrd_empty
          icases Hexit_choice with (Hau_exit | Hsc_exit)
          · rw [mutex3LockAtomicSpec_exit]
            have hsub_sync : E \ ↑LLBC.Iris.syncN ⊆
                (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ x.1)) \ ↑(LLBC.Iris.pcellN .@ cid_lk) := by
              intro z hz
              rcases _root_.Iris.Std.LawfulSet.mem_diff.mp hz with ⟨hzE, hzS⟩
              refine _root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨_root_.Iris.Std.LawfulSet.mem_diff.mpr ⟨hzE, ?_⟩, ?_⟩
              · intro hzm; exact hzS (libSyncN_sub_syncN_idx 0 x.1 z hzm)
              · intro hzp; exact hzS (LLBC.Iris.pcellN_cid_sub_syncN cid_lk z hzp)
            iapply (_root_.Iris.wp_atomic
              (E1 := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ x.1)) \ ↑(LLBC.Iris.pcellN .@ cid_lk))
              (E2 := ∅))
            imodintro
            imod fupd_mask_subseteq hsub_sync with Hback_sync
            imod Hau_exit with ⟨%_, ⟨%hdt_cur, Hlf_cli⟩, Hclose_exit⟩
            imod (mutex3LockFlag_update (by rw [_root_.Iris.Qp.half_add_half]) false) $$
              Hlf_lk Hlf_cli with ⟨Hlf_u1, Hlf_u2⟩
            imodintro
            iapply (PL.Iris.wp_atomic_store (addr := a_m) (old_c := .lit (.int 1)) (c := .lit (.int 0)))
              $$ Hcell_lk
            iintro !> Hcell_lk'
            imod Hclose_exit $$ %() [Hmod_u2 Hlf_u2] with Hfupd_Ψ
            · dsimp only; iframe Hmod_u2 Hlf_u2
            imod Hback_sync
            imodintro
            imod Hclose_lk $$ %0 Hcell_lk' [Hsl_v HI_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full] with Ho_lk_h'
            · simp only [↓reduceIte]
              iexists v_v, hv_cur, γt, vs_v, 1
              isplitl []; · ipureintro; exact ⟨hlen_v, hplain_v⟩
              iframe Hsl_v HI_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full
            imod Hfupd_Ψ with HΨ
            irevert Ho_lk_lk Ho_m_lk; rw [← hq_pk]; iintro Ho_lk_lk Ho_m_lk
            icombine_half Ho_lk_h' Ho_lk_lk as Ho_lk_full
            icombine_half Ho_m_h Ho_m_lk as Ho_m_full
            imodintro
            dsimp only [Φ_exit]
            isplitl []; · ipureintro; rfl
            iframe Ho_lk_full Ho_m_full HΨ
          · icases Hsc_exit with ⟨%idx, ⟨%_, #Hcu, Hou, HP_new⟩, Hpost_sc⟩
            have hsub_u := userAmgN_sub_diff_mutex3 hsub x.1 cid_lk
            haveI := scopeMutexBody3_timeless x.1 idx.P idx.L_inv idx.hp_tl idx.hl_tl
            imod (_root_.Iris.CancelableInvariant.acc hsub_u) $$ Hcu Hou with ⟨>Hbody_u, Hou', Hclose_u⟩
            iunfold scopeMutexBody3 at Hbody_u
            icases Hbody_u with (Hleft | Hright)
            · icases Hleft with ⟨%hv_u, Hlf_u, _⟩
              icases mutex3LockFlag_agree $$ Hlf_lk Hlf_u with %habs
              cases habs
            · icases Hright with ⟨Hlf_u, HL_old⟩
              imod (mutex3LockFlag_update (by rw [_root_.Iris.Qp.half_add_half]) false) $$
                Hlf_lk Hlf_u with ⟨Hlf_u1, Hlf_u2⟩
              imod Hclose_u $$ [Hlf_u2 Hmod_u2 HP_new] with -
              · inext
                unfold scopeMutexBody3
                ileft
                iexists hv_cur
                iframe Hlf_u2 Hmod_u2 HP_new
              imodintro
              iapply (PL.Iris.wp_atomic_store (addr := a_m) (old_c := .lit (.int 1)) (c := .lit (.int 0)))
                $$ Hcell_lk
              iintro !> Hcell_lk'
              imod Hclose_lk $$ %0 Hcell_lk' [Hsl_v HI_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full] with Ho_lk_h'
              · simp only [↓reduceIte]
                iexists v_v, hv_cur, γt, vs_v, 1
                isplitl []; · ipureintro; exact ⟨hlen_v, hplain_v⟩
                iframe Hsl_v HI_v Hmod_u1 Hlf_u1 Hrd_empty Hpk_full
              imod Hpost_sc $$ %() [Hou' HL_old] with HΨ
              · iframe Hou' HL_old
              irevert Ho_lk_lk Ho_m_lk; rw [← hq_pk]; iintro Ho_lk_lk Ho_m_lk
              icombine_half Ho_lk_h' Ho_lk_lk as Ho_lk_full
              icombine_half Ho_m_h Ho_m_lk as Ho_m_full
              imodintro
              dsimp only [Φ_exit]
              isplitl []; · ipureintro; rfl
              iframe Ho_lk_full Ho_m_full HΨ
        · icases Hleak with ⟨%_, %_, %_, %_, %_, %_, -, -, -, -, -, -, -, Hpk_l⟩
          iexfalso
          iapply (mutexPark_gt_one_false (by
            have : (1 : _root_.Iris.Qp).val = 1 := rfl
            have : ((1 : _root_.Iris.Qp).half).val = 1 / 2 := _root_.Iris.Qp.val_half 1
            grind)) $$ Hpk_l Hpk_g
    · iintro %w ⟨%hw, Ho_lk_full, Ho_m_full, HΨ⟩
      subst hw
      dsimp only
      pl_steps
      iintro !>
      have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
        simp [hi_fd, guardDropSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasMutSignature, toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
          LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_any]
      have hproj_sig : i.fd.hasProjSig = Bool.true := by
        rw [hi_fd]
        simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
          LLBCSharp.Ty.hasProjTy, toSymbolicTy, mutexGuardSpec, LLBC.AdtSpec.hasBorrows]
      have htm_ret : TyMatchesLLBC i.fd.retTy (.lit .unit) (.lit .unit) := by
        rw [hi_fd]; exact .plain rfl (.unit)
      unfold LLBCSharp.IrisWP.funSpecPost
      simp only [hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut_sig, hproj_sig,
        Bool.false_eq_true, ↓reduceIte]
      iexists (.lit .unit), (.lit .unit), [], []
      isplitl []
      · ipureintro
        refine ⟨by rw [hi_fd]; rfl, rfl, rfl, by rw [hi_fd]; rfl, htm_ret, rfl, ?_⟩
        rw [hi_fd]; exact .nil
      isplitl []
      · simp [LLBC.Iris.ownVal, LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
        ipureintro; trivial
      isplitl []
      · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
      isplitl [HΨ]
      · have hwrap := UnsafeAutomation.wrapReturnData_eq_of_noMut (E := SpecE)
            (guardDropSigOf τ name).toSymbolicStub
            (by simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub,
              LLBCSharp.FunDecl.hasMutSignature, toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
              LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_any])
            ()
        dsimp only [guardDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
        irevert HΨ; erw [hwrap]; iintro $
      · rw [hi_fd]
        dsimp only [guardDropExternOf, ExternFun.ofFnLean]
        have hreg0 : (guardDropSigOf τ name).toSymbolicStub.regions = [0] := rfl
        rw [hreg0, List.map_singleton, List.zip_cons_cons, List.zip_nil_left]
        iapply BI.BigSepL.bigSepL_singleton.mpr
        dsimp only [guardDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.FunSig.emitBack, Bool.not_false]
        have heq_s_g : LLBC.AdtSpec.EqUpToRegions (mutexGuardSpec ρ' τ) (mutexGuardSpec 0 τ) :=
          .mk (by rfl) (.cons (.refl τ) .nil)
        ihave Hproj_dropped :
            LLBCSharp.IrisWP.concreteProjShr γt 0
              [(LLBCSharp.Ty.adt (mutexGuardSpec 0 τ),
                LLBC.Val.adt (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2))
                  (.prod (.nat γ_rd) (.prod (.nat γ_pk) (.prod (.nat γ_sh_lk) (.prod (.nat γ_m) (.nat cid_lk)))))
                  [.ptr a_m])]
            $$ [Ho_lk_full Ho_m_full]
        · unfold LLBCSharp.IrisWP.concreteProjShr LLBCSharp.IrisWP.ProjResShr
          rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
          rw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 τ) = [0] from rfl]
          dsimp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels]
          simp only [List.isEmpty_cons, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          isplitl [Ho_lk_full Ho_m_full]
          · isplitl []
            · ipureintro; exact heq_s_g
            · unfold LLBCSharp.IrisWP.adtProjListShr
              rw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (mutexGuardSpec 0 τ) = [0] from rfl]
              iapply BI.BigSepL.bigSepL_singleton.mpr
              erw [hadt.2 ρ' τ]
              dsimp only [mutexGuardSemAdtEntry]
              unfold mutexGuardAdtProj
              simp only [beq_self_eq_true, ↓reduceIte]
              ileft
              iexists x.1, x.2, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m
              isplitl []; · ipureintro; simp
              iframe Hreg Ho_lk_full Ho_m_full
          · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial
        have hτ_hb : τ.hasBorrows = Bool.false := by
          simpa [LLBCSharp.toSymbolicTy_hasBorrows] using hnb
        have hgb_τ : LLBCSharp.giveBackDataTyLLBC? [0] τ = none :=
          giveBackDataTyLLBC?_none_of_hasBorrows_false [0] τ hτ_hb
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
        rw [hv_g, hshr_nil]
        dsimp only [List.zip, List.zipWith, List.flatMap, List.flatten, List.map]
        simp only [toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
          LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
          LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
          List.zipWith_cons_cons, List.zipWith_nil_left,
          List.map_nil, List.append, List.append_nil,
          LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBC.AdtSpec.containsRegion,
          mutexGuardSpec, giveBackDataTy?, LLBCSharp.combineAdtBackTys,
          LLBCSharp.giveBackDataTyList?, hgb_τ, LLBCSharp.combinePairBackTy,
          Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_true, ↓reduceIte,
          Option.isSome_none, Bool.false_eq_true,
          beq_self_eq_true, List.elem_cons, List.isEmpty_cons, List.filter, List.zip, List.foldl]
        isplit
        · iintro _ _
          imodintro
          isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
          · iexact Hproj_dropped
        · iintro %loanHVs %Φ_fail %Ψ %hlen_lh Hwp_u _
          have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
          subst hnil
          irevert Hwp_u
          dsimp only [LLBCSharp.IrisWP.unitBackITree]
          unfold wpMWithFail
          rw [wpWithFail_ret]
          iintro Hfupd_Ψ
          imod Hfupd_Ψ with HΨ_u
          imodintro
          iexists []
          isplitl []; · ipureintro; rfl
          iframe HΨ_u Hproj_dropped
          isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.length, List.take]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.length, List.drop]; ipureintro; trivial
          · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial

private theorem eraseReturn_twoRegions {E : LeanDev.ITree.Effect} {fd : LLBCSharp.FunDecl}
    {ρ₀ ρ₁ : LLBC.RegionVar} (hm : fd.hasNonStaticMutSignature = Bool.true) (hr : fd.regions = [ρ₀, ρ₁])
    {in₀ out₀ in₁ out₁ : List LLBCSharp.DataTy}
    (hin₀ : fd.retTy.mutBorrowDataTysAt ρ₀ = in₀) (hout₀ : fd.backOutDataTysAt ρ₀ = out₀)
    (hin₁ : fd.retTy.mutBorrowDataTysAt ρ₁ = in₁) (hout₁ : fd.backOutDataTysAt ρ₁ = out₁) :
    LLBCSharp.EraseReturn E fd =
      (LLBCSharp.eraseTy fd.retTy ×
        LLBCSharp.EraseBackClosure E in₀ out₀ ×
        LLBCSharp.EraseBackClosure E in₁ out₁) := by
  simp [LLBCSharp.EraseReturn, hm, hr, LLBCSharp.EraseBackTuple, hin₀, hout₀, hin₁, hout₁]

private theorem prod_heq_fst_snd_mg {A B A' B' : Type} (hA : A = A') (hB : B = B')
    {p : A × B} {q : A' × B'} (h : HEq p q) : HEq p.1 q.1 ∧ HEq p.2 q.2 := by
  subst hA hB; cases eq_of_heq h; exact ⟨HEq.rfl, HEq.rfl⟩

private theorem wrapBackTuple_pair_aux {E : LeanDev.ITree.Effect}
    (fd : LLBCSharp.FunDecl) {ρ₀ ρ₁ : LLBC.RegionVar}
    (hr : fd.regions = [ρ₀, ρ₁]) (b : LLBCSharp.EraseBackTuple E fd fd.regions)
    (b₀ : LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.backOutDataTysAt ρ₀))
    (b₁ : LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ₁) (fd.backOutDataTysAt ρ₁))
    (hb : HEq b (b₀, b₁)) :
    LLBCSharp.wrapBackTuple fd fd.regions b =
      [LLBCSharp.wrapBackClosure _ _ b₀, LLBCSharp.wrapBackClosure _ _ b₁] := by
  revert b hb; rw [hr]; intro b hb; cases hb; rfl

private theorem wrapReturnData_mut_pair_eq {E : LeanDev.ITree.Effect} (fd : LLBCSharp.FunDecl)
    {ρ₀ ρ₁ : LLBC.RegionVar} (hm : fd.hasNonStaticMutSignature = Bool.true) (hr : fd.regions = [ρ₀, ρ₁])
    {in₀ out₀ in₁ out₁ : List LLBCSharp.DataTy}
    (hin₀ : fd.retTy.mutBorrowDataTysAt ρ₀ = in₀) (hout₀ : fd.backOutDataTysAt ρ₀ = out₀)
    (hin₁ : fd.retTy.mutBorrowDataTysAt ρ₁ = in₁) (hout₁ : fd.backOutDataTysAt ρ₁ = out₁)
    (x : LLBCSharp.eraseTy fd.retTy)
    (b₀ : LLBCSharp.EraseBackClosure E in₀ out₀)
    (b₁ : LLBCSharp.EraseBackClosure E in₁ out₁) :
    LLBCSharp.wrapReturnData (E := E) fd
      (cast (eraseReturn_twoRegions (E := E) hm hr hin₀ hout₀ hin₁ hout₁).symm (x, b₀, b₁)) =
      (LLBCSharp.toDataVal fd.retTy x,
        [LLBCSharp.wrapBackClosure in₀ out₀ b₀, LLBCSharp.wrapBackClosure in₁ out₁ b₁]) := by
  subst hin₀; subst hout₀; subst hin₁; subst hout₁
  have hcond : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true := by simp [hm, hr]
  unfold LLBCSharp.wrapReturnData
  simp only [hcond, ↓reduceDIte]
  have hpair :
      cast (show LLBCSharp.EraseReturn E fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple E fd fd.regions) from
          by simp [LLBCSharp.EraseReturn, hcond])
        (cast (eraseReturn_twoRegions (E := E) hm hr rfl rfl rfl rfl).symm (x, b₀, b₁)) ≍
          (x, b₀, b₁) :=
    (cast_heq _ _).trans (cast_heq _ _)
  have hfst :
      (cast (show LLBCSharp.EraseReturn E fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple E fd fd.regions) from
          by simp [LLBCSharp.EraseReturn, hcond])
        (cast (eraseReturn_twoRegions (E := E) hm hr rfl rfl rfl rfl).symm (x, b₀, b₁))).1 = x :=
    eq_of_heq (prod_heq_fst_snd_mg rfl (by rw [hr]) hpair).1
  have hsnd :
      HEq
        (cast (show LLBCSharp.EraseReturn E fd =
            (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTuple E fd fd.regions) from
            by simp [LLBCSharp.EraseReturn, hcond])
          (cast (eraseReturn_twoRegions (E := E) hm hr rfl rfl rfl rfl).symm (x, b₀, b₁))).2 (b₀, b₁) :=
    (prod_heq_fst_snd_mg rfl (by rw [hr]) hpair).2
  rw [hfst]
  congr 1
  exact wrapBackTuple_pair_aux fd hr _ b₀ b₁ hsnd

private theorem eraseBackRegionNested_twoRegions_guard (τ : LLBC.Ty)
    (_hnb : (toSymbolicTy τ).hasBorrows = Bool.false) (name : String) :
    let fd := (guardDerefMutSigOf τ name).toSymbolicStub
    LLBCSharp.EraseReturnNested SpecE fd =
      (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) := by
  intro fd
  have hcond : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true := by
    simp [fd, guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasNonStaticMutSignature,
      toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows]
  simp [LLBCSharp.EraseReturnNested, hcond]

private theorem wrapReturnDataNested_guardDerefMut_eq (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_hb : τ.hasBorrows = Bool.false)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false)
    (name : String)
    (x : LLBCSharp.eraseTy (toSymbolicTy τ))
    (b₁ : EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)])
    (bp bm : EraseBackClosure SpecE [] []) :
    LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ name).toSymbolicStub
      (cast (congrArg (fun T => T) (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm)
        (x, (b₁, (bp, bm)))) =
      (LLBCSharp.toDataVal (toSymbolicTy τ) x,
        [LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] b₁,
         LLBCSharp.wrapBackClosure [] [] bp,
         LLBCSharp.wrapBackClosure [] [] bm]) := by
  obtain ⟨hc, hn1, _⟩ := hasBorrows_false_sym_helpers hnb
  have hadt_hb := mutexGuardSpec_hasBorrows 0 τ
  have hadt_fm := mutexGuardSpec_flatMut 0 ht_hb
  have hadt_cr0 := mutexGuardSpec_containsRegion_self 0 τ
  have hgb0 := giveBackDataTy?_mutexGuard [0] 0 ht_hb
  have hmg_name : (mutexGuardSpec 0 τ).name = "MutexGuard" := rfl
  have hmg_model : (mutexGuardSpec 0 τ).model = .prod .nat .nat := rfl
  have hni := nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr name
  have hin1 : isNestedInnerRegion (guardDerefMutSigOf τ name).toSymbolicStub.params
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy 1 = Bool.false := by
    simpa using isNestedInnerRegion_guardDerefMut τ hnb ht_hb ht_cr name 1
  have hin0 : isNestedInnerRegion (guardDerefMutSigOf τ name).toSymbolicStub.params
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0 = Bool.true := by
    simpa using isNestedInnerRegion_guardDerefMut τ hnb ht_hb ht_cr name 0
  have hcond : ((guardDerefMutSigOf τ name).toSymbolicStub.hasNonStaticMutSignature &&
      !(guardDerefMutSigOf τ name).toSymbolicStub.regions.isEmpty) = Bool.true := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasNonStaticMutSignature,
      toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows]
  dsimp only [LLBCSharp.wrapReturnDataNested]
  simp only [hcond, ↓reduceDIte]
  have h_in1 : (guardDerefMutSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 1 =
      [eraseTyData (toSymbolicTy τ)] := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
      LLBCSharp.Ty.projMutDataTysAt]
  have h_out1 : (guardDerefMutSigOf τ name).toSymbolicStub.outerBackOutDataTysAt 1 =
      [.adt "MutexGuard" (.prod .nat .nat)] := by
    have ho0 : LLBCSharp.outerRegionsOfInnerTys
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0 = [1] :=
      outerRegionsOfInner_guardDerefMut τ hnb ht_hb ht_cr name 0
    dsimp only [LLBCSharp.FunDecl.outerBackOutDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt,
      LLBCSharp.FunDecl.outerChildDataTysAt]
    rw [show LLBCSharp.nestedInnerRegionsOf
        (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy = [0] from hni]
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.directMutDataTysAt, LLBCSharp.Ty.projMutDataTysAt,
      LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb,
      LLBCSharp.eraseTyData, hmg_name, hmg_model]
  have h_pin0 : (guardDerefMutSigOf τ name).toSymbolicStub.pipeInDataTysAt 0 = [] := by
    simp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.FunDecl.pipeInDataTysAt, List.map_cons, List.map_nil,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      LLBCSharp.Ty.nestedMutInnerDataTysAt, hgb0, hnb,
      Option.toList, ite_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have h_pout0 : (guardDerefMutSigOf τ name).toSymbolicStub.pipeOutDataTysAt 0 = [] := by
    have hm_ret : LLBCSharp.Ty.nestedMutInnerDataTysAt 0 (LLBCSharp.Ty.refMut 1 (toSymbolicTy τ)) = [] := by
      simp [LLBCSharp.Ty.nestedMutInnerDataTysAt, hnb]
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.FunDecl.pipeOutDataTysAt, LLBCSharp.FunDecl.remSlotTysFor,
      LLBCSharp.lookupErasedSlotTys, hm_ret]
  have h_min0 : (guardDerefMutSigOf τ name).toSymbolicStub.mainInDataTysAt 0 = [] := by
    have hm_ret : LLBCSharp.Ty.nestedMutInnerDataTysAt 0 (LLBCSharp.Ty.refMut 1 (toSymbolicTy τ)) = [] := by
      simp [LLBCSharp.Ty.nestedMutInnerDataTysAt, hnb]
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.FunDecl.mainInDataTysAt, LLBCSharp.FunDecl.remSlotTysFor,
      LLBCSharp.lookupErasedSlotTys,
      LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
      LLBCSharp.Ty.projMutDataTysAt, hm_ret]
  have h_mout0 : (guardDerefMutSigOf τ name).toSymbolicStub.mainOutDataTysAt 0 = [] := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.FunDecl.mainOutDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt,
      LLBCSharp.Ty.directMutDataTysAt, LLBCSharp.Ty.projMutDataTysAt,
      LLBCSharp.Ty.nestedMutInnerDataTysAt, hgb0]
  have hr : (guardDerefMutSigOf τ name).toSymbolicStub.regions = [1, 0] := rfl
  let fd := (guardDerefMutSigOf τ name).toSymbolicStub
  have hbt : LLBCSharp.EraseBackTupleNested SpecE fd fd.regions =
      (LLBCSharp.EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] ×
       (LLBCSharp.EraseBackClosure SpecE [] [] × LLBCSharp.EraseBackClosure SpecE [] [])) := by
    dsimp only [fd]
    rw [hr]
    simp only [LLBCSharp.EraseBackTupleNested, LLBCSharp.EraseBackRegionNested,
      hin1, hin0, Bool.false_eq_true, ↓reduceIte, h_in1, h_out1, h_pin0, h_pout0, h_min0, h_mout0]
  have hpair :
      cast (show LLBCSharp.EraseReturnNested SpecE fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) from
          by simp only [fd, LLBCSharp.EraseReturnNested, hcond, ↓reduceIte])
        (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm (x, (b₁, (bp, bm)))) ≍
          (x, (b₁, (bp, bm))) :=
    (cast_heq _ _).trans (cast_heq _ _)
  have hret_ty_eq : fd.retTy = .refMut 1 (toSymbolicTy τ) := rfl
  have hfst :
      (cast (show LLBCSharp.EraseReturnNested SpecE fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) from
          by simp only [fd, LLBCSharp.EraseReturnNested, hcond, ↓reduceIte])
        (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm (x, (b₁, (bp, bm))))).1 = x :=
    eq_of_heq (prod_heq_fst_snd_mg rfl hbt hpair).1
  have hsnd :
      HEq
        (cast (show LLBCSharp.EraseReturnNested SpecE fd =
            (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) from
            by simp only [fd, LLBCSharp.EraseReturnNested, hcond, ↓reduceIte])
          (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm (x, (b₁, (bp, bm))))).2
        (b₁, (bp, bm)) :=
    (prod_heq_fst_snd_mg rfl hbt hpair).2
  have hwrap_back :
      LLBCSharp.wrapBackTupleNested fd fd.regions
        (cast (show LLBCSharp.EraseReturnNested SpecE fd =
            (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) from
            by simp only [fd, LLBCSharp.EraseReturnNested, hcond, ↓reduceIte])
          (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm (x, (b₁, (bp, bm))))).2 =
        [LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] b₁,
         LLBCSharp.wrapBackClosure [] [] bp,
         LLBCSharp.wrapBackClosure [] [] bm] := by
    generalize hb_eq :
      (cast (show LLBCSharp.EraseReturnNested SpecE fd =
          (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested SpecE fd fd.regions) from
          by simp only [fd, LLBCSharp.EraseReturnNested, hcond, ↓reduceIte])
        (cast (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm (x, (b₁, (bp, bm))))).2 = b
    rw [hb_eq] at hsnd
    clear hb_eq hfst hpair
    revert b hsnd
    rw [hr]
    intro b hsnd
    have hin1' : isNestedInnerRegion fd.params fd.retTy 1 = Bool.false := hin1
    have hin0' : isNestedInnerRegion fd.params fd.retTy 0 = Bool.true := hin0
    have h_in1' : fd.retTy.mutBorrowDataTysAt 1 = [eraseTyData (toSymbolicTy τ)] := h_in1
    have h_out1' : fd.outerBackOutDataTysAt 1 = [.adt "MutexGuard" (.prod .nat .nat)] := h_out1
    have h_pin0' : fd.pipeInDataTysAt 0 = [] := h_pin0
    have h_pout0' : fd.pipeOutDataTysAt 0 = [] := h_pout0
    have h_min0' : fd.mainInDataTysAt 0 = [] := h_min0
    have h_mout0' : fd.mainOutDataTysAt 0 = [] := h_mout0
    dsimp only [LLBCSharp.wrapBackTupleNested]
    simp only [hin1', hin0', Bool.false_eq_true, ↓reduceDIte]
    have h_b1 : LLBCSharp.EraseBackRegionNested SpecE fd 1 =
        LLBCSharp.EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] := by
      simp only [LLBCSharp.EraseBackRegionNested, hin1', Bool.false_eq_true, ↓reduceIte, h_in1', h_out1']
    have h_b2 : LLBCSharp.EraseBackTupleNested SpecE fd [0] =
        (LLBCSharp.EraseBackClosure SpecE [] [] × LLBCSharp.EraseBackClosure SpecE [] []) := by
      simp only [LLBCSharp.EraseBackTupleNested, LLBCSharp.EraseBackRegionNested, hin0', ↓reduceIte,
        h_pin0', h_pout0', h_min0', h_mout0']
    have h12 := prod_heq_fst_snd_mg h_b1 h_b2 hsnd
    simp only [List.singleton_append]
    congr 1
    · congr 1
      exact (cast_heq _ b.1).trans h12.1
    · congr 1
      · congr 1
        exact (prod_heq_fst_snd_mg (by rw [h_pin0', h_pout0']) (by rw [h_min0', h_mout0'])
          ((cast_heq _ b.2).trans h12.2)).1
      · congr 1
        congr 1
        exact (prod_heq_fst_snd_mg (by rw [h_pin0', h_pout0']) (by rw [h_min0', h_mout0'])
          ((cast_heq _ b.2).trans h12.2)).2
  rw [hfst, hwrap_back]
  congr 1

private theorem tyMatches_guardDerefMut_arg {τ : LLBC.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : TyMatchesLLBC (.refMut 1 (.adt (mutexGuardSpec 0 τ))) v hv) :
    ∃ x : Nat × Nat, hv = .adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)) := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | mutProj _ _ hsym =>
    cases hsym with
    | adt h_eq hdm _ _ =>
      rw [h_eq.model_eq] at hdm
      change LLBC.ModelValHasTy _ (.prod .nat .nat) at hdm
      cases hdm with
      | prod hn1 hn2 =>
        cases hn1; cases hn2
        exact ⟨(_, _), rfl⟩

private theorem hasSelfNestedMut_false_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = Bool.false) : τ.hasSelfNestedMut = Bool.false := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih0 ih1 | sum _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, ih0 h.1, ih1 h.2]
  | unsafeCell _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact ih h
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h

private theorem hasNestedMut_false_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = Bool.false) : τ.hasNestedMut = Bool.false := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih0 ih1 | sum _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasNestedMut, ih0 h.1, ih1 h.2]
  | unsafeCell _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact ih h
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h

private theorem noNestedMutInSum_of_hasBorrows_false {τ : LLBCSharp.Ty}
    (h : τ.hasBorrows = Bool.false) : τ.noNestedMutInSum = Bool.true := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noNestedMutInSum, ih0 h.1, ih1 h.2]
  | sum _ _ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noNestedMutInSum,
      hasNestedMut_false_of_hasBorrows_false h.1,
      hasNestedMut_false_of_hasBorrows_false h.2,
      hasMutBorrows_eq_false_of_hasBorrows_false h.1,
      hasMutBorrows_eq_false_of_hasBorrows_false h.2]
  | unsafeCell _ =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simp [LLBCSharp.Ty.noNestedMutInSum, hasNestedMut_false_of_hasBorrows_false h]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h

private theorem guardDerefMut_sigFlags (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_hb : τ.hasBorrows = Bool.false)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false)
    (name : String) :
    (guardDerefMutSigOf τ name).toSymbolicStub.isStage1aFlatSig = Bool.false ∧
    (guardDerefMutSigOf τ name).toSymbolicStub.isStage1bNested2Sig = Bool.true := by
  have hni := nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr name
  have hnoSum_p : ∀ τ' ∈ (guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd,
      τ'.noNestedMutInSum = Bool.true := by
    intro τ' hτ'
    simp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      List.map_cons, List.map_nil, List.mem_singleton] at hτ'
    subst hτ'
    simp [LLBCSharp.Ty.noNestedMutInSum, LLBCSharp.Ty.hasNestedMut]
  have hnoSum_r : (guardDerefMutSigOf τ name).toSymbolicStub.retTy.noNestedMutInSum = Bool.true := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.Ty.noNestedMutInSum, hasNestedMut_false_of_hasBorrows_false hnb,
      noNestedMutInSum_of_hasBorrows_false hnb]
  have hflat : (guardDerefMutSigOf τ name).toSymbolicStub.isStage1aFlatSig = Bool.false := by
    dsimp only [LLBCSharp.FunDecl.isStage1aFlatSig, LLBCSharp.FunDecl.nestedInnerRegionsDag]
    rw [LLBCSharp.IrisWP.nestedInnerRegionsDagOf_eq_nestedInnerRegionsOf_of_noNestedMutInSum
      _ _ _ hnoSum_p hnoSum_r]
    dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at hni ⊢
    rw [hni]; rfl
  have hadt_hb := mutexGuardSpec_hasBorrows 0 τ
  have hadt_fm := mutexGuardSpec_flatMut 0 ht_hb
  have hadt_cr1 := mutexGuardSpec_containsRegion_ne (by decide : ((1 : RegionVar) == 0) = Bool.false) (ht_cr 1)
  have hgb0 := giveBackDataTy?_mutexGuard [0] 0 ht_hb
  have houter0 : LLBCSharp.outerRegionsOfInnerTys
      ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0 = [1] := by
    obtain ⟨hc, _⟩ := hasBorrows_false_sym_helpers hnb
    have hc_ret : LLBCSharp.Ty.collectNestedOuterRegions 0 (.refMut 1 (toSymbolicTy τ)) = [] := by
      simp [LLBCSharp.Ty.collectNestedOuterRegions, hnb, hc]
    have hc_par := collectNestedOuterRegions_refMut_mutexGuard 0 ht_hb ht_cr
    simp only [LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner,
      guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hc_par, hc_ret]
    rfl
  have hws2 : LLBCSharp.wellShapedNested2Sig (guardDerefMutSigOf τ name).toSymbolicStub.regions
      ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy = Bool.true := by
    dsimp only [LLBCSharp.wellShapedNested2Sig]
    have hni' : LLBCSharp.nestedInnerRegionsOf (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy = [0] := by
      simpa [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] using hni
    rw [hni']
    have hself_p : (LLBCSharp.Ty.refMut 1 (.adt (mutexGuardSpec 0 τ))).hasSelfNestedMut = Bool.false := by
      simp only [LLBCSharp.Ty.hasSelfNestedMut, LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.containsRegion,
        hadt_hb, hadt_cr1, Bool.and_false, Bool.or_self]
    have hself_r : (LLBCSharp.Ty.refMut 1 (toSymbolicTy τ)).hasSelfNestedMut = Bool.false := by
      simp only [LLBCSharp.Ty.hasSelfNestedMut, hnb, hasSelfNestedMut_false_of_hasBorrows_false hnb,
        Bool.false_and, Bool.or_self]
    have hself_tys : LLBCSharp.hasSelfNestedMutTys
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy = Bool.false := by
      simp [LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut, guardDerefMutSigOf,
        LLBC.FunSig.toSymbolicStub, toSymbolicTy, hself_p, hself_r]
    have hret_inner0 : (guardDerefMutSigOf τ name).toSymbolicStub.retTy.nestedMutInnerDataTysAt 0 = [] := by
      simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.nestedMutInnerDataTysAt, hnb]
    have hret_for10 : (guardDerefMutSigOf τ name).toSymbolicStub.retTy.nestedMutInnerDataTysForOuter 1 0 = [] := by
      simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb]
    have houter_child1 : LLBCSharp.outerChildDataTysSig
        (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy 1 = [] := by
      dsimp only [LLBCSharp.outerChildDataTysSig]
      rw [hni']
      simp only [houter0, List.filter_cons, List.filter_nil, List.contains_cons,
        List.contains_nil, beq_self_eq_true, Bool.or_false, ↓reduceIte,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact hret_for10
    have hp_inner0 : LLBCSharp.Ty.nestedMutInnerDataTysAt 0 (.refMut 1 (.adt (mutexGuardSpec 0 τ))) = [] := by
      simp [LLBCSharp.Ty.nestedMutInnerDataTysAt, hgb0]
    have hret_match : LLBCSharp.retNestedChildMatchesErase
        (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy = Bool.true := by
      dsimp only [LLBCSharp.retNestedChildMatchesErase]
      rw [hni']
      simp only [houter0, List.all_cons, List.all_nil, Bool.and_true, List.filter_cons,
        List.filter_nil, Bool.and_eq_true, beq_iff_eq]
      dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
      simp only [List.contains_cons, List.contains_nil, beq_self_eq_true, Bool.or_false,
        List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
        toSymbolicTy, LLBCSharp.Ty.noNestedMutUnderRegion, LLBCSharp.Ty.nestedChildEraseOk,
        LLBCSharp.Ty.nestedRetChildPairs, hnb, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq]
      dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hret_for10
      simp [hret_for10]
    have hnoSum_p_all :
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd).all
          LLBCSharp.Ty.noNestedMutInSum = Bool.true := by
      simp only [List.all_eq_true]
      exact hnoSum_p
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨by simp [guardDerefMutSigOf], hself_tys⟩, hnoSum_p_all⟩, hnoSum_r⟩, ?_⟩, hret_match⟩
    dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at houter0 houter_child1 hret_inner0 ⊢
    simp [houter0, houter_child1, hret_inner0, LLBCSharp.Ty.nestedParamInnerClean,
      LLBCSharp.Ty.nestedPairCleanAt, hp_inner0]
  have hn2 : (guardDerefMutSigOf τ name).toSymbolicStub.isStage1bNested2Sig = Bool.true := by
    refine LLBCSharp.IrisWP.isStage1bNested2Sig_of_ws2_outlives_empty _ ?_ hws2 rfl
    dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at hni ⊢
    rw [hni]; rfl
  exact ⟨hflat, hn2⟩

theorem guardDerefMut_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProgNested SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_nr : llbcTyHasNoRegions τ = Bool.true := by rfl)
    {name : String}
    (ht_hb : τ.hasBorrows = Bool.false := by rfl)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = Bool.false := by intro _; rfl)
    (hfind_sem : lp.fnEnv name = some (guardDerefMutExternOf τ hnb name ht_hb ht_cr).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySoundNested st MSpecs lp (guardDerefMutExternOf τ hnb name ht_hb ht_cr) := by
  intro _ hm γt E hsub i hi_fn hi_fd
  have hadt_hb := mutexGuardSpec_hasBorrows 0 τ
  have hadt_fm := mutexGuardSpec_flatMut 0 ht_hb
  have hadt_cr0 := mutexGuardSpec_containsRegion_self 0 τ
  have hadt_cr1 := mutexGuardSpec_containsRegion_ne (by decide : ((1 : RegionVar) == 0) = Bool.false) (ht_cr 1)
  have hgb0 := giveBackDataTy?_mutexGuard [0] 0 ht_hb
  have hadt_rs : (mutexGuardSpec 0 τ).regionArgs = [0] := rfl
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  iintro #Hprog #HAll Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  iclear Hprog HAll
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  icases Hpre with ⟨%f_sem, %⟨hfn_eq, hlen_llbc, hlen_hvs, _hws2, htm, hshr⟩, Hargs, _Hshr_in, Hwp⟩
  have ⟨hflat_sig, hn2_sig⟩ := guardDerefMut_sigFlags τ hnb ht_hb ht_cr name
  have hsig_name : (guardDerefMutExternOf τ hnb name ht_hb ht_cr).sig.name = name := rfl
  rw [hi_fn, hsig_name, hfind_sem] at hfn_eq
  cases hfn_eq
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using hlen_llbc)
  obtain ⟨hv_in, hhv_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [hi_fd, guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using hlen_hvs)
  rw [hi_fd, hv_in_llbc, hhv_in] at htm hshr
  rw [guardDerefMutExternOf_toSymbolicStub τ hnb name ht_hb ht_cr, hflat_sig, hn2_sig] at htm hshr
  simp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Bool.false_eq_true, ↓reduceIte] at htm hshr
  have htm₀ : TyMatchesLLBC (.refMut 1 (.adt (mutexGuardSpec 0 τ))) v_in_llbc hv_in := by
    cases htm with | cons h1 _ => exact h1
  obtain ⟨x, hx_eq⟩ := tyMatches_guardDerefMut_arg htm₀
  subst hx_eq
  obtain ⟨ℓ_g, ρ', ownAux_g, vs_g', hv_in_eq, _⟩ := tyMatches_mutProj_guard_inv ht_nr htm₀
  subst hv_in_eq
  have hshr_nil : i.shrArgs = [] := by
    simp only [LLBCSharp.IrisWP.llbcShrLeavesNested,
      LLBCSharp.Ty.hasBorrows, hadt_hb, LLBCSharp.Ty.flatMut, hadt_fm,
      Bool.and_self, ↓reduceIte, LLBCSharp.IrisWP.llbcShrLeaves,
      mutexGuardSpec] at hshr
    exact LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hshr
  let v_g_in : LLBC.Val :=
    .adt (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux_g vs_g'
  letI := (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).timeless_own
  rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
  obtain ⟨b_g, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_in] using hlen_pb)
  rcases localBlocks' with _ | ⟨b_mp, _ | _⟩
  · simp [guardDerefMutPLDeclOf] at hlen_lb
  rotate_left 1; · simp [guardDerefMutPLDeclOf] at hlen_lb
  have h_g : calleeEnv "g" = some b_g := by simpa [guardDerefMutPLDeclOf] using henv "g"
  have h_mp : calleeEnv "m_ptr" = some b_mp := by simpa [guardDerefMutPLDeclOf] using henv "m_ptr"
  have h_ret : calleeEnv "ret" = some retBlock := by simpa [guardDerefMutPLDeclOf] using henv "ret"
  irevert Hargs
  rw [hvs_in, hv_in_llbc]
  dsimp only [List.zip, List.zipWith]
  iintro Hargs
  icases BI.BigSepL.bigSepL_singleton.mp $$ Hargs with ⟨_, Hown0⟩
  icases (UnsafeAutomation.ownVal_borrowMut_elim γt ℓ_g v_g_in vs_in) $$ Hown0 with
    ⟨%a_g, #Haddr_g, %hvs_eq, Hcells_g⟩
  subst hvs_eq
  icases (LLBC.Iris.ownValCells_iff_ownVal (v := v_g_in) rfl).mp $$ Hcells_g with
    ⟨%vs_gc, Hsl_g, Hown_g⟩
  have hadt_g :
      LLBC.Iris.ownVal (GF := GF) γt v_g_in vs_gc ⊢
        ⌜vs_gc = vs_g'⌝ ∗
        mutexGuardAdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt
          (.prod (.nat x.1) (.nat x.2)) ownAux_g vs_g' := by
    unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    erw [hadt.2 ρ' τ]
    dsimp only [mutexGuardSemAdtEntry]
    iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
    isplitl []; · ipureintro; exact hvs
    · iexact Hadt
  icases hadt_g $$ Hown_g with ⟨%hvs_gc, Hadt⟩
  subst hvs_gc
  irevert Hadt
  unfold mutexGuardAdtOwn
  iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %cid_lk, %a_m, %q_m,
    %v_v, %hv_orig, %hv_cur, %vs_v,
    ⟨%hmv, %haux, %hvs_m, %hlen_v, %hplain_v, %hsend_T, %hsem_T, %hsync_T⟩,
    Hsl_v, HI_v, Ho_lk_h, Ho_m_h, Hmod_g, #Hreg, Hmg_g, Hrd_g, Hpk_g⟩
  injection hmv with hm1 hm2
  injection hm1 with hmid_eq; injection hm2 with hmgid_eq
  subst hmid_eq hmgid_eq hvs_m haux
  irevert Hblocks
  dsimp only [guardDerefMutExternOf, ExternFunNested.ofFnLeanNested, guardDerefMutPLDeclOf,
    List.map, List.zip, List.zipWith, List.replicate]
  simp only [List.cons_append, List.nil_append]
  rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbg_sz, Hbg_sl, Hbmp_sz, Hbmp_sl, _⟩
  iapply LLBC.Iris.fupd_lwp
  have hsem_unfold :
      LLBCSharp.wrapFnToSemNested (guardDerefMutSigOf τ name).toSymbolicStub
          (guardDerefMutFnOf τ hnb name ht_hb ht_cr) i.arg_hvs =
        ITree.bind (guardDerefMutFnOf τ hnb name ht_hb ht_cr x) fun res =>
          .ret (.inl (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ name).toSymbolicStub res)) := by
    rw [hhv_in]
    dsimp only [LLBCSharp.wrapFnToSemNested]
    have hmut_sig0 : (guardDerefMutSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.true := by
      simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasNonStaticMutSignature, toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows]
    have h_tys : (guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd =
        [.refMut 1 (.adt (mutexGuardSpec 0 τ))] := by
      simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, mutexGuardSpec]
    have hof : LLBCSharp.ofDataTuple ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))] =
        some (cast (congrArg LLBCSharp.EraseTuple h_tys).symm x) := by
      have hx : ∀ (ts : List LLBCSharp.Ty) (hts : ts = [.refMut 1 (.adt (mutexGuardSpec 0 τ))])
          (x' : Nat × Nat),
          LLBCSharp.ofDataTuple ts [.adt "MutexGuard" (.prod (.nat x'.1) (.nat x'.2))] =
            some (cast (congrArg LLBCSharp.EraseTuple hts).symm x') := by
        intro ts hts x'; subst hts; rfl
      exact hx _ h_tys x
    rw [hof]
    simp only [hmut_sig0, ↓reduceIte]
    erw [cast_eq]
  irevert Hwp
  unfold wpMWithFail
  rw [hsem_unfold]
  dsimp only [guardDerefMutFnOf]
  have hcore_eq :
      ITree.bind
          (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm)
            (guardDerefMutCore τ x))
          (fun res =>
            .ret (Sum.inl (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ name).toSymbolicStub res) : FnOutcome SpecE)) =
        ITree.bind (guardDerefMutCore τ x) (fun res =>
          .ret (Sum.inl (LLBCSharp.wrapReturnDataNested (guardDerefMutSigOf τ name).toSymbolicStub
            (cast (congrArg (fun T => T) (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name).symm) res)) : FnOutcome SpecE)) := by
    have hgen : ∀ (A B : Type) (h : A = B) (t : ITree (BaseE ⊕ₑ SpecE) B)
        (f : A → ITree (BaseE ⊕ₑ SpecE) (FnOutcome SpecE)),
        ITree.bind (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) h.symm) t) f =
          ITree.bind t (fun r => f (cast h.symm r)) := by
      intro A B h t f; subst h; rfl
    exact hgen _ _ (eraseReturnNested_guardDerefMut τ hnb ht_hb ht_cr name) _ _
  rw [hcore_eq]
  dsimp only [guardDerefMutCore]
  rw [ITree.bind_assoc, wpWithFail_bind_eq]
  iintro Hwp
  imod (wpWith_mutexguard_unpack hm'
      (SpecCall.mk "mutexguard" "mut_enter" [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))]
        (some (1, .bot τ)) (.data (eraseTyData (toSymbolicTy τ))))
      rfl
      { Idx := DataVal,
        Pre := fun hv => mutexGuardModel x.2 (1 : _root_.Iris.Qp).half hv,
        Post := fun hv r => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝) }
      (by simp [mutexGuardMagicSpec]))
      $$ Hwp with ⟨%hv_spec, Hmg_cli, Hpost_enter⟩
  icases mutexGuardModel_agree $$ Hmg_g Hmg_cli with %heq_hv
  subst heq_hv
  have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_v hv_cur := by
    apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_v
  obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hplain_sym.valHasType
  ispecialize Hpost_enter $$ %z_cur []
  · ipureintro; exact hz_cur
  imod Hpost_enter with Hwp_ret
  irevert Hwp_ret
  rw [ITree.bind_ret, wpWithFail_ret]
  iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  dsimp only [guardDerefMutPLDeclOf, guardDerefPLBody]
  icases (PL.Iris.pointsToSlice_singleton a_g (.own 1) (.ptr a_m)).mp $$ Hsl_g with Hag_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_g, 0⟩ (.own 1) (.ptr a_g)).mp $$ Hbg_sl with Hbg_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_mp, 0⟩ (.own 1) .bot).mp $$ Hbmp_sl with Hbmp_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  iapply (wp_callWrap_bind (lbs := [b_g, b_mp]) (retBlock := retBlock) (retSz := 1))
  dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand,
    PL.Iris.toRuntimePlace]
  rw [h_g, h_mp, h_ret]
  dsimp only
  iapply PL.Iris.wp_seq
  rw [show ((PL.Iris.Expr.val (.val [.ptr ⟨b_mp, 0⟩])).store
        (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1)) =
      (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_mp, 0⟩]))).fillItem
        (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_mp, 0⟩]))))
  rw [show (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1) =
      (PL.Iris.EctxItem.load 1).fillItem
        ((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1) from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.load 1))
  iapply (PL.Iris.wp_load_cell (addr := ⟨b_g, 0⟩) (dq := .own 1) (c := .ptr a_g)) $$ Hbg_c
  iintro !> Hbg_c
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_load_cell (addr := a_g) (dq := .own 1) (c := .ptr a_m)) $$ Hag_c
  iintro !> Hag_c
  iapply (PL.Iris.wp_store_cell (addr := ⟨b_mp, 0⟩) (old_c := .bot) (c := .ptr a_m)) $$ Hbmp_c
  iintro !> Hbmp_c
  dsimp only [PL.Iris.RtVal.unit]
  iintro !>
  imod (LLBC.Iris.loanAddrTok_alloc (a_m.shift 1)) with ⟨%ℓ_ret, #Haddr_ret⟩
  pl_steps
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have htm_ret : TyMatchesLLBC (guardDerefMutSigOf τ name).toSymbolicStub.retTy
      (.borrowMut ℓ_ret v_v) hv_cur :=
    .«mut» hnb hplain_sym
  let b1_lean : EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)]
      [.adt "MutexGuard" (.prod .nat .nat)] :=
    fun x_new =>
      let hv_new := toDataValD (eraseTyData (toSymbolicTy τ)) x_new
      ITree.bind
        (SpecE.call "mutexguard" "mut_exit"
          [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)), hv_new] (.data .unit) none)
        fun _ => .ret x
  let bp_lean : EraseBackClosure SpecE [] [] := fun _ => .ret ()
  let bm_lean : EraseBackClosure SpecE [] [] := fun _ => .ret ()
  let v_back1 : BackClosure SpecE :=
    LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy τ)] [.adt "MutexGuard" (.prod .nat .nat)] b1_lean
  let v_back0_pipe : BackClosure SpecE := LLBCSharp.wrapBackClosure [] [] bp_lean
  let v_back0_main : BackClosure SpecE := LLBCSharp.wrapBackClosure [] [] bm_lean
  let resBor : LLBC.Loan → LLBC.Val → LLBCSharp.IrisWP.ShrList → IProp GF :=
    fun _ v shr => iprop(⌜v = v_g_in ∧ shr = []⌝)
  let resLoan : LLBC.Loan → LLBC.Val → LLBCSharp.IrisWP.ShrList → DataVal → IProp GF :=
    fun _ _ _ _ => iprop(False)
  let remAbs : RegionVar → List DataVal → IProp GF :=
    fun _ _ => LLBCSharp.IrisWP.ProjResShr γt [0] [] (.adt (mutexGuardSpec 0 τ)) v_g_in
  let outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF :=
    fun _ _ _ => iprop(emp)
  let remAbsShr : RegionVar → IProp GF :=
    fun _ => iprop(emp)
  let outerChildEdgeShr : RegionVar → RegionVar → IProp GF :=
    fun _ _ => iprop(emp)
  have hmut_sig : (guardDerefMutSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.true := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows]
  have hne_inner :
      (nestedInnerRegionsOf (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy).isEmpty = Bool.false := by
    have hni := nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr name
    dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at hni ⊢
    rw [hni]; rfl
  unfold LLBCSharp.IrisWP.funSpecPostNested
  rw [hi_fd, guardDerefMutExternOf_toSymbolicStub τ hnb name ht_hb ht_cr]
  simp only [hflat_sig, hn2_sig, hmut_sig, Bool.false_eq_true, ↓reduceIte]
  iexists (.borrowMut ℓ_ret v_v), hv_cur, [v_back1, v_back0_pipe, v_back0_main], [],
    resBor, resLoan, remAbs, outerChildEdge, remAbsShr, outerChildEdgeShr
  have hleaves_ret : LLBCSharp.IrisWP.llbcShrLeavesNested
      (guardDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) hv_cur = [] := by
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.IrisWP.llbcShrLeavesNested, hnb]
  isplitl []
  · ipureintro
    refine ⟨rfl, htm_ret.isLLBC, htm_ret.hasOuterLoan_false, ?_, htm_ret, ?_, ?_,
      (fun _ _ _ _ _ => .rfl), ?_, ?_⟩
    · simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]
    · have hni := nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr name
      dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at hni ⊢
      rw [hni]; rfl
    · rw [hleaves_ret]; exact .nil
    · intro _ v shr
      iintro ⟨%hv_eq, %hs_eq⟩
      isplitl [] <;> (ipureintro; exact ⟨hv_eq, hs_eq⟩)
    · intro _ _ _ _
      iintro Hfalse; icases Hfalse with ⟨⟩
  isplitl [Hsl_v HI_v]
  · iapply (UnsafeAutomation.ownVal_borrowMut_intro γt ℓ_ret (a_m.shift 1) v_v) $$ Haddr_ret
    iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_sym.to_ownPlainVal.hasOuterLoan_false).mpr
    iexists vs_v; iframe Hsl_v
    iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_v).mp $$ HI_v
  isplitl []
  · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
  isplitl [HΨ]
  · have hwrap := wrapReturnDataNested_guardDerefMut_eq τ hnb ht_hb ht_cr name
        (dataToEraseTy (toSymbolicTy τ) z_cur) b1_lean bp_lean bm_lean
    dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
    rw [toDataVal_dataToEraseTy, hz_cur] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · obtain ⟨hc, _, _⟩ := hasBorrows_false_sym_helpers hnb
    have hni_eq : nestedInnerRegionsOf (guardDerefMutSigOf τ name).toSymbolicStub.regions
        ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ name).toSymbolicStub.retTy = [0] :=
      nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr name
    rw [hni_eq]
    have hreg10 : (guardDerefMutSigOf τ name).toSymbolicStub.regions = [1, 0] := rfl
    rw [hreg10]
    dsimp only [LLBCSharp.IrisWP.pairRegionsWithNestedBacks]
    simp only [List.contains_cons, List.contains_nil, beq_self_eq_true,
      show ((1 : Nat) == 0) = Bool.false by decide,
      Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitr []
    · -- Region `1` (`outer_1`): consumes `ℓ_ret`, emits `ℓ_g ↦mut v_g_in` + `resBor ℓ_g v_g_in []`
      rw [hv_in_llbc, hshr_nil]
      have ho0 : LLBCSharp.outerRegionsOfInnerTys
          ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
          (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0 = [1] :=
        outerRegionsOfInner_guardDerefMut τ hnb ht_hb ht_cr name 0
      have ho0_clean := ho0
      have hni_clean := hni_eq
      dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at ho0_clean hni_clean
      have hwait1 : ([0] : List RegionVar).filter (fun ρ_in =>
          (outerRegionsOfInnerTys ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
            (guardDerefMutSigOf τ name).toSymbolicStub.retTy ρ_in).contains 1) = [0] := by
        simp only [List.filter_cons, List.filter_nil, ho0]; decide
      have hchild1 : ((guardDerefMutSigOf τ name).toSymbolicStub.outerChildDataTysAt 1).length = 0 := by
        dsimp only [LLBCSharp.FunDecl.outerChildDataTysAt, guardDerefMutSigOf,
          LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map]
        rw [hni_clean]
        simp [ho0_clean, LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb]
      rw [hwait1, hchild1]
      simp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        Bool.not_true, List.map, List.zip_cons_cons, List.zip_nil_left,
        LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
        LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAtNested,
        LLBCSharp.IrisWP.llbcBorrowsOutAtNested, LLBCSharp.IrisWP.shrTokAt,
        ↓reduceIte, beq_self_eq_true,
        Bool.false_eq_true, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      unfold LLBCSharp.IrisWP.ConcreteAbsInterpOuterNestedG
      isplit
      · iintro %hfalse; exact absurd hfalse Bool.false_ne_true
      · iintro %loanHVs %nestedIns %Φ_fail %Ψ %hlen_lh Hwp_b Hloan_in _Hpmut _Hshr _Hpshr
        obtain ⟨hv_new, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa using hlen_lh)
        have hnis_empty : ∀ (x_ni : LLBC.Val × LLBCSharp.IrisWP.ShrList)
            (xs_ni : List (LLBC.Val × LLBCSharp.IrisWP.ShrList)),
            (LLBCSharp.IrisWP.absMutLoanInputsNested (GF := GF) γt id
              [(ℓ_ret, toSymbolicTy τ)] [hv_new] (x_ni :: xs_ni)) ⊢ False := by
          intro x_ni xs_ni
          dsimp only [LLBCSharp.IrisWP.absMutLoanInputsNested]
          simp [LLBCSharp.IrisWP.isNestedMutSlot, hnb]
          iintro ⟨_, Hfalse⟩; iexact Hfalse
        rcases nestedIns with _ | ⟨x_ni, xs_ni⟩
        · irevert Hloan_in
          simp only [LLBCSharp.IrisWP.absMutLoanInputsNested, List.length, List.take,
            LLBCSharp.IrisWP.isNestedMutSlot, hnb, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, id]
          iintro ⟨⟨%v_new, Hmut_new, %hplain_new⟩, _⟩
          have hdt_new : DataValHasTy hv_new (eraseTyData (toSymbolicTy τ)) :=
            hplain_new.valHasType
          obtain ⟨y_new, hy_new⟩ := exists_of_dataValHasTy hdt_new
          have hb1 :
              v_back1 [hv_new] =
                ITree.bind
                  (SpecE.call "mutexguard" "mut_exit"
                    [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)), hv_new] (.data .unit) none)
                  fun _ => .ret [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))] := by
            dsimp only [v_back1, b1_lean]
            rw [show [hv_new] = LLBCSharp.toDataTupleD [eraseTyData (toSymbolicTy τ)] y_new from
                congrArg (· :: []) hy_new.symm,
              LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_assoc]
            congr 1; funext _; rw [ITree.bind_ret]; rfl
          irevert Hwp_b
          unfold wpMWithFail
          rw [hb1, wpWithFail_bind_eq]
          iintro Hwp_b
          imod (wpWith_mutexguard_unpack hm'
              (SpecCall.mk "mutexguard" "mut_exit"
                [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)), hv_new] none (.data .unit))
              rfl
              { Idx := Unit,
                Pre := fun _ => iprop(True),
                Post := fun _ _ => mutexGuardModel x.2 (1 : _root_.Iris.Qp).half hv_new }
              (by simp [mutexGuardMagicSpec])) $$ Hwp_b with ⟨%_, _, Hpost_exit⟩
          imod (mutexGuardModel_update (by rw [_root_.Iris.Qp.half_add_half]) hv_new) $$
            Hmg_g Hmg_cli with ⟨Hmg_g', Hmg_cli'⟩
          ispecialize Hpost_exit $$ %() Hmg_cli'
          imod Hpost_exit with Hwp_ret_b
          irevert Hwp_ret_b; rw [wpWithFail_ret]; iintro Hfupd_Ψ
          imod Hfupd_Ψ with HΨ_b
          irevert Hmut_new; unfold LLBC.Iris.mutLoanTok
          iintro ⟨%a_v, #Haddr_v, Hcells_v⟩
          icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_ret Haddr_v with %ha_v_eq
          subst ha_v_eq
          icases (LLBC.Iris.ownValCells_iff_ownVal hplain_new.to_ownPlainVal.hasOuterLoan_false).mp $$ Hcells_v with
            ⟨%vs_v_new, Hsl_v_new, Hown_v_new⟩
          have hplain_new_llbc : LLBC.OwnPlainValTyLLBC τ v_new hv_new := by
            simpa [toLLBCTy_toSymbolicTy] using (OwnPlainValTy.to_llbc.mp hplain_new)
          ihave ⟨%hlen_v_new, Hown_v_new⟩ :
              ⌜vs_v_new.length = τ.sizeof⌝ ∗ (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_new vs_v_new $$ [Hown_v_new]
          · irevert Hown_v_new; unfold LLBC.Iris.ownVal; iintro ⟨Hc, Hno⟩
            icases LLBC.Iris.HasValConcretizes.length_eq $$ Hc with %hl
            isplitl []; · ipureintro; rw [hl, hplain_new_llbc.sizeof_eq]
            · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_new_llbc).mpr
              unfold LLBC.Iris.ownVal; iframe Hc Hno
          have hsym_out : LLBCSharp.IrisWP.SymTyMatchesOwn (.adt (mutexGuardSpec 0 τ)) v_g_in
              (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))) :=
            .adt (.mk (by rfl) (.cons (.refl τ) .nil)) (by
              dsimp only [mutexGuardSpec]; exact .prod (.nat x.1) (.nat x.2)) (by
              simp [mutexGuardSpec_sizeof]) (by
              intro h; simp [LLBC.AdtSpec.hasBorrows] at h)
          imodintro
          iexists [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))]
          isplitl []; · ipureintro; rfl
          iframe HΨ_b
          isplitl [Hsl_v_new Hown_v_new Ho_lk_h Ho_m_h Hmod_g Hmg_g' Hrd_g Hpk_g Hag_c]
          · simp only [LLBCSharp.IrisWP.concreteAbsMutOutputsNested,
              Nat.zero_add, List.take_succ_cons, List.take_zero,
              LLBCSharp.IrisWP.isNestedMutSlot, LLBCSharp.Ty.hasBorrows,
              LLBCSharp.Ty.nestedMutShapeOk, hadt_hb, hadt_fm,
              Bool.and_self, ↓reduceIte]
            isplitl [Hsl_v_new Hown_v_new Ho_lk_h Ho_m_h Hmod_g Hmg_g' Hrd_g Hpk_g Hag_c]
            · iexists v_g_in, []
              isplitl [Hsl_v_new Hown_v_new Ho_lk_h Ho_m_h Hmod_g Hmg_g' Hrd_g Hpk_g Hag_c]
              · unfold LLBC.Iris.mutLoanTok
                iexists a_g; iframe Haddr_g
                iapply (LLBC.Iris.ownValCells_iff_ownVal (v := v_g_in) rfl).mpr
                iexists [.ptr a_m]
                isplitl [Hag_c]
                · iapply (PL.Iris.pointsToSlice_singleton a_g (.own 1) (.ptr a_m)).mpr $$ Hag_c
                · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
                  isplitl []; · ipureintro; exact ⟨rfl, by simp [mutexGuardSpec_sizeof]⟩
                  erw [hadt.2 ρ' τ]
                  isplitl []; · ipureintro; simp [mutexGuardSpec_sizeof]
                  unfold mutexGuardSemAdtEntry mutexGuardAdtOwn
                  iexists x.1, x.2, γ_rd, γ_pk, γ_sh_lk, γ_m, cid_lk, a_m, q_m,
                    v_new, hv_orig, hv_new, vs_v_new
                  isplitl []
                  · ipureintro
                    exact ⟨rfl, rfl, rfl, hlen_v_new, hplain_new_llbc, hsend_T, hsem_T, hsync_T⟩
                  iframe Hsl_v_new Ho_lk_h Ho_m_h Hmod_g Hreg Hmg_g' Hrd_g Hpk_g Hown_v_new
              · isplitl []; · dsimp only [LLBCSharp.IrisWP.symRawShrTokBag]; ipureintro; trivial
                isplitl []; · dsimp only [resBor]; ipureintro; exact ⟨rfl, rfl⟩
                ipureintro
                refine ⟨hsym_out, ?_⟩
                dsimp only [LLBCSharp.IrisWP.symShrLeaves, mutexGuardSpec]
                exact LLBCSharp.IrisWP.SymShrTokMatch.nil_iff.mpr rfl
            · ipureintro; trivial
          isplitl []
          · unfold LLBCSharp.IrisWP.concreteProjMut
            simp only [Nat.add_zero, Nat.zero_add,
              List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
            ipureintro; trivial
          isplitl []
          · dsimp only [LLBCSharp.IrisWP.absNestedLoanResiduals, List.length, List.take]
            simp only [LLBCSharp.IrisWP.isNestedMutSlot, hnb, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            ipureintro; trivial
          isplitl []
          · iapply BI.BigSepL.bigSepL_singleton.mpr
            dsimp only [outerChildEdge]; ipureintro; trivial
          isplitl []
          · iapply BI.BigSepL.bigSepL_singleton.mpr
            dsimp only [outerChildEdgeShr]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; simp only [List.filter, List.map]; ipureintro; trivial
          · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro
        · iexfalso
          irevert Hloan_in; simp only [List.length, List.take]; iintro Hloan_in
          iapply (hnis_empty x_ni xs_ni)
          iexact Hloan_in
    · -- Regions `[0]` (`pipe_0`, `main_0`)
      iapply BI.BigSepL.bigSepL_singleton.mpr
      simp only [↓reduceIte]
      rw [hv_in_llbc, hshr_nil]
      have ho0 : LLBCSharp.outerRegionsOfInnerTys
          ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
          (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0 = [1] :=
        outerRegionsOfInner_guardDerefMut τ hnb ht_hb ht_cr name 0
      have ho0_clean := ho0
      have hni_clean := hni_eq
      dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map] at ho0_clean hni_clean
      have hpar0 :
          (List.map
            (fun ρ' => (ρ', ((guardDerefMutSigOf τ name).toSymbolicStub.outerChildDataTysAt ρ').length))
            (List.filter (fun ρ' => ρ' == 1 || (ρ' == 0 || false))
              (outerRegionsOfInnerTys ((guardDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
                (guardDerefMutSigOf τ name).toSymbolicStub.retTy 0))) =
            [(1, 0)] := by
        rw [ho0]
        simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.outerChildDataTysAt, toSymbolicTy, hni_clean, ho0_clean,
          LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb]
      have hrem0 : ((guardDerefMutSigOf τ name).toSymbolicStub.remSlotTysFor 0).length = 0 := by
        simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.FunDecl.remSlotTysFor, LLBCSharp.lookupErasedSlotTys]
      have hpend_out0 : LLBCSharp.IrisWP.llbcNestedPendingBorrowsAt 0
          (guardDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
        simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.IrisWP.llbcNestedPendingBorrowsAt,
          LLBCSharp.IrisWP.llbcNestedPendingLoansAt, hnb]
      have hret_mut0 : LLBCSharp.IrisWP.llbcNestedRetMutProjSlotsAt 0
          (guardDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
        simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.IrisWP.llbcNestedRetMutProjSlotsAt,
          LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt, hnb]
      have hret_adtshr0 : LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt 0
          (guardDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
        simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt, hnb]
      have hpar_nmut0 : LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt 0
          (.refMut 1 (.adt (mutexGuardSpec 0 τ))) (.borrowMut ℓ_g v_g_in) = [] := by
        simp [LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt, hgb0]
      have h_ploans0 : LLBCSharp.IrisWP.llbcNestedPendingLoansListAt 0
          (guardDerefMutSigOf τ name).toSymbolicStub.params [.borrowMut ℓ_g v_g_in] =
          [(ℓ_g, .adt (mutexGuardSpec 0 τ))] := by
        dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map]
        simp only [LLBCSharp.IrisWP.llbcNestedPendingLoansListAt,
          LLBCSharp.IrisWP.llbcNestedPendingLoansAt, LLBCSharp.Ty.hasBorrows,
          LLBCSharp.Ty.flatMut, LLBCSharp.Ty.containsRegion,
          hadt_hb, hadt_fm, hadt_cr0, List.append_nil]
        rfl
      have hpar_shr0 : LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt 0
          (.refMut 1 (.adt (mutexGuardSpec 0 τ))) (.borrowMut ℓ_g v_g_in) =
          [(.adt (mutexGuardSpec 0 τ), v_g_in)] := by
        simp only [LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt, LLBCSharp.IrisWP.adtShrSlotsAt,
          LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.flatMut, LLBCSharp.Ty.containsRegion,
          hadt_hb, hadt_fm, hadt_cr0,
          show ((1 : Nat) != 0) = Bool.true by decide, Bool.and_self,
          ↓reduceIte]
      have h_ploans0_v := h_ploans0
      have hpar_nmut0_v := hpar_nmut0
      have hpar_shr0_v := hpar_shr0
      have hcomb0 : LLBCSharp.combineAdtBackTys [0] (mutexGuardSpec 0 τ) = none := hgb0
      dsimp only [v_g_in] at h_ploans0_v hpar_nmut0_v hpar_shr0_v
      isplitl []
      · -- `ConcreteAbsInterpPipeG` for region `0`
        rw [hpar0, hpend_out0, hrem0, h_ploans0_v]
        dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBC.FunSig.emitBack]
        simp only [Bool.not_true]
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpPipeG
        dsimp only [List.filterMap, LLBCSharp.giveBackDataTy?, List.map, List.sum_cons, List.sum_nil,
          Nat.add_zero, List.length]
        rw [hcomb0]
        dsimp only [List.filterMap, List.length]
        isplit
        · iintro %hfalse; exact absurd hfalse Bool.false_ne_true
        · iintro %pipeIns %Φ_p %Ψ %hlen_p Hwp_p Hpend_in Hchild_in _Hchild_shr
          have hpnil : pipeIns = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_p)
          subst hpnil
          have hbp : v_back0_pipe [] = ITree.ret [] := by
            dsimp only [v_back0_pipe, bp_lean]
            rw [show ([] : List DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
              LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret]
          irevert Hwp_p; unfold wpMWithFail; rw [hbp, wpWithFail_ret]; iintro Hfupd_Ψ
          imod Hfupd_Ψ with HΨ_p
          dsimp only [LLBCSharp.IrisWP.concretePendingProjInputs, LLBCSharp.giveBackDataTy?,
            List.take, List.drop]
          rw [hcomb0]
          dsimp only
          icases Hpend_in with ⟨Hatom, _⟩
          irevert Hatom
          unfold LLBCSharp.IrisWP.pendingProjLoanShrAtom
          dsimp only [LLBCSharp.IrisWP.mkConcreteResCtx, resBor]
          iintro ⟨%v_new, %shr_new, ⟨%hv_eq, %hshr_eq⟩, Hproj_shr⟩
          subst hv_eq hshr_eq
          imodintro
          iexists []
          isplitl []; · ipureintro; rfl
          iframe HΨ_p
          isplitl []; · unfold LLBCSharp.IrisWP.concretePendingProjOutputs; ipureintro; trivial
          isplitl [Hproj_shr]
          · dsimp only [remAbs, List.drop]; iexact Hproj_shr
          · dsimp only [remAbsShr]; ipureintro; trivial
      · -- `ConcreteAbsInterpMainNestedG` for region `0`
        rw [hrem0, hret_mut0, hret_adtshr0]
        dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.FunSig.emitBack, List.map, List.zip,
          List.flatMap, List.zipWith, List.flatten]
        simp only [Bool.not_true,
          LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
          LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAtNested,
          LLBCSharp.IrisWP.llbcBorrowsOutAtNested, LLBCSharp.IrisWP.shrTokAt,
          show ((1 : Nat) == 0) = Bool.false by decide, Bool.false_eq_true, ↓reduceIte,
          hpar_nmut0_v, hpar_shr0_v, List.append_nil, List.nil_append]
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpMainNestedG
        dsimp only [List.length, Nat.add_zero]
        isplit
        · iintro %hfalse; exact absurd hfalse Bool.false_ne_true
        · iintro %mainIns %Φ_m %Ψ %hlen_m Hwp_m _Hmut_m _Hpmut_m Hrem _Hrem_shr _Hshr_m _Hpshr_m
          have hmnil : mainIns = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_m)
          subst hmnil
          have hbm : v_back0_main [] = ITree.ret [] := by
            dsimp only [v_back0_main, bm_lean]
            rw [show ([] : List DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
              LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret]
          irevert Hwp_m; unfold wpMWithFail; rw [hbm, wpWithFail_ret]; iintro Hfupd_Ψ
          imod Hfupd_Ψ with HΨ_m
          imodintro
          iexists []
          isplitl []; · ipureintro; rfl
          iframe HΨ_m
          isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.take_zero]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.append, List.nil_append, List.drop_zero]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; simp only [List.filter, List.map]; ipureintro; trivial
          · simp only [List.append]
            rw [LLBCSharp.IrisWP.concreteProjShr.eq_2]
            isplitl [Hrem]; · dsimp only [remAbs]; iexact Hrem
            · rw [LLBCSharp.IrisWP.concreteProjShr.eq_1]; ipureintro; trivial

private theorem tyMatches_shrProj_guard_inv {ρ_s ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    {v : LLBC.Val} {x : Nat × Nat}
    (h : TyMatchesLLBC (.ref ρ_s (.adt (mutexGuardSpec ρ τ))) v
      (.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ ℓ : LLBC.Loan, v = .borrowShr ℓ := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | shr _ => exact ⟨_, rfl⟩
  | shrProj _ _ _ => exact ⟨_, rfl⟩

theorem guardDeref_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_nr : llbcTyHasNoRegions τ = Bool.true := by rfl)
    {name : String} (hfind_sem : lp.fnEnv name = some (guardDerefExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasMutexGuardMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (guardDerefExternOf τ hnb name) := by
  intro _ hm
  refine externFnBodySound_of_fnLean (ef := guardDerefExternOf τ hnb name)
    (fLean := guardDerefFnOf τ hnb name) hfind_sem rfl ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasMutexGuardMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [guardDerefExternOf, ExternFun.ofFnLean, guardDerefSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [guardDerefExternOf, ExternFun.ofFnLean, guardDerefSigOf,
      LLBC.FunSig.toSymbolicStub] using hl_llbc)
  have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have hm_sym := LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb
  have h_tys : (guardDerefExternOf τ hnb name).sig.toSymbolicStub.params.map Prod.snd =
      [.ref 1 (.adt (mutexGuardSpec 0 τ))] := by
    simp [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, mutexGuardSpec]
  let x : Nat × Nat := cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_tuple_pair (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))] := by
    rw [hargs_eq, hargs_cast]
    have hx : ∀ (ts : List LLBCSharp.Ty) (hts : ts = [.ref 1 (.adt (mutexGuardSpec 0 τ))])
        (x' : Nat × Nat),
        LLBCSharp.toDataTuple ts (cast (congrArg LLBCSharp.EraseTuple hts).symm x') =
          [.adt "MutexGuard" (.prod (.nat x'.1) (.nat x'.2))] := by
      intro ts hts x'; subst hts; rfl
    exact hx _ h_tys x
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [guardDerefExternOf, ExternFun.ofFnLean, guardDerefSigOf,
    LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    obtain ⟨ℓ_g, hv_in_eq⟩ := tyMatches_shrProj_guard_inv htm₀
    subst hv_in_eq
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    obtain ⟨⟨ρ_s, ℓ_s, F_g, u_g⟩, hs⟩ : ∃ x, i.shrArgs = [x] := by
      cases hs : i.shrArgs with
      | nil => rw [hs] at hshr; simp at hshr
      | cons x tl =>
        rw [hs, LLBCSharp.IrisWP.ShrTokMatch_cons_cons] at hshr
        simp only [LLBCSharp.Ty.hasRef, Bool.false_eq_true, ↓reduceIte,
          LLBCSharp.IrisWP.ShrTokMatch.nil_iff] at hshr
        rw [hshr.2.2.2.2]; exact ⟨x, rfl⟩
    rw [hs, LLBCSharp.IrisWP.ShrTokMatch_cons_cons] at hshr
    rcases hshr with ⟨hρ_eq, hℓ_eq, hsym_branch, _, _⟩
    subst hρ_eq hℓ_eq
    have hbor_g : (LLBCSharp.Ty.adt (mutexGuardSpec 0 τ)).hasBorrows = Bool.true := by
      simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows]
    rw [hbor_g] at hsym_branch
    simp only [↓reduceIte] at hsym_branch
    obtain ⟨ρ', shrAux_g, rfl⟩ := symTyMatchesShr_adt_guard_inv ht_nr hsym_branch.1
    let v_g_shr : LLBC.Val :=
      .adtShr (mutexGuardSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) shrAux_g
    letI := (LLBC.Iris.evalTySem (hlc := hlc) (GF := GF) lp.adtEnv τ).timeless_own
    iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    iclear Hprog Hall
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_g, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_in] using hlen_pb)
    rcases localBlocks' with _ | ⟨b_mp, _ | _⟩
    · simp [guardDerefPLDeclOf] at hlen_lb
    rotate_left 1; · simp [guardDerefPLDeclOf] at hlen_lb
    have h_g : calleeEnv "g" = some b_g := by simpa [guardDerefPLDeclOf] using henv "g"
    have h_mp : calleeEnv "m_ptr" = some b_mp := by simpa [guardDerefPLDeclOf] using henv "m_ptr"
    have h_ret : calleeEnv "ret" = some retBlock := by simpa [guardDerefPLDeclOf] using henv "ret"
    irevert Hargs
    rw [hvs_in, hv_in_llbc]
    dsimp only [List.zip, List.zipWith]
    iintro Hargs
    icases BI.BigSepL.bigSepL_singleton.mp $$ Hargs with ⟨_, Hown0⟩
    icases (UnsafeAutomation.ownVal_borrowShr_elim γt ℓ_s vs_in) $$ Hown0 with
      ⟨%a_g, #Haddr_g, %hvs_eq⟩
    subst hvs_eq
    irevert Htoks
    rw [hs]
    dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
    iintro ⟨⟨%a_g', Hshr_f, #Haddr_g'⟩, _⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_g Haddr_g' with %ha_g_eq
    subst ha_g_eq
    icases LLBCSharp.IrisWP.shrLoanTokFrac_extract_uniform γt ℓ_s F_g v_g_shr $$ Hshr_f with
      ⟨%q_g, Hshr_tok, Hrem_g⟩
    irevert Hshr_tok
    unfold LLBC.Iris.shrLoanTok
    iintro ⟨%a_g'', #Haddr_g'', Hshr_cells⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_g Haddr_g'' with %ha_g_eq'
    subst ha_g_eq'
    irevert Hshr_cells
    unfold LLBC.Iris.shrValCells
    erw [hadt.2 ρ' τ]
    dsimp only [mutexGuardSemAdtEntry]
    unfold mutexGuardAdtShr
    iintro ⟨%mid, %mgid, %γ_rd, %γ_pk, %γ_sh_lk, %γ_m, %γ_mgshr, %γ_sv, %cid_lk,
      %a_m, %q_m, %u_shr, %hv_cur,
      ⟨%hmv, %hshr_aux, %hshr_plain, %hsend_T, %hsem_T, %hsync_T⟩,
      #Hreg, #Hsv, HI_shr, Ha_g_c, #Hcinv_mg, Ho_mgshr⟩
    injection hmv with hm1 hm2
    injection hm1 with hmid_eq; injection hm2 with hmgid_eq
    subst hmid_eq hmgid_eq hshr_aux
    irevert Hwp
    have hwp_rw : guardDerefFnOf τ hnb name args =
        guardDerefFnOf τ hnb name (cast (congrArg LLBCSharp.EraseTuple h_tys).symm x) := by
      rw [hargs_cast]; rfl
    rw [hwp_rw]
    erw [cast_eq]
    dsimp only [guardDerefFnOf]
    iintro Hwp
    irevert Hblocks
    dsimp only [guardDerefExternOf, ExternFun.ofFnLean, guardDerefPLDeclOf,
      List.map, List.zip, List.zipWith, List.replicate]
    simp only [List.cons_append, List.nil_append]
    rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbg_sz, Hbg_sl, Hbmp_sz, Hbmp_sl, _⟩
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    have hno_mut_sig : (guardDerefSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
      simp [guardDerefSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasMutSignature, toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
        LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_sym, hm_any]
    have hret_eq : eraseTy (toSymbolicTy τ) =
        LLBCSharp.EraseReturn (E := SpecE) (guardDerefSigOf τ name).toSymbolicStub := by
      rw [LLBCSharp.EraseReturn, hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut_sig]
      simp [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWithFail_cast_ret _ hret_eq]
    dsimp only [guardDerefCore]
    rw [wpWithFail_bind_eq]
    iintro Hwp
    imod (wpWith_mutexguard_unpack hm'
        (SpecCall.mk "mutexguard" "deref" [.adt "MutexGuard" (.prod (.nat x.1) (.nat x.2))]
          (some (1, .bot τ)) (.data (eraseTyData (toSymbolicTy τ))))
        rfl
        { Idx := DataVal,
          Pre := fun hv => mutexGuardModel x.2 (1 : _root_.Iris.Qp).half hv,
          Post := fun hv r => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝ ∗
            mutexGuardModel x.2 (1 : _root_.Iris.Qp).half hv) }
        (by simp [mutexGuardMagicSpec]))
        $$ Hwp with ⟨%hv_spec, Hmg_cli, Hpost_deref⟩
    have hsub_mg : ↑((LLBC.Iris.libSyncN .@ (1 : Nat)) .@ x.2) ⊆ E :=
      CoPset.subseteq_trans (libSyncN_sub_syncN_idx 1 x.2) hsub
    haveI := P_guard_shr_timeless (hlc := hlc) (GF := GF) τ (LLBC.Iris.evalTySem lp.adtEnv τ)
      a_m x.1 x.2 γ_rd γ_pk γ_sh_lk γ_m cid_lk q_m hv_cur
    imod (_root_.Iris.CancelableInvariant.acc hsub_mg) $$ Hcinv_mg Ho_mgshr with
      ⟨Hbody_mg, Ho_mgshr, Hclose_mg⟩
    iunfold P_guard_shr at Hbody_mg
    icases Hbody_mg with ⟨%hv_orig, >%hp_mg, Ho_lk_inv, Ho_m_inv,
      Hmod_inv, #Hreg_inv, >Hmg_inv, Hrd_inv, Hpk_inv⟩
    icases mutexGuardModel_agree $$ Hmg_inv Hmg_cli with %heq_hv
    subst heq_hv
    imod Hclose_mg $$ [Ho_lk_inv Ho_m_inv Hmod_inv Hmg_inv Hrd_inv Hpk_inv] with _
    · inext
      unfold P_guard_shr
      iexists hv_orig
      isplitl []; · ipureintro; exact hp_mg
      iframe Ho_lk_inv Ho_m_inv Hmod_inv Hreg_inv Hmg_inv Hrd_inv Hpk_inv
    have hshr_sym : ShrPlainValTy (toSymbolicTy τ) u_shr hv_cur := by
      apply ShrPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hshr_plain
    obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hshr_sym.valHasType
    ispecialize Hpost_deref $$ %z_cur [Hmg_cli]
    · isplitl []; · ipureintro; exact hz_cur
      · iexact Hmg_cli
    imod Hpost_deref with Hwp_ret
    irevert Hwp_ret; rw [wpWithFail_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    iapply LLBC.Iris.lwp_of_wp
    dsimp only [guardDerefExternOf, ExternFun.ofFnLean, guardDerefPLDeclOf, guardDerefPLBody]
    icases (PL.Iris.pointsToSlice_singleton ⟨b_g, 0⟩ (.own 1) (.ptr a_g)).mp $$ Hbg_sl with Hbg_c
    icases (PL.Iris.pointsToSlice_singleton ⟨b_mp, 0⟩ (.own 1) .bot).mp $$ Hbmp_sl with Hbmp_c
    icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
    iapply (wp_callWrap_bind (lbs := [b_g, b_mp]) (retBlock := retBlock) (retSz := 1))
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand,
      PL.Iris.toRuntimePlace]
    rw [h_g, h_mp, h_ret]
    dsimp only
    iapply PL.Iris.wp_seq
    rw [show ((PL.Iris.Expr.val (.val [.ptr ⟨b_mp, 0⟩])).store
          (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1)) =
        (PL.Iris.EctxItem.storeR (.val (.val [.ptr ⟨b_mp, 0⟩]))).fillItem
          (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1) from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.storeR (.val (.val [.ptr ⟨b_mp, 0⟩]))))
    rw [show (((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1).load 1) =
        (PL.Iris.EctxItem.load 1).fillItem
          ((PL.Iris.Expr.val (.val [.ptr ⟨b_g, 0⟩])).load 1) from rfl]
    iapply (PL.Iris.wp_bind_fillItem (.load 1))
    iapply (PL.Iris.wp_load_cell (addr := ⟨b_g, 0⟩) (dq := .own 1) (c := .ptr a_g)) $$ Hbg_c
    iintro !> Hbg_c
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply (PL.Iris.wp_load_cell (addr := a_g) (dq := .own q_g) (c := .ptr a_m)) $$ Ha_g_c
    iintro !> Ha_g_c
    iapply (PL.Iris.wp_store_cell (addr := ⟨b_mp, 0⟩) (old_c := .bot) (c := .ptr a_m)) $$ Hbmp_c
    iintro !> Hbmp_c
    dsimp only [PL.Iris.RtVal.unit]
    iintro !>
    imod (LLBC.Iris.loanAddrTok_alloc (a_m.shift 1)) with ⟨%ℓ_ret, #Haddr_ret⟩
    pl_steps
    -- Split `HI_shr` into `HI_shr_out` (`q_g.half`) and `HI_shr_keep` (`q_g.half`)
    irevert HI_shr
    rw [← _root_.Iris.Qp.half_add_half q_g]
    iintro HI_shr
    icases ((LLBC.Iris.evalTySem lp.adtEnv τ).fractional_shr γt (a_m.shift 1) u_shr).fractional
        q_g.half q_g.half |>.mp $$ HI_shr with ⟨HI_shr_keep, HI_shr_out⟩
    ihave Hshr_cells_out : LLBC.Iris.shrValCells (GF := GF) γt q_g.half (a_m.shift 1) u_shr $$
        [HI_shr_out]
    · iapply (LLBC.Iris.evalTySem_shr_iff_shrValCells hshr_plain).mp $$ HI_shr_out
    let F_ret : LLBCSharp.IrisWP.PosFrac := LLBCSharp.IrisWP.PosFrac.const q_g.half
    ihave Hshr_loan_out : LLBCSharp.IrisWP.shrLoanTokFrac (GF := GF) γt ℓ_ret
        F_ret.toShrFrac u_shr $$ [Hshr_cells_out]
    · rw [LLBCSharp.IrisWP.PosFrac.const_toShrFrac]
      iapply (LLBCSharp.IrisWP.shrLoanTokFrac_const_equiv γt ℓ_ret q_g.half u_shr).mpr
      unfold LLBC.Iris.shrLoanTok
      iexists (a_m.shift 1)
      iframe Haddr_ret Hshr_cells_out
    have htm_ret : TyMatchesLLBC (guardDerefSigOf τ name).toSymbolicStub.retTy
        (.borrowShr ℓ_ret) hv_cur :=
      .shr hnb
    have hproj_sig : (guardDerefSigOf τ name).toSymbolicStub.hasProjSig = Bool.true := by
      simp [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
        LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows, toSymbolicTy, mutexGuardSpec,
        LLBC.AdtSpec.hasBorrows]
    have hreg10 : (guardDerefSigOf τ name).toSymbolicStub.regions = [1, 0] := rfl
    ihave h_reclaim :
        (LLBCSharp.IrisWP.rawShrTokBag γt [(ℓ_ret, F_ret.toShrFrac, u_shr)] ={E}=∗
          LLBCSharp.IrisWP.rawShrTokBag γt [(ℓ_s, F_g.toShrFrac, v_g_shr)]) $$
        [HI_shr_keep Ha_g_c Ho_mgshr Hrem_g]
    · iintro Hbag_out
      irevert Hbag_out
      dsimp only [LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
      iintro ⟨⟨%a_ret', Hloan_out, _⟩, _⟩
      have Hloan_out' :
          LLBCSharp.IrisWP.shrLoanTokFrac (GF := GF) γt ℓ_ret F_ret.toShrFrac u_shr ⊢
            ∃ a_out', (ℓ_ret ↦addr a_out') ∗ LLBC.Iris.shrValCells γt q_g.half a_out' u_shr := by
        rw [LLBCSharp.IrisWP.PosFrac.const_toShrFrac]
        exact (LLBCSharp.IrisWP.shrLoanTokFrac_const_equiv γt ℓ_ret q_g.half u_shr).mp
      icases Hloan_out' $$ Hloan_out with ⟨%a_ret'', #Haddr_ret'', Hcells_ret⟩
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_ret Haddr_ret'' with %ha_ret_eq
      subst ha_ret_eq
      ihave HI_shr_back : (LLBC.Iris.evalTySem lp.adtEnv τ).shr γt q_g.half (a_m.shift 1) u_shr $$
          [Hcells_ret]
      · iapply (LLBC.Iris.evalTySem_shr_iff_shrValCells hshr_plain).mpr $$ Hcells_ret
      icases ((LLBC.Iris.evalTySem lp.adtEnv τ).fractional_shr γt (a_m.shift 1) u_shr).fractional
          q_g.half q_g.half |>.mpr $$ [HI_shr_keep HI_shr_back] with HI_shr_full
      · iframe HI_shr_keep HI_shr_back
      irevert HI_shr_full
      rw [_root_.Iris.Qp.half_add_half q_g]
      iintro HI_shr_full
      ihave Htok_in : LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_s F_g.toShrFrac v_g_shr $$
          [HI_shr_full Ha_g_c Ho_mgshr Hrem_g]
      · iapply Hrem_g
        iexists a_g
        isplitl []; · iexact Haddr_g
        iexists x.1, x.2, γ_rd, γ_pk, γ_sh_lk, γ_m, γ_mgshr, γ_sv, cid_lk,
          a_m, q_m, u_shr, hv_cur
        isplitl []; · ipureintro; exact ⟨rfl, rfl, hshr_plain, hsend_T, hsem_T, hsync_T⟩
        iframe Hreg Hsv HI_shr_full Ha_g_c Hcinv_mg Ho_mgshr
      imodintro
      isplitl [Htok_in]; · iexists a_g; iframe Htok_in Haddr_g
      · ipureintro; trivial
    unfold LLBCSharp.IrisWP.funSpecPost
    rw [hi_fd]
    dsimp only [guardDerefExternOf, ExternFun.ofFnLean]
    simp only [hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut_sig, hproj_sig,
      Bool.false_eq_true, ↓reduceIte]
    iexists (.borrowShr ℓ_ret), hv_cur, [], [(1, ℓ_ret, F_ret, u_shr)]
    isplitl []
    · ipureintro
      refine ⟨by rfl, rfl, rfl, by rfl, htm_ret, rfl, ?_⟩
      simp only [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.IrisWP.llbcShrLeaves]
      rw [LLBCSharp.IrisWP.ShrTokMatch_cons_cons]
      simp [hnb, LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb,
        hshr_sym, hshr_sym.sizeof_eq]
    isplitl []
    · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      isplitl []
      · iexists (a_m.shift 1); iframe Haddr_ret; ipureintro; rfl
      · ipureintro; trivial
    isplitl [Hshr_loan_out]
    · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag, LLBCSharp.IrisWP.rawShrTok]
      isplitl [Hshr_loan_out]; · iexists (a_m.shift 1); iframe Hshr_loan_out Haddr_ret
      · ipureintro; trivial
    isplitl [HΨ]
    · have hwrap := UnsafeAutomation.wrapReturnData_eq_of_noMut (E := SpecE) (guardDerefSigOf τ name).toSymbolicStub
          hno_mut_sig (dataToEraseTy (toSymbolicTy τ) z_cur)
      dsimp only [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
      rw [toDataVal_dataToEraseTy, hz_cur] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · rw [hreg10]
      dsimp only [List.map, List.zip, List.zipWith]
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitr []
      · -- Region `1`: `shrIn = [(ℓ_ret, F_ret.toShrFrac, u_shr)]`, `shrOut = [(ℓ_s, F_g.toShrFrac, v_g_shr)]`
        rw [hv_in_llbc, hs]
        dsimp only [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.FunSig.emitBack, Bool.not_false,
          List.map, List.zipWith, List.flatten]
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
          LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
          LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
          mutexGuardSpec]
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
        isplit
        · iintro _ ⟨Hbag_in, _⟩
          imod h_reclaim $$ Hbag_in with Hbag_out
          imodintro
          isplitl [Hbag_out]; · iexact Hbag_out
          · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro
        · iintro %loanHVs %Φ_fail %Ψ %hlen_lh Hwp_u ⟨_, _, Hbag_in, _⟩
          have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
          subst hnil
          irevert Hwp_u
          dsimp only [LLBCSharp.IrisWP.unitBackITree]
          unfold wpMWithFail
          rw [wpWithFail_ret]
          iintro Hfupd_Ψ; imod Hfupd_Ψ with HΨ_u
          imod h_reclaim $$ Hbag_in with Hbag_out
          imodintro
          iexists []; isplitl []; · ipureintro; rfl
          iframe HΨ_u Hbag_out
          isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.length, List.take]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.length, List.drop]; ipureintro; trivial
          · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro
      · -- Region `0`: all slot lists `[]`
        iapply BI.BigSepL.bigSepL_singleton.mpr
        rw [hv_in_llbc, hs]
        dsimp only [guardDerefSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.FunSig.emitBack, Bool.not_false,
          List.map, List.zipWith, List.flatten]
        simp [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
          LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
          LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
          mutexGuardSpec]
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
        isplit
        · iintro _ _; imodintro
          isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
          · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro
        · iintro %loanHVs %Φ_fail %Ψ %hlen_lh Hwp_u _
          have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
          subst hnil
          irevert Hwp_u
          dsimp only [LLBCSharp.IrisWP.unitBackITree]
          unfold wpMWithFail
          rw [wpWithFail_ret]
          iintro Hfupd_Ψ; imod Hfupd_Ψ with HΨ_u; imodintro
          iexists []; isplitl []; · ipureintro; rfl
          iframe HΨ_u
          isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs; simp only [List.length, List.take]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut; simp only [List.length, List.drop]; ipureintro; trivial
          isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
          · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro

end MutexExterns

section SharedMgExternTable

def mgExternFuns : List (ExternFunNested SpecE) :=
  [ (mutex3NewExternOf .int "mutex_new").toNested,
    (mutex3IntoInnerExternOf .int "mutex_into_inner").toNested,
    (mutex3LockExternOf .int rfl "mutex_lock").toNested,
    guardDerefMutExternOf .int rfl "guard_deref_mut",
    (guardDerefExternOf .int rfl "guard_deref").toNested,
    (guardDropExternOf .int rfl "guard_drop").toNested ]

theorem mgExternFuns_wf : ∀ ef ∈ mgExternFuns, ef.WellFormed := by
  intro ef hef
  simp only [mgExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ExternFun.toNested_wellFormed (mutex3NewExtern_wf .int "mutex_new") (by decide)
  · exact ExternFun.toNested_wellFormed (mutex3IntoInnerExtern_wf .int "mutex_into_inner") (by decide)
  · exact ExternFun.toNested_wellFormed (mutex3LockExtern_wf .int rfl "mutex_lock") (by decide)
  · exact guardDerefMutExtern_wf .int rfl "guard_deref_mut"
  · exact ExternFun.toNested_wellFormed (guardDerefExtern_wf .int rfl "guard_deref") (by decide)
  · exact ExternFun.toNested_wellFormed (guardDropExtern_wf .int rfl "guard_drop") (by decide)

noncomputable def mgExternFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv (mgExternFuns.map fun ef => (ef.sig.name, ef.fSem)) fun _ => none


/-- Shared Stage 1b `ExternFnBodySoundNested` discharge for the standard 6-extern
    `Mutex<Int>` / `MutexGuard<'0, Int>` table `mgExternFuns`. -/
theorem mgExternFuns_sound {hlc : HasLC} {st : _root_.Iris.Stuckness} {GF : BundledGFunctors}
    [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [MutexGuardGpreS GF]
    {lp : LinkedProgNested SpecE}
    (hext : lp.externFuns = mgExternFuns)
    (hnd : (lp.allSigs.map (·.name)).Nodup)
    (hadt : HasMutexGuardAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      HasMutexGuardMagicSpecs (hlc := hlc) (GF := GF) MSpecs) :
    ∀ ef ∈ lp.externFuns,
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      @ExternFnBodySoundNested hlc st GF _ SpecE MSpecs lp ef := by
  rcases lp with ⟨externFuns, safeFuns, safeFnEnv, adtEnv, adtEnv_wf⟩
  dsimp only at hext hnd hadt hm ⊢
  subst hext
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS
    { externFuns := mgExternFuns, safeFuns := safeFuns, safeFnEnv := safeFnEnv,
      adtEnv := fun {_ _ _} => adtEnv, adtEnv_wf := fun {_ _ _} => adtEnv_wf }
  intro ef hef
  simp only [mgExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mgExternFuns]) ?_
    exact mutex3New_externFnBodySound hadt .int rfl rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mgExternFuns]) ?_
    exact mutex3IntoInner_externFnBodySound hadt .int rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mgExternFuns]) ?_
    exact mutex3Lock_externFnBodySound hadt .int rfl rfl hm
  · exact guardDerefMut_externFnBodySoundNested hadt .int rfl rfl rfl (fun _ => rfl) rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mgExternFuns]) ?_
    exact guardDeref_externFnBodySound hadt .int rfl rfl rfl hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd
      (by simp [mgExternFuns]) ?_
    exact guardDrop_externFnBodySound hadt .int rfl rfl rfl hm

end SharedMgExternTable

end LeanDev.LLBC.MutexGuardLib
