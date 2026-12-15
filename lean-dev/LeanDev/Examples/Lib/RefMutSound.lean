import LeanDev.Examples.Lib.RefMutSpecs

/-!
# Reusable 3-State `RefCell<T>` & `RefMut<'a, T>` Body Soundness (`RefMutSound`)

Extern function body soundness proofs (`ExternFnBodySound` / `ExternFnBodySoundNested`)
for the 3-state `RefCell<T>` & `RefMut<'a, T>` (`hForget` unconditional) library:
- `refcell3New_externFnBodySound`
- `refcell3IntoInner_externFnBodySound`
- `refcell3BorrowMut_externFnBodySound`
- `refmutDerefMut_externFnBodySoundNested`
- `refmutDrop_externFnBodySound`
-/

namespace LeanDev.LLBC.RefMutLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.Examples.Lib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode
open _root_.Iris.ProgramLogic

section BodySoundness

private theorem wpWithFail_refcell3_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : HasRefMutMagicSpecs MSpecs)
    {M : CoPset} {Φ_fail : FailPost GF}
    (op : String) (args : List DataVal) (ret : SpecRetShape) (extra : Option (Qp × LLBC.Val))
    (Φ : ret.TypeOf → IProp GF)
    (spec : HoareMagicSpec GF SpecE ⟨"refcell3", op, args, extra, ret⟩)
    (hspec : refCell3MagicSpec (hlc := hlc) (GF := GF) γt ⟨"refcell3", op, args, extra, ret⟩ = some spec) :
    wpWithFail (MSpecs γt) M Φ_fail (SpecE.call "refcell3" op args ret extra) Φ ⊢
      |={M}=> ∃ i : spec.Idx, spec.Pre i ∗
        (∀ x : ret.TypeOf, spec.Post i x -∗ |={M}=> Φ x) := by
  simp only [UnsafeAutomation.wpWithFail_specE_call]
  iintro Hrun
  imod (hm γt ⟨"refcell3", op, args, extra, ret⟩ M Φ (.inl rfl)) $$ Hrun with Hspec
  irevert Hspec
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains, MagicSpecs.ofHoare, hspec]
  iintro H; iexact H

private theorem wpWithFail_refmut_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefMutGpreS GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hm : HasRefMutMagicSpecs MSpecs)
    {M : CoPset} {Φ_fail : FailPost GF}
    (op : String) (args : List DataVal) (ret : SpecRetShape) (extra : Option (Qp × LLBC.Val))
    (Φ : ret.TypeOf → IProp GF)
    (spec : HoareMagicSpec GF SpecE ⟨"refmut", op, args, extra, ret⟩)
    (hspec : refMutMagicSpec (hlc := hlc) (GF := GF) γt ⟨"refmut", op, args, extra, ret⟩ = some spec) :
    wpWithFail (MSpecs γt) M Φ_fail (SpecE.call "refmut" op args ret extra) Φ ⊢
      |={M}=> ∃ i : spec.Idx, spec.Pre i ∗
        (∀ x : ret.TypeOf, spec.Post i x -∗ |={M}=> Φ x) := by
  simp only [UnsafeAutomation.wpWithFail_specE_call]
  iintro Hrun
  imod (hm γt ⟨"refmut", op, args, extra, ret⟩ M Φ (.inr rfl)) $$ Hrun with Hspec
  irevert Hspec
  simp [refMutAllMagicSpecs, MagicSpecs.ofDomains, MagicSpecs.ofHoare, hspec]
  iintro H; iexact H

/-! ### `refcell_new` & `refcell_into_inner` Soundness -/

theorem refcell3New_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasRefMutAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (refcell3NewExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefMutMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refcell3NewExternOf τ name) := by
  intro _ hm
  refine externFnBodySound_unary_plain' (ef := refcell3NewExternOf τ name)
    (fLean := refcell3NewFnOf τ name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ _ _
    hplain_in calleeEnv b_x localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasRefMutMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  unpack_callee_frame
  have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_arg_llbc (toDataVal (toSymbolicTy τ) x) := by
    simpa [UnsafeAutomation.toLLBCTy_toSymbolicTy] using (OwnPlainValTy.to_llbc.mp hplain_in)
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
  imod (LLBC.Iris.pcell_alloc (GF := GF) [.lit (.int 0)]) with ⟨%cid_f, Hauth_f, Hfrag_f, Hpark_f⟩
  imod (LLBC.Iris.pcell_alloc (GF := GF) vs_in) with ⟨%cid_v, Hauth_v, Hfrag_v, Hpark_v⟩
  imod (_root_.Iris.ghost_map_alloc_empty (K := _root_.Iris.GName)
      (V := _root_.Iris.Qp × LLBC.Val) (H := GhostKit.NatMapF)) with ⟨%γ_rd, Hmap⟩
  imod (refCellPark_alloc (GF := GF)) with ⟨%γ_pk, Hpk⟩
  imod (refCell3State_alloc (GF := GF) γ_rd (toDataVal (toSymbolicTy τ) x, 0)) with
    ⟨%rcid, #HrdReg, Hm1, Hm2⟩
  irevert Hwp
  erw [cast_eq]
  dsimp only [refcell3NewFnOf]
  have hret_eq : Nat =
      LLBCSharp.EraseReturn (E := SpecE) (refcellNewSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, refCellSpec]
  erw [wpWithFail_cast_ret _ hret_eq]
  dsimp only [refcell3NewCore]
  iintro Hwp
  imod (wpWithFail_refcell3_unpack hm'
      "new" [toDataVal (toSymbolicTy τ) x] (.data (.adt "RefCell" .nat)) (some (1, .bot τ)) _
      { Idx := DataVal,
        Pre := fun hv => iprop(⌜hv = toDataVal (toSymbolicTy τ) x ∧
          DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝),
        Post := fun hv res => iprop(∃ rcid' : _root_.Iris.GName,
          ⌜res = rcid'⌝ ∗ refCell3Model rcid' (1 : _root_.Iris.Qp).half (hv, 0)) }
      (by simp [refCell3MagicSpec]))
      $$ Hwp with ⟨%hv_idx, ⟨%hhv_eq, _⟩, Hpost⟩
  subst hhv_eq
  ispecialize Hpost $$ %rcid [Hm2]
  · iexists rcid; isplitl []; · ipureintro; rfl
    · iexact Hm2
  imod Hpost with HΨ
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_refcell_new_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs_x := vs_in)
    (Φ := funSpecPost γt E i) τ.sizeof_pos hlen_vs h_x h_ret) $$ Hret_sz Hret_sl [Hbx_sz Hbx_sl]
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, hlen_vs]; iframe Hbx_sz Hbx_sl
  iintro !>
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have hsz_sym := toSymbolicTy_sizeof_eq τ
  let ownAux : LLBC.ModelVal := .prod (.nat cid_f) (.prod (.nat cid_v) (.prod (.nat γ_rd) (.nat γ_pk)))
  let v_ret_llbc : LLBC.Val := .adt (refCellSpec τ) (.nat rcid) ownAux (.lit (.int 0) :: vs_in)
  have hplain_ret : OwnPlainValTy (.adt (refCellSpec τ)) v_ret_llbc (.adt "RefCell" (.nat rcid)) := by
    refine OwnPlainValTy.adt (s := refCellSpec τ) (mv := .nat rcid) (ownAux := ownAux)
      (vs := .lit (.int 0) :: vs_in) (.nat rcid) ?_
    simp [refCellSpec_sizeof, hlen_vs]; omega
  have htm_ret : TyMatchesLLBC i.fd.retTy v_ret_llbc (.adt "RefCell" (.nat rcid)) := by
    rw [hi_fd]
    refine .plain ?_ hplain_ret
    simp only [refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, refCellSpec, Bool.or_false,
      List.isEmpty_nil]
    rw [← LLBCSharp.toSymbolicTy_hasBorrows]; exact hnb
  have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [hi_fd, refcellNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, refCellSpec, hm_any, hnb_mut]
  have hlen_vs_ret : (.lit (.int 0) :: vs_in : PL.PLVal).length = i.fd.retTy.sizeof := by
    simp [hi_fd, refcellNewSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.sizeof, refCellSpec_sizeof, hlen_vs]; omega
  have hlen_v_ret : v_ret_llbc.sizeof = i.fd.retTy.sizeof := by
    rw [hi_fd]
    simp [v_ret_llbc, LLBC.Val.sizeof, refcellNewSigOf, LLBC.FunSig.toSymbolicStub,
      toSymbolicTy, LLBCSharp.Ty.sizeof, refCellSpec_sizeof]
  iapply (extern_post_plain v_ret_llbc (.adt "RefCell" (.nat rcid)) hno_mut_sig hlen_vs_ret
    htm_ret.isLLBC htm_ret.hasOuterLoan_false hlen_v_ret htm_ret
    (by simp [hi_fd, refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, llbcShrLeaves]))
      $$ [Hown_eval Hauth_f Hfrag_f Hpark_f Hauth_v Hfrag_v Hpark_v Hmap Hm1 Hpk] [HΨ] []
  · unfold LLBC.Iris.ownVal
    isplitl []
    · unfold LLBC.Iris.HasValConcretizes
      ipureintro
      refine ⟨rfl, ?_⟩
      simp [refCellSpec_sizeof, hlen_vs]; omega
    · unfold LLBC.Iris.ownValCellsNoAddr
      erw [hadt.1 τ]
      isplitl []
      · ipureintro; simp [refCellSpec_sizeof, hlen_vs]; omega
      dsimp only [refCell3SemAdtEntry, refCell3AdtOwn]
      iexists rcid, γ_rd, γ_pk, cid_f, cid_v, v_arg_llbc, (toDataVal (toSymbolicTy τ) x),
        0, none, [.lit (.int 0)], vs_in
      isplitl []
      · ipureintro
        refine ⟨rfl, rfl, rfl, rfl, hlen_vs, hplain_llbc, ?_, rfl⟩
        intro hsend
        exact LLBC.Iris.evalTySem_send hsend
      iframe HrdReg Hauth_f
      isplitl [Hpark_f]; · iexists 1; iexact Hpark_f
      iframe Hfrag_f Hauth_v
      isplitl [Hpark_v]; · iexists 1; iexact Hpark_v
      isplitl [Hfrag_v Hown_eval]
      · unfold cellInnerPerm; iexists vs_in
        iframe Hfrag_v
        iexact Hown_eval
      iframe Hm1
      isplitl [Hmap]
      · unfold refCell3RdToken; iexact Hmap
      iexists 1; iexact Hpk
  · imodintro
    have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (refcellNewSigOf τ name).toSymbolicStub rfl rcid
    dsimp only [refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal,
      LLBC.toModelVal, LLBC.AdtSpec.model, LLBC.AdtSpec.name, refCellSpec] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · rw [hi_fd]
    have hreg_nil : (refcellNewSigOf τ name).toSymbolicStub.regions = [] := rfl
    rw [hreg_nil, List.map_nil, List.zip_nil_left]
    iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

theorem refcell3IntoInner_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasRefMutAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (refcell3IntoInnerExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefMutMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refcell3IntoInnerExternOf τ name) := by
  intro _ hm
  refine externFnBodySound_unary_plain' (ef := refcell3IntoInnerExternOf τ name)
    (fLean := refcell3IntoInnerFnOf τ name) hfind_sem rfl rfl
    (by simpa [toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
      LLBC.TyList.hasBorrows, refCellSpec, LLBCSharp.toSymbolicTy_hasBorrows] using hnb)
    rfl ?_
  intro instGS γt E hsub i _ hi_fd x vs_in v_arg_llbc _ _ hhvs_eq _
    hplain_in calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasRefMutMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  unpack_callee_frame
  dsimp only [toSymbolicTy, toDataVal] at hplain_in hhvs_eq
  obtain ⟨mv_in, ownAux_in, vs_in', rfl, hhv_eq, hmv_in, hlen_in⟩ :=
    OwnPlainValTy.inv_adt hplain_in
  dsimp only [refCellSpec] at hmv_in
  let rcid_x : Nat := x
  have hrcid_eq : mv_in = .nat rcid_x := by
    cases hmv_in with
    | nat n =>
      dsimp only [LLBC.toModelVal, LLBC.AdtSpec.model, refCellSpec] at hhv_eq
      injection hhv_eq with _ heq
      injection heq with heq'
      change x = n at heq'
      dsimp only [rcid_x]
      rw [heq']
  subst hrcid_eq
  iintro #Hprog #Hall Hown_in Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl _
  iclear Hprog Hall
  have hadt_own :
      LLBC.Iris.ownVal (GF := GF) γt (.adt (refCellSpec τ) (.nat rcid_x) ownAux_in vs_in') vs_in ⊢
        ⌜vs_in = vs_in'⌝ ∗ refCell3AdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt (.nat rcid_x) ownAux_in vs_in' := by
    unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    erw [hadt.1 τ]
    dsimp only [refCell3SemAdtEntry]
    iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
    isplitl []; · ipureintro; exact hvs
    · iexact Hadt
  icases hadt_own $$ Hown_in with ⟨%hvs_eq, Hadt⟩
  subst hvs_eq
  irevert Hadt
  unfold refCell3AdtOwn
  iintro ⟨%rcid, %γ_rd, %γ_pk, %cid_f, %cid_v, %v_out, %hv_out, %flag, %optRmid, %vs_f, %vs_v,
    ⟨%hr_eq, _, %hvs_app, %hvs_f, %hlen_v, %hplain_out, _, %hopt_flag⟩,
    #HrdReg, _, _, _, Hauth_v, _, Hinner, Hm_rc, Hrd_tok, _⟩
  injection hr_eq with hrcid_eq
  subst hrcid_eq
  subst hvs_f hvs_app
  irevert Hinner
  unfold cellInnerPerm
  iintro ⟨%vs_p, Hfrag_v, Hown_out⟩
  icases LLBC.Iris.pcellAuth_frag_agree $$ Hauth_v Hfrag_v with %heq_vp
  injection heq_vp with heq_vp'; subst heq_vp'
  have hlen_full : ([PL.Cell.lit (.int flag)] ++ vs_v).length = 1 + τ.sizeof := by
    simp [hlen_v]; omega
  irevert Hbr_sz; rw [hlen_full]; iintro Hbr_sz
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  erw [cast_eq]
  dsimp only [refcell3IntoInnerFnOf]
  have hret_eq : eraseTy (toSymbolicTy τ) =
      LLBCSharp.EraseReturn (E := SpecE) (refcellIntoInnerSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
  erw [wpWithFail_cast_ret _ hret_eq]
  dsimp only [refcell3IntoInnerCore]
  rw [wpWithFail_bind_eq]
  iintro Hwp
  imod (wpWithFail_refcell3_unpack hm'
      "into_inner" [.adt "RefCell" (.nat x)] (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)) _
      { Idx := Sum DataVal (Nat × DataVal),
        Pre := fun
          | .inl hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
              refCell3Model x (1 : _root_.Iris.Qp).half (hv, 0))
          | .inr (rmid, hv) => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
              refMutModel rmid (1 : _root_.Iris.Qp).half hv ∗
              refMutGuardCinvTok τ γt x rmid),
        Post := fun
          | .inl hv, res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝)
          | .inr (_, hv), res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝) }
      (by
        simp [refCell3MagicSpec]
        exact ⟨funext fun s => by cases s <;> rfl,
          funext fun s => funext fun _ => by cases s <;> rfl⟩))
      $$ Hwp with ⟨%idx, Hpre, Hpost⟩
  have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_out hv_out := by
    apply OwnPlainValTy.to_llbc.mpr; simpa [UnsafeAutomation.toLLBCTy_toSymbolicTy] using hplain_out
  obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
  ihave %hhv_eq' : ⌜hv_out = match idx with | .inl hv => hv | .inr (_, hv) => hv⌝ $$ [Hpre Hrd_tok Hm_rc]
  · cases idx with
    | inl hv_s =>
      icases Hpre with ⟨_, Hm_s⟩
      icases refCell3Model_agree $$ Hm_rc Hm_s with %heq_m
      injection heq_m with heq_hv _
      ipureintro; exact heq_hv
    | inr p =>
      rcases p with ⟨rmid_s, hv_s⟩
      icases Hpre with ⟨_, Hm_s, Htok⟩
      irevert Htok
      unfold refMutGuardCinvTok
      iintro ⟨%_, %_, %_, %γ_rd', %_, %_, %_, %_, %_, _, HrdReg', Hrm_frag', -, -, -⟩
      icases refCellRdReg_agree $$ HrdReg HrdReg' with %hγ_rd
      subst hγ_rd
      cases optRmid with
      | none =>
        irevert Hrd_tok; unfold refCell3RdToken; iintro Hmap_e
        icases _root_.Iris.ghost_map_lookup $$ Hmap_e Hrm_frag' with %hlook
        rw [singletonRdMap_get?_eq_none] at hlook
        cases hlook
      | some rmid_l =>
        irevert Hrd_tok; unfold refCell3RdToken; iintro ⟨Hmap_s, Hm_l⟩
        icases _root_.Iris.ghost_map_lookup $$ Hmap_s Hrm_frag' with %hlook
        obtain ⟨hrm_eq, _⟩ := singletonRdMap_get?_eq_some hlook
        subst hrm_eq
        icases refMutModel_agree $$ Hm_l Hm_s with %heq_rm
        ipureintro; exact heq_rm
  ispecialize Hpost $$ %z_out []
  · cases idx with
    | inl hv_s => dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
    | inr p => rcases p with ⟨rmid_s, hv_s⟩; dsimp only at hhv_eq'; rw [← hhv_eq']; ipureintro; exact hz_out
  imod Hpost with Hcont
  irevert Hcont; rw [wpWithFail_ret]; iintro Hfupd_Ψ
  imod Hfupd_Ψ with HΨ
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_refcell_into_inner_pl_body (st := st) (E := E) (sz := τ.sizeof)
    (flag := .lit (.int flag)) (vs_v := vs_v) (Φ := funSpecPost γt E i)
    τ.sizeof_pos hlen_v h_r h_ret) $$ Hret_sz Hret_sl [Hbr_sz Hbr_sl]
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil,
      show (PL.Cell.lit (.int flag) :: vs_v).length = 1 + τ.sizeof by simp [hlen_v]; omega,
      show PL.Cell.lit (.int flag) :: vs_v = [PL.Cell.lit (.int flag)] ++ vs_v from rfl]
    iframe Hbr_sz Hbr_sl
  iintro !>
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have hsz_sym := toSymbolicTy_sizeof_eq τ
  have htm_ret : TyMatchesLLBC i.fd.retTy v_out hv_out := by
    rw [hi_fd]; exact .plain hnb hplain_sym
  have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [hi_fd, refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, refCellSpec, hm_any, hnb_mut]
  have hlen_vs_ret : vs_v.length = i.fd.retTy.sizeof := by
    simpa [hi_fd, refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      toSymbolicTy_sizeof_eq] using hlen_v
  have hv_sz : v_out.sizeof = i.fd.retTy.sizeof := by
    have h1 := hplain_sym.sizeof_eq
    simpa [hi_fd, refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] using h1
  iapply (extern_post_plain v_out hv_out hno_mut_sig hlen_vs_ret
    htm_ret.isLLBC htm_ret.hasOuterLoan_false hv_sz htm_ret
    (by rw [hi_fd]; exact LLBCSharp.IrisWP.llbcShrLeaves_eq_nil_of_hasBorrows_false hnb _ _))
      $$ [Hown_out] [HΨ] []
  · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_out).mp $$ Hown_out
  · imodintro
    have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (refcellIntoInnerSigOf τ name).toSymbolicStub rfl
      (dataToEraseTy (toSymbolicTy τ) z_out)
    dsimp only [refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
    rw [toDataVal_dataToEraseTy, hz_out] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · rw [hi_fd]
    have hreg_nil : (refcellIntoInnerSigOf τ name).toSymbolicStub.regions = [] := rfl
    rw [hreg_nil, List.map_nil, List.zip_nil_left]
    iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! ### `EqUpToRegions` Rigid-Type Helper -/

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

theorem eq_of_eqUpToRegions_of_hasNoRegions :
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

/-! ### `refcell_borrow_mut` Soundness -/

private theorem refcell3_cas_step {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (rcid γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName)
    (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId) (q : _root_.Iris.Qp)
    (hv_orig : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
        (LLBC.Iris.P_pcell a_rc .int cid_f γ_sh_f) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
        (LLBC.Iris.P_pcell (a_rc.shift 1) τ cid_v γ_sh_v) -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) γ_rc
        (P_refcell3 τ I_T γt rcid γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_f q -∗
      _root_.Iris.CancelableInvariant.own γ_sh_v q -∗
      _root_.Iris.CancelableInvariant.own γ_rc q -∗
      refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig, 0) -∗
      WP (PL.Iris.Expr.cas (.val (.val [.ptr a_rc]))
          (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int (-1))]))) @ st; E
        [{ fun rv => iprop(⌜rv = .val [.true]⌝ ∗
            ∃ (rmid : _root_.Iris.GName) (v_v : LLBC.Val) (vs_v : PL.PLVal),
              ⌜LLBC.OwnPlainValTyLLBC τ v_v hv_orig ∧ vs_v.length = τ.sizeof⌝ ∗
              refMutReg rmid (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q) ∗
              ((a_rc.shift 1) ↦slice{.own 1} vs_v) ∗
              I_T.own γt v_v vs_v ∗
              refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig, -1) ∗
              refMutModel rmid (1 : _root_.Iris.Qp).half hv_orig ∗
              refMutModel rmid (1 : _root_.Iris.Qp).half hv_orig ∗
              (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
              (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
              LLBC.Iris.pcellFrag cid_v none ∗
              refCellPark γ_pk (1 : _root_.Iris.Qp).half q.half ∗
              LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q.half ∗
              _root_.Iris.CancelableInvariant.own γ_sh_f q.half ∗
              _root_.Iris.CancelableInvariant.own γ_sh_v q.half ∗
              _root_.Iris.CancelableInvariant.own γ_rc q.half) }] := by
  letI := I_T.timeless_own
  haveI : ∀ γt c v, BI.Timeless (PROP := IProp GF) (cellInnerPerm I_T γt c v) := fun γt c v => by
    unfold cellInnerPerm; infer_instance
  iintro #Hcf #Hcv #Hrc Hof Hov Horc Hm_in
  iapply (_root_.Iris.twp.atomic (s := st) (E₁ := E)
      (E₂ := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid)) \ ↑(LLBC.Iris.pcellN .@ cid_f)))
  icases (_root_.Iris.Fractional.fractional
      (Φ := fun p => _root_.Iris.CancelableInvariant.own (GF := GF) γ_rc p) q.half q.half).mp
    $$ [Horc] with ⟨Horc_acc, Horc_keep⟩
  · rw [_root_.Iris.Qp.half_add_half]; iexact Horc
  have hsub_rc := CoPset.subseteq_trans (libSyncN_tag_sub_syncN 0 rcid) hsub
  imod _root_.Iris.CancelableInvariant.acc hsub_rc $$ Hrc Horc_acc with ⟨HP_rc, Horc_acc, Hclose_rc⟩
  iunfold P_refcell3 at HP_rc
  icases HP_rc with (HP_unb | HP_mut | HP_leak)
  · icases HP_unb with >⟨%v_v, %hv_x, %q_idle, %hplain_v, Hff, HI_v, Hm_rc, Hrd_map, Hpk⟩
    icases refCell3Model_agree $$ Hm_in Hm_rc with %heq_m
    injection heq_m with hhv_eq _
    subst hhv_eq
    icases (_root_.Iris.Fractional.fractional
        (Φ := fun p => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f p) q.half q.half).mp
      $$ [Hof] with ⟨Hof_acc, Hof_keep⟩
    · rw [_root_.Iris.Qp.half_add_half]; iexact Hof
    have hsub_f := pcellN_cid_sub_diff_libSyncN cid_f 0 rcid hsub
    imod _root_.Iris.CancelableInvariant.acc hsub_f $$ Hcf Hof_acc with ⟨HP_f, Hof_acc, Hclose_f⟩
    iunfold LLBC.Iris.P_pcell at HP_f
    icases HP_f with (>⟨%vs_f, %q_f, %hlen_f, Ha_f, Haf, Hpk_f⟩ |
        >⟨%q_f, Haf_none, -, -⟩)
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf Hff with %heq_f
      injection heq_f with heq_f'
      subst heq_f'
      irevert Ha_f
      rw [(PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int 0))).to_eq]
      iintro Ha_f
      imod (LLBC.Iris.pcellAuth_frag_update [PL.Cell.lit (PL.Lit.int (-1))]) $$ Haf Hff with ⟨Haf', Hff'⟩
      imod (refMutState_alloc (rcid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q) hv_orig)
        with ⟨%rmid, #Hreg, Hrm1, Hrm2⟩
      imod (_root_.Iris.ghost_map_insert (H := GhostKit.NatMapF) rmid ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))
          (_root_.Iris.Std.LawfulPartialMap.get?_empty (M := GhostKit.NatMapF) (k := rmid)))
        $$ Hrd_map with ⟨Hrd_map', Hrm_frag_full⟩
      icases (_root_.Iris.ghost_map_elem_fractional (H := GhostKit.NatMapF) γ_rd rmid
          ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))).fractional
          (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half |>.mp
        $$ [Hrm_frag_full] with ⟨Hrm_frag1, Hrm_frag2⟩
      · rw [_root_.Iris.Qp.half_add_half]; iexact Hrm_frag_full
      imod (refCell3Model_update (_root_.Iris.Qp.half_add_half 1) (hv_orig, -1))
        $$ Hm_in Hm_rc with ⟨Hm_in', Hm_rc'⟩
      imod (refCellPark_update (q_new := q.half)) $$ Hpk with ⟨Hpk1, Hpk2⟩
      imodintro
      iapply (PL.Iris.twp_cas_eq rfl) $$ Ha_f
      iintro Ha_f'
      irevert Ha_f'
      rw [← (PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int (-1)))).to_eq]
      iintro Ha_f'
      imod Hclose_f $$ [Ha_f' Haf' Hpk_f] with -
      · unfold LLBC.Iris.P_pcell
        ileft
        iexists [PL.Cell.lit (PL.Lit.int (-1))], q_f
        isplitl []; · ipureintro; rfl
        iframe Ha_f' Haf' Hpk_f
      have hmap_eq : _root_.Iris.Std.PartialMap.insert (M := GhostKit.NatMapF) ∅ rmid
          ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0)) = singletonRdMap rmid := rfl
      irevert Hrd_map'; rw [hmap_eq]; iintro Hrd_map'
      imod Hclose_rc $$ [Hff' Hm_rc' Hrd_map' Hpk1 Hof_keep Horc_keep] with -
      · unfold P_refcell3
        iright; ileft
        iexists hv_orig, rmid, q.half
        iframe Hff' Hm_rc' Hrd_map' Hpk1 Hof_keep Horc_keep
      irevert HI_v; unfold cellInnerPerm; iintro ⟨%vs_v, Hfv_some, HI_v⟩
      imod (LLBC.Iris.pcell_checkout (E := E)
          (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub))
        $$ Hcv Hov Hfv_some with ⟨%hlen_v, Hsl_v, Hfv_none, Hpkv_half, Hov_half⟩
      imodintro
      isplitl []; · ipureintro; rfl
      iexists rmid, v_v, vs_v
      isplitl []; · ipureintro; exact ⟨hplain_v, hlen_v⟩
      iframe Hreg Hsl_v HI_v Hm_in' Hrm1 Hrm2 Hrm_frag1 Hrm_frag2 Hfv_none Hpk2 Hpkv_half Hof_acc Hov_half Horc_acc
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf_none Hff with %habs
      cases habs
  · icases HP_mut with >⟨%hv_bad, %_, %_, -, Hm_bad, _⟩
    icases refCell3Model_agree $$ Hm_in Hm_bad with %heq_bad
    exfalso; injection heq_bad with _ hflag_bad; cases hflag_bad
  · icases HP_leak with >⟨%_, %hv_bad, %_, %_, -, -, -, Hm_bad, _⟩
    icases refCell3Model_agree $$ Hm_in Hm_bad with %heq_bad
    exfalso; injection heq_bad with _ hflag_bad; cases hflag_bad

private theorem refcell3_cas_fail_step {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (rcid γ_rd γ_pk γ_sh_f γ_rc : _root_.Iris.GName)
    (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId) (q : _root_.Iris.Qp)
    (P_tok : IProp GF)
    (hrefute_unb :
      ∀ hv_x,
        ⊢@{IProp GF}
          P_tok -∗
          refCellRdReg rcid γ_rd -∗
          refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_x, 0) -∗
          (γ_rd ↪●MAP (∅ : GhostKit.NatMapF (_root_.Iris.Qp × LLBC.Val))) -∗
          False) :
    ⊢@{IProp GF}
      refCellRdReg rcid γ_rd -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
        (LLBC.Iris.P_pcell a_rc .int cid_f γ_sh_f) -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) γ_rc
        (P_refcell3 τ I_T γt rcid γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_f q -∗
      _root_.Iris.CancelableInvariant.own γ_rc q -∗
      P_tok -∗
      WP (PL.Iris.Expr.cas (.val (.val [.ptr a_rc]))
          (.val (.val [.lit (.int 0)])) (.val (.val [.lit (.int (-1))]))) @ st; E
        [{ fun rv => iprop((⌜rv = .val [.true]⌝ ∗ False) ∨
            (⌜rv = .val [.false]⌝ ∗
              (_root_.Iris.CancelableInvariant.own γ_sh_f q ∗
                _root_.Iris.CancelableInvariant.own γ_rc q ∗
                P_tok))) }] := by
  letI := I_T.timeless_own
  haveI : ∀ γt c v, BI.Timeless (PROP := IProp GF) (cellInnerPerm I_T γt c v) := fun γt c v => by
    unfold cellInnerPerm; infer_instance
  iintro #HrdReg #Hcf #Hrc Hof Horc HP_tok
  iapply (_root_.Iris.twp.atomic (s := st) (E₁ := E)
      (E₂ := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid)) \ ↑(LLBC.Iris.pcellN .@ cid_f)))
  have hsub_rc := CoPset.subseteq_trans (libSyncN_tag_sub_syncN 0 rcid) hsub
  have hsub_f := pcellN_cid_sub_diff_libSyncN cid_f 0 rcid hsub
  imod _root_.Iris.CancelableInvariant.acc hsub_rc $$ Hrc Horc with ⟨HP_rc, Horc, Hclose_rc⟩
  iunfold P_refcell3 at HP_rc
  icases HP_rc with (HP_unb | HP_mut | HP_leak)
  · icases HP_unb with >⟨%_, %hv_x, %_, %_, _, _, Hm_rc, Hrd_map, _⟩
    iexfalso
    iapply (hrefute_unb hv_x) $$ HP_tok HrdReg Hm_rc Hrd_map
  · icases HP_mut with >⟨%hv_m, %rmid_m, %q_m, Hff, Hm_rc, Hrd_map, Hpk_m, Hof_m, Horc_m⟩
    imod _root_.Iris.CancelableInvariant.acc hsub_f $$ Hcf Hof with ⟨HP_f, Hof, Hclose_f⟩
    iunfold LLBC.Iris.P_pcell at HP_f
    icases HP_f with (>⟨%vs_f, %q_f, %_, Ha_f, Haf, Hpk_f⟩ | >⟨%_, Haf_none, -, -⟩)
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf Hff with %heq_f
      injection heq_f with heq_f'
      subst heq_f'
      irevert Ha_f
      rw [(PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int (-1)))).to_eq]
      iintro Ha_f
      imodintro
      iapply (PL.Iris.twp_cas_ne (by decide)) $$ Ha_f
      iintro Ha_f
      irevert Ha_f
      rw [← (PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int (-1)))).to_eq]
      iintro Ha_f
      imod Hclose_f $$ [Ha_f Haf Hpk_f] with -
      · unfold LLBC.Iris.P_pcell; ileft
        iexists [PL.Cell.lit (PL.Lit.int (-1))], q_f
        isplitl []; · ipureintro; rfl
        iframe Ha_f Haf Hpk_f
      imod Hclose_rc $$ [Hff Hm_rc Hrd_map Hpk_m Hof_m Horc_m] with -
      · unfold P_refcell3; iright; ileft
        iexists hv_m, rmid_m, q_m
        iframe Hff Hm_rc Hrd_map Hpk_m Hof_m Horc_m
      imodintro
      iright
      isplitl []; · ipureintro; rfl
      iframe Hof Horc HP_tok
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf_none Hff with %habs
      cases habs
  · icases HP_leak with >⟨%v_l, %hv_l, %rmid_l, %q_l, %hplain_l, Hff, HI_l, Hm_rc, Hrd_map, Hrm_l, Hpk_l⟩
    imod _root_.Iris.CancelableInvariant.acc hsub_f $$ Hcf Hof with ⟨HP_f, Hof, Hclose_f⟩
    iunfold LLBC.Iris.P_pcell at HP_f
    icases HP_f with (>⟨%vs_f, %q_f, %_, Ha_f, Haf, Hpk_f⟩ | >⟨%_, Haf_none, -, -⟩)
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf Hff with %heq_f
      injection heq_f with heq_f'
      subst heq_f'
      irevert Ha_f
      rw [(PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int (-1)))).to_eq]
      iintro Ha_f
      imodintro
      iapply (PL.Iris.twp_cas_ne (by decide)) $$ Ha_f
      iintro Ha_f
      irevert Ha_f
      rw [← (PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int (-1)))).to_eq]
      iintro Ha_f
      imod Hclose_f $$ [Ha_f Haf Hpk_f] with -
      · unfold LLBC.Iris.P_pcell; ileft
        iexists [PL.Cell.lit (PL.Lit.int (-1))], q_f
        isplitl []; · ipureintro; rfl
        iframe Ha_f Haf Hpk_f
      imod Hclose_rc $$ [Hff HI_l Hm_rc Hrd_map Hrm_l Hpk_l] with -
      · unfold P_refcell3; iright; iright
        iexists v_l, hv_l, rmid_l, q_l
        isplitl []; · ipureintro; exact hplain_l
        iframe Hff HI_l Hm_rc Hrd_map Hrm_l Hpk_l
      imodintro
      iright
      isplitl []; · ipureintro; rfl
      iframe Hof Horc HP_tok
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf_none Hff with %habs
      cases habs


theorem refcell3BorrowMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasRefMutAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (refcell3BorrowMutExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefMutMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refcell3BorrowMutExternOf τ hnb name) := by
  intro _ hm
  refine UnsafeAutomation.externFnBodySound_unary_shr' (ef := refcell3BorrowMutExternOf τ hnb name)
    (fLean := refcell3BorrowMutFnOf τ hnb name) (p_name := "r") (ρ := 0)
    (τ_in := .adt (refCellSpec τ)) (pl_p := "r") hfind_sem rfl rfl rfl ?_
    (by simpa [toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows,
      LLBC.TyList.hasBorrows, refCellSpec, LLBCSharp.toSymbolicTy_hasBorrows] using hnb)
  intro instGS γt E hsub i _ hi_fd x ℓ_pl F_in q v_in a_rc _ _ _ _ hshr_plain _
    calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasRefMutMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  have hlen_lb' : localBlocks'.length = 1 := hlen_lb
  obtain ⟨b_ok, rfl⟩ : ∃ b_ok, localBlocks' = [b_ok] := by
    rcases localBlocks' with _ | ⟨b_ok, _ | _⟩ <;> simp at hlen_lb' ⊢
  have hr : calleeEnv "r" = some b_r := by rw [henv]; rfl
  have hok : calleeEnv "ok" = some b_ok := by rw [henv]; rfl
  have hret : calleeEnv "ret" = some retBlock := by rw [henv]; rfl
  dsimp only [toSymbolicTy, toDataVal] at hshr_plain
  obtain ⟨mv_in, shrAux_in, rfl, hhv_eq, hmv_in⟩ :=
    LLBCSharp.IrisWP.ShrPlainValTy.inv_adt hshr_plain
  dsimp only [refCellSpec] at hmv_in
  let rcid_x : Nat := x
  have hrcid_eq : mv_in = .nat rcid_x := by
    cases hmv_in with
    | nat n =>
      dsimp only [LLBC.toModelVal, LLBC.AdtSpec.model, refCellSpec] at hhv_eq
      injection hhv_eq with _ heq
      injection heq with heq'
      change x = n at heq'
      dsimp only [rcid_x]; rw [heq']
  subst hrcid_eq
  iintro #Hprog #Hall #Haddr Hshr_cells Hrest Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl Hloc_blk
  iclear Hprog Hall
  irevert Hshr_cells
  dsimp only [LLBC.Iris.shrValCells]
  erw [hadt.1 τ]
  dsimp only [refCell3SemAdtEntry]
  unfold refCell3AdtShr
  iintro ⟨%rcid, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc, %cid_f, %cid_v,
    ⟨%hr_eq, %hshr_aux, %hsend_I⟩, #HrdReg, #Hcf, Hof, #Hcv, Hov, #Hrc, Horc⟩
  injection hr_eq with hrcid_eq
  subst hrcid_eq
  iapply LLBC.Iris.fupd_lwp
  irevert Hwp
  erw [cast_eq]
  dsimp only [refcell3BorrowMutFnOf]
  have hret_eq : (Nat × Nat) =
      LLBCSharp.EraseReturn (E := SpecE) (refcellBorrowMutSigOf τ name).toSymbolicStub := by
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    simp [LLBCSharp.EraseReturn, refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.hasNonStaticMutBorrows,
      LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, LLBC.AdtSpec.model,
      LLBC.ModelTy.LeanTy, refMutSpec, refCellSpec, hm_any, LLBCSharp.eraseTy]
  erw [wpWithFail_cast_ret _ hret_eq]
  dsimp only [refcell3BorrowMutCore]
  rw [wpWithFail_bind_eq]
  iintro Hwp
  imod (wpWithFail_refcell3_unpack hm'
      "mut_enter" [.adt "RefCell" (.nat x)] (.optData (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)) _
      { Idx := RefCell3MutEnterIdx,
        Pre := fun
          | .idle hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
              refCell3Model x (1 : _root_.Iris.Qp).half (hv, 0))
          | .activeModel hv flag => iprop(⌜flag ≠ 0⌝ ∗
              refCell3Model x (1 : _root_.Iris.Qp).half (hv, flag))
          | .activeGuard rmid => refMutGuardCinvTok τ γt x rmid,
        Post := fun
          | .idle hv, res =>
            match res with
            | none => iprop(False)
            | some z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝)
          | .activeModel hv flag, res =>
            match res with
            | none => refCell3Model x (1 : _root_.Iris.Qp).half (hv, flag)
            | some _ => iprop(False)
          | .activeGuard rmid, res =>
            match res with
            | none => refMutGuardCinvTok τ γt x rmid
            | some _ => iprop(False) }
      (by
        simp [refCell3MagicSpec]
        exact ⟨funext fun idx => by cases idx <;> rfl,
          funext fun idx => funext fun r => by cases idx <;> cases r <;> rfl⟩))
      $$ Hwp with ⟨%idx_me, Hpre_me, Hpost_me⟩
  have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have hno_ns_stub :
      (refcellBorrowMutSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
    simp [refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.hasNonStaticMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, refMutSpec, refCellSpec, hm_any]
  have hfail_branch :
      ∀ (P_tok : IProp GF)
        (_hrefute : ∀ hv_x,
          ⊢@{IProp GF}
            P_tok -∗
            refCellRdReg rcid_x γ_rd -∗
            refCell3Model rcid_x (1 : _root_.Iris.Qp).half (hv_x, 0) -∗
            (γ_rd ↪●MAP (∅ : GhostKit.NatMapF (_root_.Iris.Qp × LLBC.Val))) -∗
            False),
        ⊢@{IProp GF}
          (ℓ_pl ↦addr a_rc) -∗
          refCellRdReg rcid_x γ_rd -∗
          _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
            (LLBC.Iris.P_pcell a_rc .int cid_f γ_sh_f) -∗
          _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
            (LLBC.Iris.P_pcell (a_rc.shift 1) τ cid_v γ_sh_v) -∗
          _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid_x) γ_rc
            (P_refcell3 τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt rcid_x γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v) -∗
          P_tok -∗
          (P_tok -∗ |={E}=> i.Ψ_itree (.inr [])) -∗
          _root_.Iris.CancelableInvariant.own γ_sh_f q -∗
          _root_.Iris.CancelableInvariant.own γ_sh_v q -∗
          _root_.Iris.CancelableInvariant.own γ_rc q -∗
          ((ℓ_pl ↦shr[γt]{q} Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) -∗
            LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
              (Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in)) -∗
          (retBlock ↦sz (refcell3BorrowMutExternOf τ hnb name).plDecl.retSz) -∗
          (⟨retBlock, 0⟩ ↦slice List.replicate (refcell3BorrowMutExternOf τ hnb name).plDecl.retSz .bot) -∗
          (b_r ↦sz 1) -∗
          (⟨b_r, 0⟩ ↦slice [.ptr a_rc]) -∗
          PL.Iris.ownBlocks ([b_ok].zip
            ((refcell3BorrowMutExternOf τ hnb name).plDecl.locals.map fun p => List.replicate p.2 .bot)) -∗
          |={E}=> LLBC.Iris.LWP γt
            (PL.Iris.Expr.callWrap [b_r, b_ok] retBlock
              (refcell3BorrowMutExternOf τ hnb name).plDecl.retSz
              (PL.Iris.toRuntimeStmt calleeEnv (refcell3BorrowMutExternOf τ hnb name).plDecl.body))
            st E (funSpecPost γt E i) := by
    intro P_tok hrefute
    iintro #Haddr' #HrdReg' #Hcf' #Hcv' #Hrc' HP_tok Hpost_none Hof Hov Horc Hrest Hret_sz Hret_sl Hbr_sz Hbr_sl Hloc_blk
    imodintro
    iapply LLBC.Iris.lwp_of_wp
    iapply _root_.Iris.wp_fupd
    irevert Hret_sz Hret_sl Hloc_blk
    dsimp only [refcell3BorrowMutExternOf, ExternFun.ofFnLean, refcellBorrowMutPLDeclOf,
      List.replicate, List.map, List.zip, List.zipWith]
    iintro Hret_sz Hret_sl Hloc_blk
    irevert Hloc_blk
    rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbok_sz, Hbok_sl, _⟩
    iapply (wp_refcell_borrow_mut_pl_body_either (st := st) (E := E) (a_rc := a_rc)
        (P_ok := iprop(False))
        (P_fail := iprop(_root_.Iris.CancelableInvariant.own γ_sh_f q ∗
          _root_.Iris.CancelableInvariant.own γ_rc q ∗ P_tok))
        (Φ := fun rv => iprop(|={E}=> funSpecPost γt E i rv)) hr hok hret)
      $$ Hret_sz Hret_sl [Hbr_sz Hbr_sl Hbok_sz Hbok_sl] [Hof Horc HP_tok]
    · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
      iframe Hbr_sz Hbr_sl Hbok_sz Hbok_sl
    · iapply (refcell3_cas_fail_step hsub τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt rcid_x
        γ_rd γ_pk γ_sh_f γ_rc a_rc cid_f cid_v q P_tok hrefute) $$
        HrdReg' Hcf' Hrc' Hof Horc HP_tok
    · iintro !>
      isplit
      · iintro Hfalse; iexfalso; iexact Hfalse
      · iintro ⟨Hof_f, Horc_f, HP_tok_f⟩
        imod Hpost_none $$ HP_tok_f with HΨ_unw
        have hno_mut_stub :
            (refcell3BorrowMutExternOf τ hnb name).sig.toSymbolicStub.hasMutSignature = Bool.false := by
          simp [refcell3BorrowMutExternOf, ExternFun.ofFnLean, refcellBorrowMutSigOf,
            LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
            LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
            LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, refMutSpec, refCellSpec, hm_any]
        have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by rwa [hi_fd]
        have hproj_sig : i.fd.hasProjSig = Bool.true := by
          rw [hi_fd]
          simp [refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
            LLBCSharp.Ty.hasProjTy, toSymbolicTy, refMutSpec]
          left; left; intro h; cases h
        have hreg0 : i.fd.regions = [0] := by rw [hi_fd]; rfl
        have harg_llbc : i.arg_llbcs = [Val.borrowShr ℓ_pl] := by assumption
        have hshr_args : i.shrArgs =
            [(0, ℓ_pl, F_in, Val.adtShr (refCellSpec τ) (ModelVal.nat rcid_x) shrAux_in)] := by
          assumption
        ihave Hshr_full :
            LLBC.Iris.shrValCells γt q a_rc (Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) $$
              [Hof_f Hov Horc_f]
        · dsimp only [LLBC.Iris.shrValCells]
          erw [hadt.1 τ]
          unfold refCell3SemAdtEntry refCell3AdtShr
          iexists rcid_x, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, cid_f, cid_v
          isplitl []; · ipureintro; exact ⟨rfl, hshr_aux, hsend_I⟩
          iframe HrdReg' Hcf' Hof_f Hcv' Hov Hrc' Horc_f
        ihave Hshr_tok :
            (ℓ_pl ↦shr[γt]{q} Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) $$ [Hshr_full]
        · unfold LLBC.Iris.shrLoanTok
          iexists a_rc; iframe Haddr' Hshr_full
        ihave Htok_in :
            LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
              (Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) $$ [Hrest Hshr_tok]
        · iapply Hrest; iexact Hshr_tok
        ihave Hbag_out :
            LLBCSharp.IrisWP.rawShrTokBag γt
              [(ℓ_pl, F_in.toShrFrac, Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in)] $$ [Htok_in]
        · unfold LLBCSharp.IrisWP.rawShrTokBag LLBCSharp.IrisWP.rawShrTok
          isplitr []
          · iexists a_rc; iframe Htok_in Haddr'
          · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
        imodintro
        iapply (UnsafeAutomation.extern_post_panic_proj_single hreg0 hno_mut_sig hproj_sig)
          $$ [HΨ_unw] [Hbag_out]
        · imodintro; iexact HΨ_unw
        · rw [hi_fd, harg_llbc, hshr_args]
          dsimp only [refcell3BorrowMutExternOf, ExternFun.ofFnLean,
            refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            LLBC.FunSig.emitBack,
            LLBCSharp.IrisWP.llbcBorrowsOutListAt, LLBCSharp.IrisWP.llbcBorrowsOutAt,
            LLBCSharp.IrisWP.llbcMutProjSlotsAt, LLBCSharp.IrisWP.adtShrSlotsAt,
            LLBCSharp.IrisWP.shrTokAt,
            List.flatMap, List.flatten, List.append, List.zip, List.zipWith, List.map,
            List.filter, Bool.not]
          simp only [beq_self_eq_true, List.map_cons, List.map_nil, List.nil_append]
          iapply (UnsafeAutomation.concreteAbsInterpProjG_shr_single (Eff := SpecE) (γt := γt) (E := E) (r := 0)
            (shrIn := [])
            (shrOut := [(ℓ_pl, F_in.toShrFrac, Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in)])
            (LLBCSharp.IrisWP.rawShrTokBag γt
              [(ℓ_pl, F_in.toShrFrac, Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in)])
            (by iintro ⟨Hbag, _⟩; imodintro; iexact Hbag)) $$ Hbag_out
  cases idx_me with
  | activeModel hv_orig flag =>
    icases Hpre_me with ⟨%hflag_ne, Hm_in⟩
    iapply (hfail_branch (refCell3Model rcid_x (1 : _root_.Iris.Qp).half (hv_orig, flag))
      (fun hv_x => by
        iintro Hm1 _ Hm0 _
        icases refCell3Model_agree $$ Hm1 Hm0 with %heq
        injection heq with _ hfl
        exact False.elim (hflag_ne hfl)))
      $$ Haddr HrdReg Hcf Hcv Hrc Hm_in [Hpost_me] Hof Hov Horc Hrest Hret_sz Hret_sl Hbr_sz Hbr_sl Hloc_blk
    iintro Hm_in
    imod Hpost_me $$ %none Hm_in with Hpost_n
    irevert Hpost_n
    dsimp only [ExternFun.fnLeanFailPost, refcell3BorrowMutExternOf, ExternFun.ofFnLean]
    rw [wpWithFail_unwind]
    simp only [hno_ns_stub, Bool.false_eq_true, ↓reduceIte]
    iintro Hpost_n; iexact Hpost_n
  | activeGuard rmid =>
    iapply (hfail_branch (refMutGuardCinvTok τ γt rcid_x rmid)
      (fun _ => by
        iintro Htok HrdReg0 _ Hmap_e
        icases unpack_refMutGuardCinvTok $$ Htok with
          ⟨%_, %_, %_, %γ_rd', %_, %_, %_, %_, %_, -, #HrdReg', Hrm_frag', -, -, -⟩
        icases refCellRdReg_agree $$ HrdReg0 HrdReg' with %hγ_eq
        subst hγ_eq
        icases _root_.Iris.ghost_map_lookup $$ Hmap_e Hrm_frag' with %hlook
        rw [_root_.Iris.Std.LawfulPartialMap.get?_empty (M := GhostKit.NatMapF)] at hlook
        cases hlook))
      $$ Haddr HrdReg Hcf Hcv Hrc Hpre_me [Hpost_me] Hof Hov Horc Hrest Hret_sz Hret_sl Hbr_sz Hbr_sl Hloc_blk
    iintro Htok
    imod Hpost_me $$ %none Htok with Hpost_n
    irevert Hpost_n
    dsimp only [ExternFun.fnLeanFailPost, refcell3BorrowMutExternOf, ExternFun.ofFnLean]
    rw [wpWithFail_unwind]
    simp only [hno_ns_stub, Bool.false_eq_true, ↓reduceIte]
    iintro Hpost_n; iexact Hpost_n
  | idle hv_orig =>
  icases Hpre_me with ⟨%_, Hm_in⟩
  imodintro
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  irevert Hret_sz Hret_sl Hloc_blk
  dsimp only [refcell3BorrowMutExternOf, ExternFun.ofFnLean, refcellBorrowMutPLDeclOf,
    List.replicate, List.map, List.zip, List.zipWith]
  iintro Hret_sz Hret_sl Hloc_blk
  irevert Hloc_blk
  rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  iintro ⟨Hbok_sz, Hbok_sl, _⟩
  iapply (wp_refcell_borrow_mut_pl_body (st := st) (E := E) (a_rc := a_rc)
      (P_cas := iprop(∃ (rmid : _root_.Iris.GName) (v_v : LLBC.Val) (vs_v : PL.PLVal),
        ⌜LLBC.OwnPlainValTyLLBC τ v_v hv_orig ∧ vs_v.length = τ.sizeof⌝ ∗
        refMutReg rmid (rcid_x, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q) ∗
        ((a_rc.shift 1) ↦slice{.own 1} vs_v) ∗
        (LLBC.Iris.evalTySem lp.adtEnv τ).own γt v_v vs_v ∗
        refCell3Model rcid_x (1 : _root_.Iris.Qp).half (hv_orig, -1) ∗
        refMutModel rmid (1 : _root_.Iris.Qp).half hv_orig ∗
        refMutModel rmid (1 : _root_.Iris.Qp).half hv_orig ∗
        (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
        (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) ∗
        LLBC.Iris.pcellFrag cid_v none ∗
        refCellPark γ_pk (1 : _root_.Iris.Qp).half q.half ∗
        LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q.half ∗
        _root_.Iris.CancelableInvariant.own γ_sh_f q.half ∗
        _root_.Iris.CancelableInvariant.own γ_sh_v q.half ∗
        _root_.Iris.CancelableInvariant.own γ_rc q.half))
      (Φ := fun rv => iprop(|={E}=> funSpecPost γt E i rv)) hr hok hret)
    $$ Hret_sz Hret_sl [Hbr_sz Hbr_sl Hbok_sz Hbok_sl]
    [Hof Hov Horc Hm_in]
  · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iframe Hbr_sz Hbr_sl Hbok_sz Hbok_sl
  · iapply (refcell3_cas_step hsub τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt rcid_x γ_rd γ_pk
      γ_sh_f γ_sh_v γ_rc a_rc cid_f cid_v q hv_orig) $$ Hcf Hcv Hrc Hof Hov Horc Hm_in
  · iintro !> ⟨%rmid, %v_v, %vs_v, ⟨%hplain_v, %hlen_v⟩, #Hreg, Hsl_v, HI_v, Hm_in',
      Hrm1, Hrm2, Hrm_frag1, Hrm_frag2, Hfv_none, Hpk2, Hpkv_half, Hof_acc, Hov_half, Horc_acc⟩
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_v hv_orig := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [UnsafeAutomation.toLLBCTy_toSymbolicTy] using hplain_v
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost_me $$ %(some z_out) []
    · ipureintro; exact hz_out
    imod Hpost_me with Hwp_new
    dsimp only
    have hv_eq : toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_out) = hv_orig := by
      rw [toDataVal_dataToEraseTy, hz_out]
    irevert Hwp_new; rw [hv_eq]; iintro Hwp_new
    imod (wpWithFail_refmut_unpack hm'
        "new" [.adt "RefCell" (.nat rcid_x), hv_orig] (.data (.adt "RefMut" (.prod .nat .nat)))
        (some (1, .bot τ)) _
        { Idx := Unit,
          Pre := fun _ => iprop(True),
          Post := fun _ (p : Nat × Nat) =>
            iprop(⌜p.1 = rcid_x⌝ ∗ refMutModel p.2 (1 : _root_.Iris.Qp).half hv_orig ∗
              refMutGuardCinvTok τ γt rcid_x p.2) }
        (by simp [refMutMagicSpec]; rfl))
        $$ Hwp_new with ⟨%_, _, Hpost_new⟩
    ispecialize Hpost_new $$ %(rcid_x, rmid) [Hrm2 Hrm_frag2]
    · isplitl []; · ipureintro; rfl
      iframe Hrm2
      unfold refMutGuardCinvTok
      iexists a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, q
      iframe Hreg HrdReg Hrm_frag2 Hcf Hcv Hrc
    imod Hpost_new with HΨ
    imodintro
    have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
    have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
    let v_ret_llbc : LLBC.Val :=
      .adt (refMutSpec 0 τ) (.prod (.nat rcid_x) (.nat rmid)) .unit [.ptr a_rc]
    let hv_ret : DataVal := .adt "RefMut" (.prod (.nat rcid_x) (.nat rmid))
    have hplain_ret : OwnPlainValTy (toSymbolicTy (.adt (refMutSpec 0 τ))) v_ret_llbc hv_ret := by
      dsimp only [toSymbolicTy]
      refine OwnPlainValTy.adt (s := refMutSpec 0 τ) (mv := .prod (.nat rcid_x) (.nat rmid))
        (ownAux := .unit) (vs := [.ptr a_rc]) (.prod (.nat rcid_x) (.nat rmid)) ?_
      simp [refMutSpec_sizeof]
    have htm_ret : TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret := by
      rw [hi_fd]
      dsimp only [refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
      exact .adt (by simp [LLBC.AdtSpec.hasBorrows])
        (LLBC.AdtSpec.EqUpToRegions.refl _)
        (by dsimp only [LLBC.toModelVal, LLBC.AdtSpec.model, refMutSpec]
            exact .prod (.nat rcid_x) (.nat rmid))
        (by simp [refMutSpec_sizeof])
    have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
      simp [hi_fd, refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
        LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, refMutSpec, refCellSpec, hm_any]
    have hproj_sig : i.fd.hasProjSig = Bool.true := by
      rw [hi_fd]
      simp [refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
        LLBCSharp.Ty.hasProjTy, toSymbolicTy, refMutSpec]
      left; left; intro h; cases h
    have hlen_vs_ret : ([PL.Cell.ptr a_rc] : PL.PLVal).length = i.fd.retTy.sizeof := by
      simp [hi_fd, refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.sizeof, refMutSpec_sizeof]
    have hlen_v_ret : v_ret_llbc.sizeof = i.fd.retTy.sizeof := by
      rw [hi_fd]
      simp [v_ret_llbc, LLBC.Val.sizeof, refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
        toSymbolicTy, LLBCSharp.Ty.sizeof, refMutSpec_sizeof]
    unfold LLBCSharp.IrisWP.funSpecPost
    simp only [hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut_sig, hproj_sig,
      Bool.false_eq_true, ↓reduceIte]
    iexists v_ret_llbc, hv_ret, [], []
    isplitl []
    · ipureintro
      refine ⟨hlen_vs_ret, rfl, rfl, hlen_v_ret, htm_ret, rfl, ?_⟩
      rw [hi_fd]
      dsimp only [refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.IrisWP.llbcShrLeaves]
      simp
      exact .nil
    isplitl [Hsl_v HI_v Hm_in' Hrm1 Hrm_frag1 Hfv_none Hpk2 Hpkv_half Hof_acc Hov_half Horc_acc]
    · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      isplitl []; · ipureintro; exact ⟨rfl, by simp [refMutSpec_sizeof]⟩
      erw [hadt.2 0 τ]
      isplitl []; · ipureintro; simp [refMutSpec_sizeof]
      unfold refMutSemAdtEntry refMutAdtOwn
      iexists rcid_x, rmid, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q,
        v_v, hv_orig, hv_orig, vs_v
      isplitl []; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hplain_v, hlen_v⟩
      iframe Hreg HrdReg Hsl_v HI_v Hm_in' Hrm1 Hrm_frag1 Hfv_none Hpk2 Hpkv_half Hof_acc Hov_half Horc_acc
    isplitl []
    · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
    isplitl [HΨ]
    · have hwrap : LLBCSharp.wrapReturnData (refcellBorrowMutSigOf τ name).toSymbolicStub
          (cast hret_eq (rcid_x, rmid)) = (hv_ret, []) := by
        have hno_mut_stub : (refcellBorrowMutSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
          simpa [hi_fd] using hno_mut_sig
        have hcast_eq : cast hret_eq (rcid_x, rmid) =
            cast (show LLBCSharp.EraseReturn SpecE (refcellBorrowMutSigOf τ name).toSymbolicStub =
              LLBCSharp.eraseTy (refcellBorrowMutSigOf τ name).toSymbolicStub.retTy from by
                simp only [LLBCSharp.EraseReturn,
                  hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut_stub, Bool.false_and,
                  Bool.false_eq_true, ↓reduceIte]).symm
              ((rcid_x, rmid) : LLBCSharp.eraseTy (refcellBorrowMutSigOf τ name).toSymbolicStub.retTy) :=
          eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)
        exact (congrArg (LLBCSharp.wrapReturnData (refcellBorrowMutSigOf τ name).toSymbolicStub) hcast_eq).trans
          ((wrapReturnData_eq_of_noMut (E := SpecE) _ hno_mut_stub _).trans rfl)
      irevert HΨ; erw [hwrap]; iintro $
    · rw [hi_fd]
      have hreg0 : (refcell3BorrowMutExternOf τ hnb name).sig.toSymbolicStub.regions = [0] := rfl
      rw [hreg0, List.map_singleton, List.zip_cons_cons, List.zip_nil_left]
      iapply BI.BigSepL.bigSepL_singleton.mpr
      have harg_llbc : i.arg_llbcs = [Val.borrowShr ℓ_pl] := by assumption
      have hshr_args : i.shrArgs =
          [(0, ℓ_pl, F_in, Val.adtShr (refCellSpec τ) (ModelVal.nat rcid_x) shrAux_in)] := by
        assumption
      have hgb_τ : LLBCSharp.giveBackDataTyLLBC? [0] τ = none :=
        (giveBackDataTyList?_none_of_noBorrows [0]).2.2 τ
          (by rwa [← LLBCSharp.toSymbolicTy_hasBorrows])
      have hmut_nil : LLBCSharp.IrisWP.llbcMutProjSlotsAt 0
          (LLBCSharp.Ty.adt (refMutSpec 0 τ)) v_ret_llbc = [] := by
        simp [LLBCSharp.IrisWP.llbcMutProjSlotsAt, LLBCSharp.giveBackDataTy?,
          LLBCSharp.combineAdtBackTys, LLBCSharp.giveBackDataTyList?, hgb_τ,
          LLBCSharp.combinePairBackTy, refMutSpec]
      have hshr_one : LLBCSharp.IrisWP.adtShrSlotsAt 0
          (LLBCSharp.Ty.adt (refMutSpec 0 τ)) v_ret_llbc =
          [(LLBCSharp.Ty.adt (refMutSpec 0 τ), v_ret_llbc)] := by
        simp [LLBCSharp.IrisWP.adtShrSlotsAt, refMutSpec, LLBC.AdtSpec.hasBorrows,
          LLBC.AdtSpec.containsRegion]
      rw [harg_llbc, hshr_args]
      dsimp only [refcell3BorrowMutExternOf, ExternFun.ofFnLean,
        refcellBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBC.FunSig.emitBack,
        LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
        LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
        List.flatMap, List.zip, List.zipWith, List.map, List.filter, List.append]
      rw [hmut_nil, hshr_one]
      dsimp only [LLBCSharp.IrisWP.llbcMutProjSlotsAt, LLBCSharp.IrisWP.adtShrSlotsAt,
        List.flatten, List.append, List.nil_append, List.append_nil,
        List.filter, Bool.not_false]
      simp only [beq_self_eq_true, List.map_cons, List.map_nil]
      have hrecover :
          (iprop(refMutReg rmid (rcid_x, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q) ∗
            CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
              (LLBC.Iris.P_pcell (a_rc.shift 1) τ cid_v γ_sh_v) ∗
            CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid_x) γ_rc
              (P_refcell3 τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt rcid_x γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v) ∗
            refCellRdReg rcid_x γ_rd ∗
            CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
              (LLBC.Iris.P_pcell a_rc .int cid_f γ_sh_f) ∗
            (ℓ_pl ↦addr a_rc) ∗
            ((ℓ_pl ↦shr[γt]{q} Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) -∗
              LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
                (Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in)) ∗
            LLBCSharp.IrisWP.concreteProjShr γt 0 [(LLBCSharp.Ty.adt (refMutSpec 0 τ), v_ret_llbc)]) :
              IProp GF) ⊢
            |={E}=> LLBCSharp.IrisWP.rawShrTokBag γt
              [(ℓ_pl, F_in.toShrFrac, Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in)] := by
        iintro ⟨#Hreg', #Hcv', #Hrc', #HrdReg', #Hcf', #Haddr', Hrest', Hconc⟩
        irevert Hconc
        unfold LLBCSharp.IrisWP.concreteProjShr
        unfold LLBCSharp.IrisWP.ProjResShr
        rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
        have hadt_idxs : LLBCSharp.IrisWP.adtShrBackIdxs [0] (refMutSpec 0 τ) = [0] := by
          dsimp only [LLBCSharp.IrisWP.adtShrBackIdxs, refMutSpec]; rfl
        rw [hadt_idxs]
        dsimp only [List.isEmpty, v_ret_llbc]
        simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨⟨%_, Hadt_proj⟩, _⟩
        irevert Hadt_proj
        unfold LLBCSharp.IrisWP.adtProjListShr
        rw [hadt_idxs]
        iintro Hadt_proj
        ihave Hproj :
            (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec 0 τ)).adtProj 0 γt
              ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec 0 τ)).projKeyOf
                ((ModelVal.nat rcid_x).prod (ModelVal.nat rmid)) ModelVal.unit)
              (DataVal.lit .unit) $$ [Hadt_proj]
        · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun _ idx =>
            (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec 0 τ)).adtProj idx γt
              ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec 0 τ)).projKeyOf
                ((ModelVal.nat rcid_x).prod (ModelVal.nat rmid)) ModelVal.unit)
              (DataVal.lit .unit))).mp
          iexact Hadt_proj
        irevert Hproj
        erw [hadt.2 0 τ]
        dsimp only [refMutSemAdtEntry]
        iintro Hproj
        imod (refMutAdtProj_recover_owns hsub) $$ Hreg' Hcv' Hrc' Hproj with ⟨Hof_f, Hov_f, Horc_f⟩
        ihave Hshr_full :
            LLBC.Iris.shrValCells γt q a_rc (Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) $$
              [Hof_f Hov_f Horc_f]
        · dsimp only [LLBC.Iris.shrValCells]
          erw [hadt.1 τ]
          unfold refCell3SemAdtEntry refCell3AdtShr
          iexists rcid_x, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, cid_f, cid_v
          isplitl []; · ipureintro; exact ⟨rfl, hshr_aux, hsend_I⟩
          iframe HrdReg' Hcf' Hof_f Hcv' Hov_f Hrc' Horc_f
        ihave Hshr_tok :
            (ℓ_pl ↦shr[γt]{q} Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) $$ [Hshr_full]
        · unfold LLBC.Iris.shrLoanTok
          iexists a_rc; iframe Haddr' Hshr_full
        ihave Htok_in :
            LLBCSharp.IrisWP.shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
              (Val.adtShr (refCellSpec τ) (.nat rcid_x) shrAux_in) $$ [Hrest' Hshr_tok]
        · iapply Hrest'; iexact Hshr_tok
        imodintro
        unfold LLBCSharp.IrisWP.rawShrTokBag LLBCSharp.IrisWP.rawShrTok
        isplitr []
        · iexists a_rc; iframe Htok_in Haddr'
        · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
      unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
      isplit
      · iintro _ ⟨_, Hproj_in⟩
        imod hrecover $$ [Hreg Hcv Hrc HrdReg Hcf Haddr Hrest Hproj_in] with Hbag
        · iframe Hreg Hcv Hrc HrdReg Hcf Haddr Hrest Hproj_in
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
        imod hrecover $$ [Hreg Hcv Hrc HrdReg Hcf Haddr Hrest Hproj_in] with Hbag
        · iframe Hreg Hcv Hrc HrdReg Hcf Haddr Hrest Hproj_in
        imodintro
        iexists []
        isplitl []; · ipureintro; rfl
        iframe HΨ_u Hbag
        isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs
                      dsimp only [List.length, List.take]; ipureintro; trivial
        isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut
                      dsimp only [List.length, List.drop]; ipureintro; trivial
        · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial

theorem refMutSpec_eq_of_eqUpToRegions {s_llbc : LLBC.AdtSpec}
    {ρ : LLBC.RegionVar} {τ : LLBC.Ty} (ht_nr : llbcTyHasNoRegions τ = Bool.true)
    (h : LLBC.AdtSpec.EqUpToRegions s_llbc (refMutSpec ρ τ)) :
    ∃ (ρ_arg : LLBC.RegionVar), s_llbc = refMutSpec ρ_arg τ := by
  obtain ⟨ρ_arg, τ', rfl, hτ⟩ := eqUpToRegions_refMutSpec_eq_raw h
  have heq := eq_of_eqUpToRegions_of_hasNoRegions τ ht_nr τ' hτ.symm
  subst heq
  exact ⟨ρ_arg, rfl⟩

theorem tyMatches_adt_refMut_inv {ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {v : LLBC.Val} {x : Nat × Nat}
    (h : TyMatchesLLBC (.adt (refMutSpec ρ τ)) v
      (.adt "RefMut" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ρ' : LLBC.RegionVar) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .adt (refMutSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux vs ∧
      vs.length = (refMutSpec ρ' τ).sizeof := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | adt _ heq _ hlen =>
    obtain ⟨ρ', rfl⟩ := refMutSpec_eq_of_eqUpToRegions ht_nr heq
    exact ⟨ρ', _, _, rfl, hlen⟩

theorem tyMatches_mutProj_refMut_inv {ρ_m ρ : LLBC.RegionVar} {τ : LLBC.Ty}
    (ht_nr : llbcTyHasNoRegions τ = Bool.true) {v : LLBC.Val} {x : Nat × Nat}
    (h : TyMatchesLLBC (.refMut ρ_m (.adt (refMutSpec ρ τ))) v
      (.adt "RefMut" (.prod (.nat x.1) (.nat x.2)))) :
    ∃ (ℓ : LLBC.Loan) (ρ' : LLBC.RegionVar) (ownAux : LLBC.ModelVal) (vs : PL.PLVal),
      v = .borrowMut ℓ (.adt (refMutSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux vs) ∧
      vs.length = (refMutSpec ρ' τ).sizeof := by
  cases h with
  | plain hnb _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» hnb _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb
  | mutProj _ _ hsym =>
    cases hsym with
    | adt heq _ hlen _ =>
      obtain ⟨ρ', rfl⟩ := refMutSpec_eq_of_eqUpToRegions ht_nr heq
      exact ⟨_, ρ', _, _, rfl, hlen⟩

private theorem cast_tuple_pair {α : Type} (h : α = (Nat × Nat)) (args : α) :
    args = cast h.symm (cast h args) := by
  subst h; rfl

private theorem eraseReturnNested_refmutDerefMut {E : LeanDev.ITree.Effect} {fd : LLBCSharp.FunDecl}
    {ρ₀ ρ₁ : LLBC.RegionVar} (hm : fd.hasNonStaticMutSignature = Bool.true) (hr : fd.regions = [ρ₀, ρ₁])
    (hi₀ : LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ₀ = Bool.false)
    (hi₁ : LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ₁ = Bool.true)
    {in₀ out₀ pin₁ pout₁ min₁ mout₁ : List LLBCSharp.DataTy}
    (hin₀ : fd.retTy.mutBorrowDataTysAt ρ₀ = in₀) (hout₀ : fd.outerBackOutDataTysAt ρ₀ = out₀)
    (hpin₁ : fd.pipeInDataTysAt ρ₁ = pin₁) (hpout₁ : fd.pipeOutDataTysAt ρ₁ = pout₁)
    (hmin₁ : fd.mainInDataTysAt ρ₁ = min₁) (hmout₁ : fd.mainOutDataTysAt ρ₁ = mout₁) :
    LLBCSharp.EraseReturnNested E fd =
      (LLBCSharp.eraseTy fd.retTy ×
        LLBCSharp.EraseBackClosure E in₀ out₀ ×
        LLBCSharp.EraseBackClosure E pin₁ pout₁ ×
        LLBCSharp.EraseBackClosure E min₁ mout₁) := by
  simp [LLBCSharp.EraseReturnNested, hm, hr, LLBCSharp.EraseBackTupleNested,
    LLBCSharp.EraseBackRegionNested, hi₀, hi₁, hin₀, hout₀, hpin₁, hpout₁, hmin₁, hmout₁]

private theorem wrapReturnDataNested_refmutDerefMut {E : LeanDev.ITree.Effect} (fd : LLBCSharp.FunDecl)
    {ρ₀ ρ₁ : LLBC.RegionVar} (hm : fd.hasNonStaticMutSignature = Bool.true) (hr : fd.regions = [ρ₀, ρ₁])
    (hi₀ : LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ₀ = Bool.false)
    (hi₁ : LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ₁ = Bool.true)
    {in₀ out₀ pin₁ pout₁ min₁ mout₁ : List LLBCSharp.DataTy}
    (hin₀ : fd.retTy.mutBorrowDataTysAt ρ₀ = in₀) (hout₀ : fd.outerBackOutDataTysAt ρ₀ = out₀)
    (hpin₁ : fd.pipeInDataTysAt ρ₁ = pin₁) (hpout₁ : fd.pipeOutDataTysAt ρ₁ = pout₁)
    (hmin₁ : fd.mainInDataTysAt ρ₁ = min₁) (hmout₁ : fd.mainOutDataTysAt ρ₁ = mout₁)
    (x : LLBCSharp.eraseTy fd.retTy)
    (b₀ : LLBCSharp.EraseBackClosure E in₀ out₀)
    (bp₁ : LLBCSharp.EraseBackClosure E pin₁ pout₁)
    (bm₁ : LLBCSharp.EraseBackClosure E min₁ mout₁) :
    LLBCSharp.wrapReturnDataNested (E := E) fd
      (cast (eraseReturnNested_refmutDerefMut (E := E) hm hr hi₀ hi₁
        hin₀ hout₀ hpin₁ hpout₁ hmin₁ hmout₁).symm (x, b₀, bp₁, bm₁)) =
      (LLBCSharp.toDataVal fd.retTy x,
        [LLBCSharp.wrapBackClosure in₀ out₀ b₀,
         LLBCSharp.wrapBackClosure pin₁ pout₁ bp₁,
         LLBCSharp.wrapBackClosure min₁ mout₁ bm₁]) := by
  subst hin₀; subst hout₀; subst hpin₁; subst hpout₁; subst hmin₁; subst hmout₁
  have hcond : (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = Bool.true := by
    simp [hm, hr]
  suffices hgen :
      ∀ (p : (LLBCSharp.eraseTy fd.retTy ×
          LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.outerBackOutDataTysAt ρ₀) ×
          LLBCSharp.EraseBackClosure E (fd.pipeInDataTysAt ρ₁) (fd.pipeOutDataTysAt ρ₁) ×
          LLBCSharp.EraseBackClosure E (fd.mainInDataTysAt ρ₁) (fd.mainOutDataTysAt ρ₁)) =
          LLBCSharp.EraseReturnNested E fd),
        LLBCSharp.wrapReturnDataNested (E := E) fd (cast p (x, b₀, bp₁, bm₁)) =
          (LLBCSharp.toDataVal fd.retTy x,
            [LLBCSharp.wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.outerBackOutDataTysAt ρ₀) b₀,
             LLBCSharp.wrapBackClosure (fd.pipeInDataTysAt ρ₁) (fd.pipeOutDataTysAt ρ₁) bp₁,
             LLBCSharp.wrapBackClosure (fd.mainInDataTysAt ρ₁) (fd.mainOutDataTysAt ρ₁) bm₁]) from
    hgen _
  intro p
  unfold LLBCSharp.wrapReturnDataNested
  simp only [hcond, ↓reduceDIte]
  have hgen_reg : ∀ (regs : List LLBC.RegionVar) (_hregs : regs = [ρ₀, ρ₁])
      (q : LLBCSharp.EraseReturnNested E fd =
        (LLBCSharp.eraseTy fd.retTy × LLBCSharp.EraseBackTupleNested E fd regs)),
      (LLBCSharp.toDataVal fd.retTy (cast q (cast p (x, b₀, bp₁, bm₁))).1,
        LLBCSharp.wrapBackTupleNested fd regs (cast q (cast p (x, b₀, bp₁, bm₁))).2) =
      (LLBCSharp.toDataVal fd.retTy x,
        [LLBCSharp.wrapBackClosure (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.outerBackOutDataTysAt ρ₀) b₀,
         LLBCSharp.wrapBackClosure (fd.pipeInDataTysAt ρ₁) (fd.pipeOutDataTysAt ρ₁) bp₁,
         LLBCSharp.wrapBackClosure (fd.mainInDataTysAt ρ₁) (fd.mainOutDataTysAt ρ₁) bm₁]) := by
    rintro _ rfl q
    have cast_pair_eq : ∀ {A B B' : Type} (hB : B = B')
        (hP : (A × B) = (A × B')) (a : A) (b : B),
        cast hP (a, b) = (a, cast hB b) := by
      rintro _ _ _ rfl hP a b; rfl
    have cast_pair2_eq : ∀ {B0 B1 B0' B1' : Type} (h0 : B0 = B0') (h1 : B1 = B1')
        (hP : (B0 × B1) = (B0' × B1')) (b0 : B0) (b1 : B1),
        cast hP (b0, b1) = (cast h0 b0, cast h1 b1) := by
      rintro _ _ _ _ rfl rfl hP _ _; rfl
    have hT0 : LLBCSharp.EraseBackRegionNested E fd ρ₀ =
        LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.outerBackOutDataTysAt ρ₀) := by
      simp [LLBCSharp.EraseBackRegionNested, hi₀]
    have hT1 : LLBCSharp.EraseBackRegionNested E fd ρ₁ =
        (LLBCSharp.EraseBackClosure E (fd.pipeInDataTysAt ρ₁) (fd.pipeOutDataTysAt ρ₁) ×
         LLBCSharp.EraseBackClosure E (fd.mainInDataTysAt ρ₁) (fd.mainOutDataTysAt ρ₁)) := by
      simp [LLBCSharp.EraseBackRegionNested, hi₁]
    have hbt : LLBCSharp.EraseBackTupleNested E fd [ρ₀, ρ₁] =
        (LLBCSharp.EraseBackClosure E (fd.retTy.mutBorrowDataTysAt ρ₀) (fd.outerBackOutDataTysAt ρ₀) ×
         LLBCSharp.EraseBackClosure E (fd.pipeInDataTysAt ρ₁) (fd.pipeOutDataTysAt ρ₁) ×
         LLBCSharp.EraseBackClosure E (fd.mainInDataTysAt ρ₁) (fd.mainOutDataTysAt ρ₁)) := by
      change (LLBCSharp.EraseBackRegionNested E fd ρ₀ × LLBCSharp.EraseBackRegionNested E fd ρ₁) = _
      rw [hT0, hT1]
    have hcq : cast q (cast p (x, b₀, bp₁, bm₁)) = cast (p.trans q) (x, (b₀, (bp₁, bm₁))) :=
      eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq (p.trans q) _).symm))
    rw [hcq, cast_pair_eq hbt.symm (p.trans q) x (b₀, (bp₁, bm₁)),
      cast_pair2_eq hT0.symm hT1.symm hbt.symm b₀ (bp₁, bm₁)]
    simp only [LLBCSharp.wrapBackTupleNested, hi₀, hi₁, Bool.false_eq_true, ↓reduceDIte]
    have hc0 : cast hT0 (cast hT0.symm b₀) = b₀ :=
      eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
    have hc1 : cast hT1 (cast hT1.symm (bp₁, bm₁)) = (bp₁, bm₁) :=
      eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))
    rw [hc0, hc1]
    rfl
  exact hgen_reg fd.regions hr _

theorem refmutDerefMut_externFnBodySoundNested {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {lp : LinkedProgNested SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasRefMutAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_nr : llbcTyHasNoRegions τ = Bool.true := by rfl)
    {name : String} (hfind_sem : lp.fnEnv name = some (refmutDerefMutExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
    HasRefMutMagicSpecs MSpecs →
    ExternFnBodySoundNested st MSpecs lp (refmutDerefMutExternOf τ hnb name) := by
  intro _ hm γt E hsub i hi_fn hi_fd
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasRefMutMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  iintro #Hprog #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock
    %hframe Hret_sz Hret_sl Hblocks
  iclear Hprog Hall
  unfold LLBCSharp.IrisWP.funSpecPreBodyNested
  icases Hpre with ⟨%f_sem, %hmeta, Hargs, _Hshr_in, Hwp⟩
  rcases hmeta with ⟨hfn_eq, hlen_llbc, hlen_hvs, _hws2, htm, hshr⟩
  rw [hi_fn] at hfn_eq
  dsimp only [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested, refmutDerefMutSigOf] at hfn_eq
  rw [hfind_sem] at hfn_eq
  cases hfn_eq
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested, refmutDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    rw [hi_fd] at hlen_llbc
    simpa [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested, refmutDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using hlen_llbc)
  obtain ⟨hv_in, hhv_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    rw [hi_fd] at hlen_hvs
    simpa [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested, refmutDerefMutSigOf,
      LLBC.FunSig.toSymbolicStub] using hlen_hvs)
  have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have hnb_llbc : τ.hasBorrows = Bool.false := by rwa [← LLBCSharp.toSymbolicTy_hasBorrows]
  have hcr0_llbc : τ.containsRegion 0 = Bool.false :=
    (llbcTy_containsRegion_false_both 0).2.2 τ hnb_llbc
  have hcr1_llbc : τ.containsRegion 1 = Bool.false :=
    (llbcTy_containsRegion_false_both 1).2.2 τ hnb_llbc
  have hgb0 := (giveBackDataTyList?_none_of_noBorrows [0]).2.2 τ hnb_llbc
  have hgb1 := (giveBackDataTyList?_none_of_noBorrows [1]).2.2 τ hnb_llbc
  have hp := symTy_noBorrows_props (toSymbolicTy τ) hnb
  have hp0 := hp.2.2.2.2.2.2 0
  have hp1 := hp.2.2.2.2.2.2 1
  rw [refmutDerefMutExternOf_toSymbolicStub τ hnb name] at hi_fd
  have h_ed1 : ([1] : List LLBC.RegionVar).eraseDups = [1] := rfl
  have hinner_eq :
      LLBCSharp.nestedInnerRegionsOf (refmutDerefMutSigOf τ name).toSymbolicStub.regions
        ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (refmutDerefMutSigOf τ name).toSymbolicStub.retTy = [0] := by
    simp [LLBCSharp.nestedInnerRegionsOf, refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner,
      LLBCSharp.Ty.collectNestedOuterRegions, toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBCSharp.Ty.flatMut,
      LLBC.AdtSpec.flatMut, LLBC.TyList.flatMut, LLBCSharp.Ty.containsRegion,
      LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion, refMutSpec,
      hnb, hnb_llbc, hp0.2.1, hp1.2.1, h_ed1]
  have hne_inner :
      (LLBCSharp.nestedInnerRegionsOf (refmutDerefMutSigOf τ name).toSymbolicStub.regions
        ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        (refmutDerefMutSigOf τ name).toSymbolicStub.retTy).isEmpty = Bool.false := by
    rw [hinner_eq]; rfl
  have hws2_sig : LLBCSharp.wellShapedNested2Sig (refmutDerefMutSigOf τ name).toSymbolicStub.regions
      ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
      (refmutDerefMutSigOf τ name).toSymbolicStub.retTy = Bool.true := by
    have hwf_sig := (refmutDerefMut_wellFormed τ hnb name).2.2
    dsimp only [ExternFunNested.toSymbolicStub, refmutDerefMutExternOf,
      ExternFunNested.ofFnLeanNested] at hwf_sig
    simp only [funDeclNestedSigWF, Bool.and_eq_true] at hwf_sig
    exact hwf_sig.1.1.1.2
  have hn2_sig : (refmutDerefMutSigOf τ name).toSymbolicStub.isStage1bNested2Sig = Bool.true :=
    LLBCSharp.IrisWP.isStage1bNested2Sig_of_ws2_outlives_empty _ hne_inner hws2_sig rfl
  have hflat_sig : (refmutDerefMutSigOf τ name).toSymbolicStub.isStage1aFlatSig = Bool.false :=
    LLBCSharp.FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hn2_sig
  dsimp only [refmutDerefMutExternOf, ExternFunNested.ofFnLeanNested] at htm hshr ⊢
  rw [hi_fd, hflat_sig, hn2_sig, hv_in_llbc, hhv_in] at htm hshr
  simp only [Bool.false_eq_true, ↓reduceIte] at htm hshr
  simp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    List.map, List.zip_cons_cons, List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    have hx_inv : ∃ (x1 x2 : Nat), hv_in = .adt "RefMut" (.prod (.nat x1) (.nat x2)) := by
      cases htm₀ with
      | plain hnb' _ => simp [LLBCSharp.Ty.hasBorrows] at hnb'
      | «mut» hnb' _ => simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at hnb'
      | mutProj _ _ hsym =>
        cases hsym with
        | adt heq hmv _ _ =>
          obtain ⟨ρ_x, rfl⟩ := refMutSpec_eq_of_eqUpToRegions ht_nr heq
          dsimp only [LLBC.AdtSpec.model, refMutSpec] at hmv
          cases hmv with
          | prod hm1 hm2 =>
            cases hm1 with
            | nat x1 =>
              cases hm2 with
              | nat x2 => exact ⟨x1, x2, rfl⟩
    obtain ⟨x1, x2, rfl⟩ := hx_inv
    let x : Nat × Nat := (x1, x2)
    have h_tys : (refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd =
        [.refMut 1 (.adt (refMutSpec 0 τ))] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, refMutSpec]
    have h_of : LLBCSharp.ofDataTuple ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
        [.adt "RefMut" (.prod (.nat x1) (.nat x2))] =
        some (cast (congrArg LLBCSharp.EraseTuple h_tys).symm x) := by
      have hgen : ∀ (ts : List LLBCSharp.Ty) (hts : ts = [.refMut 1 (.adt (refMutSpec 0 τ))]),
          LLBCSharp.ofDataTuple ts [.adt "RefMut" (.prod (.nat x1) (.nat x2))] =
            some (cast (congrArg LLBCSharp.EraseTuple hts).symm x) := by
        intro ts hts; subst hts; rfl
      exact hgen _ h_tys
    dsimp only at htm₀
    obtain ⟨ℓ_rm, ρ', ownAux_rm, vs_rm', hv_in_eq, _⟩ :=
      tyMatches_mutProj_refMut_inv ht_nr (x := x) htm₀
    subst hv_in_eq
    let v_rm_in : LLBC.Val :=
      .adt (refMutSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux_rm vs_rm'
    letI := (LLBC.Iris.evalTySem (GF := GF) lp.adtEnv τ).timeless_own
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_rm, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_in] using hlen_pb)
    obtain ⟨b_rc_ptr, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
      simpa [refmutDerefMutPLDeclOf] using hlen_lb)
    have h_rm : calleeEnv "rm" = some b_rm := by simpa [refmutDerefMutPLDeclOf] using henv "rm"
    have h_rcp : calleeEnv "rc_ptr" = some b_rc_ptr := by simpa [refmutDerefMutPLDeclOf] using henv "rc_ptr"
    have h_ret : calleeEnv "ret" = some retBlock := by simpa [refmutDerefMutPLDeclOf] using henv "ret"
    irevert Hargs
    rw [hvs_in, hv_in_llbc]
    dsimp only [List.zip, List.zipWith]
    iintro Hargs
    ihave ⟨_, Hown0⟩ : ⌜(Val.borrowMut ℓ_rm v_rm_in).isLLBC = Bool.true⌝ ∗
        LLBC.Iris.ownVal (GF := GF) γt (.borrowMut ℓ_rm v_rm_in) vs_in $$ [Hargs]
    · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun (_ : Nat) (p : PL.PLVal × LLBC.Val) =>
        iprop(⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1))
        (x := (vs_in, .borrowMut ℓ_rm v_rm_in))).mp
      dsimp only [v_rm_in]
      iexact Hargs
    icases (UnsafeAutomation.ownVal_borrowMut_elim γt ℓ_rm v_rm_in vs_in) $$ Hown0 with
      ⟨%a_rm, #Haddr_rm, %hvs_eq, Hcells_rm⟩
    subst hvs_eq
    icases (LLBC.Iris.ownValCells_iff_ownVal (v := v_rm_in) rfl).mp $$ Hcells_rm with
      ⟨%vs_rmc, Hsl_rm, Hown_rm⟩
    have hadt_rm :
        LLBC.Iris.ownVal (GF := GF) γt v_rm_in vs_rmc ⊢
          ⌜vs_rmc = vs_rm'⌝ ∗
          refMutAdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt
            (.prod (.nat x.1) (.nat x.2)) ownAux_rm vs_rm' := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      erw [hadt.2 ρ' τ]
      dsimp only [refMutSemAdtEntry]
      iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
      isplitl []; · ipureintro; exact hvs
      · iexact Hadt
    icases hadt_rm $$ Hown_rm with ⟨%hvs_rmc, Hadt⟩
    subst hvs_rmc
    irevert Hadt
    unfold refMutAdtOwn
    iintro ⟨%rcid, %rmid, %a_rc, %cid_f, %cid_v, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc,
      %γt_orig, %q_rc, %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs_rm, %hγ, %hplain_v, %hlen_v⟩,
      #Hreg, #HrdReg, Hsl_v, HI_v, Hm_rc, Hrm_mod, Hrd_frag, Hfv_none, Hpk_rc, Hpk_v,
      Ho_f, Ho_v, Ho_rc⟩
    injection hmv with hm1 hm2
    injection hm1 with hrcid_eq; injection hm2 with hrmid_eq
    subst hrcid_eq hrmid_eq haux hvs_rm hγ
    irevert Hblocks
    dsimp only [refmutDerefMutPLDeclOf, List.cons_append, List.nil_append,
      List.append, List.map, List.zip, List.zipWith, List.replicate]
    rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbrm_sz, Hbrm_sl, Hbrcp_sz, Hbrcp_sl, _⟩
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    rw [hhv_in]
    dsimp only [LLBCSharp.wrapFnToSemNested]
    rw [h_of]
    dsimp only
    have hwp_rw : refmutDerefMutFnOf τ hnb name (cast (congrArg LLBCSharp.EraseTuple h_tys).symm x) =
        refmutDerefMutFnOf τ hnb name (cast (by simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
          toSymbolicTy, refMutSpec, LLBC.AdtSpec.model, LLBCSharp.EraseTuple,
          LLBCSharp.eraseTy]) x) := by
      rfl
    rw [hwp_rw]
    erw [cast_eq]
    dsimp only [refmutDerefMutFnOf]
    have hmut_sig : (refmutDerefMutSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.true := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasNonStaticMutSignature, toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows]
    have hreg10 : (refmutDerefMutSigOf τ name).toSymbolicStub.regions = [1, 0] := rfl
    have hi_1 : LLBCSharp.isNestedInnerRegion (refmutDerefMutSigOf τ name).toSymbolicStub.params
        (refmutDerefMutSigOf τ name).toSymbolicStub.retTy 1 = Bool.false := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.isNestedInnerRegion,
        LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
        toSymbolicTy, hp1.2.1]
    have hi_0 : LLBCSharp.isNestedInnerRegion (refmutDerefMutSigOf τ name).toSymbolicStub.params
        (refmutDerefMutSigOf τ name).toSymbolicStub.retTy 0 = Bool.true := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.isNestedInnerRegion,
        LLBCSharp.outerRegionsOfInner, LLBCSharp.Ty.collectNestedOuterRegions,
        toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
        LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut, LLBC.TyList.flatMut, hnb, hnb_llbc,
        LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion,
        refMutSpec, hp0.2.1, h_ed1]
    have hin1 : (refmutDerefMutSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 1 =
        [eraseTyData (toSymbolicTy τ)] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
        LLBCSharp.Ty.projMutDataTysAt]
    have hout1 : (refmutDerefMutSigOf τ name).toSymbolicStub.outerBackOutDataTysAt 1 =
        [.adt "RefMut" (.prod .nat .nat)] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.FunDecl.outerBackOutDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt,
        LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
        LLBCSharp.Ty.projMutDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter,
        LLBCSharp.nestedInnerRegionsOf, LLBCSharp.outerRegionsOfInnerTys,
        LLBC.AdtSpec.name, LLBC.AdtSpec.model, refMutSpec, hnb]
    have hpin0 : (refmutDerefMutSigOf τ name).toSymbolicStub.pipeInDataTysAt 0 = [] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.FunDecl.pipeInDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysAt,
        LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys, LLBCSharp.giveBackDataTyList?,
        LLBCSharp.combinePairBackTy, refMutSpec, hnb, hgb0]
    have hpout0 : (refmutDerefMutSigOf τ name).toSymbolicStub.pipeOutDataTysAt 0 = [] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.FunDecl.pipeOutDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysAt,
        LLBCSharp.FunDecl.remSlotTysFor, LLBCSharp.lookupErasedSlotTys, hnb]
    have hmin0 : (refmutDerefMutSigOf τ name).toSymbolicStub.mainInDataTysAt 0 = [] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.FunDecl.mainInDataTysAt, LLBCSharp.Ty.mutBorrowDataTysAt,
        LLBCSharp.Ty.directMutDataTysAt, LLBCSharp.Ty.projMutDataTysAt,
        LLBCSharp.Ty.nestedMutInnerDataTysAt, LLBCSharp.FunDecl.remSlotTysFor,
        LLBCSharp.lookupErasedSlotTys, hnb]
    have hmout0 : (refmutDerefMutSigOf τ name).toSymbolicStub.mainOutDataTysAt 0 = [] := by
      simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.FunDecl.mainOutDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt,
        LLBCSharp.Ty.directMutDataTysAt, LLBCSharp.Ty.projMutDataTysAt,
        LLBCSharp.Ty.nestedMutInnerDataTysAt, LLBCSharp.giveBackDataTy?,
        LLBCSharp.combineAdtBackTys, LLBCSharp.giveBackDataTyList?,
        LLBCSharp.combinePairBackTy, refMutSpec, hgb0]
    have hret_eq :
        (eraseTy (toSymbolicTy τ) ×
          EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)] [.adt "RefMut" (.prod .nat .nat)] ×
          EraseBackClosure SpecE [] [] ×
          EraseBackClosure SpecE [] []) =
        LLBCSharp.EraseReturnNested (E := SpecE) (refmutDerefMutSigOf τ name).toSymbolicStub :=
      (eraseReturnNested_refmutDerefMut (E := SpecE) hmut_sig hreg10 hi_1 hi_0
        hin1 hout1 hpin0 hpout0 hmin0 hmout0).symm
    simp only [hmut_sig, ↓reduceIte]
    unfold wpMWithFail
    rw [wpWithFail_bind_eq]
    erw [wpWithFail_cast_ret _ hret_eq]
    dsimp only [refmutDerefMutCore]
    rw [wpWithFail_bind_eq]
    iintro Hwp
    imod (wpWithFail_refmut_unpack hm'
        "mut_enter" [.adt "RefMut" (.prod (.nat x.1) (.nat x.2))]
        (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)) _
        { Idx := LLBCSharp.DataVal,
          Pre := fun hv => refMutModel x.2 (1 : _root_.Iris.Qp).half hv,
          Post := fun hv r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝) }
        (by simp [refMutMagicSpec]))
        $$ Hwp with ⟨%hv_spec, Hrm_cli, Hpost_enter⟩
    icases refMutModel_agree $$ Hrm_mod Hrm_cli with %heq_hv
    subst heq_hv
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_v hv_cur := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [UnsafeAutomation.toLLBCTy_toSymbolicTy] using hplain_v
    obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost_enter $$ %z_cur []
    · ipureintro; exact hz_cur
    imod Hpost_enter with Hwp_ret
    irevert Hwp_ret; rw [wpWithFail_ret]; iintro Hfupd_Ψ
    imod Hfupd_Ψ with Hwp_ret2
    irevert Hwp_ret2; rw [wpWithFail_ret]; iintro HΨ
    imodintro
    iapply LLBC.Iris.lwp_of_wp
    iapply _root_.Iris.wp_fupd
    dsimp only [refmutDerefMutPLDeclOf]
    iapply (wp_refmut_deref_mut_pl_body h_rm h_rcp h_ret) $$ Hret_sz Hret_sl
      [Hbrm_sz Hbrm_sl Hbrcp_sz Hbrcp_sl] Hsl_rm
    · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
      iframe Hbrm_sz Hbrm_sl Hbrcp_sz Hbrcp_sl
    iintro !> Hsl_rm_back
    imod (LLBC.Iris.loanAddrTok_alloc (a_rc.shift 1)) with ⟨%ℓ_ret, #Haddr_ret⟩
    have htm_ret : TyMatchesLLBC (refmutDerefMutSigOf τ name).toSymbolicStub.retTy
        (.borrowMut ℓ_ret v_v) hv_cur := by
      dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
      exact .mut (by simpa [LLBCSharp.toSymbolicTy_hasBorrows] using hnb) hplain_sym
    let b₁_lean : LLBCSharp.EraseBackClosure SpecE [eraseTyData (toSymbolicTy τ)]
        [.adt "RefMut" (.prod .nat .nat)] :=
      fun x_new =>
        let hv_new := LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) x_new
        ITree.bind
          (SpecE.call "refmut" "mut_exit"
            [.adt "RefMut" (.prod (.nat x.1) (.nat x.2)), hv_new] (.data .unit) none)
          fun _ => .ret x
    let b₀_pipe_lean : LLBCSharp.EraseBackClosure SpecE [] [] := fun _ => .ret ()
    let b₀_main_lean : LLBCSharp.EraseBackClosure SpecE [] [] := fun _ => .ret ()
    let v_back1 : BackClosure SpecE :=
      LLBCSharp.wrapBackClosure [eraseTyData (toSymbolicTy τ)] [.adt "RefMut" (.prod .nat .nat)] b₁_lean
    let v_back0_pipe : BackClosure SpecE := LLBCSharp.wrapBackClosure [] [] b₀_pipe_lean
    let v_back0_main : BackClosure SpecE := LLBCSharp.wrapBackClosure [] [] b₀_main_lean
    let resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF :=
      fun ℓ v shr => iprop(⌜ℓ = ℓ_rm ∧ v = v_rm_in ∧ shr = []⌝)
    let resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF :=
      fun _ _ _ _ => iprop(emp)
    let remAbs : LLBC.RegionVar → List DataVal → IProp GF :=
      fun _ _ => refMutAdtProj τ (LLBC.Iris.evalTySem lp.adtEnv τ) 0 γt
        (.prod (.nat x.1) (.nat x.2)) (.lit .unit)
    let outerChildEdge : LLBC.RegionVar → LLBC.RegionVar → List DataVal → IProp GF :=
      fun _ _ _ => iprop(emp)
    let remAbsShr : LLBC.RegionVar → IProp GF := fun _ => iprop(emp)
    let outerChildEdgeShr : LLBC.RegionVar → LLBC.RegionVar → IProp GF := fun _ _ => iprop(emp)
    have h_ed_nil : ([] : List LLBC.RegionVar).eraseDups = [] := rfl
    have hshr_nil : i.shrArgs = [] := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        LLBCSharp.IrisWP.llbcShrLeavesNested, LLBCSharp.IrisWP.llbcShrLeaves,
        LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
        LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut, hnb_llbc] at hshr
      simp only [ite_self] at hshr
      exact LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hshr
    unfold LLBCSharp.IrisWP.funSpecPostNested
    rw [hi_fd, hflat_sig, hn2_sig]
    dsimp only
    rw [hmut_sig]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists (.borrowMut ℓ_ret v_v), hv_cur, [v_back1, v_back0_pipe, v_back0_main], [],
      resBor, resLoan, remAbs, outerChildEdge, remAbsShr, outerChildEdgeShr
    isplitl []
    · ipureintro
      refine ⟨by simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.sizeof], htm_ret.isLLBC, rfl, ?_, htm_ret, ?_, ?_,
        (fun _ _ _ _ _ => .rfl), ?_, ?_⟩
      · simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]
      · have hlen_in := congrArg List.length hinner_eq
        dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub,
          List.map_map, Function.comp_def] at hlen_in ⊢
        rw [hlen_in]
        rfl
      · simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.IrisWP.llbcShrLeavesNested, hnb]
      · intro ℓ v shr
        iintro ⟨%h1, %h2, %h3⟩
        isplitl [] <;> (ipureintro; exact ⟨h1, h2, h3⟩)
      · intro ℓ v shr hv
        iintro _
        isplitl [] <;> (ipureintro; trivial)
    isplitl [Hsl_v HI_v]
    · iapply (UnsafeAutomation.ownVal_borrowMut_intro γt ℓ_ret (a_rc.shift 1) v_v) $$ Haddr_ret
      iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_sym.to_ownPlainVal.hasOuterLoan_false).mpr
      iexists vs_v; iframe Hsl_v
      iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_v).mp $$ HI_v
    isplitl []
    · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
    isplitl [HΨ]
    · have hwrap := wrapReturnDataNested_refmutDerefMut (E := SpecE)
          (refmutDerefMutSigOf τ name).toSymbolicStub
          hmut_sig hreg10 hi_1 hi_0 hin1 hout1 hpin0 hpout0 hmin0 hmout0
          (dataToEraseTy (toSymbolicTy τ) z_cur) b₁_lean b₀_pipe_lean b₀_main_lean
      dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal] at hwrap
      rw [toDataVal_dataToEraseTy, hz_cur] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · imodintro
      have hpair_eq :
          LLBCSharp.IrisWP.pairRegionsWithNestedBacks
            (refmutDerefMutSigOf τ name).toSymbolicStub.regions
            (LLBCSharp.nestedInnerRegionsOf (refmutDerefMutSigOf τ name).toSymbolicStub.regions
              ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
              (refmutDerefMutSigOf τ name).toSymbolicStub.retTy)
            [v_back1, v_back0_pipe, v_back0_main] =
          [(1, Bool.false, [v_back1]), (0, Bool.true, [v_back0_pipe, v_back0_main])] := by
        rw [hinner_eq, hreg10]; rfl
      have hchild_len_1 :
          (refmutDerefMutSigOf τ name).toSymbolicStub.outerChildDataTysAt 1 = [] := by
        simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb]
      erw [hpair_eq]
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitr []
      · -- Outer region `1` (`v_back1`)
        have hwait_1 :
            (LLBCSharp.nestedInnerRegionsOf (refmutDerefMutSigOf τ name).toSymbolicStub.regions
              ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
              (refmutDerefMutSigOf τ name).toSymbolicStub.retTy).filter
              (fun ρ_in =>
                (LLBCSharp.outerRegionsOfInnerTys
                  ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
                  (refmutDerefMutSigOf τ name).toSymbolicStub.retTy ρ_in).contains 1) = [0] := by
          rw [hinner_eq]
          simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner,
            LLBCSharp.Ty.collectNestedOuterRegions, LLBCSharp.Ty.hasBorrows,
            LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBCSharp.Ty.flatMut,
            LLBC.AdtSpec.flatMut, LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion,
            LLBC.TyList.containsRegion, refMutSpec, hnb_llbc, hp0.2.1]
        have hbout_1 : LLBCSharp.IrisWP.llbcBorrowsOutListAtNested 1
            [("rm", LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (refMutSpec 0 τ)))]
            [.borrowMut ℓ_rm v_rm_in] =
            [(ℓ_rm, LLBCSharp.Ty.adt (refMutSpec 0 τ))] := by
          simp [LLBCSharp.IrisWP.llbcBorrowsOutListAtNested, LLBCSharp.IrisWP.llbcBorrowsOutAtNested]
        rw [hwait_1, hchild_len_1, hv_in_llbc, hshr_nil]
        dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBC.FunSig.emitBack, Bool.not_true,
          LLBCSharp.IrisWP.shrTokAt, List.map]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hbout_1]
        dsimp only [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
          LLBCSharp.IrisWP.adtShrSlotsAt, List.flatMap, List.zip, List.zipWith, List.map,
          List.flatten, List.append, List.nil_append, List.append_nil, List.filter, List.length]
        simp only [beq_self_eq_true, ↓reduceIte]
        unfold LLBCSharp.IrisWP.ConcreteAbsInterpOuterNestedG
        isplit
        · iintro %hfalse; cases hfalse
        · iintro %loanHVs %nestedIns %Φ_fail %Ψ %hlen_lh Hwp_b Hmut_in _ _ _
          obtain ⟨hv_new, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa using hlen_lh)
          have hnot_nest : LLBCSharp.IrisWP.isNestedMutSlot (toSymbolicTy τ) = Bool.false := by
            simp [LLBCSharp.IrisWP.isNestedMutSlot, hnb]
          rcases nestedIns with _ | ⟨⟨_, _⟩, _⟩
          · irevert Hmut_in
            unfold LLBCSharp.IrisWP.absMutLoanInputsNested
            dsimp only [List.length, List.take, id]
            rw [hnot_nest]
            simp only [Bool.false_eq_true, ↓reduceIte]
            iintro ⟨⟨%v_new, Hmut_new, %hplain_new⟩, _⟩
            have hdt_new : DataValHasTy hv_new (eraseTyData (toSymbolicTy τ)) :=
              hplain_new.valHasType
            obtain ⟨y_new, hy_new⟩ := exists_of_dataValHasTy hdt_new
            have hb1 :
                v_back1 [hv_new] =
                  ITree.bind
                    (SpecE.call "refmut" "mut_exit"
                      [.adt "RefMut" (.prod (.nat x.1) (.nat x.2)), hv_new] (.data .unit) none)
                    fun _ => .ret [.adt "RefMut" (.prod (.nat x.1) (.nat x.2))] := by
              dsimp only [v_back1, b₁_lean]
              rw [show [hv_new] = LLBCSharp.toDataTupleD [eraseTyData (toSymbolicTy τ)] y_new from
                  by dsimp only [LLBCSharp.toDataTupleD]; rw [hy_new],
                LLBCSharp.wrapBackClosure_toDataTupleD]
              rw [ITree.bind_assoc]
              congr 1; funext _; rw [ITree.bind_ret]; rfl
            irevert Hwp_b
            unfold wpMWithFail
            rw [hb1, wpWithFail_bind_eq]
            iintro Hwp_b
            imod (wpWithFail_refmut_unpack hm'
                "mut_exit" [.adt "RefMut" (.prod (.nat x.1) (.nat x.2)), hv_new]
                (.data .unit) none _
                { Idx := Unit,
                  Pre := fun _ => iprop(True),
                  Post := fun _ _ => refMutModel x.2 (1 : _root_.Iris.Qp).half hv_new }
                (by simp [refMutMagicSpec])) $$ Hwp_b with ⟨%_, _, Hpost_exit⟩
            imod (refMutModel_update (by rw [_root_.Iris.Qp.half_add_half]) hv_new) $$
              Hrm_mod Hrm_cli with ⟨Hrm_mod', Hrm_cli'⟩
            ispecialize Hpost_exit $$ %() Hrm_cli'
            imod Hpost_exit with Hwp_ret_b
            irevert Hwp_ret_b; rw [wpWithFail_ret]; iintro Hfupd_Ψ
            imod Hfupd_Ψ with HΨ_b
            iunfold LLBC.Iris.mutLoanTok at Hmut_new
            icases Hmut_new with ⟨%a_v, #Haddr_v, Hcells_v⟩
            icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_ret Haddr_v with %ha_v_eq
            subst ha_v_eq
            icases (LLBC.Iris.ownValCells_iff_ownVal hplain_new.to_ownPlainVal.hasOuterLoan_false).mp $$ Hcells_v with
              ⟨%vs_v_new, Hsl_v_new, Hown_v_new⟩
            have hplain_new_llbc : LLBC.OwnPlainValTyLLBC τ v_new hv_new := by
              simpa [UnsafeAutomation.toLLBCTy_toSymbolicTy] using (OwnPlainValTy.to_llbc.mp hplain_new)
            ihave ⟨%hlen_v_new, Hown_v_new⟩ :
                ⌜vs_v_new.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_new vs_v_new $$ [Hown_v_new]
            · iunfold LLBC.Iris.ownVal at Hown_v_new
              icases Hown_v_new with ⟨Hc, Hno⟩
              icases LLBC.Iris.HasValConcretizes.length_eq $$ Hc with %hl
              isplitl []; · ipureintro; rw [hl, hplain_new_llbc.sizeof_eq]
              · unfold LLBC.Iris.ownVal; iframe Hc Hno
            ihave HI_new : (LLBC.Iris.evalTySem (GF := GF) lp.adtEnv τ).own γt v_new vs_v_new $$ [Hown_v_new]
            · iapply (LLBC.Iris.evalTySem_own_iff_ownVal hplain_new_llbc).mpr
              iexact Hown_v_new
            have hsym_out : LLBCSharp.IrisWP.SymTyMatchesOwn (.adt (refMutSpec 0 τ)) v_rm_in
                (.adt "RefMut" (.prod (.nat x.1) (.nat x.2))) :=
              .adt (.mk (by rfl) (.cons (.refl τ) .nil)) (by
                dsimp only [refMutSpec]; exact .prod (.nat x.1) (.nat x.2)) (by
                simp [refMutSpec_sizeof]) (by
                intro h; simp [LLBC.AdtSpec.hasBorrows] at h)
            imodintro
            iexists [.adt "RefMut" (.prod (.nat x.1) (.nat x.2))]
            isplitl []; · ipureintro; rfl
            iframe HΨ_b
            isplitl [Hsl_v_new HI_new Hm_rc Hrm_mod' Hrd_frag Hfv_none Hpk_rc Hpk_v Ho_f Ho_v Ho_rc Hsl_rm_back]
            · unfold LLBCSharp.IrisWP.concreteAbsMutOutputsNested
              dsimp only [List.length, List.take]
              simp only [LLBCSharp.IrisWP.isNestedMutSlot, LLBCSharp.Ty.hasBorrows,
                LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBCSharp.Ty.nestedMutShapeOk,
                LLBC.AdtSpec.flatMut, LLBC.TyList.flatMut, refMutSpec, List.isEmpty, hnb_llbc,
                Bool.not_false, Bool.true_or, Bool.false_or,
                Bool.and_true, ↓reduceIte]
              isplitr []
              · iexists v_rm_in, []
                isplitl [Hsl_v_new HI_new Hm_rc Hrm_mod' Hrd_frag Hfv_none Hpk_rc Hpk_v Ho_f Ho_v Ho_rc Hsl_rm_back]
                · unfold LLBC.Iris.mutLoanTok
                  iexists a_rm
                  iframe Haddr_rm
                  iapply (LLBC.Iris.ownValCells_iff_ownVal (v := v_rm_in) rfl).mpr
                  iexists [.ptr a_rc]
                  iframe Hsl_rm_back
                  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
                  isplitl []; · ipureintro; exact ⟨rfl, by simp [refMutSpec_sizeof]⟩
                  erw [hadt.2 ρ' τ]
                  isplitl []; · ipureintro; simp [refMutSpec_sizeof]
                  unfold refMutSemAdtEntry refMutAdtOwn
                  iexists x.1, x.2, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc,
                    γt, q_rc, v_new, hv_orig, hv_new, vs_v_new
                  isplitl []
                  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, hplain_new_llbc, hlen_v_new⟩
                  iframe Hreg HrdReg Hsl_v_new Hm_rc Hrm_mod' Hrd_frag Hfv_none Hpk_rc Hpk_v Ho_f Ho_v Ho_rc
                  iexact HI_new
                · isplitl []; · dsimp only [LLBCSharp.IrisWP.symRawShrTokBag]; ipureintro; trivial
                  isplitl []; · dsimp only [resBor]; ipureintro; exact ⟨rfl, rfl, rfl⟩
                  ipureintro
                  refine ⟨hsym_out, ?_⟩
                  dsimp only [LLBCSharp.IrisWP.symShrLeaves, refMutSpec]
                  exact LLBCSharp.IrisWP.SymShrTokMatch.nil_iff.mpr rfl
              · unfold LLBCSharp.IrisWP.concreteAbsMutOutputsNested; ipureintro; trivial
            isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut
                          simp only [List.take, List.drop]; ipureintro; trivial
            isplitl []
            · unfold LLBCSharp.IrisWP.absNestedLoanResiduals
              dsimp only [List.length, List.take]
              rw [hnot_nest]; simp only [Bool.false_eq_true, ↓reduceIte]
              unfold LLBCSharp.IrisWP.absNestedLoanResiduals; ipureintro; trivial
            isplitl []
            · iapply BI.BigSepL.bigSepL_singleton.mpr
              dsimp only [outerChildEdge]; ipureintro; trivial
            isplitl []
            · iapply BI.BigSepL.bigSepL_singleton.mpr
              dsimp only [outerChildEdgeShr]; ipureintro; trivial
            isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
            · unfold LLBCSharp.IrisWP.concreteProjShr; exact BI.true_intro
          · irevert Hmut_in
            unfold LLBCSharp.IrisWP.absMutLoanInputsNested
            dsimp only [List.length, List.take]
            rw [hnot_nest]; simp only [Bool.false_eq_true, ↓reduceIte]
            iintro ⟨_, Hbad⟩
            iexfalso
            iunfold LLBCSharp.IrisWP.absMutLoanInputsNested at Hbad
            iexact Hbad
      · -- Inner region `0` (`pipe_0` and `main_0`)
        iapply BI.BigSepL.bigSepL_singleton.mpr
        dsimp only
        simp only [↓reduceIte]
        have hrem_len_0 : ((refmutDerefMutSigOf τ name).toSymbolicStub.remSlotTysFor 0).length = 0 := rfl
        isplitl []
        · -- `pipe_0` (`v_back0_pipe`)
          have hpend_in_0 : LLBCSharp.IrisWP.llbcNestedPendingLoansListAt 0
              [("rm", LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (refMutSpec 0 τ)))]
              [.borrowMut ℓ_rm v_rm_in] = [(ℓ_rm, .adt (refMutSpec 0 τ))] := by
            simp [LLBCSharp.IrisWP.llbcNestedPendingLoansListAt, LLBCSharp.IrisWP.llbcNestedPendingLoansAt,
              LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
              LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut, LLBCSharp.Ty.containsRegion,
              LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion, refMutSpec,
              hnb_llbc, hcr0_llbc]
          have hparents_filt :
              (LLBCSharp.outerRegionsOfInnerTys
                  ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
                  (refmutDerefMutSigOf τ name).toSymbolicStub.retTy 0).filter
                  (fun ρ' => (refmutDerefMutSigOf τ name).toSymbolicStub.regions.contains ρ') = [1] := by
            simp [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
              LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner,
              LLBCSharp.Ty.collectNestedOuterRegions, LLBCSharp.Ty.hasBorrows,
              LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, LLBCSharp.Ty.flatMut,
              LLBC.AdtSpec.flatMut, LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion,
              LLBC.TyList.containsRegion, refMutSpec, hnb, hnb_llbc, hcr0_llbc, hp0.2.1, h_ed1]
          have hparents_0 :
              ((LLBCSharp.outerRegionsOfInnerTys
                  ((refmutDerefMutSigOf τ name).toSymbolicStub.params.map Prod.snd)
                  (refmutDerefMutSigOf τ name).toSymbolicStub.retTy 0).filter
                  (fun ρ' => (refmutDerefMutSigOf τ name).toSymbolicStub.regions.contains ρ')).map
                (fun ρ' => (ρ', ((refmutDerefMutSigOf τ name).toSymbolicStub.outerChildDataTysAt ρ').length)) =
                [(1, 0)] := by
            rw [hparents_filt, List.map_singleton, hchild_len_1]
            rfl
          have hpend_out_0 : LLBCSharp.IrisWP.llbcNestedPendingBorrowsAt 0
              (refmutDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
            simp [LLBCSharp.IrisWP.llbcNestedPendingBorrowsAt, LLBCSharp.IrisWP.llbcNestedPendingLoansAt,
              refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, hnb]
          rw [hparents_0, hpend_out_0, hrem_len_0, hv_in_llbc]
          dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            LLBC.FunSig.emitBack, Bool.not_true, List.map]
          rw [hpend_in_0]
          unfold LLBCSharp.IrisWP.ConcreteAbsInterpPipeG
          isplit
          · iintro %hfalse; cases hfalse
          · iintro %pipeIns %Φ_fail %Ψ %hlen_p Hwp_p Hpin Hchild _Hchild_shr
            have hlen_p0 : pipeIns.length = 0 := by
              simpa [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
                LLBCSharp.giveBackDataTyList?, LLBCSharp.combinePairBackTy,
                refMutSpec, hnb_llbc, hgb0] using hlen_p
            have hnil_p : pipeIns = [] := List.eq_nil_of_length_eq_zero hlen_p0
            subst hnil_p
            have hb_pipe : v_back0_pipe [] = ITree.ret [] := by
              dsimp only [v_back0_pipe, b₀_pipe_lean]
              rw [show ([] : List DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
                LLBCSharp.wrapBackClosure_toDataTupleD]
              exact ITree.bind_ret () _
            irevert Hwp_p
            unfold wpMWithFail
            rw [hb_pipe, wpWithFail_ret]
            iintro Hfupd_Ψ
            imod Hfupd_Ψ with HΨ_p
            irevert Hpin
            simp only [LLBCSharp.IrisWP.concretePendingProjInputs,
              LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
              LLBCSharp.giveBackDataTyList?, LLBCSharp.combinePairBackTy,
              refMutSpec, hgb0, List.foldl, List.zip, List.zipWith,
              LLBCSharp.IrisWP.pendingProjLoanShrAtom,
              LLBCSharp.IrisWP.mkConcreteResCtx, resBor]
            iintro ⟨⟨%v_new, %shr_new, ⟨%_, %hv_new_eq, %hshr_new_eq⟩, Hproj_res⟩, _⟩
            subst hv_new_eq hshr_new_eq
            irevert Hproj_res
            dsimp only [LLBCSharp.IrisWP.ProjResShr]
            rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
            dsimp only [LLBCSharp.IrisWP.adtProjListShr]
            erw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (refMutSpec 0 τ) = [0] from rfl]
            simp only [List.isEmpty, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            iintro ⟨%_, Hadt_proj⟩
            ihave Hproj_atom :
                (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).adtProj 0 γt
                  ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).projKeyOf
                    (.prod (.nat x.1) (.nat x.2)) .unit)
                  (.lit .unit) $$ [Hadt_proj]
            · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun _ idx =>
                (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).adtProj idx γt
                  ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).projKeyOf
                    (.prod (.nat x.1) (.nat x.2)) .unit)
                  (.lit .unit))).mp
              iexact Hadt_proj
            irevert Hproj_atom
            erw [hadt.2 ρ' τ]
            dsimp only [refMutSemAdtEntry]
            iintro Hproj_atom
            imodintro
            iexists []
            isplitl []; · ipureintro; rfl
            iframe HΨ_p
            isplitl []
            · simp only [LLBCSharp.IrisWP.concretePendingProjOutputs, List.drop_nil,
                List.take_nil]
              ipureintro; trivial
            · isplitl [Hproj_atom]
              · dsimp only [remAbs]; iexact Hproj_atom
              · dsimp only [remAbsShr]; ipureintro; trivial
        · -- `main_0` (`v_back0_main`)
          have hmut_0 : LLBCSharp.IrisWP.llbcMutProjSlotsAt 0
              (LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (refMutSpec 0 τ)))
              (.borrowMut ℓ_rm v_rm_in) = [] := by
            simp [LLBCSharp.IrisWP.llbcMutProjSlotsAt]
          have hnest_mut_0 : LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt 0
              (LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (refMutSpec 0 τ)))
              (.borrowMut ℓ_rm v_rm_in) = [] := by
            simp [LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt,
              LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
              LLBCSharp.giveBackDataTyList?, LLBCSharp.combinePairBackTy,
              refMutSpec, hgb0]
          have hret_nest_mut_0 : LLBCSharp.IrisWP.llbcNestedRetMutProjSlotsAt 0
              (refmutDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
            simp [LLBCSharp.IrisWP.llbcNestedRetMutProjSlotsAt, LLBCSharp.IrisWP.llbcNestedParamMutSlotsAt,
              refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, hnb]
          have hret_nest_shr_0 : LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt 0
              (refmutDerefMutSigOf τ name).toSymbolicStub.retTy (.borrowMut ℓ_ret v_v) = [] := by
            simp [LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt, refmutDerefMutSigOf,
              LLBC.FunSig.toSymbolicStub, toSymbolicTy, hnb]
          have hparam_shr_0 : LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt 0
                (LLBCSharp.Ty.refMut 1 (LLBCSharp.Ty.adt (refMutSpec 0 τ)))
                (.borrowMut ℓ_rm v_rm_in) =
              [(.adt (refMutSpec 0 τ), v_rm_in)] := by
            simp [LLBCSharp.IrisWP.llbcNestedAdtShrSlotsAt, LLBCSharp.IrisWP.adtShrSlotsAt,
              v_rm_in, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows,
              LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut, LLBCSharp.Ty.containsRegion,
              LLBC.AdtSpec.containsRegion, LLBC.TyList.containsRegion, refMutSpec,
              hnb_llbc, hcr0_llbc]
          rw [hrem_len_0, hv_in_llbc, hshr_nil]
          dsimp only [refmutDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
            LLBC.FunSig.emitBack, Bool.not_true,
            List.map] at hret_nest_mut_0 hret_nest_shr_0 ⊢
          rw [hret_nest_mut_0, hret_nest_shr_0]
          simp only [LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcMutProjSlotsAt,
            LLBCSharp.IrisWP.adtShrSlotsAt, LLBCSharp.IrisWP.llbcBorrowsOutListAtNested,
            LLBCSharp.IrisWP.llbcBorrowsOutAtNested, LLBCSharp.IrisWP.shrTokAt,
            List.flatMap_cons, List.flatMap_nil, List.zip_cons_cons, List.zip_nil_left,
            List.map_nil, List.append_nil, List.nil_append, List.filter]
          rw [hnest_mut_0, hparam_shr_0]
          simp only [show (1 == 0) = Bool.false from rfl, Bool.false_eq_true, ↓reduceIte]
          unfold LLBCSharp.IrisWP.ConcreteAbsInterpMainNestedG
          isplit
          · iintro %hfalse; cases hfalse
          · iintro %mainIns %Φ_fail %Ψ %hlen_m Hwp_m _ _ Hrem _Hrem_shr _ _
            have hnil_m : mainIns = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_m)
            subst hnil_m
            have hb_main : v_back0_main [] = ITree.ret [] := by
              dsimp only [v_back0_main, b₀_main_lean]
              rw [show ([] : List DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
                LLBCSharp.wrapBackClosure_toDataTupleD]
              exact ITree.bind_ret () _
            irevert Hwp_m
            unfold wpMWithFail
            rw [hb_main, wpWithFail_ret]
            iintro Hfupd_Ψ
            imod Hfupd_Ψ with HΨ_m
            imodintro
            iexists []
            isplitl []; · ipureintro; rfl
            iframe HΨ_m
            isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs
                          dsimp only [List.length, List.take]; ipureintro; trivial
            isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut
                          dsimp only [List.length, List.drop]; ipureintro; trivial
            isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
            · dsimp only [LLBCSharp.IrisWP.concreteProjShr]
              isplitr []
              · dsimp only [LLBCSharp.IrisWP.ProjResShr]
                rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
                dsimp only [LLBCSharp.IrisWP.adtProjListShr]
                erw [show LLBCSharp.IrisWP.adtShrBackIdxs [0] (refMutSpec 0 τ) = [0] from rfl]
                simp only [List.isEmpty, refMutSpec, Bool.not_true, Bool.false_or,
                  Bool.false_eq_true, ↓reduceIte]
                isplitl []
                · ipureintro
                  exact .mk (by rfl) (.cons (.refl τ) .nil)
                · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun _ idx =>
                    (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).adtProj idx γt
                      ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).projKeyOf
                        (.prod (.nat x.1) (.nat x.2)) .unit)
                      (.lit .unit))).mpr
                  erw [hadt.2 ρ' τ]
                  dsimp only [refMutSemAdtEntry]
                  iexact Hrem
              · ipureintro; trivial

private theorem refcell3_flag_clear_step {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (rcid rmid γ_rd γ_pk γ_sh_f γ_sh_v γ_rc : _root_.Iris.GName)
    (a_rc : PL.Addr) (cid_f cid_v : LLBC.CellId) (q : _root_.Iris.Qp)
    (hv_orig hv_cur : LLBCSharp.DataVal) (v_v : LLBC.Val) (vs_v : PL.PLVal)
    (hplain_v : LLBC.OwnPlainValTyLLBC τ v_v hv_cur) (hlen_v : vs_v.length = τ.sizeof) :
    ⊢@{IProp GF}
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
        (LLBC.Iris.P_pcell a_rc .int cid_f γ_sh_f) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
        (LLBC.Iris.P_pcell (a_rc.shift 1) τ cid_v γ_sh_v) -∗
      _root_.Iris.CancelableInvariant.cinv ((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid) γ_rc
        (P_refcell3 τ I_T γt rcid γ_rd γ_pk γ_sh_f γ_rc cid_f cid_v) -∗
      _root_.Iris.CancelableInvariant.own γ_sh_f q.half -∗
      _root_.Iris.CancelableInvariant.own γ_sh_v q.half -∗
      _root_.Iris.CancelableInvariant.own γ_rc q.half -∗
      refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_orig, -1) -∗
      refCellPark γ_pk (1 : _root_.Iris.Qp).half q.half -∗
      (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) -∗
      (γ_rd ↪◯MAP[rmid]{.own (1 : _root_.Iris.Qp).half} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) -∗
      ((a_rc.shift 1) ↦slice{.own 1} vs_v) -∗
      I_T.own γt v_v vs_v -∗
      LLBC.Iris.pcellFrag cid_v none -∗
      LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q.half -∗
      WP (PL.Iris.Expr.atomicStore (.val (.val [.ptr a_rc])) (.val (.val [.lit (.int 0)]))) @ st; E
        [{ fun rv => iprop(⌜rv = .unit⌝ ∗
            refCell3Model rcid (1 : _root_.Iris.Qp).half (hv_cur, 0) ∗
            _root_.Iris.CancelableInvariant.own γ_sh_f q ∗
            _root_.Iris.CancelableInvariant.own γ_sh_v q ∗
            _root_.Iris.CancelableInvariant.own γ_rc q) }] := by
  letI := I_T.timeless_own
  haveI : ∀ γt c v, BI.Timeless (PROP := IProp GF) (cellInnerPerm I_T γt c v) := fun γt c v => by
    unfold cellInnerPerm; infer_instance
  iintro #Hcf #Hcv #Hrc Hof Hov Horc Hm_in Hpk_in Hrd_frag1 Hrd_frag2 Hsl_v HI_v Hfv_none Hpk_v
  ihave Hrd_frag :
      (γ_rd ↪◯MAP[rmid]{.own 1} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) $$ [Hrd_frag1 Hrd_frag2]
  · have hfrac_eq :
        (γ_rd ↪◯MAP[rmid]{.own 1} ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0)) : IProp GF) =
        (γ_rd ↪◯MAP[rmid]{.own ((1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half)}
          ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))) := by
      rw [_root_.Iris.Qp.half_add_half]
    rw [hfrac_eq]
    iapply (_root_.Iris.ghost_map_elem_fractional (H := GhostKit.NatMapF) γ_rd rmid
        ((1 : _root_.Iris.Qp), LLBC.Val.lit (.int 0))).fractional
        (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half |>.mpr
    isplitl [Hrd_frag1]
    · iexact Hrd_frag1
    · iexact Hrd_frag2
  iapply (_root_.Iris.twp.atomic (s := st) (E₁ := E)
      (E₂ := (E \ ↑((LLBC.Iris.libSyncN .@ (0 : Nat)) .@ rcid)) \ ↑(LLBC.Iris.pcellN .@ cid_f)))
  have hsub_rc := CoPset.subseteq_trans (libSyncN_tag_sub_syncN 0 rcid) hsub
  imod _root_.Iris.CancelableInvariant.acc hsub_rc $$ Hrc Horc with ⟨HP_rc, Horc_acc, Hclose_rc⟩
  iunfold P_refcell3 at HP_rc
  icases HP_rc with (HP_unb | HP_mut | HP_leak)
  · icases HP_unb with >⟨%_, %_, %_, -, -, -, Hm_bad, -⟩
    icases refCell3Model_agree $$ Hm_in Hm_bad with %heq_bad
    exfalso; injection heq_bad with _ hflag_bad; cases hflag_bad
  · icases HP_mut with >⟨%hv_m, %rmid_m, %q_m, Hff, Hm_rc, Hrd_map, Hpk_m, Hof_m, Horc_m⟩
    icases refCell3Model_agree $$ Hm_in Hm_rc with %heq_m
    injection heq_m with hhv_eq _
    subst hhv_eq
    icases (_root_.Iris.ghost_map_lookup (H := GhostKit.NatMapF)) $$ Hrd_map Hrd_frag with %hlk
    have hrm_eq : rmid_m = rmid := Classical.byContradiction fun hne => by
      have hnone : _root_.Iris.Std.PartialMap.get? (M := GhostKit.NatMapF) (singletonRdMap rmid_m) rmid = none := by
        dsimp only [singletonRdMap, GhostKit.singletonMap]
        rw [_root_.Iris.Std.LawfulPartialMap.get?_insert_ne (M := GhostKit.NatMapF) hne,
          show (_root_.Iris.Std.PartialMap.empty : GhostKit.NatMapF (_root_.Iris.Qp × LLBC.Val)) = ∅ from rfl]
        exact _root_.Iris.Std.LawfulPartialMap.get?_empty (M := GhostKit.NatMapF) rmid
      rw [hnone] at hlk
      cases hlk
    subst hrm_eq
    icases refCellPark_agree $$ Hpk_m Hpk_in with ⟨⟨_, %hq_eq⟩, Hpk_m, Hpk_in⟩
    subst hq_eq
    ihave Hpk_1 : refCellPark γ_pk 1 q.half $$ [Hpk_m Hpk_in]
    · have hpk_eq :
          refCellPark (GF := GF) γ_pk 1 q.half =
          refCellPark γ_pk ((1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half) q.half := by
        rw [_root_.Iris.Qp.half_add_half]
      rw [hpk_eq]
      iapply refCellPark_combine
      iframe Hpk_m Hpk_in
    have hsub_f := pcellN_cid_sub_diff_libSyncN cid_f 0 rcid hsub
    imod _root_.Iris.CancelableInvariant.acc hsub_f $$ Hcf Hof with ⟨HP_f, Hof_acc, Hclose_f⟩
    iunfold LLBC.Iris.P_pcell at HP_f
    icases HP_f with (>⟨%vs_f, %q_f, %hlen_f, Ha_f, Haf, Hpk_f⟩ | >⟨%q_f, Haf_none, -, -⟩)
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf Hff with %heq_f
      injection heq_f with heq_f'
      subst heq_f'
      irevert Ha_f
      rw [(PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int (-1)))).to_eq]
      iintro Ha_f
      imod (LLBC.Iris.pcellAuth_frag_update [PL.Cell.lit (PL.Lit.int 0)]) $$ Haf Hff with ⟨Haf', Hff'⟩
      imod (refCell3Model_update (_root_.Iris.Qp.half_add_half 1) (hv_cur, 0)) $$ Hm_in Hm_rc with ⟨Hm_in', Hm_rc'⟩
      imod (_root_.Iris.ghost_map_delete (H := GhostKit.NatMapF)) $$ Hrd_map Hrd_frag with Hrd_map'
      irevert Hrd_map'; rw [singletonRdMap_delete]; iintro Hrd_map'
      imodintro
      iapply (PL.Iris.twp_atomic_store (addr := a_rc) (old_c := .lit (.int (-1))) (c := .lit (.int 0))) $$ Ha_f
      iintro Ha_f'
      irevert Ha_f'
      rw [← (PL.Iris.pointsToSlice_singleton a_rc (.own 1) (PL.Cell.lit (PL.Lit.int 0))).to_eq]
      iintro Ha_f'
      imod Hclose_f $$ [Ha_f' Haf' Hpk_f] with -
      · unfold LLBC.Iris.P_pcell
        ileft
        iexists [PL.Cell.lit (PL.Lit.int 0)], q_f
        isplitl []; · ipureintro; rfl
        iframe Ha_f' Haf' Hpk_f
      imod (LLBC.Iris.pcell_checkin (pcellN_cid_sub_diff_libSyncN cid_v 0 rcid hsub))
        $$ Hcv [] Hsl_v Hfv_none Hpk_v Hov with ⟨Hfv_some, Hov_full⟩
      · ipureintro; exact hlen_v
      imod Hclose_rc $$ [Hff' Hfv_some HI_v Hm_rc' Hrd_map' Hpk_1] with -
      · unfold P_refcell3
        ileft
        iexists v_v, hv_cur, q.half
        isplitl []; · ipureintro; exact hplain_v
        iframe Hff' Hm_rc' Hrd_map' Hpk_1
        unfold cellInnerPerm
        iexists vs_v; iframe Hfv_some HI_v
      ihave Hof_full : _root_.Iris.CancelableInvariant.own γ_sh_f q $$ [Hof_acc Hof_m]
      · have hqf :
            _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q =
            _root_.Iris.CancelableInvariant.own γ_sh_f (q.half + q.half) := by
          rw [_root_.Iris.Qp.half_add_half]
        rw [hqf]
        iapply (_root_.Iris.Fractional.fractional
          (Φ := fun p => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f p) q.half q.half).mpr
        iframe Hof_acc Hof_m
      ihave Horc_full : _root_.Iris.CancelableInvariant.own γ_rc q $$ [Horc_acc Horc_m]
      · have hqrc :
            _root_.Iris.CancelableInvariant.own (GF := GF) γ_rc q =
            _root_.Iris.CancelableInvariant.own γ_rc (q.half + q.half) := by
          rw [_root_.Iris.Qp.half_add_half]
        rw [hqrc]
        iapply (_root_.Iris.Fractional.fractional
          (Φ := fun p => _root_.Iris.CancelableInvariant.own (GF := GF) γ_rc p) q.half q.half).mpr
        iframe Horc_acc Horc_m
      imodintro
      isplitl []; · ipureintro; rfl
      iframe Hm_in' Hof_full Hov_full Horc_full
    · icases LLBC.Iris.pcellAuth_frag_agree $$ Haf_none Hff with %habs
      cases habs
  · icases HP_leak with >⟨%_, %_, %_, %_, -, -, -, -, -, -, Hpk_leak⟩
    icases refCellPark_one_l $$ Hpk_leak Hpk_in with %habs
    cases habs

theorem refmutDrop_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF] [RefMutGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hadt : HasRefMutAdtEnv (hlc := hlc) (GF := GF) lp.adtEnv)
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    (ht_nr : llbcTyHasNoRegions τ = Bool.true := by rfl)
    {name : String} (hfind_sem : lp.fnEnv name = some (refmutDropExternOf τ hnb name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefMutMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refmutDropExternOf τ hnb name) := by
  intro _ hm
  refine externFnBodySound_of_fnLean (ef := refmutDropExternOf τ hnb name)
    (fLean := refmutDropFnOf τ hnb name) hfind_sem rfl ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' := hasRefMutMagicSpecs_of_gs_eq (hlc := hlc) (GF := GF) rfl hm
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [refmutDropExternOf, ExternFun.ofFnLean, refmutDropSigOf, LLBC.FunSig.toSymbolicStub] using h
  obtain ⟨vs_in, hvs_in⟩ := UnsafeAutomation.list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_rm, hv_rm⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by
    simpa [refmutDropExternOf, ExternFun.ofFnLean, refmutDropSigOf,
      LLBC.FunSig.toSymbolicStub] using hl_llbc)
  have hm_any := fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have h_tys : (refmutDropExternOf τ hnb name).sig.toSymbolicStub.params.map Prod.snd =
      [.adt (refMutSpec 0 τ)] := by
    simp [refmutDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, refMutSpec]
  let x : Nat × Nat := cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_tuple_pair (congrArg LLBCSharp.EraseTuple h_tys) args
  have hhvs_eq : i.arg_hvs = [.adt "RefMut" (.prod (.nat x.1) (.nat x.2))] := by
    rw [hargs_eq, hargs_cast]
    have hx : ∀ (ts : List LLBCSharp.Ty) (hts : ts = [.adt (refMutSpec 0 τ)]) (x' : Nat × Nat),
        LLBCSharp.toDataTuple ts (cast (congrArg LLBCSharp.EraseTuple hts).symm x') =
          [.adt "RefMut" (.prod (.nat x'.1) (.nat x'.2))] := by
      intro ts hts x'; subst hts; rfl
    exact hx _ h_tys x
  rw [hv_rm, hhvs_eq] at htm hshr
  simp only [refmutDropExternOf, ExternFun.ofFnLean, refmutDropSigOf, LLBC.FunSig.toSymbolicStub,
    toSymbolicTy, List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    obtain ⟨ρ', ownAux_rm, vs_rm', hv_rm_eq, _⟩ := tyMatches_adt_refMut_inv ht_nr htm₀
    subst hv_rm_eq
    simp only [LLBCSharp.IrisWP.llbcShrLeaves] at hshr
    have hshr_nil : i.shrArgs = [] := LLBCSharp.IrisWP.ShrTokMatch.nil_iff.mp hshr
    let v_rm_in : LLBC.Val :=
      .adt (refMutSpec ρ' τ) (.prod (.nat x.1) (.nat x.2)) ownAux_rm vs_rm'
    letI := (LLBC.Iris.evalTySem (GF := GF) lp.adtEnv τ).timeless_own
    dsimp only [refmutDropExternOf, ExternFun.ofFnLean] at args ⊢
    iintro #Hprog #Hall Hargs _ Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    iclear Hprog Hall
    rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
    obtain ⟨b_rm, rfl⟩ := UnsafeAutomation.list_exists_1_of_len_eq (by simpa [hvs_in] using hlen_pb)
    rcases localBlocks' with _ | _ <;> simp [refmutDropPLDeclOf] at hlen_lb
    have h_rm : calleeEnv "rm" = some b_rm := by simpa [refmutDropPLDeclOf] using henv "rm"
    have h_ret : calleeEnv "ret" = some retBlock := by simpa [refmutDropPLDeclOf] using henv "ret"
    irevert Hargs
    rw [hvs_in, hv_rm]
    dsimp only [List.zip, List.zipWith]
    iintro Hargs
    ihave ⟨_, Hown_rm⟩ : ⌜v_rm_in.isLLBC = Bool.true⌝ ∗
        LLBC.Iris.ownVal (GF := GF) γt v_rm_in vs_in $$ [Hargs]
    · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun (_ : Nat) (p : PL.PLVal × LLBC.Val) =>
        iprop(⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1))
        (x := (vs_in, v_rm_in))).mp
      dsimp only [v_rm_in]
      iexact Hargs
    have hadt_rm :
        LLBC.Iris.ownVal (GF := GF) γt v_rm_in vs_in ⊢
          ⌜vs_in = vs_rm'⌝ ∗
          refMutAdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt
            (.prod (.nat x.1) (.nat x.2)) ownAux_rm vs_rm' := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      erw [hadt.2 ρ' τ]
      dsimp only [refMutSemAdtEntry]
      iintro ⟨⟨%hvs, _⟩, ⟨_, Hadt⟩⟩
      isplitl []; · ipureintro; exact hvs
      · iexact Hadt
    icases hadt_rm $$ Hown_rm with ⟨%hvs_eq, Hadt⟩
    subst hvs_eq
    irevert Hadt
    unfold refMutAdtOwn
    iintro ⟨%rcid, %rmid, %a_rc, %cid_f, %cid_v, %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_rc,
      %γt_orig, %q_rc, %v_v, %hv_orig, %hv_cur, %vs_v,
      ⟨%hmv, %haux, %hvs_rm, %hγ, %hplain_v, %hlen_v⟩,
      #Hreg, #HrdReg, Hsl_v, HI_v, Hm_rc, Hrm_mod, Hrd_frag, Hfv_none, Hpk_rc, Hpk_v,
      Ho_f, Ho_v, Ho_rc⟩
    injection hmv with hm1 hm2
    injection hm1 with hrcid_eq; injection hm2 with hrmid_eq
    subst hrcid_eq hrmid_eq haux hvs_rm hγ
    irevert Hblocks
    dsimp only [refmutDropPLDeclOf, List.map, List.zip, List.zipWith]
    rw [List.append_nil, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iintro ⟨Hbrm_sz, Hbrm_sl, _⟩
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    have h_tys_sig : (refmutDropSigOf τ name).toSymbolicStub.params.map Prod.snd =
        [.adt (refMutSpec 0 τ)] := h_tys
    have hargs_cast_sig : args = cast (congrArg LLBCSharp.EraseTuple h_tys_sig).symm x := hargs_cast
    have hwp_rw : refmutDropFnOf τ hnb name args =
        refmutDropFnOf τ hnb name (cast (by simp [refmutDropSigOf, LLBC.FunSig.toSymbolicStub,
          toSymbolicTy, refMutSpec, LLBC.AdtSpec.model, LLBCSharp.EraseTuple,
          LLBCSharp.eraseTy]) x) := by
      rw [hargs_cast_sig]; rfl
    rw [hwp_rw]
    erw [cast_eq]
    dsimp only [refmutDropFnOf]
    have hret_eq : Unit = LLBCSharp.EraseReturn (E := SpecE) (refmutDropSigOf τ name).toSymbolicStub := by
      simp [LLBCSharp.EraseReturn, refmutDropSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.hasNonStaticMutBorrows,
        LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, refMutSpec, hm_any,
        LLBCSharp.eraseTy]
    erw [wpWithFail_cast_ret _ hret_eq]
    dsimp only [refmutDropCore]
    rw [wpWithFail_bind_eq]
    iintro Hwp
    imod (wpWithFail_refmut_unpack hm'
        "drop" [.adt "RefMut" (.prod (.nat x.1) (.nat x.2))]
        (.data (eraseTyData (toSymbolicTy τ))) (some (1, .bot τ)) _
        { Idx := LLBCSharp.DataVal,
          Pre := fun hv => iprop(refMutModel x.2 (1 : _root_.Iris.Qp).half hv ∗
            refMutGuardCinvTok τ γt x.1 x.2),
          Post := fun hv r => iprop(⌜LLBC.toDataValD (eraseTyData (toSymbolicTy τ)) r = hv⌝) }
        (by simp [refMutMagicSpec]; funext _; rfl))
        $$ Hwp with ⟨%hv_spec, ⟨Hrm_cli, Htok⟩, Hpost_drop⟩
    icases refMutModel_agree $$ Hrm_mod Hrm_cli with %heq_hv
    subst heq_hv
    icases unpack_refMutGuardCinvTok $$ Htok with
      ⟨%a_rc', %cid_f', %cid_v', %γ_rd', %γ_pk', %γ_sh_f', %γ_sh_v', %γ_rc', %q_rc',
        #Hreg', #HrdReg', Hrd_frag2, #Hcf, #Hcv, #Hrc⟩
    icases refMutReg_agree_unpack $$ Hreg Hreg' with %heq_reg
    simp only [Prod.mk.injEq] at heq_reg
    rcases heq_reg with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl⟩
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_v hv_cur := by
      apply OwnPlainValTy.to_llbc.mpr; simpa [UnsafeAutomation.toLLBCTy_toSymbolicTy] using hplain_v
    obtain ⟨z_cur, hz_cur⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost_drop $$ %z_cur []
    · ipureintro; exact hz_cur
    imod Hpost_drop with Hwp_exit
    irevert Hwp_exit
    rw [toDataVal_dataToEraseTy, hz_cur]
    iintro Hwp_exit
    imod (wpWithFail_refcell3_unpack hm'
        "mut_exit" [.adt "RefCell" (.nat x.1), hv_cur]
        (.data .unit) (some (1, .bot τ)) _
        { Idx := Unit,
          Pre := fun _ => iprop(⌜LLBCSharp.DataValHasTy hv_cur (eraseTyData (toSymbolicTy τ))⌝),
          Post := fun _ _ => iprop(refCell3Model x.1 (1 : _root_.Iris.Qp).half (hv_cur, 0)) }
        (by simp [refCell3MagicSpec]))
        $$ Hwp_exit with ⟨%_, _, Hpost_exit⟩
    imodintro
    iapply LLBC.Iris.lwp_of_wp
    iapply _root_.Iris.wp_fupd
    dsimp only [refmutDropExternOf, ExternFun.ofFnLean, refmutDropPLDeclOf]
    irevert Hret_sl; dsimp only [List.replicate]; iintro Hret_sl
    rw [List.append_nil]
    iapply (wp_refmut_drop_pl_body h_rm h_ret) $$ Hret_sz Hret_sl [Hbrm_sz Hbrm_sl]
      [Hcf Hcv Hrc Ho_f Ho_v Ho_rc Hm_rc Hpk_rc Hrd_frag Hrd_frag2 Hsl_v HI_v Hfv_none Hpk_v]
    · rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
      iframe Hbrm_sz Hbrm_sl
    · iapply (refcell3_flag_clear_step hsub τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt
        x.1 x.2 γ_rd γ_pk γ_sh_f γ_sh_v γ_rc a_rc cid_f cid_v q_rc
        hv_orig hv_cur v_v vs_v hplain_v hlen_v)
        $$ Hcf Hcv Hrc Ho_f Ho_v Ho_rc Hm_rc Hpk_rc Hrd_frag Hrd_frag2 Hsl_v HI_v Hfv_none Hpk_v
    iintro !> ⟨Hm_out, Hof_full, Hov_full, Horc_full⟩
    ispecialize Hpost_exit $$ %() Hm_out
    imod Hpost_exit with HΨ
    dsimp only [refmutDropExternOf, ExternFun.ofFnLean] at hi_fd
    have hno_mut_sig : i.fd.hasMutSignature = Bool.false := by
      simp [hi_fd, refmutDropSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
        LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, refMutSpec, hm_any]
    have hproj_sig : i.fd.hasProjSig = Bool.true := by
      rw [hi_fd]
      simp [refmutDropSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
        LLBCSharp.Ty.hasProjTy, toSymbolicTy, refMutSpec]
      left; intro h; cases h
    have htm_ret : TyMatchesLLBC i.fd.retTy (.lit .unit) (.lit .unit) := by
      rw [hi_fd]; exact .plain (by rfl) .unit
    have hgb_τ0 : LLBCSharp.giveBackDataTyLLBC? [0] τ = none :=
      (giveBackDataTyList?_none_of_noBorrows [0]).2.2 τ
        (by rwa [← LLBCSharp.toSymbolicTy_hasBorrows])
    unfold LLBCSharp.IrisWP.funSpecPost
    simp only [hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut_sig, hproj_sig,
      Bool.false_eq_true, ↓reduceIte]
    iexists (.lit .unit), (.lit .unit), [], []
    isplitl []
    · ipureintro
      refine ⟨by simp [hi_fd, refmutDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.sizeof],
        rfl, rfl, by simp [hi_fd, refmutDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.sizeof, LLBC.Val.sizeof],
        htm_ret, rfl, ?_⟩
      simp [hi_fd, refmutDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.IrisWP.llbcShrLeaves]
    isplitl []; · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr; ipureintro; trivial
    isplitl []; · dsimp only [List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
    isplitl [HΨ]
    · have hno_mut_stub : (refmutDropSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
        simpa [hi_fd] using hno_mut_sig
      have hcast_eq : cast (by rw [← hret_eq]) () =
          cast (show LLBCSharp.EraseReturn SpecE (refmutDropSigOf τ name).toSymbolicStub =
            LLBCSharp.eraseTy (refmutDropSigOf τ name).toSymbolicStub.retTy from by
              simp only [LLBCSharp.EraseReturn,
                hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut_stub, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]).symm
            (() : LLBCSharp.eraseTy (refmutDropSigOf τ name).toSymbolicStub.retTy) :=
        eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)
      have hwrap : LLBCSharp.wrapReturnData (refmutDropSigOf τ name).toSymbolicStub
          (cast (by rw [← hret_eq]) ()) = (.lit .unit, []) :=
        (congrArg (LLBCSharp.wrapReturnData (refmutDropSigOf τ name).toSymbolicStub) hcast_eq).trans
          ((wrapReturnData_eq_of_noMut (E := SpecE) _ hno_mut_stub _).trans rfl)
      irevert HΨ; erw [hwrap]; iintro $
    · imodintro
      rw [hi_fd]
      have hreg0 : (refmutDropSigOf τ name).toSymbolicStub.regions = [0] := rfl
      have hmut_in_0 : LLBCSharp.IrisWP.llbcMutProjSlotsAt 0
          (LLBCSharp.Ty.adt (refMutSpec 0 τ)) v_rm_in = [] := by
        simp [LLBCSharp.IrisWP.llbcMutProjSlotsAt, LLBCSharp.giveBackDataTy?,
          LLBCSharp.combineAdtBackTys, LLBCSharp.giveBackDataTyList?, hgb_τ0,
          LLBCSharp.combinePairBackTy, refMutSpec]
      have hshr_in_0 : LLBCSharp.IrisWP.adtShrSlotsAt 0
          (LLBCSharp.Ty.adt (refMutSpec 0 τ)) v_rm_in =
          [(LLBCSharp.Ty.adt (refMutSpec 0 τ), v_rm_in)] := by
        simp [LLBCSharp.IrisWP.adtShrSlotsAt, refMutSpec, LLBC.AdtSpec.hasBorrows,
          LLBC.AdtSpec.containsRegion]
      rw [hreg0, hv_rm, hshr_nil]
      dsimp only [refmutDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBC.FunSig.emitBack,
        LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.llbcBorrowsOutListAt,
        LLBCSharp.IrisWP.llbcBorrowsOutAt, LLBCSharp.IrisWP.shrTokAt,
        List.flatMap, List.zip, List.zipWith, List.map, List.filter]
      iapply BI.BigSepL.bigSepL_singleton.mpr
      dsimp only
      rw [hmut_in_0, hshr_in_0]
      dsimp only [LLBCSharp.IrisWP.llbcMutProjSlotsAt, LLBCSharp.IrisWP.adtShrSlotsAt,
        List.flatten, List.append, List.nil_append, List.append_nil, List.map, Bool.not_false]
      have hadt_idxs : LLBCSharp.IrisWP.adtShrBackIdxs [0] (refMutSpec 0 τ) = [0] := by
        dsimp only [LLBCSharp.IrisWP.adtShrBackIdxs, refMutSpec]; rfl
      have hproj_emit :
          (iprop(refMutReg x.2 (x.1, a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q_rc) ∗
            _root_.Iris.CancelableInvariant.own γ_sh_f q_rc ∗
            _root_.Iris.CancelableInvariant.own γ_sh_v q_rc ∗
            _root_.Iris.CancelableInvariant.own γ_rc q_rc) : IProp GF) ⊢
            LLBCSharp.IrisWP.concreteProjShr γt 0 [(LLBCSharp.Ty.adt (refMutSpec 0 τ), v_rm_in)] := by
        iintro ⟨#Hreg0, Hof0, Hov0, Horc0⟩
        unfold LLBCSharp.IrisWP.concreteProjShr
        unfold LLBCSharp.IrisWP.ProjResShr
        rw [LLBCSharp.IrisWP.ProjResShrCore_adt]
        rw [hadt_idxs]
        dsimp only [List.isEmpty, v_rm_in]
        simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        isplitl [Hof0 Hov0 Horc0]
        · isplitl []; · ipureintro; exact ⟨rfl, .cons (LLBC.Ty.EqUpToRegions.refl _) .nil⟩
          unfold LLBCSharp.IrisWP.adtProjListShr
          rw [hadt_idxs]
          iapply (BI.BigSepL.bigSepL_singleton (Φ := fun _ idx =>
            (LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).adtProj idx γt
              ((LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (GF := GF)) (refMutSpec ρ' τ)).projKeyOf
                ((ModelVal.nat x.1).prod (ModelVal.nat x.2)) .unit)
              (.lit .unit))).mpr
          erw [hadt.2 ρ' τ]
          dsimp only [refMutSemAdtEntry]
          rw [refMutAdtProj_zero]
          isplitl []; · ipureintro; rfl
          ileft
          iexists a_rc, cid_f, cid_v, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_rc, γt, q_rc
          isplitl []; · ipureintro; rfl
          iframe Hreg0 Hof0 Hov0 Horc0
        · unfold LLBCSharp.IrisWP.concreteProjShr; ipureintro; trivial
      unfold LLBCSharp.IrisWP.ConcreteAbsInterpProjG
      isplit
      · iintro _ ⟨Hbag, _⟩
        imodintro
        isplitl [Hbag]; · iexact Hbag
        · iapply hproj_emit; iframe Hreg Hof_full Hov_full Horc_full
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
        iframe HΨ_u
        isplitl []; · unfold LLBCSharp.IrisWP.concreteAbsMutOutputs
                      dsimp only [List.length, List.take]; ipureintro; trivial
        isplitl []; · unfold LLBCSharp.IrisWP.concreteProjMut
                      dsimp only [List.length, List.drop]; ipureintro; trivial
        isplitl []; · unfold LLBCSharp.IrisWP.rawShrTokBag; ipureintro; trivial
        · iapply hproj_emit; iframe Hreg Hof_full Hov_full Horc_full

end BodySoundness

end LeanDev.LLBC.RefMutLib
