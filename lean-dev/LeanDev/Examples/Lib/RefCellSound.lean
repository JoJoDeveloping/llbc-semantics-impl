import LeanDev.Examples.Lib.RefCellSpecs

/-!
# `RefCell<T>` Parametric Soundness (`Examples/Lib/RefCellSound.lean`)

Parametric `WellFormed` and `ExternFnBodySound` proofs for `RefCell<T>` built on
`LeanDev.Examples.Lib.RefCellSpecs`:
- `refcellNew_wellFormed`, `refcellNew_externFnBodySound`
- `refcellIntoInner_wellFormed`, `refcellIntoInner_externFnBodySound`
- `refcellWithBorrow_wellFormed`, `refcellWithBorrow_externFnBodySound` (with nested re-entrant
  `with_borrow` support)
- `refcellWithBorrowMut_wellFormed`, `refcellWithBorrowMut_externFnBodySound`
-/

namespace LeanDev.LLBC.RefCellLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib hiding toLLBCTy_toSymbolicTy
open LeanDev.Examples.Lib.GhostKit (NatMapF)
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Soundness (`WellFormed` & Parametric `ExternFnBodySound`) for `RefCell<T>` -/

section RefCellSoundness

theorem refcellNew_wellFormed (τ : LLBC.Ty) (name : String := "refcell_new") :
    (refcellNewExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, ?_, ?_⟩, ?_⟩
  · simp [refcellNewExternOf, ExternFun.ofFnLean, refcellNewPLDeclOf, refcellNewSigOf,
      LLBC.Ty.sizeof, refCellSpec_sizeof]
  · dsimp only [refcellNewExternOf, ExternFun.ofFnLean, refcellNewPLDeclOf]; decide
  · dsimp only [refcellNewExternOf, ExternFun.ofFnLean, refcellNewSigOf]; decide

theorem refcellIntoInner_wellFormed (τ : LLBC.Ty) (name : String := "refcell_into_inner") :
    (refcellIntoInnerExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [refcellIntoInnerExternOf, ExternFun.ofFnLean, refcellIntoInnerPLDeclOf]; decide
  · dsimp only [refcellIntoInnerExternOf, ExternFun.ofFnLean, refcellIntoInnerSigOf]; decide

theorem refcellWithBorrow_wellFormed (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name cbName : String)
    (hrs : (0 :: rs_env).Nodup)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false := by decide) :
    (refcellWithBorrowExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName hnb_τ).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [refcellWithBorrowExternOf, ExternFun.ofFnLean, refcellWithBorrowPLDeclOf]; decide
  · exact hrs

theorem refcellWithBorrowMut_wellFormed (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (cbSem : LLBCSharp.FnSem SpecE) (name cbName : String)
    (hrs : (0 :: rs_env).Nodup)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false := by decide) :
    (refcellWithBorrowMutExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName hnb_τ).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [refcellWithBorrowMutExternOf, ExternFun.ofFnLean, refcellWithBorrowMutPLDeclOf]; decide
  · exact hrs

private theorem hasRefcellMagicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    {inst1 inst2 : LLBC.Iris.LLBCGS hlc GF} [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (h1 : inst1 = inst2)
    (hm : @HasRefcellMagicSpecs hlc GF inst1 _ _ MSpecs) :
    @HasRefcellMagicSpecs hlc GF inst2 _ _ MSpecs := by
  subst h1; exact hm

private theorem wpWith_refcell_unpack {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : HasRefcellMagicSpecs MSpecs)
    (c : SpecCall) (hdom : c.domain = "refcell")
    {E : CoPset} {Φ_fail : FailPost GF} (Ψ : c.ret.TypeOf → IProp GF)
    (s : HoareMagicSpec GF SpecE c)
    (hs : refcellMagicSpec (hlc := hlc) (GF := GF) γt c = some s) :
    wpWithFail (MSpecs γt) E Φ_fail (ITree.trigger (E₁ := SpecE) (E₂ := BaseE ⊕ₑ SpecE) c) Ψ ⊢
      |={E}=> ∃ idx : s.Idx, s.Pre idx ∗
        (∀ res : c.ret.TypeOf, s.Post idx res ={E}=∗ Ψ res) := by
  rw [wpWithFail_trigger_inr (E := SpecE)]
  iintro Hwp
  imod (hm γt c E Ψ hdom) $$ Hwp with Hrc
  have hrun : (refcellMagicSpecs (hlc := hlc) (GF := GF) γt).run c E Ψ =
      iprop(|={E}=> ∃ idx : s.Idx, s.Pre idx ∗ (∀ res : c.ret.TypeOf, s.Post idx res ={E}=∗ Ψ res)) := by
    dsimp only [refcellMagicSpecs, MagicSpecs.ofHoare]
    rw [hs]
  irevert Hrc; rw [hrun]; iintro Hres; iexact Hres

private theorem tyMatchesLLBC_of_hasBorrows_false_rc {σ : LLBCSharp.Ty}
    (hnb : σ.hasBorrows = Bool.false) {v : LLBC.Val} {dv : DataVal}
    (h : TyMatchesLLBC σ v dv) : OwnPlainValTy σ v dv :=
  LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb h

private theorem wrapReturnData_eq_of_noMut (fd : LLBCSharp.FunDecl)
    (hnomut : fd.hasNonStaticMutSignature = Bool.false)
    {A : Type} (hret : A = LLBCSharp.EraseReturn SpecE fd) (x : A)
    {y : eraseTy fd.retTy}
    (hy : cast (by rw [LLBCSharp.EraseReturn, hnomut] at hret; exact hret) x = y) :
    LLBCSharp.wrapReturnData fd (cast hret x) = (toDataVal fd.retTy y, []) := by
  subst hy
  dsimp only [LLBCSharp.wrapReturnData]
  split
  · next h => simp [hnomut] at h
  · simp [cast_cast]

private theorem wpWithFail_congr {hlc : HasLC} {GF : BundledGFunctors}
    {instInv1 instInv2 : _root_.Iris.InvGS_gen hlc GF} {Eff : Effect}
    {MSpec1 : @MagicSpecs hlc GF instInv1 Eff}
    {MSpec2 : @MagicSpecs hlc GF instInv2 Eff}
    {E1 E2 : CoPset} {Φ1 Φ2 : FailPost GF}
    {A : Type} {m1 m2 : ITree (BaseE ⊕ₑ Eff) A} {Ψ1 Ψ2 : A → IProp GF} :
    ⊢@{IProp GF} @wpWithFail hlc GF instInv1 Eff A MSpec1 E1 Φ1 m1 Ψ1 -∗
      ⌜instInv1 = instInv2 ∧ HEq MSpec1 MSpec2 ∧ E1 = E2 ∧ Φ1 = Φ2 ∧ m1 = m2 ∧ Ψ1 = Ψ2⌝ -∗
      @wpWithFail hlc GF instInv2 Eff A MSpec2 E2 Φ2 m2 Ψ2 := by
  iintro H ⟨%hinv, %hms, %hE, %hΦ, %hm, %hΨ⟩
  subst hinv
  cases hms
  subst hE hΦ hm hΨ
  iexact H

private theorem fnLeanFailPost_onAbort {GF : BundledGFunctors} {Eff : Effect}
    (ef : ExternFun Eff) (Φ_fail : FailPost GF) (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    (ef.fnLeanFailPost Φ_fail Ψ).onAbort = Φ_fail.onAbort := by
  unfold ExternFun.fnLeanFailPost
  by_cases h : ef.sig.toSymbolicStub.hasNonStaticMutSignature = Bool.true <;> simp [h]

/-! #### 1. `refcell_new` Soundness -/

open PL.Iris in
private theorem wp_refcell_new_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {b_x retBlock : PL.BlockId}
    {sz : Nat} {vs_x : PL.PLVal} {Φ : RtVal → IProp GF}
    (hsz_pos : 1 ≤ sz) (hlen : vs_x.length = sz)
    (hx : calleeEnv "x" = some b_x) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz (1 + sz)) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate (1 + sz) .bot)) -∗
      ownBlocks [(b_x, vs_x)] -∗
      ▷ Φ (.val ([.lit (.int 0)] ++ vs_x)) -∗
      WP (Expr.callWrap [b_x] retBlock (1 + sz)
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.proj (.var "ret") 0) (.op (.lit (.int 0))))
              (.seq (.assign (.proj (.var "ret") 1) (.op (.copy (.var "x") sz))) .ret))))
        @ st ; E {{ Φ }} := by
  have hne_x : vs_x ≠ [] := by intro h; subst h; simp at hlen; omega
  have hne_bot_v : List.replicate sz PL.Cell.bot ≠ [] := by
    intro h; have : (List.replicate sz PL.Cell.bot).length = 0 := by rw [h]; rfl
    simp at this; omega
  have hlen_bot_v : vs_x.length = (List.replicate sz PL.Cell.bot).length := by simp [hlen]
  have hrep_eq : List.replicate (1 + sz) PL.Cell.bot = [.bot] ++ List.replicate sz .bot := by
    rw [Nat.add_comm]; simp [List.replicate_succ]
  have hlen_ret : ([PL.Cell.lit (.int 0)] ++ vs_x).length = 1 + sz := by simp [hlen]; omega
  unfold ownBlocks
  iintro Hret_sz Hret_sl ⟨Hbx_sz, Hbx_sl, _⟩ HΦ
  rw [hrep_eq]
  icases (pointsToSlice_append ⟨retBlock, 0⟩ (.own 1) [.bot] (List.replicate sz .bot)).mp
    $$ Hret_sl with ⟨Hret0, Hret1⟩
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hx, hret]
  dsimp only
  pl_step
  pl_step
  pl_step
  pl_step
  try rw [show (⟨retBlock, 0⟩ : PL.Addr).shift 0 = ⟨retBlock, 0⟩ from rfl]
  pl_step
  pl_step
  pl_step
  pl_step
  pl_step
  pl_step
  try rw [show (⟨retBlock, 0⟩ : PL.Addr).shift 1 = (⟨retBlock, 0⟩ : PL.Addr).shift [PL.Cell.bot].length from rfl]
  iapply (twp_store hne_bot_v hlen_bot_v) $$ Hret1
  iintro Hret1
  dsimp only [RtVal.unit]
  pl_step
  ihave Hret_sl' : (⟨retBlock, 0⟩ ↦slice ([.lit (.int 0)] ++ vs_x)) $$ [Hret0 Hret1]
  · rw [(pointsToSlice_append ⟨retBlock, 0⟩ (.own 1) [.lit (.int 0)] vs_x).to_eq]
    isplitl [Hret0]; · iexact Hret0
    · rw [show ({ blockId := retBlock, offset := 0 } : PL.Addr).shift [PL.Cell.lit (.int 0)].length =
        { blockId := retBlock, offset := [PL.Cell.bot].length } from rfl]
      iexact Hret1
  pl_steps
  irevert HΦ
  rw [show [PL.Cell.lit (.int 0)] ++ vs_x = .lit (.int 0) :: vs_x from rfl]
  iintro HΦ
  iexact HΦ

theorem refcellNew_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (refcellNewExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRefcellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refcellNewExternOf τ name) := by
  intro _ hrc_adt hm
  refine externFnBodySound_unary_plain' (ef := refcellNewExternOf τ name)
    (fLean := refcellNewFnOf τ name) hfind_sem rfl rfl hnb rfl ?_
  intro instGS γt E _ i _ hi_fd x vs_in v_arg_llbc _ _ _ _
    hplain_in calleeEnv b_x localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasRefcellMagicSpecs MSpecs := hasRefcellMagicSpecs_of_gs_eq rfl hm
  unpack_callee_frame
  have hplain_llbc : LLBC.OwnPlainValTyLLBC τ v_arg_llbc (toDataVal (toSymbolicTy τ) x) := by
    simpa [toLLBCTy_toSymbolicTy] using (OwnPlainValTy.to_llbc.mp hplain_in)
  iintro #Hprog #Hall Hown_x Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl _
  iclear Hprog Hall
  have hconcr_len :
      LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in ⊢
        ⌜vs_in.length = τ.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_arg_llbc vs_in := by
    unfold LLBC.Iris.ownVal
    iintro ⟨Hconcr, Hno⟩
    icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen
    have hvsz : v_arg_llbc.sizeof = τ.sizeof := by
      have hlen_p := hplain_in.sizeof_eq
      rwa [toSymbolicTy_sizeof_eq] at hlen_p
    isplitl []; · ipureintro; rw [hlen, hvsz]
    · iframe Hconcr Hno
  icases hconcr_len $$ Hown_x with ⟨%hlen_vs, Hown_x⟩
  irevert Hbx_sz; rw [hlen_vs]; iintro Hbx_sz
  iapply LLBC.Iris.fupd_lwp
  imod (LLBC.Iris.pcell_alloc (GF := GF) ([.lit (.int 0)])) with ⟨%cid_f, Haf, Hff, Hpkf⟩
  imod (LLBC.Iris.pcell_alloc (GF := GF) vs_in) with ⟨%cid_v, Hav, Hfv, Hpkv⟩
  let hv_x : DataVal := toDataVal (toSymbolicTy τ) x
  imod (refCellModel_alloc (hv_x, 0)) with ⟨%rcid, Hmauth, Hmfrag⟩
  imod (_root_.Iris.ghost_map_alloc_empty (GF := GF) (K := _root_.Iris.GName) (V := _root_.Iris.Qp × LLBC.Val) (H := NatMapF))
    with ⟨%γ_rd, Hrd⟩
  imod (refCellPark_alloc (GF := GF)) with ⟨%γ_pk, Hpk⟩
  irevert Hwp
  erw [cast_eq]
  dsimp only [refcellNewFnOf]
  have hret_eq : Nat = LLBCSharp.EraseReturn (E := SpecE) (refcellNewSigOf τ name).toSymbolicStub := by
    simp [LLBCSharp.EraseReturn, refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      refCellSpec, eraseTy, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy]
  erw [wpWithFail_cast_ret _ hret_eq]
  dsimp only [refcellNewCore, SpecE.call]
  iintro Hwp
  imod (wpWith_refcell_unpack hm'
      { domain := "refcell", op := "new", args := [hv_x],
        extra := some (1, .bot τ), ret := .data (.adt "RefCell" .nat) } rfl _
      { Idx := DataVal,
        Pre := fun hv => iprop(⌜hv = hv_x ∧ DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝),
        Post := fun hv res => iprop(∃ rcid : _root_.Iris.GName, ⌜res = rcid⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0)) }
      rfl) $$ Hwp with
    ⟨%hv_spec, ⟨%hhv_eq, _⟩, Hpost⟩
  subst hhv_eq
  ispecialize Hpost $$ %rcid [Hmfrag]
  · iexists rcid; isplitl []; · ipureintro; rfl
    · iexact Hmfrag
  imod Hpost with HΨ
  imodintro
  icases (LLBC.Iris.evalTySem_own_iff_ownVal hplain_llbc).mpr $$ Hown_x with HI_x
  ihave Hblocks : PL.Iris.ownBlocks [(b_x, vs_in)] $$ [Hbx_sz Hbx_sl]
  · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, hlen_vs]
    iframe Hbx_sz Hbx_sl
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_refcell_new_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs_x := vs_in)
    τ.sizeof_pos hlen_vs h_x h_ret) $$ Hret_sz Hret_sl Hblocks
  iintro !>
  have hlen_sym : ([PL.Cell.lit (.int 0)] ++ vs_in).length = (refCellSpec τ).sizeof := by
    rw [refCellSpec_sizeof, List.length_append, hlen_vs]; rfl
  let aux_rc : LLBC.ModelVal :=
    .prod (.nat cid_f) (.prod (.nat cid_v) (.prod (.nat γ_rd) (.nat γ_pk)))
  have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
  have hplain_ret : OwnPlainValTy (.adt (refCellSpec τ))
      (.adt (refCellSpec τ) (.nat rcid) aux_rc ([.lit (.int 0)] ++ vs_in))
      (.adt "RefCell" (.nat rcid)) :=
    .adt (by constructor) hlen_sym
  have htm_ret : TyMatchesLLBC i.fd.retTy
      (.adt (refCellSpec τ) (.nat rcid) aux_rc ([.lit (.int 0)] ++ vs_in))
      (.adt "RefCell" (.nat rcid)) := by
    rw [hi_fd]
    exact .plain
      (by simpa [refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.hasBorrows, refCellSpec, LLBC.AdtSpec.regionArgs,
        LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows, toSymbolicTy_hasBorrows] using hnb)
      hplain_ret
  have hrc_mut : (refCellSpec τ).hasMutBorrowsIn (refCellSpec τ).allRegions = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false
      ((refCellSpec_hasBorrows_eq τ).trans hnb)
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]
    dsimp only [refcellNewSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
      LLBCSharp.Ty.hasMutBorrows]
    rw [hnb_mut, hrc_mut]; rfl
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  let v_ret_new : LLBC.Val := .adt (refCellSpec τ) (.nat rcid) aux_rc ([.lit (.int 0)] ++ vs_in)
  have hsz_ret_new : v_ret_new.sizeof = i.fd.retTy.sizeof := by
    rw [hi_fd]; exact hplain_ret.sizeof_eq
  iapply (UnsafeAutomation.extern_post_plain v_ret_new (.adt "RefCell" (.nat rcid))
    hno_mut (by rw [hi_fd]; exact hlen_sym) rfl rfl hsz_ret_new htm_ret
    (by rw [hi_fd]; rfl)) $$ [Haf Hpkf Hff Hav Hpkv Hfv HI_x Hmauth Hrd Hpk] [HΨ] []
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplitl []; · ipureintro; exact ⟨rfl, hlen_sym⟩
    · isplitl []; · ipureintro; exact hlen_sym
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
      dsimp only [refCellSemAdtEntry]
      unfold refCellAdtOwn cellInnerPerm
      iexists rcid, γ_rd, γ_pk, cid_f, cid_v, v_arg_llbc, hv_x, [.lit (.int 0)], vs_in
      isplitl []
      · ipureintro
        refine ⟨rfl, rfl, rfl, rfl, hlen_vs, hplain_llbc, fun hsend => ?_⟩
        exact @LLBC.Iris.evalTySem_send hlc GF instGS τ hsend
      iframe Haf Hpkf Hff Hav Hpkv Hmauth Hrd Hpk
      iexists vs_in; iframe Hfv HI_x
  · imodintro
    have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (refcellNewSigOf τ name).toSymbolicStub rfl rcid
    dsimp only [refcellNewSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy, toDataVal,
      refCellSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model, LLBC.ModelTy.LeanTy, LLBC.toModelVal] at hwrap
    irevert HΨ; erw [hwrap]; iintro $
  · rw [hi_fd]; dsimp only [refcellNewSigOf, LLBC.FunSig.toSymbolicStub, List.map]
    simp only [List.zip_nil_left]
    iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! #### 2. `refcell_into_inner` Soundness -/

open PL.Iris in
private theorem wp_refcell_into_inner_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {calleeEnv : VarEnv} {b_r retBlock : PL.BlockId}
    {sz : Nat} {vs_v : PL.PLVal} {Φ : RtVal → IProp GF}
    (hsz_pos : 1 ≤ sz) (hlen : vs_v.length = sz)
    (hr : calleeEnv "r" = some b_r) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz sz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate sz .bot)) -∗
      ownBlocks [(b_r, [.lit (.int 0)] ++ vs_v)] -∗
      ▷ Φ (.val vs_v) -∗
      WP (Expr.callWrap [b_r] retBlock sz
          (toRuntimeStmt calleeEnv
            (.seq (.assign (.var "ret") (.op (.copy (.proj (.var "r") 1) sz))) .ret)))
        @ st ; E {{ Φ }} := by
  have hne_v : vs_v ≠ [] := by intro h; subst h; simp at hlen; omega
  have hne_bot : List.replicate sz PL.Cell.bot ≠ [] := by
    intro h; have : (List.replicate sz PL.Cell.bot).length = 0 := by rw [h]; rfl
    simp at this; omega
  have hlen_bot : vs_v.length = (List.replicate sz PL.Cell.bot).length := by simp [hlen]
  unfold ownBlocks
  iintro Hret_sz Hret_sl ⟨Hbr_sz, Hbr_sl, _⟩ HΦ
  icases (pointsToSlice_append ⟨b_r, 0⟩ (.own 1) [.lit (.int 0)] vs_v).mp
    $$ Hbr_sl with ⟨Hbr0, Hbr1⟩
  dsimp only [toRuntimeStmt, toRuntimeRval, toRuntimeOperand, toRuntimePlace]
  rw [hr, hret]
  dsimp only
  pl_step
  pl_step
  pl_step
  pl_step
  pl_step
  iapply (twp_load hlen hne_v) $$ Hbr1
  iintro Hbr1
  iapply (twp_store hne_bot hlen_bot) $$ Hret_sl
  iintro Hret_sl
  dsimp only [RtVal.unit]
  pl_step
  ihave Hbr_sl' : (⟨b_r, 0⟩ ↦slice ([.lit (.int 0)] ++ vs_v)) $$ [Hbr0 Hbr1]
  · rw [(pointsToSlice_append ⟨b_r, 0⟩ (.own 1) [.lit (.int 0)] vs_v).to_eq]
    isplitl [Hbr0]; · iexact Hbr0
    · rw [show ({ blockId := b_r, offset := 0 } : PL.Addr).shift [PL.Cell.lit (.int 0)].length =
        { blockId := b_r, offset := [PL.Cell.lit (.int 0)].length } from rfl]
      iexact Hbr1
  iapply (wp_callWrap_ret [(b_r, [.lit (.int 0)] ++ vs_v)]
      (localBlocks := [b_r]) (retSz := sz) (v_ret := vs_v) rfl hlen) $$
    [Hbr_sz Hbr_sl'] Hret_sz Hret_sl
  · rw [ownBlocks_cons, ownBlocks_nil,
      show (PL.Cell.lit (.int 0) :: vs_v).length = ([PL.Cell.lit (.int 0)] ++ vs_v).length from rfl]
    isplitl [Hbr_sz]; · iexact Hbr_sz
    isplitl [Hbr_sl']; · iexact Hbr_sl'
    · ipureintro; trivial
  · iexact HΦ

theorem refcellIntoInner_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = Bool.false)
    {name : String} (hfind_sem : lp.fnEnv name = some (refcellIntoInnerExternOf τ name).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRefcellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp (refcellIntoInnerExternOf τ name) := by
  intro _ hrc_adt hm
  refine externFnBodySound_unary_plain' (ef := refcellIntoInnerExternOf τ name)
    (fLean := refcellIntoInnerFnOf τ name) hfind_sem rfl rfl
    (by simpa [LLBC.FunSig.toSymbolicStub, toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      refCellSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows,
      toSymbolicTy_hasBorrows] using hnb)
    rfl ?_
  intro instGS γt E _ i _ hi_fd x vs_in v_arg_llbc _ _ _ _
    hplain_in calleeEnv b_r localBlocks' retBlock hlen_lb henv
  letI := instGS
  letI : HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
  have hm' : HasRefcellMagicSpecs MSpecs := hasRefcellMagicSpecs_of_gs_eq rfl hm
  unpack_callee_frame
  let rcid : Nat := x
  dsimp only [toSymbolicTy] at hplain_in
  cases hplain_in with
  | @adt s_r mv_r aux_r vs_r hmv_r hlen_r =>
    have hm_eq : LLBC.toModelVal (refCellSpec τ).model rcid = .nat rcid := rfl
    iintro #Hprog #Hall Hown_r Hwp Hret_sz Hret_sl Hbr_sz Hbr_sl _
    iclear Hprog Hall
    irevert Hown_r; rw [hm_eq]; iintro Hown_r
    have hunpack_r :
        LLBC.Iris.ownVal (GF := GF) γt (.adt (refCellSpec τ) (.nat rcid) aux_r vs_r) vs_in ⊢
          ⌜vs_in = vs_r ∧ vs_r.length = 1 + τ.sizeof⌝ ∗
            refCellAdtOwn τ (LLBC.Iris.evalTySem lp.adtEnv τ) γt (.nat rcid) aux_r vs_r := by
      unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
      iintro ⟨⟨%h1, %h2⟩, ⟨_, Hadt⟩⟩
      isplitl []; · ipureintro; refine ⟨h1, by rw [← refCellSpec_sizeof τ]; exact h2⟩
      irevert Hadt
      erw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl, hrc_adt τ]
      dsimp only [refCellSemAdtEntry]
      iintro Hadt; iexact Hadt
    icases hunpack_r $$ Hown_r with ⟨⟨%hvs_eq, %hlen_vs⟩, Hadt⟩
    subst hvs_eq
    irevert Hadt
    unfold refCellAdtOwn cellInnerPerm
    iintro ⟨%rcid', %γ_rd, %γ_pk, %cid_f, %cid_v, %v_old, %hv_old, %vs_f, %vs_v,
      ⟨%hmv_eq, %haux_eq, %hvs_app, %hvsf_eq, %hlen_v, %hplain_old, _⟩,
      Haf, Hpkf, Hff, Hav, Hpkv, ⟨%vs_p, Hfv, HI_old⟩, Hmauth, Hrd, Hpk⟩
    injection hmv_eq with hrcid_eq
    subst hrcid_eq hvs_app hvsf_eq
    icases LLBC.Iris.pcellAuth_frag_agree $$ Hav Hfv with %heq_opt
    injection heq_opt with hvs_p_eq
    subst hvs_p_eq
    icases (LLBC.Iris.evalTySem_own_iff_ownVal hplain_old).mp $$ HI_old with Hown_out
    irevert Hbr_sz; rw [hlen_vs]; iintro Hbr_sz
    iapply LLBC.Iris.fupd_lwp
    irevert Hwp
    erw [cast_eq]
    dsimp only [refcellIntoInnerFnOf]
    have hret_eq : eraseTy (toSymbolicTy τ) =
        LLBCSharp.EraseReturn (E := SpecE) (refcellIntoInnerSigOf τ name).toSymbolicStub := by
      simp [LLBCSharp.EraseReturn, refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
    erw [wpWithFail_cast_ret _ hret_eq]
    dsimp only [refcellIntoInnerCore, SpecE.call]
    rw [wpWithFail_bind_eq]
    iintro Hwp
    imod (wpWith_refcell_unpack hm'
        { domain := "refcell", op := "into_inner", args := [.adt "RefCell" (.nat rcid)],
          extra := some (1, .bot τ), ret := .data (eraseTyData (toSymbolicTy τ)) } rfl _
        { Idx := DataVal,
          Pre := fun hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
              DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗ refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0)),
          Post := fun hv res => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) res = hv⌝) } rfl) $$ Hwp with
      ⟨%hv_spec, ⟨⟨_, %hval_spec⟩, Hmfrag⟩, Hpost⟩
    icases refCellModel_agree $$ Hmauth Hmfrag with %hhv_eq
    injection hhv_eq with hhv_eq' _
    subst hhv_eq'
    have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_old := by
      apply OwnPlainValTy.to_llbc.mpr
      simpa [toLLBCTy_toSymbolicTy] using hplain_old
    obtain ⟨z_out, hz_out⟩ := exists_of_dataValHasTy hplain_sym.valHasType
    ispecialize Hpost $$ %z_out [//]
    imod Hpost with Hcont
    irevert Hcont
    rw [wpWithFail_ret]
    iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    ihave Hblocks : PL.Iris.ownBlocks [(b_r, [.lit (.int 0)] ++ vs_v)] $$ [Hbr_sz Hbr_sl]
    · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil,
        show ([PL.Cell.lit (.int 0)] ++ vs_v).length = 1 + τ.sizeof by simp [hlen_v]; omega]
      iframe Hbr_sz Hbr_sl
    iapply LLBC.Iris.lwp_of_wp
    iapply (wp_refcell_into_inner_pl_body (st := st) (E := E) (sz := τ.sizeof) (vs_v := vs_v)
      τ.sizeof_pos hlen_v h_r h_ret) $$ Hret_sz Hret_sl Hblocks
    iintro !>
    have hnb_mut := hasMutBorrows_eq_false_of_hasBorrows_false hnb
    have hlen_sym : vs_v.length = (toSymbolicTy τ).sizeof := by
      rw [toSymbolicTy_sizeof_eq]; exact hlen_v
    have his_llbc : v_old.isLLBC = Bool.true := hplain_sym.to_ownPlainVal.isLLBC
    have hno_loan : v_old.hasOuterLoan = Bool.false := hplain_sym.to_ownPlainVal.hasOuterLoan_false
    have hsz_sym : v_old.sizeof = (toSymbolicTy τ).sizeof := hplain_sym.sizeof_eq
    have htm_ret : TyMatchesLLBC i.fd.retTy v_old hv_old := by
      rw [hi_fd]; exact .plain hnb hplain_sym
    have hshr_nil_ret : llbcShrLeaves (toSymbolicTy τ) v_old hv_old = [] :=
      llbcShrLeaves_plain_nil hnb hplain_sym
    have hrc_mut : (refCellSpec τ).hasMutBorrowsIn (refCellSpec τ).allRegions = Bool.false :=
      LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false
        ((refCellSpec_hasBorrows_eq τ).trans hnb)
    have hno_mut : i.fd.hasMutSignature = Bool.false := by
      rw [hi_fd]
      dsimp only [refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, toSymbolicTy,
        LLBCSharp.Ty.hasMutBorrows]
      rw [hrc_mut, hnb_mut]; rfl
    letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
    iapply (UnsafeAutomation.extern_post_plain v_old hv_old
      hno_mut (by rw [hi_fd]; exact hlen_sym) his_llbc hno_loan
      (by rw [hi_fd]; exact hsz_sym) htm_ret (by rw [hi_fd]; exact hshr_nil_ret))
      $$ [Hown_out] [HΨ] []
    · iexact Hown_out
    · imodintro
      have hwrap := wrapReturnData_eq_of_noRegions (E := SpecE) (refcellIntoInnerSigOf τ name).toSymbolicStub rfl
        (dataToEraseTy (toSymbolicTy τ) z_out)
      dsimp only [refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy] at hwrap
      rw [toDataVal_dataToEraseTy, hz_out] at hwrap
      irevert HΨ; erw [hwrap]; iintro $
    · rw [hi_fd]; dsimp only [refcellIntoInnerSigOf, LLBC.FunSig.toSymbolicStub, List.map]
      simp only [List.zip_nil_left]
      iapply BigSepL.bigSepL_nil.mpr; ipureintro; trivial

/-! #### Helpers for Scoped Borrow Combinator Soundness -/

private theorem shrValCellsN_const_iff {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBCSharp.Ty} {u : LLBC.Val} {hv : DataVal} {q : _root_.Iris.Qp} {a : PL.Addr}
    {γt : LLBC.ThreadId}
    (hp : ShrPlainValTy τ u hv) :
    LLBC.Iris.shrValCells (GF := GF) γt q a u ⊣⊢
      shrValCellsN γt (PosFrac.const q).toShrFrac.val a u := by
  have h_here : ((PosFrac.const q).toShrFrac.val).here = Qnn.ofQp q := rfl
  have h_step : ∀ δ, ((PosFrac.const q).toShrFrac.val).step δ = (PosFrac.const q).toShrFrac.val := by
    intro δ; ext p; rfl
  induction hp generalizing a with
  | bool _ | int _ | unit =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN, pointsToCellQnn]
    rw [h_here]; simp [Qnn.ofQp, q.2]
  | rawPtr _ _ _ =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN, pointsToCellQnn]
    rw [h_here]; simp [Qnn.ofQp, q.2]
  | unsafeCell _ _ _ =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN]
    rw [h_here]; simp [Qnn.ofQp, q.2]
  | adt _ =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN]
    rw [h_here]; simp [Qnn.ofQp, q.2]
  | pair hp₀ hp₁ ih₀ ih₁ =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN]
    rw [h_step .fst, h_step .snd]
    exact _root_.Iris.BI.sep_congr (ih₀ (a := a)) (ih₁ (a := a.shift _))
  | left hp₀ _ ih =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN, pointsToCellQnn, pointsToSizedSliceQnn]
    rw [h_here, h_step .left]
    simp only [Qnn.ofQp_val, q.2, ↓reduceDIte]
    exact _root_.Iris.BI.sep_congr .rfl (_root_.Iris.BI.sep_congr (ih (a := a.shift 1)) .rfl)
  | right hp₁ _ ih =>
    dsimp only [LLBC.Iris.shrValCells, shrValCellsN, pointsToCellQnn, pointsToSizedSliceQnn]
    rw [h_here, h_step .right]
    simp only [Qnn.ofQp_val, q.2, ↓reduceDIte]
    exact _root_.Iris.BI.sep_congr .rfl (_root_.Iris.BI.sep_congr (ih (a := a.shift 1)) .rfl)

private theorem shrTokAt_cons_ne {ρ : LLBC.RegionVar}
    {x : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val}
    {xs : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} (hne : x.1 ≠ ρ) :
    shrTokAt ρ (x :: xs) = shrTokAt ρ xs := by
  simp [shrTokAt, hne]

private theorem shrTokAt_cons_eq {ρ : LLBC.RegionVar}
    {x : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val}
    {xs : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)} (heq : x.1 = ρ) :
    shrTokAt ρ (x :: xs) = (x.2.1, x.2.2.1.toShrFrac, x.2.2.2) :: shrTokAt ρ xs := by
  simp [shrTokAt, heq]

private theorem shrTokAt_eq_nil_of_forall {ρ : LLBC.RegionVar}
    {xs : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (h : ∀ x ∈ xs, x.1 ≠ ρ) : shrTokAt ρ xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [shrTokAt_cons_ne (h x (.head _))]
    exact ih (fun y hy => h y (.tail _ hy))

private theorem refcell_cb_tail_absInterp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset)
    (rs_env : List LLBC.RegionVar) (hrs_no0 : 0 ∉ rs_env)
    (τ_cb₀ τ_caller₀ τ_env τ_ret : LLBCSharp.Ty)
    (v_cb₀ v_caller₀ v_env v_ret : LLBC.Val)
    (shr_cb₀ shr_caller₀ : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
    (hcb₀_r : shr_cb₀.1 = 0) (hcaller₀_r : shr_caller₀.1 = 0)
    (hloans_cb₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_cb₀ v_cb₀ = [])
    (hloans_caller₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_caller₀ v_caller₀ = [])
    (shrRets : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (backs : List (BackClosure SpecE)) (pureShr : Bool) :
    ([∗list] p ∈ rs_env.zip backs,
      ConcreteAbsInterpG γt E
        (llbcLoansAt p.1 τ_ret v_ret)
        (llbcLoansAt p.1 τ_cb₀ v_cb₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
        (shrTokAt p.1 shrRets)
        (shrTokAt p.1 (shr_cb₀ :: shr_env))
        p.2 pureShr) ⊢@{IProp GF}
      ([∗list] p ∈ rs_env.zip backs,
        ConcreteAbsInterpG γt E
          (llbcLoansAt p.1 τ_ret v_ret)
          (llbcLoansAt p.1 τ_caller₀ v_caller₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
          (shrTokAt p.1 shrRets)
          (shrTokAt p.1 (shr_caller₀ :: shr_env))
          p.2 pureShr) := by
  induction rs_env generalizing backs with
  | nil => simp
  | cons r rs ih =>
    cases backs with
    | nil => simp
    | cons b bs =>
      have hr0 : r ≠ 0 := fun h => hrs_no0 (h ▸ .head _)
      have hrs' : 0 ∉ rs := fun h => hrs_no0 (.tail _ h)
      dsimp only [List.zip_cons_cons, BigSepL.bigSepL_cons]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · rw [hloans_cb₀ r (.head _), hloans_caller₀ r (.head _),
          shrTokAt_cons_ne (hcb₀_r ▸ hr0.symm), shrTokAt_cons_ne (hcaller₀_r ▸ hr0.symm)]
        iexact Hhd
      · iapply ih hrs' (fun r' hr' => hloans_cb₀ r' (.tail _ hr'))
          (fun r' hr' => hloans_caller₀ r' (.tail _ hr')) $$ Htl

private theorem llbcLoansAt_eq_nil_of_hasMutBorrows_false {ρ : LLBC.RegionVar}
    {σ : LLBCSharp.Ty} (hnb : σ.hasMutBorrows = Bool.false) (v : LLBC.Val) :
    llbcLoansAt ρ σ v = [] := by
  induction σ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnb
    cases v <;> simp [llbcLoansAt, ih₀ hnb.1, ih₁ hnb.2]
  | refMut _ _ => simp [LLBCSharp.Ty.hasMutBorrows] at hnb
  | _ => cases v <;> simp [llbcLoansAt]

private theorem refcell_cb_tail_unitBack_absInterp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset)
    (rs_env : List LLBC.RegionVar) (hrs_no0 : 0 ∉ rs_env)
    (τ_cb₀ τ_caller₀ τ_env τ_ret : LLBCSharp.Ty)
    (hnb_env : τ_env.hasMutBorrows = Bool.false)
    (hnb_ret : τ_ret.hasMutBorrows = Bool.false)
    (v_cb₀ v_caller₀ v_env v_ret : LLBC.Val)
    (shr_cb₀ shr_caller₀ : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
    (hcb₀_r : shr_cb₀.1 = 0) (hcaller₀_r : shr_caller₀.1 = 0)
    (hloans_cb₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_cb₀ v_cb₀ = [])
    (hloans_caller₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_caller₀ v_caller₀ = [])
    (shrRets : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (backs : List (BackClosure SpecE)) (hlen_b : backs.length = rs_env.length) :
    ([∗list] p ∈ rs_env.zip backs,
      ConcreteAbsInterpG γt E
        (llbcLoansAt p.1 τ_ret v_ret)
        (llbcLoansAt p.1 τ_cb₀ v_cb₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
        (shrTokAt p.1 shrRets)
        (shrTokAt p.1 (shr_cb₀ :: shr_env))
        p.2 Bool.true) ⊢@{IProp GF}
      ([∗list] p ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
        ConcreteAbsInterpG γt E
          (llbcLoansAt p.1 τ_ret v_ret)
          (llbcLoansAt p.1 τ_caller₀ v_caller₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
          (shrTokAt p.1 shrRets)
          (shrTokAt p.1 (shr_caller₀ :: shr_env))
          p.2 Bool.true) := by
  induction rs_env generalizing backs with
  | nil => simp
  | cons r rs ih =>
    cases backs with
    | nil => cases hlen_b
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_b
      have hr0 : r ≠ 0 := fun h => hrs_no0 (h ▸ .head _)
      have hrs' : 0 ∉ rs := fun h => hrs_no0 (.tail _ h)
      rw [List.map_cons, List.zip_cons_cons, List.zip_cons_cons,
        (BigSepL.bigSepL_cons).to_eq, (BigSepL.bigSepL_cons).to_eq]
      dsimp only [Prod.fst, Prod.snd]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · irevert Hhd
        rw [llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret,
          llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env,
          hloans_cb₀ r (.head _), hloans_caller₀ r (.head _),
          shrTokAt_cons_ne (hcb₀_r ▸ hr0.symm), shrTokAt_cons_ne (hcaller₀_r ▸ hr0.symm)]
        dsimp only [ConcreteAbsInterpG]
        iintro Hhd
        isplit
        · iapply _root_.Iris.BI.and_elim_l; iexact Hhd
        · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ Hshr_in
          ihave Hshr_vs :
              (⌜true = true⌝ -∗
                rawShrTokBag γt (shrTokAt r shrRets) ={E}=∗ rawShrTokBag γt (shrTokAt r shr_env)) $$ [Hhd]
          · iapply _root_.Iris.BI.and_elim_l; iexact Hhd
          have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
          subst hnil_l
          irevert Hwp_b
          dsimp only [unitBackITree, wpMWithFail]
          rw [wpWithFail_ret]
          iintro Hwp_b
          imod Hwp_b
          imod Hshr_vs $$ [//] Hshr_in with Hshr_out
          imodintro
          iexists []
          isplitl []; · ipureintro; rfl
          iframe Hwp_b Hshr_out
          try rw [List.nil_append, List.nil_append]
          try unfold absMutBorrowOutputs
          ipureintro; trivial
      · iapply ih hrs' (fun r' hr' => hloans_cb₀ r' (.tail _ hr'))
          (fun r' hr' => hloans_caller₀ r' (.tail _ hr')) bs hlen_b $$ Htl

local macro "pl_steps_later" : tactic => `(tactic| repeat (first | pl_step | iintro !>))

open PL.Iris in
private theorem wp_refcell_with_borrow_inc_from_cond {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {a_r : PL.Addr} {b_r b_flag b_cond b_nflag : PL.BlockId}
    {c_cond c_nflag : PL.Cell} {n : Int} (hn : 0 ≤ n)
    {e_rest : Expr} {Φ : RtVal → IProp GF} :
    ⊢@{IProp GF}
      (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
      (a_r ↦cell .lit (.int n)) -∗
      (⟨b_flag, 0⟩ ↦cell .lit (.int n)) -∗
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗
      (⟨b_nflag, 0⟩ ↦cell c_nflag) -∗
      ▷ ((⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
         (a_r ↦slice [.lit (.int (n + 1))]) -∗
         (⟨b_flag, 0⟩ ↦cell .lit (.int n)) -∗
         (⟨b_cond, 0⟩ ↦cell .lit (.int 0)) -∗
         (⟨b_nflag, 0⟩ ↦cell .lit (.int (n + 1))) -∗
         WP e_rest @ st; E {{ Φ }}) -∗
      WP (Expr.seq (.store (.val (.val [.ptr ⟨b_cond, 0⟩]))
              (.binop .le (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int (-1))))))
            (.ite (.load (.val (.val [.ptr ⟨b_cond, 0⟩])) 1)
              (.val (.eff .panic))
              (.seq (.store (.val (.val [.ptr ⟨b_nflag, 0⟩]))
                  (.binop .add (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 1)))))
                (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                    (.load (.val (.val [.ptr ⟨b_nflag, 0⟩])) 1))
                  e_rest)))) @ st; E {{ Φ }} := by
  iintro Hbr Har_c' Hbf' Hbc Hbn Hcont
  have hsh0 : a_r.shift 0 = a_r := by cases a_r; rfl
  have hle_false : ¬ (n ≤ -1) := by omega
  pl_steps_later
  simp only [hle_false, ↓reduceIte]
  dsimp only [PL.PLVal.int]
  pl_steps_later
  dsimp only [PL.PLVal.int]
  pl_steps_later
  try rw [hsh0]
  pl_steps_later
  ihave Har' : (a_r ↦slice [.lit (.int (n + 1))]) $$ [Har_c']
  · iapply (pointsToSlice_singleton a_r (.own 1) (.lit (.int (n + 1)))).mpr; iexact Har_c'
  iapply Hcont $$ Hbr Har' Hbf' Hbc Hbn

open PL.Iris in
private theorem wp_refcell_with_borrow_mut_enter_from_cond {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PLGS hlc GF]
    {a_r : PL.Addr} {b_r b_flag b_cond : PL.BlockId}
    {c_cond : PL.Cell} {e_true e_panic : Expr} {Φ : RtVal → IProp GF} :
    ⊢@{IProp GF}
      (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
      (a_r ↦cell .lit (.int 0)) -∗
      (⟨b_flag, 0⟩ ↦cell .lit (.int 0)) -∗
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗
      ▷ ((⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
         (a_r ↦slice [.lit (.int (-1))]) -∗
         (⟨b_flag, 0⟩ ↦cell .lit (.int 0)) -∗
         (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗
         WP e_true @ st; E {{ Φ }}) -∗
      WP (Expr.seq
          (.store (.val (.val [.ptr ⟨b_cond, 0⟩]))
            (.binop .eq (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val (.int 0)))))
          (.ite (.load (.val (.val [.ptr ⟨b_cond, 0⟩])) 1)
            (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                (.val (.val [.lit (.int (-1))])))
              e_true)
            e_panic)) @ st; E {{ Φ }} := by
  iintro Hbr Har_c' Hbf' Hbc Hcont
  have hsh0 : a_r.shift 0 = a_r := by cases a_r; rfl
  pl_steps_later
  simp only [↓reduceIte]
  dsimp only [PL.PLVal.int]
  pl_steps_later
  try rw [hsh0]
  pl_steps_later
  ihave Har' : (a_r ↦slice [.lit (.int (-1))]) $$ [Har_c']
  · iapply (pointsToSlice_singleton a_r (.own 1) (.lit (.int (-1)))).mpr; iexact Har_c'
  iapply Hcont $$ Hbr Har' Hbf' Hbc

private theorem tyMatchesLLBC_sizeof_eq {σ : LLBCSharp.Ty} {v : LLBC.Val} {dv : DataVal}
    (h : TyMatchesLLBC σ v dv) : v.sizeof = σ.sizeof :=
  LLBCSharp.IrisWP.TyMatchesLLBC.sizeof_eq h

/-! #### 3. `refcell_with_borrow` Soundness -/

private theorem shrPlainValTy_valHasType {τ : LLBCSharp.Ty} {u : LLBC.Val} {dv : DataVal}
    (h : ShrPlainValTy τ u dv) : LLBCSharp.DataValHasTy dv (eraseTyData τ) := by
  induction h with
  | bool _ => exact .litBool _
  | int _ => exact .litInt _
  | unit => exact .litUnit
  | rawPtr _ _ _ => exact .rawPtr _ _
  | unsafeCell _ _ _ => exact .cellId _
  | @adt s mv _ hmv => exact .adt rfl hmv
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

private theorem dataValHasTy_of_tyMatchesLLBC {σ : LLBCSharp.Ty} {v : LLBC.Val} {dv : DataVal}
    {xs : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC σ v dv) (hshr : ShrTokMatch xs (llbcShrLeaves σ v dv)) :
    LLBCSharp.DataValHasTy dv (eraseTyData σ) := by
  induction htm generalizing xs with
  | plain _ hp => exact hp.valHasType
  | pair _ _ ih₀ ih₁ =>
    dsimp only [llbcShrLeaves] at hshr
    obtain ⟨xs₀, xs₁, _, h₀, h₁⟩ := LLBCSharp.IrisWP.ShrTokMatch.split_append hshr
    exact .pair (ih₀ h₀) (ih₁ h₁)
  | «mut» _ hp => exact hp.valHasType
  | shr hnb =>
    rw [LLBCSharp.eraseTyData_ref]
    dsimp only [llbcShrLeaves] at hshr
    rcases xs with _ | ⟨⟨r_x, ℓ_pl', q, u_pl⟩, xs_rest⟩
    · simp at hshr
    · simp only [LLBCSharp.IrisWP.ShrTokMatch_cons_cons, hnb, Bool.false_eq_true, ↓reduceIte] at hshr
      exact shrPlainValTy_valHasType hshr.2.2.1
  | left _ _ ih =>
    dsimp only [llbcShrLeaves] at hshr
    exact .inl (ih hshr)
  | right _ _ ih =>
    dsimp only [llbcShrLeaves] at hshr
    exact .inr (ih hshr)
  | adt _ heq hmv _ =>
    cases heq with
    | mk _ _ => exact .adt rfl hmv
  | mutProj _ _ hs => exact hs.valHasType
  | shrProj _ _ hd =>
    rw [LLBCSharp.eraseTyData_ref]
    exact hd

private theorem ofDataVal_exists_of_tyMatchesLLBC {σ : LLBCSharp.Ty} {v : LLBC.Val} {dv : DataVal}
    {xs : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (htm : TyMatchesLLBC σ v dv) (hshr : ShrTokMatch xs (llbcShrLeaves σ v dv)) :
    ∃ r : eraseTy σ, LLBCSharp.ofDataVal σ dv = some r := by
  obtain ⟨z, hz⟩ := exists_of_dataValHasTy (dataValHasTy_of_tyMatchesLLBC htm hshr)
  refine ⟨dataToEraseTy σ z, ?_⟩
  rw [LLBCSharp.ofDataVal_eq_some_iff, toDataVal_dataToEraseTy]
  exact hz

private theorem length_filter_erase_of_nodup {α : Type _} (xs : List (_root_.Iris.GName × α))
    (hnd : (xs.map Prod.fst).Nodup) {g : _root_.Iris.GName} {a : α} (hm : (g, a) ∈ xs) :
    (xs.filter (fun p => p.1 != g)).length + 1 = xs.length := by
  induction xs with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hd with ⟨g0, a0⟩
    rcases List.mem_cons.mp hm with ⟨rfl, rfl⟩ | htl
    · have hflt : ((g, a) :: tl).filter (fun p => p.1 != g) = tl := by
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hnot : g ∉ tl.map Prod.fst := hnd.1
        clear ih hm hnd
        induction tl with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.map_cons, List.mem_cons, not_or] at hnot
          simp [bne_iff_ne, Ne.symm hnot.1, ihy hnot.2]
      rw [hflt]; rfl
    · have hne : g0 ≠ g := fun h => by
        subst h; exact hnd.1 (List.mem_map.mpr ⟨_, htl, rfl⟩)
      have hflt_eq : ((g0, a0) :: tl).filter (fun p => p.1 != g) =
          (g0, a0) :: tl.filter (fun p => p.1 != g) := by
        simp [bne_iff_ne, hne]
      rw [hflt_eq, List.length_cons, List.length_cons]
      have := ih hnd.2 htl
      omega

private theorem refcell_cb_tail_pack_concrete {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset) (rs_env : List LLBC.RegionVar)
    (τ_cb₀ τ_env τ_ret : LLBCSharp.Ty) (v_cb₀ v_env v_ret : LLBC.Val)
    (shr_cb₀ : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
    (shrRets shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)) :
    ([∗list] y ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
      iprop((True -∗
          rawShrTokBag γt (shrTokAt y.1 shrRets) ={E}=∗
            rawShrTokBag γt (shrTokAt y.1 (shr_cb₀ :: shr_env))) ∧
        ∀ loanHVs Φ_fail Ψ,
          ⌜loanHVs.length = (llbcLoansAt y.1 τ_ret v_ret).length⌝ -∗
            wpMWithFail E Φ_fail (y.2 loanHVs) Ψ -∗
              absMutLoanInputs γt id (llbcLoansAt y.1 τ_ret v_ret) loanHVs -∗
                rawShrTokBag γt (shrTokAt y.1 shrRets) ={E}=∗
                  ∃ retHVs,
                    ⌜retHVs.length =
                          (llbcLoansAt y.1 τ_cb₀ v_cb₀ ++ llbcLoansAt y.1 τ_env v_env).length⌝ ∗
                      Ψ retHVs ∗
                        absMutBorrowOutputs γt id
                          (llbcLoansAt y.1 τ_cb₀ v_cb₀ ++ llbcLoansAt y.1 τ_env v_env) retHVs ∗
                          rawShrTokBag γt (shrTokAt y.1 (shr_cb₀ :: shr_env)))) ⊢@{IProp GF}
      ([∗list] p ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
        ConcreteAbsInterpG γt E
          (llbcLoansAt p.1 τ_ret v_ret)
          (llbcLoansAt p.1 τ_cb₀ v_cb₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
          (shrTokAt p.1 shrRets) (shrTokAt p.1 (shr_cb₀ :: shr_env)) p.2 Bool.true) := by
  induction rs_env with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.zip_cons_cons,
      (BigSepL.bigSepL_cons).to_eq, (BigSepL.bigSepL_cons).to_eq]
    dsimp only [Prod.fst, Prod.snd]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · dsimp only [ConcreteAbsInterpG, List.append_nil]
      isplit
      · iintro _; iapply (_root_.Iris.BI.and_elim_l) $$ Hhd; ipureintro; trivial
      · rw [List.append_nil]; iapply (_root_.Iris.BI.and_elim_r) $$ Hhd
    · iapply ih $$ Htl

private theorem refcell_with_borrow_pack_post {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [RefCellRcGpreS GF]
    [instMS : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    {lp : LinkedProg SpecE}
    {γt : LLBC.ThreadId} {E : CoPset}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (hnp_env : (toSymbolicTy τ_env).hasProjTy = Bool.false)
    (hnp_ret : (toSymbolicTy τ_ret).hasProjTy = Bool.false)
    (_hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (_hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    (name : String)
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg}
    (hi_fd : i.fd = (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    (h_ret : eraseTy (toSymbolicTy τ_ret) = LLBCSharp.EraseReturn (E := SpecE)
      (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    {v_env : LLBC.Val} {ℓ_r : LLBC.Loan} {F_r : PosFrac} {u_r : LLBC.Val}
    {shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshr_eq : i.shrArgs = (0, ℓ_r, F_r, u_r) :: shr_env)
    (harg_llbc_eq : i.arg_llbcs = [.borrowShr ℓ_r, v_env])
    (hno0_shr_env : ∀ x ∈ shr_env, x.1 ≠ 0)
    (ℓ_v : LLBC.Loan) (F_cb : PosFrac) (u_shr : LLBC.Val)
    (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
    (shrRets_cb : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (hlen_ret' : vs_ret.length = τ_ret.sizeof)
    (his_ret : v_ret_llbc.isLLBC = Bool.true)
    (hloan_ret : v_ret_llbc.hasOuterLoan = Bool.false)
    (hsz_ret : v_ret_llbc.sizeof = (toSymbolicTy τ_ret).sizeof)
    (htm_ret : TyMatchesLLBC (toSymbolicTy τ_ret) v_ret_llbc hv_ret)
    (hshr_ret : ShrTokMatch shrRets_cb (llbcShrLeaves (toSymbolicTy τ_ret) v_ret_llbc hv_ret))
    (hno0_shr_ret : ∀ x ∈ shrRets_cb, x.1 ≠ 0)
    (r_ret : eraseTy (toSymbolicTy τ_ret))
    (hof_ret : LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret) :
    ⊢@{IProp GF}
      rawShrTok γt ℓ_r F_r.toShrFrac u_r -∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
      rawShrTokBag γt (shrRets_cb.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      i.Ψ_itree
        (.inl (wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
          (cast h_ret r_ret))) -∗
      ([∗list] y ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
        iprop((True -∗
            rawShrTokBag γt (shrTokAt y.1 shrRets_cb) ={E}=∗
              rawShrTokBag γt (shrTokAt y.1 ((0, ℓ_v, F_cb, u_shr) :: shr_env))) ∧
          ∀ loanHVs Φ_fail Ψ,
            ⌜loanHVs.length = (llbcLoansAt y.1 (toSymbolicTy τ_ret) v_ret_llbc).length⌝ -∗
              wpMWithFail E Φ_fail (y.2 loanHVs) Ψ -∗
                absMutLoanInputs γt id (llbcLoansAt y.1 (toSymbolicTy τ_ret) v_ret_llbc) loanHVs -∗
                  rawShrTokBag γt (shrTokAt y.1 shrRets_cb) ={E}=∗
                    ∃ retHVs,
                      ⌜retHVs.length =
                            (llbcLoansAt y.1 (.ref 0 (toSymbolicTy τ)) (.borrowShr ℓ_v) ++
                              llbcLoansAt y.1 (toSymbolicTy τ_env) v_env).length⌝ ∗
                        Ψ retHVs ∗
                          absMutBorrowOutputs γt id
                            (llbcLoansAt y.1 (.ref 0 (toSymbolicTy τ)) (.borrowShr ℓ_v) ++
                              llbcLoansAt y.1 (toSymbolicTy τ_env) v_env) retHVs ∗
                            rawShrTokBag γt (shrTokAt y.1 ((0, ℓ_v, F_cb, u_shr) :: shr_env)))) -∗
      funSpecPost γt E i (.val vs_ret) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hrs_no0 : 0 ∉ rs_env := (List.nodup_cons.mp hrs_nd).1
  iintro Hraw_r Hown_ret Htoks_ret HΨ_fin Habs_tail
  unfold funSpecPost
  have hnoproj_wb :
      (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub.hasProjSig = Bool.false := by
    dsimp only [refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasProjSig, toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      List.isEmpty, List.map, List.any]
    rw [hnp_ret, refCellSpec_hasBorrows_eq, hnb_τ, hnp_env]
    rfl
  rw [hi_fd, harg_llbc_eq, hshr_eq,
    refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret, hnoproj_wb]
  dsimp only [LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hlen_ret_ty : vs_ret.length = (toSymbolicTy τ_ret).sizeof := by
    rw [toSymbolicTy_sizeof_eq]; exact hlen_ret'
  iexists v_ret_llbc, hv_ret, [], shrRets_cb
  isplitl []
  · ipureintro; exact ⟨hlen_ret_ty, his_ret, hloan_ret, hsz_ret, htm_ret, rfl, hshr_ret⟩
  isplitl [Hown_ret]; · iexact Hown_ret
  isplitl [Htoks_ret]; · iexact Htoks_ret
  isplitl [HΨ_fin]
  · imodintro
    have hdv_eq : toDataVal (toSymbolicTy τ_ret) r_ret = hv_ret :=
      LLBCSharp.ofDataVal_eq_some_iff.mp hof_ret
    have hwrap := wrapReturnData_eq_of_noMut
      (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
      (refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret)
      h_ret r_ret rfl
    have hwrap2 : wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
        (cast h_ret r_ret) = (hv_ret, []) := by
      refine hwrap.trans (congrArg (fun x => (x, [])) ?_)
      change toDataVal (toSymbolicTy τ_ret) (cast _ r_ret) = hv_ret
      erw [cast_eq, hdv_eq]
    irevert HΨ_fin
    erw [hwrap2]
    iintro $
  · simp only [refcellWithBorrowSigOf, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, toSymbolicTy, Bool.not_false]
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (p : LLBC.RegionVar × BackClosure SpecE) =>
      ConcreteAbsInterpG γt E (llbcLoansAt p.1 (toSymbolicTy τ_ret) v_ret_llbc)
        (List.flatMap (fun q => llbcLoansAt p.1 q.fst.snd q.snd)
          [(("r", LLBCSharp.Ty.ref 0 (.adt (refCellSpec τ))), .borrowShr ℓ_r),
           (("env", toSymbolicTy τ_env), v_env)])
        (shrTokAt p.1 shrRets_cb) (shrTokAt p.1 ((0, ℓ_r, F_r, u_r) :: shr_env)) p.2 Bool.true)).mpr
    dsimp only [Prod.fst, Prod.snd]
    isplitl [Hraw_r]
    · have hloans_r0 : llbcLoansAt 0 (toSymbolicTy τ_ret) v_ret_llbc = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret v_ret_llbc
      have hloans_c0 : llbcLoansAt 0 (.ref 0 (.adt (refCellSpec τ))) (.borrowShr ℓ_r) = [] := rfl
      have hloans_e0 : llbcLoansAt 0 (toSymbolicTy τ_env) v_env = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env v_env
      have hshr_in0 : shrTokAt 0 shrRets_cb = [] := shrTokAt_eq_nil_of_forall hno0_shr_ret
      have hshr_out0 : shrTokAt 0 ((0, ℓ_r, F_r, u_r) :: shr_env) = [(ℓ_r, F_r.toShrFrac, u_r)] := by
        rw [shrTokAt_cons_eq (x := (0, ℓ_r, F_r, u_r)) rfl, shrTokAt_eq_nil_of_forall hno0_shr_env]
      rw [hloans_r0, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        hloans_c0, hloans_e0, List.append_nil, List.append_nil, hshr_in0, hshr_out0]
      dsimp only [ConcreteAbsInterpG]
      isplit
      · iintro _ _; imodintro; dsimp only [rawShrTokBag]
        isplitl [Hraw_r]; · iexact Hraw_r
        · ipureintro; trivial
      · iintro %loanHVs %Φ_p %Ψ %hlen_l Hwp_b _ _
        have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
        subst hnil_l
        irevert Hwp_b; dsimp only [unitBackITree, wpMWithFail]; rw [wpWithFail_ret]
        iintro Hwp_b; imod Hwp_b; imodintro
        iexists []; isplitl []; · ipureintro; rfl
        iframe Hwp_b
        dsimp only [absMutBorrowOutputs, rawShrTokBag]
        isplitl []; · ipureintro; trivial
        isplitl [Hraw_r]; · iexact Hraw_r
        · ipureintro; trivial
    · simp only [List.flatMap_cons, List.flatMap_nil]
      ihave Habs_tail' :
          ([∗list] p ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
            ConcreteAbsInterpG γt E
              (llbcLoansAt p.1 (toSymbolicTy τ_ret) v_ret_llbc)
              (llbcLoansAt p.1 (.ref 0 (toSymbolicTy τ)) (.borrowShr ℓ_v) ++
                (llbcLoansAt p.1 (toSymbolicTy τ_env) v_env ++ []))
              (shrTokAt p.1 shrRets_cb)
              (shrTokAt p.1 ((0, ℓ_v, F_cb, u_shr) :: shr_env))
              p.2 Bool.true) $$ [Habs_tail]
      · iapply (refcell_cb_tail_pack_concrete γt E rs_env
          (.ref 0 (toSymbolicTy τ)) (toSymbolicTy τ_env) (toSymbolicTy τ_ret)
          (.borrowShr ℓ_v) v_env v_ret_llbc (0, ℓ_v, F_cb, u_shr) shrRets_cb shr_env) $$ Habs_tail
      iapply (refcell_cb_tail_absInterp γt E rs_env hrs_no0
        (.ref 0 (toSymbolicTy τ)) (.ref 0 (.adt (refCellSpec τ)))
        (toSymbolicTy τ_env) (toSymbolicTy τ_ret)
        (.borrowShr ℓ_v) (.borrowShr ℓ_r) v_env v_ret_llbc
        (0, ℓ_v, F_cb, u_shr) (0, ℓ_r, F_r, u_r) rfl rfl
        (fun _ _ => rfl) (fun _ _ => rfl) shrRets_cb shr_env
        (rs_env.map fun _ => unitBackITree) Bool.true) $$ Habs_tail'

open PL.Iris in
private theorem wp_refcell_with_borrow_cb_and_exit {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hrc_adt : HasRefCellAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    (hm' : HasRefcellMagicSpecs (hlc := hlc) (GF := GF) MSpecs)
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {γt : LLBC.ThreadId}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    {cbSem : LLBCSharp.FnSem SpecE} {name cbName : String}
    {cbDecl : LLBCSharp.FunDecl}
    (hfind_cb_decl : lp.toSymbolicProg.findFun? cbName = some cbDecl)
    (hcb_regions : cbDecl.regions = (refcellBorrowCbSigOf τ τ_env τ_ret rs_env cbName).regions)
    (hcb_params : cbDecl.params = (refcellBorrowCbSigOf τ τ_env τ_ret rs_env cbName).toSymbolicStub.params)
    (hcb_retTy : cbDecl.retTy = toSymbolicTy τ_ret)
    (hcb_emitBack : cbDecl.emitBack = Bool.false)
    (hfind_cb_sem : lp.fnEnv cbName = some cbSem)
    (hnp_env : (toSymbolicTy τ_env).hasProjTy = Bool.false := by decide)
    (hnp_ret : (toSymbolicTy τ_ret).hasProjTy = Bool.false := by decide)
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg}
    (hi_fd : i.fd = (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    {env : eraseTy (toSymbolicTy τ_env)}
    {v_env : LLBC.Val} {vs_env : PL.PLVal}
    {ℓ_r : LLBC.Loan} {F_r : PosFrac} {u_r : LLBC.Val}
    {shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshr_eq : i.shrArgs = (0, ℓ_r, F_r, u_r) :: shr_env)
    (harg_llbc_eq : i.arg_llbcs = [.borrowShr ℓ_r, v_env])
    (htm₁ : TyMatchesLLBC (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env))
    (hshr_env : ShrTokMatch shr_env
      (llbcShrLeaves (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env)))
    (his_env : v_env.isLLBC = Bool.true)
    (hlen_env : vs_env.length = τ_env.sizeof)
    (rcid : Nat) (aux_r : LLBC.ModelVal) (depth : Nat)
    (γ_rd γ_pk γ_sh_f γ_sh_v γ_na : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId)
    (hu_r_eq : u_r = .adtShr (refCellSpec τ) (.nat rcid) aux_r)
    (haux_r_eq : aux_r = .prod (.nat cid_f) (.prod (.nat cid_v)
      (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_f) (.prod (.nat γ_sh_v) (.nat γ_na)))))))
    (a_r : PL.Addr) (b_r b_env b_flag b_cond b_ptrv b_nflag retBlock : PL.BlockId)
    (c_flag c_cond c_ptrv c_nflag : PL.Cell)
    {calleeEnv : VarEnv}
    (_hr_env : calleeEnv "r" = some b_r) (_henv_env : calleeEnv "env" = some b_env)
    (_hflag_env : calleeEnv "flag" = some b_flag) (_hcond_env : calleeEnv "cond" = some b_cond)
    (_hptrv_env : calleeEnv "ptr_v" = some b_ptrv) (_hnflag_env : calleeEnv "nflag" = some b_nflag)
    (_hret_env : calleeEnv "ret" = some retBlock)
    (u_shr : LLBC.Val) (hv : LLBCSharp.DataVal)
    (hplain_shr : LLBC.ShrPlainValTyLLBC τ u_shr hv)
    (z_enter : eraseDataTy (eraseTyData (toSymbolicTy τ)))
    (hz_enter : toDataValD (eraseTyData (toSymbolicTy τ)) z_enter = hv)
    (g_new : _root_.Iris.GName) (q_cb q_r : _root_.Iris.Qp)
    (hq_zero : depth = 0 → q_cb = (1 : _root_.Iris.Qp).half)
    [instMS : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (hms_eq : instMS.mspecs = MSpecs γt)
    {Φ_fail_cb : FailPost GF}
    (hfail_abort : Φ_fail_cb.onAbort = i.Φ_fail.onAbort) :
    ⊢@{IProp GF}
      □ LLBCSharp.IrisWP.ProgFnSpecs γt st E lp.toSymbolicProg lp.fnEnv -∗
      (ℓ_r ↦addr a_r) -∗
      (LLBC.Iris.shrLoanTok γt ℓ_r q_r u_r -∗ rawShrTok γt ℓ_r F_r.toShrFrac u_r) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
        (LLBC.Iris.P_pcell a_r .int cid_f γ_sh_f) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
        (LLBC.Iris.P_pcell (a_r.shift 1) τ cid_v γ_sh_v) -∗
      LLBC.Iris.NaCInv.na_cinv γt.naPool (LLBC.Iris.unsyncN .@ rcid) γ_na
        (P_refcell τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ)
          γt a_r rcid γ_rd γ_pk γ_sh_f γ_sh_v cid_f cid_v) -∗
      LLBC.Iris.NaCInv.own γ_na q_r -∗
      (if depth = 0 then
          refCellPark γ_pk (1 : _root_.Iris.Qp).half q_r.half ∗
          _root_.Iris.CancelableInvariant.own γ_sh_f q_r.half ∗
          _root_.Iris.CancelableInvariant.own γ_sh_v q_r.half
        else
          _root_.Iris.CancelableInvariant.own γ_sh_f q_r ∗
          _root_.Iris.CancelableInvariant.own γ_sh_v q_r) -∗
      (γ_rd ↪◯MAP[g_new] (q_cb, u_shr)) -∗
      (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).shr γt q_cb (a_r.shift 1) u_shr -∗
      LLBC.Iris.ownVal γt v_env vs_env -∗
      rawShrTokBag γt (shr_env.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      LLBC.Iris.LLBCThread γt -∗
      (retBlock ↦sz τ_ret.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate τ_ret.sizeof .bot) -∗
      (b_r ↦sz 1) -∗ (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
      (b_env ↦sz τ_env.sizeof) -∗ (⟨b_env, 0⟩ ↦slice vs_env) -∗
      (b_flag ↦sz 1) -∗ (⟨b_flag, 0⟩ ↦cell c_flag) -∗
      (b_cond ↦sz 1) -∗ (⟨b_cond, 0⟩ ↦cell c_cond) -∗
      (b_ptrv ↦sz 1) -∗ (⟨b_ptrv, 0⟩ ↦cell c_ptrv) -∗
      (b_nflag ↦sz 1) -∗ (⟨b_nflag, 0⟩ ↦cell c_nflag) -∗
      wpWithFail (MSpecs γt) E Φ_fail_cb
        (ITree.bind
          (cbSem [toDataVal (toSymbolicTy τ) (dataToEraseTy (toSymbolicTy τ) z_enter),
              toDataVal (toSymbolicTy τ_env) env])
          fun
          | .inr _ => ITree.abort
          | .inl (hv_ret, _) =>
            match LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
            | none => ITree.ub
            | some r_ret =>
              ITree.bind
                (SpecE.call "refcell" "borrow_exit" [.adt "RefCell" (.nat rcid), .int (depth : Int)]
                  (.data .unit) (some (1, .bot τ)))
                fun _ => .ret r_ret)
        (fun r_ret => i.Ψ_itree
          (.inl (wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
            (cast (by
              rw [LLBCSharp.EraseReturn,
                refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret]
              simp [refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]) r_ret)))) -∗
      WP (Expr.seq
          (.store (.val (.val [.ptr ⟨b_ptrv, 0⟩]))
            (.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0))
          (.seq (.onUnwind (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
                (.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
                  .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]))
              (.val (.eff .abort)))
            (.seq (.store (.val (.val [.ptr ⟨b_flag, 0⟩]))
                (.load (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0) 1))
              (.seq (.store (.val (.val [.ptr ⟨b_nflag, 0⟩]))
                  (.binop .sub (.load (.val (.val [.ptr ⟨b_flag, 0⟩])) 1) (.val (.val [.lit (.int 1)]))))
                (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                    (.load (.val (.val [.ptr ⟨b_nflag, 0⟩])) 1))
                  (.val (.eff .ret))))))) @ st; E
        {{ w, WP ((EctxItem.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv, b_nflag]
              retBlock τ_ret.sizeof).fillItem (.val w)) @ st; E
            {{ w', LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i w' }} }} := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hno0_shr_env : ∀ x ∈ shr_env, x.1 ≠ 0 :=
    shrTokMatch_not_region_of_symTyHasRegion_false hno0_env htm₁ hshr_env
  have hrs_no0 : 0 ∉ rs_env := (List.nodup_cons.mp hrs_nd).1
  have hshr_sym : ShrPlainValTy (toSymbolicTy τ) u_shr hv := by
    apply ShrPlainValTy.to_llbc.mpr
    simpa [toLLBCTy_toSymbolicTy] using hplain_shr
  have hτ_borrows : (toSymbolicTy τ).hasBorrows = Bool.false := hnb_τ
  have hshr_sz : u_shr.sizeof = (toSymbolicTy τ).sizeof := hshr_sym.sizeof_eq
  have hshr_sym_z : ShrPlainValTy (toSymbolicTy τ) u_shr
      (toDataValD (eraseTyData (toSymbolicTy τ)) z_enter) := by
    rw [hz_enter]; exact hshr_sym
  have hne_env : vs_env ≠ [] := by
    have := τ_env.sizeof_pos
    intro h; subst h; simp at hlen_env; omega
  have h_ret : eraseTy (toSymbolicTy τ_ret) =
      LLBCSharp.EraseReturn (E := SpecE)
        (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn, refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret]
    simp [refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
  iintro #Hall #Haddr_r Hrest_r #Hcf #Hcv #Hna Hona Hexit_tok Hreader HI_shr_cb
    Hown_env Htoks_env Hth Hret_sz Hret_sl Hbr_sz Hbr_c Henv_sz Henv_sl
    Hbf_sz Hbf Hbc_sz Hbc Hbp_sz Hbp Hbn_sz Hbn Hwp_cb
  imod (LLBC.Iris.loanAddrTok_alloc (a_r.shift 1)) with ⟨%ℓ_v, #Haddr_v⟩
  icases (LLBC.Iris.evalTySem_shr_iff_shrValCells hplain_shr).mp $$ HI_shr_cb with Hshr_cells_cb
  icases (shrValCellsN_const_iff hshr_sym).mp $$ Hshr_cells_cb with Hshr_N_cb
  pl_steps_later
  try dsimp only [EctxItem.valExprs, List.map, List.nil_append]
  try rw [show (a_r.shift 1).shift 0 = a_r.shift 1 by cases a_r; rfl]
  let F_cb := PosFrac.const q_cb
  let i_cb : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
    { fnName := cbName
      fd := cbDecl
      hfd := hfind_cb_decl
      arg_pls := [[.ptr (a_r.shift 1)], vs_env]
      arg_llbcs := [.borrowShr ℓ_v, v_env]
      arg_hvs := [toDataValD (eraseTyData (toSymbolicTy τ)) z_enter,
        toDataVal (toSymbolicTy τ_env) env]
      shrArgs := (0, ℓ_v, F_cb, u_shr) :: shr_env
      hlen_pls := by rw [hcb_params]; rfl
      Φ_fail := Φ_fail_cb
      Ψ_itree := fun out =>
        wpWithFail (MSpecs γt) E Φ_fail_cb
          (match out with
          | .inr _ => ITree.abort
          | .inl (hv_ret, _) =>
            match LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
            | none => ITree.ub
            | some r_ret =>
              ITree.bind
                (SpecE.call "refcell" "borrow_exit" [.adt "RefCell" (.nat rcid), .int (depth : Int)]
                  (.data .unit) (some (1, .bot τ)))
                fun _ => .ret r_ret)
          (fun r_ret => i.Ψ_itree
            (.inl (wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
              (cast h_ret r_ret)))) }
  rw [show [Expr.val (RtVal.val [.ptr (a_r.shift 1)]), Expr.val (RtVal.val vs_env)] =
      EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env] from rfl]
  ihave Hcb_lwp : LLBC.Iris.LWP γt (Expr.call cbName (EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env]))
      st E (funSpecPost γt E i_cb) $$ [Hown_env Htoks_env Hshr_N_cb Hwp_cb]
  · ihave Hall' :
        (∀ i' : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg,
          funSpecPre γt E lp.fnEnv i' -∗
            LLBC.Iris.LWP γt (Expr.call i'.fnName (EctxItem.valExprs i'.arg_pls)) st E (funSpecPost γt E i')) $$ []
    · unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.LAllFnSpecs
        LLBCSharp.IrisWP.funSpecFn LLBCSharp.IrisWP.funSpecArgs
      iexact Hall
    iapply Hall' $$ %i_cb
    unfold funSpecPre
    dsimp only [i_cb]
    iexists cbSem
    isplitl []
    · ipureintro
      refine ⟨hfind_cb_sem, by rw [hcb_params]; rfl, by rw [hcb_params]; rfl, ?_, ?_⟩
      · rw [hcb_params]
        dsimp only [refcellBorrowCbSigOf, LLBC.FunSig.toSymbolicStub, List.map, toSymbolicTy]
        refine List.Forall₂.cons (.shr hτ_borrows) (List.Forall₂.cons htm₁ .nil)
      · rw [hcb_params]
        simp only [refcellBorrowCbSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, llbcShrLeaves]
        refine LLBCSharp.IrisWP.ShrTokMatch.cons_noNested
          (LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hτ_borrows) ?_ hshr_env
        refine ⟨rfl, rfl, ?_, hshr_sz⟩
        simp only [hτ_borrows, Bool.false_eq_true, ↓reduceIte]
        exact hshr_sym_z
    isplitl [Hown_env]
    · rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_nil_left,
        (BigSepL.bigSepL_cons).to_eq, (BigSepL.bigSepL_cons).to_eq,
        (BigSepL.bigSepL_nil).to_eq, (_root_.Iris.BI.sep_emp).to_eq]
      dsimp only [Prod.fst, Prod.snd]
      isplitl []
      · isplitl []
        · ipureintro; rfl
        · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          isplitl []
          · iexists (a_r.shift 1)
            isplitl []
            · iexact Haddr_v
            · ipureintro; rfl
          · ipureintro; trivial
      · isplitl []
        · ipureintro; exact his_env
        · iexact Hown_env
    isplitl [Hshr_N_cb Htoks_env]
    · dsimp only [List.map, rawShrTokBag, rawShrTok]
      isplitl [Hshr_N_cb]
      · iexists (a_r.shift 1)
        isplitl [Hshr_N_cb]
        · unfold shrLoanTokFrac
          iexists (a_r.shift 1); iframe Haddr_v Hshr_N_cb
        · iexact Haddr_v
      · iexact Htoks_env
    · iintro !>
      dsimp only [wpMWithFail, i_cb]
      rw [hms_eq, ← wpWithFail_bind_eq, toDataVal_dataToEraseTy]
      iexact Hwp_cb
  ihave Hcb_wp : WP (Expr.call cbName (EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env]))
      @ st; E {{ w, LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i_cb w }} $$ [Hcb_lwp Hth]
  · irevert Hcb_lwp; unfold LLBC.Iris.LWP; iintro Hcb_lwp; iapply Hcb_lwp $$ Hth
  iapply (wp_wand
    (Φ := fun w => iprop(LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i_cb w))) $$ Hcb_wp
  iintro %w ⟨Hth', Hw⟩
  have hmut_cb : cbDecl.hasNonStaticMutSignature = Bool.false :=
    hasNonStaticMutSignature_false_of_hasMutSignature_false (by
      have hτ_nb : (toSymbolicTy τ).hasMutBorrows = Bool.false :=
        hasMutBorrows_eq_false_of_hasBorrows_false hτ_borrows
      unfold LLBCSharp.FunDecl.hasMutSignature
      rw [hcb_emitBack, hcb_params, hcb_retTy]
      simp [refcellBorrowCbSigOf, LLBC.FunSig.toSymbolicStub,
        toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, hτ_nb, hnb_env, hnb_ret])
  cases w with
  | eff eff =>
    cases eff with
    | panic =>
      irevert Hw
      dsimp only [funSpecPost, i_cb]
      simp only [hmut_cb, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨%panicBacks, %_, HΨ_p, _⟩
      rw [show (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩])).store (Expr.val (RtVal.eff .panic)) =
          (EctxItem.storeR (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩]))).fillItem
            (Expr.val (RtVal.eff .panic)) from rfl]
      iapply (wp_bubble_eff (Ki := .storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))) rfl)
      iintro !>
      iapply PL.Iris.wp_onUnwind_panic
      iintro !>
      iapply PL.Iris.wp_val
      iintro !>
      iapply PL.Iris.wp_callWrap_abort
      iintro !>
      dsimp only [funSpecPost]
      isplitl [Hth']
      · iexact Hth'
      · imod HΨ_p with HΨ_p
        irevert HΨ_p
        rw [wpWithFail_abort, hfail_abort]
        iintro HΨ_p
        iexact HΨ_p
    | abort =>
      dsimp only [funSpecPost, i_cb]
      rw [show (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩])).store (Expr.val (RtVal.eff .abort)) =
          (EctxItem.storeR (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩]))).fillItem
            (Expr.val (RtVal.eff .abort)) from rfl]
      iapply (wp_bubble_eff (Ki := .storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))) rfl)
      iintro !>
      iapply (PL.Iris.wp_onUnwind_bubble (by nofun))
      iintro !>
      iintro !>
      iapply PL.Iris.wp_callWrap_abort
      iintro !>
      dsimp only [funSpecPost]
      isplitl [Hth']
      · iexact Hth'
      · irevert Hw; rw [hfail_abort]; iintro Hw; iexact Hw
    | _ =>
      irevert Hw; dsimp only [funSpecPost]; iintro Hw
      iexfalso; iexact Hw
  | val vs_ret =>
      have hnoproj_cb : cbDecl.hasProjSig = Bool.false := by
        unfold LLBCSharp.FunDecl.hasProjSig
        rw [hcb_params, hcb_retTy]
        dsimp only [refcellBorrowCbSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.hasProjTy, List.isEmpty, List.map, List.any]
        rw [hnp_ret, hτ_borrows, hnp_env]
        rfl
      irevert Hw
      dsimp only [funSpecPost, i_cb]
      rw [hcb_emitBack, Bool.not_false, hmut_cb, hnoproj_cb, hcb_params, hcb_retTy, hcb_regions]
      dsimp only [refcellBorrowCbSigOf, LLBC.FunSig.toSymbolicStub, List.map, toSymbolicTy]
      simp only [Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons]
      iintro ⟨%v_ret_llbc, %hv_ret, %backHVs_cb, %shrRets_cb,
        ⟨%hlen_ret, %his_ret, %hloan_ret, %hsz_ret, %htm_ret, %hlen_backs_cb, %hshr_ret⟩,
        Hown_ret, Htoks_ret, HΨ_cb, Habs_cb⟩
      have hne_ret : vs_ret ≠ [] := by
        have := τ_ret.sizeof_pos
        intro h; subst h; simp only [toSymbolicTy_sizeof_eq, List.length_nil] at hlen_ret
        omega
      have hne_bot_ret : List.replicate τ_ret.sizeof PL.Cell.bot ≠ [] := by
        have := τ_ret.sizeof_pos
        intro h; have h0 := congrArg List.length h; simp at h0; omega
      have hlen_bot_ret : vs_ret.length = (List.replicate τ_ret.sizeof PL.Cell.bot).length := by
        simpa [toSymbolicTy_sizeof_eq] using hlen_ret
      have hlen_ret' : vs_ret.length = τ_ret.sizeof := by
        simpa [toSymbolicTy_sizeof_eq] using hlen_ret
      have hno0_shr_ret : ∀ x ∈ shrRets_cb, x.1 ≠ 0 :=
        shrTokMatch_not_region_of_symTyHasRegion_false hno0_ret htm_ret hshr_ret
      obtain ⟨r_ret, hof_ret⟩ := ofDataVal_exists_of_tyMatchesLLBC htm_ret hshr_ret
      -- Extract `ConcreteAbsInterpG` at region `0` to reclaim `rawShrTok` for `ℓ_v`
      icases BigSepL.bigSepL_cons.mp $$ Habs_cb with ⟨Habs0, Habs_tail⟩
      have hloans0 : llbcLoansAt 0 (toSymbolicTy τ_ret) v_ret_llbc = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret v_ret_llbc
      have hloans_arg0 : llbcLoansAt 0 (.ref 0 (toSymbolicTy τ)) (.borrowShr ℓ_v) = [] := rfl
      have hloans_env0 : llbcLoansAt 0 (toSymbolicTy τ_env) v_env = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env v_env
      have hshrIn0 : shrTokAt 0 shrRets_cb = [] := shrTokAt_eq_nil_of_forall hno0_shr_ret
      have hshrOut0 : shrTokAt 0 ((0, ℓ_v, F_cb, u_shr) :: shr_env) =
          [(ℓ_v, F_cb.toShrFrac, u_shr)] := by
        rw [shrTokAt_cons_eq (x := (0, ℓ_v, F_cb, u_shr)) rfl, shrTokAt_eq_nil_of_forall hno0_shr_env]
      irevert Habs0
      simp only [hloans0, List.zip_nil_left, List.flatMap_cons,
        List.flatMap_nil, hloans_arg0, hloans_env0, List.append_nil, hshrIn0, hshrOut0]
      dsimp only [ConcreteAbsInterpG]
      iintro H_abs0
      ihave Hshr_rel0 :
          (⌜true = true⌝ -∗
            rawShrTokBag γt [] ={E}=∗ rawShrTokBag γt [(ℓ_v, F_cb.toShrFrac, u_shr)]) $$ [H_abs0]
      · iapply _root_.Iris.BI.and_elim_l; iexact H_abs0
      -- Run `store` of `vs_ret` into `retBlock` (`wp_store`)
      iapply (wp_store hne_bot_ret hlen_bot_ret) $$ Hret_sl
      iintro !> Hret_sl'
      iapply PL.Iris.wp_onUnwind_val
      iintro !>
      dsimp only
      iintro !>
      -- Step into `rest_exit`: unpack `HΨ_cb` and recover `I_T.shr` for `ℓ_v` + `borrow_exit`
      iapply _root_.Iris.fupd_wp
      imod HΨ_cb with Hwp_exit
      irevert Hwp_exit
      rw [hof_ret]
      dsimp only [SpecE.call]
      rw [wpWithFail_bind_eq]
      iintro Hwp_exit
      imod (wpWith_refcell_unpack hm'
          { domain := "refcell", op := "borrow_exit",
            args := [.adt "RefCell" (.nat rcid), .int (depth : Int)],
            extra := some (1, .bot τ), ret := .data .unit } rfl _
          { Idx := Nat × LLBCSharp.DataVal
            Pre := fun ⟨depth_after, hv⟩ => iprop(⌜(depth_after : Int) = (depth : Int)⌝ ∗
              refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth_after + 1))
            Post := fun ⟨depth_after, hv⟩ _ =>
              refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth_after) }
          rfl) $$ Hwp_exit with ⟨%idx_exit, ⟨%hdep_eq, Hm_exit_arg⟩, Hpost_exit⟩
      rcases idx_exit with ⟨depth_after, hv_exit⟩
      have hda : depth_after = depth := by omega
      subst depth_after
      ihave Hshr_v_back :
          (|={E}=> rawShrTokBag γt [(ℓ_v, F_cb.toShrFrac, u_shr)]) $$ [Hshr_rel0]
      · iapply Hshr_rel0 $$ [//]
        simp only [rawShrTokBag]; ipureintro; trivial
      imod Hshr_v_back with Hshr_v_back
      irevert Hshr_v_back
      simp only [rawShrTokBag, rawShrTok, shrLoanTokFrac]
      iintro ⟨⟨%a_v', ⟨%a_v'', #Haddr_v', Hshr_N_cb'⟩, _⟩, _⟩
      icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_v Haddr_v' with %ha_v_eq
      subst ha_v_eq
      icases (shrValCellsN_const_iff hshr_sym).mpr $$ Hshr_N_cb' with Hshr_cells_cb'
      icases (LLBC.Iris.evalTySem_shr_iff_shrValCells hplain_shr).mpr $$ Hshr_cells_cb' with HI_shr_cb'
      -- Open `NaCInv` BEFORE `wp_load_cell Hbr_c'` in `flag := (*r)[0]` to strip `▷ P_refcell`!
      ihave Hona' : LLBC.Iris.NaCInv.own (GF := GF) γ_na (q_r.half + q_r.half) $$ [Hona]
      · rw [_root_.Iris.Qp.half_add_half]; iexact Hona
      icases (Fractional.fractional (Φ := fun q => LLBC.Iris.NaCInv.own (GF := GF) γ_na q)
          q_r.half q_r.half).mp $$ Hona' with ⟨Hona1, Hona2⟩
      irevert Hth'
      unfold LLBC.Iris.LLBCThread
      iintro ⟨%Ω', %hΩ'_wf, Hloc', Hcells', HnaPool'⟩
      imod (LLBC.Iris.NaCInv.acc (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)
          (CoPset.subseteq_top)) $$ Hna Hona1 HnaPool' with ⟨Hlat, HnaPool_open, Hclose_na⟩
      imodintro
      pl_step
      repeat pl_bind
      iapply PL.Iris.wp_load_cell $$ Hbr_c
      iintro !> Hbr_c''
      dsimp only [PL.Iris.EctxItem.fillItem]
      iapply _root_.Iris.fupd_wp
      irevert Hlat
      unfold P_refcell
      iintro Hlat
      icases Hlat with (Hidle | Hmut | Hread)
      · icases Hidle with ⟨%v_i, %hv_i, %q_i, -, -, -, Hmauth_i, -⟩
        icases refCellModel_agree $$ Hm_exit_arg Hmauth_i with %hbad
        injection hbad with _ hbad_z
        exact absurd hbad_z (by omega)
      · icases Hmut with ⟨%hv_m, -, -, Hmauth_m, -⟩
        icases refCellModel_agree $$ Hm_exit_arg Hmauth_m with %hbad
        injection hbad with _ hbad_z
        exact absurd hbad_z (by omega)
      · letI : Inhabited _root_.Iris.Qp := ⟨1⟩
        letI : Inhabited LLBC.Val := ⟨.lit (.int 0)⟩
        letI : Inhabited LLBCSharp.DataVal := ⟨.unit⟩
        icases Hread with ⟨%guards, Hread⟩
        icases Hread with ⟨%sg, Hread⟩
        icases Hread with ⟨%q_rem, Hread⟩
        icases Hread with ⟨%q_fp, Hread⟩
        icases Hread with ⟨%u_shr_inv, Hread⟩
        icases Hread with ⟨%hv_inv, ⟨%hnd, %hne_g, %hsum, %hq_tot, %hplain_inv⟩,
          Hff_inv, HI_shr_inv, Hrd_inv, Hmauth_inv, Hof_inv, Hpk_inv, Hfv_none, Hpkv_half, Hov_half⟩
        icases refCellModel_agree $$ Hm_exit_arg Hmauth_inv with %heq_ex
        injection heq_ex with hhv_ex hdep_ex
        subst hhv_ex
        have hlen_g : guards.length = depth + 1 := by omega
        icases _root_.Iris.ghost_map_lookup $$ Hrd_inv Hreader with %hlook_g
        have hmem_pair := (guardsToMap_get?_iff u_shr_inv guards hnd g_new (q_cb, u_shr)).mp hlook_g
        have hmem_g : (g_new, q_cb) ∈ guards := hmem_pair.1
        have hu_eq : u_shr = u_shr_inv := hmem_pair.2
        subst hu_eq
        imod (_root_.Iris.ghost_map_delete (K := Nat) (V := _root_.Iris.Qp × LLBC.Val) g_new) $$
          Hrd_inv Hreader with Hrd_del
        irevert Hrd_del
        rw [guardsToMap_delete_eq u_shr guards hnd g_new]
        iintro Hrd_del
        cases depth with
        | zero =>
          have hq_cb_half : q_cb = (1 : _root_.Iris.Qp).half := hq_zero rfl
          subst hq_cb_half
          simp only [↓reduceIte]
          icases Hexit_tok with ⟨Hpk_g, Hof_g, Hov_g⟩
          icases refCellPark_agree $$ Hpk_inv Hpk_g with ⟨⟨_, %hq_fp_eq⟩, Hpk_inv, Hpk_g⟩
          subst hq_fp_eq
          have hsg_cases := qSumGuards_erase hnd hmem_g hsum
          have hnil_flt : guards.filter (fun p => p.1 != g_new) = [] ∧ sg = (1 : _root_.Iris.Qp).half := by
            rcases hsg_cases with h | ⟨sg', hne', -, -⟩
            · exact h
            · exfalso
              have hlen_flt := length_filter_erase_of_nodup guards hnd hmem_g
              have : (guards.filter (fun p => p.1 != g_new)).length = 0 := by omega
              exact hne' (List.length_eq_zero_iff.mp this)
          rcases hnil_flt with ⟨hflt_nil, hsg_val⟩
          subst hsg_val
          irevert Hrd_del
          rw [hflt_nil]
          iintro Hrd_del
          have hq_rem_half : q_rem = (1 : _root_.Iris.Qp).half := by
            apply Subtype.ext
            have hv1 : q_rem.val + ((1 : _root_.Iris.Qp).half).val = 1 :=
              congrArg (fun x : _root_.Iris.Qp => x.val) hq_tot
            have hv2 : ((1 : _root_.Iris.Qp).half).val + ((1 : _root_.Iris.Qp).half).val = 1 :=
              congrArg (fun x : _root_.Iris.Qp => x.val) (_root_.Iris.Qp.half_add_half 1)
            grind
          subst hq_rem_half
          ihave HI_shr_1 : (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).shr γt 1
              (a_r.shift 1) u_shr $$ [HI_shr_inv HI_shr_cb']
          · have hfr :
                ((LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).shr γt
                    (1 : _root_.Iris.Qp).half (a_r.shift 1) u_shr ∗
                  (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).shr γt
                    (1 : _root_.Iris.Qp).half (a_r.shift 1) u_shr) ⊢
                (LLBC.Iris.evalTySem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).shr γt 1 (a_r.shift 1) u_shr := by
              have hc := ((LLBC.Iris.evalTySem (hlc := hlc) (GF := GF)
                (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) τ).fractional_shr γt (a_r.shift 1) u_shr).fractional
                (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half |>.mpr
              rw [_root_.Iris.Qp.half_add_half] at hc
              exact hc
            iapply hfr
            iframe HI_shr_inv HI_shr_cb'
          imod ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).unshare hsub) $$ HI_shr_1 with
            ⟨%v_own, %vs_new, ⟨%hrel_new, %his_new, %hloan_new, %hnoShr_new⟩, Hsl_v_new, HI_new⟩
          have hplain_new : LLBC.OwnPlainValTyLLBC τ v_own hv_exit :=
            (LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy hrel_new).mpr hplain_inv
          icases (_root_.Iris.BI.persistent_entails_left
              ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).own_wf γt v_own vs_new)) $$ HI_new with
            ⟨HI_new, ⟨%hlen_vs_new, _⟩⟩
          have hlen_vs_new' : vs_new.length = τ.sizeof :=
            hlen_vs_new.trans hplain_new.sizeof_eq
          imod (LLBC.Iris.pcell_checkin
              (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub)
              (vs' := vs_new)) $$ Hcv [] Hsl_v_new Hfv_none Hpkv_half Hov_half with
            ⟨Hfv_new, Hov_1⟩
          · ipureintro; exact hlen_vs_new'
          ihave Hpk_full : refCellPark (GF := GF) γ_pk 1 q_r.half $$ [Hpk_inv Hpk_g]
          · have hc := refCellPark_combine (GF := GF) (γ_pk := γ_pk)
              (q_f1 := (1 : _root_.Iris.Qp).half) (q_f2 := (1 : _root_.Iris.Qp).half) (q_p := q_r.half)
            rw [_root_.Iris.Qp.half_add_half] at hc
            iapply hc; iframe Hpk_inv Hpk_g
          icombine_half Hov_1 Hov_g as Hov_full
          imod (LLBC.Iris.pcell_checkout
              (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
              Hcf Hof_inv Hff_inv with ⟨%_, Hsl_f, Hff_none, Hpkf_half, Hof_half⟩
          have hlen_g1 : (guards.length : Int) = 1 := by omega
          irevert Hsl_f; rw [hlen_g1]; iintro Hsl_f
          imodintro
          icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int 1))).mp $$ Hsl_f with Har_c
          ihave Hret_sz_hold : iprop(True ∗ (retBlock ↦sz τ_ret.sizeof)) $$ [Hret_sz]
          · isplitl []; · ipureintro; trivial
            · iexact Hret_sz
          pl_steps_later
          dsimp only [PL.PLVal.int]
          pl_steps_later
          irevert Hbn; rw [show (1 : Int) - 1 = 0 by decide]; iintro Hbn
          irevert Henv_sz; rw [← hlen_env]; iintro Henv_sz
          ihave Hsl_f' : (a_r ↦slice [.lit (.int 0)]) $$ [Har_c]
          · iapply (pointsToSlice_singleton a_r (.own 1) (.lit (.int 0))).mpr; iexact Har_c
          icases Hret_sz_hold with ⟨_, Hret_sz⟩
          iapply _root_.Iris.wp_fupd
          pl_steps
          imod (LLBC.Iris.pcell_checkin
              (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
              (vs' := [.lit (.int 0)])) $$ Hcf [] Hsl_f' Hff_none Hpkf_half Hof_half with
            ⟨Hff_new, Hof1'⟩
          · ipureintro; rfl
          ihave Hof_full' : _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q_r $$ [Hof1' Hof_g]
          · have hc := (Fractional.fractional (Φ := fun q => _root_.Iris.CancelableInvariant.own (GF := GF) γ_sh_f q)
                q_r.half q_r.half).mpr
            rw [_root_.Iris.Qp.half_add_half] at hc
            iapply hc; iframe Hof1' Hof_g
          imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_exit, 0)) $$
              Hm_exit_arg Hmauth_inv with ⟨Hm_ret, Hmauth_new⟩
          ispecialize Hpost_exit $$ %() [Hm_ret]
          · iexact Hm_ret
          imod Hpost_exit with Hwp_ret
          irevert Hwp_ret
          rw [wpWithFail_ret]
          iintro HΨ_fin
          imod Hclose_na $$ [Hff_new Hfv_new HI_new Hmauth_new Hrd_del Hpk_full HnaPool_open] with
            ⟨Hona1', HnaPool_fin⟩
          · iframe HnaPool_open
            inext
            ileft
            iexists v_own, hv_exit, q_r.half
            isplitl []; · ipureintro; exact hplain_new
            isplitl [Hff_new]; · iexact Hff_new
            isplitl [Hfv_new HI_new]
            · unfold cellInnerPerm; iexists vs_new; iframe Hfv_new HI_new
            isplitl [Hmauth_new]; · iexact Hmauth_new
            isplitl [Hrd_del]; · dsimp only [guardsToMap]; iexact Hrd_del
            · iexact Hpk_full
          icombine_half Hona1' Hona2 as Hona_full
          ihave Hshr_r_back : LLBC.Iris.shrLoanTok (GF := GF) γt ℓ_r q_r u_r $$
              [Hof_full' Hov_full Hona_full]
          · unfold LLBC.Iris.shrLoanTok
            iexists a_r; iframe Haddr_r
            rw [hu_r_eq]
            dsimp only [LLBC.Iris.shrValCells]
            rw [hrc_adt τ]
            dsimp only [refCellSemAdtEntry]
            unfold refCellAdtShr P_refcell
            iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
            isplitl []
            · ipureintro; refine ⟨rfl, haux_r_eq, fun h => ?_⟩
              exact @LLBC.Iris.evalTySem_send hlc GF _ τ h
            iframe Hcf Hof_full' Hcv Hov_full Hna Hona_full
          ihave Hraw_r : rawShrTok (GF := GF) γt ℓ_r F_r.toShrFrac u_r $$ [Hrest_r Hshr_r_back]
          · unfold rawShrTok shrLoanTokFrac; iapply Hrest_r $$ Hshr_r_back
          imod HΨ_fin with HΨ_fin
          ihave HΨ_fin' : i.Ψ_itree
              (.inl (wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
                (cast h_ret r_ret))) $$ [HΨ_fin]
          · dsimp only [LLBC.FunSig.toSymbolicStub]; iexact HΨ_fin
          imodintro
          isplitl [Hloc' Hcells' HnaPool_fin]
          · iexists Ω'; isplitl []; · ipureintro; exact hΩ'_wf
            · iframe Hloc' Hcells' HnaPool_fin
          have hpack := refcell_with_borrow_pack_post (γt := γt) (E := E) τ τ_env τ_ret rs_env hnb_τ hnb_env hnb_ret
              hnp_env hnp_ret hno0_env hno0_ret hrs_nd name hi_fd h_ret hshr_eq harg_llbc_eq
              hno0_shr_env ℓ_v F_cb u_shr vs_ret v_ret_llbc hv_ret shrRets_cb
              hlen_ret' his_ret hloan_ret hsz_ret htm_ret hshr_ret hno0_shr_ret r_ret hof_ret
          dsimp only [funSpecPost, ConcreteAbsInterpG] at hpack
          iapply hpack $$ Hraw_r Hown_ret Htoks_ret HΨ_fin' Habs_tail
        | succ d =>
          have hne_d1 : (d + 1 = 0) = False := by simp
          irevert Hexit_tok
          simp only [hne_d1, ↓reduceIte]
          iintro ⟨Hof_g, Hov_g⟩
          have hsg_cases := qSumGuards_erase hnd hmem_g hsum
          obtain ⟨sg', hne', hsum', hsg_eq⟩ :
              ∃ sg', guards.filter (fun p => p.1 != g_new) ≠ [] ∧
                qSumGuards (guards.filter (fun p => p.1 != g_new)) = some sg' ∧ sg = q_cb + sg' := by
            rcases hsg_cases with ⟨h_nil, -⟩ | hres
            · exfalso
              have hlen_flt := length_filter_erase_of_nodup guards hnd hmem_g
              rw [h_nil, List.length_nil] at hlen_flt; omega
            · exact hres
          have hq_tot' : (q_rem + q_cb) + sg' = 1 := by
            apply Subtype.ext
            have h1 := congrArg (fun x : _root_.Iris.Qp => x.val) hq_tot
            have h2 := congrArg (fun x : _root_.Iris.Qp => x.val) hsg_eq
            change q_rem.val + sg.val = 1 at h1
            change sg.val = q_cb.val + sg'.val at h2
            change (q_rem.val + q_cb.val) + sg'.val = 1
            grind
          have hlen_flt_eq : ((guards.filter (fun p => p.1 != g_new)).length : Int) = (d + 1 : Int) := by
            have hlen_flt := length_filter_erase_of_nodup guards hnd hmem_g
            omega
          ihave HI_shr' : (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).shr γt (q_rem + q_cb)
              (a_r.shift 1) u_shr $$ [HI_shr_inv HI_shr_cb']
          · iapply ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).fractional_shr γt
              (a_r.shift 1) u_shr).fractional q_rem q_cb |>.mpr
            iframe HI_shr_inv HI_shr_cb'
          isplit_half Hof_g with Hof1 Hof2
          imod (LLBC.Iris.pcell_checkout
              (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
              Hcf Hof1 Hff_inv with ⟨%_, Hsl_f, Hff_none, Hpkf_half, Hof_half⟩
          have hlen_gd2 : (guards.length : Int) = ((d : Int) + 2) := by omega
          irevert Hsl_f; rw [hlen_gd2]; iintro Hsl_f
          imodintro
          icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int ((d : Int) + 2)))).mp $$ Hsl_f with Har_c
          ihave Hret_sz_hold : iprop(True ∗ (retBlock ↦sz τ_ret.sizeof)) $$ [Hret_sz]
          · isplitl []; · ipureintro; trivial
            · iexact Hret_sz
          pl_steps_later
          dsimp only [PL.PLVal.int]
          pl_steps_later
          irevert Henv_sz; rw [← hlen_env]; iintro Henv_sz
          have hsub_eq : ((d : Int) + 2) - 1 = ((guards.filter (fun p => p.1 != g_new)).length : Int) := by
            omega
          irevert Har_c; rw [hsub_eq]; iintro Har_c
          ihave Hsl_f' : (a_r ↦slice [.lit (.int (guards.filter (fun p => p.1 != g_new)).length)]) $$ [Har_c]
          · iapply (pointsToSlice_singleton a_r (.own 1)
              (.lit (.int (guards.filter (fun p => p.1 != g_new)).length))).mpr; iexact Har_c
          icases Hret_sz_hold with ⟨_, Hret_sz⟩
          iapply _root_.Iris.wp_fupd
          pl_steps
          imod (LLBC.Iris.pcell_checkin
              (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
              (vs' := [.lit (.int (guards.filter (fun p => p.1 != g_new)).length)])) $$
              Hcf [] Hsl_f' Hff_none Hpkf_half Hof_half with ⟨Hff_new, Hof1'⟩
          · ipureintro; rfl
          icombine_half Hof1' Hof2 as Hof_full'
          imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_exit, ((d + 1 : Nat) : Int))) $$
              Hm_exit_arg Hmauth_inv with ⟨Hm_ret, Hmauth_new⟩
          ispecialize Hpost_exit $$ %() [Hm_ret]
          · iexact Hm_ret
          imod Hpost_exit with Hwp_ret
          irevert Hwp_ret
          rw [wpWithFail_ret]
          iintro HΨ_fin
          have hflt_m : ((d + 1 : Nat) : Int) = ((guards.filter (fun p => p.1 != g_new)).length : Int) := by
            omega
          irevert Hmauth_new; rw [hflt_m]; iintro Hmauth_new
          imod Hclose_na $$ [Hff_new HI_shr' Hrd_del Hmauth_new Hof_inv Hpk_inv
              Hfv_none Hpkv_half Hov_half HnaPool_open] with ⟨Hona1', HnaPool_fin⟩
          · iframe HnaPool_open
            inext
            iright; iright
            iexists (guards.filter (fun p => p.1 != g_new)), sg', (q_rem + q_cb), q_fp, u_shr, hv_exit
            isplitl []
            · ipureintro; exact ⟨nodup_map_fst_filter guards g_new hnd, hne', hsum', hq_tot', hplain_inv⟩
            iframe Hff_new HI_shr' Hrd_del Hmauth_new Hof_inv Hpk_inv Hfv_none Hpkv_half Hov_half
          icombine_half Hona1' Hona2 as Hona_full
          ihave Hshr_r_back : LLBC.Iris.shrLoanTok (GF := GF) γt ℓ_r q_r u_r $$
              [Hof_full' Hov_g Hona_full]
          · unfold LLBC.Iris.shrLoanTok
            iexists a_r; iframe Haddr_r
            rw [hu_r_eq]
            dsimp only [LLBC.Iris.shrValCells]
            rw [hrc_adt τ]
            dsimp only [refCellSemAdtEntry]
            unfold refCellAdtShr P_refcell
            iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
            isplitl []
            · ipureintro; refine ⟨rfl, haux_r_eq, fun h => ?_⟩
              exact @LLBC.Iris.evalTySem_send hlc GF _ τ h
            iframe Hcf Hof_full' Hcv Hov_g Hna Hona_full
          ihave Hraw_r : rawShrTok (GF := GF) γt ℓ_r F_r.toShrFrac u_r $$ [Hrest_r Hshr_r_back]
          · unfold rawShrTok shrLoanTokFrac; iapply Hrest_r $$ Hshr_r_back
          imod HΨ_fin with HΨ_fin
          ihave HΨ_fin' : i.Ψ_itree
              (.inl (wrapReturnData (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
                (cast h_ret r_ret))) $$ [HΨ_fin]
          · dsimp only [LLBC.FunSig.toSymbolicStub]; iexact HΨ_fin
          imodintro
          isplitl [Hloc' Hcells' HnaPool_fin]
          · iexists Ω'; isplitl []; · ipureintro; exact hΩ'_wf
            · iframe Hloc' Hcells' HnaPool_fin
          have hpack := refcell_with_borrow_pack_post (γt := γt) (E := E) τ τ_env τ_ret rs_env hnb_τ hnb_env hnb_ret
              hnp_env hnp_ret hno0_env hno0_ret hrs_nd name hi_fd h_ret hshr_eq harg_llbc_eq
              hno0_shr_env ℓ_v F_cb u_shr vs_ret v_ret_llbc hv_ret shrRets_cb
              hlen_ret' his_ret hloan_ret hsz_ret htm_ret hshr_ret hno0_shr_ret r_ret hof_ret
          dsimp only [funSpecPost, ConcreteAbsInterpG] at hpack
          iapply hpack $$ Hraw_r Hown_ret Htoks_ret HΨ_fin' Habs_tail

theorem refcellWithBorrow_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    {cbSem : LLBCSharp.FnSem SpecE} {name cbName : String}
    (hfind_sem : lp.fnEnv name =
      some (refcellWithBorrowExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName hnb_τ).fSem)
    {cbDecl : LLBCSharp.FunDecl}
    (hfind_cb_decl : lp.toSymbolicProg.findFun? cbName = some cbDecl)
    (hcb_regions : cbDecl.regions = (refcellBorrowCbSigOf τ τ_env τ_ret rs_env cbName).regions)
    (hcb_params : cbDecl.params = (refcellBorrowCbSigOf τ τ_env τ_ret rs_env cbName).toSymbolicStub.params)
    (hcb_retTy : cbDecl.retTy = toSymbolicTy τ_ret)
    (hcb_emitBack : cbDecl.emitBack = Bool.false)
    (hfind_cb_sem : lp.fnEnv cbName = some cbSem)
    (hnp_env : (toSymbolicTy τ_env).hasProjTy = Bool.false := by decide)
    (hnp_ret : (toSymbolicTy τ_ret).hasProjTy = Bool.false := by decide) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRefcellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp
      (refcellWithBorrowExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName hnb_τ) := by
  intro instGS hrc_adt hm
  letI := instGS
  refine externFnBodySound_of_fnLean
    (ef := refcellWithBorrowExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName hnb_τ)
    (fLean := refcellWithBorrowFnOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name hnb_τ)
    hfind_sem rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hm' : @HasRefcellMagicSpecs hlc GF instGS' (PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)) _ MSpecs :=
    hasRefcellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  dsimp only [refcellWithBorrowExternOf, ExternFun.ofFnLean,
    refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map]
    at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls; simpa [hi_fd, refcellWithBorrowSigOf] using h
  obtain ⟨vs_r, vs_env, hvs_eq⟩ : ∃ vs_r vs_env, i.arg_pls = [vs_r, vs_env] := by
    rcases hx : i.arg_pls with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v0, v1, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 2 := by simpa [refcellWithBorrowSigOf] using hl_llbc
  obtain ⟨v_r, v_env, hv_arg_eq⟩ : ∃ v_r v_env, i.arg_llbcs = [v_r, v_env] := by
    rcases hx : i.arg_llbcs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v0, v1, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rcases args with ⟨rcid, env⟩
  change Nat at rcid
  rw [hv_arg_eq, hargs_eq] at htm hshr
  dsimp only [toDataTuple, toDataVal, List.map, List.zip_cons_cons,
    List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ htm₁_cons =>
    cases htm₁_cons with
    | cons htm₁ _ =>
      cases htm₀ with
      | plain hnb_ref _ => cases hnb_ref
      | shrProj hnb_ref _ _ =>
        have hrc_nb : (LLBCSharp.Ty.adt (refCellSpec τ)).hasBorrows = Bool.false :=
          (refCellSpec_hasBorrows_eq τ).trans hnb_τ
        simp [toSymbolicTy, hrc_nb] at hnb_ref
      | @shr _ _ ℓ_r _ hnb_ref_f =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves, List.cons_append] at hshr
        obtain ⟨shr_r, shr_env, hshr_eq⟩ : ∃ x xs, i.shrArgs = x :: xs := by
          rcases hx : i.shrArgs with _ | ⟨x, xs⟩
          · rw [hx] at hshr; simp at hshr
          · exact ⟨x, xs, rfl⟩
        rw [hshr_eq] at hshr
        rcases shr_r with ⟨ρ_s, ℓ_s, F_r, u_r⟩
        have hrc_nb : (LLBCSharp.Ty.adt (refCellSpec τ)).hasBorrows = Bool.false :=
          (refCellSpec_hasBorrows_eq τ).trans hnb_τ
        have hrc_nr : (LLBCSharp.Ty.adt (refCellSpec τ)).hasRef = Bool.false := rfl
        simp only [LLBCSharp.IrisWP.ShrTokMatch_cons_cons, hrc_nb, hrc_nr,
          Bool.false_eq_true, ↓reduceIte] at hshr
        rcases hshr with ⟨rfl, hℓ_eq, hplain_r, _, hshr_env⟩
        subst ℓ_s
        · cases hplain_r with
          | @adt s_r mv_r aux_r hmv_r =>
            rw [show toModelVal (refCellSpec τ).model rcid = .nat rcid from rfl] at hshr_eq
            have hrc_adt' : HasRefCellAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) := by
              rw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; exact hrc_adt
            have hshr_env' :
                ShrTokMatch shr_env
                  (llbcShrLeaves (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env)) :=
              hshr_env
            rw [hvs_eq, hv_arg_eq, hshr_eq]
            dsimp only [refcellWithBorrowExternOf, refcellWithBorrowPLDeclOf, ExternFun.ofFnLean]
            iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
              %hframe Hret_sz Hret_sl Hblocks
            rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
            obtain ⟨b_r, b_env, rfl⟩ : ∃ b_r b_env, paramBlocks = [b_r, b_env] := by
              rcases hx : paramBlocks with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
              · rw [hx] at hlen_pb; cases hlen_pb
              · rw [hx] at hlen_pb; cases hlen_pb
              · exact ⟨b0, b1, rfl⟩
              · rw [hx] at hlen_pb; cases hlen_pb
            obtain ⟨b_flag, b_cond, b_ptrv, b_nflag, rfl⟩ :
                ∃ b0 b1 b2 b3, localBlocks' = [b0, b1, b2, b3] := by
              rcases hx : localBlocks' with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩
              · rw [hx] at hlen_lb; cases hlen_lb
              · rw [hx] at hlen_lb; cases hlen_lb
              · rw [hx] at hlen_lb; cases hlen_lb
              · rw [hx] at hlen_lb; cases hlen_lb
              · exact ⟨b0, b1, b2, b3, rfl⟩
              · rw [hx] at hlen_lb; cases hlen_lb
            have hr_env : calleeEnv "r" = some b_r := by simpa [PL.lookupVarBlock] using henv "r"
            have henv_env : calleeEnv "env" = some b_env := by simpa [PL.lookupVarBlock] using henv "env"
            have hflag_env : calleeEnv "flag" = some b_flag := by simpa [PL.lookupVarBlock] using henv "flag"
            have hcond_env : calleeEnv "cond" = some b_cond := by simpa [PL.lookupVarBlock] using henv "cond"
            have hptrv_env : calleeEnv "ptr_v" = some b_ptrv := by simpa [PL.lookupVarBlock] using henv "ptr_v"
            have hnflag_env : calleeEnv "nflag" = some b_nflag := by simpa [PL.lookupVarBlock] using henv "nflag"
            have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
            have hzip_args : [vs_r, vs_env].zip [LLBC.Val.borrowShr ℓ_r, v_env] =
                [(vs_r, LLBC.Val.borrowShr ℓ_r), (vs_env, v_env)] := rfl
            irevert Hargs; rw [hzip_args]; iintro Hargs
            icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_r⟩, Hargs_tl⟩
            icases BigSepL.bigSepL_cons.mp $$ Hargs_tl with ⟨⟨%his_env, Hown_env⟩, _⟩
            irevert Hown_r
            unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
            iintro ⟨⟨%a_r, #Haddr_r, %hvsr_eq⟩, _⟩
            subst hvsr_eq
            irevert Hown_env
            dsimp only [Prod.fst, Prod.snd]
            rw [← LLBC.Iris.HasValConcretizes.eq_def, ← LLBC.Iris.ownValCellsNoAddr.eq_def,
              show iprop(LLBC.Iris.HasValConcretizes (GF := GF) v_env vs_env ∗
                  LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_env) =
                LLBC.Iris.ownVal (GF := GF) γt v_env vs_env from rfl]
            iintro Hown_env
            have hc_len_env :
                LLBC.Iris.ownVal (GF := GF) γt v_env vs_env ⊢
                  ⌜vs_env.length = τ_env.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_env vs_env := by
              iintro H
              unfold LLBC.Iris.ownVal
              icases H with ⟨Hconcr, Hno⟩
              icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen_concr
              have hvsz : v_env.sizeof = τ_env.sizeof := by
                have h1 := tyMatchesLLBC_sizeof_eq htm₁
                rwa [toSymbolicTy_sizeof_eq] at h1
              isplitl []; · ipureintro; exact hlen_concr.trans hvsz
              · iframe Hconcr Hno
            icases hc_len_env $$ Hown_env with ⟨%hlen_env, Hown_env⟩
            irevert Htoks
            dsimp only [List.map, rawShrTokBag]
            iintro ⟨Htok_r, Htoks_env⟩
            irevert Htok_r
            dsimp only [rawShrTok]
            iintro ⟨%a_r', Hshr_f_r, _⟩
            icases shrLoanTokFrac_extract_uniform γt ℓ_r F_r
                (.adtShr (refCellSpec τ) (.nat rcid) aux_r) $$ Hshr_f_r with ⟨%q_r, Hshr_q_r, Hrest_r⟩
            irevert Hshr_q_r
            unfold LLBC.Iris.shrLoanTok
            iintro ⟨%a_r'', #Haddr_r', Hshr_cells_r⟩
            icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_r Haddr_r' with %ha_r_eq
            subst ha_r_eq
            irevert Hshr_cells_r
            dsimp only [LLBC.Iris.shrValCells]
            rw [hrc_adt' τ]
            dsimp only [refCellSemAdtEntry]
            unfold refCellAdtShr
            iintro ⟨%rcid', %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_na, %cid_f, %cid_v,
              ⟨%hmv_eq, %haux_eq, _⟩, #Hcf, Hof, #Hcv, Hov, #Hna, Hona⟩
            injection hmv_eq with hrcid_eq
            subst hrcid_eq
            irevert Hblocks
            simp only [List.zip_cons_cons, List.zip_nil_left,
              List.cons_append, List.nil_append, List.replicate, PL.Iris.ownBlocks]
            iintro ⟨Hbr_sz, Hbr_sl, Henv_sz, Henv_sl,
              Hbf_sz, Hbf_sl, Hbc_sz, Hbc_sl, Hbp_sz, Hbp_sl, Hbn_sz, Hbn_sl, _⟩
            icases (PL.Iris.pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a_r)).mp $$ Hbr_sl with Hbr_c
            icases (PL.Iris.pointsToSlice_singleton ⟨b_flag, 0⟩ (.own 1) .bot).mp $$ Hbf_sl with Hbf
            icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbc_sl with Hbc
            icases (PL.Iris.pointsToSlice_singleton ⟨b_ptrv, 0⟩ (.own 1) .bot).mp $$ Hbp_sl with Hbp
            icases (PL.Iris.pointsToSlice_singleton ⟨b_nflag, 0⟩ (.own 1) .bot).mp $$ Hbn_sl with Hbn
            have h_ret : eraseTy (toSymbolicTy τ_ret) =
                LLBCSharp.EraseReturn (E := SpecE)
                  (refcellWithBorrowSigOf τ τ_env τ_ret rs_env name).toSymbolicStub := by
              rw [LLBCSharp.EraseReturn,
                refcellWithBorrowSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret]
              simp [refcellWithBorrowSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
            irevert Hwp
            dsimp only [refcellWithBorrowFnOf]
            erw [wpWithFail_cast_ret _ h_ret]
            dsimp only [refcellWithBorrowCore, SpecE.call]
            rw [wpWithFail_bind_eq]
            iintro Hwp
            unfold LLBC.Iris.LWP
            iintro Hth
            irevert Hth
            unfold LLBC.Iris.LLBCThread
            iintro ⟨%Ω, %hΩ_wf, Hloc, Hcells, HnaPool⟩
            isplit_half Hona with Hona1 Hona2
            isplit_half Hof with Hof1 Hof2
            isplit_half Hov with Hov1 Hov2
            iapply _root_.Iris.fupd_wp
            imod (LLBC.Iris.NaCInv.acc (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)
                (CoPset.subseteq_top)) $$ Hna Hona1 HnaPool with ⟨Hlat, HnaPool_open, Hclose_na⟩
            letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
            irevert Henv_sz; rw [hlen_env]; iintro Henv_sz
            ihave #Hall' : iprop(□ LLBCSharp.IrisWP.ProgFnSpecs γt st E lp.toSymbolicProg lp.fnEnv) $$ []
            · imodintro; iapply Hall $$ []; ipureintro; exact hsub
            imodintro
            have hb_cw :
                PL.Iris.Expr.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv, b_nflag] retBlock τ_ret.sizeof
                  (PL.Iris.toRuntimeStmt calleeEnv
                    ((PL.Stmt.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                      ((PL.Stmt.assign (.var "cond")
                          (.binop .le (.copy (.var "flag")) (.lit (.int (-1))))).seq
                        (.ite (.copy (.var "cond")) .panic
                          ((PL.Stmt.assign (.var "nflag")
                              (.binop .add (.copy (.var "flag")) (.lit (.int 1)))).seq
                            ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.copy (.var "nflag")))).seq
                              ((PL.Stmt.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1))).seq
                                ((PL.Stmt.call (.var "ret") cbName
                                    [.copy (.var "ptr_v"), .copy (.var "env") τ_env.sizeof] .abort).seq
                                  ((PL.Stmt.assign (.var "flag")
                                      (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                                    ((PL.Stmt.assign (.var "nflag")
                                        (.binop .sub (.copy (.var "flag")) (.lit (.int 1)))).seq
                                      ((PL.Stmt.assign (.proj (.deref (.var "r")) 0)
                                          (.op (.copy (.var "nflag")))).seq
                                        .ret))))))))))) =
                (PL.Iris.EctxItem.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv, b_nflag] retBlock
                  τ_ret.sizeof).fillItem
                  (PL.Iris.toRuntimeStmt calleeEnv
                    ((PL.Stmt.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                      ((PL.Stmt.assign (.var "cond")
                          (.binop .le (.copy (.var "flag")) (.lit (.int (-1))))).seq
                        (.ite (.copy (.var "cond")) .panic
                          ((PL.Stmt.assign (.var "nflag")
                              (.binop .add (.copy (.var "flag")) (.lit (.int 1)))).seq
                            ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.copy (.var "nflag")))).seq
                              ((PL.Stmt.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1))).seq
                                ((PL.Stmt.call (.var "ret") cbName
                                    [.copy (.var "ptr_v"), .copy (.var "env") τ_env.sizeof] .abort).seq
                                  ((PL.Stmt.assign (.var "flag")
                                      (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                                    ((PL.Stmt.assign (.var "nflag")
                                        (.binop .sub (.copy (.var "flag")) (.lit (.int 1)))).seq
                                      ((PL.Stmt.assign (.proj (.deref (.var "r")) 0)
                                          (.op (.copy (.var "nflag")))).seq
                                        .ret))))))))))) := rfl
            pl_step
            try dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
              PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, List.map]
            rw [hr_env, hptrv_env, henv_env, hret_env, hflag_env, hcond_env, hnflag_env]
            try dsimp only
            pl_step
            repeat pl_bind
            iapply PL.Iris.wp_load_cell $$ Hbr_c
            iintro !> Hbr_c'
            dsimp only [PL.Iris.EctxItem.fillItem]
            iapply _root_.Iris.fupd_wp
            have hspec_enter :
                refcellMagicSpec (hlc := hlc) (GF := GF) γt
                  { domain := "refcell", op := "borrow_enter", args := [.adt "RefCell" (.nat rcid)],
                    extra := some (1, .bot τ),
                    ret := .optData (.pair .int (eraseTyData (toSymbolicTy τ))) } =
                some
                  { Idx := Nat × LLBCSharp.DataVal
                    Pre := fun ⟨depth, hv⟩ => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
                        LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
                      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, depth))
                    Post := fun ⟨depth, hv⟩ res =>
                      match res with
                      | none => iprop(False)
                      | some p => iprop(⌜p.1 = (depth : Int) ∧ toDataValD (eraseTyData (toSymbolicTy τ)) p.2 = hv⌝ ∗
                          refCellModel rcid (1 : _root_.Iris.Qp).half (hv, (depth : Int) + 1)) } := by
              simp only [refcellMagicSpec]
              congr 1; congr 1
              funext x res
              rcases x with ⟨d, hv⟩
              cases res <;> dsimp only <;> rfl
            imod (wpWith_refcell_unpack hm'
                { domain := "refcell", op := "borrow_enter", args := [.adt "RefCell" (.nat rcid)],
                  extra := some (1, .bot τ),
                  ret := .optData (.pair .int (eraseTyData (toSymbolicTy τ))) } rfl _
                _ hspec_enter) $$
              Hwp with ⟨%idx_enter, ⟨⟨_, %hval_spec⟩, Hmfrag⟩, Hpost_enter⟩
            rcases idx_enter with ⟨depth, hv_spec⟩
            irevert Hlat
            unfold P_refcell
            iintro Hlat
            icases Hlat with (Hidle | Hmut | Hread)
            · -- Case 1 (`flag = 0 -> 1`)
              icases Hidle with ⟨%v_old, %hv_old, %q_idle, %hplain_old, Hff, Hperm, Hmauth, Hrd, Hpk⟩
              icases refCellModel_agree $$ Hmfrag Hmauth with %heq_m
              injection heq_m with hhv_eq hdep_eq
              subst hhv_eq
              have hdepth0 : depth = 0 := by omega
              subst hdepth0
              irevert Hperm
              unfold cellInnerPerm
              iintro ⟨%vs_v, Hfv, HI_old⟩
              imod (LLBC.Iris.pcell_checkout
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub)) $$
                  Hcv Hov1 Hfv with ⟨%_, Hsl_v, Hfv_none, Hpkv_half, Hov_half⟩
              imod (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).share $$ [Hsl_v HI_old] with
                ⟨%u_shr, %hrel_shr, HI_shr_1⟩
              · iframe Hsl_v HI_old
              have hplain_shr : LLBC.ShrPlainValTyLLBC τ u_shr hv_spec :=
                (LLBC.ShareRel.ownPlainValTy_iff_shrPlainValTy hrel_shr).mp hplain_old
              ihave HI_shr_1' : (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).shr γt
                  ((1 : _root_.Iris.Qp).half + (1 : _root_.Iris.Qp).half) (a_r.shift 1) u_shr $$ [HI_shr_1]
              · rw [_root_.Iris.Qp.half_add_half]; iexact HI_shr_1
              icases ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).fractional_shr γt
                  (a_r.shift 1) u_shr).fractional
                  (1 : _root_.Iris.Qp).half (1 : _root_.Iris.Qp).half |>.mp $$
                  HI_shr_1' with ⟨HI_shr_inv, HI_shr_cb⟩
              imod (refCellPark_update (q_new := q_r.half)) $$ Hpk with ⟨Hpk_inv, Hpk_cb⟩
              have hnone_rd : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
                  (∅ : NatMapF (_root_.Iris.Qp × LLBC.Val)) (0 : _root_.Iris.GName) = none :=
                _root_.Iris.Std.LawfulPartialMap.get?_empty (M := NatMapF) (0 : _root_.Iris.GName)
              imod (_root_.Iris.ghost_map_insert (K := _root_.Iris.GName) (V := _root_.Iris.Qp × LLBC.Val)
                  0 ((1 : _root_.Iris.Qp).half, u_shr) hnone_rd) $$ Hrd with ⟨Hrd', Hreader⟩
              have hmap0 : _root_.Iris.Std.PartialMap.insert (M := NatMapF)
                  (∅ : NatMapF (_root_.Iris.Qp × LLBC.Val)) 0 ((1 : _root_.Iris.Qp).half, u_shr) =
                  guardsToMap u_shr [(0, (1 : _root_.Iris.Qp).half)] := rfl
              irevert Hrd'; rw [hmap0]; iintro Hrd'
              imod (LLBC.Iris.pcell_checkout
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
                  Hcf Hof1 Hff with ⟨%_, Hsl_f, Hff_none, Hpkf_half, Hof_half⟩
              have hplain_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_spec := by
                apply OwnPlainValTy.to_llbc.mpr; simpa [toLLBCTy_toSymbolicTy] using hplain_old
              obtain ⟨z_enter, hz_enter⟩ := exists_of_dataValHasTy hplain_sym.valHasType
              imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_spec, ((0 : Nat) : Int) + 1)) $$
                  Hmfrag Hmauth with ⟨Hm_cb, Hmauth'⟩
              ispecialize Hpost_enter $$ %(some (((0 : Nat) : Int), z_enter)) [Hm_cb]
              · isplitl []; · ipureintro; exact ⟨rfl, hz_enter⟩
                · iexact Hm_cb
              imod Hpost_enter with Hwp_after_enter
              irevert Hwp_after_enter
              dsimp only
              rw [← toDataVal_dataToEraseTy]
              iintro Hwp_cb
              imodintro
              letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
              open PL.Iris in
              icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int 0))).mp $$ Hsl_f with Har_c
              pl_step; pl_step; pl_step; pl_step
              iapply (wp_refcell_with_borrow_inc_from_cond (hn := by omega)) $$
                Hbr_c' Har_c Hbf Hbc Hbn
              iintro !> Hbr_c'' Hsl_f' Hbf'' Hbc' Hbn'
              iapply _root_.Iris.fupd_wp
              irevert Hsl_f'
              rw [show ((0 : Int) + 1) = 1 by decide]
              iintro Hsl_f'
              imod (LLBC.Iris.pcell_checkin
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
                  (vs' := [.lit (.int 1)])) $$ Hcf [] Hsl_f' Hff_none Hpkf_half Hof_half with
                ⟨Hff', Hof1'⟩
              · ipureintro; rfl
              irevert Hmauth'
              rw [show ((0 : Nat) : Int) + 1 = ([(0, (1 : _root_.Iris.Qp).half)].length : Int) by decide]
              iintro Hmauth'
              imod Hclose_na $$ [Hff' HI_shr_inv Hrd' Hmauth' Hof1' Hpk_inv Hfv_none
                  Hpkv_half Hov_half HnaPool_open] with ⟨Hona1', HnaPool'⟩
              · iframe HnaPool_open
                inext
                iright; iright
                iexists [(0, (1 : _root_.Iris.Qp).half)], (1 : _root_.Iris.Qp).half,
                  (1 : _root_.Iris.Qp).half, q_r.half, u_shr, hv_spec
                isplitl []
                · ipureintro
                  refine ⟨by decide, by nofun, rfl, _root_.Iris.Qp.half_add_half 1, hplain_shr⟩
                iframe Hff' HI_shr_inv Hrd' Hmauth' Hof1' Hpk_inv Hfv_none Hpkv_half Hov_half
              icombine_half Hona1' Hona2 as Hona_full
              imodintro
              have hcw := wp_refcell_with_borrow_cb_and_exit (st := st) hrc_adt' hm' hsub τ τ_env τ_ret rs_env
                  hnb_τ hnb_env hnb_ret hno0_env hno0_ret hrs_nd hfind_cb_decl hcb_regions hcb_params hcb_retTy hcb_emitBack hfind_cb_sem
                  hnp_env hnp_ret hi_fd
                  hshr_eq hv_arg_eq htm₁ hshr_env' his_env hlen_env rcid aux_r 0
                  γ_rd γ_pk γ_sh_f γ_sh_v γ_na cid_f cid_v rfl haux_eq a_r
                  b_r b_env b_flag b_cond b_ptrv b_nflag retBlock
                  (.lit (.int 0)) (.lit (.int 0)) .bot (.lit (.int 1))
                  hr_env henv_env hflag_env hcond_env hptrv_env hnflag_env hret_env
                  u_shr hv_spec hplain_shr z_enter hz_enter 0 (1 : _root_.Iris.Qp).half q_r (fun _ => rfl) rfl
                  (Φ_fail_cb := (refcellWithBorrowExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName hnb_τ).fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fnLeanFailPost_onAbort _ _ _)
              dsimp only [PL.Iris.EctxItem.fillItem, LLBC.Iris.LLBCThread] at hcw
              iapply hcw $$
                Hall' Haddr_r [Hrest_r] Hcf Hcv [] Hona_full [Hpk_cb Hof2 Hov2]
                Hreader HI_shr_cb Hown_env Htoks_env [Hloc Hcells HnaPool']
                Hret_sz Hret_sl Hbr_sz Hbr_c'' Henv_sz Henv_sl Hbf_sz Hbf'' Hbc_sz Hbc' Hbp_sz Hbp Hbn_sz Hbn'
                [Hwp_cb]
              · iintro Hshr_tok
                unfold rawShrTok
                iexists a_r
                isplitl [Hshr_tok Hrest_r]
                · iapply Hrest_r
                  irevert Hshr_tok
                  unfold LLBC.Iris.shrLoanTok
                  dsimp only [LLBC.Iris.shrValCells]
                  rw [hrc_adt' τ]
                  dsimp only [refCellSemAdtEntry]
                  unfold refCellAdtShr P_refcell cellInnerPerm
                  iintro $
                · iexact Haddr_r
              · unfold P_refcell cellInnerPerm; iexact Hna
              · simp only [↓reduceIte]; iframe Hpk_cb Hof2 Hov2
              · iexists Ω; isplitl []; · ipureintro; exact hΩ_wf
                · iframe Hloc Hcells HnaPool'
              · dsimp only [SpecE.call]
                iapply wpWithFail_congr $$ Hwp_cb
                ipureintro; refine ⟨rfl, HEq.rfl, rfl, rfl, rfl, funext fun _ => rfl⟩
            · -- Case 2 (`flag = -1`): refuted via `refCellModel_agree`!
              icases Hmut with ⟨%hv_m, -, -, Hmauth_m, -⟩
              icases refCellModel_agree $$ Hmfrag Hmauth_m with %hbad
              injection hbad with _ hbad_z
              exact absurd hbad_z (by omega)
            · -- Case 3 (`flag > 0 -> flag + 1`): split `I_T.shr` directly without `I_T.share`!
              letI : Inhabited _root_.Iris.Qp := ⟨1⟩
              letI : Inhabited LLBC.Val := ⟨.lit (.int 0)⟩
              letI : Inhabited LLBCSharp.DataVal := ⟨.unit⟩
              icases Hread with ⟨%guards, Hread⟩
              icases Hread with ⟨%sg, Hread⟩
              icases Hread with ⟨%q_rem, Hread⟩
              icases Hread with ⟨%q_fp, Hread⟩
              icases Hread with ⟨%u_shr, Hread⟩
              icases Hread with ⟨%hv_inv, ⟨%hnd, %hne_g, %hsum, %hq_tot, %hplain_inv⟩,
                Hff, HI_shr_inv, Hrd, Hmauth, Hof_inv, Hpk_inv, Hfv_none, Hpkv_half, Hov_half⟩
              icases refCellModel_agree $$ Hmfrag Hmauth with %heq_m
              injection heq_m with hhv_eq hdep_eq
              subst hhv_eq
              have hlen_g_pos : 1 ≤ guards.length := by
                cases guards with
                | nil => exact absurd rfl hne_g
                | cons _ _ => simp
              obtain ⟨d', hd'_eq⟩ : ∃ d', guards.length = d' + 1 := ⟨guards.length - 1, by omega⟩
              have hdepth_eq : depth = d' + 1 := by omega
              subst hdepth_eq
              ihave HI_shr_inv' : (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).shr γt
                  (q_rem.half + q_rem.half) (a_r.shift 1) u_shr $$ [HI_shr_inv]
              · rw [_root_.Iris.Qp.half_add_half]; iexact HI_shr_inv
              icases ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).fractional_shr γt
                  (a_r.shift 1) u_shr).fractional
                  q_rem.half q_rem.half |>.mp $$
                  HI_shr_inv' with ⟨HI_shr_keep, HI_shr_cb⟩
              let g_new := freshNatKey (guards.map Prod.fst)
              have hg_not_mem : g_new ∉ guards.map Prod.fst := freshNatKey_not_mem _
              have hnone_rd : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
                  (guardsToMap u_shr guards) g_new = none := by
                cases h : _root_.Iris.Std.PartialMap.get? (M := NatMapF)
                    (guardsToMap u_shr guards) g_new with
                | none => rfl
                | some p =>
                  exfalso
                  have hm := (guardsToMap_get?_iff u_shr guards hnd g_new p).mp h
                  exact hg_not_mem (List.mem_map.mpr ⟨_, hm.1, rfl⟩)
              imod (_root_.Iris.ghost_map_insert (K := _root_.Iris.GName) (V := _root_.Iris.Qp × LLBC.Val)
                  g_new (q_rem.half, u_shr) hnone_rd) $$ Hrd with ⟨Hrd', Hreader⟩
              have hmap_ins : _root_.Iris.Std.PartialMap.insert (M := NatMapF)
                  (guardsToMap u_shr guards) g_new (q_rem.half, u_shr) =
                  guardsToMap u_shr ((g_new, q_rem.half) :: guards) := rfl
              irevert Hrd'; rw [hmap_ins]; iintro Hrd'
              imod (LLBC.Iris.pcell_checkout
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
                  Hcf Hof1 Hff with ⟨%_, Hsl_f, Hff_none, Hpkf_half, Hof_half⟩
              have hplain_own_sym : ShrPlainValTy (toSymbolicTy τ) u_shr hv_spec := by
                apply ShrPlainValTy.to_llbc.mpr
                simpa [toLLBCTy_toSymbolicTy] using hplain_inv
              obtain ⟨z_enter, hz_enter⟩ := exists_of_dataValHasTy (shrPlainValTy_valHasType hplain_own_sym)
              imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_spec, ((d' + 1 : Nat) + 1 : Int))) $$
                  Hmfrag Hmauth with ⟨Hm_cb, Hmauth'⟩
              ispecialize Hpost_enter $$ %(some (((d' + 1 : Nat) : Int), z_enter)) [Hm_cb]
              · isplitl []; · ipureintro; exact ⟨rfl, hz_enter⟩
                · iexact Hm_cb
              imod Hpost_enter with Hwp_after_enter
              irevert Hwp_after_enter
              dsimp only
              rw [← toDataVal_dataToEraseTy]
              iintro Hwp_cb
              imodintro
              letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
              open PL.Iris in
              icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int (guards.length : Int)))).mp $$ Hsl_f with Har_c
              pl_step; pl_step; pl_step; pl_step
              iapply (wp_refcell_with_borrow_inc_from_cond (n := (guards.length : Int)) (hn := by omega)) $$
                Hbr_c' Har_c Hbf Hbc Hbn
              iintro !> Hbr_c'' Hsl_f' Hbf'' Hbc' Hbn'
              iapply _root_.Iris.fupd_wp
              have hinc_len : (guards.length : Int) + 1 = (((g_new, q_rem.half) :: guards).length : Int) := by
                simp
              irevert Hsl_f'; rw [hinc_len]; iintro Hsl_f'
              imod (LLBC.Iris.pcell_checkin
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
                  (vs' := [.lit (.int ((g_new, q_rem.half) :: guards).length)])) $$
                  Hcf [] Hsl_f' Hff_none Hpkf_half Hof_half with ⟨Hff', Hof1'⟩
              · ipureintro; rfl
              icombine_half Hof1' Hof2 as Hof_full
              icombine_half Hov1 Hov2 as Hov_full
              have hq_tot_new : q_rem.half + (q_rem.half + sg) = 1 := by
                apply Subtype.ext
                have h1 := congrArg (fun x : _root_.Iris.Qp => x.val) hq_tot
                have h2 := congrArg (fun x : _root_.Iris.Qp => x.val) (_root_.Iris.Qp.half_add_half q_rem)
                change q_rem.val + sg.val = 1 at h1
                change q_rem.half.val + q_rem.half.val = q_rem.val at h2
                change q_rem.half.val + (q_rem.half.val + sg.val) = 1
                grind
              have hm_len : ((d' + 1 : Nat) : Int) + 1 = (((g_new, q_rem.half) :: guards).length : Int) := by
                simp; omega
              irevert Hmauth'; rw [hm_len]; iintro Hmauth'
              imod Hclose_na $$ [Hff' HI_shr_keep Hrd' Hmauth' Hof_inv Hpk_inv
                  Hfv_none Hpkv_half Hov_half HnaPool_open] with ⟨Hona1', HnaPool'⟩
              · iframe HnaPool_open
                inext
                iright; iright
                iexists ((g_new, q_rem.half) :: guards), (q_rem.half + sg),
                  q_rem.half, q_fp, u_shr, hv_spec
                isplitl []
                · ipureintro
                  refine ⟨List.nodup_cons.mpr ⟨hg_not_mem, hnd⟩, by nofun,
                    qSumGuards_cons_ne hsum, hq_tot_new, hplain_inv⟩
                iframe Hff' HI_shr_keep Hrd' Hmauth' Hof_inv Hpk_inv Hfv_none Hpkv_half Hov_half
              icombine_half Hona1' Hona2 as Hona_full
              imodintro
              irevert Hbn'; rw [← hinc_len]; iintro Hbn'
              have hcw := wp_refcell_with_borrow_cb_and_exit (st := st) hrc_adt' hm' hsub τ τ_env τ_ret rs_env
                  hnb_τ hnb_env hnb_ret hno0_env hno0_ret hrs_nd hfind_cb_decl hcb_regions hcb_params hcb_retTy hcb_emitBack hfind_cb_sem
                  hnp_env hnp_ret hi_fd
                  hshr_eq hv_arg_eq htm₁ hshr_env' his_env hlen_env rcid aux_r (d' + 1)
                  γ_rd γ_pk γ_sh_f γ_sh_v γ_na cid_f cid_v rfl haux_eq a_r
                  b_r b_env b_flag b_cond b_ptrv b_nflag retBlock
                  (.lit (.int guards.length)) (.lit (.int 0)) .bot (.lit (.int (guards.length + 1)))
                  hr_env henv_env hflag_env hcond_env hptrv_env hnflag_env hret_env
                  u_shr hv_spec hplain_inv z_enter hz_enter g_new q_rem.half q_r
                  (fun h => by cases h) rfl
                  (Φ_fail_cb := (refcellWithBorrowExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName hnb_τ).fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fnLeanFailPost_onAbort _ _ _)
              dsimp only [PL.Iris.EctxItem.fillItem, LLBC.Iris.LLBCThread] at hcw
              iapply hcw $$
                Hall' Haddr_r [Hrest_r] Hcf Hcv [] Hona_full [Hof_full Hov_full]
                Hreader HI_shr_cb Hown_env Htoks_env [Hloc Hcells HnaPool']
                Hret_sz Hret_sl Hbr_sz Hbr_c'' Henv_sz Henv_sl Hbf_sz Hbf'' Hbc_sz Hbc' Hbp_sz Hbp Hbn_sz Hbn'
                [Hwp_cb]
              · iintro Hshr_tok
                unfold rawShrTok
                iexists a_r
                isplitl [Hshr_tok Hrest_r]
                · iapply Hrest_r
                  irevert Hshr_tok
                  unfold LLBC.Iris.shrLoanTok
                  dsimp only [LLBC.Iris.shrValCells]
                  rw [hrc_adt' τ]
                  dsimp only [refCellSemAdtEntry]
                  unfold refCellAdtShr P_refcell
                  iintro $
                · iexact Haddr_r
              · unfold P_refcell; iexact Hna
              · have hne_d1 : (d' + 1 = 0) = False := by simp
                simp only [hne_d1, ↓reduceIte]
                iframe Hof_full Hov_full
              · iexists Ω; isplitl []; · ipureintro; exact hΩ_wf
                · iframe Hloc Hcells HnaPool'
              · dsimp only [SpecE.call]
                iapply wpWithFail_congr $$ Hwp_cb
                ipureintro; refine ⟨rfl, HEq.rfl, rfl, rfl, rfl, funext fun _ => rfl⟩
          | _ => cases hmv_r

/-! #### 4. `refcell_with_borrow_mut` Soundness -/

private theorem refcell_mut_cb_tail_unitBack_absInterp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (γt : LLBC.ThreadId) (E : CoPset) (rs_env : List LLBC.RegionVar) (hrs_no0 : 0 ∉ rs_env)
    (τ_cb₀ τ_caller₀ τ_env τ_ret : LLBCSharp.Ty)
    (hnb_env : τ_env.hasMutBorrows = Bool.false) (hnb_ret : τ_ret.hasMutBorrows = Bool.false)
    (v_cb₀ v_caller₀ v_env v_ret : LLBC.Val)
    (shr_caller₀ : LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)
    (hcaller₀_r : shr_caller₀.1 = 0)
    (hloans_cb₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_cb₀ v_cb₀ = [])
    (hloans_caller₀ : ∀ r ∈ rs_env, llbcLoansAt r τ_caller₀ v_caller₀ = [])
    (shrRets : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (backs : List (BackClosure SpecE)) (hlen_b : backs.length = rs_env.length) :
    ([∗list] p ∈ rs_env.zip backs,
      ConcreteAbsInterpG γt E
        (llbcLoansAt p.1 τ_ret v_ret)
        (llbcLoansAt p.1 τ_cb₀ v_cb₀ ++ llbcLoansAt p.1 τ_env v_env)
        (shrTokAt p.1 shrRets)
        (shrTokAt p.1 shr_env)
        p.2 Bool.true) ⊢@{IProp GF}
      ([∗list] p ∈ rs_env.zip (rs_env.map fun _ => unitBackITree (Eff := SpecE)),
        ConcreteAbsInterpG γt E
          (llbcLoansAt p.1 τ_ret v_ret)
          (llbcLoansAt p.1 τ_caller₀ v_caller₀ ++ (llbcLoansAt p.1 τ_env v_env ++ []))
          (shrTokAt p.1 shrRets)
          (shrTokAt p.1 (shr_caller₀ :: shr_env))
          p.2 Bool.true) := by
  induction rs_env generalizing backs with
  | nil => simp
  | cons r rs ih =>
    cases backs with
    | nil => cases hlen_b
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_b
      have hr0 : r ≠ 0 := fun h => hrs_no0 (h ▸ .head _)
      have hrs' : 0 ∉ rs := fun h => hrs_no0 (.tail _ h)
      rw [List.map_cons, List.zip_cons_cons, List.zip_cons_cons,
        (BigSepL.bigSepL_cons).to_eq, (BigSepL.bigSepL_cons).to_eq]
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · dsimp only [Prod.fst, Prod.snd]
        irevert Hhd
        rw [llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret,
          llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env,
          hloans_cb₀ r (.head _), hloans_caller₀ r (.head _),
          shrTokAt_cons_ne (hcaller₀_r ▸ hr0.symm)]
        dsimp only [ConcreteAbsInterpG]
        iintro Hhd
        isplit
        · iapply _root_.Iris.BI.and_elim_l; iexact Hhd
        · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ Hshr_in
          ihave Hshr_vs :
              (⌜true = true⌝ -∗
                rawShrTokBag γt (shrTokAt r shrRets) ={E}=∗ rawShrTokBag γt (shrTokAt r shr_env)) $$ [Hhd]
          · iapply _root_.Iris.BI.and_elim_l; iexact Hhd
          have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
          subst hnil_l
          irevert Hwp_b
          dsimp only [unitBackITree, wpMWithFail]
          rw [wpWithFail_ret]
          iintro Hwp_b
          imod Hwp_b with HΨ
          ihave Hfupd_shr := Hshr_vs $$ [] Hshr_in
          · ipureintro; trivial
          imod Hfupd_shr with Hshr_out
          imodintro
          iexists []
          isplitl []; · ipureintro; rfl
          isplitl [HΨ]; · iexact HΨ
          isplitl []; · simp only [List.append_nil, absMutBorrowOutputs]; ipureintro; trivial
          · iexact Hshr_out
      · iapply ih hrs' (fun r' hr' => hloans_cb₀ r' (.tail _ hr'))
          (fun r' hr' => hloans_caller₀ r' (.tail _ hr')) bs hlen_b $$ Htl

private theorem refcell_with_borrow_mut_pack_post {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [RefCellRcGpreS GF]
    [instMS : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    {lp : LinkedProg SpecE}
    {γt : LLBC.ThreadId} {E : CoPset}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (hnp_env : (toSymbolicTy τ_env).hasProjTy = Bool.false)
    (hnp_ret : (toSymbolicTy τ_ret).hasProjTy = Bool.false)
    (_hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (_hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    (name : String)
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg}
    (hi_fd : i.fd = (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    (h_ret : eraseTy (toSymbolicTy τ_ret) = LLBCSharp.EraseReturn (E := SpecE)
      (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    {v_env : LLBC.Val} {ℓ_r : LLBC.Loan} {F_r : PosFrac} {u_r : LLBC.Val}
    {shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshr_eq : i.shrArgs = (0, ℓ_r, F_r, u_r) :: shr_env)
    (harg_llbc_eq : i.arg_llbcs = [.borrowShr ℓ_r, v_env])
    (hno0_shr_env : ∀ x ∈ shr_env, x.1 ≠ 0)
    (ℓ_v : LLBC.Loan) (v_old : LLBC.Val)
    (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
    (shrRets_cb : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
    (backHVs_tail : List (BackClosure SpecE)) (hlen_tail : backHVs_tail.length = rs_env.length)
    (hlen_ret' : vs_ret.length = τ_ret.sizeof)
    (his_ret : v_ret_llbc.isLLBC = Bool.true)
    (hloan_ret : v_ret_llbc.hasOuterLoan = Bool.false)
    (hsz_ret : v_ret_llbc.sizeof = (toSymbolicTy τ_ret).sizeof)
    (htm_ret : TyMatchesLLBC (toSymbolicTy τ_ret) v_ret_llbc hv_ret)
    (hshr_ret : ShrTokMatch shrRets_cb (llbcShrLeaves (toSymbolicTy τ_ret) v_ret_llbc hv_ret))
    (hno0_shr_ret : ∀ x ∈ shrRets_cb, x.1 ≠ 0)
    (r_ret : eraseTy (toSymbolicTy τ_ret))
    (hof_ret : LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret = some r_ret) :
    ⊢@{IProp GF}
      rawShrTok γt ℓ_r F_r.toShrFrac u_r -∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
      rawShrTokBag γt (shrRets_cb.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      i.Ψ_itree
        (.inl (wrapReturnData (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
          (cast h_ret r_ret))) -∗
      ([∗list] p ∈ rs_env.zip backHVs_tail,
        ConcreteAbsInterpG γt E
          (llbcLoansAt p.1 (toSymbolicTy τ_ret) v_ret_llbc)
          (llbcLoansAt p.1 (.refMut 0 (toSymbolicTy τ)) (.borrowMut ℓ_v v_old) ++
            llbcLoansAt p.1 (toSymbolicTy τ_env) v_env)
          (shrTokAt p.1 shrRets_cb) (shrTokAt p.1 shr_env) p.2 Bool.true) -∗
      funSpecPost γt E i (.val vs_ret) := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hrs_no0 : 0 ∉ rs_env := (List.nodup_cons.mp hrs_nd).1
  have hloans_caller_rs : ∀ r ∈ rs_env,
      llbcLoansAt r (.ref 0 (.adt (refCellSpec τ))) (.borrowShr ℓ_r) = [] := fun _ _ => rfl
  have hloans_mut0_rs : ∀ r ∈ rs_env,
      llbcLoansAt r (.refMut 0 (toSymbolicTy τ)) (.borrowMut ℓ_v v_old) = [] := fun r hr => by
    have hr0 : r ≠ 0 := fun h => hrs_no0 (h ▸ hr)
    simp [llbcLoansAt, beq_false_of_ne hr0.symm]
  have hback_tail := refcell_mut_cb_tail_unitBack_absInterp (hlc := hlc) (GF := GF) γt E rs_env hrs_no0
    (.refMut 0 (toSymbolicTy τ)) (.ref 0 (.adt (refCellSpec τ)))
    (toSymbolicTy τ_env) (toSymbolicTy τ_ret) hnb_env hnb_ret
    (.borrowMut ℓ_v v_old) (.borrowShr ℓ_r) v_env v_ret_llbc
    (0, ℓ_r, F_r, u_r) rfl hloans_mut0_rs hloans_caller_rs shrRets_cb shr_env backHVs_tail hlen_tail
  iintro Hraw_r Hown_ret Htoks_ret HΨ_fin Habs_tail
  unfold funSpecPost
  have hnoproj_wbm :
      (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub.hasProjSig = Bool.false := by
    dsimp only [refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasProjSig, toSymbolicTy, LLBCSharp.Ty.hasProjTy,
      List.isEmpty, List.map, List.any]
    rw [hnp_ret, refCellSpec_hasBorrows_eq, hnb_τ, hnp_env]
    rfl
  rw [hi_fd, harg_llbc_eq, hshr_eq,
    refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret, hnoproj_wbm]
  dsimp only [LLBC.FunSig.toSymbolicStub, toSymbolicTy, List.map]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hlen_ret_ty : vs_ret.length = (toSymbolicTy τ_ret).sizeof := by
    rw [toSymbolicTy_sizeof_eq]; exact hlen_ret'
  iexists v_ret_llbc, hv_ret, [], shrRets_cb
  isplitl []
  · ipureintro; exact ⟨hlen_ret_ty, his_ret, hloan_ret, hsz_ret, htm_ret, rfl, hshr_ret⟩
  isplitl [Hown_ret]; · iexact Hown_ret
  isplitl [Htoks_ret]; · iexact Htoks_ret
  isplitl [HΨ_fin]
  · imodintro
    have hdv_eq : toDataVal (toSymbolicTy τ_ret) r_ret = hv_ret :=
      LLBCSharp.ofDataVal_eq_some_iff.mp hof_ret
    have hwrap := wrapReturnData_eq_of_noMut
      (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
      (refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret)
      h_ret r_ret rfl
    have hwrap2 : wrapReturnData (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
        (cast h_ret r_ret) = (hv_ret, []) := by
      refine hwrap.trans (congrArg (fun x => (x, [])) ?_)
      change toDataVal (toSymbolicTy τ_ret) (cast _ r_ret) = hv_ret
      erw [cast_eq, hdv_eq]
    irevert HΨ_fin
    erw [hwrap2]
    iintro $
  · simp only [refcellWithBorrowMutSigOf, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, toSymbolicTy, Bool.not_false]
    iapply (BigSepL.bigSepL_cons (Φ := fun _ (p : LLBC.RegionVar × BackClosure SpecE) =>
      ConcreteAbsInterpG γt E (llbcLoansAt p.1 (toSymbolicTy τ_ret) v_ret_llbc)
        (List.flatMap (fun q => llbcLoansAt p.1 q.fst.snd q.snd)
          [(("r", LLBCSharp.Ty.ref 0 (.adt (refCellSpec τ))), .borrowShr ℓ_r),
           (("env", toSymbolicTy τ_env), v_env)])
        (shrTokAt p.1 shrRets_cb) (shrTokAt p.1 ((0, ℓ_r, F_r, u_r) :: shr_env)) p.2 Bool.true)).mpr
    dsimp only [Prod.fst, Prod.snd]
    isplitl [Hraw_r]
    · have hloans_r0 : llbcLoansAt 0 (toSymbolicTy τ_ret) v_ret_llbc = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret v_ret_llbc
      have hloans_c0 : llbcLoansAt 0 (.ref 0 (.adt (refCellSpec τ))) (.borrowShr ℓ_r) = [] := rfl
      have hloans_e0 : llbcLoansAt 0 (toSymbolicTy τ_env) v_env = [] :=
        llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env v_env
      have hshr_in0 : shrTokAt 0 shrRets_cb = [] := shrTokAt_eq_nil_of_forall hno0_shr_ret
      have hshr_out0 : shrTokAt 0 ((0, ℓ_r, F_r, u_r) :: shr_env) = [(ℓ_r, F_r.toShrFrac, u_r)] := by
        rw [shrTokAt_cons_eq (x := (0, ℓ_r, F_r, u_r)) rfl, shrTokAt_eq_nil_of_forall hno0_shr_env]
      rw [hloans_r0, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
        hloans_c0, hloans_e0, List.append_nil, List.append_nil, hshr_in0, hshr_out0]
      dsimp only [ConcreteAbsInterpG]
      isplit
      · iintro _ _; imodintro; dsimp only [rawShrTokBag]
        isplitl [Hraw_r]; · iexact Hraw_r
        · ipureintro; trivial
      · iintro %loanHVs %Φ_p %Ψ %hlen_l Hwp_b _ _
        have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
        subst hnil_l
        irevert Hwp_b; dsimp only [unitBackITree, wpMWithFail]; rw [wpWithFail_ret]
        iintro Hwp_b; imod Hwp_b; imodintro
        iexists []; isplitl []; · ipureintro; rfl
        iframe Hwp_b
        dsimp only [absMutBorrowOutputs, rawShrTokBag]
        isplitl []; · ipureintro; trivial
        isplitl [Hraw_r]; · iexact Hraw_r
        · ipureintro; trivial
    · simp only [List.flatMap_cons, List.flatMap_nil]
      iapply hback_tail $$ Habs_tail

open PL.Iris in
private theorem wp_refcell_with_borrow_mut_cb_and_exit {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hrc_adt : HasRefCellAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)))
    (hm' : HasRefcellMagicSpecs (hlc := hlc) (GF := GF) MSpecs)
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {γt : LLBC.ThreadId}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    {cbSem : LLBCSharp.FnSem SpecE} {name cbName : String}
    {cbDecl : LLBCSharp.FunDecl}
    (hfind_cb_decl : lp.toSymbolicProg.findFun? cbName = some cbDecl)
    (hcb_regions : cbDecl.regions = (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).regions)
    (hcb_params : cbDecl.params = (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).toSymbolicStub.params)
    (hcb_retTy : cbDecl.retTy = toSymbolicTy τ_ret)
    (hcb_emitBack : cbDecl.emitBack = Bool.false)
    (hfind_cb_sem : lp.fnEnv cbName = some cbSem)
    (hnp_env : (toSymbolicTy τ_env).hasProjTy = Bool.false := by decide)
    (hnp_ret : (toSymbolicTy τ_ret).hasProjTy = Bool.false := by decide)
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg}
    (hi_fd : i.fd = (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub)
    {env : eraseTy (toSymbolicTy τ_env)}
    {v_env : LLBC.Val} {vs_env : PL.PLVal}
    {ℓ_r : LLBC.Loan} {F_r : PosFrac} {u_r : LLBC.Val}
    {shr_env : List (LLBC.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    (hshr_eq : i.shrArgs = (0, ℓ_r, F_r, u_r) :: shr_env)
    (harg_llbc_eq : i.arg_llbcs = [.borrowShr ℓ_r, v_env])
    (htm₁ : TyMatchesLLBC (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env))
    (hshr_env : ShrTokMatch shr_env
      (llbcShrLeaves (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env)))
    (his_env : v_env.isLLBC = Bool.true)
    (hlen_env : vs_env.length = τ_env.sizeof)
    (rcid : Nat) (aux_r : LLBC.ModelVal)
    (γ_rd γ_pk γ_sh_f γ_sh_v γ_na : _root_.Iris.GName) (cid_f cid_v : LLBC.CellId)
    (hu_r_eq : u_r = .adtShr (refCellSpec τ) (.nat rcid) aux_r)
    (haux_r_eq : aux_r = .prod (.nat cid_f) (.prod (.nat cid_v)
      (.prod (.nat γ_rd) (.prod (.nat γ_pk)
        (.prod (.nat γ_sh_f) (.prod (.nat γ_sh_v) (.nat γ_na)))))))
    (a_r : PL.Addr)
    (b_r b_env b_flag b_cond b_ptrv retBlock : PL.BlockId)
    (c_flag c_cond c_ptrv : PL.Cell)
    {calleeEnv : VarEnv}
    (_hr_env : calleeEnv "r" = some b_r) (_henv_env : calleeEnv "env" = some b_env)
    (_hflag_env : calleeEnv "flag" = some b_flag) (_hcond_env : calleeEnv "cond" = some b_cond)
    (_hptrv_env : calleeEnv "ptr_v" = some b_ptrv) (_hret_env : calleeEnv "ret" = some retBlock)
    (v_old : LLBC.Val) (vs_old : PL.PLVal) (hv_spec : LLBCSharp.DataVal)
    (hplain_old : LLBC.OwnPlainValTyLLBC τ v_old hv_spec)
    (_hlen_old : vs_old.length = τ.sizeof)
    (z_enter : eraseDataTy (eraseTyData (toSymbolicTy τ)))
    (hz_enter : toDataValD (eraseTyData (toSymbolicTy τ)) z_enter = hv_spec)
    (q_idle q_r : _root_.Iris.Qp)
    [instMS : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE]
    (hms_eq : instMS.mspecs = MSpecs γt)
    {Φ_fail_cb : FailPost GF}
    (hfail_abort : Φ_fail_cb.onAbort = i.Φ_fail.onAbort) :
    ⊢@{IProp GF}
      □ LLBCSharp.IrisWP.ProgFnSpecs γt st E lp.toSymbolicProg lp.fnEnv -∗
      (ℓ_r ↦addr a_r) -∗
      (LLBC.Iris.shrLoanTok γt ℓ_r q_r u_r -∗ rawShrTok γt ℓ_r F_r.toShrFrac u_r) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_f) γ_sh_f
        (LLBC.Iris.P_pcell a_r .int cid_f γ_sh_f) -∗
      _root_.Iris.CancelableInvariant.cinv (LLBC.Iris.pcellN .@ cid_v) γ_sh_v
        (LLBC.Iris.P_pcell (a_r.shift 1) τ cid_v γ_sh_v) -∗
      LLBC.Iris.NaCInv.na_cinv γt.naPool (LLBC.Iris.unsyncN .@ rcid) γ_na
        (P_refcell τ (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ) γt a_r rcid γ_rd γ_pk γ_sh_f γ_sh_v cid_f cid_v) -∗
      LLBC.Iris.NaCInv.own γ_na q_r -∗
      _root_.Iris.CancelableInvariant.own γ_sh_f q_r -∗
      LLBC.Iris.pcellPark cid_v (1 : _root_.Iris.Qp).half q_r.half.half -∗
      _root_.Iris.CancelableInvariant.own γ_sh_v q_r.half.half -∗
      _root_.Iris.CancelableInvariant.own γ_sh_v q_r.half -∗
      refCellModel rcid (1 : _root_.Iris.Qp).half (hv_spec, (-1 : Int)) -∗
      refCellPark γ_pk 1 q_idle -∗
      (a_r.shift 1 ↦slice vs_old) -∗
      (LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).own γt v_old vs_old -∗
      LLBC.Iris.ownVal γt v_env vs_env -∗
      rawShrTokBag γt (shr_env.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      LLBC.Iris.LLBCThread γt -∗
      (retBlock ↦sz τ_ret.sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate τ_ret.sizeof .bot) -∗
      (b_r ↦sz 1) -∗ (⟨b_r, 0⟩ ↦cell .ptr a_r) -∗
      (b_env ↦sz τ_env.sizeof) -∗ (⟨b_env, 0⟩ ↦slice vs_env) -∗
      (b_flag ↦sz 1) -∗ (⟨b_flag, 0⟩ ↦cell c_flag) -∗
      (b_cond ↦sz 1) -∗ (⟨b_cond, 0⟩ ↦cell c_cond) -∗
      (b_ptrv ↦sz 1) -∗ (⟨b_ptrv, 0⟩ ↦cell c_ptrv) -∗
      wpWithFail (MSpecs γt) E Φ_fail_cb
        (ITree.bind
          (cbSem [toDataValD (eraseTyData (toSymbolicTy τ)) z_enter,
              toDataVal (toSymbolicTy τ_env) env])
          fun
          | .inr _ => ITree.abort
          | .inl (hv_ret, backClosures) =>
            match backClosures with
            | back0 :: _ =>
              ITree.bind (back0 []) fun loan_dvs =>
                match loan_dvs, LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
                | [hv_new], some r_ret =>
                  ITree.bind
                    (SpecE.call "refcell" "mut_exit"
                      [.adt "RefCell" (.nat rcid), hv_new] (.data .unit) (some (1, .bot τ)))
                    fun _ => .ret r_ret
                | _, _ => ITree.ub
            | [] => ITree.ub)
        (fun r_ret => i.Ψ_itree
          (.inl (wrapReturnData (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
            (cast (by
              rw [LLBCSharp.EraseReturn,
                refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret]
              simp [refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]) r_ret)))) -∗
      WP (Expr.seq
          (.store (.val (.val [.ptr ⟨b_ptrv, 0⟩]))
            (.proj (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 1) 0))
          (.seq (.onUnwind (.store (.val (.val [.ptr ⟨retBlock, 0⟩]))
                (.call cbName [.load (.val (.val [.ptr ⟨b_ptrv, 0⟩])) 1,
                  .load (.val (.val [.ptr ⟨b_env, 0⟩])) τ_env.sizeof]))
              (.val (.eff .abort)))
            (.seq (.store (.proj (.load (.val (.val [.ptr ⟨b_r, 0⟩])) 1) 0)
                (.val (.val [.lit (.int 0)])))
              (.val (.eff .ret))))) @ st; E
        {{ w, WP ((EctxItem.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv]
              retBlock τ_ret.sizeof).fillItem (.val w)) @ st; E
            {{ w', LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i w' }} }} := by
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hno0_shr_env : ∀ x ∈ shr_env, x.1 ≠ 0 :=
    shrTokMatch_not_region_of_symTyHasRegion_false hno0_env htm₁ hshr_env
  have hplain_old_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_spec := by
    apply OwnPlainValTy.to_llbc.mpr
    simpa [toLLBCTy_toSymbolicTy] using hplain_old
  have hne_env : vs_env ≠ [] := by
    have := τ_env.sizeof_pos
    intro h; subst h; simp at hlen_env; omega
  have h_ret : eraseTy (toSymbolicTy τ_ret) =
      LLBCSharp.EraseReturn (E := SpecE)
        (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub := by
    rw [LLBCSharp.EraseReturn, refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret]
    simp [refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
  iintro #Hall #Haddr_r Hrest_r #Hcf #Hcv #Hna Hona Hof Hpkv_half Hov_half Hov2
    Hm_mut_half Hpk_idle Hsl_v HI_old Hown_env Htoks_env Hth
    Hret_sz Hret_sl Hbr_sz Hbr_c Henv_sz Henv_sl Hbf_sz Hbf Hbc_sz Hbc Hbp_sz Hbp Hwp_cb
  imod (LLBC.Iris.loanAddrTok_alloc (a_r.shift 1)) with ⟨%ℓ_v, #Haddr_v⟩
  icases (LLBC.Iris.evalTySem_own_iff_ownVal hplain_old).mp $$ HI_old with Hown_old
  ihave Hown_cells_old : LLBC.Iris.ownValCells (GF := GF) γt (a_r.shift 1) v_old $$ [Hsl_v Hown_old]
  · iapply (LLBC.Iris.ownValCells_iff_ownVal hplain_old_sym.to_ownPlainVal.hasOuterLoan_false).mpr
    iexists vs_old; iframe Hsl_v Hown_old
  pl_steps_later
  try dsimp only [EctxItem.valExprs, List.map, List.nil_append]
  try rw [show (a_r.shift 1).shift 0 = a_r.shift 1 by cases a_r; rfl]
  let i_cb : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg :=
    { fnName := cbName
      fd := cbDecl
      hfd := hfind_cb_decl
      arg_pls := [[.ptr (a_r.shift 1)], vs_env]
      arg_llbcs := [.borrowMut ℓ_v v_old, v_env]
      arg_hvs := [hv_spec, toDataVal (toSymbolicTy τ_env) env]
      shrArgs := shr_env
      hlen_pls := by rw [hcb_params]; rfl
      Φ_fail := Φ_fail_cb
      Ψ_itree := fun out =>
        wpWithFail (MSpecs γt) E Φ_fail_cb
          (match out with
          | .inr _ => ITree.abort
          | .inl (hv_ret, backClosures) =>
            match backClosures with
            | back0 :: _ =>
              ITree.bind (back0 []) fun loan_dvs =>
                match loan_dvs, LLBCSharp.ofDataVal (toSymbolicTy τ_ret) hv_ret with
                | [hv_new], some r_ret =>
                  ITree.bind
                    (SpecE.call "refcell" "mut_exit"
                      [.adt "RefCell" (.nat rcid), hv_new] (.data .unit) (some (1, .bot τ)))
                    fun _ => .ret r_ret
                | _, _ => ITree.ub
            | [] => ITree.ub)
          (fun r_ret => i.Ψ_itree
            (.inl (wrapReturnData (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
              (cast h_ret r_ret)))) }
  rw [show [Expr.val (RtVal.val [.ptr (a_r.shift 1)]), Expr.val (RtVal.val vs_env)] =
      EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env] from rfl]
  ihave Hcb_lwp : LLBC.Iris.LWP γt (Expr.call cbName (EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env]))
      st E (funSpecPost γt E i_cb) $$ [Hown_cells_old Hown_env Htoks_env Hwp_cb]
  · ihave Hall' :
        (∀ i' : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := SpecE) lp.toSymbolicProg,
          funSpecPre γt E lp.fnEnv i' -∗
            LLBC.Iris.LWP γt (Expr.call i'.fnName (EctxItem.valExprs i'.arg_pls)) st E (funSpecPost γt E i')) $$ []
    · unfold LLBCSharp.IrisWP.ProgFnSpecs LLBC.Iris.LAllFnSpecs
        LLBCSharp.IrisWP.funSpecFn LLBCSharp.IrisWP.funSpecArgs
      iexact Hall
    iapply Hall' $$ %i_cb
    unfold funSpecPre
    dsimp only [i_cb]
    iexists cbSem
    isplitl []
    · ipureintro
      refine ⟨hfind_cb_sem, by rw [hcb_params]; rfl, by rw [hcb_params]; rfl, ?_, ?_⟩
      · rw [hcb_params]
        dsimp only [refcellMutCbSigOf, LLBC.FunSig.toSymbolicStub, List.map, toSymbolicTy]
        exact List.Forall₂.cons (.mut hnb_τ hplain_old_sym) (List.Forall₂.cons htm₁ .nil)
      · rw [hcb_params]
        simp only [refcellMutCbSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, llbcShrLeaves,
          LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hnb_τ,
          Bool.false_eq_true, ↓reduceIte, List.nil_append]
        exact hshr_env
    isplitl [Hown_cells_old Hown_env]
    · rw [List.zip_cons_cons, List.zip_cons_cons, List.zip_nil_left,
        (BigSepL.bigSepL_cons).to_eq, (BigSepL.bigSepL_cons).to_eq,
        (BigSepL.bigSepL_nil).to_eq, (_root_.Iris.BI.sep_emp).to_eq]
      dsimp only [Prod.fst, Prod.snd]
      isplitl [Hown_cells_old]
      · isplitl []
        · ipureintro; exact hplain_old_sym.to_ownPlainVal.isLLBC
        · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
          isplitl []
          · iexists (a_r.shift 1); iframe Haddr_v; ipureintro; rfl
          · iexists (a_r.shift 1)
            isplitl []; · iexact Haddr_v
            · iexact Hown_cells_old
      · isplitl []
        · ipureintro; exact his_env
        · iexact Hown_env
    isplitl [Htoks_env]; · iexact Htoks_env
    · iintro !>
      dsimp only [wpMWithFail, i_cb]
      rw [hms_eq, hz_enter, ← wpWithFail_bind_eq]
      iexact Hwp_cb
  ihave Hcb_wp : WP (Expr.call cbName (EctxItem.valExprs [[.ptr (a_r.shift 1)], vs_env]))
      @ st; E {{ w, LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i_cb w }} $$ [Hcb_lwp Hth]
  · irevert Hcb_lwp; unfold LLBC.Iris.LWP; iintro Hcb_lwp; iapply Hcb_lwp $$ Hth
  iapply (wp_wand
    (Φ := fun w => iprop(LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E i_cb w))) $$ Hcb_wp
  iintro %w ⟨Hth', Hw⟩
  have hmut_cb : cbDecl.hasNonStaticMutSignature = Bool.true := by
    unfold LLBCSharp.FunDecl.hasNonStaticMutSignature
    rw [hcb_emitBack, hcb_params, hcb_retTy]
    simp [refcellMutCbSigOf, LLBC.FunSig.toSymbolicStub,
      toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows]
  cases w with
  | eff eff =>
    cases eff with
    | panic =>
      irevert Hw
      dsimp only [funSpecPost, i_cb]
      simp only [hmut_cb, ↓reduceIte]
      iintro ⟨%panicBacks, %_, HΨ_p, _⟩
      rw [show (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩])).store (Expr.val (RtVal.eff .panic)) =
          (EctxItem.storeR (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩]))).fillItem
            (Expr.val (RtVal.eff .panic)) from rfl]
      iapply (wp_bubble_eff (Ki := .storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))) rfl)
      iintro !>
      iapply PL.Iris.wp_onUnwind_panic
      iintro !>
      iapply PL.Iris.wp_val
      iintro !>
      iapply PL.Iris.wp_callWrap_abort
      iintro !>
      dsimp only [funSpecPost]
      isplitl [Hth']; · iexact Hth'
      · imod HΨ_p with HΨ_p
        irevert HΨ_p
        rw [wpWithFail_abort, hfail_abort]
        iintro HΨ_p
        iexact HΨ_p
    | abort =>
      dsimp only [funSpecPost, i_cb]
      rw [show (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩])).store (Expr.val (RtVal.eff .abort)) =
          (EctxItem.storeR (Expr.val (RtVal.val [PL.Cell.ptr ⟨retBlock, 0⟩]))).fillItem
            (Expr.val (RtVal.eff .abort)) from rfl]
      iapply (wp_bubble_eff (Ki := .storeR (.val (.val [.ptr ⟨retBlock, 0⟩]))) rfl)
      iintro !>
      iapply (PL.Iris.wp_onUnwind_bubble (by nofun))
      iintro !>
      iintro !>
      iapply PL.Iris.wp_callWrap_abort
      iintro !>
      dsimp only [funSpecPost]
      isplitl [Hth']; · iexact Hth'
      · irevert Hw; rw [hfail_abort]; iintro Hw; iexact Hw
    | _ =>
      irevert Hw; dsimp only [funSpecPost]; iintro Hw
      iexfalso; iexact Hw
  | val vs_ret =>
    have hnoproj_cb : cbDecl.hasProjSig = Bool.false := by
      unfold LLBCSharp.FunDecl.hasProjSig
      rw [hcb_params, hcb_retTy]
      dsimp only [refcellMutCbSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.hasProjTy, List.isEmpty, List.map, List.any]
      rw [hnp_ret, hnb_τ, hnp_env]
      rfl
    irevert Hw
    dsimp only [funSpecPost, i_cb]
    rw [hcb_emitBack, Bool.not_false, hmut_cb, hnoproj_cb, hcb_params, hcb_retTy, hcb_regions]
    rw [show (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).toSymbolicStub.params =
        [("x", .refMut 0 (toSymbolicTy τ)), ("env", toSymbolicTy τ_env)] from rfl,
      show (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).regions = 0 :: rs_env from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.zip_nil_left,
      List.flatMap_cons, List.flatMap_nil]
    iintro ⟨%v_ret_llbc, %hv_ret, %backHVs_cb, %shrRets_cb,
      ⟨%hlen_ret, %his_ret, %hloan_ret, %hsz_ret, %htm_ret, %hlen_backs_cb, %hshr_ret⟩,
      Hown_ret, Htoks_ret, HΨ_cb, Habs_cb⟩
    rcases backHVs_cb with _ | ⟨back0, backHVs_tail⟩
    · cases hlen_backs_cb
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_backs_cb
    have hne_bot_ret : List.replicate τ_ret.sizeof PL.Cell.bot ≠ [] := by
      have := τ_ret.sizeof_pos
      intro h; have h0 := congrArg List.length h; simp at h0; omega
    have hlen_bot_ret : vs_ret.length = (List.replicate τ_ret.sizeof PL.Cell.bot).length := by
      simpa [toSymbolicTy_sizeof_eq] using hlen_ret
    have hlen_ret' : vs_ret.length = τ_ret.sizeof := by
      simpa [toSymbolicTy_sizeof_eq] using hlen_ret
    have hno0_shr_ret : ∀ x ∈ shrRets_cb, x.1 ≠ 0 :=
      shrTokMatch_not_region_of_symTyHasRegion_false hno0_ret htm_ret hshr_ret
    obtain ⟨r_ret, hof_ret⟩ := ofDataVal_exists_of_tyMatchesLLBC htm_ret hshr_ret
    irevert Habs_cb
    rw [List.zip_cons_cons, (BigSepL.bigSepL_cons).to_eq]
    iintro ⟨Habs0, Habs_tail⟩
    have hloans0 : llbcLoansAt 0 (toSymbolicTy τ_ret) v_ret_llbc = [] :=
      llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_ret v_ret_llbc
    have hloans_arg0 : llbcLoansAt 0 (.refMut 0 (toSymbolicTy τ)) (.borrowMut ℓ_v v_old) =
        [(ℓ_v, toSymbolicTy τ)] := rfl
    have hloans_env0 : llbcLoansAt 0 (toSymbolicTy τ_env) v_env = [] :=
      llbcLoansAt_eq_nil_of_hasMutBorrows_false hnb_env v_env
    have hshrIn0 : shrTokAt 0 shrRets_cb = [] := shrTokAt_eq_nil_of_forall hno0_shr_ret
    have hshrOut0 : shrTokAt 0 shr_env = [] := shrTokAt_eq_nil_of_forall hno0_shr_env
    irevert Habs0
    simp only [hloans0, hloans_arg0, hloans_env0, List.append_nil, hshrIn0, hshrOut0]
    dsimp only [ConcreteAbsInterpG]
    iintro H_abs0
    ihave H_back0_elim :
        (∀ loanHVs Φ_fail Ψ,
          ⌜loanHVs.length = ([] : List (LLBC.Loan × LLBCSharp.Ty)).length⌝ -∗
            wpMWithFail E Φ_fail (back0 loanHVs) Ψ -∗
              absMutLoanInputs γt id [] loanHVs -∗
                rawShrTokBag γt [] ={E}=∗
                  ∃ retHVs, ⌜retHVs.length = [(ℓ_v, toSymbolicTy τ)].length⌝ ∗
                    Ψ retHVs ∗ absMutBorrowOutputs γt id [(ℓ_v, toSymbolicTy τ)] retHVs ∗
                    rawShrTokBag γt []) $$ [H_abs0]
    · iapply _root_.Iris.BI.and_elim_r; iexact H_abs0
    iapply (wp_store hne_bot_ret hlen_bot_ret) $$ Hret_sl
    iintro !> Hret_sl'
    iapply PL.Iris.wp_onUnwind_val
    iintro !>
    dsimp only
    iintro !>
    iapply _root_.Iris.fupd_wp
    imod HΨ_cb with Hwp_after_cb
    irevert Hwp_after_cb
    dsimp only [wpMWithFail]
    rw [wpWithFail_bind_eq]
    iintro Hwp_after_cb
    irevert H_back0_elim
    rw [hms_eq]
    iintro H_back0_elim
    ispecialize H_back0_elim $$ %([] : List LLBCSharp.DataVal) %Φ_fail_cb %_
      [] Hwp_after_cb [] []
    · ipureintro; rfl
    · simp only [absMutLoanInputs]; ipureintro; trivial
    · simp only [rawShrTokBag]; ipureintro; trivial
    imod H_back0_elim with ⟨%loan_dvs, %hlen_loan_dvs, Hwp_exit, Habs_mut_out, _⟩
    obtain ⟨hv_new, rfl⟩ : ∃ hv_new, loan_dvs = [hv_new] := by
      rcases loan_dvs with _ | ⟨x, _ | _⟩
      · cases hlen_loan_dvs
      · exact ⟨x, rfl⟩
      · cases hlen_loan_dvs
    irevert Hwp_exit
    rw [hof_ret]
    dsimp only [SpecE.call]
    rw [wpWithFail_bind_eq]
    iintro Hwp_exit
    dsimp only [absMutBorrowOutputs]
    icases Habs_mut_out with ⟨⟨%v_new_llbc, Hmut_tok_new, %hplain_new_sym⟩, _⟩
    have hplain_new_llbc : LLBC.OwnPlainValTyLLBC τ v_new_llbc hv_new := by
      rw [← toLLBCTy_toSymbolicTy τ]; exact OwnPlainValTy.to_llbc.mp hplain_new_sym
    irevert Hmut_tok_new; dsimp only [id]; iintro Hmut_tok_new
    icases (LLBC.Iris.mutLoanTok_iff_ownVal hplain_new_sym.to_ownPlainVal.hasOuterLoan_false).mp $$ Hmut_tok_new with
      ⟨%a_v', %vs_new, #Haddr_v', Hsl_v_new, Hown_new⟩
    icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_v Haddr_v' with %ha_v_eq
    subst ha_v_eq
    icases (LLBC.Iris.evalTySem_own_iff_ownVal hplain_new_llbc).mpr $$ Hown_new with HI_new
    icases (_root_.Iris.BI.persistent_entails_left
        ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).own_wf γt v_new_llbc vs_new)) $$ HI_new with
      ⟨HI_new, ⟨%hlen_vs_new, _⟩⟩
    have hlen_vs_new' : vs_new.length = τ.sizeof :=
      hlen_vs_new.trans hplain_new_llbc.sizeof_eq
    have hspec_exit :
        refcellMagicSpec (hlc := hlc) (GF := GF) γt
          { domain := "refcell", op := "mut_exit",
            args := [.adt "RefCell" (.nat rcid), hv_new],
            extra := some (1, .bot τ), ret := .data .unit } =
        some
          { Idx := Unit
            Pre := fun _ => iprop(⌜LLBCSharp.DataValHasTy hv_new (eraseTyData (toSymbolicTy τ))⌝)
            Post := fun _ _ => iprop(refCellModel rcid (1 : _root_.Iris.Qp).half (hv_new, 0)) } := by
      simp only [refcellMagicSpec]
    imod (wpWith_refcell_unpack hm'
        { domain := "refcell", op := "mut_exit",
          args := [.adt "RefCell" (.nat rcid), hv_new],
          extra := some (1, .bot τ), ret := .data .unit } rfl _ _ hspec_exit) $$ Hwp_exit with
      ⟨%_, _, Hpost_exit⟩
    irevert Hth'
    unfold LLBC.Iris.LLBCThread
    iintro ⟨%Ω', %hΩ'_wf, Hloc', Hcells', HnaPool_exit⟩
    isplit_half Hona with Hona1 Hona2
    isplit_half Hof with Hof1 Hof2
    imod (LLBC.Iris.NaCInv.acc (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)
        (CoPset.subseteq_top)) $$ Hna Hona1 HnaPool_exit with ⟨Hlat_exit, HnaPool_open_exit, Hclose_na_exit⟩
    -- Note: we use `timeless` or run `store`? Wait: `Hlat_exit` has a `▷`!
    -- Running `wp_load_cell` on `Hbr_c'` strips that `▷` first before we inspect `Hlat_exit`!
    imodintro
    pl_step
    repeat pl_bind
    iapply PL.Iris.wp_load_cell $$ Hbr_c
    iintro !> Hbr_c''
    dsimp only [PL.Iris.EctxItem.fillItem]
    iapply _root_.Iris.fupd_wp
    irevert Hlat_exit
    unfold P_refcell
    iintro Hlat_exit
    icases Hlat_exit with (Hidle | Hmut | Hread)
    · icases Hidle with ⟨%_, %_, %_, -, -, -, Hmauth_bad, -⟩
      icases refCellModel_agree $$ Hm_mut_half Hmauth_bad with %hbad
      injection hbad with _ hbad_z
      exact absurd hbad_z (by omega)
    · icases Hmut with ⟨%hv_m, Hff_m, Hfv_none_m, Hmauth_m, Hrd_empty_m⟩
      imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_new, (0 : Int))) $$
          Hmauth_m Hm_mut_half with ⟨Hmauth_new, Hm_exit⟩
      imod Hpost_exit $$ %() Hm_exit with HΨ_fin
      irevert HΨ_fin
      rw [wpWithFail_ret]
      iintro HΨ_fin
      imod (LLBC.Iris.pcell_checkout
          (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
          Hcf Hof1 Hff_m with ⟨%_, Hsl_f_exit, Hff_none_exit, Hpkf_half_exit, Hof_half_exit⟩
      icases (pointsToSlice_singleton a_r (.own 1) (.lit (.int (-1)))).mp $$ Hsl_f_exit with Har_c_exit
      imodintro
      irevert Henv_sz; rw [← hlen_env]; iintro Henv_sz
      ihave Hret_sz_hold : iprop(True ∗ (retBlock ↦sz τ_ret.sizeof)) $$ [Hret_sz]
      · isplitl []; · ipureintro; trivial
        · iexact Hret_sz
      pl_steps_later
      icases Hret_sz_hold with ⟨_, Hret_sz⟩
      iapply _root_.Iris.wp_fupd
      pl_steps
      ihave Hsl_f_zero : (a_r ↦slice [.lit (.int 0)]) $$ [Har_c_exit]
      · iapply (pointsToSlice_singleton a_r (.own 1) (.lit (.int 0))).mpr; iexact Har_c_exit
      imod (LLBC.Iris.pcell_checkin
          (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
          (vs' := [.lit (.int 0)])) $$ Hcf [] Hsl_f_zero Hff_none_exit Hpkf_half_exit Hof_half_exit with
        ⟨Hff_zero, Hof1'⟩
      · ipureintro; rfl
      imod (LLBC.Iris.pcell_checkin
          (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub)
          (vs' := vs_new)) $$ Hcv [] Hsl_v_new Hfv_none_m Hpkv_half Hov_half with
        ⟨Hfv_new, Hov1'⟩
      · ipureintro; exact hlen_vs_new'
      icombine_half Hof1' Hof2 as Hof_full'
      icombine_half Hov1' Hov2 as Hov_full'
      imod Hclose_na_exit $$ [Hff_zero Hfv_new HI_new Hmauth_new Hrd_empty_m Hpk_idle HnaPool_open_exit] with
        ⟨Hona1', HnaPool_fin⟩
      · iframe HnaPool_open_exit
        inext
        ileft
        iexists v_new_llbc, hv_new, q_idle
        isplitl []; · ipureintro; exact hplain_new_llbc
        isplitl [Hff_zero]; · iexact Hff_zero
        isplitl [Hfv_new HI_new]; · unfold cellInnerPerm; iexists vs_new; iframe Hfv_new HI_new
        iframe Hmauth_new Hrd_empty_m Hpk_idle
      icombine_half Hona1' Hona2 as Hona_full'
      ihave Hshr_r_back : LLBC.Iris.shrLoanTok (GF := GF) γt ℓ_r q_r u_r $$
          [Hof_full' Hov_full' Hona_full']
      · unfold LLBC.Iris.shrLoanTok
        iexists a_r; iframe Haddr_r
        rw [hu_r_eq]
        dsimp only [LLBC.Iris.shrValCells]
        rw [hrc_adt τ]
        dsimp only [refCellSemAdtEntry]
        unfold refCellAdtShr P_refcell
        iexists rcid, γ_rd, γ_pk, γ_sh_f, γ_sh_v, γ_na, cid_f, cid_v
        isplitl []
        · ipureintro; refine ⟨rfl, haux_r_eq, fun h => ?_⟩
          exact @LLBC.Iris.evalTySem_send hlc GF _ τ h
        iframe Hcf Hof_full' Hcv Hov_full' Hna Hona_full'
      ihave Hraw_r : rawShrTok (GF := GF) γt ℓ_r F_r.toShrFrac u_r $$ [Hrest_r Hshr_r_back]
      · unfold rawShrTok shrLoanTokFrac; iapply Hrest_r $$ Hshr_r_back
      imod HΨ_fin with HΨ_fin
      ihave HΨ_fin' : i.Ψ_itree
          (.inl (wrapReturnData (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub
            (cast h_ret r_ret))) $$ [HΨ_fin]
      · dsimp only [LLBC.FunSig.toSymbolicStub]; iexact HΨ_fin
      imodintro
      isplitl [Hloc' Hcells' HnaPool_fin]
      · iexists Ω'; isplitl []; · ipureintro; exact hΩ'_wf
        · iframe Hloc' Hcells' HnaPool_fin
      have hpack := refcell_with_borrow_mut_pack_post (γt := γt) (E := E) τ τ_env τ_ret rs_env hnb_τ hnb_env hnb_ret
          hnp_env hnp_ret hno0_env hno0_ret hrs_nd name hi_fd h_ret hshr_eq harg_llbc_eq
          hno0_shr_env ℓ_v v_old vs_ret v_ret_llbc hv_ret shrRets_cb backHVs_tail hlen_backs_cb
          hlen_ret' his_ret hloan_ret hsz_ret htm_ret hshr_ret hno0_shr_ret r_ret hof_ret
      dsimp only [funSpecPost, ConcreteAbsInterpG, wpMWithFail] at hpack
      rw [hms_eq, show (true = true) = True from propext ⟨fun _ => trivial, fun _ => rfl⟩] at hpack
      iapply hpack $$ Hraw_r Hown_ret Htoks_ret HΨ_fin' Habs_tail
    · icases Hread with ⟨%guards, %_, %_, %_, %_, %_, ⟨-, %hne_g, -⟩, -, -, -, Hmauth_bad, -⟩
      icases refCellModel_agree $$ Hm_mut_half Hmauth_bad with %hbad
      injection hbad with _ hbad_z
      have : 1 ≤ guards.length := by
        cases guards with
        | nil => exact absurd rfl hne_g
        | cons _ _ => simp
      exact absurd hbad_z (by omega)

theorem refcellWithBorrowMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    {lp : LinkedProg SpecE} {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (τ τ_env τ_ret : LLBC.Ty) (rs_env : List LLBC.RegionVar)
    (hnb_τ : (toSymbolicTy τ).hasBorrows = Bool.false)
    (hnb_env : (toSymbolicTy τ_env).hasMutBorrows = Bool.false)
    (hnb_ret : (toSymbolicTy τ_ret).hasMutBorrows = Bool.false)
    (hno0_env : symTyHasRegion 0 (toSymbolicTy τ_env) = Bool.false)
    (hno0_ret : symTyHasRegion 0 (toSymbolicTy τ_ret) = Bool.false)
    (hrs_nd : (0 :: rs_env).Nodup)
    {cbSem : LLBCSharp.FnSem SpecE} {name cbName : String}
    (hfind_sem : lp.fnEnv name =
      some (refcellWithBorrowMutExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName hnb_τ).fSem)
    {cbDecl : LLBCSharp.FunDecl}
    (hfind_cb_decl : lp.toSymbolicProg.findFun? cbName = some cbDecl)
    (hcb_regions : cbDecl.regions = (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).regions)
    (hcb_params : cbDecl.params = (refcellMutCbSigOf τ τ_env τ_ret rs_env cbName).toSymbolicStub.params)
    (hcb_retTy : cbDecl.retTy = toSymbolicTy τ_ret)
    (hcb_emitBack : cbDecl.emitBack = Bool.false)
    (hfind_cb_sem : lp.fnEnv cbName = some cbSem)
    (hnp_env : (toSymbolicTy τ_env).hasProjTy = Bool.false := by decide)
    (hnp_ret : (toSymbolicTy τ_ret).hasProjTy = Bool.false := by decide) :
    let _ : LLBC.Iris.LLBCGS hlc GF := LLBC.Iris.LLBCGS.ofBase lp.adtEnv lp.adtEnv_wf
    HasRefCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)) →
    HasRefcellMagicSpecs MSpecs →
    ExternFnBodySound st MSpecs lp
      (refcellWithBorrowMutExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName hnb_τ) := by
  intro instGS hrc_adt hm
  letI := instGS
  refine externFnBodySound_of_fnLean
    (ef := refcellWithBorrowMutExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName hnb_τ)
    (fLean := refcellWithBorrowMutFnOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name hnb_τ)
    hfind_sem rfl ?_
  intro instGS' γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI := instGS'
  letI := PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)
  have hm' : @HasRefcellMagicSpecs hlc GF instGS' (PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)) _ MSpecs :=
    hasRefcellMagicSpecs_of_gs_eq (rfl : instGS = instGS') hm
  dsimp only [refcellWithBorrowMutExternOf, ExternFun.ofFnLean,
    refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, EraseTuple, List.map]
    at args hl_llbc hargs_eq htm hshr
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls; simpa [hi_fd, refcellWithBorrowMutSigOf] using h
  obtain ⟨vs_r, vs_env, hvs_eq⟩ : ∃ vs_r vs_env, i.arg_pls = [vs_r, vs_env] := by
    rcases hx : i.arg_pls with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · rw [hx] at hlen_pls; cases hlen_pls
    · rw [hx] at hlen_pls; cases hlen_pls
    · exact ⟨v0, v1, rfl⟩
    · rw [hx] at hlen_pls; cases hlen_pls
  have hlen_llbc : i.arg_llbcs.length = 2 := by simpa [refcellWithBorrowMutSigOf] using hl_llbc
  obtain ⟨v_r, v_env, hv_arg_eq⟩ : ∃ v_r v_env, i.arg_llbcs = [v_r, v_env] := by
    rcases hx : i.arg_llbcs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · rw [hx] at hlen_llbc; cases hlen_llbc
    · exact ⟨v0, v1, rfl⟩
    · rw [hx] at hlen_llbc; cases hlen_llbc
  rcases args with ⟨rcid, env⟩
  change Nat at rcid
  rw [hv_arg_eq, hargs_eq] at htm hshr
  dsimp only [toDataTuple, toDataVal, List.map, List.zip_cons_cons,
    List.zip_nil_left] at htm hshr
  cases htm with
  | cons htm₀ htm₁ =>
    cases htm₁ with
    | cons htm₁ _ =>
      obtain ⟨ℓ_r, rfl, _⟩ := htm₀.inv_shr_ref
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves, List.cons_append] at hshr
      obtain ⟨x₀, shr_env, hshr_eq⟩ : ∃ x₀ shr_env, i.shrArgs = x₀ :: shr_env := by
        rcases hx : i.shrArgs with _ | ⟨x, xs⟩
        · rw [hx] at hshr; simp at hshr
        · exact ⟨x, xs, rfl⟩
      rw [hshr_eq] at hshr
      rcases x₀ with ⟨ρ_r, ℓ_r', F_r, u_r⟩
      have hrc_nb : (LLBCSharp.Ty.adt (refCellSpec τ)).hasBorrows = Bool.false :=
        (refCellSpec_hasBorrows_eq τ).trans hnb_τ
      have hrc_nr : (LLBCSharp.Ty.adt (refCellSpec τ)).hasRef = Bool.false := rfl
      simp only [LLBCSharp.IrisWP.ShrTokMatch_cons_cons, hrc_nb, hrc_nr,
        Bool.false_eq_true, ↓reduceIte] at hshr
      rcases hshr with ⟨rfl, hℓ_eq, hplain_r, _, hshr_env⟩
      subst ℓ_r'
      · cases hplain_r with
        | @adt s_r mv_r aux_r hmv_r =>
            rw [show LLBC.toModelVal (refCellSpec τ).model rcid = .nat rcid from rfl] at hshr_eq
            have hrc_adt' : HasRefCellAdtEnv (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) := by
              rw [show LLBC.Iris.LLBCGS.adtEnv = lp.adtEnv from rfl]; exact hrc_adt
            have hshr_env' :
                ShrTokMatch shr_env
                  (llbcShrLeaves (toSymbolicTy τ_env) v_env (toDataVal (toSymbolicTy τ_env) env)) :=
              hshr_env
            rw [hvs_eq, hv_arg_eq, hshr_eq]
            dsimp only [refcellWithBorrowMutExternOf, refcellWithBorrowMutPLDeclOf, ExternFun.ofFnLean]
            iintro #Hprog #Hall Hargs Htoks Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock
              %hframe Hret_sz Hret_sl Hblocks
            rcases hframe with ⟨hlen_pb, hlen_lb, henv⟩
            obtain ⟨b_r, b_env, rfl⟩ : ∃ b_r b_env, paramBlocks = [b_r, b_env] := by
              rcases hx : paramBlocks with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩
              · rw [hx] at hlen_pb; cases hlen_pb
              · rw [hx] at hlen_pb; cases hlen_pb
              · exact ⟨b0, b1, rfl⟩
              · rw [hx] at hlen_pb; cases hlen_pb
            obtain ⟨b_flag, b_cond, b_ptrv, hlb_eq⟩ :
                ∃ b_flag b_cond b_ptrv, localBlocks' = [b_flag, b_cond, b_ptrv] := by
              rcases hx : localBlocks' with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩
              · rw [hx] at hlen_lb; cases hlen_lb
              · rw [hx] at hlen_lb; cases hlen_lb
              · rw [hx] at hlen_lb; cases hlen_lb
              · exact ⟨b0, b1, b2, rfl⟩
              · rw [hx] at hlen_lb; cases hlen_lb
            subst hlb_eq
            have hr_env : calleeEnv "r" = some b_r := by simpa [PL.lookupVarBlock] using henv "r"
            have henv_env : calleeEnv "env" = some b_env := by simpa [PL.lookupVarBlock] using henv "env"
            have hflag_env : calleeEnv "flag" = some b_flag := by simpa [PL.lookupVarBlock] using henv "flag"
            have hcond_env : calleeEnv "cond" = some b_cond := by simpa [PL.lookupVarBlock] using henv "cond"
            have hptrv_env : calleeEnv "ptr_v" = some b_ptrv := by simpa [PL.lookupVarBlock] using henv "ptr_v"
            have hret_env : calleeEnv "ret" = some retBlock := by simpa [PL.lookupVarBlock] using henv "ret"
            have hzip_args : [vs_r, vs_env].zip [LLBC.Val.borrowShr ℓ_r, v_env] =
                [(vs_r, LLBC.Val.borrowShr ℓ_r), (vs_env, v_env)] := rfl
            irevert Hargs; rw [hzip_args]; iintro Hargs
            icases BigSepL.bigSepL_cons.mp $$ Hargs with ⟨⟨_, Hown_r⟩, Hargs_tl⟩
            icases BigSepL.bigSepL_cons.mp $$ Hargs_tl with ⟨⟨%his_env, Hown_env⟩, _⟩
            irevert Hown_r
            unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
            iintro ⟨⟨%a_r, #Haddr_r, %hvs_r_eq⟩, _⟩
            subst hvs_r_eq
            irevert Hown_env
            dsimp only [Prod.fst, Prod.snd]
            rw [← LLBC.Iris.HasValConcretizes.eq_def, ← LLBC.Iris.ownValCellsNoAddr.eq_def,
              show iprop(LLBC.Iris.HasValConcretizes (GF := GF) v_env vs_env ∗
                  LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_env) =
                LLBC.Iris.ownVal (GF := GF) γt v_env vs_env from rfl]
            iintro Hown_env
            have hc_len_env :
                LLBC.Iris.ownVal (GF := GF) γt v_env vs_env ⊢
                  ⌜vs_env.length = τ_env.sizeof⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt v_env vs_env := by
              iintro H
              unfold LLBC.Iris.ownVal
              icases H with ⟨Hconcr, Hno⟩
              icases LLBC.Iris.HasValConcretizes.length_eq $$ Hconcr with %hlen_concr
              have hvsz : v_env.sizeof = τ_env.sizeof := by
                have h1 := tyMatchesLLBC_sizeof_eq htm₁
                rwa [toSymbolicTy_sizeof_eq] at h1
              isplitl []; · ipureintro; exact hlen_concr.trans hvsz
              · iframe Hconcr Hno
            icases hc_len_env $$ Hown_env with ⟨%hlen_env, Hown_env⟩
            irevert Htoks
            dsimp only [rawShrTokBag, rawShrTok, List.map]
            iintro ⟨⟨%a_f, Hshr_r', _⟩, Htoks_env⟩
            icases shrLoanTokFrac_extract_uniform γt ℓ_r F_r
                (.adtShr (refCellSpec τ) (.nat rcid) aux_r) $$ Hshr_r' with
              ⟨%q_r, Hshr_r, Hrest_r⟩
            irevert Hshr_r
            unfold LLBC.Iris.shrLoanTok
            iintro ⟨%a_r', #Haddr_r', Hshr_cells⟩
            icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr_r Haddr_r' with %ha_eq
            subst ha_eq
            irevert Hshr_cells
            unfold LLBC.Iris.shrValCells
            rw [hrc_adt' τ]
            dsimp only [refCellSemAdtEntry]
            unfold refCellAdtShr
            iintro ⟨%rcid', %γ_rd, %γ_pk, %γ_sh_f, %γ_sh_v, %γ_na, %cid_f, %cid_v,
              ⟨%hmv_eq, %haux_eq, _⟩, #Hcf, Hof, #Hcv, Hov, #Hna, Hona⟩
            injection hmv_eq with hrcid_eq
            subst hrcid_eq
            irevert Hblocks
            simp only [List.zip_cons_cons, List.zip_nil_left,
              List.cons_append, List.nil_append, List.replicate, PL.Iris.ownBlocks]
            iintro ⟨Hbr_sz, Hbr_sl, Henv_sz, Henv_sl,
              Hbf_sz, Hbf_sl, Hbc_sz, Hbc_sl, Hbp_sz, Hbp_sl, _⟩
            icases (PL.Iris.pointsToSlice_singleton ⟨b_r, 0⟩ (.own 1) (.ptr a_r)).mp $$ Hbr_sl with Hbr_c
            icases (PL.Iris.pointsToSlice_singleton ⟨b_flag, 0⟩ (.own 1) .bot).mp $$ Hbf_sl with Hbf
            icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbc_sl with Hbc
            icases (PL.Iris.pointsToSlice_singleton ⟨b_ptrv, 0⟩ (.own 1) .bot).mp $$ Hbp_sl with Hbp
            have h_ret : eraseTy (toSymbolicTy τ_ret) =
                LLBCSharp.EraseReturn (E := SpecE)
                  (refcellWithBorrowMutSigOf τ τ_env τ_ret rs_env name).toSymbolicStub := by
              rw [LLBCSharp.EraseReturn,
                refcellWithBorrowMutSig_noMut τ τ_env τ_ret rs_env name hnb_τ hnb_env hnb_ret]
              simp [refcellWithBorrowMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy]
            irevert Hwp
            dsimp only [refcellWithBorrowMutFnOf]
            erw [wpWithFail_cast_ret _ h_ret]
            dsimp only [refcellWithBorrowMutCore, SpecE.call]
            rw [wpWithFail_bind_eq]
            iintro Hwp
            unfold LLBC.Iris.LWP
            iintro Hth
            irevert Hth
            unfold LLBC.Iris.LLBCThread
            iintro ⟨%Ω, %hΩ_wf, Hloc, Hcells, HnaPool⟩
            isplit_half Hona with Hona1 Hona2
            isplit_half Hof with Hof1 Hof2
            isplit_half Hov with Hov1 Hov2
            iapply _root_.Iris.fupd_wp
            imod (LLBC.Iris.NaCInv.acc (CoPset.subseteq_trans (unsyncN_rcid_sub_syncN rcid) hsub)
                (CoPset.subseteq_top)) $$ Hna Hona1 HnaPool with ⟨Hlat, HnaPool_open, Hclose_na⟩
            letI : LeanDev.ITree.Iris.HasMagicSpecs GF SpecE := { mspecs := MSpecs γt }
            irevert Henv_sz; rw [hlen_env]; iintro Henv_sz
            ihave #Hall' : iprop(□ LLBCSharp.IrisWP.ProgFnSpecs γt st E lp.toSymbolicProg lp.fnEnv) $$ []
            · imodintro; iapply Hall $$ []; ipureintro; exact hsub
            imodintro
            have hb_cw :
                PL.Iris.Expr.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv] retBlock τ_ret.sizeof
                  (PL.Iris.toRuntimeStmt calleeEnv
                    ((PL.Stmt.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                      ((PL.Stmt.assign (.var "cond")
                          (.binop .eq (.copy (.var "flag")) (.lit (.int 0)))).seq
                        (.ite (.copy (.var "cond"))
                          ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int (-1))))).seq
                            ((PL.Stmt.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1))).seq
                              ((PL.Stmt.call (.var "ret") cbName
                                  [.copy (.var "ptr_v"), .copy (.var "env") τ_env.sizeof] .abort).seq
                                ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int 0)))).seq
                                  .ret))))
                          .panic)))) =
                (PL.Iris.EctxItem.callWrap [b_r, b_env, b_flag, b_cond, b_ptrv] retBlock
                  τ_ret.sizeof).fillItem
                  (PL.Iris.toRuntimeStmt calleeEnv
                    ((PL.Stmt.assign (.var "flag") (.op (.copy (.proj (.deref (.var "r")) 0)))).seq
                      ((PL.Stmt.assign (.var "cond")
                          (.binop .eq (.copy (.var "flag")) (.lit (.int 0)))).seq
                        (.ite (.copy (.var "cond"))
                          ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int (-1))))).seq
                            ((PL.Stmt.assign (.var "ptr_v") (.rawPtr (.proj (.deref (.var "r")) 1))).seq
                              ((PL.Stmt.call (.var "ret") cbName
                                  [.copy (.var "ptr_v"), .copy (.var "env") τ_env.sizeof] .abort).seq
                                ((PL.Stmt.assign (.proj (.deref (.var "r")) 0) (.op (.lit (.int 0)))).seq
                                  .ret))))
                          .panic)))) := rfl
            pl_step
            try dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
              PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, List.map]
            rw [hr_env, hptrv_env, henv_env, hret_env, hflag_env, hcond_env]
            dsimp only
            pl_step
            repeat pl_bind
            iapply PL.Iris.wp_load_cell $$ Hbr_c
            iintro !> Hbr_c'
            dsimp only [PL.Iris.EctxItem.fillItem]
            iapply _root_.Iris.fupd_wp
            have hspec_enter :
                refcellMagicSpec (hlc := hlc) (GF := GF) γt
                  { domain := "refcell", op := "mut_enter", args := [.adt "RefCell" (.nat rcid)],
                    extra := some (1, .bot τ),
                    ret := .optData (eraseTyData (toSymbolicTy τ)) } =
                some
                  { Idx := LLBCSharp.DataVal
                    Pre := fun hv => iprop(⌜eraseTyData (toSymbolicTy τ) = eraseTyData (toSymbolicTy τ) ∧
                        LLBCSharp.DataValHasTy hv (eraseTyData (toSymbolicTy τ))⌝ ∗
                      refCellModel rcid (1 : _root_.Iris.Qp).half (hv, 0))
                    Post := fun hv res =>
                      match res with
                      | none => iprop(False)
                      | some z => iprop(⌜toDataValD (eraseTyData (toSymbolicTy τ)) z = hv⌝) } := by
              simp only [refcellMagicSpec]
              congr 1; congr 1
              funext hv res
              cases res <;> dsimp only <;> rfl
            imod (wpWith_refcell_unpack hm'
                { domain := "refcell", op := "mut_enter", args := [.adt "RefCell" (.nat rcid)],
                  extra := some (1, .bot τ),
                  ret := .optData (eraseTyData (toSymbolicTy τ)) } rfl _ _ hspec_enter) $$ Hwp with
              ⟨%hv_spec, ⟨⟨_, %hval_spec⟩, Hmfrag⟩, Hpost_enter⟩
            irevert Hlat
            unfold P_refcell
            iintro Hlat
            icases Hlat with (Hidle | Hmut | Hread)
            · icases Hidle with ⟨%v_old, %hv_old, %q_idle, %hplain_old, Hff, Hperm, Hmauth, Hrd_empty, Hpk_idle⟩
              icases refCellModel_agree $$ Hmfrag Hmauth with %heq_m
              injection heq_m with hhv_eq _
              subst hhv_eq
              irevert Hperm
              unfold cellInnerPerm
              iintro ⟨%vs_old, Hfv, HI_old⟩
              icases (_root_.Iris.BI.persistent_entails_left
                  ((LLBC.Iris.evalTySem LLBC.Iris.LLBCGS.adtEnv τ).own_wf γt v_old vs_old)) $$ HI_old with
                ⟨HI_old, ⟨%hlen_old, _⟩⟩
              have hlen_old' : vs_old.length = τ.sizeof := hlen_old.trans hplain_old.sizeof_eq
              imod (LLBC.Iris.pcell_checkout
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)) $$
                  Hcf Hof1 Hff with ⟨%_, Hsl_f, Hff_none, Hpkf_half, Hof_half⟩
              imod (LLBC.Iris.pcell_checkout
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_v) hsub)) $$
                  Hcv Hov1 Hfv with ⟨%_, Hsl_v, Hfv_none, Hpkv_half, Hov_half⟩
              imod (refCellModel_update (_root_.Iris.Qp.half_add_half 1) (hv_spec, (-1 : Int))) $$
                  Hmfrag Hmauth with ⟨Hm_mut_keep, Hm_mut_inv⟩
              have hplain_own_sym : OwnPlainValTy (toSymbolicTy τ) v_old hv_spec := by
                apply OwnPlainValTy.to_llbc.mpr
                simpa [toLLBCTy_toSymbolicTy] using hplain_old
              obtain ⟨z_enter, hz_enter⟩ := exists_of_dataValHasTy hplain_own_sym.valHasType
              ispecialize Hpost_enter $$ %(some z_enter) []
              · ipureintro; exact hz_enter
              imod Hpost_enter with Hwp_after_enter
              irevert Hwp_after_enter
              dsimp only
              iintro Hwp_cb
              imodintro
              icases (PL.Iris.pointsToSlice_singleton a_r (.own 1) (.lit (.int 0))).mp $$ Hsl_f with Har_c
              pl_step; pl_step; pl_step; pl_step
              iapply (wp_refcell_with_borrow_mut_enter_from_cond (st := st) (E := E)) $$
                Hbr_c' Har_c Hbf Hbc
              iintro !> Hbr_c'' Hsl_f' Hbf'' Hbc'
              iapply _root_.Iris.fupd_wp
              imod (LLBC.Iris.pcell_checkin
                  (CoPset.subseteq_trans (LLBC.Iris.pcellN_cid_sub_syncN cid_f) hsub)
                  (vs' := [.lit (.int (-1))])) $$ Hcf [] Hsl_f' Hff_none Hpkf_half Hof_half with
                ⟨Hff', Hof1'⟩
              · ipureintro; rfl
              icombine_half Hof1' Hof2 as Hof_full
              imod Hclose_na $$ [Hff' Hfv_none Hm_mut_inv Hrd_empty HnaPool_open] with ⟨Hona1', HnaPool'⟩
              · iframe HnaPool_open
                inext
                iright; ileft
                iexists hv_spec
                iframe Hff' Hfv_none Hm_mut_inv Hrd_empty
              icombine_half Hona1' Hona2 as Hona_full
              imodintro
              have hcw := wp_refcell_with_borrow_mut_cb_and_exit (st := st) hrc_adt' hm' hsub τ τ_env τ_ret rs_env
                  hnb_τ hnb_env hnb_ret hno0_env hno0_ret hrs_nd hfind_cb_decl hcb_regions hcb_params hcb_retTy hcb_emitBack hfind_cb_sem
                  hnp_env hnp_ret hi_fd
                  hshr_eq hv_arg_eq htm₁ hshr_env' his_env hlen_env rcid aux_r
                  γ_rd γ_pk γ_sh_f γ_sh_v γ_na cid_f cid_v rfl haux_eq a_r
                  b_r b_env b_flag b_cond b_ptrv retBlock
                  (.lit (.int 0)) (.lit (.int 1)) .bot
                  hr_env henv_env hflag_env hcond_env hptrv_env hret_env
                  v_old vs_old hv_spec hplain_old hlen_old' z_enter hz_enter q_idle q_r rfl
                  (Φ_fail_cb := (refcellWithBorrowMutExternOf τ τ_env τ_ret rs_env hnb_env hnb_ret cbSem name cbName hnb_τ).fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fnLeanFailPost_onAbort _ _ _)
              dsimp only [PL.Iris.EctxItem.fillItem, LLBC.Iris.LLBCThread] at hcw
              iapply hcw $$
                Hall' Haddr_r [Hrest_r] Hcf Hcv [] Hona_full Hof_full Hpkv_half Hov_half Hov2
                Hm_mut_keep Hpk_idle Hsl_v HI_old Hown_env Htoks_env [Hloc Hcells HnaPool']
                Hret_sz Hret_sl Hbr_sz Hbr_c'' Henv_sz Henv_sl Hbf_sz Hbf'' Hbc_sz Hbc' Hbp_sz Hbp [Hwp_cb]
              · iintro Hshr_tok
                unfold rawShrTok
                iexists a_r
                isplitl [Hshr_tok Hrest_r]
                · iapply Hrest_r
                  irevert Hshr_tok
                  unfold LLBC.Iris.shrLoanTok
                  dsimp only [LLBC.Iris.shrValCells]
                  rw [hrc_adt' τ]
                  dsimp only [refCellSemAdtEntry]
                  unfold refCellAdtShr P_refcell cellInnerPerm
                  iintro $
                · iexact Haddr_r
              · unfold P_refcell cellInnerPerm; iexact Hna
              · iexists Ω; isplitl []; · ipureintro; exact hΩ_wf
                · iframe Hloc Hcells HnaPool'
              · dsimp only [SpecE.call]
                iapply wpWithFail_congr $$ Hwp_cb
                ipureintro; refine ⟨rfl, HEq.rfl, rfl, rfl, rfl, funext fun _ => rfl⟩
            · icases Hmut with ⟨%hv_m, -, -, Hmauth_m, -⟩
              icases refCellModel_agree $$ Hmfrag Hmauth_m with %hbad
              injection hbad with _ hbad_z
              exact absurd hbad_z (by omega)
            · icases Hread with ⟨%guards, %_, %_, %_, %_, %_, ⟨-, %hne_g, -⟩, -, -, -, Hmauth_m, -⟩
              icases refCellModel_agree $$ Hmfrag Hmauth_m with %hbad
              injection hbad with _ hbad_z
              have : 1 ≤ guards.length := by
                cases guards with
                | nil => exact absurd rfl hne_g
                | cons _ _ => simp
              exact absurd hbad_z (by omega)
        | _ => cases hmv_r

end RefCellSoundness

end LeanDev.LLBC.RefCellLib
