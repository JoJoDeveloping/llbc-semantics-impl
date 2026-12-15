import LeanDev.LLBC.Extern
import LeanDev.LLBCSharp.Extern
import LeanDev.LLBCSharp.SpecE
import LeanDev.LLBCSharp.IrisWP.FnSoundNested

/-!
# `Box::leak` on Mutable Reference (`LeanDev/Examples/Lib/BoxLeakMut.lean`)

End-to-end low-level `PL` implementation and Stage 1b nested-borrow Iris soundness proof for
`box_leak_mut<'b, 'a>(y : &'a mut i32) -> &'b mut (&'a mut i32)` against
`StmtSoundNested.funSpecPreNested` / `StmtSoundNested.funSpecPostNested` and
`FnSoundNested.funSpecPreBodyNested`.
-/

namespace LeanDev.LLBC.BoxLeakMutLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.BI _root_.Iris.BI.BigSepL _root_.Iris.ProofMode

/-! ## 1. Signature, `PL` Body, `ITree` Model, & Well-Formedness -/

section Definitions

/-- Region `'b` (outer region). -/
abbrev rB : RegionVar := 0

/-- Region `'a` (inner region nested under `'b`). -/
abbrev rA : RegionVar := 1

/-- LLBC signature `box_leak_mut<'b, 'a>(y : &'a mut i32) -> &'b mut (&'a mut i32)`
    (matching `NestedMutSwap.boxLeakMutSig`). -/
def boxLeakMutSig : LLBC.FunSig :=
  { name := "box_leak_mut"
    regions := [rB, rA]
    params := [("y", .refMut rA .int)]
    retTy := .refMut rB (.refMut rA .int) }

/-- Low-level `PL` body for `box_leak_mut`:
    allocates a 1-word heap cell `blk` (intentionally never freed = `Box::leak`),
    stores the argument pointer `y` into `*blk`, writes `blk` to `ret`, and returns. -/
def boxLeakMutPLDecl (name : String := "box_leak_mut") : PL.FunDecl :=
  { name
    params := ["y"]
    locals := [("blk", 1)]
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.alloc (.var "blk") 1)
        (.seq (.assign (.deref (.var "blk")) (.op (.copy (.var "y") 1)))
          (.seq (.assign (.var "ret") (.op (.copy (.var "blk") 1))) .ret)) }

/-- Polymorphic pure `ITree` model for `box_leak_mut` matching `NestedMutSwap.boxLeakMutStub`:
    forward returns `y`, and `back_b`, `pipe_a`, and `main_a` each forward `x`. -/
def boxLeakMutStub {Eff : LeanDev.ITree.Effect} :
    Int → ITree (BaseE ⊕ₑ Eff) (Int × (Int → ITree (BaseE ⊕ₑ Eff) Int) ×
      (Int → ITree (BaseE ⊕ₑ Eff) Int) × (Int → ITree (BaseE ⊕ₑ Eff) Int)) :=
  fun y => pure (y, (fun x => pure x), (fun x => pure x), (fun x => pure x))

/-- `FnLeanNested` wrapper over `boxLeakMutSig.toSymbolicStub`. -/
def boxLeakMutCore {Eff : LeanDev.ITree.Effect} :
    LLBCSharp.FnLeanNested Eff boxLeakMutSig.toSymbolicStub :=
  boxLeakMutStub

/-- Bundled `FnSem Eff` for `box_leak_mut`. -/
def boxLeakMutSem (Eff : LeanDev.ITree.Effect := SpecE) : LLBCSharp.FnSem Eff :=
  LLBCSharp.wrapFnToSemNested boxLeakMutSig.toSymbolicStub boxLeakMutCore

theorem boxLeakMut_wellFormed :
    boxLeakMutPLDecl.MatchesLLBCSig boxLeakMutSig ∧ boxLeakMutSig.regions.Nodup := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (simp only [boxLeakMutPLDecl, boxLeakMutSig,
      List.map, List.cons_append, List.nil_append]; decide)

end Definitions

/-! ## 2. Low-Level `PL` Execution Rule (`wp_box_leak_mut_pl_body`) -/

section PLBody

theorem wp_box_leak_mut_pl_body {hlc : HasLC} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {Φ : PL.Iris.RtVal → IProp GF}
    {calleeEnv : PL.Iris.VarEnv} {b_y b_blk retBlock : PL.BlockId} {a_y : PL.Addr}
    (hy : calleeEnv "y" = some b_y)
    (hblk : calleeEnv "blk" = some b_blk)
    (hret : calleeEnv "ret" = some retBlock) :
    (retBlock ↦sz 1) -∗
    (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
    PL.Iris.ownBlocks [(b_y, [.ptr a_y]), (b_blk, [.bot])] -∗
    ▷ (∀ (bi : PL.BlockId),
      (bi ↦sz 1) -∗
      (⟨bi, 0⟩ ↦slice [.ptr a_y]) -∗
      |={E}=> Φ (.val [.ptr ⟨bi, 0⟩])) -∗
    WP (PL.Iris.Expr.callWrap [b_y, b_blk] retBlock 1
        (PL.Iris.toRuntimeStmt calleeEnv boxLeakMutPLDecl.body)) @ st; E {{ Φ }} := by
  dsimp only [PL.Iris.ownBlocks, boxLeakMutPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hy, hblk, hret]
  dsimp only
  iintro Hret_sz Hret_sl ⟨Hby_sz, Hby_sl, Hbb_sz, Hbb_sl, _⟩ Hcont
  rw [← show (PL.Iris.EctxItem.callWrap [b_y, b_blk] retBlock 1).fillItem _ =
      PL.Iris.Expr.callWrap [b_y, b_blk] retBlock 1 _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap [b_y, b_blk] retBlock 1))
  rw [← show (PL.Iris.EctxItem.seq _).fillItem _ = PL.Iris.Expr.seq _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.seq _))
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ = PL.Iris.Expr.store _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR _))
  iapply PL.Iris.wp_alloc
  iintro !> %bi Hbi_sz Hbi_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_store (old_vs := [.bot]) (v := [.ptr ⟨bi, 0⟩]) (by nofun) rfl) $$ Hbb_sl
  iintro !> Hbb_sl
  iapply PL.Iris.wp_seq_val; iintro !>
  rw [← show (PL.Iris.EctxItem.seq _).fillItem _ = PL.Iris.Expr.seq _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.seq _))
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ = PL.Iris.Expr.store _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR _))
  iapply (PL.Iris.wp_load rfl (by nofun)) $$ Hby_sl
  iintro !> Hby_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  rw [← show (PL.Iris.EctxItem.storeL _).fillItem _ = PL.Iris.Expr.store _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeL _))
  iapply (PL.Iris.wp_load rfl (by nofun)) $$ Hbb_sl
  iintro !> Hbb_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_store (old_vs := List.replicate 1 .bot) (v := [.ptr a_y]) (by nofun) rfl) $$ Hbi_sl
  iintro !> Hbi_sl
  iapply PL.Iris.wp_seq_val; iintro !>
  rw [← show (PL.Iris.EctxItem.seq _).fillItem _ = PL.Iris.Expr.seq _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.seq _))
  rw [← show (PL.Iris.EctxItem.storeR _).fillItem _ = PL.Iris.Expr.store _ _ from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.storeR _))
  iapply (PL.Iris.wp_load rfl (by nofun)) $$ Hbb_sl
  iintro !> Hbb_sl
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply (PL.Iris.wp_store (old_vs := [.bot]) (v := [.ptr ⟨bi, 0⟩]) (by nofun) rfl) $$ Hret_sl
  iintro !> Hret_sl
  iapply PL.Iris.wp_seq_val; iintro !>
  iapply PL.Iris.wp_val
  iapply _root_.Iris.fupd_wp
  imod Hcont $$ %bi Hbi_sz Hbi_sl with HΦ
  imodintro
  have hcall_ret :
      ⊢@{IProp GF}
        PL.Iris.ownBlocks [(b_y, [.ptr a_y]), (b_blk, [.ptr ⟨bi, 0⟩])] -∗
        (retBlock ↦sz 1) -∗
        (⟨retBlock, 0⟩ ↦slice [.ptr ⟨bi, 0⟩]) -∗
        ▷ Φ (.val [.ptr ⟨bi, 0⟩]) -∗
        WP (PL.Iris.Expr.callWrap [b_y, b_blk] retBlock 1 (.val (.eff .ret))) @ st; E {{ Φ }} :=
    PL.Iris.wp_callWrap_ret [(b_y, [.ptr a_y]), (b_blk, [.ptr ⟨bi, 0⟩])]
      (localBlocks := [b_y, b_blk]) (retSz := 1) (v_ret := [.ptr ⟨bi, 0⟩]) rfl rfl
  iapply hcall_ret $$ [Hby_sz Hby_sl Hbb_sz Hbb_sl] Hret_sz Hret_sl
  · dsimp only [PL.Iris.ownBlocks]; iframe Hby_sz Hby_sl Hbb_sz Hbb_sl
  · iintro !>; iexact HΦ

end PLBody

/-! ## 3. Stage 1b Soundness against `funSpecPreNested` / `funSpecPostNested` -/

section NestedSoundness

private theorem ownVal_borrowMut_elim' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (v : LLBC.Val) (vs : PL.PLVal) :
    LLBC.Iris.ownVal (GF := GF) γt (.borrowMut ℓ v) vs ⊢
      ∃ a : PL.Addr, (ℓ ↦addr a) ∗ ⌜vs = [.ptr a]⌝ ∗ LLBC.Iris.ownValCells γt a v := by
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  iintro ⟨⟨%a, #Haddr, %hvs⟩, ⟨%a', #Haddr', Hcells⟩⟩
  icases LLBC.Iris.loanAddrTok_agree_wand $$ Haddr Haddr' with %ha_eq
  subst ha_eq
  iexists a
  iframe Haddr Hcells
  ipureintro; exact hvs

private theorem ownVal_borrowMut_intro' {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (a : PL.Addr) (v : LLBC.Val) :
    (ℓ ↦addr a) -∗
    LLBC.Iris.ownValCells (GF := GF) γt a v -∗
    LLBC.Iris.ownVal γt (.borrowMut ℓ v) [.ptr a] := by
  iintro #Haddr Hcells
  unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
  isplitl []
  · iexists a; iframe Haddr; ipureintro; rfl
  · iexists a; iframe Haddr Hcells

private theorem ownValCells_eq_mutLoanTok {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ℓ : LLBC.Loan) (v : LLBC.Val) :
    LLBC.Iris.ownValCellsNoAddr (GF := GF) γt (.borrowMut ℓ v) = (ℓ ↦mut[γt] v) :=
  rfl

private theorem tyMatchesLLBC_refMut_int_inv {r : RegionVar} {v : LLBC.Val} {hv : DataVal}
    (htm : TyMatchesLLBC (.refMut r .int) v hv) :
    ∃ (ℓ : LLBC.Loan) (n : Int), v = .borrowMut ℓ (.lit (.int n)) ∧ hv = .lit (.int n) := by
  cases htm with
  | plain hnb _ =>
    simp [LLBCSharp.Ty.hasBorrows] at hnb
  | «mut» _ hplain =>
    cases hplain with
    | int n => exact ⟨_, n, rfl, rfl⟩
  | mutProj hnb _ _ =>
    simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem symTyMatchesOwn_refMut_int_inv {r : RegionVar} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn (.refMut r .int) v hv) :
    ∃ (ℓ : LLBC.Loan) (v_in : LLBC.Val) (n : Int),
      v = .borrowMut ℓ v_in ∧ v_in.hasOuterLoan = Bool.false ∧
      hv = .lit (.int n) ∧ OwnPlainValTy .int v_in (.lit (.int n)) := by
  cases h with
  | refMut _ houter _ _ ht hplain =>
    cases ht with
    | litInt n =>
      exact ⟨_, _, n, rfl, houter, rfl, hplain rfl⟩

private theorem boxLeakMut_pair_eq {Eff : LeanDev.ITree.Effect} (b1 b2 b3 : BackClosure Eff) :
    pairRegionsWithNestedBacks boxLeakMutSig.toSymbolicStub.regions
      (nestedInnerRegionsOf boxLeakMutSig.toSymbolicStub.regions
        (boxLeakMutSig.toSymbolicStub.params.map Prod.snd)
        boxLeakMutSig.toSymbolicStub.retTy)
      [b1, b2, b3] =
    [(rB, false, [b1]), (rA, true, [b2, b3])] :=
  rfl

private theorem boxLeakMut_shrLeaves_nil (ℓ_y : LLBC.Loan) (n : Int) :
    ((boxLeakMutSig.toSymbolicStub.params.zip
        ([.borrowMut ℓ_y (.lit (.int n))].zip [.lit (.int n)])).flatMap fun q =>
      (if boxLeakMutSig.toSymbolicStub.isStage1aFlatSig then llbcShrLeaves
       else if boxLeakMutSig.toSymbolicStub.isStage1bNested2Sig then llbcShrLeavesNested
       else llbcShrLeavesDag) q.1.2 q.2.1 q.2.2) = [] :=
  rfl

private theorem boxLeakMut_loans_rB (ℓ_b ℓ_y : LLBC.Loan) (n : Int) :
    llbcLoansAt rB boxLeakMutSig.toSymbolicStub.retTy (.borrowMut ℓ_b (.borrowMut ℓ_y (.lit (.int n)))) =
      [(ℓ_b, .refMut rA .int)] :=
  rfl

private theorem boxLeakMut_loans_rA (ℓ_b ℓ_y : LLBC.Loan) (n : Int) :
    llbcLoansAt rA boxLeakMutSig.toSymbolicStub.retTy (.borrowMut ℓ_b (.borrowMut ℓ_y (.lit (.int n)))) =
      [] :=
  rfl

private theorem boxLeakMut_mutProj_ret (r : RegionVar) (ℓ_b ℓ_y : LLBC.Loan) (n : Int) :
    llbcMutProjSlotsAt r boxLeakMutSig.toSymbolicStub.retTy
      (.borrowMut ℓ_b (.borrowMut ℓ_y (.lit (.int n)))) = [] := by
  cases r <;> rfl

private theorem boxLeakMut_adtShr_ret (r : RegionVar) (ℓ_b ℓ_y : LLBC.Loan) (n : Int) :
    adtShrSlotsAt r boxLeakMutSig.toSymbolicStub.retTy
      (.borrowMut ℓ_b (.borrowMut ℓ_y (.lit (.int n)))) = [] := by
  cases r <;> rfl

private theorem boxLeakMut_nestedAdtShr_ret (ℓ_b ℓ_y : LLBC.Loan) (n : Int) :
    llbcNestedAdtShrSlotsAt rA boxLeakMutSig.toSymbolicStub.retTy
      (.borrowMut ℓ_b (.borrowMut ℓ_y (.lit (.int n)))) = [] :=
  rfl

private theorem boxLeakMut_mutProj_param (r : RegionVar) (ℓ_y : LLBC.Loan) (n : Int) :
    (boxLeakMutSig.toSymbolicStub.params.zip [.borrowMut ℓ_y (.lit (.int n))]).flatMap
      (fun q => llbcMutProjSlotsAt r q.1.2 q.2) = [] := by
  cases r <;> rfl

private theorem boxLeakMut_nestedParamMut_param (ℓ_y : LLBC.Loan) (n : Int) :
    (boxLeakMutSig.toSymbolicStub.params.zip [.borrowMut ℓ_y (.lit (.int n))]).flatMap
      (fun q => llbcNestedParamMutSlotsAt rA q.1.2 q.2) = [] :=
  rfl

private theorem boxLeakMut_adtShr_param (r : RegionVar) (ℓ_y : LLBC.Loan) (n : Int) :
    (boxLeakMutSig.toSymbolicStub.params.zip [.borrowMut ℓ_y (.lit (.int n))]).flatMap
      (fun q => adtShrSlotsAt r q.1.2 q.2) = [] := by
  cases r <;> rfl

private theorem boxLeakMut_adtShr_nested_param (ℓ_y : LLBC.Loan) (n : Int) :
    (boxLeakMutSig.toSymbolicStub.params.zip [.borrowMut ℓ_y (.lit (.int n))]).flatMap
      (fun q => adtShrSlotsAt rA q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt rA q.1.2 q.2) = [] :=
  rfl

private theorem boxLeakMut_borrowsOut_rB (ℓ_y : LLBC.Loan) (n : Int) :
    llbcBorrowsOutListAtNested rB
      boxLeakMutSig.toSymbolicStub.params [.borrowMut ℓ_y (.lit (.int n))] = [] :=
  rfl

private theorem boxLeakMut_borrowsOut_rA (ℓ_y : LLBC.Loan) (n : Int) :
    llbcBorrowsOutListAtNested rA
      boxLeakMutSig.toSymbolicStub.params [.borrowMut ℓ_y (.lit (.int n))] =
      [(ℓ_y, .int)] :=
  rfl

private theorem boxLeakMut_waitingInners_rB :
    (nestedInnerRegionsOf boxLeakMutSig.toSymbolicStub.regions
      (boxLeakMutSig.toSymbolicStub.params.map Prod.snd)
      boxLeakMutSig.toSymbolicStub.retTy).filter
        (fun ρ_in =>
          (outerRegionsOfInnerTys (boxLeakMutSig.toSymbolicStub.params.map Prod.snd)
            boxLeakMutSig.toSymbolicStub.retTy ρ_in).contains rB) = [rA] :=
  rfl

private theorem boxLeakMut_outerChildLen_rB :
    (boxLeakMutSig.toSymbolicStub.outerChildDataTysAt rB).length = 1 :=
  rfl

private theorem boxLeakMut_pendLoans_rA (ℓ_y : LLBC.Loan) (n : Int) :
    llbcNestedPendingLoansListAt rA boxLeakMutSig.toSymbolicStub.params
      [.borrowMut ℓ_y (.lit (.int n))] = [] :=
  rfl

private theorem boxLeakMut_outerParents_rA :
    ((outerRegionsOfInnerTys (boxLeakMutSig.toSymbolicStub.params.map Prod.snd)
        boxLeakMutSig.toSymbolicStub.retTy rA).filter
        (fun ρ' => boxLeakMutSig.toSymbolicStub.regions.contains ρ')).map
      (fun ρ' => (ρ', (boxLeakMutSig.toSymbolicStub.outerChildDataTysAt ρ').length)) = [(rB, 1)] :=
  rfl

private theorem boxLeakMut_pendBorrows_rA (ℓ_b ℓ_y : LLBC.Loan) (n : Int) :
    llbcNestedPendingBorrowsAt rA boxLeakMutSig.toSymbolicStub.retTy
      (.borrowMut ℓ_b (.borrowMut ℓ_y (.lit (.int n)))) = [(ℓ_b, .refMut rA .int)] :=
  rfl

private theorem boxLeakMut_remLen_rA :
    (boxLeakMutSig.toSymbolicStub.remSlotTysFor rA).length = 0 :=
  rfl

private theorem boxLeakMut_nestedRetMutProj_rA (ℓ_b ℓ_y : LLBC.Loan) (n : Int) :
    llbcNestedRetMutProjSlotsAt rA boxLeakMutSig.toSymbolicStub.retTy
      (.borrowMut ℓ_b (.borrowMut ℓ_y (.lit (.int n)))) =
      [(.refMut rA .int, .borrowMut ℓ_y (.lit (.int n)))] :=
  rfl

private theorem boxLeakMut_emitBack :
    (!boxLeakMutSig.toSymbolicStub.emitBack) = Bool.true :=
  rfl

/-- Shared PL + Iris Stage 1b soundness proof for `box_leak_mut` parameterized over a
    (later-guarded) ITree WP `▷ wpMWithFail E i.Φ_fail (f_sem i.arg_hvs) i.Ψ_itree`. -/
private theorem boxLeakMut_funSpec_core {hlc : HasLC} (st : Iris.Stuckness) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv Eff}
    (hfind_sem : fnEnv "box_leak_mut" = some (boxLeakMutSem Eff))
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog)
    (hi_fn : i.fnName = "box_leak_mut")
    (hi_fd : i.fd = boxLeakMutSig.toSymbolicStub)
    (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId)
    (hlen_p : paramBlocks.length = i.arg_pls.length)
    (hlen_l : localBlocks'.length = boxLeakMutPLDecl.locals.length)
    (hcallerEnv : ∀ x, calleeEnv x =
      PL.lookupVarBlock
        (boxLeakMutPLDecl.params.zip paramBlocks ++
          (boxLeakMutPLDecl.retVar, retBlock) ::
            (boxLeakMutPLDecl.locals.map Prod.fst).zip localBlocks') x) :
    ⊢@{IProp GF}
      (∃ (f_sem : FnSem Eff),
        ⌜fnEnv i.fnName = some f_sem ∧
          i.arg_llbcs.length = i.fd.params.length ∧ i.arg_hvs.length = i.fd.params.length ∧
          List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2)
            i.fd.params (i.arg_llbcs.zip i.arg_hvs) ∧
          ShrTokMatch i.shrArgs ((i.fd.params.zip (i.arg_llbcs.zip i.arg_hvs)).flatMap fun q =>
            (if i.fd.isStage1aFlatSig then llbcShrLeaves
             else if i.fd.isStage1bNested2Sig then llbcShrLeavesNested
             else llbcShrLeavesDag) q.1.2 q.2.1 q.2.2)⌝ ∗
        ([∗list] p ∈ i.arg_pls.zip i.arg_llbcs,
          ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) ∗
        rawShrTokBag γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        ▷ wpMWithFail E i.Φ_fail (f_sem i.arg_hvs) i.Ψ_itree) -∗
      (retBlock ↦sz boxLeakMutPLDecl.retSz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate boxLeakMutPLDecl.retSz .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
        localBlocks'.zip (boxLeakMutPLDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock boxLeakMutPLDecl.retSz
          (PL.Iris.toRuntimeStmt calleeEnv boxLeakMutPLDecl.body))
        st E (funSpecPostNested γt E i) := by
  iintro ⟨%f_sem, %hmeta, Hargs, _Hshr_in, Hwp⟩ Hret_sz Hret_sl Hblocks
  rcases hmeta with ⟨hfn_eq, hlen_llbc, hlen_hvs, htm_args, hshr_match⟩
  rw [hi_fn, hfind_sem] at hfn_eq
  cases hfn_eq
  have hlen_pls1 : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h; exact h
  have hlen_llbc1 : i.arg_llbcs.length = 1 := by rw [hi_fd] at hlen_llbc; exact hlen_llbc
  have hlen_hvs1 : i.arg_hvs.length = 1 := by rw [hi_fd] at hlen_hvs; exact hlen_hvs
  rcases i with ⟨fnName, fd, hfd, arg_pls, arg_llbcs, arg_hvs, shrArgs, hlen_pls, Φ_fail, Ψ_itree⟩
  dsimp only at hi_fn hi_fd hlen_pls1 hlen_llbc1 hlen_hvs1 htm_args hlen_p ⊢
  subst hi_fd
  rcases arg_pls with _ | ⟨vs_in, _ | _⟩ <;> try (simp at hlen_pls1; done)
  rcases arg_llbcs with _ | ⟨v_in_llbc, _ | _⟩ <;> try (simp at hlen_llbc1; done)
  rcases arg_hvs with _ | ⟨hv_in, _ | _⟩ <;> try (simp at hlen_hvs1; done)
  rcases paramBlocks with _ | ⟨b_y, _ | _⟩ <;> try (simp at hlen_p; done)
  rcases localBlocks' with _ | ⟨b_blk, _ | _⟩ <;> try (simp [boxLeakMutPLDecl] at hlen_l; done)
  have htm_y : TyMatchesLLBC (.refMut rA .int) v_in_llbc hv_in := by
    cases htm_args with
    | cons h1 _ => exact h1
  obtain ⟨ℓ_y, n_y, rfl, rfl⟩ := tyMatchesLLBC_refMut_int_inv htm_y
  have hshr_nil : shrArgs = [] := by
    dsimp only at hshr_match
    rw [boxLeakMut_shrLeaves_nil] at hshr_match
    exact ShrTokMatch.nil_iff.mp hshr_match
  subst hshr_nil
  irevert Hargs
  dsimp only [List.zip_cons_cons, List.zip_nil_right, bigSepL_cons, bigSepL_nil]
  iintro ⟨⟨%_, Hown_y⟩, _⟩
  icases (ownVal_borrowMut_elim' γt ℓ_y (.lit (.int n_y)) vs_in) $$ Hown_y with
    ⟨%a_y, #Haddr_y, %hvs_in_eq, Hcell_y⟩
  subst hvs_in_eq
  have hy : calleeEnv "y" = some b_y := by
    rw [hcallerEnv]; simp [boxLeakMutPLDecl, PL.lookupVarBlock]
  have hblk : calleeEnv "blk" = some b_blk := by
    rw [hcallerEnv]; simp [boxLeakMutPLDecl, PL.lookupVarBlock]
  have hret : calleeEnv "ret" = some retBlock := by
    rw [hcallerEnv]; simp [boxLeakMutPLDecl, PL.lookupVarBlock]
  irevert Hret_sz Hret_sl Hblocks
  rw [show boxLeakMutPLDecl.retSz = 1 from rfl,
    show boxLeakMutPLDecl.locals = [("blk", 1)] from rfl]
  simp only [List.zip, List.zipWith, List.cons_append, List.nil_append, List.map, List.replicate]
  iintro Hret_sz Hret_sl Hblocks
  iapply LLBC.Iris.lwp_of_wp
  iapply (wp_box_leak_mut_pl_body hy hblk hret) $$ Hret_sz Hret_sl Hblocks
  iintro !> %bi _Hbi_sz Hbi_sl
  have hsem_eq :
      (wrapFnToSemNested boxLeakMutSig.toSymbolicStub (boxLeakMutCore (Eff := Eff))
        [.lit (.int n_y)]) =
      ITree.ret (.inl (.lit (.int n_y),
        [wrapBackClosure [.int] [.int] (fun x => pure x),
         wrapBackClosure [.int] [.int] (fun x => pure x),
         wrapBackClosure [.int] [.int] (fun x => pure x)])) := by
    dsimp only [wrapFnToSemNested, boxLeakMutCore, boxLeakMutStub]
    rw [show ofDataTuple (boxLeakMutSig.toSymbolicStub.params.map Prod.snd) [.lit (.int n_y)] =
        some n_y from rfl,
      show boxLeakMutSig.toSymbolicStub.hasNonStaticMutSignature = Bool.true from rfl]
    dsimp only [↓reduceIte]
    erw [LeanDev.ITree.bind_ret]
    rfl
  irevert Hwp
  dsimp only [boxLeakMutSem, wpMWithFail]
  erw [hsem_eq, wpWithFail_ret]
  iintro HΨ
  imod (LLBC.Iris.loanAddrTok_alloc ⟨bi, 0⟩) with ⟨%ℓ_b, #Haddr_b⟩
  imod (Iris.ghost_map_alloc_empty
    (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)) with ⟨%γ_sync, Hsync_auth⟩
  imodintro
  unfold funSpecPostNested
  dsimp only
  have hflat : boxLeakMutSig.toSymbolicStub.isStage1aFlatSig = Bool.false := by decide
  have hnest2 : boxLeakMutSig.toSymbolicStub.isStage1bNested2Sig = Bool.true := by decide
  have hhas_mut : boxLeakMutSig.toSymbolicStub.hasNonStaticMutSignature = Bool.true := by decide
  rw [hflat, hnest2, hhas_mut]
  simp only [Bool.false_eq_true, ↓reduceIte]
  let b_b_main : BackClosure Eff := wrapBackClosure [.int] [.int] (fun x => pure x)
  let b_a_pipe : BackClosure Eff := wrapBackClosure [.int] [.int] (fun x => pure x)
  let b_a_main : BackClosure Eff := wrapBackClosure [.int] [.int] (fun x => pure x)
  let v_ret_llbc : LLBC.Val := .borrowMut ℓ_b (.borrowMut ℓ_y (.lit (.int n_y)))
  let hv_ret : DataVal := .lit (.int n_y)
  let resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF := fun _ _ _ => iprop(False)
  let resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF :=
    fun ℓ v_gb _ _ => iprop(⌜ℓ = ℓ_b⌝ ∗
      Iris.ghost_map_elem (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
        γ_sync DFrac.discard (.block 1) v_gb)
  let remAbs : RegionVar → List DataVal → IProp GF := fun _ _ => iprop(emp)
  let outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF :=
    fun _ _ childVals => iprop(∃ (n : Int) (v_gb : LLBC.Val),
      ⌜childVals = [.lit (.int n)] ∧ SymTyMatchesOwn (.refMut rA .int) v_gb (.lit (.int n))⌝ ∗
      (ℓ_b ↦mut[γt] v_gb) ∗
      Iris.ghost_map_elem (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
        γ_sync DFrac.discard (.block 1) v_gb)
  let remAbsShr : RegionVar → IProp GF := fun _ => iprop(emp)
  let outerChildEdgeShr : RegionVar → RegionVar → IProp GF := fun _ _ => iprop(emp)
  iexists v_ret_llbc, hv_ret, [b_b_main, b_a_pipe, b_a_main], [],
    resBor, resLoan, remAbs, outerChildEdge, remAbsShr, outerChildEdgeShr
  isplitl []
  · ipureintro
    refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, .nil, (fun _ _ _ _ _ => .rfl), (fun _ _ _ => BI.false_elim),
      (fun _ _ _ _ => by iintro #H; isplitl [] <;> iexact H)⟩
    exact .mutProj rfl rfl (.refMut rfl rfl rfl rfl (.litInt n_y) (fun _ => .int n_y) (fun _ => .int n_y))
  isplitl [Hbi_sl Hcell_y]
  · iapply (ownVal_borrowMut_intro' γt ℓ_b ⟨bi, 0⟩ (.borrowMut ℓ_y (.lit (.int n_y)))) $$ Haddr_b
    dsimp only [LLBC.Iris.ownValCells]
    iexists a_y
    iframe Haddr_y Hcell_y
    rw [← (PL.Iris.pointsToSlice_singleton ⟨bi, 0⟩ (.own 1) (.ptr a_y)).to_eq]
    iexact Hbi_sl
  isplitl []
  · dsimp only [List.map, rawShrTokBag]; ipureintro; trivial
  isplitl [HΨ]
  · iexact HΨ
  · rw [boxLeakMut_pair_eq b_b_main b_a_pipe b_a_main]
    isplitl [Hsync_auth]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [v_ret_llbc]
      rw [boxLeakMut_waitingInners_rB, boxLeakMut_loans_rB, boxLeakMut_mutProj_ret,
        boxLeakMut_adtShr_ret, boxLeakMut_borrowsOut_rB, boxLeakMut_mutProj_param,
        boxLeakMut_adtShr_param, boxLeakMut_outerChildLen_rB, boxLeakMut_emitBack]
      dsimp only [ConcreteAbsInterpOuterNestedG]
      isplit
      · iintro _ Hshr_in Hproj_in
        imodintro
        isplitl [Hshr_in]
        · dsimp only [rawShrTokBag, shrTokAt]; iexact Hshr_in
        · isplitl [Hproj_in]
          · iexact Hproj_in
          · dsimp only [outerChildEdgeShr]
            iapply bigSepL_cons.2
            isplitl []; · ipureintro; trivial
            · iapply bigSepL_nil.2; ipureintro; trivial
      · iintro %loanHVs %nestedIns %Φ_p %Ψ %hlen_lhv Hwp_b Hmut_in _Hproj_in _Hshr _Hproj_shr
        dsimp only [List.length] at hlen_lhv
        rcases loanHVs with _ | ⟨hv_gb, _ | _⟩ <;> try (simp at hlen_lhv; done)
        irevert Hmut_in
        dsimp only [List.length, List.take, absMutLoanInputsNested]
        simp only [show isNestedMutSlot (.refMut rA .int) = Bool.true by decide, ↓reduceIte]
        iintro Hmut_in
        rcases nestedIns with _ | ⟨⟨v_gb, shr_gb⟩, _ | _⟩
        · iexfalso; iexact Hmut_in
        · irevert Hmut_in
          dsimp only [absMutLoanInputsNested]
          iintro ⟨⟨Hmut_b, _Hbag_b, %hsym_b, _⟩, _⟩
          obtain ⟨ℓ_arb, v_in_gb, n_gb, hveq, houter_gb, rfl, hplain_gb⟩ :=
            symTyMatchesOwn_refMut_int_inv hsym_b
          have hb_ret : b_b_main [.lit (.int n_gb)] = ITree.ret [.lit (.int n_gb)] := by
            dsimp only [b_b_main]
            rw [show ([DataVal.lit (.int n_gb)] : List DataVal) = toDataTupleD [.int] n_gb from rfl,
              wrapBackClosure_toDataTupleD]
            erw [LeanDev.ITree.bind_ret]
          irevert Hwp_b
          dsimp only [wpMWithFail]
          erw [hb_ret, wpWithFail_ret]
          iintro HΨ_b
          imod HΨ_b with HΨ_b'
          imod (Iris.ghost_map_insert_persist
            (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
            (.block 1) v_gb
            (Iris.Std.LawfulPartialMap.get?_empty (M := LLBC.Iris.RtStateF) (.block 1))) $$
            Hsync_auth with ⟨_Hsync_auth', #Hsync_elem⟩
          imodintro
          iexists [.lit (.int n_gb)]
          isplitl []; · ipureintro; rfl
          iframe HΨ_b'
          isplitl []
          · dsimp only [concreteAbsMutOutputsNested]; ipureintro; trivial
          isplitl []
          · simp only [List.drop]; dsimp only [concreteProjMut]; ipureintro; trivial
          isplitl []
          · dsimp only [absNestedLoanResiduals, mkConcreteResCtx, resLoan]
            simp only [show isNestedMutSlot (.refMut rA .int) = Bool.true by decide, ↓reduceIte]
            isplitl []
            · isplitl []; · ipureintro; trivial
              · iexact Hsync_elem
            · ipureintro; trivial
          · isplitl [Hmut_b]
            · isplitl [Hmut_b]
              · simp only [List.drop]; dsimp only [outerChildEdge]
                irevert Hmut_b; dsimp only [id]; iintro Hmut_b
                iexists n_gb, v_gb
                isplitl []; · ipureintro; exact ⟨rfl, hsym_b⟩
                iframe Hmut_b; iexact Hsync_elem
              · iapply bigSepL_nil.2; ipureintro; trivial
            · isplitl []
              · dsimp only [outerChildEdgeShr]
                iapply bigSepL_cons.2
                isplitl []; · ipureintro; trivial
                · iapply bigSepL_nil.2; ipureintro; trivial
              · isplitl []
                · simp only [shrTokAt, List.filter, List.map]; dsimp only [rawShrTokBag]
                  ipureintro; trivial
                · dsimp only [concreteProjShr]; ipureintro; trivial
        · iexfalso
          irevert Hmut_in
          dsimp only [absMutLoanInputsNested]
          iintro ⟨_, Hbad⟩
          iexact Hbad
    · isplitl []
      · simp only [↓reduceIte]
        isplitl []
        · dsimp only [v_ret_llbc]
          rw [boxLeakMut_pendLoans_rA, boxLeakMut_outerParents_rA, boxLeakMut_pendBorrows_rA,
            boxLeakMut_remLen_rA, boxLeakMut_emitBack]
          dsimp only [ConcreteAbsInterpPipeG]
          isplit
          · iintro _ _Hpin_shr _Hchild_shr
            imodintro
            isplitl []
            · dsimp only [concretePendingProjShrOutputs, pendingProjBorrowShrAtom, mkConcreteResCtx, resLoan]
              isplitl []
              · iintro %v_gb %shr_gb %hv_gb _; imodintro
                dsimp only [ProjResShr]; rw [ProjResShrCore_refMut]; simp [LLBCSharp.Ty.hasRef]
                ipureintro; trivial
              · ipureintro; trivial
            · dsimp only [remAbsShr]; ipureintro; trivial
          · iintro %pipeIns %Φ_p %Ψ %hlen_p Hwp_p _Hpin Hchild _Hchild_shr
            dsimp only [List.filterMap, List.map, List.sum, List.length] at hlen_p
            rcases pipeIns with _ | ⟨hv_p, _ | _⟩ <;> try (simp at hlen_p; done)
            irevert Hchild
            dsimp only [List.filterMap, List.length, List.drop, concreteChildEdgesIn, outerChildEdge]
            simp only [Nat.reduceAdd, Nat.le_refl, ↓reduceIte, List.take]
            iintro ⟨⟨%n_gb, %v_gb₀, %⟨hpipe_eq, hsym_gb₀⟩, Hmut_b, #Hsync_child⟩, _⟩
            cases hpipe_eq
            have hp_ret : b_a_pipe [.lit (.int n_gb)] = ITree.ret [.lit (.int n_gb)] := by
              dsimp only [b_a_pipe]
              rw [show ([DataVal.lit (.int n_gb)] : List DataVal) = toDataTupleD [.int] n_gb from rfl,
                wrapBackClosure_toDataTupleD]
              erw [LeanDev.ITree.bind_ret]
            irevert Hwp_p
            dsimp only [wpMWithFail]
            erw [hp_ret, wpWithFail_ret]
            iintro HΨ_p
            imod HΨ_p with HΨ_p'
            imodintro
            iexists [.lit (.int n_gb)]
            isplitl []; · ipureintro; rfl
            iframe HΨ_p'
            isplitl [Hmut_b]
            · dsimp only [concretePendingProjOutputs, giveBackDataTy?, pendingProjBorrowAtom,
                mkConcreteResCtx, resLoan]
              simp only [show ([rA].contains rA) = Bool.true from rfl, ↓reduceIte,
                eraseTyData, List.length, List.take]
              isplitl [Hmut_b]
              · iintro %v_gb %shr_gb ⟨_, #Hsync_res⟩
                icases (Iris.ghost_map_elem_agree
                  (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
                  γ_sync (.block 1) DFrac.discard DFrac.discard
                  v_gb₀ v_gb) $$ [Hsync_child Hsync_res] with %hval_eq
                · iframe Hsync_child Hsync_res
                subst v_gb
                obtain ⟨ℓ_arb, v_in_gb, n_gb'', hveq, houter_gb, hveq', hplain_gb⟩ :=
                  symTyMatchesOwn_refMut_int_inv hsym_gb₀
                cases hveq
                have hn_eq' : n_gb'' = n_gb := by cases hveq'; rfl
                subst n_gb''
                imodintro
                isplitl []
                · dsimp only [ProjResShr]; rw [ProjResShrCore_refMut]; simp [LLBCSharp.Ty.hasRef]
                  ipureintro; trivial
                · icases (LLBC.Iris.mutLoanTok_iff_ownVal (v := .borrowMut ℓ_arb v_in_gb) rfl).mp $$
                    Hmut_b with ⟨%a_b, %vs_b, _Haddr_b, _Hsl_b, Hown_b⟩
                  irevert Hown_b
                  unfold LLBC.Iris.ownVal
                  iintro ⟨_Hconcr_b, Hno_b⟩
                  dsimp only [ProjResMut]
                  simp only [show ([rA].contains rA) = Bool.true from rfl,
                    LLBCSharp.Ty.hasBorrows, Bool.false_eq_true, ↓reduceIte]
                  irevert Hno_b; rw [ownValCells_eq_mutLoanTok]; iintro Hno_b
                  iexists v_in_gb
                  iframe Hno_b
                  ipureintro; exact ⟨trivial, hplain_gb⟩
              · dsimp only [concretePendingProjOutputs]; ipureintro; trivial
            · isplitl []
              · dsimp only [remAbs]; ipureintro; trivial
              · dsimp only [remAbsShr]; ipureintro; trivial
        · dsimp only [v_ret_llbc]
          rw [boxLeakMut_loans_rA, boxLeakMut_mutProj_ret, boxLeakMut_nestedRetMutProj_rA,
            boxLeakMut_adtShr_ret, boxLeakMut_nestedAdtShr_ret, boxLeakMut_remLen_rA,
            boxLeakMut_borrowsOut_rA, boxLeakMut_mutProj_param, boxLeakMut_nestedParamMut_param,
            boxLeakMut_adtShr_nested_param, boxLeakMut_emitBack]
          dsimp only [List.nil_append, ConcreteAbsInterpMainNestedG]
          isplit
          · iintro _ Hshr_in Hproj_in _Hrem_shr
            imodintro
            isplitl [Hshr_in]
            · dsimp only [rawShrTokBag, shrTokAt]; iexact Hshr_in
            · iexact Hproj_in
          · iintro %mainIns %Φ_m %Ψ %hlen_m Hwp_m _Hloans Hproj _Hrem _Hrem_shr _Hshr _Hproj_shr
            dsimp only [List.length] at hlen_m
            rcases mainIns with _ | ⟨hv_m, _ | _⟩ <;> try (simp at hlen_m; done)
            irevert Hproj
            dsimp only [List.length, List.take, List.drop, concreteProjMut, ProjResMut]
            simp only [show ([rA].contains rA) = Bool.true from rfl,
              LLBCSharp.Ty.hasBorrows, Bool.false_eq_true, ↓reduceIte]
            iintro ⟨⟨%v_in_m, %hp_m, Hmut_y⟩, _⟩
            obtain ⟨_, hplain_m⟩ := hp_m
            have hmv : ∃ n_m : Int, hv_m = .lit (.int n_m) := by
              cases hplain_m with
              | int n_m => exact ⟨n_m, rfl⟩
            obtain ⟨n_m, rfl⟩ := hmv
            have hm_ret :
                b_a_main [.lit (.int n_m)] = ITree.ret [.lit (.int n_m)] := by
              dsimp only [b_a_main]
              rw [show ([DataVal.lit (.int n_m)] : List DataVal) = toDataTupleD [.int] n_m from rfl,
                wrapBackClosure_toDataTupleD]
              erw [LeanDev.ITree.bind_ret]
            irevert Hwp_m
            dsimp only [wpMWithFail]
            erw [hm_ret, wpWithFail_ret]
            iintro HΨ_m
            imod HΨ_m with HΨ_m'
            imodintro
            iexists [.lit (.int n_m)]
            isplitl []; · ipureintro; rfl
            iframe HΨ_m'
            isplitl [Hmut_y]
            · simp only [List.take]
              dsimp only [concreteAbsMutOutputs]
              isplitl [Hmut_y]
              · iexists v_in_m
                iframe Hmut_y
                ipureintro
                exact hplain_m
              · ipureintro; trivial
            isplitl []; · simp only [List.drop]; dsimp only [concreteProjMut]; ipureintro; trivial
            isplitl []; · simp only [shrTokAt, List.filter, List.map]; dsimp only [rawShrTokBag]; ipureintro; trivial
            · dsimp only [concreteProjShr]; ipureintro; trivial
      · iapply bigSepL_nil.2; ipureintro; trivial

/-- Stage 1b nested soundness proof for `box_leak_mut` directly from `StmtSoundNested.funSpecPreNested`
    to `StmtSoundNested.funSpecPostNested`. -/
theorem boxLeakMut_funSpecNested {hlc : HasLC} (st : Iris.Stuckness) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv Eff}
    (hfind_sem : fnEnv "box_leak_mut" = some (boxLeakMutSem Eff))
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog)
    (hi_fn : i.fnName = "box_leak_mut")
    (hi_fd : i.fd = boxLeakMutSig.toSymbolicStub)
    (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId)
    (hlen_p : paramBlocks.length = i.arg_pls.length)
    (hlen_l : localBlocks'.length = boxLeakMutPLDecl.locals.length)
    (hcallerEnv : ∀ x, calleeEnv x =
      PL.lookupVarBlock
        (boxLeakMutPLDecl.params.zip paramBlocks ++
          (boxLeakMutPLDecl.retVar, retBlock) ::
            (boxLeakMutPLDecl.locals.map Prod.fst).zip localBlocks') x) :
    ⊢@{IProp GF}
      funSpecPreNested γt E fnEnv i -∗
      (retBlock ↦sz boxLeakMutPLDecl.retSz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate boxLeakMutPLDecl.retSz .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
        localBlocks'.zip (boxLeakMutPLDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock boxLeakMutPLDecl.retSz
          (PL.Iris.toRuntimeStmt calleeEnv boxLeakMutPLDecl.body))
        st E (funSpecPostNested γt E i) := by
  unfold funSpecPreNested
  iintro ⟨%f_sem, %hmeta, Hargs, Hshr, Hwp⟩ Hret_sz Hret_sl Hblocks
  iapply (boxLeakMut_funSpec_core st γt E hfind_sem i hi_fn hi_fd calleeEnv paramBlocks localBlocks'
    retBlock hlen_p hlen_l hcallerEnv) $$ [Hargs Hshr Hwp] Hret_sz Hret_sl Hblocks
  iexists f_sem
  iframe Hargs Hshr Hwp
  ipureintro
  have htm := hmeta.2.2.2.2.1
  rw [hi_fd, show boxLeakMutSig.toSymbolicStub.isStage1aFlatSig = Bool.false by decide,
    show boxLeakMutSig.toSymbolicStub.isStage1bNested2Sig = Bool.true by decide] at htm
  exact ⟨hmeta.1, hmeta.2.1, hmeta.2.2.1, by rw [hi_fd]; exact htm, hmeta.2.2.2.2.2⟩

/-- Stage 1b body-level nested soundness proof for `box_leak_mut` matching
    `FnSoundNested.funSpecPreBodyNested` and `StmtSoundNested.funSpecPostNested`. -/
theorem boxLeakMut_funSpecBodyNested {hlc : HasLC} (st : Iris.Stuckness) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect} [HasMagicSpecs GF Eff]
    (γt : LLBC.ThreadId) (E : CoPset)
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv Eff}
    (hfind_sem : fnEnv "box_leak_mut" = some (boxLeakMutSem Eff))
    (i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog)
    (hi_fn : i.fnName = "box_leak_mut")
    (hi_fd : i.fd = boxLeakMutSig.toSymbolicStub)
    (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId)
    (hlen_p : paramBlocks.length = i.arg_pls.length)
    (hlen_l : localBlocks'.length = boxLeakMutPLDecl.locals.length)
    (hcallerEnv : ∀ x, calleeEnv x =
      PL.lookupVarBlock
        (boxLeakMutPLDecl.params.zip paramBlocks ++
          (boxLeakMutPLDecl.retVar, retBlock) ::
            (boxLeakMutPLDecl.locals.map Prod.fst).zip localBlocks') x) :
    ⊢@{IProp GF}
      funSpecPreBodyNested γt E fnEnv i -∗
      (retBlock ↦sz boxLeakMutPLDecl.retSz) -∗
      (⟨retBlock, 0⟩ ↦slice (List.replicate boxLeakMutPLDecl.retSz .bot)) -∗
      PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
        localBlocks'.zip (boxLeakMutPLDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock boxLeakMutPLDecl.retSz
          (PL.Iris.toRuntimeStmt calleeEnv boxLeakMutPLDecl.body))
        st E (funSpecPostNested γt E i) := by
  unfold funSpecPreBodyNested
  iintro ⟨%f_sem, %hmeta, Hargs, Hshr, Hwp⟩ Hret_sz Hret_sl Hblocks
  iapply (boxLeakMut_funSpec_core st γt E hfind_sem i hi_fn hi_fd calleeEnv paramBlocks localBlocks'
    retBlock hlen_p hlen_l hcallerEnv) $$ [Hargs Hshr Hwp] Hret_sz Hret_sl Hblocks
  iexists f_sem
  iframe Hargs Hshr
  isplitl []
  · ipureintro
    have htm := hmeta.2.2.2.2.1
    rw [hi_fd, show boxLeakMutSig.toSymbolicStub.isStage1aFlatSig = Bool.false by decide,
      show boxLeakMutSig.toSymbolicStub.isStage1bNested2Sig = Bool.true by decide] at htm
    exact ⟨hmeta.1, hmeta.2.1, hmeta.2.2.1, by rw [hi_fd]; exact htm, hmeta.2.2.2.2.2⟩
  · iintro !>; iexact Hwp

end NestedSoundness

end LeanDev.LLBC.BoxLeakMutLib
