import LeanDev.Examples.Lib.Cell
import LeanDev.Examples.Lib.RefCount
import LeanDev.UnsafeAutomationProj
import LeanDev.Elab.CompileLLBC

/-!
# Composed `Rc<Cell<Int>>` + `Cell<Rc<Int>>` End-to-End Demos (`Examples/UnsafeRc.lean`)

Thin client module composing `LeanDev.LLBC.CellLib` (`Examples/Lib/Cell`) and
`LeanDev.LLBC.RefCountLib` (`Examples/Lib/RefCount`):
- `RcCellS` (`CellModelF` at `13` + `Rc` CMRAs at `14..17`), `rcCellAdtEnv`, `rcCellMagicSpecs`.
- `RcCellDemo` (`rc_cell_adequate == 42`) and `CellRcDemo` (`cell_rc_adequate == 106`).
-/

namespace LeanDev.LLBC.UnsafeRc

open LeanDev
open LeanDev.UnsafeAutomation
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.CellLib
open LeanDev.LLBC.RefCountLib
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Composed `RcCellS` Ghost State -/

section GhostState

/-- Canonical `BundledGFunctors` extending `LLBC.Iris.LLBCS` (`0..12`) at indices `13..17`
    with `CellModelF` (`13`) and `Rc` CMRAs (`14..17`). -/
def RcCellS : BundledGFunctors :=
  extendLLBCS [⟨CellModelF⟩, ⟨RcRegF⟩, ⟨RcCloneMapF⟩, ⟨RcDerefMapF⟩, ⟨RcDeadF⟩]

instance instRcGpreS_RcCellS : RcGpreS RcCellS where
  rcRegElem := ⟨14, rfl⟩
  rcCloneElem := ⟨⟨15, rfl⟩⟩
  rcDerefElem := ⟨⟨16, rfl⟩⟩
  rcDeadElem := ⟨17, rfl⟩

instance instCellGpreS_RcCellS : CellGpreS RcCellS where
  cellElem := ⟨13, rfl⟩

instance instLLBCBaseGpreS_RcCellS : LLBC.Iris.LLBCBaseGpreS .hasLC RcCellS :=
  instLLBCBaseGpreS_extendLLBCS _


end GhostState

/-! ## Section 2: Composed `rcCellAdtEnv` -/

section OpenAdt

/-- Unified open `SemAdtEnv` handling BOTH `Cell<T>` and `Rc<T>`. -/
def rcCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF] [RcGpreS GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  match s.typeArgs, args with
  | .cons τ .nil, [(τ', I_T)] =>
    if h : s = cellSpec τ ∧ τ' = τ then
      h.1 ▸ cellSemAdtEntry τ I_T
    else if h' : s = rcSpec τ ∧ τ' = τ then
      h'.1 ▸ rcSemAdtEntry τ
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _ => LLBC.Iris.SemAdtEntry.empty s

theorem rcCellAdtEnv_hasCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF] [RcGpreS GF] :
    HasCellAdtEnv (rcCellAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
    cellSpec, rcCellAdtEnv]
  exact (dite_eq_left_of_eq_true (eq_true (And.intro rfl rfl : _ ∧ τ = τ))).trans rfl

theorem rcCellAdtEnv_hasRcAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF] [RcGpreS GF] :
    HasRcAdtEnv (rcCellAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  dsimp only [rcCellAdtEnv]
  rw [show (rcSpec τ).typeArgs = .cons τ .nil from rfl]
  rw [show LLBC.Iris.evalTyListSem rcCellAdtEnv (.cons τ .nil) =
      [(τ, LLBC.Iris.evalTySem rcCellAdtEnv τ)] from rfl]
  dsimp only
  have hne : ¬ (rcSpec τ = cellSpec τ ∧ τ = τ) := by
    intro h
    have hname : "Rc" = "Cell" := congrArg LLBC.AdtSpec.name h.1
    exact absurd hname (by decide)
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  exact dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl⟩)

theorem rcCellAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF] [RcGpreS GF] :
    LLBC.Iris.WellFormedSemAdtEnv (rcCellAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries rcCellAdtEnv

noncomputable def rcCellAdtEnvOrEmpty {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] : LLBC.Iris.SemAdtEnv hlc GF :=
  open Classical in
  if h : Nonempty (CellGpreS GF) ∧ Nonempty (RcGpreS GF) then
    letI : CellGpreS GF := Classical.choice h.1
    letI : RcGpreS GF := Classical.choice h.2
    rcCellAdtEnv
  else LLBC.Iris.SemAdtEnv.empty

theorem rcCellAdtEnvOrEmpty_wf {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (rcCellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  open Classical in
  unfold rcCellAdtEnvOrEmpty
  split
  · next h =>
    letI := Classical.choice h.1
    letI := Classical.choice h.2
    exact rcCellAdtEnv_wf
  · exact LLBC.Iris.WellFormedSemAdtEnv.empty

theorem rcCellAdtEnvOrEmpty_hasCellAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (h1 : Nonempty (CellGpreS GF)) (h2 : Nonempty (RcGpreS GF)) :
    letI : CellGpreS GF := Classical.choice h1
    HasCellAdtEnv (rcCellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  intro τ
  open Classical in
  unfold rcCellAdtEnvOrEmpty
  simp only [h1, h2, and_self, ↓reduceDIte]
  exact @rcCellAdtEnv_hasCellAdtEnv hlc GF _ (Classical.choice h1) (Classical.choice h2) τ

theorem rcCellAdtEnvOrEmpty_hasRcAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (h1 : Nonempty (CellGpreS GF)) (h2 : Nonempty (RcGpreS GF)) :
    letI : RcGpreS GF := Classical.choice h2
    HasRcAdtEnv (rcCellAdtEnvOrEmpty (hlc := hlc) (GF := GF)) := by
  intro τ
  open Classical in
  unfold rcCellAdtEnvOrEmpty
  simp only [h1, h2, and_self, ↓reduceDIte]
  exact @rcCellAdtEnv_hasRcAdtEnv hlc GF _ (Classical.choice h1) (Classical.choice h2) τ

end OpenAdt


/-! ## Section 3: Composed `rcCellMagicSpecs` -/

section SpecsAndHelpers

def rcCellDomains {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] (γt : LLBC.ThreadId) :
    String → MagicSpecs GF SpecE
  | "cell" => cellMagicSpecs γt
  | "rc" => rcMagicSpecs γt
  | _ => MagicSpecs.empty

def rcCellMagicSpecs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] (γt : LLBC.ThreadId) : MagicSpecs GF SpecE :=
  MagicSpecs.ofDomains (rcCellDomains γt)

theorem hasCellMagicSpecs_rcCell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] :
    HasCellMagicSpecs (rcCellMagicSpecs (hlc := hlc) (GF := GF)) :=
  hasCellMagicSpecs_ofDomains rcCellDomains fun _ => rfl

theorem hasRcMagicSpecs_rcCell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] :
    HasRcMagicSpecs (rcCellMagicSpecs (hlc := hlc) (GF := GF)) :=
  hasRcMagicSpecs_ofDomains rcCellDomains fun _ => rfl

theorem cellMagicSpecsIn_rcCell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] (γt : LLBC.ThreadId) :
    CellMagicSpecsIn γt (rcCellMagicSpecs (hlc := hlc) (GF := GF) γt) :=
  cellMagicSpecsIn_ofDomains γt (rcCellDomains γt) rfl

theorem rcMagicSpecsIn_rcCell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF]
    [CellGpreS GF] [RcGpreS GF] (γt : LLBC.ThreadId) :
    RcMagicSpecsIn γt (rcCellMagicSpecs (hlc := hlc) (GF := GF) γt) :=
  rcMagicSpecsIn_ofDomains γt (rcCellDomains γt) rfl

/-! ### High-Level `ITree` WP Lemmas for `Rc<T>` -/

end SpecsAndHelpers

/-! ## Section 5: Composed `Rc<Cell<Int>>` End-to-End Verified Adequacy (`rc_cell_adequate == 42`) -/

namespace RcCellDemo

abbrev cellNewIntExtern : ExternFun SpecE := cellNewExternOf .int "cell_new"
abbrev cellGetIntExtern : ExternFun SpecE := cellGetExternOf .int rfl "cell_get"
abbrev cellSetIntExtern : ExternFun SpecE := cellSetExternOf .int rfl "cell_set"
abbrev rcNewCellExtern : ExternFun SpecE := rcNewExternOf (.adt (cellSpec .int)) "rc_new"
abbrev rcCloneCellExtern : ExternFun SpecE := rcCloneExternOf (.adt (cellSpec .int)) rfl "rc_clone"
abbrev rcDerefCellExtern : ExternFun SpecE :=
  rcDerefExternOf (.adt (cellSpec .int)) rfl "rc_deref"
abbrev rcDropCellExtern : ExternFun SpecE := rcDropExternOf (.adt (cellSpec .int)) "rc_drop"

def externFuns : List (ExternFun SpecE) :=
  [cellNewIntExtern, cellGetIntExtern, cellSetIntExtern,
   rcNewCellExtern, rcCloneCellExtern, rcDerefCellExtern, rcDropCellExtern]

def externFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("cell_new", cellNewIntExtern.fSem),
     ("cell_get", cellGetIntExtern.fSem),
     ("cell_set", cellSetIntExtern.fSem),
     ("rc_new", rcNewCellExtern.fSem),
     ("rc_clone", rcCloneCellExtern.fSem),
     ("rc_deref", rcDerefCellExtern.fSem),
     ("rc_drop", rcDropCellExtern.fSem)]
    fun _ => none

/-!
#### Safe `LLBC` Client (`mainRcCellDecl`)

```rust
fn main_rc_cell() -> int {
    let c0 : Cell<int> = cell_new(10);
    let r1 : Rc<Cell<int>> = rc_new(move c0);
    let r1_sh : &'0 Rc<Cell<int>> = &r1;
    let r2 : Rc<Cell<int>> = rc_clone(move r1_sh);
    let r2_sh : &'1 Rc<Cell<int>> = &r2;
    let p2 : &'1 Cell<int> = rc_deref(move r2_sh);
    cell_set(move p2, 42);
    let r1_sh2 : &'2 Rc<Cell<int>> = &r1;
    let p1 : &'2 Cell<int> = rc_deref(move r1_sh2);
    let res : int = cell_get(move p1);
    rc_drop(move r2);
    rc_drop(move r1);
    res
}
```
-/

private def cellIntTy : LLBC.Ty := .adt (cellSpec .int)
private def rcCellIntTy : LLBC.Ty := .adt (rcSpec cellIntTy)

private def C0 : TypedVar := Var.of "c0" cellIntTy
private def R1 : TypedVar := Var.of "r1" rcCellIntTy
private def R1_SH : TypedVar := Var.of "r1_sh" (.ref 0 rcCellIntTy)
private def R2 : TypedVar := Var.of "r2" rcCellIntTy
private def R2_SH : TypedVar := Var.of "r2_sh" (.ref 1 rcCellIntTy)
private def P2 : TypedVar := Var.of "p2" (.ref 1 cellIntTy)
private def R1_SH2 : TypedVar := Var.of "r1_sh2" (.ref 2 rcCellIntTy)
private def P1 : TypedVar := Var.of "p1" (.ref 2 cellIntTy)
private def U1 : TypedVar := Var.of "_u1" .unit
private def U2 : TypedVar := Var.of "_u2" .unit
private def U3 : TypedVar := Var.of "_u3" .unit
private def RET_V : TypedVar := Var.of "ret" .int

def mainRcCellDecl : LLBC.FunDecl :=
  { name := "main_rc_cell"
    regions := [0, 1, 2]
    params := []
    locals := [C0.decl, R1.decl, R1_SH.decl, R2.decl, R2_SH.decl, P2.decl,
      R1_SH2.decl, P1.decl, U1.decl, U2.decl, U3.decl]
    retVar := RET_V
    retTy := .int
    body := seq [
      call C0 "cell_new" [i 10],
      call R1 "rc_new" [C0.moved],
      R1_SH.assign_to (R1.borrowed Shr),
      call R2 "rc_clone" [R1_SH.moved],
      R2_SH.assign_to (R2.borrowed Shr),
      call P2 "rc_deref" [R2_SH.moved],
      call U1 "cell_set" [P2.moved, i 42],
      R1_SH2.assign_to (R1.borrowed Shr),
      call P1 "rc_deref" [R1_SH2.moved],
      call RET_V "cell_get" [P1.moved],
      call U2 "rc_drop" [R2.moved],
      call U3 "rc_drop" [R1.moved],
      ret
    ] }

def safeFuns : List LLBC.FunDecl := [mainRcCellDecl]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE) (fnEnv := externFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainRcCellDecl)

noncomputable def linkedProg : LinkedProg SpecE where
  safeFuns := safeFuns
  externFuns := externFuns
  adtEnv := rcCellAdtEnvOrEmpty
  safeFnEnv := LLBCSharp.buildFnEnv
    [("main_rc_cell", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRcCellDecl) main_rc_cell)]
    fun _ => none
  adtEnv_wf := rcCellAdtEnvOrEmpty_wf

theorem mainRcCell_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainRcCellDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRcCellDecl) main_rc_cell) := by
  prove_borrow_checks main_rc_cell_borrow_checks

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hmem
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
  rcases hmem with rfl
  exact ⟨_, rfl, mainRcCell_borrowChecksSem⟩

theorem wp_main_rc_cell {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (rcCellMagicSpecs γt) ⊤ (main_rc_cell ()) (fun r => iprop(⌜r = 42⌝)) := by
  dsimp only [main_rc_cell, toSymbolicTy, toDataVal, eraseTyData, eraseDataTy, dataToEraseTy]
  wp_apply (wp_cell_new_trigger (cellMagicSpecsIn_rcCell γt) .int (10 : Int))
  iintro %cid_c Hcell10
  wp_apply (wp_rc_new_trigger (rcMagicSpecsIn_rcCell γt) cellIntTy cid_c)
  iintro %p1 #Hctx_r
  wp_apply (wp_rc_clone_trigger (rcMagicSpecsIn_rcCell γt) cellIntTy p1 cid_c) $$ Hctx_r
  iintro %p2 ⟨%hp2, #Hctx_r2⟩
  wp_apply (wp_rc_deref_trigger (rcMagicSpecsIn_rcCell γt) cellIntTy
    (.adt (cellSpec .int).name (cellSpec .int).model) p2 cid_c) $$ Hctx_r2
  iintro %cid_2 %hcid2
  replace hcid2 : cid_2 = cid_c := hcid2
  subst cid_2
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_rcCell γt) .int cid_c (42 : Int)) $$ Hcell10
  iintro %_ Hcell42
  wp_apply (wp_rc_deref_trigger (rcMagicSpecsIn_rcCell γt) cellIntTy
    (.adt (cellSpec .int).name (cellSpec .int).model) p1 cid_c) $$ Hctx_r
  iintro %cid_1 %hcid1
  replace hcid1 : cid_1 = cid_c := hcid1
  subst cid_1
  wp_apply (wp_cell_get_trigger (cellMagicSpecsIn_rcCell γt) .int .int cid_c (42 : Int)) $$ Hcell42
  iintro %res ⟨%hres, _⟩
  replace hres : res = 42 := hres
  subst res
  wp_apply (wp_rc_drop_trigger (rcMagicSpecsIn_rcCell γt) cellIntTy p2 cid_c) $$ Hctx_r2
  iintro %_ _
  wp_apply (wp_rc_drop_trigger (rcMagicSpecsIn_rcCell γt) cellIntTy p1 cid_c) $$ Hctx_r
  iintro %_ _
  itree_steps

private theorem linkedProg_extern_wf :
    ∀ ef ∈ linkedProg.externFuns, ef.WellFormed := by
  extern_mem_cases
  · exact cellNew_wellFormed .int
  · exact cellGet_wellFormed .int rfl
  · exact cellSet_wellFormed .int rfl
  · exact rcNew_wellFormed cellIntTy
  · exact rcClone_wellFormed cellIntTy rfl
  · exact rcDeref_wellFormed cellIntTy rfl
  · exact rcDrop_wellFormed cellIntTy

private theorem linkedProg_extern_sound {hlc : HasLC} [LLBC.Iris.LLBCBaseGS hlc RcCellS] :
    let _ : CellGpreS RcCellS := Classical.choice ⟨instCellGpreS_RcCellS⟩
    let _ : RcGpreS RcCellS := Classical.choice ⟨instRcGpreS_RcCellS⟩
    let _ : LLBC.Iris.LLBCGS hlc RcCellS := linkedProgGS linkedProg
    ∀ ef ∈ linkedProg.externFuns,
      ExternFnBodySound .NotStuck (rcCellMagicSpecs (hlc := hlc) (GF := RcCellS)) linkedProg ef := by
  intro _ _ _
  have hcell_adt : HasCellAdtEnv (linkedProg.adtEnv (hlc := hlc) (GF := RcCellS)) :=
    rcCellAdtEnvOrEmpty_hasCellAdtEnv ⟨instCellGpreS_RcCellS⟩ ⟨instRcGpreS_RcCellS⟩
  have hrc_adt : HasRcAdtEnv (linkedProg.adtEnv (hlc := hlc) (GF := RcCellS)) :=
    rcCellAdtEnvOrEmpty_hasRcAdtEnv ⟨instCellGpreS_RcCellS⟩ ⟨instRcGpreS_RcCellS⟩
  extern_mem_cases
  · exact cellNew_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_rcCell
  · exact cellGet_externFnBodySound .int rfl rfl rfl hcell_adt hasCellMagicSpecs_rcCell
  · exact cellSet_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_rcCell
  · exact rcNew_externFnBodySound cellIntTy rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact rcClone_externFnBodySound cellIntTy rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact rcDeref_externFnBodySound cellIntTy rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact rcDrop_externFnBodySound cellIntTy rfl rfl hrc_adt hasRcMagicSpecs_rcCell

theorem rc_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rc_cell" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) :=
  pl_adequate_int_of_linkedProg_wp_gen' (GF := RcCellS)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem
    (fun [LLBC.Iris.LLBCBaseGS .hasLC RcCellS] γt =>
      let _ : CellGpreS RcCellS := Classical.choice ⟨instCellGpreS_RcCellS⟩
      let _ : RcGpreS RcCellS := Classical.choice ⟨instRcGpreS_RcCellS⟩
      @rcCellMagicSpecs _ _ (linkedProgGS linkedProg) _ _ _ γt)
    (fun [LLBC.Iris.LLBCBaseGS .hasLC RcCellS] => linkedProg_extern_sound)
    42 (sig := mainRcCellDecl.sig) rfl rfl rfl main_rc_cell
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRcCellDecl) main_rc_cell) rfl
    (wrapFnToSem_nil_int_eq (fd := mainRcCellDecl))
    (fun [LLBC.Iris.LLBCBaseGS .hasLC RcCellS] γt =>
      let _ : CellGpreS RcCellS := Classical.choice ⟨instCellGpreS_RcCellS⟩
      let _ : RcGpreS RcCellS := Classical.choice ⟨instRcGpreS_RcCellS⟩
      @wp_main_rc_cell _ _ (linkedProgGS linkedProg) _ _ _ γt)

end RcCellDemo

/-! ## Section 6: Composed `Cell<Rc<Int>>` End-to-End Verified Adequacy (`cell_rc_adequate == 106`) -/

namespace CellRcDemo

abbrev rcNewIntExtern : ExternFun SpecE := rcNewExternOf .int "rc_new"
abbrev rcDerefIntExtern : ExternFun SpecE := rcDerefExternOf .int rfl "rc_deref"
abbrev rcDropIntExtern : ExternFun SpecE := rcDropExternOf .int "rc_drop"
abbrev cellNewRcExtern : ExternFun SpecE := cellNewExternOf (.adt (rcSpec .int)) "cell_new"
abbrev cellIntoInnerRcExtern : ExternFun SpecE :=
  cellIntoInnerExternOf (.adt (rcSpec .int)) "cell_into_inner"
abbrev cellReplaceRcExtern : ExternFun SpecE :=
  cellReplaceExternOf (.adt (rcSpec .int)) rfl "cell_replace"

def externFuns : List (ExternFun SpecE) :=
  [rcNewIntExtern, rcDerefIntExtern, rcDropIntExtern,
   cellNewRcExtern, cellIntoInnerRcExtern, cellReplaceRcExtern]

def externFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("rc_new", rcNewIntExtern.fSem),
     ("rc_deref", rcDerefIntExtern.fSem),
     ("rc_drop", rcDropIntExtern.fSem),
     ("cell_new", cellNewRcExtern.fSem),
     ("cell_into_inner", cellIntoInnerRcExtern.fSem),
     ("cell_replace", cellReplaceRcExtern.fSem)]
    fun _ => none

/-!
#### Safe `LLBC` Client (`mainCellRcDecl`)

```rust
fn main_cell_rc() -> int {
    let r1 : Rc<int> = rc_new(7);
    let c : Cell<Rc<int>> = cell_new(move r1);
    let r2 : Rc<int> = rc_new(99);
    let c_sh : &'0 Cell<Rc<int>> = &c;
    let old : Rc<int> = cell_replace(move c_sh, move r2);
    let old_sh : &'1 Rc<int> = &old;
    let p1 : &'1 int = rc_deref(move old_sh);
    let a : int = *p1;
    rc_drop(move old);
    let r : Rc<int> = cell_into_inner(move c);
    let r_sh : &'2 Rc<int> = &r;
    let p2 : &'2 int = rc_deref(move r_sh);
    let b : int = *p2;
    rc_drop(move r);
    a + b
}
```
-/

private def rcIntTy : LLBC.Ty := .adt (rcSpec .int)
private def cellRcIntTy : LLBC.Ty := .adt (cellSpec rcIntTy)

private def R1 : TypedVar := Var.of "r1" rcIntTy
private def C : TypedVar := Var.of "c" cellRcIntTy
private def R2 : TypedVar := Var.of "r2" rcIntTy
private def C_SH : TypedVar := Var.of "c_sh" (.ref 0 cellRcIntTy)
private def OLD : TypedVar := Var.of "old" rcIntTy
private def OLD_SH : TypedVar := Var.of "old_sh" (.ref 1 rcIntTy)
private def P1 : TypedVar := Var.of "p1" (.ref 1 .int)
private def A : TypedVar := Var.of "a" .int
private def U1 : TypedVar := Var.of "_u1" .unit
private def R : TypedVar := Var.of "r" rcIntTy
private def R_SH : TypedVar := Var.of "r_sh" (.ref 2 rcIntTy)
private def P2 : TypedVar := Var.of "p2" (.ref 2 .int)
private def B : TypedVar := Var.of "b" .int
private def U2 : TypedVar := Var.of "_u2" .unit
private def RET_V : TypedVar := Var.of "ret" .int

def mainCellRcDecl : LLBC.FunDecl :=
  { name := "main_cell_rc"
    regions := [0, 1, 2]
    params := []
    locals := [R1.decl, C.decl, R2.decl, C_SH.decl, OLD.decl, OLD_SH.decl, P1.decl, A.decl,
      U1.decl, R.decl, R_SH.decl, P2.decl, B.decl, U2.decl]
    retVar := RET_V
    retTy := .int
    body := seq [
      call R1 "rc_new" [i 7],
      call C "cell_new" [R1.moved],
      call R2 "rc_new" [i 99],
      C_SH.assign_to (C.borrowed Shr),
      call OLD "cell_replace" [C_SH.moved, R2.moved],
      OLD_SH.assign_to (OLD.borrowed Shr),
      call P1 "rc_deref" [OLD_SH.moved],
      A.assign_to P1.deref.copied,
      call U1 "rc_drop" [OLD.moved],
      call R "cell_into_inner" [C.moved],
      R_SH.assign_to (R.borrowed Shr),
      call P2 "rc_deref" [R_SH.moved],
      B.assign_to P2.deref.copied,
      call U2 "rc_drop" [R.moved],
      RET_V.assign_to (A.copied.add B.copied),
      ret
    ] }

def safeFuns : List LLBC.FunDecl := [mainCellRcDecl]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

private theorem noUnwind_cast_itree {α β : Type} {h : α = β} {P : β → Prop}
    {t : ITree (BaseE ⊕ₑ SpecE) α} (ht : ITree.NoUnwindWith (fun a => P (cast h a)) t) :
    ITree.NoUnwindWith P (cast (congrArg (ITree (BaseE ⊕ₑ SpecE)) h) t) := by
  subst h; exact ht

def cellIntoInnerRcFn :
    LLBCSharp.FnLean SpecE (cellIntoInnerSigOf (.adt (rcSpec .int)) "cell_into_inner").toSymbolicStub :=
  cellIntoInnerFnOf (.adt (rcSpec .int)) "cell_into_inner"

theorem cellIntoInnerRcFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind cellIntoInnerRcFn := by
  intro cid
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, cellIntoInnerRcFn, cellIntoInnerFnOf,
    cellIntoInnerCore, SpecE.call]
  apply noUnwind_cast_itree (h := rfl)
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => LLBCSharp.noUnwindWith_ret trivial
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def cellReplaceRcFn :
    LLBCSharp.FnLean SpecE (cellReplaceSigOf (.adt (rcSpec .int)) "cell_replace").toSymbolicStub :=
  cellReplaceFnOf (.adt (rcSpec .int)) rfl "cell_replace"

theorem cellReplaceRcFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind cellReplaceRcFn := by
  intro args
  dsimp only [LLBCSharp.HasDeepNoUnwind.deepNoUnwind, cellReplaceRcFn, cellReplaceFnOf,
    cellReplaceCore, SpecE.call]
  apply noUnwind_cast_itree (h := rfl)
  refine LLBCSharp.noUnwindWith_bind (P := fun _ => True) ?_ fun _ _ => LLBCSharp.noUnwindWith_ret trivial
  exact LLBCSharp.noUnwindWith_vis_inr _ fun _ => LLBCSharp.noUnwindWith_ret trivial

def compileFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("cell_into_inner", LLBCSharp.wrapFnToSem _ cellIntoInnerRcFn),
     ("cell_replace", LLBCSharp.wrapFnToSem _ cellReplaceRcFn)]
    externFnEnv

#compile_llbc (eff := SpecE) (fnEnv := compileFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainCellRcDecl)

noncomputable def linkedProg : LinkedProg SpecE where
  safeFuns := safeFuns
  externFuns := externFuns
  adtEnv := rcCellAdtEnvOrEmpty
  safeFnEnv := LLBCSharp.buildFnEnv
    [("main_cell_rc", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCellRcDecl) main_cell_rc)]
    fun _ => none
  adtEnv_wf := rcCellAdtEnvOrEmpty_wf

theorem mainCellRc_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainCellRcDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCellRcDecl) main_cell_rc) := by
  prove_borrow_checks main_cell_rc_borrow_checks

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hmem
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
  rcases hmem with rfl
  exact ⟨_, rfl, mainCellRc_borrowChecksSem⟩

theorem wp_main_cell_rc {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF] [RcGpreS GF]
    (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (rcCellMagicSpecs γt) ⊤ (main_cell_rc ()) (fun r => iprop(⌜r = 106⌝)) := by
  dsimp only [main_cell_rc, cellIntoInnerRcFn, cellReplaceRcFn,
    toSymbolicTy, toDataVal, eraseTyData, eraseDataTy, dataToEraseTy]
  wp_apply (wp_rc_new_trigger (rcMagicSpecsIn_rcCell γt) .int (7 : Int))
  iintro %p1 #Hctx1
  wp_apply (wp_cell_new_trigger (cellMagicSpecsIn_rcCell γt) rcIntTy p1)
  iintro %cid_c Hcell1
  wp_apply (wp_rc_new_trigger (rcMagicSpecsIn_rcCell γt) .int (99 : Int))
  iintro %p2 #Hctx2
  wp_apply (wp_cell_replace_trigger (cellMagicSpecsIn_rcCell γt) rcIntTy
    (.adt (rcSpec .int).name (rcSpec .int).model) cid_c p1 p2) $$ Hcell1
  iintro %p_old ⟨%hp_old, Hcell2⟩
  replace hp_old : p_old = p1 := hp_old
  subst p_old
  wp_apply (wp_rc_deref_trigger (rcMagicSpecsIn_rcCell γt) .int .int p1 (7 : Int)) $$ Hctx1
  iintro %a_val %ha
  replace ha : a_val = 7 := ha
  subst a_val
  wp_apply (wp_rc_drop_trigger (rcMagicSpecsIn_rcCell γt) .int p1 (7 : Int)) $$ Hctx1
  iintro %_ _
  wp_apply (wp_cell_into_inner_trigger (cellMagicSpecsIn_rcCell γt) rcIntTy
    (.adt (rcSpec .int).name (rcSpec .int).model) cid_c p2) $$ Hcell2
  iintro %p_r %hp_r
  replace hp_r : p_r = p2 := hp_r
  subst p_r
  wp_apply (wp_rc_deref_trigger (rcMagicSpecsIn_rcCell γt) .int .int p2 (99 : Int)) $$ Hctx2
  iintro %b_val %hb
  replace hb : b_val = 99 := hb
  subst b_val
  wp_apply (wp_rc_drop_trigger (rcMagicSpecsIn_rcCell γt) .int p2 (99 : Int)) $$ Hctx2
  iintro %_ _
  itree_steps

private theorem linkedProg_extern_wf :
    ∀ ef ∈ linkedProg.externFuns, ef.WellFormed := by
  extern_mem_cases
  · exact rcNew_wellFormed .int
  · exact rcDeref_wellFormed .int rfl
  · exact rcDrop_wellFormed .int
  · exact cellNew_wellFormed rcIntTy
  · exact cellIntoInner_wellFormed rcIntTy
  · exact cellReplace_wellFormed rcIntTy rfl

private theorem linkedProg_extern_sound {hlc : HasLC} [LLBC.Iris.LLBCBaseGS hlc RcCellS] :
    let _ : CellGpreS RcCellS := Classical.choice ⟨instCellGpreS_RcCellS⟩
    let _ : RcGpreS RcCellS := Classical.choice ⟨instRcGpreS_RcCellS⟩
    let _ : LLBC.Iris.LLBCGS hlc RcCellS := linkedProgGS linkedProg
    ∀ ef ∈ linkedProg.externFuns,
      ExternFnBodySound .NotStuck (rcCellMagicSpecs (hlc := hlc) (GF := RcCellS)) linkedProg ef := by
  intro _ _ _
  have hcell_adt : HasCellAdtEnv (linkedProg.adtEnv (hlc := hlc) (GF := RcCellS)) :=
    rcCellAdtEnvOrEmpty_hasCellAdtEnv ⟨instCellGpreS_RcCellS⟩ ⟨instRcGpreS_RcCellS⟩
  have hrc_adt : HasRcAdtEnv (linkedProg.adtEnv (hlc := hlc) (GF := RcCellS)) :=
    rcCellAdtEnvOrEmpty_hasRcAdtEnv ⟨instCellGpreS_RcCellS⟩ ⟨instRcGpreS_RcCellS⟩
  extern_mem_cases
  · exact rcNew_externFnBodySound .int rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact rcDeref_externFnBodySound .int rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact rcDrop_externFnBodySound .int rfl rfl hrc_adt hasRcMagicSpecs_rcCell
  · exact cellNew_externFnBodySound rcIntTy rfl rfl hcell_adt hasCellMagicSpecs_rcCell
  · exact cellIntoInner_externFnBodySound rcIntTy rfl rfl hcell_adt hasCellMagicSpecs_rcCell
  · exact cellReplace_externFnBodySound rcIntTy rfl rfl hcell_adt hasCellMagicSpecs_rcCell

theorem cell_rc_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cell_rc" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 106)]) :=
  pl_adequate_int_of_linkedProg_wp_gen' (GF := RcCellS)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem
    (fun [LLBC.Iris.LLBCBaseGS .hasLC RcCellS] γt =>
      let _ : CellGpreS RcCellS := Classical.choice ⟨instCellGpreS_RcCellS⟩
      let _ : RcGpreS RcCellS := Classical.choice ⟨instRcGpreS_RcCellS⟩
      @rcCellMagicSpecs _ _ (linkedProgGS linkedProg) _ _ _ γt)
    (fun [LLBC.Iris.LLBCBaseGS .hasLC RcCellS] => linkedProg_extern_sound)
    106 (sig := mainCellRcDecl.sig) rfl rfl rfl main_cell_rc
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCellRcDecl) main_cell_rc) rfl
    (wrapFnToSem_nil_int_eq (fd := mainCellRcDecl))
    (fun [LLBC.Iris.LLBCBaseGS .hasLC RcCellS] γt =>
      let _ : CellGpreS RcCellS := Classical.choice ⟨instCellGpreS_RcCellS⟩
      let _ : RcGpreS RcCellS := Classical.choice ⟨instRcGpreS_RcCellS⟩
      @wp_main_cell_rc _ _ (linkedProgGS linkedProg) _ _ _ γt)

end CellRcDemo

/-! ## Section 7: Top-Level Exports & IO Demo -/

theorem rc_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rc_cell" [])
      (initPLProgRtState RcCellDemo.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) :=
  RcCellDemo.rc_cell_adequate

theorem cell_rc_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cell_rc" [])
      (initPLProgRtState CellRcDemo.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 106)]) :=
  CellRcDemo.cell_rc_adequate

def example_unsafe_rc : IO Unit := do
  IO.println "=== unsafe_rc (`Rc<T>`, `Rc<Cell<Int>> == 42`, `Cell<Rc<Int>> == 106`) ==="
  IO.println s!"Rc<Cell<Int>> Linked PL:\n{PL.Prog.toStr (PL.compileProg RcCellDemo.safeFuns ++ RcCellDemo.externFuns.map (·.plDecl))}\n"
  IO.println s!"Cell<Rc<Int>> Linked PL:\n{PL.Prog.toStr (PL.compileProg CellRcDemo.safeFuns ++ CellRcDemo.externFuns.map (·.plDecl))}\n"

end LeanDev.LLBC.UnsafeRc
