import LeanDev.Examples.Lib.Cell
import LeanDev.Examples.Lib.UnsafeCell
import LeanDev.Elab.CompileLLBC
import LeanDev.UnsafeAutomation

/-!
# `UnsafeCell<T>` Tracked Demo & Safe `Cell<T>` Library (`SemAdtEnv` + Aliasing Demo)

This module builds on `LeanDev.Examples.Lib.UnsafeCell` (`SpecE`, `"pcell"` domain) and delivers
two verified components:

- **Part A (`LeanDev.LLBC.UnsafeCellAndCell.PartA`)**: A Verus-style tracked `UnsafeCell<Int>`
  client (`partAMainDecl`) using `unsafe_cell_new`, `unsafe_cell_get` (`emitBack := true`),
  `unsafe_cell_ptr_write`, `unsafe_cell_ptr_read`, ending `&UnsafeCell<Int>` (running
  `unsafe_cell_get`'s backward closure), and `unsafe_cell_into_inner`, proved safe and exact
  (`v = .val [.lit (.int 84)]`) via `pl_adequate_lit_of_linkedProg_wp_gen`.

- **Part B (`LeanDev.LLBC.UnsafeCellAndCell.PartB`)**: A reusable open `SemAdtEnv` library for
  `Cell<T>` (`cellSpec`, `CellModelF`, `CellGpreS`, `CellS`, `cellAdtOwn`, `cellAdtShr`,
  `cellSemAdtEntry`, `cellAdtEnv`, `WellFormedSemAdtEnv`, `cellMagicSpecs` over `SpecE` with
  `domain := "cell"`, plus parametric `ExternFnBodySound` proofs for `cell_new`,
  `cell_into_inner`, `cell_get`, `cell_set`, `cell_replace`) and the safe `LLBC` aliasing demo
  `alias_test(x : &'0 Cell<Int>, y : &'1 Cell<Int>) -> Int`, verified end-to-end via
  Iris `.NotStuck` `PL` adequacy for **both**:
  - `alias_test(&c, &c) == 20` (`alias_same_adequate`: true aliasing interior mutation)
  - `alias_test(&a, &b) == 10` (`alias_diff_adequate`: disjoint cells)
-/

namespace LeanDev.LLBC.UnsafeCellAndCell

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-!
## Part A: Verus-Style Tracked `UnsafeCell<Int>` Demo
-/

namespace PartA

abbrev unsafeCellNewExtern : ExternFun SpecE :=
  unsafeCellNewExternOf .int "unsafe_cell_new"

abbrev unsafeCellGetExtern : ExternFun SpecE :=
  unsafeCellGetExternOf .int rfl "unsafe_cell_get"

abbrev unsafeCellPtrWriteExtern : ExternFun SpecE :=
  unsafeCellPtrWriteExternOf .int "unsafe_cell_ptr_write"

abbrev unsafeCellPtrReadExtern : ExternFun SpecE :=
  unsafeCellPtrReadExternOf .int "unsafe_cell_ptr_read"

abbrev unsafeCellIntoInnerExtern : ExternFun SpecE :=
  unsafeCellIntoInnerExternOf .int "unsafe_cell_into_inner"

def externFuns : List (ExternFun SpecE) :=
  [unsafeCellNewExtern, unsafeCellGetExtern, unsafeCellPtrWriteExtern,
   unsafeCellPtrReadExtern, unsafeCellIntoInnerExtern]

def externFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("unsafe_cell_new", unsafeCellNewExtern.fSem),
     ("unsafe_cell_get", unsafeCellGetExtern.fSem),
     ("unsafe_cell_ptr_write", unsafeCellPtrWriteExtern.fSem),
     ("unsafe_cell_ptr_read", unsafeCellPtrReadExtern.fSem),
     ("unsafe_cell_into_inner", unsafeCellIntoInnerExtern.fSem)]
    fun _ => none

/-!
### Safe `LLBC` Client (`partAMainDecl`)

```rust
fn main() -> int {
    let u: UnsafeCell<int> = unsafe_cell_new(10);
    let r: &'0 UnsafeCell<int> = &u;
    let p: *mut int = unsafe_cell_get(move r); // emits backward closure on `'0`
    unsafe_cell_ptr_write(copy p, 42);
    let x: int = unsafe_cell_ptr_read(copy p);
    // Ending `'0` runs `unsafe_cell_get`'s backward closure (`release_shr`) before moving `u`:
    let y: int = unsafe_cell_into_inner(move u);
    x + y // = 42 + 42 = 84
}
```
-/

def U_A : TypedVar := Var.of "u" (.unsafeCell .int)
def R_A : TypedVar := Var.of "r" (.ref 0 (.unsafeCell .int))
def P_A : TypedVar := Var.of "p" (.rawPtr .int)
def DUMMY_A : TypedVar := Var.of "_u" .unit
def X_A : TypedVar := Var.of "x" .int
def Y_A : TypedVar := Var.of "y" .int
def RET_A : TypedVar := Var.of "ret" .int

def mainDecl : LLBC.FunDecl :=
  { name := "main"
    regions := [0]
    params := []
    locals := [U_A.decl, R_A.decl, P_A.decl, DUMMY_A.decl, X_A.decl, Y_A.decl]
    retVar := RET_A
    retTy := .int
    body := seq [
      call U_A "unsafe_cell_new" [i 10],
      R_A.assign_to (U_A.borrowed Shr),
      call P_A "unsafe_cell_get" [R_A.moved],
      call DUMMY_A "unsafe_cell_ptr_write" [P_A.copied, i 42],
      call X_A "unsafe_cell_ptr_read" [P_A.copied],
      call Y_A "unsafe_cell_into_inner" [U_A.moved],
      RET_A.assign_to (X_A.copied.add Y_A.copied),
      ret
    ] }

def safeFuns : LLBC.Prog := [mainDecl]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE) (fnEnv := externFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainDecl)

def linkedProg : LinkedProg SpecE where
  safeFuns := safeFuns
  externFuns := externFuns
  safeFnEnv := LLBCSharp.buildFnEnv
    [("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main)]
    fun _ => none

theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := by
  prove_borrow_checks main_borrow_checks

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hmem
  simp only [linkedProg, safeFuns, List.mem_singleton] at hmem
  subst hmem
  exact ⟨_, rfl, main_borrowChecksSem⟩

theorem wp_partA_main {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (pcellMagicSpecs γt) ⊤ (main ()) (fun r => iprop(⌜r = 84⌝)) := by
  dsimp only [main, toSymbolicTy, eraseTyData]
  wp_apply (wp_pcell_new_trigger (pcellMagicSpecsIn_self γt) .int (10 : Int))
  iintro %cid ⟨%v0, %hplain0, Hperm0⟩
  wp_apply (wp_pcell_get_shr_trigger (pcellMagicSpecsIn_self γt) .int cid)
  iintro %o ⟨%γ_sh, %ho, Hshr⟩
  rcases o with ⟨p, q, v_shr⟩
  dsimp only at ho
  subst ho
  wp_apply (wp_pcell_ptr_write_trigger (pcellMagicSpecsIn_self γt) .int cid γ_sh q p v0 (42 : Int)) $$
    Hperm0 Hshr
  iintro %_ ⟨⟨%v1, %hplain1, Hperm1⟩, Hshr1⟩
  have hread := wp_pcell_ptr_read_trigger (GF := GF) (pcellMagicSpecsIn_self γt) .int rfl cid γ_sh q p v1
    (42 : Int) hplain1 (M := ⊤) (Φ_panic := iprop(False))
  dsimp only [toSymbolicTy, eraseTyData, eraseTyToData] at hread
  wp_apply hread $$ Hperm1 Hshr1
  iintro %x_ret ⟨%hx_val, Hperm1', Hshr1'⟩
  subst hx_val
  wp_apply (wp_pcell_release_shr_trigger (pcellMagicSpecsIn_self γt) p q
    (.unsafeCellShr .int cid γ_sh)) $$ Hshr1'
  iintro %_ _
  have hinner := wp_pcell_into_inner_trigger (GF := GF) (pcellMagicSpecsIn_self γt) .int cid v1
    (42 : Int) hplain1 (M := ⊤) (Φ_panic := iprop(False))
  dsimp only [toSymbolicTy, eraseTyData, eraseTyToData] at hinner
  wp_apply hinner $$ Hperm1'
  iintro %y_ret %hy_val
  subst hy_val
  dsimp only [dataToEraseTy]
  simp only [show (42 : Int) + 42 = 84 from rfl]
  itree_steps

theorem partA_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 84)]) := by
  refine pl_adequate_int_of_linkedProg_wp_gen' (GF := LLBC.Iris.LLBCS)
    (by decide) ?_ safe_borrowChecksSem
    (fun [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] γt =>
      @pcellMagicSpecs _ _ (linkedProgGS linkedProg) _ γt)
    ?_ 84 (sig := mainDecl.sig) rfl rfl rfl main
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) rfl
    (wrapFnToSem_nil_int_eq (fd := mainDecl))
    (fun [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] γt =>
      @wp_partA_main _ _ (linkedProgGS linkedProg) _ γt)
  · extern_mem_cases
    · exact unsafeCellNew_wellFormed .int
    · exact unsafeCellGet_wellFormed .int rfl
    · exact unsafeCellPtrWrite_wellFormed .int
    · exact unsafeCellPtrRead_wellFormed .int
    · exact unsafeCellIntoInner_wellFormed .int
  · intro _
    letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := linkedProgGS linkedProg
    extern_mem_cases
    · exact unsafeCellNew_externFnBodySound .int rfl rfl hasPCellMagicSpecs_self
    · exact unsafeCellGet_externFnBodySound .int rfl rfl hasPCellMagicSpecs_self
    · exact unsafeCellPtrWrite_externFnBodySound .int rfl rfl hasPCellMagicSpecs_self
    · exact unsafeCellPtrRead_externFnBodySound .int rfl rfl hasPCellMagicSpecs_self
    · exact unsafeCellIntoInner_externFnBodySound .int rfl rfl hasPCellMagicSpecs_self

end PartA

/-!
## Part B: Reusable `Cell<T>` `SemAdtEnv` Library + Aliasing Demo
-/

namespace PartB

open LeanDev.LLBC.CellLib
export LeanDev.LLBC.CellLib (
  CellModelF CellGpreS CellS
  instCellGpreS_CellS instLLBCBaseGpreS_CellS
  cellModelAuth cellModel
  instTimelessCellModelAuth instTimelessCellModel
  cellModel_alloc cellModel_agree cellModel_update
  cellSpec cellSpec_sizeof cellInnerPerm cellAdtOwn cellAdtShr cellSemAdtEntry
  cellAdtEnv HasCellAdtEnv cellAdtEnv_hasCellAdtEnv cellAdtEnv_wf
  cellAdtEnvOrEmpty cellAdtEnvOrEmpty_wf cellAdtEnvOrEmpty_hasCellAdtEnv
  cellNewSigOf cellIntoInnerSigOf cellGetSigOf cellSetSigOf cellReplaceSigOf
  cellNewPLDeclOf cellIntoInnerPLDeclOf cellGetPLDeclOf cellSetPLDeclOf cellReplacePLDeclOf
  cellNewCore cellNewFnOf cellIntoInnerCore cellIntoInnerFnOf
  cellGetCore cellGetFnOf cellSetCore cellSetFnOf cellReplaceCore cellReplaceFnOf
  cellNewExternOf cellIntoInnerExternOf cellGetExternOf cellSetExternOf cellReplaceExternOf
  cellMagicSpec cellMagicSpecs HasCellMagicSpecs hasCellMagicSpecs_self hasCellMagicSpecs_ofDomains
  CellMagicSpecsIn cellMagicSpecsIn_self cellMagicSpecsIn_ofDomains
  wpWith_cell_new wpWith_cell_into_inner wpWith_cell_get wpWith_cell_set wpWith_cell_replace
  wp_cell_new_trigger wp_cell_into_inner_trigger wp_cell_get_trigger wp_cell_set_trigger wp_cell_replace_trigger
  cellNew_wellFormed cellIntoInner_wellFormed cellGet_wellFormed cellSet_wellFormed cellReplace_wellFormed
  cellNew_externFnBodySound cellIntoInner_externFnBodySound cellGet_externFnBodySound
  cellSet_externFnBodySound cellReplace_externFnBodySound
)

/-! ### B.5 Aliasing Demo (`alias_test(&x, &y)`: Same Cell = `20`, Distinct Cells = `10`) -/

section AliasingDemo

abbrev cellNewIntExtern : ExternFun SpecE := cellNewExternOf .int "cell_new"
abbrev cellIntoInnerIntExtern : ExternFun SpecE := cellIntoInnerExternOf .int "cell_into_inner"
abbrev cellGetIntExtern : ExternFun SpecE := cellGetExternOf .int rfl "cell_get"
abbrev cellSetIntExtern : ExternFun SpecE := cellSetExternOf .int rfl "cell_set"
abbrev cellReplaceIntExtern : ExternFun SpecE := cellReplaceExternOf .int rfl "cell_replace"

def externFuns : List (ExternFun SpecE) :=
  [cellNewIntExtern, cellIntoInnerIntExtern, cellGetIntExtern,
   cellSetIntExtern, cellReplaceIntExtern]

def externFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("cell_new", cellNewIntExtern.fSem),
     ("cell_into_inner", cellIntoInnerIntExtern.fSem),
     ("cell_get", cellGetIntExtern.fSem),
     ("cell_set", cellSetIntExtern.fSem),
     ("cell_replace", cellReplaceIntExtern.fSem)]
    fun _ => none

/-!
#### Safe `LLBC` Functions

```rust
fn alias_test<'0, '1>(x : &'0 Cell<int>, y : &'1 Cell<int>) -> int {
    cell_set(copy x, 10);
    cell_set(copy y, 20);
    cell_get(copy x)
}

fn main_alias_same() -> int {
    let c : Cell<int> = cell_new(0);
    let x : &'0 Cell<int> = &c;
    let y : &'0 Cell<int> = &c;
    alias_test(move x, move y) // == 20
}

fn main_alias_diff() -> int {
    let a : Cell<int> = cell_new(0);
    let b : Cell<int> = cell_new(0);
    let x : &'0 Cell<int> = &a;
    let y : &'1 Cell<int> = &b;
    alias_test(move x, move y) // == 10
}
```
-/

def X_T : TypedVar := Var.of "x" (.ref 0 (.adt (cellSpec .int)))
def Y_T : TypedVar := Var.of "y" (.ref 1 (.adt (cellSpec .int)))
def U_T : TypedVar := Var.of "_u" .unit
def RET_T : TypedVar := Var.of "ret" .int

def aliasTestDecl : LLBC.FunDecl :=
  { name := "alias_test"
    regions := [0, 1]
    params := [X_T.decl, Y_T.decl]
    locals := [U_T.decl]
    retVar := RET_T
    retTy := .int
    body := seq [
      call U_T "cell_set" [X_T.copied, i 10],
      call U_T "cell_set" [Y_T.copied, i 20],
      call RET_T "cell_get" [X_T.copied],
      ret
    ] }

def C_S : TypedVar := Var.of "c" (.adt (cellSpec .int))
def X_S : TypedVar := Var.of "x" (.ref 0 (.adt (cellSpec .int)))
def Y_S : TypedVar := Var.of "y" (.ref 0 (.adt (cellSpec .int)))
def RET_S : TypedVar := Var.of "ret" .int

def mainAliasSameDecl : LLBC.FunDecl :=
  { name := "main_alias_same"
    regions := [0]
    params := []
    locals := [C_S.decl, X_S.decl, Y_S.decl]
    retVar := RET_S
    retTy := .int
    body := seq [
      call C_S "cell_new" [i 0],
      X_S.assign_to (C_S.borrowed Shr),
      Y_S.assign_to (C_S.borrowed Shr),
      call RET_S "alias_test" [X_S.moved, Y_S.moved],
      ret
    ] }

def A_D : TypedVar := Var.of "a" (.adt (cellSpec .int))
def B_D : TypedVar := Var.of "b" (.adt (cellSpec .int))
def X_D : TypedVar := Var.of "x" (.ref 0 (.adt (cellSpec .int)))
def Y_D : TypedVar := Var.of "y" (.ref 1 (.adt (cellSpec .int)))
def RET_D : TypedVar := Var.of "ret" .int

def mainAliasDiffDecl : LLBC.FunDecl :=
  { name := "main_alias_diff"
    regions := [0, 1]
    params := []
    locals := [A_D.decl, B_D.decl, X_D.decl, Y_D.decl]
    retVar := RET_D
    retTy := .int
    body := seq [
      call A_D "cell_new" [i 0],
      call B_D "cell_new" [i 0],
      X_D.assign_to (A_D.borrowed Shr),
      Y_D.assign_to (B_D.borrowed Shr),
      call RET_D "alias_test" [X_D.moved, Y_D.moved],
      ret
    ] }

def safeFuns : LLBC.Prog := [aliasTestDecl, mainAliasSameDecl, mainAliasDiffDecl]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := SpecE) (fnEnv := externFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl aliasTestDecl)

def midFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("alias_test", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aliasTestDecl) alias_test)]
    externFnEnv

#compile_llbc (eff := SpecE) (fnEnv := midFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl)

#compile_llbc (eff := SpecE) (fnEnv := midFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl)

noncomputable def linkedProg : LinkedProg SpecE where
  safeFuns := safeFuns
  externFuns := externFuns
  adtEnv := cellAdtEnvOrEmpty
  safeFnEnv := LLBCSharp.buildFnEnv
    [("alias_test", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aliasTestDecl) alias_test),
     ("main_alias_same",
       LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl) main_alias_same),
     ("main_alias_diff",
       LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl) main_alias_diff)]
    fun _ => none
  adtEnv_wf := cellAdtEnvOrEmpty_wf

theorem aliasTest_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl aliasTestDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl aliasTestDecl) alias_test) := by
  prove_borrow_checks alias_test_borrow_checks

theorem mainAliasSame_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl) main_alias_same) := by
  prove_borrow_checks main_alias_same_borrow_checks

theorem mainAliasDiff_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl) main_alias_diff) := by
  prove_borrow_checks main_alias_diff_borrow_checks

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hmem
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ⟨_, rfl, aliasTest_borrowChecksSem⟩
  · exact ⟨_, rfl, mainAliasSame_borrowChecksSem⟩
  · exact ⟨_, rfl, mainAliasDiff_borrowChecksSem⟩

/-! #### High-Level `ITree` WPs (`alias_test(&c, &c) == 20` and `alias_test(&a, &b) == 10`) -/

theorem wp_alias_test_same {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (cid : Nat) (hv0 : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      cellModel cid hv0 -∗
      wp (cellMagicSpecs γt) ⊤ (alias_test (cid, cid)) (fun r => iprop(⌜r = 20⌝ ∗ cellModel cid (.lit (.int 20)))) := by
  iintro Hmod
  dsimp only [alias_test, toSymbolicTy, toDataVal, eraseTyData]
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid (10 : Int)) $$ Hmod
  iintro %_ Hmod1
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid (20 : Int)) $$ Hmod1
  iintro %_ Hmod2
  wp_apply (wp_cell_get_trigger (cellMagicSpecsIn_self γt) .int .int cid (20 : Int)) $$ Hmod2
  iintro %x_ret ⟨%hx, Hmod2'⟩
  subst hx
  itree_steps
  imodintro
  isplitl []; · ipureintro; rfl
  · irevert Hmod2'; dsimp only [toSymbolicTy, toDataVal]; iintro $

theorem wp_alias_test_diff {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    (γt : LLBC.ThreadId) (cid_a cid_b : Nat) (hva hvb : LLBCSharp.DataVal) :
    ⊢@{IProp GF}
      cellModel cid_a hva -∗
      cellModel cid_b hvb -∗
      wp (cellMagicSpecs γt) ⊤ (alias_test (cid_a, cid_b))
        (fun r => iprop(⌜r = 10⌝ ∗ cellModel cid_a (.lit (.int 10)) ∗ cellModel cid_b (.lit (.int 20)))) := by
  iintro Hmoda Hmodb
  dsimp only [alias_test, toSymbolicTy, toDataVal, eraseTyData]
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid_a (10 : Int)) $$ Hmoda
  iintro %_ Hmoda1
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid_b (20 : Int)) $$ Hmodb
  iintro %_ Hmodb1
  wp_apply (wp_cell_get_trigger (cellMagicSpecsIn_self γt) .int .int cid_a (10 : Int)) $$ Hmoda1
  iintro %x_ret ⟨%hx, Hmoda1'⟩
  subst hx
  itree_steps
  imodintro
  irevert Hmoda1' Hmodb1; dsimp only [toSymbolicTy, toDataVal]; iintro Hmoda1' Hmodb1
  isplitl []; · ipureintro; rfl
  iframe Hmoda1' Hmodb1

theorem wp_main_alias_same {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (cellMagicSpecs γt) ⊤ (main_alias_same ()) (fun r => iprop(⌜r = 20⌝)) := by
  dsimp only [main_alias_same, toSymbolicTy, toDataVal, eraseTyData, eraseDataTy, dataToEraseTy]
  wp_apply (wp_cell_new_trigger (cellMagicSpecsIn_self γt) .int (0 : Int))
  iintro %cid Hmod
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid (10 : Int)) $$ Hmod
  iintro %_ Hmod1
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid (20 : Int)) $$ Hmod1
  iintro %_ Hmod2
  wp_apply (wp_cell_get_trigger (cellMagicSpecsIn_self γt) .int .int cid (20 : Int)) $$ Hmod2
  iintro %x_ret ⟨%hx, _⟩
  ipureintro; exact hx

theorem wp_main_alias_diff {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF] (γt : LLBC.ThreadId) :
    ⊢@{IProp GF}
      wp (cellMagicSpecs γt) ⊤ (main_alias_diff ()) (fun r => iprop(⌜r = 10⌝)) := by
  dsimp only [main_alias_diff, toSymbolicTy, toDataVal, eraseTyData, eraseDataTy, dataToEraseTy]
  wp_apply (wp_cell_new_trigger (cellMagicSpecsIn_self γt) .int (0 : Int))
  iintro %cid_a Hmoda
  wp_apply (wp_cell_new_trigger (cellMagicSpecsIn_self γt) .int (0 : Int))
  iintro %cid_b Hmodb
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid_a (10 : Int)) $$ Hmoda
  iintro %_ Hmoda1
  wp_apply (wp_cell_set_trigger (cellMagicSpecsIn_self γt) .int cid_b (20 : Int)) $$ Hmodb
  iintro %_ Hmodb1
  wp_apply (wp_cell_get_trigger (cellMagicSpecsIn_self γt) .int .int cid_a (10 : Int)) $$ Hmoda1
  iintro %x_ret ⟨%hx, _⟩
  ipureintro; exact hx

/-! #### Closed End-to-End `PL` Adequacy for `alias_test(&c, &c) == 20` and `alias_test(&a, &b) == 10` -/

private theorem linkedProg_extern_wf :
    ∀ ef ∈ linkedProg.externFuns, ef.WellFormed := by
  extern_mem_cases
  · exact cellNew_wellFormed .int
  · exact cellIntoInner_wellFormed .int
  · exact cellGet_wellFormed .int rfl
  · exact cellSet_wellFormed .int rfl
  · exact cellReplace_wellFormed .int rfl

private theorem linkedProg_extern_sound {hlc : HasLC} [LLBC.Iris.LLBCBaseGS hlc CellS] :
    let _ : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
    let _ : LLBC.Iris.LLBCGS hlc CellS := linkedProgGS linkedProg
    ∀ ef ∈ linkedProg.externFuns,
      ExternFnBodySound .NotStuck (cellMagicSpecs (hlc := hlc) (GF := CellS)) linkedProg ef := by
  intro _ _
  have hcell_adt : HasCellAdtEnv (linkedProg.adtEnv (hlc := hlc) (GF := CellS)) :=
    cellAdtEnvOrEmpty_hasCellAdtEnv ⟨instCellGpreS_CellS⟩
  extern_mem_cases
  · exact cellNew_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellIntoInner_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellGet_externFnBodySound .int rfl rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellSet_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self
  · exact cellReplace_externFnBodySound .int rfl rfl hcell_adt hasCellMagicSpecs_self

theorem alias_same_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_alias_same" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) :=
  pl_adequate_int_of_linkedProg_wp_gen' (GF := CellS)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] γt =>
      let _ : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
      @cellMagicSpecs _ _ (linkedProgGS linkedProg) _ _ γt)
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] => linkedProg_extern_sound)
    20 (sig := mainAliasSameDecl.sig) rfl rfl rfl main_alias_same
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasSameDecl) main_alias_same) rfl
    (wrapFnToSem_nil_int_eq (fd := mainAliasSameDecl))
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] γt =>
      let _ : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
      @wp_main_alias_same _ _ (linkedProgGS linkedProg) _ _ γt)

theorem alias_diff_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_alias_diff" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) :=
  pl_adequate_int_of_linkedProg_wp_gen' (GF := CellS)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] γt =>
      let _ : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
      @cellMagicSpecs _ _ (linkedProgGS linkedProg) _ _ γt)
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] => linkedProg_extern_sound)
    10 (sig := mainAliasDiffDecl.sig) rfl rfl rfl main_alias_diff
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainAliasDiffDecl) main_alias_diff) rfl
    (wrapFnToSem_nil_int_eq (fd := mainAliasDiffDecl))
    (fun [LLBC.Iris.LLBCBaseGS .hasLC CellS] γt =>
      let _ : CellGpreS CellS := Classical.choice ⟨instCellGpreS_CellS⟩
      @wp_main_alias_diff _ _ (linkedProgGS linkedProg) _ _ γt)

end AliasingDemo

end PartB

def example_unsafe_cell_and_cell : IO Unit := do
  IO.println "=== unsafe_cell_and_cell (Part A: UnsafeCell<Int>, Part B: Cell<T> aliasing) ==="
  IO.println s!"Part A Linked PL:\n{PL.Prog.toStr (PL.compileProg PartA.safeFuns ++ PartA.externFuns.map (·.plDecl))}\n"
  IO.println s!"Part B Linked PL:\n{PL.Prog.toStr (PL.compileProg PartB.safeFuns ++ PartB.externFuns.map (·.plDecl))}\n"

end LeanDev.LLBC.UnsafeCellAndCell
