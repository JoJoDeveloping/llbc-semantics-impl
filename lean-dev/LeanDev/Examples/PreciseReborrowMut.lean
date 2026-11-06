import LeanDev.Examples.Utils

namespace LeanDev.LLBC.PreciseReborrowMut
open LeanDev.LLBC Ergonomics

/-!
## Example: Precise Mutable Reborrow
Corresponds to §6 p.37 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn main() {
    let mut x = 0;
    let mut px1 = &mut x;
    let px2 = &mut (*px1);
    let mut y = 1;
    px1 = &mut y;
    assert!(*px1 == 1);
    assert!(*px2 == 0);
    assert!(y == 1);
    assert!(*px2 == 0);
    print(y);
    print(*px2);
}
```
-/

def X : TypedVar := Var.of "x" .int
def PX1 : TypedVar := Var.of "px1" (.refMut 0 .int)
def PX2 : TypedVar := Var.of "px2" (.refMut 0 .int)
def Y : TypedVar := Var.of "y" .int
def C1 : TypedVar := Var.of "c1" .bool
def C2 : TypedVar := Var.of "c2" .bool
def C3 : TypedVar := Var.of "c3" .bool
def C4 : TypedVar := Var.of "c4" .bool
def RET : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX1.decl, PX2.decl, Y.decl, C1.decl, C2.decl, C3.decl, C4.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    PX1.assign_to (X.borrowed Mut),
    PX2.assign_to (PX1.deref.borrowed Mut),
    Y.assign_to (i 1),
    PX1.assign_to (Y.borrowed Mut),
    C1.assign_to (PX1.deref.copied.eq (i 1)),
    assert_ C1.copied,
    C2.assign_to (PX2.deref.copied.eq (i 0)),
    assert_ C2.copied,
    C3.assign_to (Y.copied.eq (i 1)),
    assert_ C3.copied,
    C4.assign_to (PX2.deref.copied.eq (i 0)),
    assert_ C4.copied,
    print Y,
    print PX2.deref,
    RET.assign_to u,
    ret
  ]
}

def prog : Prog := [mainDecl]

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton mainDecl_borrowChecks

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.head (by decide)) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_singleton mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

/-
theorem prog_adequate_hllc : ProgAdequateHLLC prog prog_hllc :=
  progAdequateHLLC_of_borrowChecksHLLC prog_borrowChecksHLLC
-/

theorem main_hllc_eval :
    HLLC.eval prog_hllc_raw 100 100 (.call "main" []) = some (HLLC.Result.val HLLC.Val.unit) := by
  rfl

/-
theorem main_never_panics :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n mainDecl.initPLState
      (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl) :=
  pl_not_panic_of_hllc_eval_val prog_adequate_hllc (by simp [prog]) main_hllc_eval
-/

def example_precise_reborrow_mut : IO Unit := printExample "precise_reborrow_mut" prog prog_hllc

end LeanDev.LLBC.PreciseReborrowMut
