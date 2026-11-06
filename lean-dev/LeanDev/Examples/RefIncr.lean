import LeanDev.Examples.Utils

namespace LeanDev.LLBC.RefIncr
open LeanDev.LLBC Ergonomics

/-!
## Example: `ref_incr` and `test_incr`
Corresponds to §2 p.4 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn ref_incr<'a>(x: &'a mut i32) {
    *x = *x + 1;
}

fn main() {
    let mut y = 0;
    let py = &mut y;
    ref_incr(py);
    assert!(y == 1);
}
```
-/

def X : TypedVar := Var.of "x" (.refMut 0 .int)
def RET_FN : TypedVar := Var.of "ret" .unit

def refIncrDecl : FunDecl := {
  name := "ref_incr"
  regions := [0]
  params := [X.decl]
  locals := []
  retVar := RET_FN
  retTy := .unit
  body := seq [
    X.deref.assign_to (X.deref.copied.add (i 1)),
    RET_FN.assign_to u,
    ret
  ]
}

def Y : TypedVar := Var.of "y" .int
def PY : TypedVar := Var.of "py" (.refMut 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def CALL_RET : TypedVar := Var.of "call_ret" .unit
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, PY.decl, COND.decl, CALL_RET.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    Y.assign_to (i 0),
    PY.assign_to (Y.borrowed Mut),
    call CALL_RET "ref_incr" [PY.moved],
    COND.assign_to (Y.copied.eq (i 1)),
    assert_ COND.copied,
    print Y,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [refIncrDecl, mainDecl]

theorem refIncrDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic refIncrDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_pair refIncrDecl_borrowChecks mainDecl_borrowChecks

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem refIncrDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic refIncrDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair refIncrDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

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

def example_ref_incr : IO Unit := printExample "ref_incr" prog prog_hllc

end LeanDev.LLBC.RefIncr
