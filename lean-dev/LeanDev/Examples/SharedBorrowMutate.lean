import LeanDev.Examples.Utils

namespace LeanDev.LLBC.SharedBorrowMutate
open LeanDev.LLBC Ergonomics

/-!
## Example: Shared Borrows Then Mutation
Corresponds to §3 p.9–10 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn main() {
    let mut x = 0;
    let px1 = &x;
    let px2 = &x;
    x = 1;
    assert!(x == 1);
    print(x);
}
```
-/

def X : TypedVar := Var.of "x" .int
def PX1 : TypedVar := Var.of "px1" (.ref 0 .int)
def PX2 : TypedVar := Var.of "px2" (.ref 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX1.decl, PX2.decl, COND.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    PX1.assign_to (X.borrowed Shr),
    PX2.assign_to (X.borrowed Shr),
    X.assign_to (i 1),
    COND.assign_to (X.copied.eq (i 1)),
    assert_ COND.copied,
    print X,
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

def example_shared_borrow_mutate : IO Unit := printExample "shared_borrow_mutate" prog prog_hllc

end LeanDev.LLBC.SharedBorrowMutate
