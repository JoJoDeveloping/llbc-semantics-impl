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
    LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) (LLBCSharp.compileFunDecl refIncrDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecksOneRefMutUnit

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) (LLBCSharp.compileFunDecl mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecksNoParams

theorem prog_adequacy : LLBCSharp.ProgAdequate prog :=
  LLBCSharp.progAdequate_pair refIncrDecl_borrowChecks mainDecl_borrowChecks

#print axioms prog_adequacy

def example_ref_incr : IO Unit := printExample "ref_incr" prog

#eval example_ref_incr

end LeanDev.LLBC.RefIncr
