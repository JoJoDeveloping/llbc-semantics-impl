import LeanDev.Examples.Utils

namespace LeanDev.LLBC.ExampleNestedBor2
open LeanDev.LLBC Ergonomics

/-!
## Example: Nested Shared Borrow 2
Corresponds to `example_nested_bor_2` from `src/main.rs`.

```rust
fn main() {
    let x = (0, 1);
    let px = &x;
    let py = &((*px).0);
    print(x);
}
```
-/

def X : TypedVar := Var.of "x" (.pair .int .int)
def PX : TypedVar := Var.of "px" (.ref 0 (.pair .int .int))
def PY : TypedVar := Var.of "py" (.ref 0 .int)
def RET : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX.decl, PY.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    X.assign_to (p (i 0) (i 1)),
    PX.assign_to (X.borrowed Shr),
    PY.assign_to ((PX.deref.field Fst).borrowed Shr),
    print X,
    RET.assign_to u,
    ret
  ]
}

def prog : Prog := [mainDecl]

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) (LLBCSharp.compileFunDecl mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecksNoParams

theorem prog_adequacy : LLBCSharp.ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton mainDecl_borrowChecks

#print axioms prog_adequacy

def example_nested_bor_2 : IO Unit := printExample "example_nested_bor_2" prog

#eval example_nested_bor_2

end LeanDev.LLBC.ExampleNestedBor2
