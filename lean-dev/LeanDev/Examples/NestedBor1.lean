import LeanDev.Examples.Utils

namespace LeanDev.LLBC.ExampleNestedBor1
open LeanDev.LLBC Ergonomics

/-!
## Example: Nested Shared Borrow 1
Corresponds to `example_nested_bor_1` from `src/main.rs` and §3.1 p.9 in `2404.02680.pdf`.

```rust
fn main() {
    let x = 0;
    let mut px = &x;
    px = &(*px);
    print(x);
}
```
-/

def X : TypedVar := Var.of "x" .int
def PX : TypedVar := Var.of "px" (.ref 0 .int)
def RET : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    PX.assign_to (X.borrowed Shr),
    PX.assign_to (PX.deref.borrowed Shr),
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

def example_nested_bor_1 : IO Unit := printExample "example_nested_bor_1" prog

#eval example_nested_bor_1

end LeanDev.LLBC.ExampleNestedBor1
