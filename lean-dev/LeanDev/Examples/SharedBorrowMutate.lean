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
    LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) (LLBCSharp.compileFunDecl mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecksNoParams

theorem prog_adequacy : LLBCSharp.ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton mainDecl_borrowChecks

#print axioms prog_adequacy

def example_shared_borrow_mutate : IO Unit := printExample "shared_borrow_mutate" prog

#eval example_shared_borrow_mutate

end LeanDev.LLBC.SharedBorrowMutate
