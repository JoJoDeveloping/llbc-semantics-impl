import LeanDev.Examples.Utils

namespace LeanDev.LLBC.NestedMutBor
open LeanDev.LLBC Ergonomics

/-!
## Example: Nested Mutable Borrows
Corresponds to §3 p.8–9 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn main() {
    let mut x = 0;
    let mut px = &mut x;
    let ppx = &mut px;
    **ppx = 1;
    assert!(x == 1);
    print(x);
}
```
-/

def X : TypedVar := Var.of "x" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def PPX : TypedVar := Var.of "ppx" (.refMut 0 (.refMut 0 .int))
def COND : TypedVar := Var.of "cond" .bool
def RET : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX.decl, PPX.decl, COND.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    PX.assign_to (X.borrowed Mut),
    PPX.assign_to (PX.borrowed Mut),
    PPX.deref.deref.assign_to (i 1),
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

def example_nested_mut_bor : IO Unit := printExample "nested_mut_bor" prog

#eval example_nested_mut_bor

end LeanDev.LLBC.NestedMutBor
