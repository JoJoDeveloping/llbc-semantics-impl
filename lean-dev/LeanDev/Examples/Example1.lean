import LeanDev.Examples.Utils

namespace LeanDev.LLBC.Example1
open LeanDev.LLBC Ergonomics

/-!
## Example 1: Mutable Reborrow
Corresponds to `example1` from `src/main.rs`, §3.1 p.7 in `2404.02680.pdf`, and §3 p.10 in `2206.07185.pdf`.

```rust
fn main() {
    let mut x = 0;
    let mut px = &mut x;
    px = &mut (*px);
    *px = 42;
    print(x);
}
```
-/

def X : TypedVar := Var.of "x" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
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
    PX.assign_to (X.borrowed Mut),
    PX.assign_to (PX.deref.borrowed Mut),
    PX.deref.assign_to (i 42),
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

def example1 : IO Unit := printExample "example1" prog

#eval example1

end LeanDev.LLBC.Example1
