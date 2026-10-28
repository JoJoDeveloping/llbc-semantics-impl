import LeanDev.Examples.Utils

namespace LeanDev.LLBC.ExampleSelfRefBor
open LeanDev.LLBC Ergonomics

/-!
## Example: Self-Referential Shared Borrow
Corresponds to `example_self_ref_bor` from `src/main.rs`.

```rust
fn main() {
    let mut y = (0, 0);
    let yr = &y;
    let mut x = ((1, 2), yr);
    x.1 = &x.0;
    let xr = &x;
    let x11r = &(*(*xr).1).0;
    print(*x11r);
}
```
-/

def Y : TypedVar := Var.of "y" (.pair .int .int)
def YR : TypedVar := Var.of "yr" (.ref 0 (.pair .int .int))
def X : TypedVar := Var.of "x" (.pair (.pair .int .int) (.ref 0 (.pair .int .int)))
def XR : TypedVar := Var.of "xr" (.ref 0 (.pair (.pair .int .int) (.ref 0 (.pair .int .int))))
def X11R : TypedVar := Var.of "x11r" (.ref 0 .int)
def RET : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, YR.decl, X.decl, XR.decl, X11R.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    Y.assign_to (p (i 0) (i 0)),
    YR.assign_to (Y.borrowed Shr),
    X.assign_to (p (p (i 1) (i 2)) YR.copied),
    (X.field Snd).assign_to ((X.field Fst).borrowed Shr),
    XR.assign_to (X.borrowed Shr),
    X11R.assign_to ((((XR.deref.field Snd).deref).field Fst).borrowed Shr),
    print X11R.deref,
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

def example_self_ref_bor : IO Unit := printExample "example_self_ref_bor" prog

#eval example_self_ref_bor

end LeanDev.LLBC.ExampleSelfRefBor
