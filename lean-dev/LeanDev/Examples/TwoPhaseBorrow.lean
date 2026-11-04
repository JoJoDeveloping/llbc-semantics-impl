import LeanDev.Examples.Utils

namespace LeanDev.LLBC.TwoPhaseBorrow
open LeanDev.LLBC Ergonomics

/-!
## Example: Two-Phase Reserved Borrow (`&two_phase x`)
Demonstrates creating a two-phase reserved borrow (`&two_phase x`), performing a shared read of `x`
while `px` is reserved, and automatically activating `px` via `Reorg-Activate-Reserved` upon
mutating `*px`.

```rust
fn main() {
    let mut x = 10;
    let px = &two_phase x;
    let y = x;
    *px = y + 5;
    print(x);
}
```
-/

def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def RET : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, Y.decl, PX.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    X.assign_to (i 10),
    PX.assign_to (X.borrowed TwoPhase),
    Y.assign_to X.copied,
    PX.deref.assign_to (Y.copied.add (i 5)),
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

end LeanDev.LLBC.TwoPhaseBorrow
