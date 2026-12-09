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
    assert!(y == 10);
    assert!(x == 15);
    print(x);
}
```
-/

def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, Y.decl, PX.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    X.assign_to (i 10),
    PX.assign_to (X.borrowed TwoPhase),
    Y.assign_to X.copied,
    PX.deref.assign_to (Y.copied.add (i 5)),
    COND.assign_to (Y.copied.eq (i 10)),
    assert_ COND.copied,
    COND.assign_to (X.copied.eq (i 15)),
    assert_ COND.copied,
    print X,
    RET_V.assign_to u,
    ret
  ]
}

def prog : Prog := [mainDecl]

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_two_phase_borrow : IO Unit := printExample "two_phase_borrow" prog

end LeanDev.LLBC.TwoPhaseBorrow
