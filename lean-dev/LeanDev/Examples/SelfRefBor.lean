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
    assert!(*x11r == 1);
    print(*x11r);
}
```
-/

def Y : TypedVar := Var.of "y" (.pair .int .int)
def YR : TypedVar := Var.of "yr" (.ref 0 (.pair .int .int))
def X : TypedVar := Var.of "x" (.pair (.pair .int .int) (.ref 0 (.pair .int .int)))
def XR : TypedVar := Var.of "xr" (.ref 0 (.pair (.pair .int .int) (.ref 0 (.pair .int .int))))
def X11R : TypedVar := Var.of "x11r" (.ref 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, YR.decl, X.decl, XR.decl, X11R.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    Y.assign_to (p (i 0) (i 0)),
    YR.assign_to (Y.borrowed Shr),
    X.assign_to (p (p (i 1) (i 2)) YR.copied),
    (X.field Snd).assign_to ((X.field Fst).borrowed Shr),
    XR.assign_to (X.borrowed Shr),
    X11R.assign_to ((((XR.deref.field Snd).deref).field Fst).borrowed Shr),
    COND.assign_to (X11R.deref.copied.eq (i 1)),
    assert_ COND.copied,
    print X11R.deref,
    RET_V.assign_to u,
    ret
  ]
}

def prog : Prog := [mainDecl]

#compile_llbc_prog prog

section WPSpecs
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
    ⟨_, prog_fnEnv_main, rfl⟩ (fun {_} => wp_main)

end WPSpecs

def example_self_ref_bor : IO Unit := printExample "example_self_ref_bor" prog

end LeanDev.LLBC.ExampleSelfRefBor
