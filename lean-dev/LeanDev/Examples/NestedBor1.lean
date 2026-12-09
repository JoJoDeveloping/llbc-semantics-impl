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
    assert!(*px == 0);
    assert!(x == 0);
    print(x);
}
```
-/

def X : TypedVar := Var.of "x" .int
def PX : TypedVar := Var.of "px" (.ref 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    PX.assign_to (X.borrowed Shr),
    PX.assign_to (PX.deref.borrowed Shr),
    COND.assign_to (PX.deref.copied.eq (i 0)),
    assert_ COND.copied,
    COND.assign_to (X.copied.eq (i 0)),
    assert_ COND.copied,
    print X,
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

def example_nested_bor_1 : IO Unit := printExample "example_nested_bor_1" prog

end LeanDev.LLBC.ExampleNestedBor1
