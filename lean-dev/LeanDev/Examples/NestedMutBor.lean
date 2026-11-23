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
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX.decl, PPX.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    PX.assign_to (X.borrowed Mut),
    PPX.assign_to (PX.borrowed Mut),
    PPX.deref.deref.assign_to (i 1),
    COND.assign_to (X.copied.eq (i 1)),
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

/-- **Spec of `main`**: `main ()` returns `()`. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_pures

/-- End-to-end Iris adequacy for `main` in compiled `PL`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun {_} => wp_main)

end WPSpecs

def example_nested_mut_bor : IO Unit := printExample "nested_mut_bor" prog

end LeanDev.LLBC.NestedMutBor
