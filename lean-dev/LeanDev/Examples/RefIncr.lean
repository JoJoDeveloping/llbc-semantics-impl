import LeanDev.Examples.Utils

namespace LeanDev.LLBC.RefIncr
open LeanDev.LLBC Ergonomics

/-!
## Example: `ref_incr` and `test_incr`
Corresponds to §2 p.4 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn ref_incr<'a>(x: &'a mut i32) {
    *x = *x + 1;
}

fn main() {
    let mut y = 0;
    let py = &mut y;
    ref_incr(py);
    assert!(y == 1);
}
```
-/

def X : TypedVar := Var.of "x" (.refMut 0 .int)
def RET_FN : TypedVar := Var.of "ret" .unit

def refIncrDecl : FunDecl := {
  name := "ref_incr"
  regions := [0]
  params := [X.decl]
  locals := []
  retVar := RET_FN
  retTy := .unit
  body := seq [
    X.deref.assign_to (X.deref.copied.add (i 1)),
    RET_FN.assign_to u,
    ret
  ]
}

def Y : TypedVar := Var.of "y" .int
def PY : TypedVar := Var.of "py" (.refMut 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def CALL_RET : TypedVar := Var.of "call_ret" .unit
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, PY.decl, COND.decl, CALL_RET.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    Y.assign_to (i 0),
    PY.assign_to (Y.borrowed Mut),
    call CALL_RET "ref_incr" [PY.moved],
    COND.assign_to (Y.copied.eq (i 1)),
    assert_ COND.copied,
    print Y,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [refIncrDecl, mainDecl]

#compile_llbc_prog prog

/-! ### Weakest-Precondition Specifications of the `ITree` Model (`ITree.Iris`) -/

section WPSpecs

open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI

/-- **Spec of `ref_incr`**: `ref_incr n` returns `((), back)` where the backward function applied to
    `()` yields the updated borrowed value `n + 1`. -/
theorem wp_ref_incr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (n : Int) :
    ⊢@{IProp GF} wpPure ⊤ (ref_incr n) (fun r => iprop(⌜r.1 = ()⌝ ∗
      wpPure ⊤ (r.2 ()) (fun r' => iprop(⌜r' = n + 1⌝)))) := by
  dsimp only [ref_incr]
  wp_pures
  imodintro
  isplitl []
  · ipureintro; trivial
  · wp_pures

/-- **Spec of `main`**: `main ()` returns `()` (in particular, the `assert!(y == 1)` never panics). -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  ihave Hinc := wp_ref_incr (GF := GF) 0
  iapply LeanDev.ITree.Iris.wp_wand $$ [] Hinc
  iintro %r ⟨_, Hback⟩
  wp_bind
  iapply LeanDev.ITree.Iris.wp_wand $$ [] Hback
  iintro %y %hy
  subst hy
  simp only [Int.zero_add, ↓reduceIte]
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

def example_ref_incr : IO Unit := printExample "ref_incr" prog

end LeanDev.LLBC.RefIncr
