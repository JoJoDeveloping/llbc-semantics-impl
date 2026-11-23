import LeanDev.Examples.Utils

namespace LeanDev.LLBC.Choose
open LeanDev.LLBC Ergonomics

/-!
## Example: `choose` and `test_choose`
Corresponds to §2 p.5–6 & §4.1 p.20 in `2206.07185.pdf` and §4.1 p.16 & §4.3 p.21 in `2404.02680.pdf`.

```rust
fn choose<'a>(b: bool, x: &'a mut i32, y: &'a mut i32) -> &'a mut i32 {
    if b { x } else { y }
}

fn main() {
    let mut x = 0;
    let mut y = 0;
    let px = &mut x;
    let py = &mut y;
    let pz = choose(true, px, py);
    *pz = *pz + 1;
    assert!(*pz == 1);
    assert!(x == 1);
    assert!(y == 0);
    print(x);
}
```
-/

def B : TypedVar := Var.of "b" .bool
def X_CHOOSE : TypedVar := Var.of "x" (.refMut 0 .int)
def Y_CHOOSE : TypedVar := Var.of "y" (.refMut 0 .int)
def RET_CHOOSE : TypedVar := Var.of "ret" (.refMut 0 .int)

def chooseDecl : FunDecl := {
  name := "choose"
  regions := [0]
  params := [B.decl, X_CHOOSE.decl, Y_CHOOSE.decl]
  locals := []
  retVar := RET_CHOOSE
  retTy := .refMut 0 .int
  body := ifthen B.copied
    (seq [RET_CHOOSE.assign_to X_CHOOSE.moved, ret])
    (seq [RET_CHOOSE.assign_to Y_CHOOSE.moved, ret])
}

def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def PY : TypedVar := Var.of "py" (.refMut 0 .int)
def PZ : TypedVar := Var.of "pz" (.refMut 0 .int)
def C1 : TypedVar := Var.of "c1" .bool
def C2 : TypedVar := Var.of "c2" .bool
def C3 : TypedVar := Var.of "c3" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [X.decl, Y.decl, PX.decl, PY.decl, PZ.decl, C1.decl, C2.decl, C3.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    Y.assign_to (i 0),
    PX.assign_to (X.borrowed Mut),
    PY.assign_to (Y.borrowed Mut),
    call PZ "choose" [b true, PX.moved, PY.moved],
    PZ.deref.assign_to (PZ.deref.copied.add (i 1)),
    C1.assign_to (PZ.deref.copied.eq (i 1)),
    assert_ C1.copied,
    C2.assign_to (X.copied.eq (i 1)),
    assert_ C2.copied,
    C3.assign_to (Y.copied.eq (i 0)),
    assert_ C3.copied,
    print X,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [chooseDecl, mainDecl]

#compile_llbc_prog prog

/-! ### Weakest-Precondition Specifications of the `ITree` Model (`ITree.Iris`) -/

section WPSpecs

open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI

/-- **Spec of `choose`**: `choose b x y` returns `(if b then x else y, back)`, where the backward
    function applied to the final value `z` of the chosen borrow returns the updated pair of
    borrowed values `(if b then z else x, if b then y else z)`. -/
theorem wp_choose {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (b : Bool) (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (choose (b, x, y)) (fun r => iprop(⌜r.1 = if b then x else y⌝ ∗
      ∀ z : Int, wpPure ⊤ (r.2 z) (fun r' =>
        iprop(⌜r' = (if b then z else x, if b then y else z)⌝)))) := by
  dsimp only [choose]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    erw [wpPure_ret]
    imodintro
    isplitl []
    · ipureintro; rfl
    · iintro %z; erw [wpPure_ret]; wp_pures
  · simp only [↓reduceIte]
    erw [wpPure_ret]
    imodintro
    isplitl []
    · ipureintro; rfl
    · iintro %z; erw [wpPure_ret]; wp_pures

/-- **Spec of `main`**: `main ()` returns `()` (all three `assert!`s pass). -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  ihave Hch := wp_choose (GF := GF) true 0 0
  iapply LeanDev.ITree.Iris.wp_wand $$ [] Hch
  iintro %r ⟨%hr1, Hback⟩
  simp only [↓reduceIte] at hr1
  rw [hr1]
  simp only [Int.zero_add, ↓reduceIte]
  wp_bind
  iapply LeanDev.ITree.Iris.wp_wand $$ [] (Hback $$ %1)
  iintro %r' %hr'
  subst hr'
  simp only [↓reduceIte]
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

def example_choose : IO Unit := printExample "choose" prog


end LeanDev.LLBC.Choose
