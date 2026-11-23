import LeanDev.Examples.Utils

namespace LeanDev.LLBC.Swap
open LeanDev.LLBC Ergonomics

/-!
## Example: Multiple Lifetime Regions (`swap`)
Corresponds to §4.1 p.21–22 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn swap<'a, 'b>(z: (&'a mut i32, &'b mut i32)) -> (&'b mut i32, &'a mut i32) {
    (z.1, z.0)
}

fn main() {
    let mut x = 0;
    let mut y = 1;
    let px = &mut x;
    let py = &mut y;
    let z = (px, py);
    let r = swap(z);
    *r.0 = 2;
    *r.1 = 3;
    assert!(y == 2);
    assert!(x == 3);
    print(x);
    print(y);
}
```
-/

def PairRefMut01 : Ty := .pair (.refMut 0 .int) (.refMut 1 .int)
def PairRefMut10 : Ty := .pair (.refMut 1 .int) (.refMut 0 .int)

def Z_SWAP : TypedVar := Var.of "z" PairRefMut01
def RET_SWAP : TypedVar := Var.of "ret" PairRefMut10

def swapDecl : FunDecl := {
  name := "swap"
  regions := [0, 1]
  params := [Z_SWAP.decl]
  locals := []
  retVar := RET_SWAP
  retTy := PairRefMut10
  body := seq [
    RET_SWAP.assign_to (p (Z_SWAP.field Snd).moved (Z_SWAP.field Fst).moved),
    ret
  ]
}

def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def PY : TypedVar := Var.of "py" (.refMut 1 .int)
def Z_MAIN : TypedVar := Var.of "z" PairRefMut01
def R_MAIN : TypedVar := Var.of "r" PairRefMut10
def C1 : TypedVar := Var.of "c1" .bool
def C2 : TypedVar := Var.of "c2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0, 1]
  params := []
  locals := [X.decl, Y.decl, PX.decl, PY.decl, Z_MAIN.decl, R_MAIN.decl, C1.decl, C2.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    Y.assign_to (i 1),
    PX.assign_to (X.borrowed Mut),
    PY.assign_to (Y.borrowed Mut),
    Z_MAIN.assign_to (p PX.moved PY.moved),
    call R_MAIN "swap" [Z_MAIN.moved],
    (R_MAIN.field Fst).deref.assign_to (i 2),
    (R_MAIN.field Snd).deref.assign_to (i 3),
    C1.assign_to (Y.copied.eq (i 2)),
    assert_ C1.copied,
    C2.assign_to (X.copied.eq (i 3)),
    assert_ C2.copied,
    print X,
    print Y,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [swapDecl, mainDecl]

#compile_llbc_prog prog

/-! ### Weakest-Precondition Specifications of the ITree Model (`ITree.Iris`) -/

section WPSpecs

open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-- **Spec of `swap`**: `swap (x, y)` returns the swapped pair `(y, x)` together with the two
    backward closures `res.2.1`, `res.2.2` of the two reborrows, both of which are the identity on
    the final values written through the returned borrows. -/
theorem wp_swap {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (swap (x, y))
      (fun res => iprop(⌜res.1 = (y, x)⌝ ∗
        (∀ z : Int, wpPure ⊤ (res.2.1 z) (fun x' => iprop(⌜x' = z⌝))) ∗
        (∀ z : Int, wpPure ⊤ (res.2.2 z) (fun y' => iprop(⌜y' = z⌝))))) := by
  dsimp only [swap]
  erw [wpPure_ret]
  imodintro
  isplitr
  · ipureintro; rfl
  · isplitr
    · iintro %z; erw [wpPure_ret]; wp_pures
    · iintro %z; erw [wpPure_ret]; wp_pures

/-- **Spec of `main`**: `main ()` returns `()` (both `assert!`s pass), proved compositionally
    from `wp_swap` and both backward closures. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  have hmain : main () =
      ((swap (0, 1)).bind fun res : (Int × Int) ×
          ((Int → ITree (BaseE ⊕ₑ EmptyE) Int) × (Int → ITree (BaseE ⊕ₑ EmptyE) Int)) =>
        (res.2.2 2).bind fun y' : Int =>
          if y' = 2 then (res.2.1 3).bind fun x' : Int =>
            if x' = 3 then ITree.ret () else ITree.panic
          else ITree.panic).later := rfl
  rw [hmain]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = (1, 0)⌝ ∗
    (∀ z : Int, wpPure ⊤ (res.2.1 z) (fun x' => iprop(⌜x' = z⌝))) ∗
    (∀ z : Int, wpPure ⊤ (res.2.2 z) (fun y' => iprop(⌜y' = z⌝))))))
  · iintro %res ⟨%h1, Hb0, Hb1⟩
    wp_bind
    ispecialize Hb1 $$ %2
    iapply wpWith_wand $$ [Hb0] Hb1
    iintro %y' %hy'
    subst hy'
    simp only [↓reduceIte]
    wp_bind
    ispecialize Hb0 $$ %3
    iapply wpWith_wand $$ [] Hb0
    iintro %x' %hx'
    subst hx'
    simp only [↓reduceIte]
    erw [wpPure_ret]
    wp_pures
  · iapply (wp_swap 0 1)

/-- End-to-end Iris adequacy for `main` in compiled `PL`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_swap : IO Unit := printExample "swap" prog

end LeanDev.LLBC.Swap
