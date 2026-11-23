import LeanDev.Examples.Utils

namespace LeanDev.LLBC.CallChoose
open LeanDev.LLBC Ergonomics

/-!
## Example: `call_choose`
Corresponds to §4.3.1 p.24 in `2206.07185.pdf`.

```rust
fn call_choose(p: (i32, i32)) -> i32 {
    let px = &mut p.0;
    let py = &mut p.1;
    let pz = choose(true, px, py);
    *pz = *pz + 1;
    p.0
}

fn main() {
    let p = (0, 0);
    let res = call_choose(p);
    assert!(res == 1);
    print(res);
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

def P_CC : TypedVar := Var.of "p" (.pair .int .int)
def PX_CC : TypedVar := Var.of "px" (.refMut 0 .int)
def PY_CC : TypedVar := Var.of "py" (.refMut 0 .int)
def PZ_CC : TypedVar := Var.of "pz" (.refMut 0 .int)
def RET_CC : TypedVar := Var.of "ret" .int

def callChooseDecl : FunDecl := {
  name := "call_choose"
  regions := [0]
  params := [P_CC.decl]
  locals := [PX_CC.decl, PY_CC.decl, PZ_CC.decl]
  retVar := RET_CC
  retTy := .int
  body := seq [
    PX_CC.assign_to ((P_CC.field Fst).borrowed Mut),
    PY_CC.assign_to ((P_CC.field Snd).borrowed Mut),
    call PZ_CC "choose" [b true, PX_CC.moved, PY_CC.moved],
    PZ_CC.deref.assign_to (PZ_CC.deref.copied.add (i 1)),
    RET_CC.assign_to (P_CC.field Fst).moved,
    ret
  ]
}

def P_MAIN : TypedVar := Var.of "p" (.pair .int .int)
def RES : TypedVar := Var.of "res" .int
def COND : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [P_MAIN.decl, RES.decl, COND.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    P_MAIN.assign_to (p (i 0) (i 0)),
    call RES "call_choose" [P_MAIN.moved],
    COND.assign_to (RES.copied.eq (i 1)),
    assert_ COND.copied,
    print RES,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [chooseDecl, callChooseDecl, mainDecl]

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

/-- **Spec of `call_choose`**: `call_choose (x, y)` chooses the first component, increments it
    through the returned borrow, and returns the updated first component `x + 1`
    (proved compositionally from `wp_choose` and its backward closure). -/
theorem wp_call_choose {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (call_choose (x, y)) (fun r => iprop(⌜r = x + 1⌝)) := by
  dsimp only [call_choose, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  wp_step_later
  wp_bind
  ihave Hch := wp_choose (GF := GF) true x y
  iapply LeanDev.ITree.Iris.wp_wand $$ [] Hch
  iintro %r ⟨%hr1, Hback⟩
  simp only [↓reduceIte] at hr1
  rw [hr1]
  wp_bind
  iapply LeanDev.ITree.Iris.wp_wand $$ [] (Hback $$ %(x + 1))
  iintro %r' %hr'
  subst hr'
  simp only [↓reduceIte]
  iclear Hch
  erw [wpPure_ret]
  wp_pures

/-- **Spec of `main`**: `main ()` returns `()` (the `assert!(res == 1)` passes), proved
    compositionally from `wp_call_choose`. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  ihave Hcc := wp_call_choose (GF := GF) 0 0
  iapply LeanDev.ITree.Iris.wp_wand $$ [] Hcc
  iintro %res %hres
  subst hres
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

def example_call_choose : IO Unit := printExample "call_choose" prog

end LeanDev.LLBC.CallChoose
