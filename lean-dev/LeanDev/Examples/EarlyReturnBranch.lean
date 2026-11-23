import LeanDev.Examples.Utils

namespace LeanDev.LLBC.EarlyReturnBranch
open LeanDev.LLBC Ergonomics

/-!
## Example: Early Return in a Branch
Demonstrates an early `return` inside one branch of `if` while the other branch continues
and mutates a borrow using symbolic unary negation (`minus`) and subtraction (`sub`).

```rust
fn clamp_nonneg<'0>(p: &'0 mut int) {
    if *p <= 0 {
        *p = 0;
        return;
    }
    let tmp = -(*p);
    *p = *p - tmp;
}

fn main() {
    let mut x = -5;
    let mut y = 3;
    clamp_nonneg(&mut x);
    clamp_nonneg(&mut y);
    assert!(x == 0);
    assert!(y == 6);
}
```
-/

def P : TypedVar := Var.of "p" (.refMut 0 .int)
def C : TypedVar := Var.of "c" .bool
def TMP : TypedVar := Var.of "tmp" .int
def RET_V : TypedVar := Var.of "ret" .unit

def clampNonnegDecl : FunDecl := {
  name := "clamp_nonneg"
  regions := [0]
  params := [P.decl]
  locals := [C.decl, TMP.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    C.assign_to (P.deref.copied.le (i 0)),
    ifthen C.copied
      (seq [
        P.deref.assign_to (i 0),
        RET_V.assign_to u,
        ret
      ])
      skip,
    TMP.assign_to (minus P.deref.copied),
    P.deref.assign_to (P.deref.copied.sub TMP.copied),
    RET_V.assign_to u,
    ret
  ]
}

def X_MAIN : TypedVar := Var.of "x" .int
def Y_MAIN : TypedVar := Var.of "y" .int
def PX_MAIN : TypedVar := Var.of "px" (.refMut 0 .int)
def PY_MAIN : TypedVar := Var.of "py" (.refMut 0 .int)
def CALL_RET : TypedVar := Var.of "call_ret" .unit
def C1_MAIN : TypedVar := Var.of "c1" .bool
def C2_MAIN : TypedVar := Var.of "c2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X_MAIN.decl, Y_MAIN.decl, PX_MAIN.decl, PY_MAIN.decl, CALL_RET.decl, C1_MAIN.decl, C2_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    X_MAIN.assign_to (i (-5)),
    Y_MAIN.assign_to (i 3),
    PX_MAIN.assign_to (X_MAIN.borrowed Mut),
    call CALL_RET "clamp_nonneg" [PX_MAIN.moved],
    PY_MAIN.assign_to (Y_MAIN.borrowed Mut),
    call CALL_RET "clamp_nonneg" [PY_MAIN.moved],
    C1_MAIN.assign_to (X_MAIN.copied.eq (i 0)),
    assert_ C1_MAIN.copied,
    C2_MAIN.assign_to (Y_MAIN.copied.eq (i 6)),
    assert_ C2_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [clampNonnegDecl, mainDecl]

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_clamp_nonneg {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (n : Int) :
    ⊢@{IProp GF} wpPure ⊤ (clamp_nonneg n)
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure ⊤ (res.2 ()) (fun r' => iprop(⌜r' = if n ≤ 0 then 0 else n - -n⌝)))) := by
  dsimp only [clamp_nonneg]
  by_cases h : n ≤ 0
  · simp only [h, ↓reduceIte]
    wp_pures
    imodintro
    isplitr
    · ipureintro; trivial
    · wp_pures
  · simp only [h, ↓reduceIte]
    wp_pures
    imodintro
    isplitr
    · ipureintro; trivial
    · wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = ()⌝ ∗
    wpPure ⊤ (res.2 ()) (fun r' => iprop(⌜r' = if (-5 : Int) ≤ 0 then 0 else (-5) - -(-5)⌝)))))
  · iintro %res₁ ⟨%h₁, Hback₁⟩
    wp_step_later
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = ()⌝ ∗
      wpPure ⊤ (res.2 ()) (fun r' => iprop(⌜r' = if (3 : Int) ≤ 0 then 0 else 3 - -3⌝))))) $$ [Hback₁]
    · iintro %res₂ ⟨%h₂, Hback₂⟩
      wp_bind
      iapply wpWith_wand $$ [Hback₂] Hback₁
      iintro %x' %hx'
      subst hx'
      wp_bind
      iapply wpWith_wand $$ [] Hback₂
      iintro %y' %hy'
      subst hy'
      simp only [show (if (3 : Int) ≤ 0 then 0 else 3 - -3) = 6 from rfl, ↓reduceIte]
      wp_pures
    · iapply (wp_clamp_nonneg 3)
  · iapply (wp_clamp_nonneg (-5))

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_early_return_branch : IO Unit := printExample "early_return_branch" prog

end LeanDev.LLBC.EarlyReturnBranch
