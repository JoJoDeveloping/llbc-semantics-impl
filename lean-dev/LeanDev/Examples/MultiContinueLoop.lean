import LeanDev.Examples.Utils

namespace LeanDev.LLBC.MultiContinueLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Multi-`continue` Loop Reborrowing Distinct Targets
Demonstrates borrow-checking a `loop` with multiple `continue` branches that reborrow distinct
underlying variables (`x` on one path via `p = &mut (*p)` and `y` on the other via `p = &mut y`).

```rust
fn reborrow_either_in_loop(b: bool) -> int {
    let mut x = 0;
    let mut y = 0;
    let mut p = &mut x;
    loop {
        *p = *p + 1;
        if *p == 10 {
            break;
        }
        if b {
            p = &mut (*p);
            continue;
        } else {
            p = &mut y;
            continue;
        }
    }
    x + y
}

fn main() {
    let r1 = reborrow_either_in_loop(true);
    let r2 = reborrow_either_in_loop(false);
    assert!(r1 == 10);
    assert!(r2 == 11);
}
```
-/

def B : TypedVar := Var.of "b" .bool
def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def P : TypedVar := Var.of "p" (.refMut 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .int

def reborrowEitherInLoopDecl : FunDecl := {
  name := "reborrow_either_in_loop"
  regions := []
  params := [B.decl]
  locals := [X.decl, Y.decl, P.decl, COND.decl]
  retVar := RET_V
  retTy := .int
  body := seq [
    X.assign_to (i 0),
    Y.assign_to (i 0),
    P.assign_to (X.borrowed Mut),
    looping (seq [
      P.deref.assign_to (P.deref.copied.add (i 1)),
      COND.assign_to (P.deref.copied.eq (i 10)),
      ifthen COND.copied
        (break_n 0)
        (ifthen B.copied
          (seq [
            P.assign_to (P.deref.borrowed Mut),
            continue_n 0
          ])
          (seq [
            P.assign_to (Y.borrowed Mut),
            continue_n 0
          ]))
    ]),
    RET_V.assign_to (X.copied.add Y.copied),
    ret
  ]
}

def R1_MAIN : TypedVar := Var.of "r1" .int
def R2_MAIN : TypedVar := Var.of "r2" .int
def C1_MAIN : TypedVar := Var.of "c1" .bool
def C2_MAIN : TypedVar := Var.of "c2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [R1_MAIN.decl, R2_MAIN.decl, C1_MAIN.decl, C2_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    call R1_MAIN "reborrow_either_in_loop" [b true],
    call R2_MAIN "reborrow_either_in_loop" [b false],
    C1_MAIN.assign_to (R1_MAIN.copied.eq (i 10)),
    assert_ C1_MAIN.copied,
    C2_MAIN.assign_to (R2_MAIN.copied.eq (i 11)),
    assert_ C2_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

set_option maxHeartbeats 2000000

def prog : Prog := [reborrowEitherInLoopDecl, mainDecl]

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_reborrow_either_in_loop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (flag : Bool) :
    ⊢@{IProp GF} wpPure ⊤ (reborrow_either_in_loop flag)
      (fun r => iprop(⌜r = if flag then 10 else 11⌝)) := by
  dsimp only [reborrow_either_in_loop]
  wp_bind
  dsimp only [LeanDev.LLBCSharp.eraseTy, LeanDev.LLBCSharp.toSymbolicVarTy, LeanDev.LLBCSharp.toSymbolicTy, wpPure]
  cases flag
  · let I : (Bool × Int × Int × Int × Bool × Int) ×
        (Int → ITree (BaseE ⊕ₑ EmptyE) (Int × Int)) → IProp GF := fun a =>
      iprop(⌜a.1.1 = false ∧ 0 ≤ a.1.2.1 ∧ a.1.2.1 ≤ 9⌝ ∗
        ((⌜a.1.2.1 = 0⌝ ∗ □ ∀ v : Int, wpPure ⊤ (a.2 v) (fun res => iprop(⌜res = (0, v)⌝))) ∨
         □ ∀ v : Int, wpPure ⊤ (a.2 v) (fun res => iprop(⌜res = (v, 1)⌝))))
    iapply (wp_loop_invariant (GF := GF) (MSpecs := MagicSpecs.empty) (M := ⊤) I _ _ _)
    · iintro !> %a Ha
      icases Ha with ⟨⟨%hflag, %hlo, %hhi⟩, Hdisj⟩
      by_cases hc : a.1.2.1 + 1 = 10
      · simp only [hc, ↓reduceIte]
        erw [wp_ret]
        imodintro
        wp_bind
        icases Hdisj with (⟨%hz, _⟩ | #Hback)
        · exfalso; omega
        · iapply (wpWith_wand (Φ₁ := fun x => iprop(⌜x = (10, 1)⌝)))
          · iintro %x %hx; subst hx; wp_pures
          · ispecialize Hback $$ %10
            iexact Hback
      · simp only [hc, hflag, Bool.false_eq_true, ↓reduceIte]
        wp_bind
        icases Hdisj with (⟨%hz, #Hback⟩ | #Hback)
        · iapply (wpWith_wand (Φ₁ := fun x => iprop(⌜x = (0, a.1.2.1 + 1)⌝)))
          · iintro %x %hx
            subst hx
            erw [wp_ret]
            imodintro
            inext
            dsimp only [I]
            isplitr
            · ipureintro; exact ⟨rfl, by omega, by omega⟩
            · iright
              imodintro; iintro %v; rw [hz]; wp_pures
          · ispecialize Hback $$ %(a.1.2.1 + 1)
            iexact Hback
        · iapply (wpWith_wand (Φ₁ := fun x => iprop(⌜x = (a.1.2.1 + 1, 1)⌝)))
          · iintro %x %hx
            subst hx
            erw [wp_ret]
            imodintro
            inext
            dsimp only [I]
            isplitr
            · ipureintro; exact ⟨rfl, by omega, by omega⟩
            · iright
              imodintro; iintro %v; wp_pures
          · ispecialize Hback $$ %(a.1.2.1 + 1)
            iexact Hback
    · dsimp only [I]
      isplitr
      · ipureintro; exact ⟨rfl, by omega, by omega⟩
      · ileft
        isplitr
        · ipureintro; rfl
        · imodintro; iintro %v; wp_pures
  · let I : (Bool × Int × Int × Int × Bool × Int) ×
        (Int → ITree (BaseE ⊕ₑ EmptyE) (Int × Int)) → IProp GF := fun a =>
      iprop(⌜a.1.1 = true ∧ 0 ≤ a.1.2.1 ∧ a.1.2.1 ≤ 9⌝ ∗
        □ ∀ v : Int, wpPure ⊤ (a.2 v) (fun res => iprop(⌜res = (0, v)⌝)))
    iapply (wp_loop_invariant (GF := GF) (MSpecs := MagicSpecs.empty) (M := ⊤) I _ _ _)
    · iintro !> %a Ha
      icases Ha with ⟨⟨%hflag, %hlo, %hhi⟩, #Hback⟩
      by_cases hc : a.1.2.1 + 1 = 10
      · simp only [hc, ↓reduceIte]
        erw [wp_ret]
        imodintro
        wp_bind
        iapply (wpWith_wand (Φ₁ := fun x => iprop(⌜x = (0, 10)⌝)))
        · iintro %x %hx; subst hx; wp_pures
        · ispecialize Hback $$ %10
          iexact Hback
      · simp only [hc, hflag, ↓reduceIte]
        erw [wp_ret]
        imodintro
        inext
        dsimp only [I]
        isplitr
        · ipureintro; exact ⟨rfl, by omega, by omega⟩
        · imodintro; iintro %v
          wp_bind
          iapply (wpWith_wand (Φ₁ := fun x => iprop(⌜x = (0, v)⌝)))
          · iintro %x %hx; subst hx; wp_pures
          · ispecialize Hback $$ %v
            iexact Hback
    · dsimp only [I]
      isplitr
      · ipureintro; exact ⟨rfl, by omega, by omega⟩
      · imodintro; iintro %v; wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = if true then 10 else 11⌝)))
  · iintro %r₁ %hr₁
    subst hr₁
    wp_step_later
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = if false then 10 else 11⌝)))
    · iintro %r₂ %hr₂
      simp only [Bool.false_eq_true, ite_false] at hr₂
      subst hr₂
      simp only [ite_true]
      wp_pures
    · iapply (wp_reborrow_either_in_loop false)
  · iapply (wp_reborrow_either_in_loop true)

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_multi_continue_loop : IO Unit := printExample "multi_continue_loop" prog

end LeanDev.LLBC.MultiContinueLoop
