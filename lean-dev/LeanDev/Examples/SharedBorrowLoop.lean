import LeanDev.Examples.Utils

namespace LeanDev.LLBC.SharedBorrowLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Shared Reference Reborrowing in a Loop
Demonstrates borrow-checking a `loop` that repeatedly reborrows a shared reference (`p = &(*p)`)
and exits by returning a shared projection (`&(*p).0`).

```rust
fn walk_shared_pair<'0>(mut p: &'0 (int, int)) -> &'0 int {
    let mut c = 0;
    loop {
        if c == 1 {
            break;
        }
        p = &(*p);
        c = c + 1;
        continue;
    }
    &((*p).0)
}

fn main() {
    let pair = (42, 7);
    let r = walk_shared_pair(&pair);
    assert!(*r == 42);
}
```
-/

def P : TypedVar := Var.of "p" (.ref 0 (.pair .int .int))
def C : TypedVar := Var.of "c" .int
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" (.ref 0 .int)

def walkSharedPairDecl : FunDecl := {
  name := "walk_shared_pair"
  regions := [0]
  params := [P.decl]
  locals := [C.decl, COND.decl]
  retVar := RET_V
  retTy := .ref 0 .int
  body := seq [
    C.assign_to (i 0),
    looping (seq [
      COND.assign_to (C.copied.eq (i 1)),
      ifthen COND.copied
        (break_n 0)
        (seq [
          P.assign_to (P.deref.borrowed Shr),
          C.assign_to (C.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    RET_V.assign_to ((P.deref.field Fst).borrowed Shr),
    ret
  ]
}

def PAIR_MAIN : TypedVar := Var.of "pair" (.pair .int .int)
def PP_MAIN : TypedVar := Var.of "pp" (.ref 0 (.pair .int .int))
def R_MAIN : TypedVar := Var.of "r" (.ref 0 .int)
def COND_MAIN : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [PAIR_MAIN.decl, PP_MAIN.decl, R_MAIN.decl, COND_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    PAIR_MAIN.assign_to (p (i 42) (i 7)),
    PP_MAIN.assign_to (PAIR_MAIN.borrowed Shr),
    call R_MAIN "walk_shared_pair" [PP_MAIN.moved],
    COND_MAIN.assign_to (R_MAIN.deref.copied.eq (i 42)),
    assert_ COND_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [walkSharedPairDecl, mainDecl]

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_walk_shared_pair {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (walk_shared_pair (x, y)) (fun r => iprop(⌜r = x⌝)) := by
  dsimp only [walk_shared_pair]
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun b => iprop(⌜b.1.2.2.1.1 = x⌝)))
  · iintro %b %hb
    wp_pures
  · dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
    iapply (wp_loop_invariant (GF := GF) (MSpecs := MagicSpecs.empty) (M := ⊤)
      (A := (Int × (Int × Int) × Int × Int × Int) × LLBCSharp.BackClosure EmptyE)
      (fun a => iprop(⌜(a.1.1 = 0 ∨ a.1.1 = 1) ∧ a.1.2.1.1 = x⌝)) _ _)
    · iintro !> %a ⟨%hc, %hx⟩
      rcases hc with hc | hc <;> simp only [hc]
      · simp only [show ¬ ((0 : Int) = 1) by decide, ↓reduceIte]
        wp_pures
        imodintro
        inext
        ipureintro
        exact ⟨Or.inr (by decide), hx⟩
      · simp only [↓reduceIte]
        wp_pures
    · ipureintro
      exact ⟨Or.inl rfl, rfl⟩

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 42⌝)))
  · iintro %r %hr
    subst hr
    wp_pures
    simp only [↓reduceIte]
    wp_pures
  · iapply (wp_walk_shared_pair 42 7)

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_shared_borrow_loop : IO Unit := printExample "shared_borrow_loop" prog

end LeanDev.LLBC.SharedBorrowLoop
