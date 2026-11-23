import LeanDev.Examples.Utils

namespace LeanDev.LLBC.PureValueLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Pure Value Loop
Demonstrates a `loop` over a plain `int` counter (with no `&mut` loop variable)
and unary negation (`minus`).

```rust
fn count_up(mut c: int) -> int {
    loop {
        c = c + 1;
        if c <= 3 {
            continue;
        } else {
            break;
        }
    }
    -c
}

fn main() {
    let res = count_up(0);
    assert!(res == -4);
}
```
-/

def C : TypedVar := Var.of "c" .int
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .int

def countUpDecl : FunDecl := {
  name := "count_up"
  regions := []
  params := [C.decl]
  locals := [COND.decl]
  retVar := RET_V
  retTy := .int
  body := seq [
    looping (seq [
      C.assign_to (C.copied.add (i 1)),
      COND.assign_to (C.copied.le (i 3)),
      ifthen COND.copied (continue_n 0) (break_n 0)
    ]),
    RET_V.assign_to (minus C.copied),
    ret
  ]
}

def RES_MAIN : TypedVar := Var.of "res" .int
def COND_MAIN : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [RES_MAIN.decl, COND_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    call RES_MAIN "count_up" [i 0],
    COND_MAIN.assign_to (RES_MAIN.copied.eq (i (-4))),
    assert_ COND_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [countUpDecl, mainDecl]

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_count_up_zero {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (count_up 0) (fun r => iprop(⌜r = -4⌝)) := by
  dsimp only [count_up]
  wp_bind
  rw [ITree.loop_unfold]; wp_bind; simp only [Int.reduceAdd, show (1 : Int) ≤ 3 from by decide, ↓reduceIte]; wp_pures; wp_step_later
  rw [ITree.loop_unfold]; wp_bind; simp only [Int.reduceAdd, show (2 : Int) ≤ 3 from by decide, ↓reduceIte]; wp_pures; wp_step_later
  rw [ITree.loop_unfold]; wp_bind; simp only [Int.reduceAdd, show (3 : Int) ≤ 3 from by decide, ↓reduceIte]; wp_pures; wp_step_later
  rw [ITree.loop_unfold]; wp_bind; simp only [Int.reduceAdd, show ¬((4 : Int) ≤ 3) from by decide, ↓reduceIte]; wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = -4⌝)))
  · iintro %r %hr
    subst hr
    simp only [↓reduceIte]
    wp_pures
  · iapply wp_count_up_zero

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_pure_value_loop : IO Unit := printExample "pure_value_loop" prog

end LeanDev.LLBC.PureValueLoop
