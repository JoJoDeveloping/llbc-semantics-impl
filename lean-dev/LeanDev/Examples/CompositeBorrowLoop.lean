import LeanDev.Examples.Utils

namespace LeanDev.LLBC.CompositeBorrowLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Composite Value Containing Borrows in a Loop
Demonstrates borrow-checking a `loop` that mutates and reborrows a composite value
(`pair : (&'0 mut int, &'0 mut int)`) across loop iterations, swapping the two mutable borrows
(`pair = (&mut (*pair.1), &mut (*pair.0))`) on each iteration, and then writing through both
components of `pair` after the loop exits.

```rust
fn swap_in_loop<'0>(x: &'0 mut int, y: &'0 mut int) {
    let mut pair: (&'0 mut int, &'0 mut int) = (&mut (*x), &mut (*y));
    let mut c = 0;
    loop {
        if c == 2 {
            break;
        }
        pair = (&mut (*(pair.1)), &mut (*(pair.0)));
        c = c + 1;
        continue;
    }
    *(pair.0) = 10;
    *(pair.1) = 20;
}

fn main() {
    let mut a = 1;
    let mut b = 2;
    swap_in_loop(&mut a, &mut b);
    assert!(a == 10);
    assert!(b == 20);
}
```
-/

def X : TypedVar := Var.of "x" (.refMut 0 .int)
def Y : TypedVar := Var.of "y" (.refMut 0 .int)
def PAIR : TypedVar := Var.of "pair" (.pair (.refMut 0 .int) (.refMut 0 .int))
def TMP0 : TypedVar := Var.of "tmp0" (.refMut 0 .int)
def TMP1 : TypedVar := Var.of "tmp1" (.refMut 0 .int)
def C : TypedVar := Var.of "c" .int
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def swapInLoopDecl : FunDecl := {
  name := "swap_in_loop"
  regions := [0]
  params := [X.decl, Y.decl]
  locals := [PAIR.decl, TMP0.decl, TMP1.decl, C.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    TMP0.assign_to (X.deref.borrowed Mut),
    TMP1.assign_to (Y.deref.borrowed Mut),
    PAIR.assign_to (p TMP0.moved TMP1.moved),
    C.assign_to (i 0),
    looping (seq [
      COND.assign_to (C.copied.eq (i 2)),
      ifthen COND.copied
        (break_n 0)
        (seq [
          TMP0.assign_to ((PAIR.field Snd).deref.borrowed Mut),
          TMP1.assign_to ((PAIR.field Fst).deref.borrowed Mut),
          PAIR.assign_to (p TMP0.moved TMP1.moved),
          C.assign_to (C.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    (PAIR.field Fst).deref.assign_to (i 10),
    (PAIR.field Snd).deref.assign_to (i 20),
    RET_V.assign_to u,
    ret
  ]
}

def A_MAIN : TypedVar := Var.of "a" .int
def B_MAIN : TypedVar := Var.of "b" .int
def PA_MAIN : TypedVar := Var.of "pa" (.refMut 0 .int)
def PB_MAIN : TypedVar := Var.of "pb" (.refMut 0 .int)
def CALL_RET : TypedVar := Var.of "call_ret" .unit
def C1_MAIN : TypedVar := Var.of "c1" .bool
def C2_MAIN : TypedVar := Var.of "c2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [A_MAIN.decl, B_MAIN.decl, PA_MAIN.decl, PB_MAIN.decl, CALL_RET.decl, C1_MAIN.decl, C2_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    A_MAIN.assign_to (i 1),
    B_MAIN.assign_to (i 2),
    PA_MAIN.assign_to (A_MAIN.borrowed Mut),
    PB_MAIN.assign_to (B_MAIN.borrowed Mut),
    call CALL_RET "swap_in_loop" [PA_MAIN.moved, PB_MAIN.moved],
    C1_MAIN.assign_to (A_MAIN.copied.eq (i 10)),
    assert_ C1_MAIN.copied,
    C2_MAIN.assign_to (B_MAIN.copied.eq (i 20)),
    assert_ C2_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

set_option maxHeartbeats 2000000

def prog : Prog := [swapInLoopDecl, mainDecl]

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_swap_in_loop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (swap_in_loop (x, y))
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure ⊤ (res.2 ()) (fun r' => iprop(⌜r' = (10, 20)⌝)))) := by
  dsimp only [swap_in_loop]
  wp_bind
  erw [LeanDev.ITree.loop_unfold]; simp only [↓reduceIte, Int.reduceEq, bind_ret]
  wp_step_later
  erw [LeanDev.ITree.loop_unfold]; simp only [Int.reduceAdd, Int.reduceEq, ↓reduceIte, bind_ret]
  wp_step_later
  erw [LeanDev.ITree.loop_unfold]; simp only [↓reduceIte, bind_ret]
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
    wpPure ⊤ (res.2 ()) (fun r' => iprop(⌜r' = (10, 20)⌝)))))
  · iintro %res ⟨%h1, Hback⟩
    wp_bind
    iapply wpWith_wand $$ [] Hback
    iintro %r' %hr'
    subst hr'
    simp only [↓reduceIte]
    wp_pures
  · iapply (wp_swap_in_loop 1 2)

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_composite_borrow_loop : IO Unit := printExample "composite_borrow_loop" prog

end LeanDev.LLBC.CompositeBorrowLoop
