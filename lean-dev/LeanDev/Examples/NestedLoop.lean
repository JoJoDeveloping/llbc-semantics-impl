import LeanDev.Examples.Utils

namespace LeanDev.LLBC.NestedLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Nested Loop with Multi-Level Break and Continue

Demonstrates multi-level loop control flow with mutable references:
- `continue 0`: inner loop continue
- `continue 1`: outer loop continue (multi-level continue)
- `break 0`: inner loop break
- `break 1`: outer loop break (multi-level break)

```rust
fn main() {
    let mut x = 0;
    let mut p = &mut x;
    loop {
        loop {
            p = &mut (*p);
            if *p == 0 {
                *p = *p + 1;
                continue 0;
            } else if *p == 1 {
                *p = *p + 1;
                continue 1;
            } else if *p == 2 {
                *p = *p + 1;
                break 0;
            } else {
                break 1;
            }
        }
        *p = *p + 1;
        continue 0;
    }
    assert!(x == 4);
}
```
-/

def X : TypedVar := Var.of "x" .int
def P : TypedVar := Var.of "p" (.refMut 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, P.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    P.assign_to (X.borrowed Mut),
    looping (seq [
      looping (seq [
        P.assign_to (P.deref.borrowed Mut),
        COND.assign_to (P.deref.copied.eq (i 0)),
        ifthen COND.copied
          (seq [
            P.deref.assign_to (P.deref.copied.add (i 1)),
            continue_n 0
          ])
          (seq [
            COND.assign_to (P.deref.copied.eq (i 1)),
            ifthen COND.copied
              (seq [
                P.deref.assign_to (P.deref.copied.add (i 1)),
                continue_n 1
              ])
              (seq [
                COND.assign_to (P.deref.copied.eq (i 2)),
                ifthen COND.copied
                  (seq [
                    P.deref.assign_to (P.deref.copied.add (i 1)),
                    break_n 0
                  ])
                  (break_n 1)
              ])
          ])
      ]),
      P.deref.assign_to (P.deref.copied.add (i 1)),
      continue_n 0
    ]),
    COND.assign_to (X.copied.eq (i 4)),
    assert_ COND.copied,
    RET_V.assign_to u,
    ret
  ]
}

def prog : Prog := [mainDecl]

#compile_llbc_prog prog

section WPSpecs

open LeanDev.ITree LeanDev.ITree.Iris _root_.Iris _root_.Iris.BI

private theorem wpPure_later_intro [InvGS_gen .hasLC LLBC.Iris.LLBCS]
    {R : Type} {t : ITree (BaseE ⊕ₑ EmptyE) R} {Φ : R → IProp LLBC.Iris.LLBCS}
    (h : ⊢ wpPure ⊤ t Φ) : ⊢ wpPure ⊤ t.later Φ := by
  rw [wpPure_later]
  iapply fupd_intro
  inext
  exact h

theorem wp_main [InvGS_gen .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  unfold main
  wp_bind
  rw [LeanDev.ITree.loop_unfold]; wp_bind
  rw [LeanDev.ITree.loop_unfold]; simp only [↓reduceIte, LeanDev.ITree.bind_ret]
  apply wpPure_later_intro
  rw [LeanDev.ITree.loop_unfold]; simp only [Int.reduceAdd, Int.reduceEq, ↓reduceIte, LeanDev.ITree.bind_ret]
  erw [wpPure_ret]; iapply fupd_intro; dsimp only; simp only [LeanDev.ITree.bind_ret]
  apply wpPure_later_intro
  rw [LeanDev.ITree.loop_unfold]; wp_bind
  rw [LeanDev.ITree.loop_unfold]; simp only [Int.reduceAdd, Int.reduceEq, ↓reduceIte, LeanDev.ITree.bind_ret]
  erw [wpPure_ret]; iapply fupd_intro; dsimp only; simp only [Int.reduceAdd, LeanDev.ITree.bind_ret]
  apply wpPure_later_intro
  rw [LeanDev.ITree.loop_unfold]; wp_bind
  rw [LeanDev.ITree.loop_unfold]; simp only [Int.reduceEq, ↓reduceIte, LeanDev.ITree.bind_ret]
  erw [wpPure_ret]; iapply fupd_intro; dsimp only; simp only [LeanDev.ITree.bind_ret]
  erw [wpPure_ret]; iapply fupd_intro; dsimp only
  simp only [LLBCSharp.reconstructBorrowedValITree, LeanDev.ITree.bind_ret]
  rw [show LLBCSharp.evalBinOpData _ _ _ = some (LLBCSharp.DataVal.lit (Lit.bool true)) by decide]
  dsimp only [LLBCSharp.matchBoolDataVal]
  erw [wpPure_ret]; iapply fupd_intro; ipureintro; trivial

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState prog) (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks
    (by simp [prog]) ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_nested_loop : IO Unit := printExample "nested_loop" prog

end LeanDev.LLBC.NestedLoop
