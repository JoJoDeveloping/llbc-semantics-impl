import LeanDev.Examples.Utils

namespace LeanDev.LLBC.PostReorgLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Post-Statement Reorganization in a Loop (`SymEvalStmt.postReorg`)
Demonstrates post-statement reorganization at the end of a loop body before `SymEvalStmt.loopFixpoint`.

```rust
fn post_reorg_loop<'0>(r: &'0 mut int) {
    let mut tmp;
    loop {
        tmp = &mut (*r);
        *tmp = *tmp + 1;
        continue;
    }
}

fn main() {
    let mut x = 0;
    post_reorg_loop(&mut x);
}
```
-/

def R : TypedVar := Var.of "r" (.refMut 0 .int)
def TMP : TypedVar := Var.of "tmp" (.refMut 0 .int)
def RET_V : TypedVar := Var.of "ret" .unit

def postReorgLoopDecl : FunDecl := {
  name := "post_reorg_loop"
  regions := [0]
  params := [R.decl]
  locals := [TMP.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    looping (seq [
      TMP.assign_to (R.deref.borrowed Mut),
      TMP.deref.assign_to (TMP.deref.copied.add (i 1)),
      continue_n 0
    ]),
    RET_V.assign_to u,
    ret
  ]
}

def X_MAIN : TypedVar := Var.of "x" .int
def PX_MAIN : TypedVar := Var.of "px" (.refMut 0 .int)
def CALL_RET : TypedVar := Var.of "call_ret" .unit
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X_MAIN.decl, PX_MAIN.decl, CALL_RET.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    X_MAIN.assign_to (i 0),
    PX_MAIN.assign_to (X_MAIN.borrowed Mut),
    call CALL_RET "post_reorg_loop" [PX_MAIN.moved],
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [postReorgLoopDecl, mainDecl]

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_post_reorg_loop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (n : Int) :
    ⊢@{IProp GF} wpPure ⊤ (post_reorg_loop n) (fun _ => iprop(⌜False⌝)) := by
  dsimp only [post_reorg_loop]
  wp_bind
  iapply (wp_loop_invariant (GF := GF) (MSpecs := MagicSpecs.empty) (M := ⊤)
    (fun _ => iprop(True)) _ _)
  · iintro !> %a _
    wp_pures
    imodintro
    inext
    ipureintro
    trivial
  · ipureintro
    trivial

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun _ => iprop(⌜False⌝)))
  · iintro %_ %hf
    exact hf.elim
  · iapply (wp_post_reorg_loop 0)

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_post_reorg_loop : IO Unit := printExample "post_reorg_loop" prog

end LeanDev.LLBC.PostReorgLoop
