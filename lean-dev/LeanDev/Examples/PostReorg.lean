import LeanDev.Examples.Utils

namespace LeanDev.LLBC.PostReorg
open LeanDev.LLBC Ergonomics

/-!
## Example: Post-Statement Reorganization (`SymEvalStmt.postReorg`)
Demonstrates post-statement reorganization at the end of a branch before `SymEvalStmt.join`.

```rust
fn post_reorg_branch(b: bool) {
    let mut x = 10;
    let mut y = 20;
    let mut r;
    let mut tmp;
    if b {
        r = &mut x;
        tmp = &mut (*r);
        *tmp = *tmp + 1;
    } else {
        r = &mut y;
        *r = *r + 2;
    }
    *r = *r + 10;
    if b {
        assert!(x == 21);
        assert!(y == 20);
    } else {
        assert!(x == 10);
        assert!(y == 32);
    }
}

fn main() {
    post_reorg_branch(true);
    post_reorg_branch(false);
}
```
-/

def B : TypedVar := Var.of "b" .bool
def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def R : TypedVar := Var.of "r" (.refMut 0 .int)
def TMP : TypedVar := Var.of "tmp" (.refMut 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def postReorgBranchDecl : FunDecl := {
  name := "post_reorg_branch"
  regions := []
  params := [B.decl]
  locals := [X.decl, Y.decl, R.decl, TMP.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    X.assign_to (i 10),
    Y.assign_to (i 20),
    ifthen B.copied
      (seq [
        R.assign_to (X.borrowed Mut),
        TMP.assign_to (R.deref.borrowed Mut),
        TMP.deref.assign_to (TMP.deref.copied.add (i 1))
      ])
      (seq [
        R.assign_to (Y.borrowed Mut),
        R.deref.assign_to (R.deref.copied.add (i 2))
      ]),
    R.deref.assign_to (R.deref.copied.add (i 10)),
    ifthen B.copied
      (seq [
        COND.assign_to (X.copied.eq (i 21)),
        assert_ COND.copied,
        COND.assign_to (Y.copied.eq (i 20)),
        assert_ COND.copied
      ])
      (seq [
        COND.assign_to (X.copied.eq (i 10)),
        assert_ COND.copied,
        COND.assign_to (Y.copied.eq (i 32)),
        assert_ COND.copied
      ]),
    RET_V.assign_to u,
    ret
  ]
}

def CALL_RET : TypedVar := Var.of "call_ret" .unit
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [CALL_RET.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    call CALL_RET "post_reorg_branch" [b true],
    call CALL_RET "post_reorg_branch" [b false],
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [postReorgBranchDecl, mainDecl]

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_post_reorg_branch {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (flag : Bool) :
    ⊢@{IProp GF} wpPure ⊤ (post_reorg_branch flag) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [post_reorg_branch]
  have h1 : ((10 : Int) + 1 + 10) = 21 := rfl
  have h2 : ((20 : Int) + 2 + 10) = 32 := rfl
  cases flag <;> simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] <;> wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = ()⌝)))
  · iintro %r₁ %hr₁
    subst hr₁
    wp_step_later
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = ()⌝)))
    · iintro %r₂ %hr₂
      subst hr₂
      wp_pures
    · iapply (wp_post_reorg_branch false)
  · iapply (wp_post_reorg_branch true)

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_post_reorg : IO Unit := printExample "post_reorg" prog

end LeanDev.LLBC.PostReorg
