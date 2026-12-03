import LeanDev.Examples.Utils

namespace LeanDev.LLBC.SharedBorrowBug
open LeanDev.LLBC Ergonomics

/-!
## Example: `shared_borrow_bug` (Duplicate Shared Borrow Join & Collapse)
Corresponds to the 1-argument `freeze` example in `AI/SHARED_BORROW_BUG.md`.

```rust
fn freeze<'a>(x: &'a mut i32) -> &'a i32 {
    let px = &*x;
    px
}

fn dup_shared_borrow(b: bool) -> i32 {
    let mut x = 0;
    let y = 1;
    let ry = &y;
    let (s1, s2) = if b {
        (ry, ry)
    } else {
        let px = &mut x;
        let q = freeze(px);
        (q, q)
    };
    *s1 + *s2
}

fn main() {
    let res1 = dup_shared_borrow(true);
    let res2 = dup_shared_borrow(false);
    assert!(res1 == 2);
    assert!(res2 == 0);
    print(res1);
}
```
-/

def X_FREEZE : TypedVar := Var.of "x" (.refMut 0 .int)
def PX_FREEZE : TypedVar := Var.of "px" (.ref 0 .int)
def RET_FREEZE : TypedVar := Var.of "ret" (.ref 0 .int)

def freezeDecl : FunDecl := {
  name := "freeze"
  regions := [0]
  params := [X_FREEZE.decl]
  locals := [PX_FREEZE.decl]
  retVar := RET_FREEZE
  retTy := .ref 0 .int
  body := seq [
    PX_FREEZE.assign_to (X_FREEZE.deref.borrowed Shr),
    RET_FREEZE.assign_to PX_FREEZE.moved,
    ret
  ]
}

def B : TypedVar := Var.of "b" .bool
def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def RY : TypedVar := Var.of "ry" (.ref 0 .int)
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def Q : TypedVar := Var.of "q" (.ref 0 .int)
def S1 : TypedVar := Var.of "s1" (.ref 0 .int)
def S2 : TypedVar := Var.of "s2" (.ref 0 .int)
def RET_DUP : TypedVar := Var.of "ret" .int

def dupSharedBorrowDecl : FunDecl := {
  name := "dup_shared_borrow"
  regions := []
  params := [B.decl]
  locals := [X.decl, Y.decl, RY.decl, PX.decl, Q.decl, S1.decl, S2.decl]
  retVar := RET_DUP
  retTy := .int
  body := seq [
    X.assign_to (i 0),
    Y.assign_to (i 1),
    RY.assign_to (Y.borrowed Shr),
    ifthen B.copied
      (seq [
        S1.assign_to RY.copied,
        S2.assign_to RY.copied
      ])
      (seq [
        PX.assign_to (X.borrowed Mut),
        call Q "freeze" [PX.moved],
        S1.assign_to Q.copied,
        S2.assign_to Q.moved
      ]),
    RET_DUP.assign_to (S1.deref.copied.add S2.deref.copied),
    ret
  ]
}

def RES1 : TypedVar := Var.of "res1" .int
def RES2 : TypedVar := Var.of "res2" .int
def COND1 : TypedVar := Var.of "cond1" .bool
def COND2 : TypedVar := Var.of "cond2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [RES1.decl, RES2.decl, COND1.decl, COND2.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    call RES1 "dup_shared_borrow" [b true],
    call RES2 "dup_shared_borrow" [b false],
    COND1.assign_to (RES1.copied.eq (i 2)),
    assert_ COND1.copied,
    COND2.assign_to (RES2.copied.eq (i 0)),
    assert_ COND2.copied,
    print RES1,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [freezeDecl, dupSharedBorrowDecl, mainDecl]

private abbrev symProg : LLBCSharp.Prog := LLBCSharp.toSymbolicProg prog

#compile_llbc symProg (LLBCSharp.toSymbolicFunDecl freezeDecl)

private def envAfterFreeze : LLBCSharp.FnEnv LeanDev.ITree.EmptyE :=
  LLBCSharp.buildFnEnv
    [("freeze", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl freezeDecl) freeze)]
    (fun _ => none)

#compile_llbc (fnEnv := envAfterFreeze) symProg (LLBCSharp.toSymbolicFunDecl dupSharedBorrowDecl)

private def envAfterDup : LLBCSharp.FnEnv LeanDev.ITree.EmptyE :=
  LLBCSharp.buildFnEnv
    [("freeze", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl freezeDecl) freeze),
     ("dup_shared_borrow", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl dupSharedBorrowDecl) dup_shared_borrow)]
    (fun _ => none)

#compile_llbc (fnEnv := envAfterDup) symProg (LLBCSharp.toSymbolicFunDecl mainDecl)

def prog_fnEnv : LLBCSharp.FnEnv LeanDev.ITree.EmptyE :=
  LLBCSharp.buildFnEnv
    [("freeze", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl freezeDecl) freeze),
     ("dup_shared_borrow", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl dupSharedBorrowDecl) dup_shared_borrow),
     ("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main)]
    (fun _ => none)

@[simp] theorem prog_fnEnv_main :
    prog_fnEnv "main" =
      some (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := rfl

theorem prog_borrow_checks :
    ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem, prog_fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) prog_fnEnv fd f_sem := by
  intro fd hfd
  dsimp only [prog, LLBCSharp.toSymbolicProg, List.map] at hfd
  rcases List.mem_cons.mp hfd with rfl | hfd
  · refine ⟨_, rfl, (freeze_borrow_checks.congr_fnEnv_called (fun fn h => by
      have h' : fn ∈ (LLBCSharp.toSymbolicFunDecl freezeDecl).body.calledFuns := h
      cases (by decide : (LLBCSharp.toSymbolicFunDecl freezeDecl).body.calledFuns = []) ▸ h')).to_borrowChecksSem⟩
  · rcases List.mem_cons.mp hfd with rfl | hfd
    · refine ⟨_, rfl, (dup_shared_borrow_borrow_checks.congr_fnEnv_called (fun fn h => by
        have h' : fn ∈ (LLBCSharp.toSymbolicFunDecl dupSharedBorrowDecl).body.calledFuns := h
        rw [show (LLBCSharp.toSymbolicFunDecl dupSharedBorrowDecl).body.calledFuns = ["freeze"] from by decide,
          List.mem_singleton] at h'
        subst h'; rfl)).to_borrowChecksSem⟩
    · rcases List.mem_singleton.mp hfd with rfl
      refine ⟨_, rfl, (main_borrow_checks.congr_fnEnv_called (fun fn h => by
        have h' : fn ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns := h
        rw [show (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns = ["dup_shared_borrow", "dup_shared_borrow"] from by decide] at h'
        rcases List.mem_cons.mp h' with rfl | h''
        · rfl
        · rw [List.mem_singleton.mp h'']; rfl)).to_borrowChecksSem⟩

/-! ### Weakest-Precondition Specifications (`ITree.Iris`) -/

section WPSpecs

open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_freeze {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (freeze x)
      (fun res => iprop(⌜res.1 = x⌝ ∗ wpPure ⊤ (res.2 ()) (fun x' => iprop(⌜x' = x⌝)))) := by
  dsimp only [freeze]
  wp_pures
  imodintro
  isplitr
  · ipureintro; first | rfl | trivial
  · wp_pures

theorem wp_dup_shared_borrow {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (b : Bool) :
    ⊢@{IProp GF} wpPure ⊤ (dup_shared_borrow b)
      (fun r => iprop(⌜r = if b then 2 else 0⌝)) := by
  dsimp only [dup_shared_borrow]
  cases b
  · wp_step_later
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = 0⌝ ∗ wpPure ⊤ (res.2 ()) (fun x' => iprop(⌜x' = 0⌝)))))
    · iintro %res ⟨%h1, Hback⟩
      wp_bind
      iapply wpWith_wand $$ [] Hback
      iintro %x' %hx'
      subst hx'
      rw [h1]
      wp_pures
    · iapply (wp_freeze 0)
  · simp only [ite_true]
    wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = if true then 2 else 0⌝)))
  · iintro %r₁ %hr₁
    subst hr₁
    wp_step_later
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = if false then 2 else 0⌝)))
    · iintro %r₂ %hr₂
      simp only [Bool.false_eq_true, ite_false] at hr₂
      subst hr₂
      simp only [ite_true]
      wp_pures
    · iapply (wp_dup_shared_borrow false)
  · iapply (wp_dup_shared_borrow true)

/-- End-to-end Iris adequacy for `main` in compiled `PL`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_shared_borrow_bug : IO Unit := printExample "shared_borrow_bug" prog

end LeanDev.LLBC.SharedBorrowBug
