import LeanDev.Examples.Utils

namespace LeanDev.LLBC.IdShr
open LeanDev.LLBC Ergonomics

/-!
## Example: `id_shr` (Shared Reference Identity & Caller Field Reborrow)

```rust
fn id_shr<'a>(p: &'a (i32, i32)) -> &'a (i32, i32) {
    p
}

fn main() {
    let y = (1, 2);
    let py = &y;
    let x = id_shr(move py);
    let z = &((*x).0);
    assert!(*z == 1);
    assert!((*x).1 == 2);
}
```
-/

def P : TypedVar := Var.of "p" (.ref 0 (.pair .int .int))
def RET_ID : TypedVar := Var.of "ret" (.ref 0 (.pair .int .int))

def idShrDecl : FunDecl := {
  name := "id_shr"
  regions := [0]
  params := [P.decl]
  locals := []
  retVar := RET_ID
  retTy := .ref 0 (.pair .int .int)
  body := seq [
    RET_ID.assign_to P.moved,
    ret
  ]
}

def Y : TypedVar := Var.of "y" (.pair .int .int)
def PY : TypedVar := Var.of "py" (.ref 0 (.pair .int .int))
def X : TypedVar := Var.of "x" (.ref 0 (.pair .int .int))
def Z : TypedVar := Var.of "z" (.ref 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, PY.decl, X.decl, Z.decl, COND.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    Y.assign_to (p (i 1) (i 2)),
    PY.assign_to (Y.borrowed Shr),
    call X "id_shr" [PY.moved],
    Z.assign_to ((X.deref.field Fst).borrowed Shr),
    COND.assign_to (Z.deref.copied.eq (i 1)),
    assert_ COND.copied,
    COND.assign_to ((X.deref.field Snd).copied.eq (i 2)),
    assert_ COND.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [idShrDecl, mainDecl]

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_id_shr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (id_shr (x, y)) (fun r => iprop(⌜r = (x, y)⌝)) := by
  dsimp only [id_shr]
  erw [wpPure_ret]
  wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = (1, 2)⌝)))
  · iintro %r %hr
    subst hr
    erw [wpPure_ret]
    wp_pures
  · iapply (wp_id_shr 1 2)

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_id_shr : IO Unit := printExample "id_shr" prog

end LeanDev.LLBC.IdShr
