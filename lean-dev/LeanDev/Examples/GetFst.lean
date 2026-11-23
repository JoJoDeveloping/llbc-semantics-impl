import LeanDev.Examples.Utils

namespace LeanDev.LLBC.GetFst
open LeanDev.LLBC Ergonomics

/-!
## Example: `get_fst` (Shared Reference Field Projection)

```rust
fn get_fst<'a>(x: &'a (i32, i32)) -> &'a i32 {
    &((*x).0)
}

fn main() {
    let y = (1, 2);
    let py = &y;
    let px = get_fst(move py);
    assert!(*px == 1);
    print(*px);
}
```
-/

def X : TypedVar := Var.of "x" (.ref 0 (.pair .int .int))
def RET_FST : TypedVar := Var.of "ret" (.ref 0 .int)

def getFstDecl : FunDecl := {
  name := "get_fst"
  regions := [0]
  params := [X.decl]
  locals := []
  retVar := RET_FST
  retTy := .ref 0 .int
  body := seq [
    RET_FST.assign_to ((X.deref.field Fst).borrowed Shr),
    ret
  ]
}

def Y : TypedVar := Var.of "y" (.pair .int .int)
def PY : TypedVar := Var.of "py" (.ref 0 (.pair .int .int))
def PX : TypedVar := Var.of "px" (.ref 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, PY.decl, PX.decl, COND.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    Y.assign_to (p (i 1) (i 2)),
    PY.assign_to (Y.borrowed Shr),
    call PX "get_fst" [PY.moved],
    COND.assign_to (PX.deref.copied.eq (i 1)),
    assert_ COND.copied,
    print PX.deref,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [getFstDecl, mainDecl]

#compile_llbc_prog prog

/-! ### Weakest-Precondition Specifications of the ITree Model (`ITree.Iris`) -/

section WPSpecs

open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_get_fst {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (get_fst (x, y)) (fun r => iprop(⌜r = x⌝)) := by
  dsimp only [get_fst]
  erw [wpPure_ret]
  wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 1⌝)))
  · iintro %r %hr
    subst hr
    simp only [↓reduceIte]
    erw [wpPure_ret]
    wp_pures
  · iapply (wp_get_fst 1 2)

/-- End-to-end Iris adequacy for `main` in compiled `PL`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_get_fst : IO Unit := printExample "get_fst" prog

end LeanDev.LLBC.GetFst
