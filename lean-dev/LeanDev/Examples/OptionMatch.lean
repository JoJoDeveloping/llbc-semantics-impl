import LeanDev.Examples.Utils

namespace LeanDev.LLBC.OptionMatch
open LeanDev.LLBC Ergonomics

/-!
## Example: Option Match and Mutation
Corresponds to §4.1 p.19 in `2206.07185.pdf` (Aeneas ICFP 2022).

`Option<i32>` is encoded as `() + int` (`None = Left ()`, `Some(x) = Right x`).

```rust
fn f(po: &mut Option<i32>) {
    match *po {
        None => panic!(),
        Some(ref mut r) => { *r = 1; }
    }
}

fn main() {
    let mut opt = Some(0);
    f(&mut opt);
    match opt {
        None => panic!(),
        Some(v) => {
            assert!(v == 1);
            print(v);
        }
    }
}
```
-/

def OptionInt : Ty := .sum .unit .int

def PO : TypedVar := Var.of "po" (.refMut 0 OptionInt)
def R : TypedVar := Var.of "r" (.refMut 0 .int)
def RET_F : TypedVar := Var.of "ret" .unit

def fDecl : FunDecl := {
  name := "f"
  regions := [0]
  params := [PO.decl]
  locals := [R.decl]
  retVar := RET_F
  retTy := .unit
  body := matchon PO.deref
    panic
    (seq [
      R.assign_to ((PO.deref.field Right).borrowed Mut),
      R.deref.assign_to (i 1),
      RET_F.assign_to u,
      ret
    ])
}

def OPT : TypedVar := Var.of "opt" OptionInt
def POPT : TypedVar := Var.of "popt" (.refMut 0 OptionInt)
def CALL_RET : TypedVar := Var.of "call_ret" .unit
def COND : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [OPT.decl, POPT.decl, CALL_RET.decl, COND.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    OPT.assign_to (r (i 0) .unit),
    POPT.assign_to (OPT.borrowed Mut),
    call CALL_RET "f" [POPT.moved],
    matchon OPT
      panic
      (seq [
        COND.assign_to ((OPT.field Right).copied.eq (i 1)),
        assert_ COND.copied,
        print (OPT.field Right),
        RET_MAIN.assign_to u,
        ret
      ])
  ]
}

def prog : Prog := [fDecl, mainDecl]

#compile_llbc_prog prog

/-! ### Weakest-Precondition Specifications of the `ITree` Model (`ITree.Iris`) -/

section WPSpecs

open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_f {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (f (.inr x)) (fun r => iprop(∃ back, ⌜r = .inl ((), back)⌝ ∗
      wpPure ⊤ (back ()) (fun r' => iprop(⌜r' = .inr 1⌝)))) := by
  dsimp only [f, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  erw [wpPure_ret]
  imodintro
  iexists _
  isplitl []
  · ipureintro; rfl
  · erw [wpPure_ret]
    wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  wp_step_later
  wp_bind
  ihave Hf := wp_f (GF := GF) 0
  iapply LeanDev.ITree.Iris.wp_wand $$ [] Hf
  iintro %r ⟨%back, %hr, Hback⟩
  subst hr
  dsimp only
  wp_bind
  iapply LeanDev.ITree.Iris.wp_wand $$ [] Hback
  iintro %r' %hr'
  subst hr'
  simp only [↓reduceIte]
  wp_pures

/-- End-to-end Iris adequacy for `main` in compiled `PL`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun {_} => wp_main)

end WPSpecs

def example_option_match : IO Unit := printExample "option_match" prog

end LeanDev.LLBC.OptionMatch
