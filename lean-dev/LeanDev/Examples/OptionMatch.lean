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

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem fDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic fDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair fDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

/-- Lets `wp_call` unfold the bodies of the simplified `prog_hllc` by `rfl`. -/
instance : HLLC.Iris.ProgUnfold prog_hllc :=
  .ofSimplify prog_hllc prog_hllc_raw rfl 1000 (by decide +kernel)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

theorem prog_adequate_hllc : ProgAdequateHLLC prog prog_hllc :=
  progAdequateHLLC_of_borrowChecksHLLC prog_borrowChecksHLLC

theorem prog_adequacy : ProgAdequate prog :=
  progAdequate_of_borrowChecksHLLC prog_borrowChecksHLLC

/-! ### Weakest-Precondition Specifications of the HLLC Model (`HLLC.Iris`) -/

section WPSpecs

open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_f {PROP : Type} [BI PROP] (x : Int) :
    ⊢@{PROP} HLLC_WP[prog_hllc] (.call "f" [.val (.inr (.int x))]) {{ r,
      ⌜∃ back : HLLC.Val, r = .val (.pair .unit back) ∧
        (⊢@{PROP} HLLC_WP[prog_hllc] (.app (.val back) .unit) {{ r',
          ⌜r' = .val (.inr (.int 1))⌝ }})⌝ }} := by
  wp_call
  wp_pures
  refine ⟨_, rfl, ?_⟩
  wp_pures

theorem wp_main :
    ⊢@{IProp EmptyGF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures
  wp_apply (wp_f 0)
  obtain ⟨back, hv, hback⟩ := hv
  cases hv
  wp_pures
  wp_apply hback
  wp_pures

/-- Litmus test: absence of panics in compiled `PL` execution of `mainDecl`, derived from the
    weakest-precondition specification `wp_main` of the HLLC model via `HLLC.Iris.wp_adequacy` and
    the end-to-end simulation. -/
theorem main_never_panics :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n mainDecl.initPLState
      (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl) :=
  pl_not_panic_of_hllc_wp prog_adequate_hllc (by simp [prog]) wp_main

end WPSpecs

def example_option_match : IO Unit := printExample "option_match" prog prog_hllc

end LeanDev.LLBC.OptionMatch
