import LeanDev.Examples.Utils

namespace LeanDev.LLBC.BranchJoin
open LeanDev.LLBC Ergonomics

/-!
## Example: Branching Join
Corresponds to §5.1 p.23 in `2404.02680.pdf` (Sound Borrow-Checking 2024).

```rust
fn main() {
    let b = true;
    let mut x = 0;
    let mut y = 1;
    let px = &mut x;
    let py = &mut y;
    let p = if b { px } else { py };
    *p = 2;
    assert!(0 <= x);
    print(x);
}
```
-/

def B : TypedVar := Var.of "b" .bool
def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def PY : TypedVar := Var.of "py" (.refMut 0 .int)
def P : TypedVar := Var.of "p" (.refMut 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [B.decl, X.decl, Y.decl, PX.decl, PY.decl, P.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    B.assign_to (b true),
    X.assign_to (i 0),
    Y.assign_to (i 1),
    PX.assign_to (X.borrowed Mut),
    PY.assign_to (Y.borrowed Mut),
    ifthen B.copied
      (P.assign_to PX.moved)
      (P.assign_to PY.moved),
    P.deref.assign_to (i 2),
    COND.assign_to ((i 0).le X.copied),
    assert_ COND.copied,
    print X,
    RET_V.assign_to u,
    ret
  ]
}

def prog : Prog := [mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.head (by decide)) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_singleton mainDecl_borrowChecksHLLC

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

theorem wp_main :
    ⊢@{IProp EmptyGF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures

/-- Litmus test: absence of panics in compiled `PL` execution of `mainDecl`, derived from the
    weakest-precondition specification `wp_main` of the HLLC model via `HLLC.Iris.wp_adequacy` and
    the end-to-end simulation. -/
theorem main_never_panics :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n mainDecl.initPLState
      (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl) :=
  pl_not_panic_of_hllc_wp prog_adequate_hllc (by simp [prog]) wp_main

end WPSpecs

def example_branch_join : IO Unit := printExample "branch_join" prog prog_hllc

end LeanDev.LLBC.BranchJoin
