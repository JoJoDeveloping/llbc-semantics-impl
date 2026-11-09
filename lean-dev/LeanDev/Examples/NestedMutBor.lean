import LeanDev.Examples.Utils

namespace LeanDev.LLBC.NestedMutBor
open LeanDev.LLBC Ergonomics

/-!
## Example: Nested Mutable Borrows
Corresponds to §3 p.8–9 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn main() {
    let mut x = 0;
    let mut px = &mut x;
    let ppx = &mut px;
    **ppx = 1;
    assert!(x == 1);
    print(x);
}
```
-/

def X : TypedVar := Var.of "x" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def PPX : TypedVar := Var.of "ppx" (.refMut 0 (.refMut 0 .int))
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX.decl, PPX.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    PX.assign_to (X.borrowed Mut),
    PPX.assign_to (PX.borrowed Mut),
    PPX.deref.deref.assign_to (i 1),
    COND.assign_to (X.copied.eq (i 1)),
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

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

theorem prog_adequate_hllc : ProgAdequateHLLC prog prog_hllc :=
  progAdequateHLLC_of_borrowChecksHLLC prog_borrowChecksHLLC

theorem prog_adequacy : ProgAdequate prog :=
  progAdequate_of_borrowChecksHLLC prog_borrowChecksHLLC

section WPSpecs

open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

/-- `prog_hllc_raw` is HLLC-adequate for `prog` (raw, unsimplified translation). -/
theorem prog_adequate_hllc_raw : ProgAdequateHLLC prog prog_hllc_raw :=
  progAdequateHLLC_of_borrowChecksHLLC_raw prog_borrowChecksHLLC

/-- **Spec of `main`**: `main ()` returns `()`. -/
theorem wp_main :
    ⊢@{IProp EmptyGF} HLLC_WP[prog_hllc_raw] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures

/-- **Litmus test**: absence of panics in compiled `PL` execution of `mainDecl`, derived from the
    weakest-precondition specification `wp_main` of the HLLC model via `HLLC.Iris.wp_adequacy` and
    the end-to-end simulation (no executable evaluator, no HLLC determinism). -/
theorem main_never_panics :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n mainDecl.initPLState
      (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl) :=
  pl_not_panic_of_hllc_wp prog_adequate_hllc_raw (by simp [prog]) wp_main

end WPSpecs

def example_nested_mut_bor : IO Unit := printExample "nested_mut_bor" prog prog_hllc

end LeanDev.LLBC.NestedMutBor
