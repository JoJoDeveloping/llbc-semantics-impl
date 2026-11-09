import LeanDev.Examples.Utils

namespace LeanDev.LLBC.RefIncr
open LeanDev.LLBC Ergonomics

/-!
## Example: `ref_incr` and `test_incr`
Corresponds to §2 p.4 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn ref_incr<'a>(x: &'a mut i32) {
    *x = *x + 1;
}

fn main() {
    let mut y = 0;
    let py = &mut y;
    ref_incr(py);
    assert!(y == 1);
}
```
-/

def X : TypedVar := Var.of "x" (.refMut 0 .int)
def RET_FN : TypedVar := Var.of "ret" .unit

def refIncrDecl : FunDecl := {
  name := "ref_incr"
  regions := [0]
  params := [X.decl]
  locals := []
  retVar := RET_FN
  retTy := .unit
  body := seq [
    X.deref.assign_to (X.deref.copied.add (i 1)),
    RET_FN.assign_to u,
    ret
  ]
}

def Y : TypedVar := Var.of "y" .int
def PY : TypedVar := Var.of "py" (.refMut 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def CALL_RET : TypedVar := Var.of "call_ret" .unit
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, PY.decl, COND.decl, CALL_RET.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    Y.assign_to (i 0),
    PY.assign_to (Y.borrowed Mut),
    call CALL_RET "ref_incr" [PY.moved],
    COND.assign_to (Y.copied.eq (i 1)),
    assert_ COND.copied,
    print Y,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [refIncrDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem refIncrDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic refIncrDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair refIncrDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

theorem prog_adequate_hllc : ProgAdequateHLLC prog prog_hllc :=
  progAdequateHLLC_of_borrowChecksHLLC prog_borrowChecksHLLC

theorem prog_adequacy : ProgAdequate prog :=
  progAdequate_of_borrowChecksHLLC prog_borrowChecksHLLC

/-! ### Weakest-Precondition Specifications of the HLLC Model (`HLLC.Iris`)

The raw (unsimplified) translation `prog_hllc_raw` is used for the program-logic proofs: it is
structurally computable, so `wp_call` can unfold function bodies by `rfl`, and the stepping tactics
`wp_pures` / `wp_apply` discharge the bookkeeping `let`s of the translation automatically. -/

section WPSpecs

open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

/-- `prog_hllc_raw` is HLLC-adequate for `prog` (raw, unsimplified translation). -/
theorem prog_adequate_hllc_raw : ProgAdequateHLLC prog prog_hllc_raw :=
  progAdequateHLLC_of_borrowChecksHLLC_raw prog_borrowChecksHLLC

/-- **Spec of `ref_incr`**: `ref_incr n` returns `((), back)` where the backward function applied to
    `()` yields the updated borrowed value `n + 1`. -/
theorem wp_ref_incr {PROP : Type} [BI PROP] (n : Int) :
    ⊢@{PROP} HLLC_WP[prog_hllc_raw] (.call "ref_incr" [.int n]) {{ r,
      ⌜∃ back : HLLC.Val, r = .val (.pair .unit back) ∧
        (⊢@{PROP} HLLC_WP[prog_hllc_raw] (.app (.val back) .unit) {{ r', ⌜r' = .int (n + 1)⌝ }})⌝ }} := by
  wp_call
  wp_pures
  refine ⟨_, rfl, ?_⟩
  wp_pures

/-- **Spec of `main`**: `main ()` returns `()` (in particular, the `assert!(y == 1)` never panics). -/
theorem wp_main :
    ⊢@{IProp EmptyGF} HLLC_WP[prog_hllc_raw] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures
  wp_apply (wp_ref_incr 0)
  obtain ⟨back, hv, hback⟩ := hv
  cases hv
  wp_pures
  wp_apply hback
  wp_pures

/-- **Litmus test**: absence of panics in compiled `PL` execution of `mainDecl`, derived from the
    weakest-precondition specification `wp_main` of the HLLC model via `HLLC.Iris.wp_adequacy` and
    the end-to-end simulation (no executable evaluator, no HLLC determinism). -/
theorem main_never_panics :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n mainDecl.initPLState
      (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl) :=
  pl_not_panic_of_hllc_wp prog_adequate_hllc_raw (by simp [prog]) wp_main

/-- End-to-end soundness and safety for `ref_incr`'s `main`, from `wp_main`. -/
theorem main_end_to_end_safety :
    ProgSafe prog ∧
    (∀ n Ω', ¬ LLBC.StepEvalStmt .llbc prog n mainDecl.initState mainDecl.body (.done .panic Ω')) ∧
    (∀ {Ω_pl : PL.State}, PLLLBCRel Ω_pl mainDecl.initState →
      PLSafe (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt mainDecl.body) ∧
      LLBCPLBisimilar prog mainDecl.initState Ω_pl mainDecl.body ∧
      ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
        (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl)) :=
  end_to_end_hllc_wp_to_pl_safety prog_adequate_hllc_raw (by simp [prog]) rfl wp_main

end WPSpecs

def example_ref_incr : IO Unit := printExample "ref_incr" prog prog_hllc

end LeanDev.LLBC.RefIncr
