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

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem getFstDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic getFstDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair getFstDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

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

theorem wp_get_fst {PROP : Type} [BI PROP] (x y : Int) :
    ⊢@{PROP} HLLC_WP[prog_hllc] (.call "get_fst" [.val (.pair (.int x) (.int y))]) {{ r,
      ⌜r = .val (.int x)⌝ }} := by
  wp_call
  wp_pures

theorem wp_main :
    ⊢@{IProp EmptyGF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures
  wp_apply (wp_get_fst 1 2)
  wp_pures

/-- Litmus test: absence of panics in compiled `PL` execution of `mainDecl`, derived from the
    weakest-precondition specification `wp_main` of the HLLC model via `HLLC.Iris.wp_adequacy` and
    the end-to-end simulation. -/
theorem main_never_panics :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n mainDecl.initPLState
      (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl) :=
  pl_not_panic_of_hllc_wp prog_adequate_hllc (by simp [prog]) wp_main

end WPSpecs

def example_get_fst : IO Unit := printExample "get_fst" prog prog_hllc

end LeanDev.LLBC.GetFst
