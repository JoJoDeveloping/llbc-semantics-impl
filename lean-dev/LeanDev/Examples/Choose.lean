import LeanDev.Examples.Utils

namespace LeanDev.LLBC.Choose
open LeanDev.LLBC Ergonomics

/-!
## Example: `choose` and `test_choose`
Corresponds to §2 p.5–6 & §4.1 p.20 in `2206.07185.pdf` and §4.1 p.16 & §4.3 p.21 in `2404.02680.pdf`.

```rust
fn choose<'a>(b: bool, x: &'a mut i32, y: &'a mut i32) -> &'a mut i32 {
    if b { x } else { y }
}

fn main() {
    let mut x = 0;
    let mut y = 0;
    let px = &mut x;
    let py = &mut y;
    let pz = choose(true, px, py);
    *pz = *pz + 1;
    assert!(*pz == 1);
    assert!(x == 1);
    assert!(y == 0);
    print(x);
}
```
-/

def B : TypedVar := Var.of "b" .bool
def X_CHOOSE : TypedVar := Var.of "x" (.refMut 0 .int)
def Y_CHOOSE : TypedVar := Var.of "y" (.refMut 0 .int)
def RET_CHOOSE : TypedVar := Var.of "ret" (.refMut 0 .int)

def chooseDecl : FunDecl := {
  name := "choose"
  regions := [0]
  params := [B.decl, X_CHOOSE.decl, Y_CHOOSE.decl]
  locals := []
  retVar := RET_CHOOSE
  retTy := .refMut 0 .int
  body := ifthen B.copied
    (seq [RET_CHOOSE.assign_to X_CHOOSE.moved, ret])
    (seq [RET_CHOOSE.assign_to Y_CHOOSE.moved, ret])
}

def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def PY : TypedVar := Var.of "py" (.refMut 0 .int)
def PZ : TypedVar := Var.of "pz" (.refMut 0 .int)
def C1 : TypedVar := Var.of "c1" .bool
def C2 : TypedVar := Var.of "c2" .bool
def C3 : TypedVar := Var.of "c3" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [X.decl, Y.decl, PX.decl, PY.decl, PZ.decl, C1.decl, C2.decl, C3.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    Y.assign_to (i 0),
    PX.assign_to (X.borrowed Mut),
    PY.assign_to (Y.borrowed Mut),
    call PZ "choose" [b true, PX.moved, PY.moved],
    PZ.deref.assign_to (PZ.deref.copied.add (i 1)),
    C1.assign_to (PZ.deref.copied.eq (i 1)),
    assert_ C1.copied,
    C2.assign_to (X.copied.eq (i 1)),
    assert_ C2.copied,
    C3.assign_to (Y.copied.eq (i 0)),
    assert_ C3.copied,
    print X,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [chooseDecl, mainDecl]

theorem chooseDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic chooseDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_pair chooseDecl_borrowChecks mainDecl_borrowChecks

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem chooseDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic chooseDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair chooseDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

/-
theorem choose_prog_adequate_hllc : ProgAdequateHLLC prog prog_hllc :=
  progAdequateHLLC_of_borrowChecksHLLC prog_borrowChecksHLLC
-/

/-- Litmus test: Evaluation of pure functional `main` model terminates in `.unit` without panic. -/
theorem choose_main_hllc_eval :
    HLLC.eval prog_hllc_raw 100 100 (.call "main" []) = some (HLLC.Result.val HLLC.Val.unit) := by
  rfl

/-
/-- Litmus test: Absence of panics in compiled PL execution of `mainDecl`
    derived from HLLC functional evaluation and simulation. -/
theorem choose_main_never_panics :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n mainDecl.initPLState
      (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl) :=
  pl_not_panic_of_hllc_eval_val choose_prog_adequate_hllc (by simp [prog]) choose_main_hllc_eval

abbrev main_never_panics := choose_main_never_panics

/-- End-to-end soundness and safety for `choose`:
    `prog` is safe, `main` never panics, and compiled `PL` execution is bisimilar and never panics. -/
theorem choose_end_to_end_safety :
    ProgSafe prog ∧
    (∀ n Ω', ¬ LLBC.StepEvalStmt .llbc prog n mainDecl.initState mainDecl.body (.done .panic Ω')) ∧
    (∀ {Ω_pl : PL.State}, PLLLBCRel Ω_pl mainDecl.initState →
      PLSafe (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt mainDecl.body) ∧
      LLBCPLBisimilar prog mainDecl.initState Ω_pl mainDecl.body ∧
      ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
        (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl)) :=
  end_to_end_hllc_to_pl_safety choose_prog_adequate_hllc (by simp [prog]) rfl choose_main_hllc_eval
-/

def example_choose : IO Unit := printExample "choose" prog prog_hllc


end LeanDev.LLBC.Choose
