import LeanDev.Examples.Utils

namespace LeanDev.LLBC.BranchJoin
open LeanDev.LLBC Ergonomics

/-!
## Example: Branching Join
Corresponds to §5.1 p.23 in `2404.02680.pdf` (Sound Borrow-Checking 2024).

The branching logic is factored into `branch_join` with the condition `b` as a parameter, so that
`b` is symbolic: both branches of `if b` are borrow-checked and their `.unit` outcomes are joined
(`SymEvalStmtHLLC.join`) into a single state where `p ↦ borrow^m ℓ₂ σ` and the region abstraction
`{ borrow^m ℓ_y _, borrow^m ℓ_x _, loan^m ℓ₂ }` ties `p` back to `x` and `y`.

```rust
fn branch_join(b: bool) -> i32 {
    let mut x = 0;
    let mut y = 1;
    let px = &mut x;
    let py = &mut y;
    let p = if b { px } else { py };
    *p = 2;
    assert!(0 <= x);
    print(x);
    x
}

fn main() {
    let res = branch_join(true);
    assert!(res == 2);
    print(res);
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
def RET_BJ : TypedVar := Var.of "ret" .int

def branchJoinDecl : FunDecl := {
  name := "branch_join"
  regions := [0]
  params := [B.decl]
  locals := [X.decl, Y.decl, PX.decl, PY.decl, P.decl, COND.decl]
  retVar := RET_BJ
  retTy := .int
  body := seq [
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
    RET_BJ.assign_to X.copied,
    ret
  ]
}

def RES : TypedVar := Var.of "res" .int
def COND_MAIN : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [RES.decl, COND_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    call RES "branch_join" [b true],
    COND_MAIN.assign_to (RES.copied.eq (i 2)),
    assert_ COND_MAIN.copied,
    print RES,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [branchJoinDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem branchJoinDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic branchJoinDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair branchJoinDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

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

/-- **Spec of `branch_join`**: `branch_join b` writes `2` through the joined borrow `p`, so it
    returns `2` if `b` (where `p` borrows `x`) and `0` otherwise (the assertion never fails). -/
theorem wp_branch_join {PROP : Type} [BI PROP] (b : Bool) :
    ⊢@{PROP} HLLC_WP[prog_hllc] (.call "branch_join" [.bool b])
      {{ r, ⌜r = .int (if b then 2 else 0)⌝ }} := by
  wp_call
  cases b
  · wp_pures
  · wp_pures

/-- **Spec of `main`**: `main ()` returns `()` (the `assert!(res == 2)` passes), proved
    compositionally from `wp_branch_join`. -/
theorem wp_main :
    ⊢@{IProp EmptyGF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_apply (wp_branch_join true)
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
