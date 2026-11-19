import LeanDev.Examples.Utils

namespace LeanDev.LLBC.EarlyReturnBranch
open LeanDev.LLBC Ergonomics

/-!
## Example: Early Return in a Branch
Demonstrates an early `return` inside one branch of `if` while the other branch continues
and mutates a borrow using symbolic unary negation (`minus`) and subtraction (`sub`).

```rust
fn clamp_nonneg<'0>(p: &'0 mut int) {
    if *p <= 0 {
        *p = 0;
        return;
    }
    let tmp = -(*p);
    *p = *p - tmp;
}

fn main() {
    let mut x = -5;
    let mut y = 3;
    clamp_nonneg(&mut x);
    clamp_nonneg(&mut y);
    assert!(x == 0);
    assert!(y == 6);
}
```
-/

def P : TypedVar := Var.of "p" (.refMut 0 .int)
def C : TypedVar := Var.of "c" .bool
def TMP : TypedVar := Var.of "tmp" .int
def RET_V : TypedVar := Var.of "ret" .unit

def clampNonnegDecl : FunDecl := {
  name := "clamp_nonneg"
  regions := [0]
  params := [P.decl]
  locals := [C.decl, TMP.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    C.assign_to (P.deref.copied.le (i 0)),
    ifthen C.copied
      (seq [
        P.deref.assign_to (i 0),
        RET_V.assign_to u,
        ret
      ])
      skip,
    TMP.assign_to (minus P.deref.copied),
    P.deref.assign_to (P.deref.copied.sub TMP.copied),
    RET_V.assign_to u,
    ret
  ]
}

def X_MAIN : TypedVar := Var.of "x" .int
def Y_MAIN : TypedVar := Var.of "y" .int
def PX_MAIN : TypedVar := Var.of "px" (.refMut 0 .int)
def PY_MAIN : TypedVar := Var.of "py" (.refMut 0 .int)
def CALL_RET : TypedVar := Var.of "call_ret" .unit
def C1_MAIN : TypedVar := Var.of "c1" .bool
def C2_MAIN : TypedVar := Var.of "c2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X_MAIN.decl, Y_MAIN.decl, PX_MAIN.decl, PY_MAIN.decl, CALL_RET.decl, C1_MAIN.decl, C2_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    X_MAIN.assign_to (i (-5)),
    Y_MAIN.assign_to (i 3),
    PX_MAIN.assign_to (X_MAIN.borrowed Mut),
    call CALL_RET "clamp_nonneg" [PX_MAIN.moved],
    PY_MAIN.assign_to (Y_MAIN.borrowed Mut),
    call CALL_RET "clamp_nonneg" [PY_MAIN.moved],
    C1_MAIN.assign_to (X_MAIN.copied.eq (i 0)),
    assert_ C1_MAIN.copied,
    C2_MAIN.assign_to (Y_MAIN.copied.eq (i 6)),
    assert_ C2_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [clampNonnegDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem clampNonnegDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic clampNonnegDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair clampNonnegDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

section WPSpecs
open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_clamp_nonneg {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (n : Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "clamp_nonneg" [.int n]) {{ r,
      ⌜∃ back : HLLC.Val, r = .val (.pair .unit back) ∧
        (⊢@{IProp GF} HLLC_WP[prog_hllc] (.app (.val back) .unit) {{ r',
          ⌜r' = .int (if decide (n ≤ 0) then 0 else n - -n)⌝ }})⌝ }} := by
  wp_call
  wp_pure
  cases h : decide (n ≤ 0)
  · wp_pures
    refine (pure_intro ⟨_, rfl, ?_⟩).trans fupd_intro
    wp_pures
  · wp_pures
    refine (pure_intro ⟨_, rfl, ?_⟩).trans fupd_intro
    wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_apply (wp_clamp_nonneg (-5))
  obtain ⟨back₁, hv₁, hback₁⟩ := hv
  cases hv₁
  wp_pures
  wp_apply (wp_clamp_nonneg 3)
  obtain ⟨back₂, hv₂, hback₂⟩ := hv
  cases hv₂
  wp_simp
  wp_apply hback₁
  wp_pure; wp_pure; wp_pure; wp_pure
  wp_apply hback₂
  wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_early_return_branch : IO Unit := printExample "early_return_branch" prog prog_hllc

end LeanDev.LLBC.EarlyReturnBranch
