import LeanDev.Examples.Utils

namespace LeanDev.LLBC.MultiContinueLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Multi-`continue` Loop Reborrowing Distinct Targets
Demonstrates borrow-checking a `loop` with multiple `continue` branches that reborrow distinct
underlying variables (`x` on one path via `p = &mut (*p)` and `y` on the other via `p = &mut y`).

```rust
fn reborrow_either_in_loop(b: bool) -> int {
    let mut x = 0;
    let mut y = 0;
    let mut p = &mut x;
    loop {
        *p = *p + 1;
        if *p == 10 {
            break;
        }
        if b {
            p = &mut (*p);
            continue;
        } else {
            p = &mut y;
            continue;
        }
    }
    x + y
}

fn main() {
    let r1 = reborrow_either_in_loop(true);
    let r2 = reborrow_either_in_loop(false);
    assert!(r1 == 10);
    assert!(r2 == 11);
}
```
-/

def B : TypedVar := Var.of "b" .bool
def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def P : TypedVar := Var.of "p" (.refMut 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .int

def reborrowEitherInLoopDecl : FunDecl := {
  name := "reborrow_either_in_loop"
  regions := []
  params := [B.decl]
  locals := [X.decl, Y.decl, P.decl, COND.decl]
  retVar := RET_V
  retTy := .int
  body := seq [
    X.assign_to (i 0),
    Y.assign_to (i 0),
    P.assign_to (X.borrowed Mut),
    looping (seq [
      P.deref.assign_to (P.deref.copied.add (i 1)),
      COND.assign_to (P.deref.copied.eq (i 10)),
      ifthen COND.copied
        (break_n 0)
        (ifthen B.copied
          (seq [
            P.assign_to (P.deref.borrowed Mut),
            continue_n 0
          ])
          (seq [
            P.assign_to (Y.borrowed Mut),
            continue_n 0
          ]))
    ]),
    RET_V.assign_to (X.copied.add Y.copied),
    ret
  ]
}

def R1_MAIN : TypedVar := Var.of "r1" .int
def R2_MAIN : TypedVar := Var.of "r2" .int
def C1_MAIN : TypedVar := Var.of "c1" .bool
def C2_MAIN : TypedVar := Var.of "c2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [R1_MAIN.decl, R2_MAIN.decl, C1_MAIN.decl, C2_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    call R1_MAIN "reborrow_either_in_loop" [b true],
    call R2_MAIN "reborrow_either_in_loop" [b false],
    C1_MAIN.assign_to (R1_MAIN.copied.eq (i 10)),
    assert_ C1_MAIN.copied,
    C2_MAIN.assign_to (R2_MAIN.copied.eq (i 11)),
    assert_ C2_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

set_option maxHeartbeats 2000000

def prog : Prog := [reborrowEitherInLoopDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem reborrowEitherInLoopDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic reborrowEitherInLoopDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair reborrowEitherInLoopDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

section WPSpecs
open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

set_option maxHeartbeats 0 in
theorem wp_reborrow_either_in_loop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (flag : Bool) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "reborrow_either_in_loop" [.bool flag]) {{ r,
      ⌜r = .int (if flag then 10 else 11)⌝ }} := by
  wp_call
  cases flag
  · wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
  · wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures
    wp_loop; wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_apply (wp_reborrow_either_in_loop true)
  wp_pures
  wp_apply (wp_reborrow_either_in_loop false)
  wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_multi_continue_loop : IO Unit := printExample "multi_continue_loop" prog prog_hllc

end LeanDev.LLBC.MultiContinueLoop
