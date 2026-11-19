import LeanDev.Examples.Utils

namespace LeanDev.LLBC.NestedLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Nested Loop with Multi-Level Break and Continue

Demonstrates multi-level loop control flow with mutable references:
- `continue 0`: inner loop continue
- `continue 1`: outer loop continue (multi-level continue)
- `break 0`: inner loop break
- `break 1`: outer loop break (multi-level break)

```rust
fn main() {
    let mut x = 0;
    let mut p = &mut x;
    loop {
        loop {
            p = &mut (*p);
            if *p == 0 {
                *p = *p + 1;
                continue 0;
            } else if *p == 1 {
                *p = *p + 1;
                continue 1;
            } else if *p == 2 {
                *p = *p + 1;
                break 0;
            } else {
                break 1;
            }
        }
        *p = *p + 1;
        continue 0;
    }
    assert!(x == 4);
}
```
-/

def X : TypedVar := Var.of "x" .int
def P : TypedVar := Var.of "p" (.refMut 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, P.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    P.assign_to (X.borrowed Mut),
    looping (seq [
      looping (seq [
        P.assign_to (P.deref.borrowed Mut),
        COND.assign_to (P.deref.copied.eq (i 0)),
        ifthen COND.copied
          (seq [
            P.deref.assign_to (P.deref.copied.add (i 1)),
            continue_n 0
          ])
          (seq [
            COND.assign_to (P.deref.copied.eq (i 1)),
            ifthen COND.copied
              (seq [
                P.deref.assign_to (P.deref.copied.add (i 1)),
                continue_n 1
              ])
              (seq [
                COND.assign_to (P.deref.copied.eq (i 2)),
                ifthen COND.copied
                  (seq [
                    P.deref.assign_to (P.deref.copied.add (i 1)),
                    break_n 0
                  ])
                  (break_n 1)
              ])
          ])
      ]),
      P.deref.assign_to (P.deref.copied.add (i 1)),
      continue_n 0
    ]),
    COND.assign_to (X.copied.eq (i 4)),
    assert_ COND.copied,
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

/-! ## HLLC Weakest-Precondition Specifications & End-to-End Adequacy -/

section WPSpecs

open _root_.Iris LeanDev.HLLC.Iris

set_option maxHeartbeats 0 in
/-- Specification of `main`: executes the nested loops with multi-level `break`/`continue`,
    checks `x == 4`, and returns `()`. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures

/-- End-to-end Iris adequacy for `main` in compiled `PL`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_nested_loop : IO Unit := printExample "nested_loop" prog prog_hllc

#eval example_nested_loop

end LeanDev.LLBC.NestedLoop
