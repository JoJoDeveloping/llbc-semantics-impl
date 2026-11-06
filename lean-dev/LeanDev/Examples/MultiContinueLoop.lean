import LeanDev.Examples.Utils

namespace LeanDev.LLBC.MultiContinueLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Multi-`continue` Loop Reborrowing Distinct Targets
Demonstrates borrow-checking a `loop` with multiple `continue` branches that reborrow distinct
underlying variables (`x` on one path via `p = &mut (*p)` and `y` on the other via `p = &mut y`).
The fixed-point loop invariant synthesizer joins the loop-entry state (where `p` borrows `x`)
with both `.cont 0` branch states (where `p` may borrow `x` or `y`) into a single loop region
abstraction `A_inv` holding `.loanMut ℓ_x` and `.loanMut ℓ_y`, and after the loop exits,
`A_inv` can be ended so both `x` and `y` can be read again.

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
```
-/

def B : TypedVar := Var.of "b" .bool
def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def P : TypedVar := Var.of "p" (.refMut 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET : TypedVar := Var.of "ret" .int

def reborrowEitherInLoopDecl : FunDecl := {
  name := "reborrow_either_in_loop"
  regions := []
  params := [B.decl]
  locals := [X.decl, Y.decl, P.decl, COND.decl]
  retVar := RET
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
    RET.assign_to (X.copied.add Y.copied),
    ret
  ]
}

def prog : Prog := [reborrowEitherInLoopDecl]

theorem reborrowEitherInLoopDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic reborrowEitherInLoopDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton reborrowEitherInLoopDecl_borrowChecks

#print axioms prog_adequacy

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem reborrowEitherInLoopDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic reborrowEitherInLoopDecl)
      (prog_hllc_raw.head (by decide)) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_singleton reborrowEitherInLoopDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

def example_multi_continue_loop : IO Unit := printExample "multi_continue_loop" prog prog_hllc

end LeanDev.LLBC.MultiContinueLoop
