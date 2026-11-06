import LeanDev.Examples.Utils

namespace LeanDev.LLBC.PostReorgLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Post-Statement Reorganization in a Loop (`SymEvalStmt.postReorg`)
Demonstrates post-statement reorganization at the end of a loop body before `SymEvalStmt.loopFixpoint`:
Inside the `loop`, the body creates a nested reborrow `tmp = &mut (*r); *tmp = *tmp + 1` right
before `continue` (with no further statement inside the loop body).
Without `SymEvalStmt.postReorg`, `r` still contains the inner loan `.loanMut ℓ_tmp` at `continue`
and cannot refine the loop invariant `Ω_inv` (since ending a mutable borrow is a `Reorg` rule,
not a `StateRel` rule).
With `SymEvalStmt.postReorg`, `postReorgForLoopBody` ends `tmp` after the loop body finishes so `r`
is restored and refines `Ω_inv` at `SymEvalStmt.loopFixpoint`.

```rust
fn post_reorg_loop<'0>(r: &'0 mut int) {
    let mut tmp;
    loop {
        tmp = &mut (*r);
        *tmp = *tmp + 1;
        continue;
    }
}
```
-/

def R : TypedVar := Var.of "r" (.refMut 0 .int)
def TMP : TypedVar := Var.of "tmp" (.refMut 0 .int)
def RET : TypedVar := Var.of "ret" .unit

def postReorgLoopDecl : FunDecl := {
  name := "post_reorg_loop"
  regions := [0]
  params := [R.decl]
  locals := [TMP.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    looping (seq [
      TMP.assign_to (R.deref.borrowed Mut),
      TMP.deref.assign_to (TMP.deref.copied.add (i 1)),
      continue_n 0
    ]),
    RET.assign_to u,
    ret
  ]
}

def prog : Prog := [postReorgLoopDecl]

theorem postReorgLoopDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic postReorgLoopDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton postReorgLoopDecl_borrowChecks

#print axioms prog_adequacy

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem postReorgLoopDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic postReorgLoopDecl)
      (prog_hllc_raw.head (by decide)) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_singleton postReorgLoopDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

def example_post_reorg_loop : IO Unit := printExample "post_reorg_loop" prog prog_hllc

end LeanDev.LLBC.PostReorgLoop
