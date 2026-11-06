import LeanDev.Examples.Utils

namespace LeanDev.LLBC.SharedBorrowLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Shared Reference Reborrowing in a Loop
Demonstrates borrow-checking a `loop` that repeatedly reborrows a shared reference (`p = &(*p)`)
and exits by returning a shared projection (`&(*p).0`).
In each loop iteration:
- Overwriting `p` moves the previous `.borrowShr ℓ₀` into an anonymous variable `.unnamed u`,
  while `p` receives a fresh `.borrowShr ℓ₁` backed by a new `.loanShr ℓ₁` at `*p`.
- `postReorgForLoopBody` (`SymEvalStmt.postReorg`) ends the dead `.borrowShr ℓ₀` in `.unnamed u`
  (`Reorg.endSharedReservedBorrow`) and ends the newly orphaned `.loanShr ℓ₀` (`Reorg.endSharedLoan`).
- `synthesizeLoopInvariant?` and `checkStateRelWithJoin` relate the loop-entry state and the
  `continue` state to the loop invariant.

```rust
fn walk_shared_pair<'0>(mut p: &'0 (int, int)) -> &'0 int {
    let mut c = 0;
    loop {
        if c == 1 {
            break;
        }
        p = &(*p);
        c = c + 1;
        continue;
    }
    &((*p).0)
}
```
-/

def P : TypedVar := Var.of "p" (.ref 0 (.pair .int .int))
def C : TypedVar := Var.of "c" .int
def COND : TypedVar := Var.of "cond" .bool
def RET : TypedVar := Var.of "ret" (.ref 0 .int)

def walkSharedPairDecl : FunDecl := {
  name := "walk_shared_pair"
  regions := [0]
  params := [P.decl]
  locals := [C.decl, COND.decl]
  retVar := RET
  retTy := .ref 0 .int
  body := seq [
    C.assign_to (i 0),
    looping (seq [
      COND.assign_to (C.copied.eq (i 1)),
      ifthen COND.copied
        (break_n 0)
        (seq [
          P.assign_to (P.deref.borrowed Shr),
          C.assign_to (C.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    RET.assign_to ((P.deref.field Fst).borrowed Shr),
    ret
  ]
}

def prog : Prog := [walkSharedPairDecl]

theorem walkSharedPairDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic walkSharedPairDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton walkSharedPairDecl_borrowChecks

#print axioms prog_adequacy

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem walkSharedPairDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic walkSharedPairDecl)
      (prog_hllc_raw.head (by decide)) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_singleton walkSharedPairDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

def example_shared_borrow_loop : IO Unit := printExample "shared_borrow_loop" prog prog_hllc

end LeanDev.LLBC.SharedBorrowLoop
