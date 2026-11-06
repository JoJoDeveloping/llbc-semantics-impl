import LeanDev.Examples.Utils

namespace LeanDev.LLBC.PostReorg
open LeanDev.LLBC Ergonomics

/-!
## Example: Post-Statement Reorganization (`SymEvalStmt.postReorg`)
Demonstrates post-statement reorganization at the end of a branch before `SymEvalStmt.join`:
In the `if` statement, the `then` branch ends immediately after mutating a nested reborrow
`tmp = &mut (*r); *tmp = *tmp + 1` (with no further statement inside the branch).
Without `SymEvalStmt.postReorg`, `r` still contains the inner loan `.loanMut ℓ_tmp` at the end
of the `then` branch and cannot be joined with the `else` branch via `JoinVal.mutBorrows`.
With `SymEvalStmt.postReorg`, `postReorgForJoin` ends `tmp` after the branch finishes so `r` has
no inner loan and is eagerly joined with the `else` branch before `*r = *r + 10`.

```rust
fn post_reorg_branch(b: bool) {
    let mut x = 10;
    let mut y = 20;
    let mut r;
    let mut tmp;
    if b {
        r = &mut x;
        tmp = &mut (*r);
        *tmp = *tmp + 1;
    } else {
        r = &mut y;
        *r = *r + 2;
    }
    *r = *r + 10;
}
```
-/

def B : TypedVar := Var.of "b" .bool
def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def R : TypedVar := Var.of "r" (.refMut 0 .int)
def TMP : TypedVar := Var.of "tmp" (.refMut 0 .int)
def RET : TypedVar := Var.of "ret" .unit

def postReorgBranchDecl : FunDecl := {
  name := "post_reorg_branch"
  regions := []
  params := [B.decl]
  locals := [X.decl, Y.decl, R.decl, TMP.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    X.assign_to (i 10),
    Y.assign_to (i 20),
    ifthen B.copied
      (seq [
        R.assign_to (X.borrowed Mut),
        TMP.assign_to (R.deref.borrowed Mut),
        TMP.deref.assign_to (TMP.deref.copied.add (i 1))
      ])
      (seq [
        R.assign_to (Y.borrowed Mut),
        R.deref.assign_to (R.deref.copied.add (i 2))
      ]),
    R.deref.assign_to (R.deref.copied.add (i 10)),
    RET.assign_to u,
    ret
  ]
}

def prog : Prog := [postReorgBranchDecl]

theorem postReorgBranchDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic postReorgBranchDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton postReorgBranchDecl_borrowChecks

#print axioms prog_adequacy

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem postReorgBranchDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic postReorgBranchDecl)
      (prog_hllc_raw.head (by decide)) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_singleton postReorgBranchDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

def example_post_reorg : IO Unit := printExample "post_reorg" prog prog_hllc

end LeanDev.LLBC.PostReorg
