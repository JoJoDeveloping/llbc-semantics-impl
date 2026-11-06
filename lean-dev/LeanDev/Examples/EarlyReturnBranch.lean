import LeanDev.Examples.Utils

namespace LeanDev.LLBC.EarlyReturnBranch
open LeanDev.LLBC Ergonomics

/-!
## Example: Early Return in a Branch
Demonstrates an early `return` inside one branch of an `if` while the other branch continues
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
```
-/

def P : TypedVar := Var.of "p" (.refMut 0 .int)
def C : TypedVar := Var.of "c" .bool
def TMP : TypedVar := Var.of "tmp" .int
def RET : TypedVar := Var.of "ret" .unit

def clampNonnegDecl : FunDecl := {
  name := "clamp_nonneg"
  regions := [0]
  params := [P.decl]
  locals := [C.decl, TMP.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    C.assign_to (P.deref.copied.le (i 0)),
    ifthen C.copied
      (seq [
        P.deref.assign_to (i 0),
        RET.assign_to u,
        ret
      ])
      skip,
    TMP.assign_to (minus P.deref.copied),
    P.deref.assign_to (P.deref.copied.sub TMP.copied),
    RET.assign_to u,
    ret
  ]
}

def prog : Prog := [clampNonnegDecl]

theorem clampNonnegDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic clampNonnegDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton clampNonnegDecl_borrowChecks

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem clampNonnegDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic clampNonnegDecl)
      (prog_hllc_raw.head (by decide)) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_singleton clampNonnegDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

def example_early_return_branch : IO Unit := printExample "early_return_branch" prog prog_hllc

end LeanDev.LLBC.EarlyReturnBranch
