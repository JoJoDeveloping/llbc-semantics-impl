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

end LeanDev.LLBC.EarlyReturnBranch
