import LeanDev.Examples.Utils

namespace LeanDev.LLBC.SharedBorrows
open LeanDev.LLBC Ergonomics

/-!
## Example: Multiple Shared Borrows and Field Access
Corresponds to §3 p.9 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn main() {
    let x = (0, 1);
    let px1 = &x;
    let px2 = &x;
    let y = x.0;
    let z = &((*px1).0);
    print(y);
    print(*z);
}
```
-/

def X : TypedVar := Var.of "x" (.pair .int .int)
def PX1 : TypedVar := Var.of "px1" (.ref 0 (.pair .int .int))
def PX2 : TypedVar := Var.of "px2" (.ref 0 (.pair .int .int))
def Y : TypedVar := Var.of "y" .int
def Z : TypedVar := Var.of "z" (.ref 0 .int)
def RET : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX1.decl, PX2.decl, Y.decl, Z.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    X.assign_to (p (i 0) (i 1)),
    PX1.assign_to (X.borrowed Shr),
    PX2.assign_to (X.borrowed Shr),
    Y.assign_to (X.field Fst).copied,
    Z.assign_to ((PX1.deref.field Fst).borrowed Shr),
    print Y,
    print Z.deref,
    RET.assign_to u,
    ret
  ]
}

def prog : Prog := [mainDecl]

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton mainDecl_borrowChecks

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

def example_shared_borrows : IO Unit := printExample "shared_borrows" prog prog_hllc

end LeanDev.LLBC.SharedBorrows
