import LeanDev.Examples.Utils

namespace LeanDev.LLBC.IdShr
open LeanDev.LLBC Ergonomics

/-!
## Example: `id_shr` (Shared Reference Identity & Caller Field Reborrow)

```rust
fn id_shr<'a>(p: &'a (i32, i32)) -> &'a (i32, i32) {
    p
}

fn main() {
    let y = (1, 2);
    let py = &y;
    let x = id_shr(move py);
    let z = &((*x).0);
}
```
-/

def P : TypedVar := Var.of "p" (.ref 0 (.pair .int .int))
def RET_ID : TypedVar := Var.of "ret" (.ref 0 (.pair .int .int))

def idShrDecl : FunDecl := {
  name := "id_shr"
  regions := [0]
  params := [P.decl]
  locals := []
  retVar := RET_ID
  retTy := .ref 0 (.pair .int .int)
  body := seq [
    RET_ID.assign_to P.moved,
    ret
  ]
}

def Y : TypedVar := Var.of "y" (.pair .int .int)
def PY : TypedVar := Var.of "py" (.ref 0 (.pair .int .int))
def X : TypedVar := Var.of "x" (.ref 0 (.pair .int .int))
def Z : TypedVar := Var.of "z" (.ref 0 .int)
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, PY.decl, X.decl, Z.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    Y.assign_to (p (i 1) (i 2)),
    PY.assign_to (Y.borrowed Shr),
    call X "id_shr" [PY.moved],
    Z.assign_to ((X.deref.field Fst).borrowed Shr),
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [idShrDecl, mainDecl]

theorem idShrDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic idShrDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_pair idShrDecl_borrowChecks mainDecl_borrowChecks

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem idShrDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic idShrDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair idShrDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

def example_id_shr : IO Unit := printExample "id_shr" prog prog_hllc

end LeanDev.LLBC.IdShr
