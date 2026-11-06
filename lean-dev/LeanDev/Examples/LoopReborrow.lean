import LeanDev.Examples.Utils

namespace LeanDev.LLBC.LoopReborrow
open LeanDev.LLBC Ergonomics

/-!
## Example: Reborrow in a Loop
Corresponds to §5.2 p.25 in `2404.02680.pdf` (Sound Borrow-Checking 2024).

```rust
fn main() {
    let mut x = 0;
    let mut p = &mut x;
    loop {
        p = &mut (*p);
        *p = *p + 1;
        continue;
    }
}
```
-/

def X : TypedVar := Var.of "x" .int
def P : TypedVar := Var.of "p" (.refMut 0 .int)
def RET : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, P.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    P.assign_to (X.borrowed Mut),
    looping (seq [
      P.assign_to (P.deref.borrowed Mut),
      P.deref.assign_to (P.deref.copied.add (i 1)),
      continue_n 0
    ]),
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

def example_loop_reborrow : IO Unit := printExample "loop_reborrow" prog prog_hllc

end LeanDev.LLBC.LoopReborrow
