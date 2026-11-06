import LeanDev.Examples.Utils

namespace LeanDev.LLBC.PureValueLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Pure Value Loop
Demonstrates a `loop` over a plain `int` counter (with no `&mut` loop variable)
and unary negation (`minus`).

```rust
fn count_up(mut c: int) -> int {
    loop {
        c = c + 1;
        if c <= 3 {
            continue;
        } else {
            break;
        }
    }
    -c
}
```
-/

def C : TypedVar := Var.of "c" .int
def COND : TypedVar := Var.of "cond" .bool
def RET : TypedVar := Var.of "ret" .int

def countUpDecl : FunDecl := {
  name := "count_up"
  regions := []
  params := [C.decl]
  locals := [COND.decl]
  retVar := RET
  retTy := .int
  body := seq [
    looping (seq [
      C.assign_to (C.copied.add (i 1)),
      COND.assign_to (C.copied.le (i 3)),
      ifthen COND.copied (continue_n 0) (break_n 0)
    ]),
    RET.assign_to (minus C.copied),
    ret
  ]
}

def prog : Prog := [countUpDecl]

theorem countUpDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic countUpDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton countUpDecl_borrowChecks

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem countUpDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic countUpDecl)
      (prog_hllc_raw.head (by decide)) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_singleton countUpDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

def example_pure_value_loop : IO Unit := printExample "pure_value_loop" prog prog_hllc

end LeanDev.LLBC.PureValueLoop
