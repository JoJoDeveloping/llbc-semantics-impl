import LeanDev.Examples.Utils

namespace LeanDev.LLBC.CompositeBorrowLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Composite Value Containing Borrows in a Loop
Demonstrates borrow-checking a `loop` that mutates and reborrows a composite value
(`pair : (&'0 mut int, &'0 mut int)`) across loop iterations, swapping the two mutable borrows
(`pair = (&mut (*pair.1), &mut (*pair.0))`) on each iteration, and then writing through both
components of `pair` after the loop exits.

```rust
fn swap_in_loop<'0>(x: &'0 mut int, y: &'0 mut int) {
    let mut pair: (&'0 mut int, &'0 mut int) = (&mut (*x), &mut (*y));
    let mut c = 0;
    loop {
        if c == 2 {
            break;
        }
        pair = (&mut (*(pair.1)), &mut (*(pair.0)));
        c = c + 1;
        continue;
    }
    *(pair.0) = 10;
    *(pair.1) = 20;
}
```
-/

def X : TypedVar := Var.of "x" (.refMut 0 .int)
def Y : TypedVar := Var.of "y" (.refMut 0 .int)
def PAIR : TypedVar := Var.of "pair" (.pair (.refMut 0 .int) (.refMut 0 .int))
def TMP0 : TypedVar := Var.of "tmp0" (.refMut 0 .int)
def TMP1 : TypedVar := Var.of "tmp1" (.refMut 0 .int)
def C : TypedVar := Var.of "c" .int
def COND : TypedVar := Var.of "cond" .bool
def RET : TypedVar := Var.of "ret" .unit

def swapInLoopDecl : FunDecl := {
  name := "swap_in_loop"
  regions := [0]
  params := [X.decl, Y.decl]
  locals := [PAIR.decl, TMP0.decl, TMP1.decl, C.decl, COND.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    TMP0.assign_to (X.deref.borrowed Mut),
    TMP1.assign_to (Y.deref.borrowed Mut),
    PAIR.assign_to (p TMP0.moved TMP1.moved),
    C.assign_to (i 0),
    looping (seq [
      COND.assign_to (C.copied.eq (i 2)),
      ifthen COND.copied
        (break_n 0)
        (seq [
          TMP0.assign_to ((PAIR.field Snd).deref.borrowed Mut),
          TMP1.assign_to ((PAIR.field Fst).deref.borrowed Mut),
          PAIR.assign_to (p TMP0.moved TMP1.moved),
          C.assign_to (C.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    (PAIR.field Fst).deref.assign_to (i 10),
    (PAIR.field Snd).deref.assign_to (i 20),
    RET.assign_to u,
    ret
  ]
}

def prog : Prog := [swapInLoopDecl]

theorem swapInLoopDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic swapInLoopDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton swapInLoopDecl_borrowChecks

#print axioms prog_adequacy

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem swapInLoopDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic swapInLoopDecl)
      (prog_hllc_raw.head (by decide)) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_singleton swapInLoopDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

def example_composite_borrow_loop : IO Unit := printExample "composite_borrow_loop" prog prog_hllc

end LeanDev.LLBC.CompositeBorrowLoop
