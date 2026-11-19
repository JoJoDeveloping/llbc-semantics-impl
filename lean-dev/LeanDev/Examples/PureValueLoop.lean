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

fn main() {
    let res = count_up(0);
    assert!(res == -4);
}
```
-/

def C : TypedVar := Var.of "c" .int
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .int

def countUpDecl : FunDecl := {
  name := "count_up"
  regions := []
  params := [C.decl]
  locals := [COND.decl]
  retVar := RET_V
  retTy := .int
  body := seq [
    looping (seq [
      C.assign_to (C.copied.add (i 1)),
      COND.assign_to (C.copied.le (i 3)),
      ifthen COND.copied (continue_n 0) (break_n 0)
    ]),
    RET_V.assign_to (minus C.copied),
    ret
  ]
}

def RES_MAIN : TypedVar := Var.of "res" .int
def COND_MAIN : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [RES_MAIN.decl, COND_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    call RES_MAIN "count_up" [i 0],
    COND_MAIN.assign_to (RES_MAIN.copied.eq (i (-4))),
    assert_ COND_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [countUpDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem countUpDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic countUpDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair countUpDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

section WPSpecs
open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_count_up_zero {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "count_up" [.int 0]) {{ r, ⌜r = .int (-4)⌝ }} := by
  wp_call; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_apply wp_count_up_zero
  wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_pure_value_loop : IO Unit := printExample "pure_value_loop" prog prog_hllc

end LeanDev.LLBC.PureValueLoop
