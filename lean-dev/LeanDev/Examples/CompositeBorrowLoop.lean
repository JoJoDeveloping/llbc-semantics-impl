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

fn main() {
    let mut a = 1;
    let mut b = 2;
    swap_in_loop(&mut a, &mut b);
    assert!(a == 10);
    assert!(b == 20);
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
def RET_V : TypedVar := Var.of "ret" .unit

def swapInLoopDecl : FunDecl := {
  name := "swap_in_loop"
  regions := [0]
  params := [X.decl, Y.decl]
  locals := [PAIR.decl, TMP0.decl, TMP1.decl, C.decl, COND.decl]
  retVar := RET_V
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
    RET_V.assign_to u,
    ret
  ]
}

def A_MAIN : TypedVar := Var.of "a" .int
def B_MAIN : TypedVar := Var.of "b" .int
def PA_MAIN : TypedVar := Var.of "pa" (.refMut 0 .int)
def PB_MAIN : TypedVar := Var.of "pb" (.refMut 0 .int)
def CALL_RET : TypedVar := Var.of "call_ret" .unit
def C1_MAIN : TypedVar := Var.of "c1" .bool
def C2_MAIN : TypedVar := Var.of "c2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [A_MAIN.decl, B_MAIN.decl, PA_MAIN.decl, PB_MAIN.decl, CALL_RET.decl, C1_MAIN.decl, C2_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    A_MAIN.assign_to (i 1),
    B_MAIN.assign_to (i 2),
    PA_MAIN.assign_to (A_MAIN.borrowed Mut),
    PB_MAIN.assign_to (B_MAIN.borrowed Mut),
    call CALL_RET "swap_in_loop" [PA_MAIN.moved, PB_MAIN.moved],
    C1_MAIN.assign_to (A_MAIN.copied.eq (i 10)),
    assert_ C1_MAIN.copied,
    C2_MAIN.assign_to (B_MAIN.copied.eq (i 20)),
    assert_ C2_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

set_option maxHeartbeats 2000000

def prog : Prog := [swapInLoopDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem swapInLoopDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic swapInLoopDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair swapInLoopDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

section WPSpecs
open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

set_option maxHeartbeats 0 in
theorem wp_swap_in_loop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "swap_in_loop" [.int x, .int y]) {{ r,
      ⌜∃ back : HLLC.Val, r = .val (.pair .unit back) ∧
        (⊢@{IProp GF} HLLC_WP[prog_hllc] (.app (.val back) .unit) {{ r',
          ⌜r' = .val (.pair (.int 10) (.int 20))⌝ }})⌝ }} := by
  wp_call; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures
  refine (pure_intro ⟨_, rfl, ?_⟩).trans fupd_intro
  wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_apply (wp_swap_in_loop 1 2)
  obtain ⟨back, hv, hback⟩ := hv
  cases hv
  wp_pures
  wp_apply hback
  wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_composite_borrow_loop : IO Unit := printExample "composite_borrow_loop" prog prog_hllc

end LeanDev.LLBC.CompositeBorrowLoop
