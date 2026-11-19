import LeanDev.Examples.Utils

namespace LeanDev.LLBC.SharedBorrowLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Shared Reference Reborrowing in a Loop
Demonstrates borrow-checking a `loop` that repeatedly reborrows a shared reference (`p = &(*p)`)
and exits by returning a shared projection (`&(*p).0`).

```rust
fn walk_shared_pair<'0>(mut p: &'0 (int, int)) -> &'0 int {
    let mut c = 0;
    loop {
        if c == 1 {
            break;
        }
        p = &(*p);
        c = c + 1;
        continue;
    }
    &((*p).0)
}

fn main() {
    let pair = (42, 7);
    let r = walk_shared_pair(&pair);
    assert!(*r == 42);
}
```
-/

def P : TypedVar := Var.of "p" (.ref 0 (.pair .int .int))
def C : TypedVar := Var.of "c" .int
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" (.ref 0 .int)

def walkSharedPairDecl : FunDecl := {
  name := "walk_shared_pair"
  regions := [0]
  params := [P.decl]
  locals := [C.decl, COND.decl]
  retVar := RET_V
  retTy := .ref 0 .int
  body := seq [
    C.assign_to (i 0),
    looping (seq [
      COND.assign_to (C.copied.eq (i 1)),
      ifthen COND.copied
        (break_n 0)
        (seq [
          P.assign_to (P.deref.borrowed Shr),
          C.assign_to (C.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    RET_V.assign_to ((P.deref.field Fst).borrowed Shr),
    ret
  ]
}

def PAIR_MAIN : TypedVar := Var.of "pair" (.pair .int .int)
def PP_MAIN : TypedVar := Var.of "pp" (.ref 0 (.pair .int .int))
def R_MAIN : TypedVar := Var.of "r" (.ref 0 .int)
def COND_MAIN : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [PAIR_MAIN.decl, PP_MAIN.decl, R_MAIN.decl, COND_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    PAIR_MAIN.assign_to (p (i 42) (i 7)),
    PP_MAIN.assign_to (PAIR_MAIN.borrowed Shr),
    call R_MAIN "walk_shared_pair" [PP_MAIN.moved],
    COND_MAIN.assign_to (R_MAIN.deref.copied.eq (i 42)),
    assert_ COND_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [walkSharedPairDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem walkSharedPairDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic walkSharedPairDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair walkSharedPairDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

section WPSpecs
open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_walk_shared_pair {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "walk_shared_pair" [.val (.pair (.int x) (.int y))]) {{ r,
      ⌜r = .int x⌝ }} := by
  wp_call; wp_pures
  wp_loop; wp_pures
  wp_loop; wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures
  wp_apply (wp_walk_shared_pair 42 7)
  wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_shared_borrow_loop : IO Unit := printExample "shared_borrow_loop" prog prog_hllc

end LeanDev.LLBC.SharedBorrowLoop
