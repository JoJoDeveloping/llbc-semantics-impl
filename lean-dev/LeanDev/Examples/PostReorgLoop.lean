import LeanDev.Examples.Utils

namespace LeanDev.LLBC.PostReorgLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Post-Statement Reorganization in a Loop (`SymEvalStmt.postReorg`)
Demonstrates post-statement reorganization at the end of a loop body before `SymEvalStmt.loopFixpoint`.

```rust
fn post_reorg_loop<'0>(r: &'0 mut int) {
    let mut tmp;
    loop {
        tmp = &mut (*r);
        *tmp = *tmp + 1;
        continue;
    }
}

fn main() {
    let mut x = 0;
    post_reorg_loop(&mut x);
}
```
-/

def R : TypedVar := Var.of "r" (.refMut 0 .int)
def TMP : TypedVar := Var.of "tmp" (.refMut 0 .int)
def RET_V : TypedVar := Var.of "ret" .unit

def postReorgLoopDecl : FunDecl := {
  name := "post_reorg_loop"
  regions := [0]
  params := [R.decl]
  locals := [TMP.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    looping (seq [
      TMP.assign_to (R.deref.borrowed Mut),
      TMP.deref.assign_to (TMP.deref.copied.add (i 1)),
      continue_n 0
    ]),
    RET_V.assign_to u,
    ret
  ]
}

def X_MAIN : TypedVar := Var.of "x" .int
def PX_MAIN : TypedVar := Var.of "px" (.refMut 0 .int)
def CALL_RET : TypedVar := Var.of "call_ret" .unit
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X_MAIN.decl, PX_MAIN.decl, CALL_RET.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    X_MAIN.assign_to (i 0),
    PX_MAIN.assign_to (X_MAIN.borrowed Mut),
    call CALL_RET "post_reorg_loop" [PX_MAIN.moved],
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [postReorgLoopDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem postReorgLoopDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic postReorgLoopDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair postReorgLoopDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

section WPSpecs
open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_post_reorg_loop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (n : Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "post_reorg_loop" [.int n]) {{ r, ⌜r = .panic ∧ False⌝ }} := by
  wp_call
  wp_pures
  refine wp_letIn_loop_inv
    (Inv := fun v => ∃ (r s : Int) (b₀ : HLLC.Val), v = .pair (.int r) (.pair (.int s) b₀))
    (ψ := fun _ => False)
    ⟨n, n, _, rfl⟩
    (fun v hv => ?_)
    nofun
  obtain ⟨r, s, b₀, rfl⟩ := hv
  wp_pures
  refine (pure_intro ⟨r + 1, r + 1, b₀, rfl⟩).trans fupd_intro

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_apply (wp_post_reorg_loop 0)
  exact hv.2.elim

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_post_reorg_loop : IO Unit := printExample "post_reorg_loop" prog prog_hllc

end LeanDev.LLBC.PostReorgLoop
