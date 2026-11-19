import LeanDev.Examples.Utils

namespace LeanDev.LLBC.PostReorg
open LeanDev.LLBC Ergonomics

/-!
## Example: Post-Statement Reorganization (`SymEvalStmt.postReorg`)
Demonstrates post-statement reorganization at the end of a branch before `SymEvalStmt.join`.

```rust
fn post_reorg_branch(b: bool) {
    let mut x = 10;
    let mut y = 20;
    let mut r;
    let mut tmp;
    if b {
        r = &mut x;
        tmp = &mut (*r);
        *tmp = *tmp + 1;
    } else {
        r = &mut y;
        *r = *r + 2;
    }
    *r = *r + 10;
}

fn main() {
    post_reorg_branch(true);
    post_reorg_branch(false);
}
```
-/

def B : TypedVar := Var.of "b" .bool
def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def R : TypedVar := Var.of "r" (.refMut 0 .int)
def TMP : TypedVar := Var.of "tmp" (.refMut 0 .int)
def RET_V : TypedVar := Var.of "ret" .unit

def postReorgBranchDecl : FunDecl := {
  name := "post_reorg_branch"
  regions := []
  params := [B.decl]
  locals := [X.decl, Y.decl, R.decl, TMP.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    X.assign_to (i 10),
    Y.assign_to (i 20),
    ifthen B.copied
      (seq [
        R.assign_to (X.borrowed Mut),
        TMP.assign_to (R.deref.borrowed Mut),
        TMP.deref.assign_to (TMP.deref.copied.add (i 1))
      ])
      (seq [
        R.assign_to (Y.borrowed Mut),
        R.deref.assign_to (R.deref.copied.add (i 2))
      ]),
    R.deref.assign_to (R.deref.copied.add (i 10)),
    RET_V.assign_to u,
    ret
  ]
}

def CALL_RET : TypedVar := Var.of "call_ret" .unit
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [CALL_RET.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    call CALL_RET "post_reorg_branch" [b true],
    call CALL_RET "post_reorg_branch" [b false],
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [postReorgBranchDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem postReorgBranchDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic postReorgBranchDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair postReorgBranchDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

section WPSpecs
open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_post_reorg_branch {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (flag : Bool) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "post_reorg_branch" [.bool flag]) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  cases flag <;> wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_apply (wp_post_reorg_branch true)
  wp_apply (wp_post_reorg_branch false)
  wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_post_reorg : IO Unit := printExample "post_reorg" prog prog_hllc

end LeanDev.LLBC.PostReorg
