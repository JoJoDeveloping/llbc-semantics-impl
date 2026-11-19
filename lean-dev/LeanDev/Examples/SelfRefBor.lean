import LeanDev.Examples.Utils

namespace LeanDev.LLBC.ExampleSelfRefBor
open LeanDev.LLBC Ergonomics

/-!
## Example: Self-Referential Shared Borrow
Corresponds to `example_self_ref_bor` from `src/main.rs`.

```rust
fn main() {
    let mut y = (0, 0);
    let yr = &y;
    let mut x = ((1, 2), yr);
    x.1 = &x.0;
    let xr = &x;
    let x11r = &(*(*xr).1).0;
    print(*x11r);
}
```
-/

def Y : TypedVar := Var.of "y" (.pair .int .int)
def YR : TypedVar := Var.of "yr" (.ref 0 (.pair .int .int))
def X : TypedVar := Var.of "x" (.pair (.pair .int .int) (.ref 0 (.pair .int .int)))
def XR : TypedVar := Var.of "xr" (.ref 0 (.pair (.pair .int .int) (.ref 0 (.pair .int .int))))
def X11R : TypedVar := Var.of "x11r" (.ref 0 .int)
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, YR.decl, X.decl, XR.decl, X11R.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    Y.assign_to (p (i 0) (i 0)),
    YR.assign_to (Y.borrowed Shr),
    X.assign_to (p (p (i 1) (i 2)) YR.copied),
    (X.field Snd).assign_to ((X.field Fst).borrowed Shr),
    XR.assign_to (X.borrowed Shr),
    X11R.assign_to ((((XR.deref.field Snd).deref).field Fst).borrowed Shr),
    print X11R.deref,
    RET_V.assign_to u,
    ret
  ]
}

def prog : Prog := [mainDecl]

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

section WPSpecs
open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_self_ref_bor : IO Unit := printExample "example_self_ref_bor" prog prog_hllc

end LeanDev.LLBC.ExampleSelfRefBor
