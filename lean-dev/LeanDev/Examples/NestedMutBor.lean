import LeanDev.Examples.Utils

namespace LeanDev.LLBC.NestedMutBor
open LeanDev.LLBC Ergonomics

/-!
## Example: Nested Mutable Borrows
Corresponds to §3 p.8–9 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn main() {
    let mut x = 0;
    let mut px = &mut x;
    let ppx = &mut px;
    **ppx = 1;
    assert!(x == 1);
    print(x);
}
```
-/

def X : TypedVar := Var.of "x" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def PPX : TypedVar := Var.of "ppx" (.refMut 0 (.refMut 0 .int))
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX.decl, PPX.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    PX.assign_to (X.borrowed Mut),
    PPX.assign_to (PX.borrowed Mut),
    PPX.deref.deref.assign_to (i 1),
    COND.assign_to (X.copied.eq (i 1)),
    assert_ COND.copied,
    print X,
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

/-- **Spec of `main`**: `main ()` returns `()`. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures

/-- End-to-end Iris adequacy for `main` in compiled `PL`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_nested_mut_bor : IO Unit := printExample "nested_mut_bor" prog prog_hllc

end LeanDev.LLBC.NestedMutBor
