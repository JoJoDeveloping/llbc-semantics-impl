import LeanDev.Examples.Utils

namespace LeanDev.LLBC.PreciseReborrowShr
open LeanDev.LLBC Ergonomics

/-!
## Example: Precise Shared Reborrow
Corresponds to §6 p.36–37 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn main() {
    let mut p = (0, 1);
    let pp = &p;
    let px = &((*pp).0);
    p.1 = 2;
    assert!(*px == 0);
    print(*px);
}
```
-/

def P : TypedVar := Var.of "p" (.pair .int .int)
def PP : TypedVar := Var.of "pp" (.ref 0 (.pair .int .int))
def PX : TypedVar := Var.of "px" (.ref 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [P.decl, PP.decl, PX.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    P.assign_to (p (i 0) (i 1)),
    PP.assign_to (P.borrowed Shr),
    PX.assign_to ((PP.deref.field Fst).borrowed Shr),
    (P.field Snd).assign_to (i 2),
    COND.assign_to (PX.deref.copied.eq (i 0)),
    assert_ COND.copied,
    print PX.deref,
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

def example_precise_reborrow_shr : IO Unit := printExample "precise_reborrow_shr" prog prog_hllc

end LeanDev.LLBC.PreciseReborrowShr
