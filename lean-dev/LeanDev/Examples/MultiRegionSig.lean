import LeanDev.Examples.Utils

namespace LeanDev.LLBC.MultiRegionSig
open LeanDev.LLBC Ergonomics

/-!
## Example: Multi-Region Signature
Demonstrates a non-hardcoded multi-region, multi-parameter function signature:
`fn add_from_shr<'0, '1>(x: &'0 mut int, y: &'1 int) -> &'1 int`.

```rust
fn add_from_shr<'0, '1>(x: &'0 mut int, y: &'1 int) -> &'1 int {
    *x = *x + *y;
    y
}

fn main() {
    let mut a = 10;
    let b = 5;
    let r = add_from_shr(&mut a, &b);
    assert!(*r == 5);
    assert!(a == 15);
}
```
-/

def X : TypedVar := Var.of "x" (.refMut 0 .int)
def Y : TypedVar := Var.of "y" (.ref 1 .int)
def RET_V : TypedVar := Var.of "ret" (.ref 1 .int)

def addFromShrDecl : FunDecl := {
  name := "add_from_shr"
  regions := [0, 1]
  params := [X.decl, Y.decl]
  locals := []
  retVar := RET_V
  retTy := .ref 1 .int
  body := seq [
    X.deref.assign_to (X.deref.copied.add Y.deref.copied),
    RET_V.assign_to Y.copied,
    ret
  ]
}

def A_MAIN : TypedVar := Var.of "a" .int
def B_MAIN : TypedVar := Var.of "b" .int
def PA_MAIN : TypedVar := Var.of "pa" (.refMut 0 .int)
def PB_MAIN : TypedVar := Var.of "pb" (.ref 1 .int)
def R_MAIN : TypedVar := Var.of "r" (.ref 1 .int)
def C1_MAIN : TypedVar := Var.of "c1" .bool
def C2_MAIN : TypedVar := Var.of "c2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0, 1]
  params := []
  locals := [A_MAIN.decl, B_MAIN.decl, PA_MAIN.decl, PB_MAIN.decl, R_MAIN.decl, C1_MAIN.decl, C2_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    A_MAIN.assign_to (i 10),
    B_MAIN.assign_to (i 5),
    PA_MAIN.assign_to (A_MAIN.borrowed Mut),
    PB_MAIN.assign_to (B_MAIN.borrowed Shr),
    call R_MAIN "add_from_shr" [PA_MAIN.moved, PB_MAIN.moved],
    C1_MAIN.assign_to (R_MAIN.deref.copied.eq (i 5)),
    assert_ C1_MAIN.copied,
    C2_MAIN.assign_to (A_MAIN.copied.eq (i 15)),
    assert_ C2_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [addFromShrDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem addFromShrDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic addFromShrDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair addFromShrDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

section WPSpecs
open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_add_from_shr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "add_from_shr" [.int x, .int y]) {{ r,
      ⌜∃ back₀ back₁ : HLLC.Val,
        r = .val (.pair (.int y) (.pair back₀ back₁)) ∧
        (⊢@{IProp GF} HLLC_WP[prog_hllc] (.app (.val back₀) .unit) {{ r', ⌜r' = .int (x + y)⌝ }}) ∧
        (⊢@{IProp GF} HLLC_WP[prog_hllc] (.app (.val back₁) .unit) {{ r', ⌜r' = .unit⌝ }})⌝ }} := by
  wp_call
  wp_pures
  refine (pure_intro ⟨_, _, rfl, ?_, ?_⟩).trans fupd_intro
  · wp_pures
  · wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_apply (wp_add_from_shr 10 5)
  obtain ⟨back₀, back₁, hv, hback₀, hback₁⟩ := hv
  cases hv
  wp_pures
  try (wp_apply hback₀; wp_pures)
  try (wp_apply hback₁; wp_pures)
  try (wp_apply hback₀; wp_pures)

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_multi_region_sig : IO Unit := printExample "multi_region_sig" prog prog_hllc

end LeanDev.LLBC.MultiRegionSig
