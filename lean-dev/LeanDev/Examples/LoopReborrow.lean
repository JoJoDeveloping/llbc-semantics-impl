import LeanDev.Examples.Utils

namespace LeanDev.LLBC.LoopReborrow
open LeanDev.LLBC Ergonomics

/-!
## Example: Reborrow in a Loop
Corresponds to §5.2 p.25 in `2404.02680.pdf` (Sound Borrow-Checking 2024).

```rust
fn main() {
    let mut x = 0;
    let mut p = &mut x;
    loop {
        p = &mut (*p);
        *p = *p + 1;
        continue;
    }
}
```
-/

def X : TypedVar := Var.of "x" .int
def P : TypedVar := Var.of "p" (.refMut 0 .int)
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, P.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    P.assign_to (X.borrowed Mut),
    looping (seq [
      P.assign_to (P.deref.borrowed Mut),
      P.deref.assign_to (P.deref.copied.add (i 1)),
      continue_n 0
    ]),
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

/-- `main ()` diverges safely in its reborrowing loop without ever panicking or getting stuck. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures
  refine wp_letIn_loop_inv
    (Inv := fun v => ∃ (p x s : Int) (b₀ b₁ : HLLC.Val),
      v = .pair (.int p) (.pair (.int x) (.pair (.int s) (.pair b₀ b₁))))
    (ψ := fun _ => False)
    ⟨0, 0, 0, _, _, rfl⟩
    (fun v hv => ?_)
    nofun
  obtain ⟨p, x, s, b₀, b₁, rfl⟩ := hv
  wp_pures
  refine (pure_intro ⟨p + 1, x, p + 1, b₀, _, rfl⟩).trans fupd_intro

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_loop_reborrow : IO Unit := printExample "loop_reborrow" prog prog_hllc

end LeanDev.LLBC.LoopReborrow
