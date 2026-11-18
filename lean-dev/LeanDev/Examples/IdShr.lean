import LeanDev.Examples.Utils

namespace LeanDev.LLBC.IdShr
open LeanDev.LLBC Ergonomics

/-!
## Example: `id_shr` (Shared Reference Identity & Caller Field Reborrow)

```rust
fn id_shr<'a>(p: &'a (i32, i32)) -> &'a (i32, i32) {
    p
}

fn main() {
    let y = (1, 2);
    let py = &y;
    let x = id_shr(move py);
    let z = &((*x).0);
}
```
-/

def P : TypedVar := Var.of "p" (.ref 0 (.pair .int .int))
def RET_ID : TypedVar := Var.of "ret" (.ref 0 (.pair .int .int))

def idShrDecl : FunDecl := {
  name := "id_shr"
  regions := [0]
  params := [P.decl]
  locals := []
  retVar := RET_ID
  retTy := .ref 0 (.pair .int .int)
  body := seq [
    RET_ID.assign_to P.moved,
    ret
  ]
}

def Y : TypedVar := Var.of "y" (.pair .int .int)
def PY : TypedVar := Var.of "py" (.ref 0 (.pair .int .int))
def X : TypedVar := Var.of "x" (.ref 0 (.pair .int .int))
def Z : TypedVar := Var.of "z" (.ref 0 .int)
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, PY.decl, X.decl, Z.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    Y.assign_to (p (i 1) (i 2)),
    PY.assign_to (Y.borrowed Shr),
    call X "id_shr" [PY.moved],
    Z.assign_to ((X.deref.field Fst).borrowed Shr),
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [idShrDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem idShrDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic idShrDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair idShrDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

theorem prog_adequate_hllc : ProgAdequateHLLC prog prog_hllc :=
  progAdequateHLLC_of_borrowChecksHLLC prog_borrowChecksHLLC

theorem prog_adequacy : ProgAdequate prog :=
  progAdequate_of_borrowChecksHLLC prog_borrowChecksHLLC

section WPSpecs
open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_id_shr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "id_shr" [.val (.pair (.int x) (.int y))]) {{ r,
      ⌜r = .val (.pair (.int x) (.int y))⌝ }} := by
  wp_call
  wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures
  wp_apply (wp_id_shr 1 2)
  wp_pures

theorem main_never_panics :
    PLSafeCall prog mainDecl (fun r => r = .unit) :=
  pl_not_panic_of_hllc_wp prog_adequate_hllc (by simp [prog]) wp_main

end WPSpecs

def example_id_shr : IO Unit := printExample "id_shr" prog prog_hllc

end LeanDev.LLBC.IdShr
