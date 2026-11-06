import LeanDev.Examples.Utils

namespace LeanDev.LLBC.Example1
open LeanDev.LLBC Ergonomics

/-!
## Example 1: Mutable Reborrow
Corresponds to `example1` from `src/main.rs`, §3.1 p.7 in `2404.02680.pdf`, and §3 p.10 in `2206.07185.pdf`.

```rust
fn main() {
    let mut x = 0;
    let mut px = &mut x;
    px = &mut (*px);
    *px = 42;
    print(x);
}
```
-/

def X : TypedVar := Var.of "x" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def RET : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    PX.assign_to (X.borrowed Mut),
    PX.assign_to (PX.deref.borrowed Mut),
    PX.deref.assign_to (i 42),
    print X,
    RET.assign_to u,
    ret
  ]
}

def prog : Prog := [mainDecl]

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton mainDecl_borrowChecks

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

def initPLState : PL.State :=
  ((PL.State.empty.allocVar X.name (List.replicate X.ty.sizeof .bot)).allocVar PX.name (List.replicate PX.ty.sizeof .bot)).allocVar RET.name (List.replicate RET.ty.sizeof .bot)

theorem main_wellTyped : WellTypedInput mainDecl mainDecl.initState :=
  WellTypedInput.initState rfl

theorem main_init_rel : PLLLBCRel initPLState mainDecl.initState := by
  refine ⟨mainDecl.initState_isLLBC, mainDecl.initState, mainDecl.initState_isHLPL, ?_, .refl _⟩
  have h₁ := (PL.allocVar_preserves_pl_hlpl_rel (x := X.name) (τ := X.ty) PL.PLHLPLRel.empty (by simp)).2
  have h₂ := (PL.allocVar_preserves_pl_hlpl_rel (x := PX.name) (τ := PX.ty) h₁ (by simp [X, PX, Var.of])).2
  have h₃ := (PL.allocVar_preserves_pl_hlpl_rel (x := RET.name) (τ := RET.ty) h₂ (by simp [X, PX, RET, Var.of])).2
  exact h₃

/-- Concrete `LLBC` execution of `mainDecl` from `mainDecl.initState` is safe. -/
theorem main_llbc_safe : LLBCSafe prog mainDecl.initState mainDecl.body :=
  ((prog_adequacy mainDecl List.mem_cons_self) LLBCSharp.simPreservationHyp_holds main_wellTyped).1

/-- Concrete `LLBC` and compiled `PL` executions of `mainDecl` are bisimilar. -/
theorem main_bisimilar : LLBCPLBisimilar prog mainDecl.initState initPLState mainDecl.body :=
  ((prog_adequacy mainDecl List.mem_cons_self) LLBCSharp.simPreservationHyp_holds main_wellTyped).2 main_init_rel

/-- Compiled `PL` execution of `mainDecl` from `initPLState` is safe (never gets stuck). -/
theorem main_pl_safe :
    PLSafe (PL.compileLLBCToPLProg prog) initPLState (PL.compileLLBCToPLStmt mainDecl.body) :=
  Safe.of_simulation main_bisimilar.1 main_llbc_safe

def example1 : IO Unit := printExample "example1" prog prog_hllc

end LeanDev.LLBC.Example1
