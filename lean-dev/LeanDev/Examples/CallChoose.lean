import LeanDev.Examples.Utils

namespace LeanDev.LLBC.CallChoose
open LeanDev.LLBC Ergonomics

/-!
## Example: `call_choose`
Corresponds to §4.3.1 p.24 in `2206.07185.pdf`.

```rust
fn call_choose(p: (i32, i32)) -> i32 {
    let px = &mut p.0;
    let py = &mut p.1;
    let pz = choose(true, px, py);
    *pz = *pz + 1;
    p.0
}

fn main() {
    let p = (0, 0);
    let res = call_choose(p);
    assert!(res == 1);
    print(res);
}
```
-/

def B : TypedVar := Var.of "b" .bool
def X_CHOOSE : TypedVar := Var.of "x" (.refMut 0 .int)
def Y_CHOOSE : TypedVar := Var.of "y" (.refMut 0 .int)
def RET_CHOOSE : TypedVar := Var.of "ret" (.refMut 0 .int)

def chooseDecl : FunDecl := {
  name := "choose"
  regions := [0]
  params := [B.decl, X_CHOOSE.decl, Y_CHOOSE.decl]
  locals := []
  retVar := RET_CHOOSE
  retTy := .refMut 0 .int
  body := ifthen B.copied
    (seq [RET_CHOOSE.assign_to X_CHOOSE.moved, ret])
    (seq [RET_CHOOSE.assign_to Y_CHOOSE.moved, ret])
}

def P_CC : TypedVar := Var.of "p" (.pair .int .int)
def PX_CC : TypedVar := Var.of "px" (.refMut 0 .int)
def PY_CC : TypedVar := Var.of "py" (.refMut 0 .int)
def PZ_CC : TypedVar := Var.of "pz" (.refMut 0 .int)
def RET_CC : TypedVar := Var.of "ret" .int

def callChooseDecl : FunDecl := {
  name := "call_choose"
  regions := [0]
  params := [P_CC.decl]
  locals := [PX_CC.decl, PY_CC.decl, PZ_CC.decl]
  retVar := RET_CC
  retTy := .int
  body := seq [
    PX_CC.assign_to ((P_CC.field Fst).borrowed Mut),
    PY_CC.assign_to ((P_CC.field Snd).borrowed Mut),
    call PZ_CC "choose" [b true, PX_CC.moved, PY_CC.moved],
    PZ_CC.deref.assign_to (PZ_CC.deref.copied.add (i 1)),
    RET_CC.assign_to (P_CC.field Fst).moved,
    ret
  ]
}

def P_MAIN : TypedVar := Var.of "p" (.pair .int .int)
def RES : TypedVar := Var.of "res" .int
def COND : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [P_MAIN.decl, RES.decl, COND.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    P_MAIN.assign_to (p (i 0) (i 0)),
    call RES "call_choose" [P_MAIN.moved],
    COND.assign_to (RES.copied.eq (i 1)),
    assert_ COND.copied,
    print RES,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [chooseDecl, callChooseDecl, mainDecl]

theorem chooseDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic chooseDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem callChooseDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic callChooseDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_triple chooseDecl_borrowChecks callChooseDecl_borrowChecks mainDecl_borrowChecks

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem chooseDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic chooseDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem callChooseDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic callChooseDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨2, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_triple chooseDecl_borrowChecksHLLC callChooseDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

/-
theorem prog_adequate_hllc : ProgAdequateHLLC prog prog_hllc :=
  progAdequateHLLC_of_borrowChecksHLLC prog_borrowChecksHLLC
-/

theorem main_hllc_eval :
    HLLC.eval prog_hllc_raw 100 100 (.call "main" []) = some (HLLC.Result.val HLLC.Val.unit) := by
  rfl

/-
theorem main_never_panics :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n mainDecl.initPLState
      (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl) :=
  pl_not_panic_of_hllc_eval_val prog_adequate_hllc (by simp [prog]) main_hllc_eval
-/

def example_call_choose : IO Unit := printExample "call_choose" prog prog_hllc

end LeanDev.LLBC.CallChoose
