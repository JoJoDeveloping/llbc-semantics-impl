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

theorem prog_adequate_hllc : ProgAdequateHLLC prog prog_hllc :=
  progAdequateHLLC_of_borrowChecksHLLC prog_borrowChecksHLLC

theorem prog_adequacy : ProgAdequate prog :=
  progAdequate_of_borrowChecksHLLC prog_borrowChecksHLLC

/-! ### Weakest-Precondition Specifications of the HLLC Model (`HLLC.Iris`) -/

section WPSpecs

open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

/-- `prog_hllc_raw` is HLLC-adequate for `prog` (raw, unsimplified translation). -/
theorem prog_adequate_hllc_raw : ProgAdequateHLLC prog prog_hllc_raw :=
  progAdequateHLLC_of_borrowChecksHLLC_raw prog_borrowChecksHLLC

/-- **Spec of `choose`**: `choose b x y` returns `(if b then x else y, back)`, where the backward
    function applied to the final value `z` of the chosen borrow returns the updated pair of
    borrowed values `(if b then z else x, if b then y else z)`. -/
theorem wp_choose {PROP : Type} [BI PROP] (b : Bool) (x y : Int) :
    ⊢@{PROP} HLLC_WP[prog_hllc_raw] (.call "choose" [.bool b, .int x, .int y]) {{ r,
      ⌜∃ back : HLLC.Val, r = .val (.pair (.int (if b then x else y)) back) ∧
        ∀ z : Int, (⊢@{PROP} HLLC_WP[prog_hllc_raw] (.app (.val back) (.int z)) {{ r',
          ⌜r' = .val (.pair (.int (if b then z else x)) (.int (if b then y else z)))⌝ }})⌝ }} := by
  wp_call
  wp_pures
  cases b
  · wp_pures
    refine ⟨_, rfl, fun z => ?_⟩
    wp_pures
  · wp_pures
    refine ⟨_, rfl, fun z => ?_⟩
    wp_pures

/-- **Spec of `call_choose`**: `call_choose (x, y)` chooses the first component, increments it
    through the returned borrow, and returns the updated first component `x + 1`
    (proved compositionally from `wp_choose` and its backward closure). -/
theorem wp_call_choose {PROP : Type} [BI PROP] [BIAffine PROP] (x y : Int) :
    ⊢@{PROP} HLLC_WP[prog_hllc_raw] (.call "call_choose" [.val (.pair (.int x) (.int y))])
      {{ r, ⌜r = .int (x + 1)⌝ }} := by
  wp_call
  wp_pures
  wp_apply (wp_choose true x y)
  obtain ⟨back, hv, hback⟩ := hv
  cases hv
  wp_pures
  wp_apply (hback (x + 1))
  wp_pures

/-- **Spec of `main`**: `main ()` returns `()` (the `assert!(res == 1)` passes), proved
    compositionally from `wp_call_choose`. -/
theorem wp_main :
    ⊢@{IProp EmptyGF} HLLC_WP[prog_hllc_raw] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures
  wp_apply (wp_call_choose 0 0)
  wp_pures

/-- **Litmus test**: absence of panics in compiled `PL` execution of `mainDecl`, derived from the
    weakest-precondition specification `wp_main` of the HLLC model via `HLLC.Iris.wp_adequacy` and
    the end-to-end simulation (no executable evaluator, no HLLC determinism). -/
theorem main_never_panics :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n mainDecl.initPLState
      (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl) :=
  pl_not_panic_of_hllc_wp prog_adequate_hllc_raw (by simp [prog]) wp_main

end WPSpecs

def example_call_choose : IO Unit := printExample "call_choose" prog prog_hllc

end LeanDev.LLBC.CallChoose
