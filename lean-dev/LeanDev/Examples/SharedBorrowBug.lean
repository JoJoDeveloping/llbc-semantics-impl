import LeanDev.Examples.Utils

/-
The proofs in this file run the translator (`translateProgRaw?`, `translateFunDecl?`, ...) inside
the elaborator: `by decide`, the `by rfl` side conditions of the `..._of_translate...?` lemmas, and
`wp_call` all reduce it with `Meta.whnf`. With smart unfolding, `Meta.whnf` re-traverses the
(unevaluated, heavily shared) arguments of every structurally recursive checker function it
unfolds, without caching and without heartbeat checks (`Lean.Meta.smartUnfoldingReduce?`). On the
join of the two branches of `dup_shared_borrow` this traversal is exponential and the elaborator
allocates memory without bound. Plain unfolding reduces the same term in about 2s.
-/
set_option smartUnfolding false

namespace LeanDev.LLBC.SharedBorrowBug
open LeanDev.LLBC Ergonomics

/-!
## Example: `shared_borrow_bug` (Duplicate Shared Borrow Join & Collapse)
Corresponds to the 1-argument `freeze` example in `AI/SHARED_BORROW_BUG.md`.

```rust
fn freeze<'a>(x: &'a mut i32) -> &'a i32 {
    let px = &*x;
    px
}

fn dup_shared_borrow(b: bool) -> i32 {
    let mut x = 0;
    let y = 1;
    let ry = &y;
    let (s1, s2) = if b {
        (ry, ry)
    } else {
        let px = &mut x;
        let q = freeze(px);
        (q, q)
    };
    *s1 + *s2
}

fn main() {
    let res1 = dup_shared_borrow(true);
    let res2 = dup_shared_borrow(false);
    assert!(res1 == 2);
    assert!(res2 == 0);
    print(res1);
}
```
-/

def X_FREEZE : TypedVar := Var.of "x" (.refMut 0 .int)
def PX_FREEZE : TypedVar := Var.of "px" (.ref 0 .int)
def RET_FREEZE : TypedVar := Var.of "ret" (.ref 0 .int)

def freezeDecl : FunDecl := {
  name := "freeze"
  regions := [0]
  params := [X_FREEZE.decl]
  locals := [PX_FREEZE.decl]
  retVar := RET_FREEZE
  retTy := .ref 0 .int
  body := seq [
    PX_FREEZE.assign_to (X_FREEZE.deref.borrowed Shr),
    RET_FREEZE.assign_to PX_FREEZE.moved,
    ret
  ]
}

def B : TypedVar := Var.of "b" .bool
def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def RY : TypedVar := Var.of "ry" (.ref 0 .int)
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def Q : TypedVar := Var.of "q" (.ref 0 .int)
def S1 : TypedVar := Var.of "s1" (.ref 0 .int)
def S2 : TypedVar := Var.of "s2" (.ref 0 .int)
def RET_DUP : TypedVar := Var.of "ret" .int

def dupSharedBorrowDecl : FunDecl := {
  name := "dup_shared_borrow"
  regions := []
  params := [B.decl]
  locals := [X.decl, Y.decl, RY.decl, PX.decl, Q.decl, S1.decl, S2.decl]
  retVar := RET_DUP
  retTy := .int
  body := seq [
    X.assign_to (i 0),
    Y.assign_to (i 1),
    RY.assign_to (Y.borrowed Shr),
    ifthen B.copied
      (seq [
        S1.assign_to RY.copied,
        S2.assign_to RY.copied
      ])
      (seq [
        PX.assign_to (X.borrowed Mut),
        call Q "freeze" [PX.moved],
        S1.assign_to Q.copied,
        S2.assign_to Q.moved
      ]),
    RET_DUP.assign_to (S1.deref.copied.add S2.deref.copied),
    ret
  ]
}

def RES1 : TypedVar := Var.of "res1" .int
def RES2 : TypedVar := Var.of "res2" .int
def COND1 : TypedVar := Var.of "cond1" .bool
def COND2 : TypedVar := Var.of "cond2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := []
  params := []
  locals := [RES1.decl, RES2.decl, COND1.decl, COND2.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    call RES1 "dup_shared_borrow" [b true],
    call RES2 "dup_shared_borrow" [b false],
    COND1.assign_to (RES1.copied.eq (i 2)),
    assert_ COND1.copied,
    COND2.assign_to (RES2.copied.eq (i 0)),
    assert_ COND2.copied,
    print RES1,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [freezeDecl, dupSharedBorrowDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem freezeDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic freezeDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem dupSharedBorrowDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic dupSharedBorrowDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨2, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_triple freezeDecl_borrowChecksHLLC dupSharedBorrowDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

def prog_hllc : HLLC.Prog :=
  (LLBCSharp.translateProg? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem prog_well_typed : HLLC.ProgWellTyped prog_hllc :=
  LLBCSharp.progWellTyped_of_translateProg? (LLBCSharp.toSymbolic prog)

/-! ### Weakest-Precondition Specifications of the HLLC Model (`HLLC.Iris`) -/

section WPSpecs

open LeanDev.HLLC.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_freeze {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x : Int) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "freeze" [.int x]) {{ r,
      ⌜∃ back : HLLC.Val, r = .val (.pair (.int x) back) ∧
        (⊢@{IProp GF} HLLC_WP[prog_hllc] (.app (.val back) .unit) {{ r',
          ⌜r' = .val (.int x)⌝ }})⌝ }} := by
  wp_call
  wp_pures
  refine (pure_intro ⟨_, rfl, ?_⟩).trans fupd_intro
  wp_pures

theorem wp_dup_shared_borrow {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (b : Bool) :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "dup_shared_borrow" [.bool b]) {{ r,
      ⌜r = .val (.int (if b then 2 else 0))⌝ }} := by
  wp_call
  cases b
  · wp_pures
    wp_apply (wp_freeze 0)
    obtain ⟨back, hv, hback⟩ := hv
    cases hv
    wp_pures
    wp_apply hback
    wp_pures
  · wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} HLLC_WP[prog_hllc] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_apply (wp_dup_shared_borrow true)
  wp_pures
  wp_apply (wp_dup_shared_borrow false)
  wp_pures

/-- End-to-end Iris adequacy for `main` in compiled `PL`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_hllc_wp (fd := mainDecl) prog_borrowChecksHLLC (by simp [prog]) wp_main

end WPSpecs

def example_shared_borrow_bug : IO Unit := printExample "shared_borrow_bug" prog prog_hllc

end LeanDev.LLBC.SharedBorrowBug
