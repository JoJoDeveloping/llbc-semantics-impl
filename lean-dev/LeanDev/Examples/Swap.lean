import LeanDev.Examples.Utils

namespace LeanDev.LLBC.Swap
open LeanDev.LLBC Ergonomics

/-!
## Example: Multiple Lifetime Regions (`swap`)
Corresponds to §4.1 p.21–22 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn swap<'a, 'b>(z: (&'a mut i32, &'b mut i32)) -> (&'b mut i32, &'a mut i32) {
    (z.1, z.0)
}

fn main() {
    let mut x = 0;
    let mut y = 1;
    let px = &mut x;
    let py = &mut y;
    let z = (px, py);
    let r = swap(z);
    *r.0 = 2;
    *r.1 = 3;
    assert!(y == 2);
    assert!(x == 3);
    print(x);
    print(y);
}
```
-/

def PairRefMut01 : Ty := .pair (.refMut 0 .int) (.refMut 1 .int)
def PairRefMut10 : Ty := .pair (.refMut 1 .int) (.refMut 0 .int)

def Z_SWAP : TypedVar := Var.of "z" PairRefMut01
def RET_SWAP : TypedVar := Var.of "ret" PairRefMut10

def swapDecl : FunDecl := {
  name := "swap"
  regions := [0, 1]
  params := [Z_SWAP.decl]
  locals := []
  retVar := RET_SWAP
  retTy := PairRefMut10
  body := seq [
    RET_SWAP.assign_to (p (Z_SWAP.field Snd).moved (Z_SWAP.field Fst).moved),
    ret
  ]
}

def X : TypedVar := Var.of "x" .int
def Y : TypedVar := Var.of "y" .int
def PX : TypedVar := Var.of "px" (.refMut 0 .int)
def PY : TypedVar := Var.of "py" (.refMut 1 .int)
def Z_MAIN : TypedVar := Var.of "z" PairRefMut01
def R_MAIN : TypedVar := Var.of "r" PairRefMut10
def C1 : TypedVar := Var.of "c1" .bool
def C2 : TypedVar := Var.of "c2" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0, 1]
  params := []
  locals := [X.decl, Y.decl, PX.decl, PY.decl, Z_MAIN.decl, R_MAIN.decl, C1.decl, C2.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    Y.assign_to (i 1),
    PX.assign_to (X.borrowed Mut),
    PY.assign_to (Y.borrowed Mut),
    Z_MAIN.assign_to (p PX.moved PY.moved),
    call R_MAIN "swap" [Z_MAIN.moved],
    (R_MAIN.field Fst).deref.assign_to (i 2),
    (R_MAIN.field Snd).deref.assign_to (i 3),
    C1.assign_to (Y.copied.eq (i 2)),
    assert_ C1.copied,
    C2.assign_to (X.copied.eq (i 3)),
    assert_ C2.copied,
    print X,
    print Y,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [swapDecl, mainDecl]

def prog_hllc_raw : HLLC.Prog :=
  (LLBCSharp.translateProgRaw? (LLBCSharp.toSymbolic prog)).get (by decide)

theorem swapDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic swapDecl)
      (prog_hllc_raw.get ⟨0, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem mainDecl_borrowChecksHLLC :
    LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw (LLBCSharp.toSymbolic mainDecl)
      (prog_hllc_raw.get ⟨1, by decide⟩) :=
  LLBCSharp.borrowChecksHLLC_of_translateFunDecl?

theorem prog_borrowChecksHLLC :
    ∀ fd ∈ LLBCSharp.toSymbolic prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic prog) prog_hllc_raw fd fd_hllc :=
  LLBCSharp.borrowChecksProgHLLC_pair swapDecl_borrowChecksHLLC mainDecl_borrowChecksHLLC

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

/-- **Spec of `swap`**: `swap (x, y)` returns the swapped pair `(y, x)` together with the two
    backward closures `back₀`, `back₁` of the two reborrows, both of which are the identity on the
    final values written through the returned borrows. -/
theorem wp_swap {PROP : Type} [BI PROP] (x y : Int) :
    ⊢@{PROP} HLLC_WP[prog_hllc_raw] (.call "swap" [.val (.pair (.int x) (.int y))]) {{ r,
      ⌜∃ back₀ back₁ : HLLC.Val,
        r = .val (.pair (.pair (.int y) (.int x)) (.pair back₀ back₁)) ∧
        (∀ z : Int, ⊢@{PROP} HLLC_WP[prog_hllc_raw] (.app (.val back₀) (.int z)) {{ r', ⌜r' = .int z⌝ }}) ∧
        (∀ z : Int, ⊢@{PROP} HLLC_WP[prog_hllc_raw] (.app (.val back₁) (.int z)) {{ r', ⌜r' = .int z⌝ }})⌝ }} := by
  wp_call
  wp_pures
  refine ⟨_, _, rfl, fun z => ?_, fun z => ?_⟩
  · wp_pures
  · wp_pures

/-- **Spec of `main`**: `main ()` returns `()` (both `assert!`s pass), proved compositionally
    from `wp_swap` and both backward closures. -/
theorem wp_main :
    ⊢@{IProp EmptyGF} HLLC_WP[prog_hllc_raw] (.call "main" []) {{ r, ⌜r = .unit⌝ }} := by
  wp_call
  wp_pures
  wp_apply (wp_swap 0 1)
  obtain ⟨back₀, back₁, hv, hback₀, hback₁⟩ := hv
  cases hv
  wp_pures
  wp_apply (hback₁ 2)
  wp_pures
  wp_apply (hback₀ 3)
  wp_pures

/-- **Litmus test**: absence of panics in compiled `PL` execution of `mainDecl`, derived from the
    weakest-precondition specification `wp_main` of the HLLC model via `HLLC.Iris.wp_adequacy` and
    the end-to-end simulation (no executable evaluator, no HLLC determinism). -/
theorem main_never_panics :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n mainDecl.initPLState
      (PL.compileLLBCToPLStmt mainDecl.body) (.done .panic Ω'_pl) :=
  pl_not_panic_of_hllc_wp prog_adequate_hllc_raw (by simp [prog]) wp_main

end WPSpecs

def example_swap : IO Unit := printExample "swap" prog prog_hllc

end LeanDev.LLBC.Swap
