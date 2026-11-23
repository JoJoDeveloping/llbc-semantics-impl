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

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_add_from_shr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (add_from_shr (x, y))
      (fun res => iprop(⌜res.1 = y⌝ ∗
        wpPure ⊤ (res.2.1 ()) (fun x' => iprop(⌜x' = x + y⌝)) ∗
        wpPure ⊤ (res.2.2 ()) (fun u' => iprop(⌜u' = ()⌝)))) := by
  dsimp only [add_from_shr]
  erw [wpPure_ret]
  imodintro
  isplitr
  · ipureintro; rfl
  · isplitr
    · wp_pures
    · wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = 5⌝ ∗
    wpPure ⊤ (res.2.1 ()) (fun x' => iprop(⌜x' = 10 + 5⌝)) ∗
    wpPure ⊤ (res.2.2 ()) (fun u' => iprop(⌜u' = ()⌝)))))
  · iintro %res ⟨%hr, Hback₀, Hback₁⟩
    rcases res with ⟨r_val, back₀, back₁⟩
    dsimp only at hr
    rw [hr]
    simp only [↓reduceIte]
    wp_bind
    change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (back₀ ()) (fun r : Int =>
      wpPure ⊤ (if r = 15 then (back₁ ()).bind fun _ => ITree.ret () else ITree.panic)
        (fun _ => iprop(True))))
    iapply wpWith_wand $$ [Hback₁] Hback₀
    iintro %x' %hx'
    rw [hx']
    simp only [show (10 + 5 : Int) = 15 from rfl, ↓reduceIte]
    wp_bind
    change _root_.Iris.ProofMode.Entails' _ (wpPure ⊤ (back₁ ()) (fun _ : Unit => ITREE_WP (ITree.ret ()) {{ r, iprop(True) }}))
    iapply wpWith_wand $$ [] Hback₁
    iintro %u' %hu'
    wp_pures
  · iapply (wp_add_from_shr 10 5)

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_multi_region_sig : IO Unit := printExample "multi_region_sig" prog

end LeanDev.LLBC.MultiRegionSig
