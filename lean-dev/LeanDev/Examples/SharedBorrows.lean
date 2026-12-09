import LeanDev.Examples.Utils

namespace LeanDev.LLBC.SharedBorrows
open LeanDev.LLBC Ergonomics

/-!
## Example: Multiple Shared Borrows and Field Access
Corresponds to §3 p.9 in `2206.07185.pdf` (Aeneas ICFP 2022).

```rust
fn main() {
    let x = (0, 1);
    let px1 = &x;
    let px2 = &x;
    let y = x.0;
    let z = &((*px1).0);
    assert!(y == 0);
    assert!(*z == 0);
    assert!((*px2).1 == 1);
    print(y);
    print(*z);
}
```
-/

def X : TypedVar := Var.of "x" (.pair .int .int)
def PX1 : TypedVar := Var.of "px1" (.ref 0 (.pair .int .int))
def PX2 : TypedVar := Var.of "px2" (.ref 0 (.pair .int .int))
def Y : TypedVar := Var.of "y" .int
def Z : TypedVar := Var.of "z" (.ref 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_V : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, PX1.decl, PX2.decl, Y.decl, Z.decl, COND.decl]
  retVar := RET_V
  retTy := .unit
  body := seq [
    X.assign_to (p (i 0) (i 1)),
    PX1.assign_to (X.borrowed Shr),
    PX2.assign_to (X.borrowed Shr),
    Y.assign_to (X.field Fst).copied,
    Z.assign_to ((PX1.deref.field Fst).borrowed Shr),
    COND.assign_to (Y.copied.eq (i 0)),
    assert_ COND.copied,
    COND.assign_to (Z.deref.copied.eq (i 0)),
    assert_ COND.copied,
    COND.assign_to ((PX2.deref.field Snd).copied.eq (i 1)),
    assert_ COND.copied,
    print Y,
    print Z.deref,
    RET_V.assign_to u,
    ret
  ]
}

def prog : Prog := [mainDecl]

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun {_} => wp_main)

end WPSpecs

def example_shared_borrows : IO Unit := printExample "shared_borrows" prog

end LeanDev.LLBC.SharedBorrows
