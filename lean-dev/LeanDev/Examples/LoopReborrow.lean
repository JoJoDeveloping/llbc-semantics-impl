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

#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-- `main ()` diverges safely in its reborrowing loop without ever panicking or getting stuck. -/
theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_bind
  iapply (wp_loop_invariant (GF := GF) (MSpecs := MagicSpecs.empty) (M := ⊤)
    (fun _ => iprop(True)) _ _)
  · iintro !> %a _
    erw [wp_ret]
    imodintro
    inext
    ipureintro
    trivial
  · ipureintro
    trivial

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_loop_reborrow : IO Unit := printExample "loop_reborrow" prog

end LeanDev.LLBC.LoopReborrow
