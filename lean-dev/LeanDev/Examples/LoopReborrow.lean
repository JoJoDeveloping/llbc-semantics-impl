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
def RET : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [X.decl, P.decl]
  retVar := RET
  retTy := .unit
  body := seq [
    X.assign_to (i 0),
    P.assign_to (X.borrowed Mut),
    looping (seq [
      P.assign_to (P.deref.borrowed Mut),
      P.deref.assign_to (P.deref.copied.add (i 1)),
      continue_n 0
    ]),
    RET.assign_to u,
    ret
  ]
}

def prog : Prog := [mainDecl]

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) (LLBCSharp.compileFunDecl mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecksNoParams

theorem prog_adequacy : LLBCSharp.ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton mainDecl_borrowChecks

#print axioms prog_adequacy

def example_loop_reborrow : IO Unit := printExample "loop_reborrow" prog

#eval example_loop_reborrow

end LeanDev.LLBC.LoopReborrow
