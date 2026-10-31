import LeanDev.Examples.Utils

namespace LeanDev.LLBC.GetFst
open LeanDev.LLBC Ergonomics

/-!
## Example: `get_fst` (Shared Reference Field Projection)

```rust
fn get_fst<'a>(x: &'a (i32, i32)) -> &'a i32 {
    &((*x).0)
}

fn main() {
    let y = (1, 2);
    let py = &y;
    let px = get_fst(move py);
    assert!(*px == 1);
    print(*px);
}
```
-/

def X : TypedVar := Var.of "x" (.ref 0 (.pair .int .int))
def RET_FST : TypedVar := Var.of "ret" (.ref 0 .int)

def getFstDecl : FunDecl := {
  name := "get_fst"
  regions := [0]
  params := [X.decl]
  locals := []
  retVar := RET_FST
  retTy := .ref 0 .int
  body := seq [
    RET_FST.assign_to ((X.deref.field Fst).borrowed Shr),
    ret
  ]
}

def Y : TypedVar := Var.of "y" (.pair .int .int)
def PY : TypedVar := Var.of "py" (.ref 0 (.pair .int .int))
def PX : TypedVar := Var.of "px" (.ref 0 .int)
def COND : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [Y.decl, PY.decl, PX.decl, COND.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    Y.assign_to (p (i 1) (i 2)),
    PY.assign_to (Y.borrowed Shr),
    call PX "get_fst" [PY.moved],
    COND.assign_to (PX.deref.copied.eq (i 1)),
    assert_ COND.copied,
    print PX.deref,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [getFstDecl, mainDecl]

-- FIXME: Once `hplain₀`/`hplain₁` on `StateRel.absDeconstructPair` in `Refinement.lean` are relaxed,
-- replace `by sorry` with `LLBCSharp.borrowChecks_of_checkBorrowChecksOneRefShr`.
theorem getFstDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic getFstDecl) := by
  sorry

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecksNoParams

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_pair getFstDecl_borrowChecks mainDecl_borrowChecks

def example_get_fst : IO Unit := printExample "get_fst" prog

end LeanDev.LLBC.GetFst
