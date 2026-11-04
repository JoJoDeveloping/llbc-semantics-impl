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
```
-/

def X : TypedVar := Var.of "x" (.refMut 0 .int)
def Y : TypedVar := Var.of "y" (.ref 1 .int)
def RET : TypedVar := Var.of "ret" (.ref 1 .int)

def addFromShrDecl : FunDecl := {
  name := "add_from_shr"
  regions := [0, 1]
  params := [X.decl, Y.decl]
  locals := []
  retVar := RET
  retTy := .ref 1 .int
  body := seq [
    X.deref.assign_to (X.deref.copied.add Y.deref.copied),
    RET.assign_to Y.copied,
    ret
  ]
}

def prog : Prog := [addFromShrDecl]

theorem addFromShrDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolic prog) (LLBCSharp.toSymbolic addFromShrDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecks

theorem prog_adequacy : ProgAdequate prog :=
  LLBCSharp.progAdequate_singleton addFromShrDecl_borrowChecks

end LeanDev.LLBC.MultiRegionSig
