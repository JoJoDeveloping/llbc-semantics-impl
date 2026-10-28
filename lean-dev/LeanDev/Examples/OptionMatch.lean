import LeanDev.Examples.Utils

namespace LeanDev.LLBC.OptionMatch
open LeanDev.LLBC Ergonomics

/-!
## Example: Option Match and Mutation
Corresponds to §4.1 p.19 in `2206.07185.pdf` (Aeneas ICFP 2022).

`Option<i32>` is encoded as `() + int` (`None = Left ()`, `Some(x) = Right x`).

```rust
fn f(po: &mut Option<i32>) {
    match *po {
        None => panic!(),
        Some(ref mut r) => { *r = 1; }
    }
}

fn main() {
    let mut opt = Some(0);
    f(&mut opt);
    match opt {
        None => panic!(),
        Some(v) => {
            assert!(v == 1);
            print(v);
        }
    }
}
```
-/

def OptionInt : Ty := .sum .unit .int

def PO : TypedVar := Var.of "po" (.refMut 0 OptionInt)
def R : TypedVar := Var.of "r" (.refMut 0 .int)
def RET_F : TypedVar := Var.of "ret" .unit

def fDecl : FunDecl := {
  name := "f"
  regions := [0]
  params := [PO.decl]
  locals := [R.decl]
  retVar := RET_F
  retTy := .unit
  body := matchon PO.deref
    panic
    (seq [
      R.assign_to ((PO.deref.field Right).borrowed Mut),
      R.deref.assign_to (i 1),
      RET_F.assign_to u,
      ret
    ])
}

def OPT : TypedVar := Var.of "opt" OptionInt
def POPT : TypedVar := Var.of "popt" (.refMut 0 OptionInt)
def CALL_RET : TypedVar := Var.of "call_ret" .unit
def COND : TypedVar := Var.of "cond" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [OPT.decl, POPT.decl, CALL_RET.decl, COND.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    OPT.assign_to (r (i 0) .unit),
    POPT.assign_to (OPT.borrowed Mut),
    call CALL_RET "f" [POPT.moved],
    matchon OPT
      panic
      (seq [
        COND.assign_to ((OPT.field Right).copied.eq (i 1)),
        assert_ COND.copied,
        print (OPT.field Right),
        RET_MAIN.assign_to u,
        ret
      ])
  ]
}

def prog : Prog := [fDecl, mainDecl]

theorem fDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) (LLBCSharp.compileFunDecl fDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecksOneRefMutUnit

theorem mainDecl_borrowChecks :
    LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) (LLBCSharp.compileFunDecl mainDecl) :=
  LLBCSharp.borrowChecks_of_checkBorrowChecksNoParams

theorem prog_adequacy : LLBCSharp.ProgAdequate prog :=
  LLBCSharp.progAdequate_pair fDecl_borrowChecks mainDecl_borrowChecks

#print axioms prog_adequacy

def example_option_match : IO Unit := printExample "option_match" prog

#eval example_option_match

end LeanDev.LLBC.OptionMatch
