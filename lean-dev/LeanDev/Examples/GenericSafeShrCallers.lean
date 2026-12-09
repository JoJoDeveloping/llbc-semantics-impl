import LeanDev.Examples.GenericSafeExterns
import LeanDev.Elab.TranslateITreeDag

/-!
# Concrete `&'2 Int` Safe Callee Signatures & Callers (`Examples/GenericSafeShrCallers.lean`)

Provides the 3 concrete `&'2 Int` callee `SafeFunDecl`s instantiated via
`substGFunDecl (θ_shrInt 2)` (`swap`, `choose`, `f_mut2`), and the 3 concrete caller
`LLBC.FunDecl`s along with their computable `FnSem` definitions, signature well-formedness
witnesses, and Stage 2b DAG `BorrowChecksSafeNested` proofs.
-/

namespace LeanDev.LLBC.GenericSafeShr

open LeanDev
open LeanDev.ITree
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic
open LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.GenericSafeExterns

/-! ## Section 1: `&'2 Int` Callee `SafeFunDecl`s & Helpers -/

theorem remSlotTysForSubst_choose_shrInt :
    remSlotTysForSubst chooseGenDecl (θ_shrInt 2) chooseGImpLinks = [] := by decide

def swapShrIntSafeDecl : SafeFunDecl := substGFunDecl (θ_shrInt 2) swapGenDecl [] []
def chooseShrIntSafeDecl : SafeFunDecl := substGFunDecl (θ_shrInt 2) chooseGenDecl [] []
def fMut2ShrIntSafeDecl : SafeFunDecl := substGFunDecl (θ_shrInt 2) fMut2GenDecl [] []

abbrev swapShrIntDecl : LLBC.FunDecl := swapShrIntSafeDecl.decl
abbrev chooseShrIntDecl : LLBC.FunDecl := chooseShrIntSafeDecl.decl
abbrev fMut2ShrIntDecl : LLBC.FunDecl := fMut2ShrIntSafeDecl.decl

theorem swapShrIntSafeDecl_wf : funDeclDagSigWF swapShrIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem chooseShrIntSafeDecl_wf : funDeclDagSigWF chooseShrIntSafeDecl.toSymbolicFunDecl = true := by decide
theorem fMut2ShrIntSafeDecl_wf : funDeclDagSigWF fMut2ShrIntSafeDecl.toSymbolicFunDecl = true := by decide

/-! ## Section 2: Concrete `&'2 Int` Caller `LLBC.FunDecl`s -/

private abbrev shrIntTy : LLBC.Ty := .ref 2 .int

def mainSwapShrIntDecl : LLBC.FunDecl :=
  let (a, b, c, d) := (Var.of "a" .int, Var.of "b" .int, Var.of "c" .int, Var.of "d" .int)
  let (ra, rb, rc, rd) :=
    (Var.of "ra" shrIntTy, Var.of "rb" shrIntTy, Var.of "rc" shrIntTy, Var.of "rd" shrIntTy)
  let (rra, rrb) := (Var.of "rra" (.refMut 0 shrIntTy), Var.of "rrb" (.refMut 0 shrIntTy))
  let (res, ret) := (Var.of "res" (.pair (.refMut 0 shrIntTy) (.refMut 0 shrIntTy)), Var.of "ret" .int)
  { name := "main_swap_shr_int"
    regions := [0, 2]
    params := []
    locals := [a.decl, b.decl, c.decl, d.decl, ra.decl, rb.decl, rc.decl, rd.decl,
      rra.decl, rrb.decl, res.decl]
    retVar := ret
    retTy := .int
    body := seq [
      a.assign_to (i 10), b.assign_to (i 20), c.assign_to (i 100), d.assign_to (i 200),
      ra.assign_to (a.borrowed Shr), rb.assign_to (b.borrowed Shr),
      rc.assign_to (c.borrowed Shr), rd.assign_to (d.borrowed Shr),
      rra.assign_to (ra.borrowed Mut), rrb.assign_to (rb.borrowed Mut),
      call res "swap" [rra.moved, rrb.moved],
      (res.toPlace.proj .fst).deref.assign_to rc.copied,
      (res.toPlace.proj .snd).deref.assign_to rd.copied,
      ret.assign_to (ra.deref.copied.add rb.deref.copied),
      .ret
    ] }

def mainChooseShrIntDecl : LLBC.FunDecl :=
  let (a, b, c) := (Var.of "a" .int, Var.of "b" .int, Var.of "c" .int)
  let (ra, rb, rc) := (Var.of "ra" shrIntTy, Var.of "rb" shrIntTy, Var.of "rc" shrIntTy)
  let (rra, rrb) := (Var.of "rra" (.refMut 0 shrIntTy), Var.of "rrb" (.refMut 0 shrIntTy))
  let (r, ret) := (Var.of "r" (.refMut 0 shrIntTy), Var.of "ret" .int)
  { name := "main_choose_shr_int"
    regions := [0, 2]
    params := []
    locals := [a.decl, b.decl, c.decl, ra.decl, rb.decl, rc.decl, rra.decl, rrb.decl, r.decl]
    retVar := ret
    retTy := .int
    body := seq [
      a.assign_to (i 10), b.assign_to (i 20), c.assign_to (i 99),
      ra.assign_to (a.borrowed Shr), rb.assign_to (b.borrowed Shr), rc.assign_to (c.borrowed Shr),
      rra.assign_to (ra.borrowed Mut), rrb.assign_to (rb.borrowed Mut),
      call r "choose" [Ergonomics.b false, rra.moved, rrb.moved],
      r.deref.assign_to rc.copied,
      ret.assign_to rb.deref.copied,
      .ret
    ] }

def mainFMut2ShrIntDecl : LLBC.FunDecl :=
  let (a, b, c, d) := (Var.of "a" .int, Var.of "b" .int, Var.of "c" .int, Var.of "d" .int)
  let (ra, rb, rc, rd) :=
    (Var.of "ra" shrIntTy, Var.of "rb" shrIntTy, Var.of "rc" shrIntTy, Var.of "rd" shrIntTy)
  let (rra, rrb) := (Var.of "rra" (.refMut 0 shrIntTy), Var.of "rrb" (.refMut 1 shrIntTy))
  let (res, ret) := (Var.of "res" (.pair (.refMut 0 shrIntTy) (.refMut 1 shrIntTy)), Var.of "ret" .int)
  { name := "main_f_mut2_shr_int"
    regions := [0, 1, 2]
    params := []
    locals := [a.decl, b.decl, c.decl, d.decl, ra.decl, rb.decl, rc.decl, rd.decl,
      rra.decl, rrb.decl, res.decl]
    retVar := ret
    retTy := .int
    body := seq [
      a.assign_to (i 10), b.assign_to (i 20), c.assign_to (i 100), d.assign_to (i 200),
      ra.assign_to (a.borrowed Shr), rb.assign_to (b.borrowed Shr),
      rc.assign_to (c.borrowed Shr), rd.assign_to (d.borrowed Shr),
      rra.assign_to (ra.borrowed Mut), rrb.assign_to (rb.borrowed Mut),
      call res "f_mut2" [rra.moved, rrb.moved],
      (res.toPlace.proj .fst).deref.assign_to rc.copied,
      (res.toPlace.proj .snd).deref.assign_to rd.copied,
      ret.assign_to rb.deref.copied,
      .ret
    ] }

theorem mainSwapShrIntDecl_wf :
    funDeclNestedSigWF (SafeFunDecl.ofDecl mainSwapShrIntDecl).toSymbolicFunDecl = true := by decide
theorem mainChooseShrIntDecl_wf :
    funDeclNestedSigWF (SafeFunDecl.ofDecl mainChooseShrIntDecl).toSymbolicFunDecl = true := by decide
theorem mainFMut2ShrIntDecl_wf :
    funDeclNestedSigWF (SafeFunDecl.ofDecl mainFMut2ShrIntDecl).toSymbolicFunDecl = true := by decide

/-! ## Section 3: Borrow-Checking for `&'2 Int` Callers -/

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) := fun _ _ => none

private theorem borrowChecksSafeNested_of_synthSome {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get hsome).symm)

def mainSwapShrIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [swapShrIntSafeDecl, SafeFunDecl.ofDecl mainSwapShrIntDecl]

def mainSwapShrIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainSwapShrIntProg fnEnv (SafeFunDecl.ofDecl mainSwapShrIntDecl).toSymbolicFunDecl 200).get rfl

theorem mainSwapShrInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainSwapShrIntProg fnEnv (SafeFunDecl.ofDecl mainSwapShrIntDecl).toSymbolicFunDecl
      (mainSwapShrIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainChooseShrIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [chooseShrIntSafeDecl, SafeFunDecl.ofDecl mainChooseShrIntDecl]

def mainChooseShrIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainChooseShrIntProg fnEnv (SafeFunDecl.ofDecl mainChooseShrIntDecl).toSymbolicFunDecl 200).get rfl

theorem mainChooseShrInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainChooseShrIntProg fnEnv (SafeFunDecl.ofDecl mainChooseShrIntDecl).toSymbolicFunDecl
      (mainChooseShrIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainFMut2ShrIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [fMut2ShrIntSafeDecl, SafeFunDecl.ofDecl mainFMut2ShrIntDecl]

def mainFMut2ShrIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainFMut2ShrIntProg fnEnv (SafeFunDecl.ofDecl mainFMut2ShrIntDecl).toSymbolicFunDecl 200).get rfl

theorem mainFMut2ShrInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainFMut2ShrIntProg fnEnv (SafeFunDecl.ofDecl mainFMut2ShrIntDecl).toSymbolicFunDecl
      (mainFMut2ShrIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

end LeanDev.LLBC.GenericSafeShr
