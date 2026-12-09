import LeanDev.Elab.TranslateITree
import LeanDev.Examples.Utils.BorrowCheckDag
import LeanDev.Examples.Utils.Ergonomics
import LeanDev.LinkedProgNested
import LeanDev.Examples.NormITreeLhs

/-!
# Multi-Lifetime `(&'2 mut Int, &'3 mut Int)` Safe Callees & Callers (`Examples/GenericSafeCallersMulti.lean`)

Stage 3b-3 concrete multi-lifetime `(&'2 mut Int, &'3 mut Int)` callee `SafeFunDecl`s matching
`substGFunDecl θ_mutPair` (`id`, `swap`, `choose`, `f_mut2`), plus 4 closed callers
(`main_id_mut_pair`, `main_swap_mut_pair`, `main_choose_mut_pair`, `main_f_mut2_mut_pair`) with
computable `FnSem` synthesis and `BorrowChecksSafeNested` proofs (zero `Generic/` imports).
-/

namespace LeanDev.LLBC.GenericSafeMulti

open LeanDev
open LeanDev.ITree
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp

/-! ## Section 1: Concrete `(&'2 mut Int, &'3 mut Int)` Callee `SafeFunDecl`s -/

abbrev mutPairTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 3 .int)

def idMutPairSafeDecl : SafeFunDecl :=
  { decl :=
      { name := "id"
        regions := [2, 3]
        params := [("x", mutPairTy)]
        locals := []
        retVar := "ret"
        retTy := mutPairTy
        body := .seq (.assign (.var "ret" mutPairTy) (.op (.move (.var "x" mutPairTy)))) .ret }
    remSlotTys := []
    remEdgeSlotTys := [] }

def swapMutPairSafeDecl : SafeFunDecl :=
  let rTy : LLBC.Ty := .refMut 0 mutPairTy
  let pTy : LLBC.Ty := .pair rTy rTy
  { decl :=
      { name := "swap"
        regions := [0, 2, 3]
        params := [("x", rTy), ("y", rTy)]
        locals := []
        retVar := "ret"
        retTy := pTy
        outlives := [(2, 0), (3, 0)]
        body :=
          .seq
            (.assign (.var "ret" pTy)
              (.op (.pair (.move (.var "y" rTy)) (.move (.var "x" rTy)))))
            .ret }
    remSlotTys := []
    remEdgeSlotTys := [] }

def chooseMutPairSafeDecl : SafeFunDecl :=
  let rTy : LLBC.Ty := .refMut 0 mutPairTy
  { decl :=
      { name := "choose"
        regions := [0, 2, 3]
        params := [("b", .bool), ("x", rTy), ("y", rTy)]
        locals := []
        retVar := "ret"
        retTy := rTy
        outlives := [(2, 0), (3, 0)]
        body :=
          .seq
            (.ite (.copy (.var "b" .bool))
              (.assign (.var "ret" rTy) (.op (.move (.var "x" rTy))))
              (.assign (.var "ret" rTy) (.op (.move (.var "y" rTy)))))
            .ret }
    remSlotTys := [(2, [.int]), (3, [.int])]
    remEdgeSlotTys := [] }

def fMut2MutPairSafeDecl : SafeFunDecl :=
  let rxTy : LLBC.Ty := .refMut 0 mutPairTy
  let ryTy : LLBC.Ty := .refMut 1 mutPairTy
  let pTy : LLBC.Ty := .pair rxTy ryTy
  { decl :=
      { name := "f_mut2"
        regions := [0, 1, 2, 3]
        params := [("x", rxTy), ("y", ryTy)]
        locals := []
        retVar := "ret"
        retTy := pTy
        outlives := [(2, 0), (2, 1), (3, 0), (3, 1)]
        body :=
          .seq
            (.assign (.var "ret" pTy)
              (.op (.pair (.move (.var "x" rxTy)) (.move (.var "y" ryTy)))))
            .ret }
    remSlotTys := []
    remEdgeSlotTys := [] }

theorem idMutPairSafeDecl_wf :
    funDeclNestedSigWF idMutPairSafeDecl.toSymbolicFunDecl = true := by decide
theorem swapMutPairSafeDecl_wf :
    funDeclDagSigWF swapMutPairSafeDecl.toSymbolicFunDecl = true := by decide
theorem chooseMutPairSafeDecl_wf :
    funDeclDagSigWF chooseMutPairSafeDecl.toSymbolicFunDecl = true := by decide
theorem fMut2MutPairSafeDecl_wf :
    funDeclDagSigWF fMut2MutPairSafeDecl.toSymbolicFunDecl = true := by decide

theorem swapMutPair_ws :
    wellShapedDagSig swapMutPairSafeDecl.toSymbolicFunDecl.regions
      (swapMutPairSafeDecl.toSymbolicFunDecl.params.map Prod.snd)
      swapMutPairSafeDecl.toSymbolicFunDecl.retTy
      swapMutPairSafeDecl.toSymbolicFunDecl.outlives = true := by decide
theorem chooseMutPair_ws :
    wellShapedDagSig chooseMutPairSafeDecl.toSymbolicFunDecl.regions
      (chooseMutPairSafeDecl.toSymbolicFunDecl.params.map Prod.snd)
      chooseMutPairSafeDecl.toSymbolicFunDecl.retTy
      chooseMutPairSafeDecl.toSymbolicFunDecl.outlives = true := by decide
theorem fMut2MutPair_ws :
    wellShapedDagSig fMut2MutPairSafeDecl.toSymbolicFunDecl.regions
      (fMut2MutPairSafeDecl.toSymbolicFunDecl.params.map Prod.snd)
      fMut2MutPairSafeDecl.toSymbolicFunDecl.retTy
      fMut2MutPairSafeDecl.toSymbolicFunDecl.outlives = true := by decide

/-! ## Section 2: Closed `(&'2 mut Int, &'3 mut Int)` Callers -/

def mainIdMutPairDecl : LLBC.FunDecl :=
  let (a, b) := (Var.of "a" .int, Var.of "b" .int)
  let (ra, rb) := (Var.of "ra" (.refMut 2 .int), Var.of "rb" (.refMut 3 .int))
  let (pairVar, res) := (Var.of "pair" mutPairTy, Var.of "res" mutPairTy)
  let (c1, c2, ret) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "ret" .int)
  { name := "main_id_mut_pair"
    regions := [2, 3]
    params := []
    locals := [a.decl, b.decl, ra.decl, rb.decl, pairVar.decl, res.decl, c1.decl, c2.decl]
    retVar := ret
    retTy := .int
    body := seq [
      a.assign_to (i 10), b.assign_to (i 20),
      ra.assign_to (a.borrowed Mut), rb.assign_to (b.borrowed Mut),
      pairVar.assign_to (p ra.moved rb.moved),
      call res "id" [pairVar.moved],
      (res.toPlace.proj .fst).deref.assign_to (i 100),
      (res.toPlace.proj .snd).deref.assign_to (i 200),
      c1.assign_to (a.copied.eq (i 100)), assert_ c1.copied,
      c2.assign_to (b.copied.eq (i 200)), assert_ c2.copied,
      ret.assign_to (i 0),
      .ret
    ] }

def mainSwapMutPairDecl : LLBC.FunDecl :=
  let (a, b, c, d) := (Var.of "a" .int, Var.of "b" .int, Var.of "c" .int, Var.of "d" .int)
  let (ra, rb, rc, rd) :=
    (Var.of "ra" (.refMut 2 .int), Var.of "rb" (.refMut 3 .int),
     Var.of "rc" (.refMut 2 .int), Var.of "rd" (.refMut 3 .int))
  let (p1, p2) := (Var.of "p1" mutPairTy, Var.of "p2" mutPairTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 mutPairTy), Var.of "rp2" (.refMut 0 mutPairTy))
  let res := Var.of "res" (.pair (.refMut 0 mutPairTy) (.refMut 0 mutPairTy))
  let (c1, c2, c3, c4, ret) :=
    (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool, Var.of "ret" .int)
  { name := "main_swap_mut_pair"
    regions := [0, 2, 3]
    params := []
    locals := [a.decl, b.decl, c.decl, d.decl, ra.decl, rb.decl, rc.decl, rd.decl,
      p1.decl, p2.decl, rp1.decl, rp2.decl, res.decl, c1.decl, c2.decl, c3.decl, c4.decl]
    retVar := ret
    retTy := .int
    body := seq [
      a.assign_to (i 10), b.assign_to (i 20), c.assign_to (i 30), d.assign_to (i 40),
      ra.assign_to (a.borrowed Mut), rb.assign_to (b.borrowed Mut),
      rc.assign_to (c.borrowed Mut), rd.assign_to (d.borrowed Mut),
      p1.assign_to (p ra.moved rb.moved), p2.assign_to (p rc.moved rd.moved),
      rp1.assign_to (p1.borrowed Mut), rp2.assign_to (p2.borrowed Mut),
      call res "swap" [rp1.moved, rp2.moved],
      ((res.toPlace.proj .fst).deref.proj .fst).deref.assign_to (i 100),
      ((res.toPlace.proj .fst).deref.proj .snd).deref.assign_to (i 200),
      ((res.toPlace.proj .snd).deref.proj .fst).deref.assign_to (i 300),
      ((res.toPlace.proj .snd).deref.proj .snd).deref.assign_to (i 400),
      c1.assign_to (a.copied.eq (i 300)), assert_ c1.copied,
      c2.assign_to (b.copied.eq (i 400)), assert_ c2.copied,
      c3.assign_to (c.copied.eq (i 100)), assert_ c3.copied,
      c4.assign_to (d.copied.eq (i 200)), assert_ c4.copied,
      ret.assign_to (i 0),
      .ret
    ] }

def mainChooseMutPairDecl : LLBC.FunDecl :=
  let (a, b, c, d) := (Var.of "a" .int, Var.of "b" .int, Var.of "c" .int, Var.of "d" .int)
  let (ra, rb, rc, rd) :=
    (Var.of "ra" (.refMut 2 .int), Var.of "rb" (.refMut 3 .int),
     Var.of "rc" (.refMut 2 .int), Var.of "rd" (.refMut 3 .int))
  let (p1, p2) := (Var.of "p1" mutPairTy, Var.of "p2" mutPairTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 mutPairTy), Var.of "rp2" (.refMut 0 mutPairTy))
  let r := Var.of "r" (.refMut 0 mutPairTy)
  let (c1, c2, c3, c4, ret) :=
    (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool, Var.of "ret" .int)
  { name := "main_choose_mut_pair"
    regions := [0, 2, 3]
    params := []
    locals := [a.decl, b.decl, c.decl, d.decl, ra.decl, rb.decl, rc.decl, rd.decl,
      p1.decl, p2.decl, rp1.decl, rp2.decl, r.decl, c1.decl, c2.decl, c3.decl, c4.decl]
    retVar := ret
    retTy := .int
    body := seq [
      a.assign_to (i 10), b.assign_to (i 20), c.assign_to (i 30), d.assign_to (i 40),
      ra.assign_to (a.borrowed Mut), rb.assign_to (b.borrowed Mut),
      rc.assign_to (c.borrowed Mut), rd.assign_to (d.borrowed Mut),
      p1.assign_to (p ra.moved rb.moved), p2.assign_to (p rc.moved rd.moved),
      rp1.assign_to (p1.borrowed Mut), rp2.assign_to (p2.borrowed Mut),
      call r "choose" [Ergonomics.b false, rp1.moved, rp2.moved],
      (r.deref.proj .fst).deref.assign_to (i 100),
      (r.deref.proj .snd).deref.assign_to (i 200),
      c1.assign_to (a.copied.eq (i 10)), assert_ c1.copied,
      c2.assign_to (b.copied.eq (i 20)), assert_ c2.copied,
      c3.assign_to (c.copied.eq (i 100)), assert_ c3.copied,
      c4.assign_to (d.copied.eq (i 200)), assert_ c4.copied,
      ret.assign_to (i 0),
      .ret
    ] }

def mainFMut2MutPairDecl : LLBC.FunDecl :=
  let (a, b, c, d) := (Var.of "a" .int, Var.of "b" .int, Var.of "c" .int, Var.of "d" .int)
  let (ra, rb, rc, rd) :=
    (Var.of "ra" (.refMut 2 .int), Var.of "rb" (.refMut 3 .int),
     Var.of "rc" (.refMut 2 .int), Var.of "rd" (.refMut 3 .int))
  let (p1, p2) := (Var.of "p1" mutPairTy, Var.of "p2" mutPairTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 mutPairTy), Var.of "rp2" (.refMut 1 mutPairTy))
  let res := Var.of "res" (.pair (.refMut 0 mutPairTy) (.refMut 1 mutPairTy))
  let (c1, c2, c3, c4, ret) :=
    (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool, Var.of "ret" .int)
  { name := "main_f_mut2_mut_pair"
    regions := [0, 1, 2, 3]
    params := []
    locals := [a.decl, b.decl, c.decl, d.decl, ra.decl, rb.decl, rc.decl, rd.decl,
      p1.decl, p2.decl, rp1.decl, rp2.decl, res.decl, c1.decl, c2.decl, c3.decl, c4.decl]
    retVar := ret
    retTy := .int
    body := seq [
      a.assign_to (i 10), b.assign_to (i 20), c.assign_to (i 30), d.assign_to (i 40),
      ra.assign_to (a.borrowed Mut), rb.assign_to (b.borrowed Mut),
      rc.assign_to (c.borrowed Mut), rd.assign_to (d.borrowed Mut),
      p1.assign_to (p ra.moved rb.moved), p2.assign_to (p rc.moved rd.moved),
      rp1.assign_to (p1.borrowed Mut), rp2.assign_to (p2.borrowed Mut),
      call res "f_mut2" [rp1.moved, rp2.moved],
      ((res.toPlace.proj .fst).deref.proj .fst).deref.assign_to (i 100),
      ((res.toPlace.proj .fst).deref.proj .snd).deref.assign_to (i 200),
      ((res.toPlace.proj .snd).deref.proj .fst).deref.assign_to (i 300),
      ((res.toPlace.proj .snd).deref.proj .snd).deref.assign_to (i 400),
      c1.assign_to (a.copied.eq (i 100)), assert_ c1.copied,
      c2.assign_to (b.copied.eq (i 200)), assert_ c2.copied,
      c3.assign_to (c.copied.eq (i 300)), assert_ c3.copied,
      c4.assign_to (d.copied.eq (i 400)), assert_ c4.copied,
      ret.assign_to (i 0),
      .ret
    ] }

/-! ## Section 3: Computable `FnSem` Synthesis & `BorrowChecksSafeNested` -/

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) := fun _ _ => none

private theorem borrowChecksSafeNested_of_synthSome {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get hsome).symm)

def mainIdMutPairProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [idMutPairSafeDecl, SafeFunDecl.ofDecl mainIdMutPairDecl]

def mainIdMutPairSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainIdMutPairProg fnEnv
    (SafeFunDecl.ofDecl mainIdMutPairDecl).toSymbolicFunDecl 200).get rfl

theorem mainIdMutPair_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainIdMutPairProg fnEnv
      (SafeFunDecl.ofDecl mainIdMutPairDecl).toSymbolicFunDecl (mainIdMutPairSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainSwapMutPairProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [swapMutPairSafeDecl, SafeFunDecl.ofDecl mainSwapMutPairDecl]

def mainSwapMutPairSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainSwapMutPairProg fnEnv
    (SafeFunDecl.ofDecl mainSwapMutPairDecl).toSymbolicFunDecl 200).get rfl

theorem mainSwapMutPair_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainSwapMutPairProg fnEnv
      (SafeFunDecl.ofDecl mainSwapMutPairDecl).toSymbolicFunDecl (mainSwapMutPairSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainChooseMutPairProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [chooseMutPairSafeDecl, SafeFunDecl.ofDecl mainChooseMutPairDecl]

def mainChooseMutPairSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainChooseMutPairProg fnEnv
    (SafeFunDecl.ofDecl mainChooseMutPairDecl).toSymbolicFunDecl 200).get rfl

theorem mainChooseMutPair_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainChooseMutPairProg fnEnv
      (SafeFunDecl.ofDecl mainChooseMutPairDecl).toSymbolicFunDecl (mainChooseMutPairSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainFMut2MutPairProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [fMut2MutPairSafeDecl, SafeFunDecl.ofDecl mainFMut2MutPairDecl]

def mainFMut2MutPairSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainFMut2MutPairProg fnEnv
    (SafeFunDecl.ofDecl mainFMut2MutPairDecl).toSymbolicFunDecl 200).get rfl

theorem mainFMut2MutPair_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainFMut2MutPairProg fnEnv
      (SafeFunDecl.ofDecl mainFMut2MutPairDecl).toSymbolicFunDecl (mainFMut2MutPairSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

end LeanDev.LLBC.GenericSafeMulti
