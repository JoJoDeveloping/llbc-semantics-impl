import LeanDev.Examples.GenericSafeExterns
import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.Examples.Utils.BorrowCheckDag
import LeanDev.Examples.Utils.EvalStmt
import LeanDev.Examples.Utils.ReorgAndStateRel

/-!
# Concrete Safe Callers for Flagship Generic Functions (`Examples/GenericSafeCallers.lean`)

Provides computable parametric `FnSem` definitions and `BorrowChecksSafeNested` proofs
(quantified over arbitrary `fnEnv : FnEnv E`, with zero `SubstTop.lean` dependency) for the
12 Pure (`Int` / `&'2 mut Int`) and `Cell<Int>` callers in `Examples/GenericSafeExterns.lean`.
-/

namespace LeanDev.LLBC.GenericSafeCallers

open LeanDev
open LeanDev.ITree
open LeanDev.LLBCSharp
open LeanDev.LLBC.GenericSafeExterns

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) := fun _ _ => none

private theorem borrowChecksSafeNested_of_synthSome {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get hsome).symm)

/-! ## Section 1: Pure `Int` & `&'2 mut Int` Callers (8) -/

def mainIdIntProg : LLBCSharp.Prog := toSymbolicProg [idIntDecl, mainIdIntDecl]

def mainIdIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainIdIntProg fnEnv (toSymbolicFunDecl mainIdIntDecl) 200).get rfl

theorem mainIdInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainIdIntProg fnEnv (toSymbolicFunDecl mainIdIntDecl) (mainIdIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainIdMutIntProg : LLBCSharp.Prog := toSymbolicProg [idMutIntDecl, mainIdMutIntDecl]

def mainIdMutIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainIdMutIntProg fnEnv (toSymbolicFunDecl mainIdMutIntDecl) 200).get rfl

theorem mainIdMutInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainIdMutIntProg fnEnv (toSymbolicFunDecl mainIdMutIntDecl) (mainIdMutIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainSwapIntProg : LLBCSharp.Prog := toSymbolicProg [swapIntDecl, mainSwapIntDecl]

def mainSwapIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainSwapIntProg fnEnv (toSymbolicFunDecl mainSwapIntDecl) 200).get rfl

theorem mainSwapInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainSwapIntProg fnEnv (toSymbolicFunDecl mainSwapIntDecl) (mainSwapIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainSwapMutIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [swapMutIntSafeDecl, SafeFunDecl.ofDecl mainSwapMutIntDecl]

def mainSwapMutIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainSwapMutIntProg fnEnv (toSymbolicFunDecl mainSwapMutIntDecl) 200).get rfl

theorem mainSwapMutInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainSwapMutIntProg fnEnv (toSymbolicFunDecl mainSwapMutIntDecl) (mainSwapMutIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainChooseIntProg : LLBCSharp.Prog := toSymbolicProg [chooseIntDecl, mainChooseIntDecl]

def mainChooseIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainChooseIntProg fnEnv (toSymbolicFunDecl mainChooseIntDecl) 200).get rfl

theorem mainChooseInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainChooseIntProg fnEnv (toSymbolicFunDecl mainChooseIntDecl) (mainChooseIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainChooseMutIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [chooseMutIntSafeDecl, SafeFunDecl.ofDecl mainChooseMutIntDecl]

def mainChooseMutIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainChooseMutIntProg fnEnv (toSymbolicFunDecl mainChooseMutIntDecl) 200).get rfl

theorem mainChooseMutInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainChooseMutIntProg fnEnv (toSymbolicFunDecl mainChooseMutIntDecl) (mainChooseMutIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainFMut2IntProg : LLBCSharp.Prog := toSymbolicProg [fMut2IntDecl, mainFMut2IntDecl]

def mainFMut2IntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainFMut2IntProg fnEnv (toSymbolicFunDecl mainFMut2IntDecl) 200).get rfl

theorem mainFMut2Int_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainFMut2IntProg fnEnv (toSymbolicFunDecl mainFMut2IntDecl) (mainFMut2IntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainFMut2MutIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [fMut2MutIntSafeDecl, SafeFunDecl.ofDecl mainFMut2MutIntDecl]

def mainFMut2MutIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainFMut2MutIntProg fnEnv (toSymbolicFunDecl mainFMut2MutIntDecl) 200).get rfl

theorem mainFMut2MutInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainFMut2MutIntProg fnEnv (toSymbolicFunDecl mainFMut2MutIntDecl) (mainFMut2MutIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

/-! ## Section 2: `Cell<Int>` Callers (4) -/

private def cellCallerProg (callee : SafeFunDecl) (mainFd : LLBC.FunDecl) : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [callee, SafeFunDecl.ofDecl mainFd] ++
    cellExternFunsInt.map (·.toSymbolicStub)

def mainIdCellProg : LLBCSharp.Prog := cellCallerProg idCellIntSafeDecl mainIdCellDecl

def mainIdCellSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainIdCellProg fnEnv (toSymbolicFunDecl mainIdCellDecl) 200).get rfl

theorem mainIdCell_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainIdCellProg fnEnv (toSymbolicFunDecl mainIdCellDecl) (mainIdCellSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainSwapCellProg : LLBCSharp.Prog := cellCallerProg swapCellIntSafeDecl mainSwapCellDecl

def mainSwapCellSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainSwapCellProg fnEnv (toSymbolicFunDecl mainSwapCellDecl) 200).get rfl

theorem mainSwapCell_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainSwapCellProg fnEnv (toSymbolicFunDecl mainSwapCellDecl) (mainSwapCellSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainChooseCellProg : LLBCSharp.Prog := cellCallerProg chooseCellIntSafeDecl mainChooseCellDecl

def mainChooseCellSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainChooseCellProg fnEnv (toSymbolicFunDecl mainChooseCellDecl) 200).get rfl

theorem mainChooseCell_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainChooseCellProg fnEnv (toSymbolicFunDecl mainChooseCellDecl) (mainChooseCellSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainFMut2CellProg : LLBCSharp.Prog := cellCallerProg fMut2CellIntSafeDecl mainFMut2CellDecl

def mainFMut2CellSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainFMut2CellProg fnEnv (toSymbolicFunDecl mainFMut2CellDecl) 200).get rfl

theorem mainFMut2Cell_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainFMut2CellProg fnEnv (toSymbolicFunDecl mainFMut2CellDecl) (mainFMut2CellSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

end LeanDev.LLBC.GenericSafeCallers
