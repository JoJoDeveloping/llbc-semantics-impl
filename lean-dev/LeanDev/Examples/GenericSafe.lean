import LeanDev.LinkedProgNestedAdequacy
import LeanDev.Examples.GenericSafeInstPure
import LeanDev.Examples.GenericSafeInstIdMut
import LeanDev.Examples.GenericSafeInstCell
import LeanDev.Examples.GenericSafeInstMutex
import LeanDev.Examples.GenericSafeInstSvgMain
import LeanDev.Examples.GenericSafeInstIdMutPair
import LeanDev.Examples.GenericSafeAdequacyMulti
import LeanDev.Examples.GenericSafeAdequacyMulti2
import LeanDev.Examples.GenericSafeAdequacyMulti3
import LeanDev.Examples.GenericSafeInstBoxLeak
import LeanDev.Examples.GenericSafeInstShr
import LeanDev.Examples.GenericSafePolyShowcase
import LeanDev.Examples.GenericSafeCompose
import LeanDev.LLBCSharp.Generic.SubstTopFanoutCall
import LeanDev.Examples.GenericSafeRepeatedLifetimes
import LeanDev.Examples.GenericSafeRepeatedChooseMut
import LeanDev.Examples.GenericSafeRepeatedMixedShr
import LeanDev.Examples.GenericSafeMutInT

/-!
# Stage 3 & Stage 4 Generic Safe Adequacy Aggregator (`Examples/GenericSafe.lean`)

Combines all **50** closed, unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck`
theorems instantiated directly from single-pass generic `GenDeriv` derivations (`id`,
`swap`, `f_mut2`, `choose`, `swap_via_guards`, `leak_and_swap`, `dup_copy`, `dup_shr`,
`pair_swap`, `apply_id_twice`) across Pure (`Int`, `(Int, Bool)`, `&'2 mut Int`),
Stage 3b-1 shared-borrow-in-type-parameter (`&'2 Int`, `Option<&'2 Int>`), `Cell<Int>`,
`Mutex<Int>`, `MutexGuard<'2, Int>`, Stage 3b-3 multi-lifetime
`(&'2 mut Int, &'3 mut Int)` and `(Option<&'2 Int>, Option<&'3 Int>)` callers,
repeated-lifetime instantiations (`(&'2 mut Int, &'2 mut Int)`,
`((&'2 mut Int, &'3 mut Int), &'2 mut Int)`, `(&'2 mut Int, &'2 Int)`,
`(&'2 Int, &'2 Int)`), `&mut`-in-`T` multi-parameter / composition / 2-tier nested
instantiations (`pair_swap<&'2 mut Int, &'3 mut Int>`,
`pair_swap<(&'2 mut Int, &'2 mut Int), &'3 mut Int>`, `apply_id_twice<&'2 mut Int>`,
`id<&'2 mut (&'3 mut Int)>`, `pair_swap<&'2 mut (&'3 mut Int), Int>`),
generic-calling-generic composition (`apply_id_twice<T>`), and Stage 4 polymorphic
`box_leak_val` / `leak_and_swap` callers (`Int`, `Cell<Int>`) without monomorphic
re-borrow-checking.
-/

namespace LeanDev.LLBC.GenericSafe

open LeanDev
open LeanDev.ITree
open LeanDev.LLBC
open LeanDev.LLBC.NormITreeMulti
open LeanDev.LLBC.GenericSafeAdequacyPure
open LeanDev.LLBC.GenericSafeAdequacyMutex
open LeanDev.LLBC.GenericSafeAdequacyBoxLeak
open LeanDev.LLBC.GenericSafePolyShowcase
open LeanDev.LLBC.GenericSafeCompose

noncomputable abbrev idSameMutPairLP : LinkedProgNested EmptyE :=
  multiCallerLinkedProg GenericSafeRepeatedLifetimes.idSameMutPairSafeDecl
    GenericSafeRepeatedLifetimes.mainIdSameMutPairDecl
    GenericSafeRepeatedLifetimes.f_sem_id_same_mut_pair
    (GenericSafeRepeatedLifetimes.mainIdSameMutPairSem
      (fun nm => if nm == "id" then some GenericSafeRepeatedLifetimes.f_sem_id_same_mut_pair else none))

noncomputable abbrev idRepMutTripleLP : LinkedProgNested EmptyE :=
  multiCallerLinkedProg GenericSafeRepeatedLifetimes.idRepMutTripleSafeDecl
    GenericSafeRepeatedLifetimes.mainIdRepMutTripleDecl
    GenericSafeRepeatedLifetimes.f_sem_id_rep_mut_triple
    (GenericSafeRepeatedLifetimes.mainIdRepMutTripleSem
      (fun nm => if nm == "id" then some GenericSafeRepeatedLifetimes.f_sem_id_rep_mut_triple else none))

noncomputable abbrev swapSameMutPairLP : LinkedProgNested EmptyE :=
  multiCallerLinkedProg GenericSafeRepeatedLifetimes.swapSameMutPairSafeDecl
    GenericSafeRepeatedLifetimes.mainSwapSameMutPairDecl
    GenericSafeRepeatedLifetimes.f_sem_swap_same_mut_pair
    (GenericSafeRepeatedLifetimes.mainSwapSameMutPairSem
      (fun nm => if nm == "swap" then some GenericSafeRepeatedLifetimes.f_sem_swap_same_mut_pair else none))

noncomputable abbrev chooseSameMutPairLP : LinkedProgNested EmptyE :=
  multiCallerLinkedProg GenericSafeRepeatedChooseMut.chooseSameMutPairSafeDecl
    GenericSafeRepeatedChooseMut.mainChooseSameMutPairDecl
    GenericSafeRepeatedChooseMut.f_sem_choose_same_mut_pair
    (GenericSafeRepeatedChooseMut.mainChooseSameMutPairSem
      (fun nm => if nm == "choose" then some GenericSafeRepeatedChooseMut.f_sem_choose_same_mut_pair else none))

noncomputable abbrev swapMixedSameRegLP : LinkedProgNested EmptyE :=
  multiCallerLinkedProg GenericSafeRepeatedChooseMut.swapMixedSameRegSafeDecl
    GenericSafeRepeatedChooseMut.mainSwapMixedSameRegDecl
    GenericSafeRepeatedChooseMut.f_sem_swap_mixed_same_reg
    (GenericSafeRepeatedChooseMut.mainSwapMixedSameRegSem
      (fun nm => if nm == "swap" then some GenericSafeRepeatedChooseMut.f_sem_swap_mixed_same_reg else none))

noncomputable abbrev chooseMixedSameRegLP : LinkedProgNested EmptyE :=
  multiCallerLinkedProg GenericSafeRepeatedMixedShr.chooseMixedSameRegSafeDecl
    GenericSafeRepeatedMixedShr.mainChooseMixedSameRegDecl
    GenericSafeRepeatedMixedShr.f_sem_choose_mixed_same_reg
    (GenericSafeRepeatedMixedShr.mainChooseMixedSameRegSem
      (fun nm => if nm == "choose" then some GenericSafeRepeatedMixedShr.f_sem_choose_mixed_same_reg else none))

noncomputable abbrev chooseSameShrPairLP : LinkedProgNested EmptyE :=
  multiCallerLinkedProg GenericSafeRepeatedMixedShr.chooseSameShrPairSafeDecl
    GenericSafeRepeatedMixedShr.mainChooseSameShrPairDecl
    GenericSafeRepeatedMixedShr.f_sem_choose_same_shr_pair
    (GenericSafeRepeatedMixedShr.mainChooseSameShrPairSem
      (fun nm => if nm == "choose" then some GenericSafeRepeatedMixedShr.f_sem_choose_same_shr_pair else none))

noncomputable abbrev pairSwapMutPairLP : LinkedProgNested EmptyE :=
  multiCallerLinkedProg GenericSafeMutPairSwap.pairSwapMutPairSafeDecl
    GenericSafeMutPairSwap.mainPairSwapMutPairDecl
    GenericSafeMutPairSwap.f_sem_pair_swap_mut_pair
    (GenericSafeMutPairSwap.mainPairSwapMutPairSem
      (fun nm => if nm == "pair_swap" then some GenericSafeMutPairSwap.f_sem_pair_swap_mut_pair else none))

noncomputable abbrev pairSwapSameMutPairLP : LinkedProgNested EmptyE :=
  multiCallerLinkedProg GenericSafeMutPairSwap.pairSwapSameMutPairSafeDecl
    GenericSafeMutPairSwap.mainPairSwapSameMutPairDecl
    GenericSafeMutPairSwap.f_sem_pair_swap_same_mut_pair
    (GenericSafeMutPairSwap.mainPairSwapSameMutPairSem
      (fun nm => if nm == "pair_swap" then some GenericSafeMutPairSwap.f_sem_pair_swap_same_mut_pair else none))

noncomputable abbrev idNestedMutIntLP : LinkedProgNested EmptyE :=
  multiCallerLinkedProg GenericSafeMutInT.idNestedMutSafeDecl
    GenericSafeMutInT.mainIdNestedMutIntDecl
    GenericSafeMutInT.f_sem_id_nested_mut
    (GenericSafeMutInT.mainIdNestedMutIntSem
      (fun nm => if nm == "id" then some GenericSafeMutInT.f_sem_id_nested_mut else none))

noncomputable abbrev pairSwapNestedMutIntLP : LinkedProgNested EmptyE :=
  multiCallerLinkedProg GenericSafeMutInT.pairSwapNestedMutSafeDecl
    GenericSafeMutInT.mainPairSwapNestedMutIntDecl
    GenericSafeMutInT.f_sem_pair_swap_nested_mut
    (GenericSafeMutInT.mainPairSwapNestedMutIntSem
      (fun nm => if nm == "pair_swap" then some GenericSafeMutInT.f_sem_pair_swap_nested_mut else none))

/-- Combined closed unconditional end-to-end Iris `.NotStuck` adequacy theorem across all 50 Stage 3 & Stage 4 generic-safe callers. -/
theorem generic_safe_all_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_int" [])
      (initPLProgRtState (mainIdIntLinkedProg f_sem_id_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_int" [])
      (initPLProgRtState (mainSwapIntLinkedProg f_sem_swap_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 100)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mut_int" [])
      (initPLProgRtState (mainSwapMutIntLinkedProg f_sem_swap_mut_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 100)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_int" [])
      (initPLProgRtState (mainFMut2IntLinkedProg f_sem_fmut2_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_mut_int" [])
      (initPLProgRtState (mainFMut2MutIntLinkedProg f_sem_fmut2_mut_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_int" [])
      (initPLProgRtState (mainChooseIntLinkedProg f_sem_choose_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mut_int" [])
      (initPLProgRtState (mainChooseMutIntLinkedProg f_sem_choose_mut_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mut_int" [])
      (initPLProgRtState (mainIdMutIntLinkedProg f_sem_id_mut).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_cell" [])
      (initPLProgRtState (mainIdCellLinkedProg f_sem_id_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_cell" [])
      (initPLProgRtState (mainSwapCellLinkedProg f_sem_swap_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_cell" [])
      (initPLProgRtState (mainFMut2CellLinkedProg f_sem_fmut2_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_cell" [])
      (initPLProgRtState (mainChooseCellLinkedProg f_sem_choose_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 77)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mutex" [])
      (initPLProgRtState (mainIdMutexLP fSemIdMutex).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mutex_guard" [])
      (initPLProgRtState (mainIdMutexGuardLP fSemIdMutexGuard).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mutex" [])
      (initPLProgRtState (mainSwapMutexLP fSemSwapMutex).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_mutex" [])
      (initPLProgRtState (mainFMut2MutexLP fSemFMut2Mutex).toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mutex" [])
      (initPLProgRtState (mainChooseMutexLP fSemChooseMutex).toPLProg)
      (fun v _ => v = .val [.lit (.int 77)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_int" [])
      (initPLProgRtState (mainSwapViaGuardsIntLP f_sem_svg_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_cell" [])
      (initPLProgRtState (mainSwapViaGuardsCellLP f_sem_svg_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_mutex" [])
      (initPLProgRtState (mainSwapViaGuardsMutexLP f_sem_svg_mutex).toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mut_pair" [])
      (initPLProgRtState (GenericSafeMultiInst.mainIdMutPairLinkedProg GenericSafeMultiInst.f_sem_id_mut_pair).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mut_pair" [])
      (initPLProgRtState (GenericSafeAdequacyMulti.mainSwapMutPairLinkedProg GenericSafeMultiInst.f_sem_swap_mut_pair).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mut_pair" [])
      (initPLProgRtState (GenericSafeAdequacyMulti2.mainChooseMutPairLinkedProg GenericSafeMultiInst.f_sem_choose_mut_pair).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_mut_pair" [])
      (initPLProgRtState (GenericSafeAdequacyMulti3.mainFMut2MutPairLinkedProg GenericSafeMultiInst.f_sem_fmut2_mut_pair).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_leak_and_swap_int" [])
      (initPLProgRtState (mainLeakAndSwapIntLinkedProg f_sem_las_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_leak_and_swap_cell" [])
      (initPLProgRtState (mainLeakAndSwapCellLinkedProg f_sem_las_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_shr_int" [])
      (initPLProgRtState (mainSwapShrIntLinkedProg f_sem_swap_shr_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 300)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_shr_int" [])
      (initPLProgRtState (mainChooseShrIntLinkedProg f_sem_choose_shr_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_shr_int" [])
      (initPLProgRtState (mainFMut2ShrIntLinkedProg f_sem_fmut2_shr_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_copy_int" [])
      (initPLProgRtState dupCopyIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_copy_pair" [])
      (initPLProgRtState dupCopyPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 64)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_shr_int" [])
      (initPLProgRtState dupShrIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_shr_cell" [])
      (initPLProgRtState dupShrCellLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_int_cell" [])
      (initPLProgRtState pairSwapIntCellLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 52)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_opt_shr2" [])
      (initPLProgRtState pairSwapOptShr2LP.toPLProg)
      (fun v _ => v = .val [.lit (.int 73)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_opt_shr_int" [])
      (initPLProgRtState mainIdTwiceOptShrIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 77)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_cell" [])
      (initPLProgRtState mainIdTwiceCellLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_mutex_guard" [])
      (initPLProgRtState mainIdTwiceMutexGuardLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 65)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_same_mut_pair" [])
      (initPLProgRtState idSameMutPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 300)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_rep_mut_triple" [])
      (initPLProgRtState idRepMutTripleLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 600)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_same_mut_pair" [])
      (initPLProgRtState swapSameMutPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 1000)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_same_mut_pair" [])
      (initPLProgRtState chooseSameMutPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 330)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mixed_same_reg" [])
      (initPLProgRtState swapMixedSameRegLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mixed_same_reg" [])
      (initPLProgRtState chooseMixedSameRegLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_same_shr_pair" [])
      (initPLProgRtState chooseSameShrPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_mut_pair" [])
      (initPLProgRtState pairSwapMutPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_same_mut_pair" [])
      (initPLProgRtState pairSwapSameMutPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 342)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_mut_int" [])
      (initPLProgRtState GenericSafeComposeMut.mainIdTwiceMutIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_nested_mut_int" [])
      (initPLProgRtState idNestedMutIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 40)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_nested_mut_int" [])
      (initPLProgRtState pairSwapNestedMutIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 52)]) :=
  ⟨id_int_adequate,
   swap_int_adequate,
   swap_mut_int_adequate,
   f_mut2_int_adequate,
   f_mut2_mut_int_adequate,
   choose_int_adequate,
   choose_mut_int_adequate,
   id_mut_int_adequate,
   id_cell_adequate,
   swap_cell_adequate,
   f_mut2_cell_adequate,
   choose_cell_adequate,
   id_mutex_adequate,
   id_mutex_guard_adequate,
   swap_mutex_adequate,
   f_mut2_mutex_adequate,
   choose_mutex_adequate,
   swap_via_guards_int_adequate,
   swap_via_guards_cell_adequate,
   swap_via_guards_mutex_adequate,
   GenericSafeMultiInst.id_mut_pair_adequate,
   GenericSafeAdequacyMulti.swap_mut_pair_adequate,
   GenericSafeAdequacyMulti2.choose_mut_pair_adequate,
   GenericSafeAdequacyMulti3.f_mut2_mut_pair_adequate,
   leak_and_swap_int_adequate,
   leak_and_swap_cell_adequate,
   swap_shr_int_adequate,
   choose_shr_int_adequate,
   f_mut2_shr_int_adequate,
   dup_copy_int_adequate,
   dup_copy_pair_adequate,
   dup_shr_int_adequate,
   dup_shr_cell_adequate,
   pair_swap_int_cell_adequate,
   pair_swap_opt_shr2_adequate,
   id_twice_opt_shr_int_adequate,
   id_twice_cell_adequate,
   id_twice_mutex_guard_adequate,
   GenericSafeRepeatedLifetimes.id_same_mut_pair_adequate,
   GenericSafeRepeatedLifetimes.id_rep_mut_triple_adequate,
   GenericSafeRepeatedLifetimes.swap_same_mut_pair_adequate,
   GenericSafeRepeatedChooseMut.choose_same_mut_pair_adequate,
   GenericSafeRepeatedChooseMut.swap_mixed_same_reg_adequate,
   GenericSafeRepeatedMixedShr.choose_mixed_same_reg_adequate,
   GenericSafeRepeatedMixedShr.choose_same_shr_pair_adequate,
   GenericSafeMutInT.pair_swap_mut_pair_adequate,
   GenericSafeMutInT.pair_swap_same_mut_pair_adequate,
   GenericSafeMutInT.id_twice_mut_int_adequate,
   GenericSafeMutInT.id_nested_mut_int_adequate,
   GenericSafeMutInT.pair_swap_nested_mut_int_adequate⟩

#print axioms generic_safe_all_adequate

end LeanDev.LLBC.GenericSafe
