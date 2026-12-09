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

/-!
# Stage 3 & Stage 4 Generic Safe Adequacy Aggregator (`Examples/GenericSafe.lean`)

Combines all **29** closed, unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck`
theorems instantiated directly from single-pass generic `GenDeriv` derivations (`id`,
`swap`, `f_mut2`, `choose`, `swap_via_guards`, `leak_and_swap`) across Pure (`Int`,
`&'2 mut Int`), Stage 3b-1 shared-borrow-in-type-parameter (`&'2 Int`), `Cell<Int>`,
`Mutex<Int>`, `MutexGuard<'2, Int>`, Stage 3b-3 multi-lifetime
`(&'2 mut Int, &'3 mut Int)` callers, and Stage 4 polymorphic `box_leak_val` /
`leak_and_swap` callers (`Int`, `Cell<Int>`) without monomorphic re-borrow-checking.
-/

namespace LeanDev.LLBC.GenericSafe

open LeanDev.LLBC
open LeanDev.LLBC.GenericSafeAdequacyPure
open LeanDev.LLBC.GenericSafeAdequacyMutex
open LeanDev.LLBC.GenericSafeAdequacyBoxLeak

/-- Combined closed unconditional end-to-end Iris `.NotStuck` adequacy theorem across all 29 Stage 3 & Stage 4 generic-safe callers. -/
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
      (fun v _ => v = .val [.lit (.int 200)]) :=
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
   f_mut2_shr_int_adequate⟩

#print axioms generic_safe_all_adequate

end LeanDev.LLBC.GenericSafe
