import LeanDev.LinkedProgNestedAdequacy
import LeanDev.Examples.GenericSafeInstPure
import LeanDev.Examples.GenericSafeInstIdMut
import LeanDev.Examples.GenericSafeInstCell
import LeanDev.Examples.GenericSafeInstMutex
import LeanDev.Examples.GenericSafeInstSvgMain

/-!
# Stage 3 Generic Safe Adequacy Aggregator (`Examples/GenericSafe.lean`)

Combines all **20** closed, unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck`
theorems instantiated directly from single-pass generic `GenDeriv` derivations (`id`,
`swap`, `f_mut2`, `choose`, `swap_via_guards`) across Pure (`Int`, `&'2 mut Int`),
`Cell<Int>`, `Mutex<Int>`, and `MutexGuard<'2, Int>` callers without monomorphic
re-borrow-checking.
-/

namespace LeanDev.LLBC.GenericSafe

open LeanDev.LLBC
open LeanDev.LLBC.GenericSafeAdequacyPure
open LeanDev.LLBC.GenericSafeAdequacyMutex

/-- Combined closed unconditional end-to-end Iris `.NotStuck` adequacy theorem across all 20 Stage 3 generic-safe callers. -/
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
      (fun v _ => v = .val [.lit (.int 10)]) :=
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
   swap_via_guards_mutex_adequate⟩

#print axioms generic_safe_all_adequate

end LeanDev.LLBC.GenericSafe
