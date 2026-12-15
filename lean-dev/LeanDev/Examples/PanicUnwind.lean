import LeanDev.Examples.PanicUnwindCore
import LeanDev.Examples.PanicUnwindReject
import LeanDev.Examples.PanicUnwindRAII
import LeanDev.Examples.PanicUnwindGeneric

/-!
# Flagship `panic=unwind`, Call `onUnwind`, `abort`, & `catch_unwind` Suite (`Examples/PanicUnwind.lean`)

Top-level aggregator re-exporting all Wave W6b flagship case studies (`cs1`–`cs8`) and negative
borrow-checker rejection theorems (`PLAN_PANIC_UNWIND.md` §6.1.1–§6.1.9):

- [`PanicUnwindCore.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindCore.lean):
  - `cs1_multi_frame_mut_unwind_adequate` (`43`)
  - `cs2_nested_mut_unwind_adequate` (`80`)
  - `cs3_dag_outlives_retarget_unwind_adequate` (`100`)
  - `cs4_catch_unwind_mut_ret_adequate` (`72`)
  - `cs7_abort_bypasses_catch_unwind_adequate` (`.eff .abort`) & `cs7_wp_no_abort_false`
- [`PanicUnwindReject.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindReject.lean):
  - §6.1.9 `(a1)` `badAliasedCatchUnwind_{exec_rejects,no_borrowChecksSem,no_borrowChecksSemNested,no_borrowChecksSemDag,no_borrowChecksSafeNested}`
  - §6.1.9 `(a2)` `badUseMovedG_{exec_rejects,no_borrowChecksSem,no_borrowChecksSemNested,no_borrowChecksSemDag,no_borrowChecksSafeNested}` & `badUnwindEdgeUseMovedG_exec_rejects`
  - §6.1.9 `(b)` `badRetargetNoOutlives_{exec_rejects,exec_nested_rejects,no_borrowChecksSem,no_borrowChecksSemNested,no_borrowChecksSemDag,no_borrowChecksSafeNested}`
- [`PanicUnwindRAII.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindRAII.lean):
  - `cs5a_mutex_unwind_drop_adequate` (`42`)
  - `cs5a_static_mutex_unwind_drop_adequate` (`100`)
  - `cs5b_refcell_unwind_drop_adequate` (`50`)
  - `cs5b_refcell_leak_caught_double_borrow_adequate` (`42`)
  - `cs8a_custom_unwind_vec_loop_adequate` (`110`)
  - `cs8b_double_panic_abort_adequate` (`.eff .abort`)
- [`PanicUnwindGeneric.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindGeneric.lean):
  - `cs6a_run_guarded_mut_int_adequate` (`42`)
  - `cs6b_run_guarded2_pair_mut_adequate` (`42`)
  - `cs6c_run_guarded_mut_t_int_adequate` (`42`)
  - `cs6d_run_guarded_nested_mut_adequate` (`42`)
-/

namespace LeanDev.LLBC.PanicUnwind

/-- Combined executable runner across all flagship `panic=unwind` case studies (`cs1`–`cs8` & §6.1.9). -/
def example_panic_unwind : IO Unit := do
  runPanicUnwindCore
  runPanicUnwindRAII
  runPanicUnwindGeneric

/-- Umbrella end-to-end Iris `.NotStuck` `PL` adequacy conjunction across all **15** flagship
    `panic=unwind`, call `onUnwind`, `abort`, and `catch_unwind` case studies (`cs1`–`cs8`). -/
theorem panic_unwind_all_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs1" [])
      (initPLProgRtState cs1LinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 43)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs2" [])
      (initPLProgRtState cs2LinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 80)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs3" [])
      (initPLProgRtState cs3LinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 100)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs4" [])
      (initPLProgRtState cs4LinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 72)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "cs5a_main" [])
      (initPLProgRtState cs5aLinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "cs5a_static_main" [])
      (initPLProgRtState cs5aStaticLinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 100)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "cs5b_drop_main" [])
      (initPLProgRtState cs5bDropLinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 50)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "cs5b_leak_main" [])
      (initPLProgRtState cs5bLeakLinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6a" [])
      (initPLProgRtState cs6aLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6b" [])
      (initPLProgRtState cs6bLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6c" [])
      (initPLProgRtState cs6cLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs6d" [])
      (initPLProgRtState cs6dLP.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs7" [])
      (initPLProgRtState cs7LinkedProg.toPLProg) (fun v _ => v = .eff .abort) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "cs8a_main" [])
      (initPLProgRtState cs8aLinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 110)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs8b" [])
      (initPLProgRtState cs8bLinkedProg.toPLProg) (fun v _ => v = .eff .abort) :=
  ⟨cs1_multi_frame_mut_unwind_adequate,
   cs2_nested_mut_unwind_adequate,
   cs3_dag_outlives_retarget_unwind_adequate,
   cs4_catch_unwind_mut_ret_adequate,
   cs5a_mutex_unwind_drop_adequate,
   cs5a_static_mutex_unwind_drop_adequate,
   cs5b_refcell_unwind_drop_adequate,
   cs5b_refcell_leak_caught_double_borrow_adequate,
   cs6a_run_guarded_mut_int_adequate,
   cs6b_run_guarded2_pair_mut_adequate,
   cs6c_run_guarded_mut_t_int_adequate,
   cs6d_run_guarded_nested_mut_adequate,
   cs7_abort_bypasses_catch_unwind_adequate,
   cs8a_custom_unwind_vec_loop_adequate,
   cs8b_double_panic_abort_adequate⟩

end LeanDev.LLBC.PanicUnwind
