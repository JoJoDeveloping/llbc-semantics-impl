import LeanDev.Examples.Utils
import LeanDev.Examples.Example1
import LeanDev.Examples.NestedBor1
import LeanDev.Examples.NestedBor2
import LeanDev.Examples.SelfRefBor
import LeanDev.Examples.RefIncr
import LeanDev.Examples.Choose
import LeanDev.Examples.CallChoose
import LeanDev.Examples.NestedMutBor
import LeanDev.Examples.SharedBorrows
import LeanDev.Examples.SharedBorrowMutate
import LeanDev.Examples.OptionMatch
import LeanDev.Examples.Swap
import LeanDev.Examples.PreciseReborrowShr
import LeanDev.Examples.PreciseReborrowMut
import LeanDev.Examples.BranchJoin
import LeanDev.Examples.LoopReborrow
import LeanDev.Examples.NestedLoop
import LeanDev.Examples.GetFst
import LeanDev.Examples.IdShr
import LeanDev.Examples.SharedReborrowSplit
import LeanDev.Examples.SharedReborrowNeeded
import LeanDev.Examples.SharedBorrowBug
import LeanDev.Examples.CompositeBorrowLoop
import LeanDev.Examples.EarlyReturnBranch
import LeanDev.Examples.MultiContinueLoop
import LeanDev.Examples.MultiRegionSig
import LeanDev.Examples.PostReorg
import LeanDev.Examples.PostReorgLoop
import LeanDev.Examples.PureValueLoop
import LeanDev.Examples.SharedBorrowLoop
import LeanDev.Examples.TwoPhaseBorrow
import LeanDev.Examples.UnsafeCastSumToPair
import LeanDev.Examples.UnsafeRawPtrAsMutFromMut
import LeanDev.Examples.UnsafeRawPtrAsRefFromRef
import LeanDev.Examples.UnsafeExternIntList
import LeanDev.Examples.UnsafeExternIntVec
import LeanDev.Examples.Lib.UnsafeCell
import LeanDev.Examples.UnsafeCellAndCell
import LeanDev.Examples.UnsafeRefCellAndRc
import LeanDev.Examples.UnsafeRc
import LeanDev.Examples.UnsafeAtomicAndMutex
import LeanDev.Examples.UnsafeSpawnAndScope
import LeanDev.Examples.UnsafeArc
import LeanDev.Examples.Lib.GhostKit
import LeanDev.Examples.OptionMutLoop
import LeanDev.Examples.UnsafeRefMut
import LeanDev.Examples.UnsafeMutexGuard
import LeanDev.Examples.UnsafeMutexGuardLoop
import LeanDev.Examples.NestedMutSwapAdequacy
import LeanDev.Examples.UnsafeVecMutRef
import LeanDev.Examples.OutlivesAndSharedRebor
import LeanDev.Examples.MutexIncr
import LeanDev.Examples.DagBorrows
import LeanDev.Examples.SplitProj
import LeanDev.Examples.GenericSafe
import LeanDev.Examples.MutexBorrowAdequacy
import LeanDev.Examples.GenericSafeAdequacyMemSwapBorrow
import LeanDev.Examples.GenericSafeAdequacyMemSwapShr
import LeanDev.Examples.NoPureShrCertRegression
import LeanDev.Examples.SumBorrowLoops
import LeanDev.Examples.StaticLifetimes
import LeanDev.Examples.PanicUnwind
import LeanDev.Examples.Aoc

namespace LeanDev.LLBC

def example1 : IO Unit := Example1.example1
def example_nested_bor_1 : IO Unit := ExampleNestedBor1.example_nested_bor_1
def example_nested_bor_2 : IO Unit := ExampleNestedBor2.example_nested_bor_2
def example_self_ref_bor : IO Unit := ExampleSelfRefBor.example_self_ref_bor
def example_ref_incr : IO Unit := RefIncr.example_ref_incr
def example_choose : IO Unit := Choose.example_choose
def example_call_choose : IO Unit := CallChoose.example_call_choose
def example_nested_mut_bor : IO Unit := NestedMutBor.example_nested_mut_bor
def example_shared_borrows : IO Unit := SharedBorrows.example_shared_borrows
def example_shared_borrow_mutate : IO Unit := SharedBorrowMutate.example_shared_borrow_mutate
def example_option_match : IO Unit := OptionMatch.example_option_match
def example_swap : IO Unit := Swap.example_swap
def example_precise_reborrow_shr : IO Unit := PreciseReborrowShr.example_precise_reborrow_shr
def example_precise_reborrow_mut : IO Unit := PreciseReborrowMut.example_precise_reborrow_mut
def example_branch_join : IO Unit := BranchJoin.example_branch_join
def example_loop_reborrow : IO Unit := LoopReborrow.example_loop_reborrow
def example_nested_loop : IO Unit := NestedLoop.example_nested_loop
def example_get_fst : IO Unit := GetFst.example_get_fst
def example_id_shr : IO Unit := IdShr.example_id_shr
def example_shr_either_in_loop : IO Unit := LeanDev.Examples.SharedReborrowNeeded.example_shr_either_in_loop
def example_shared_borrow_bug : IO Unit := SharedBorrowBug.example_shared_borrow_bug
def example_composite_borrow_loop : IO Unit := CompositeBorrowLoop.example_composite_borrow_loop
def example_early_return_branch : IO Unit := EarlyReturnBranch.example_early_return_branch
def example_multi_continue_loop : IO Unit := MultiContinueLoop.example_multi_continue_loop
def example_multi_region_sig : IO Unit := MultiRegionSig.example_multi_region_sig
def example_post_reorg : IO Unit := PostReorg.example_post_reorg
def example_post_reorg_loop : IO Unit := PostReorgLoop.example_post_reorg_loop
def example_pure_value_loop : IO Unit := PureValueLoop.example_pure_value_loop
def example_shared_borrow_loop : IO Unit := SharedBorrowLoop.example_shared_borrow_loop
def example_two_phase_borrow : IO Unit := TwoPhaseBorrow.example_two_phase_borrow
def example_unsafe_cast_sum_to_pair : IO Unit := UnsafeCastSumToPair.example_unsafe_cast_sum_to_pair
def example_unsafe_raw_ptr_as_mut_from_mut : IO Unit := UnsafeRawPtrAsMutFromMut.example_unsafe_raw_ptr_as_mut_from_mut
def example_unsafe_raw_ptr_as_ref_from_ref : IO Unit := UnsafeRawPtrAsRefFromRef.example_unsafe_raw_ptr_as_ref_from_ref
def example_unsafe_extern_int_list : IO Unit := UnsafeExternIntList.example_unsafe_extern_int_list
def example_unsafe_extern_int_vec : IO Unit := UnsafeExternIntVec.example_unsafe_extern_int_vec
def example_unsafe_cell_and_cell : IO Unit := UnsafeCellAndCell.example_unsafe_cell_and_cell
def example_unsafe_refcell_and_rc : IO Unit := UnsafeRefCellAndRc.example_unsafe_refcell_and_rc
def example_unsafe_rc : IO Unit := UnsafeRc.example_unsafe_rc
def example_unsafe_atomic_and_mutex : IO Unit := UnsafeAtomicAndMutex.example_unsafe_atomic_and_mutex
def example_unsafe_spawn_and_scope : IO Unit := UnsafeSpawnAndScope.example_unsafe_spawn_and_scope
def example_unsafe_arc : IO Unit := UnsafeArc.example_unsafe_arc
def example_option_mut_loop : IO Unit := OptionMutLoop.example_option_mut_loop
def example_unsafe_refmut : IO Unit := UnsafeRefMut.example_unsafe_refmut
def example_unsafe_mutex_guard : IO Unit := UnsafeMutexGuard.example_unsafe_mutex_guard
def example_unsafe_mutex_guard_loop : IO Unit := UnsafeMutexGuardLoop.example_unsafe_mutex_guard_loop
def example_mutex_incr : IO Unit := MutexIncr.example_mutex_incr
def example_no_pure_shr_cert_regression : IO Unit :=
  NoPureShrCertRegression.example_no_pure_shr_cert_regression
def example_sum_borrow_loops : IO Unit := SumBorrowLoops.example_sum_borrow_loops
def example_static_lifetimes : IO Unit := StaticLifetimes.example_static_lifetimes
def example_panic_unwind : IO Unit := PanicUnwind.example_panic_unwind
def example_aoc : IO Unit := Aoc.example_aoc

def runAllExamples : IO Unit := do
  example1
  example_nested_bor_1
  example_nested_bor_2
  example_self_ref_bor
  example_ref_incr
  example_choose
  example_call_choose
  example_nested_mut_bor
  example_shared_borrows
  example_shared_borrow_mutate
  example_option_match
  example_swap
  example_precise_reborrow_shr
  example_precise_reborrow_mut
  example_branch_join
  example_loop_reborrow
  example_nested_loop
  example_get_fst
  example_id_shr
  example_shr_either_in_loop
  example_shared_borrow_bug
  example_composite_borrow_loop
  example_early_return_branch
  example_multi_continue_loop
  example_multi_region_sig
  example_post_reorg
  example_post_reorg_loop
  example_pure_value_loop
  example_shared_borrow_loop
  example_two_phase_borrow
  example_unsafe_cast_sum_to_pair
  example_unsafe_raw_ptr_as_mut_from_mut
  example_unsafe_raw_ptr_as_ref_from_ref
  example_unsafe_extern_int_list
  example_unsafe_extern_int_vec
  example_unsafe_cell_and_cell
  example_unsafe_refcell_and_rc
  example_unsafe_rc
  example_unsafe_atomic_and_mutex
  example_unsafe_spawn_and_scope
  example_unsafe_arc
  example_option_mut_loop
  example_unsafe_refmut
  example_unsafe_mutex_guard
  example_unsafe_mutex_guard_loop
  example_mutex_incr
  example_no_pure_shr_cert_regression
  example_sum_borrow_loops
  example_static_lifetimes
  example_panic_unwind
  example_aoc

#eval runAllExamples

/-- Combined end-to-end Iris `.NotStuck` adequacy theorem across all 170 closed `PL` entry points (169 borrow-checked compiled `LLBC` programs: 63 Stage 1a + 27 unconditional Stage 1b/2a/2b + 50 Stage 3/3b/4 generic adequacy + 2 Stage 3b-2 borrow-generalized `mem::swap` adequacy + 4 first-class `'static` lifetime adequacy + 15 `panic=unwind` / `catch_unwind` / `abort` flagship adequacy + 8 Advent of Code verified benchmarks [`IntArith` + 7 AoC entry points over generic `Vec`/`VecDeque`]; plus 1 direct `PL`-level Iris adequacy client `MutexBorrowAdequacy.mutex_borrow_swap_adequate` composing the borrow-generalized `Mutex<&'2 mut Int>` `LWP` specs). -/
theorem all_examples_main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState Example1.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState ExampleNestedBor1.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState ExampleNestedBor2.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState ExampleSelfRefBor.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState RefIncr.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState Choose.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState CallChoose.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState NestedMutBor.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState SharedBorrows.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState SharedBorrowMutate.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState OptionMatch.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState Swap.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState PreciseReborrowShr.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState PreciseReborrowMut.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState BranchJoin.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState LoopReborrow.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState NestedLoop.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState GetFst.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState IdShr.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState LeanDev.Examples.SharedReborrowNeeded.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState SharedBorrowBug.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState CompositeBorrowLoop.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState EarlyReturnBranch.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState MultiContinueLoop.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState MultiRegionSig.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState PostReorg.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState PostReorgLoop.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState PureValueLoop.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState SharedBorrowLoop.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState TwoPhaseBorrow.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLProgRtState UnsafeCastSumToPair.linkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLProgRtState UnsafeRawPtrAsMutFromMut.linkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLProgRtState UnsafeRawPtrAsRefFromRef.linkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLProgRtState UnsafeExternIntList.linkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLProgRtState UnsafeExternIntVec.linkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLProgRtState UnsafeCellAndCell.PartA.linkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 84)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_alias_same" [])
      (initPLProgRtState UnsafeCellAndCell.PartB.linkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 20)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_alias_diff" [])
      (initPLProgRtState UnsafeCellAndCell.PartB.linkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 10)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_refcell" [])
      (initPLProgRtState UnsafeRefCellAndRc.linkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 178)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_rc_cell" [])
      (initPLProgRtState UnsafeRc.RcCellDemo.linkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cell_rc" [])
      (initPLProgRtState UnsafeRc.CellRcDemo.linkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 106)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "atomic_main" [])
      (initPLProgRtState UnsafeAtomicAndMutex.atomicLinkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "mutex_main" [])
      (initPLProgRtState UnsafeAtomicAndMutex.mutexLinkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "detached_spawn_main" [])
      (initPLProgRtState UnsafeSpawnAndScope.detachedLinkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "joinable_spawn_main" [])
      (initPLProgRtState UnsafeSpawnAndScope.joinableLinkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "scope_mutex_main" [])
      (initPLProgRtState UnsafeSpawnAndScope.scopeMutexLinkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "arc_mutex_joinable_main" [])
      (initPLProgRtState UnsafeArc.amjLinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 130)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "arc_mutex_detached_main" [])
      (initPLProgRtState UnsafeArc.amdLinkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "arc_atomic_spawn_main" [])
      (initPLProgRtState UnsafeArc.aaLinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "arc_mutex_cell_main" [])
      (initPLProgRtState UnsafeArc.mcLinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState OptionMutLoop.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_refmut" [])
      (initPLProgRtState UnsafeRefMut.refMutLinkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "forget_refmut_main" [])
      (initPLProgRtState UnsafeRefMut.refMutLinkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "mutex_guard_main" [])
      (initPLProgRtState UnsafeMutexGuard.mgLinkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "forget_guard_main" [])
      (initPLProgRtState UnsafeMutexGuard.mgLinkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "arc_mutex_guard_spawn_main" [])
      (initPLProgRtState UnsafeMutexGuard.amgLinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 130)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "loop_guard_main" [])
      (initPLProgRtState UnsafeMutexGuardLoop.loopMgLinkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) ∧
    (∀ c : Bool,
      _root_.Iris.ProgramLogic.adequate .NotStuck
        (PL.Iris.Expr.call NestedMutSwap.mainJoinNestedMutDecl.name
          [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
        (initPLProgRtState (PL.compileProg NestedMutSwap.joinNestedMutProg))
        (fun v _ => v = .val [.lit (.int 20)])) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call NestedMutSwap.mainLeakDecl.name [])
      (initPLProgRtState NestedMutSwap.Adequacy.boxLeakLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 11)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call NestedMutSwap.mainLeakDirectDecl.name [])
      (initPLProgRtState NestedMutSwap.Adequacy.boxLeakLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call NestedMutSwap.mainSwapInnerDecl.name [])
      (initPLProgRtState (PL.compileProg NestedMutSwap.swapInnerProg))
      (fun v _ => v = .val [.lit (.int 11)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call NestedMutSwap.mainReborPairSetDecl.name [])
      (initPLProgRtState (PL.compileProg NestedMutSwap.reborPairSetProg))
      (fun v _ => v = .val [.lit (.int 120)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call NestedMutSwap.mainIdNestedDecl.name [])
      (initPLProgRtState (PL.compileProg NestedMutSwap.idNestedProg))
      (fun v _ => v = .val [.lit (.int 40)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call NestedMutSwap.mainReborPairSwapTupleDecl.name [])
      (initPLProgRtState (PL.compileProg NestedMutSwap.reborPairSwapTupleProg))
      (fun v _ => v = .val [.lit (.int 32)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call NestedMutSwap.mainReborPairSwapDecl.name [])
      (initPLProgRtState (PL.compileProg NestedMutSwap.reborPairSwapProg))
      (fun v _ => v = .val [.lit (.int 32)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call NestedMutSwap.mainGetUnchangedDecl.name [])
      (initPLProgRtState (PL.compileProg NestedMutSwap.getProg))
      (fun v _ => v = .val [.lit (.int 20)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call NestedMutSwap.mainGetReplacedDecl.name [])
      (initPLProgRtState (PL.compileProg NestedMutSwap.getProg))
      (fun v _ => v = .val [.lit (.int 12)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_push_mutate_free" [])
      (initPLProgRtState UnsafeVecMutRef.vecMutRefLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 147)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_push_mutate_forget" [])
      (initPLProgRtState UnsafeVecMutRef.vecMutRefLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rebor_shr" [])
      (LLBCSharp.initPLRtState LeanDev.Examples.OutlivesAndSharedRebor.reborShrProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rebor_shr3" [])
      (LLBCSharp.initPLRtState LeanDev.Examples.OutlivesAndSharedRebor.reborShr3Prog)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rebor_shr_pair" [])
      (LLBCSharp.initPLRtState LeanDev.Examples.OutlivesAndSharedRebor.reborShrPairProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_incr" [])
      (initPLProgRtState MutexIncr.mutexIncrLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 12)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_outlives_true" [])
      (initPLProgRtState (PL.compileProg DagBorrows.chooseOutlivesProg))
      (fun v _ => v = .val [.lit (.int 119)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_outlives_false" [])
      (initPLProgRtState (PL.compileProg DagBorrows.chooseOutlivesProg))
      (fun v _ => v = .val [.lit (.int 109)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_second_outlives" [])
      (initPLProgRtState (PL.compileProg DagBorrows.outlivesOkProg))
      (fun v _ => v = .val [.lit (.int 110)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2" [])
      (initPLProgRtState (PL.compileProg DagBorrows.fMut2Prog))
      (fun v _ => v = .val [.lit (.int 33)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rebor_multi_inner" [])
      (initPLProgRtState (PL.compileProg DagBorrows.idPairMutProg))
      (fun v _ => v = .val [.lit (.int 30)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_overwritten_outlives" [])
      (initPLProgRtState (PL.compileProg DagBorrows.overwrittenOutlivesProg))
      (fun v _ => v = .val [.lit (.int 114)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_noop_nested_inner" [])
      (initPLProgRtState (PL.compileProg DagBorrows.noopInnerProg))
      (fun v _ => v = .val [.lit (.int 31)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_split_proj_true" [])
      (initPLProgRtState (PL.compileProg SplitProj.eitherMutProg))
      (fun v _ => v = .val [.lit (.int 120)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_split_proj_false" [])
      (initPLProgRtState (PL.compileProg SplitProj.eitherMutProg))
      (fun v _ => v = .val [.lit (.int 210)]) ∧
    (∀ c : Bool, _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_split_proj" [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      (initPLProgRtState (PL.compileProg SplitProj.eitherMutProg))
      (fun v _ => v = .val [.lit (.int (if c then 120 else 210))])) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair2_split" [])
      (initPLProgRtState SplitProj.pair2LinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 300)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_int" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainIdIntLinkedProg GenericSafe.f_sem_id_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_int" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainSwapIntLinkedProg GenericSafe.f_sem_swap_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 100)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mut_int" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainSwapMutIntLinkedProg GenericSafe.f_sem_swap_mut_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 100)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_int" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainFMut2IntLinkedProg GenericSafe.f_sem_fmut2_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_mut_int" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainFMut2MutIntLinkedProg GenericSafe.f_sem_fmut2_mut_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_int" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainChooseIntLinkedProg GenericSafe.f_sem_choose_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mut_int" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainChooseMutIntLinkedProg GenericSafe.f_sem_choose_mut_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mut_int" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainIdMutIntLinkedProg GenericSafe.f_sem_id_mut).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_cell" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainIdCellLinkedProg GenericSafe.f_sem_id_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_cell" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainSwapCellLinkedProg GenericSafe.f_sem_swap_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_cell" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainFMut2CellLinkedProg GenericSafe.f_sem_fmut2_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_cell" [])
      (initPLProgRtState (GenericSafeAdequacyPure.mainChooseCellLinkedProg GenericSafe.f_sem_choose_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 77)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mutex" [])
      (initPLProgRtState (GenericSafeAdequacyMutex.mainIdMutexLP GenericSafe.fSemIdMutex).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mutex_guard" [])
      (initPLProgRtState (GenericSafeAdequacyMutex.mainIdMutexGuardLP GenericSafe.fSemIdMutexGuard).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mutex" [])
      (initPLProgRtState (GenericSafeAdequacyMutex.mainSwapMutexLP GenericSafe.fSemSwapMutex).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_mutex" [])
      (initPLProgRtState (GenericSafeAdequacyMutex.mainFMut2MutexLP GenericSafe.fSemFMut2Mutex).toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mutex" [])
      (initPLProgRtState (GenericSafeAdequacyMutex.mainChooseMutexLP GenericSafe.fSemChooseMutex).toPLProg)
      (fun v _ => v = .val [.lit (.int 77)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_int" [])
      (initPLProgRtState (GenericSafeAdequacyMutex.mainSwapViaGuardsIntLP GenericSafe.f_sem_svg_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_cell" [])
      (initPLProgRtState (GenericSafeAdequacyMutex.mainSwapViaGuardsCellLP GenericSafe.f_sem_svg_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_via_guards_mutex" [])
      (initPLProgRtState (GenericSafeAdequacyMutex.mainSwapViaGuardsMutexLP GenericSafe.f_sem_svg_mutex).toPLProg)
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
      (initPLProgRtState (GenericSafeAdequacyBoxLeak.mainLeakAndSwapIntLinkedProg GenericSafe.f_sem_las_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_leak_and_swap_cell" [])
      (initPLProgRtState (GenericSafeAdequacyBoxLeak.mainLeakAndSwapCellLinkedProg GenericSafe.f_sem_las_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_mutex_borrow_swap" [])
      (initPLProgRtState MutexBorrowAdequacy.mutexBorrowSwapPLProg)
      (fun v _ => v = .val [.lit (.int 57)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_shr_int" [])
      (initPLProgRtState (GenericSafe.mainSwapShrIntLinkedProg GenericSafe.f_sem_swap_shr_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 300)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_shr_int" [])
      (initPLProgRtState (GenericSafe.mainChooseShrIntLinkedProg GenericSafe.f_sem_choose_shr_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_shr_int" [])
      (initPLProgRtState (GenericSafe.mainFMut2ShrIntLinkedProg GenericSafe.f_sem_fmut2_shr_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_mem_swap_mut_int" [])
      (initPLProgRtState GenericSafeMemSwapBorrow.mainMemSwapMutIntLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 57)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_mem_swap_shr_int" [])
      (initPLProgRtState GenericSafeMemSwapShr.mainMemSwapShrIntLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 57)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_no_pure_shr_cert" [])
      (initPLProgRtState NoPureShrCertRegression.noPureShrCertLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_mutex_impure_region" [])
      (initPLProgRtState NoPureShrCertRegression.mutexImpureLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 52)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_copy_int" [])
      (initPLProgRtState GenericSafePolyShowcase.dupCopyIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_copy_pair" [])
      (initPLProgRtState GenericSafePolyShowcase.dupCopyPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 64)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_shr_int" [])
      (initPLProgRtState GenericSafePolyShowcase.dupShrIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_dup_shr_cell" [])
      (initPLProgRtState GenericSafePolyShowcase.dupShrCellLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_int_cell" [])
      (initPLProgRtState GenericSafePolyShowcase.pairSwapIntCellLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 52)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_opt_shr2" [])
      (initPLProgRtState GenericSafePolyShowcase.pairSwapOptShr2LP.toPLProg)
      (fun v _ => v = .val [.lit (.int 73)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_opt_shr_int" [])
      (initPLProgRtState GenericSafeCompose.mainIdTwiceOptShrIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 77)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_cell" [])
      (initPLProgRtState GenericSafeCompose.mainIdTwiceCellLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_mutex_guard" [])
      (initPLProgRtState GenericSafeCompose.mainIdTwiceMutexGuardLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 65)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_same_mut_pair" [])
      (initPLProgRtState GenericSafe.idSameMutPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 300)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_rep_mut_triple" [])
      (initPLProgRtState GenericSafe.idRepMutTripleLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 600)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_same_mut_pair" [])
      (initPLProgRtState GenericSafe.swapSameMutPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 1000)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_same_mut_pair" [])
      (initPLProgRtState GenericSafe.chooseSameMutPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 330)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mixed_same_reg" [])
      (initPLProgRtState GenericSafe.swapMixedSameRegLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mixed_same_reg" [])
      (initPLProgRtState GenericSafe.chooseMixedSameRegLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_same_shr_pair" [])
      (initPLProgRtState GenericSafe.chooseSameShrPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_mut_pair" [])
      (initPLProgRtState GenericSafe.pairSwapMutPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_same_mut_pair" [])
      (initPLProgRtState GenericSafe.pairSwapSameMutPairLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 342)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_twice_mut_int" [])
      (initPLProgRtState GenericSafeComposeMut.mainIdTwiceMutIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_nested_mut_int" [])
      (initPLProgRtState GenericSafe.idNestedMutIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 40)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_pair_swap_nested_mut_int" [])
      (initPLProgRtState GenericSafe.pairSwapNestedMutIntLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 52)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState SumBorrowLoops.LocalOptionMut.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState SumBorrowLoops.ParamOptionMut.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState SumBorrowLoops.OptionShr.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState SumBorrowLoops.EitherTwoMut.prog) (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "static_box_leak_mut_main" [])
      (initPLProgRtState StaticLifetimes.sblmLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 52)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "static_mutex_freeze_main" [])
      (initPLProgRtState StaticLifetimes.smfLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "static_spawn_detached_main" [])
      (initPLProgRtState StaticLifetimes.ssdLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "static_poly_id_pair_swap_main" [])
      (initPLProgRtState StaticLifetimes.spLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cs1" [])
      (initPLProgRtState PanicUnwind.cs1LinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 43)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cs2" [])
      (initPLProgRtState PanicUnwind.cs2LinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 80)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cs3" [])
      (initPLProgRtState PanicUnwind.cs3LinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 100)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cs4" [])
      (initPLProgRtState PanicUnwind.cs4LinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 72)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "cs5a_main" [])
      (initPLProgRtState PanicUnwind.cs5aLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "cs5a_static_main" [])
      (initPLProgRtState PanicUnwind.cs5aStaticLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 100)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "cs5b_drop_main" [])
      (initPLProgRtState PanicUnwind.cs5bDropLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 50)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "cs5b_leak_main" [])
      (initPLProgRtState PanicUnwind.cs5bLeakLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cs6a" [])
      (initPLProgRtState PanicUnwind.cs6aLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cs6b" [])
      (initPLProgRtState PanicUnwind.cs6bLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cs6c" [])
      (initPLProgRtState PanicUnwind.cs6cLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cs6d" [])
      (initPLProgRtState PanicUnwind.cs6dLP.toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cs7" [])
      (initPLProgRtState PanicUnwind.cs7LinkedProg.toPLProg)
      (fun v _ => v = .eff .abort) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "cs8a_main" [])
      (initPLProgRtState PanicUnwind.cs8aLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 110)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_cs8b" [])
      (initPLProgRtState PanicUnwind.cs8bLinkedProg.toPLProg)
      (fun v _ => v = .eff .abort) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "int_arith_smoke" [])
      (initPLRtState Aoc.IntArith.intArithSmokeProg)
      (fun v _ => v = .val [.lit (.int 146)]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2018Day03.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2018Day03.Part1.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2024Day09.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2024Day09.Part2.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2024Day11.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2018Day09.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) ∧
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState Aoc2024Day18.linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) :=
  ⟨Example1.main_adequate,
   ExampleNestedBor1.main_adequate,
   ExampleNestedBor2.main_adequate,
   ExampleSelfRefBor.main_adequate,
   RefIncr.main_adequate,
   Choose.main_adequate,
   CallChoose.main_adequate,
   NestedMutBor.main_adequate,
   SharedBorrows.main_adequate,
   SharedBorrowMutate.main_adequate,
   OptionMatch.main_adequate,
   Swap.main_adequate,
   PreciseReborrowShr.main_adequate,
   PreciseReborrowMut.main_adequate,
   BranchJoin.main_adequate,
   LoopReborrow.main_adequate,
   NestedLoop.main_adequate,
   GetFst.main_adequate,
   IdShr.main_adequate,
   LeanDev.Examples.SharedReborrowNeeded.main_adequate,
   SharedBorrowBug.main_adequate,
   CompositeBorrowLoop.main_adequate,
   EarlyReturnBranch.main_adequate,
   MultiContinueLoop.main_adequate,
   MultiRegionSig.main_adequate,
   PostReorg.main_adequate,
   PostReorgLoop.main_adequate,
   PureValueLoop.main_adequate,
   SharedBorrowLoop.main_adequate,
   TwoPhaseBorrow.main_adequate,
   UnsafeCastSumToPair.main_adequate,
   UnsafeRawPtrAsMutFromMut.main_adequate,
   UnsafeRawPtrAsRefFromRef.main_adequate,
   UnsafeExternIntList.main_adequate,
   UnsafeExternIntVec.main_adequate,
   UnsafeCellAndCell.PartA.partA_main_adequate,
   UnsafeCellAndCell.PartB.alias_same_adequate,
   UnsafeCellAndCell.PartB.alias_diff_adequate,
   UnsafeRefCellAndRc.refcell_client_adequate,
   UnsafeRc.rc_cell_adequate,
   UnsafeRc.cell_rc_adequate,
   UnsafeAtomicAndMutex.atomic_main_adequate,
   UnsafeAtomicAndMutex.mutex_main_adequate,
   UnsafeSpawnAndScope.detached_spawn_adequate,
   UnsafeSpawnAndScope.joinable_spawn_adequate,
   UnsafeSpawnAndScope.scope_mutex_adequate,
   UnsafeArc.arc_mutex_joinable_adequate,
   UnsafeArc.arc_mutex_detached_adequate,
   UnsafeArc.arc_atomic_spawn_adequate,
   UnsafeArc.arc_mutex_cell_adequate,
   OptionMutLoop.main_adequate,
   UnsafeRefMut.refmut_client_adequate,
   UnsafeRefMut.forget_refmut_adequate,
   UnsafeMutexGuard.mutex_guard_main_adequate,
   UnsafeMutexGuard.forget_guard_adequate,
   UnsafeMutexGuard.arc_mutex_guard_spawn_adequate,
   UnsafeMutexGuardLoop.loop_guard_main_adequate,
   NestedMutSwap.Adequacy.main_join_nested_mut_adequate,
   NestedMutSwap.Adequacy.main_leak_adequate,
   NestedMutSwap.Adequacy.main_leak_direct_adequate,
   NestedMutSwap.Adequacy.main_swap_inner_adequate,
   NestedMutSwap.Adequacy.main_rebor_pair_set_adequate,
   NestedMutSwap.Adequacy.main_id_nested_adequate,
   NestedMutSwap.Adequacy.main_rebor_pair_swap_tuple_adequate,
   NestedMutSwap.Adequacy.main_rebor_pair_swap_adequate,
   NestedMutSwap.Adequacy.main_get_unchanged_adequate,
   NestedMutSwap.Adequacy.main_get_replaced_adequate,
   UnsafeVecMutRef.main_push_mutate_free_adequate,
   UnsafeVecMutRef.main_push_mutate_forget_adequate,
   LeanDev.Examples.OutlivesAndSharedRebor.main_rebor_shr_adequate,
   LeanDev.Examples.OutlivesAndSharedRebor.main_rebor_shr3_adequate,
   LeanDev.Examples.OutlivesAndSharedRebor.main_rebor_shr_pair_adequate,
   MutexIncr.main_incr_adequate,
   DagBorrows.main_choose_outlives_true_adequate,
   DagBorrows.main_choose_outlives_false_adequate,
   DagBorrows.main_id_second_outlives_adequate,
   DagBorrows.main_f_mut2_adequate,
   DagBorrows.main_rebor_multi_inner_adequate,
   DagBorrows.main_overwritten_outlives_adequate,
   DagBorrows.main_noop_nested_inner_adequate,
   SplitProj.main_split_proj_true_adequate,
   SplitProj.main_split_proj_false_adequate,
   SplitProj.main_split_proj_adequate,
   SplitProj.main_pair2_split_adequate,
   GenericSafe.id_int_adequate,
   GenericSafe.swap_int_adequate,
   GenericSafe.swap_mut_int_adequate,
   GenericSafe.f_mut2_int_adequate,
   GenericSafe.f_mut2_mut_int_adequate,
   GenericSafe.choose_int_adequate,
   GenericSafe.choose_mut_int_adequate,
   GenericSafe.id_mut_int_adequate,
   GenericSafe.id_cell_adequate,
   GenericSafe.swap_cell_adequate,
   GenericSafe.f_mut2_cell_adequate,
   GenericSafe.choose_cell_adequate,
   GenericSafe.id_mutex_adequate,
   GenericSafe.id_mutex_guard_adequate,
   GenericSafe.swap_mutex_adequate,
   GenericSafe.f_mut2_mutex_adequate,
   GenericSafe.choose_mutex_adequate,
   GenericSafe.swap_via_guards_int_adequate,
   GenericSafe.swap_via_guards_cell_adequate,
   GenericSafe.swap_via_guards_mutex_adequate,
   GenericSafeMultiInst.id_mut_pair_adequate,
   GenericSafeAdequacyMulti.swap_mut_pair_adequate,
   GenericSafeAdequacyMulti2.choose_mut_pair_adequate,
   GenericSafeAdequacyMulti3.f_mut2_mut_pair_adequate,
   GenericSafe.leak_and_swap_int_adequate,
   GenericSafe.leak_and_swap_cell_adequate,
   MutexBorrowAdequacy.mutex_borrow_swap_adequate,
   GenericSafe.swap_shr_int_adequate,
   GenericSafe.choose_shr_int_adequate,
   GenericSafe.f_mut2_shr_int_adequate,
   GenericSafeMemSwapBorrow.mem_swap_mut_int_adequate,
   GenericSafeMemSwapShr.mem_swap_shr_int_adequate,
   NoPureShrCertRegression.main_no_pure_shr_cert_adequate,
   NoPureShrCertRegression.main_mutex_impure_region_adequate,
   GenericSafePolyShowcase.dup_copy_int_adequate,
   GenericSafePolyShowcase.dup_copy_pair_adequate,
   GenericSafePolyShowcase.dup_shr_int_adequate,
   GenericSafePolyShowcase.dup_shr_cell_adequate,
   GenericSafePolyShowcase.pair_swap_int_cell_adequate,
   GenericSafePolyShowcase.pair_swap_opt_shr2_adequate,
   GenericSafeCompose.id_twice_opt_shr_int_adequate,
   GenericSafeCompose.id_twice_cell_adequate,
   GenericSafeCompose.id_twice_mutex_guard_adequate,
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
   GenericSafeMutInT.pair_swap_nested_mut_int_adequate,
   SumBorrowLoops.main_local_option_mut_loop_adequate,
   SumBorrowLoops.main_param_option_mut_early_break_adequate,
   SumBorrowLoops.main_option_shr_loop_adequate,
   SumBorrowLoops.main_either_two_mut_loop_adequate,
   StaticLifetimes.static_box_leak_mut_adequate,
   StaticLifetimes.static_mutex_freeze_adequate,
   StaticLifetimes.static_spawn_detached_adequate,
   StaticLifetimes.static_poly_id_pair_swap_adequate,
   PanicUnwind.cs1_multi_frame_mut_unwind_adequate,
   PanicUnwind.cs2_nested_mut_unwind_adequate,
   PanicUnwind.cs3_dag_outlives_retarget_unwind_adequate,
   PanicUnwind.cs4_catch_unwind_mut_ret_adequate,
   PanicUnwind.cs5a_mutex_unwind_drop_adequate,
   PanicUnwind.cs5a_static_mutex_unwind_drop_adequate,
   PanicUnwind.cs5b_refcell_unwind_drop_adequate,
   PanicUnwind.cs5b_refcell_leak_caught_double_borrow_adequate,
   PanicUnwind.cs6a_run_guarded_mut_int_adequate,
   PanicUnwind.cs6b_run_guarded2_pair_mut_adequate,
   PanicUnwind.cs6c_run_guarded_mut_t_int_adequate,
   PanicUnwind.cs6d_run_guarded_nested_mut_adequate,
   PanicUnwind.cs7_abort_bypasses_catch_unwind_adequate,
   PanicUnwind.cs8a_custom_unwind_vec_loop_adequate,
   PanicUnwind.cs8b_double_panic_abort_adequate,
   Aoc.IntArith.int_arith_smoke_adequate,
   Aoc2018Day03.main_aoc2018_day03_part2_adequate,
   Aoc2018Day03.Part1.main_aoc2018_day03_part1_adequate,
   Aoc2024Day09.main_aoc2024_day09_part1_adequate,
   Aoc2024Day09.Part2.main_aoc2024_day09_part2_adequate,
   Aoc2024Day11.main_aoc2024_day11_adequate,
   Aoc2018Day09.main_aoc2018_day09_adequate,
   Aoc2024Day18.main_aoc2024_day18_adequate⟩

#print axioms all_examples_main_adequate

end LeanDev.LLBC
