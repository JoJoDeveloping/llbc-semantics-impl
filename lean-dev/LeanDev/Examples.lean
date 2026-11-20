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

#eval runAllExamples

/-- Combined end-to-end Iris `.NotStuck` adequacy theorem for `main()` across all 33 example programs. -/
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
      (initPLProgRtState UnsafeRawPtrAsRefFromRef.linkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) :=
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
   UnsafeRawPtrAsRefFromRef.main_adequate⟩

#print axioms all_examples_main_adequate

/-- Combined well-typedness theorem across all 33 example programs in HLLC. -/
theorem all_examples_prog_well_typed :
    HLLC.ProgWellTyped Example1.prog_hllc ∧
    HLLC.ProgWellTyped ExampleNestedBor1.prog_hllc ∧
    HLLC.ProgWellTyped ExampleNestedBor2.prog_hllc ∧
    HLLC.ProgWellTyped ExampleSelfRefBor.prog_hllc ∧
    HLLC.ProgWellTyped RefIncr.prog_hllc ∧
    HLLC.ProgWellTyped Choose.prog_hllc ∧
    HLLC.ProgWellTyped CallChoose.prog_hllc ∧
    HLLC.ProgWellTyped NestedMutBor.prog_hllc ∧
    HLLC.ProgWellTyped SharedBorrows.prog_hllc ∧
    HLLC.ProgWellTyped SharedBorrowMutate.prog_hllc ∧
    HLLC.ProgWellTyped OptionMatch.prog_hllc ∧
    HLLC.ProgWellTyped Swap.prog_hllc ∧
    HLLC.ProgWellTyped PreciseReborrowShr.prog_hllc ∧
    HLLC.ProgWellTyped PreciseReborrowMut.prog_hllc ∧
    HLLC.ProgWellTyped BranchJoin.prog_hllc ∧
    HLLC.ProgWellTyped LoopReborrow.prog_hllc ∧
    HLLC.ProgWellTyped NestedLoop.prog_hllc ∧
    HLLC.ProgWellTyped GetFst.prog_hllc ∧
    HLLC.ProgWellTyped IdShr.prog_hllc ∧
    HLLC.ProgWellTyped LeanDev.Examples.SharedReborrowNeeded.prog_hllc ∧
    HLLC.ProgWellTyped SharedBorrowBug.prog_hllc ∧
    HLLC.ProgWellTyped CompositeBorrowLoop.prog_hllc ∧
    HLLC.ProgWellTyped EarlyReturnBranch.prog_hllc ∧
    HLLC.ProgWellTyped MultiContinueLoop.prog_hllc ∧
    HLLC.ProgWellTyped MultiRegionSig.prog_hllc ∧
    HLLC.ProgWellTyped PostReorg.prog_hllc ∧
    HLLC.ProgWellTyped PostReorgLoop.prog_hllc ∧
    HLLC.ProgWellTyped PureValueLoop.prog_hllc ∧
    HLLC.ProgWellTyped SharedBorrowLoop.prog_hllc ∧
    HLLC.ProgWellTyped TwoPhaseBorrow.prog_hllc ∧
    HLLC.ProgWellTyped UnsafeCastSumToPair.prog_hllc ∧
    HLLC.ProgWellTyped UnsafeRawPtrAsMutFromMut.prog_hllc ∧
    HLLC.ProgWellTyped UnsafeRawPtrAsRefFromRef.prog_hllc :=
  ⟨Example1.prog_well_typed,
   ExampleNestedBor1.prog_well_typed,
   ExampleNestedBor2.prog_well_typed,
   ExampleSelfRefBor.prog_well_typed,
   RefIncr.prog_well_typed,
   Choose.prog_well_typed,
   CallChoose.prog_well_typed,
   NestedMutBor.prog_well_typed,
   SharedBorrows.prog_well_typed,
   SharedBorrowMutate.prog_well_typed,
   OptionMatch.prog_well_typed,
   Swap.prog_well_typed,
   PreciseReborrowShr.prog_well_typed,
   PreciseReborrowMut.prog_well_typed,
   BranchJoin.prog_well_typed,
   LoopReborrow.prog_well_typed,
   NestedLoop.prog_well_typed,
   GetFst.prog_well_typed,
   IdShr.prog_well_typed,
   LeanDev.Examples.SharedReborrowNeeded.prog_well_typed,
   SharedBorrowBug.prog_well_typed,
   CompositeBorrowLoop.prog_well_typed,
   EarlyReturnBranch.prog_well_typed,
   MultiContinueLoop.prog_well_typed,
   MultiRegionSig.prog_well_typed,
   PostReorg.prog_well_typed,
   PostReorgLoop.prog_well_typed,
   PureValueLoop.prog_well_typed,
   SharedBorrowLoop.prog_well_typed,
   TwoPhaseBorrow.prog_well_typed,
   UnsafeCastSumToPair.prog_well_typed,
   UnsafeRawPtrAsMutFromMut.prog_well_typed,
   UnsafeRawPtrAsRefFromRef.prog_well_typed⟩

#print axioms all_examples_prog_well_typed

end LeanDev.LLBC
