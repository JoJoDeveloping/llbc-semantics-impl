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

#eval runAllExamples

/-- Combined adequacy theorem across all 29 example programs. -/
theorem all_examples_adequate :
    ProgAdequate Example1.prog ∧
    ProgAdequate ExampleNestedBor1.prog ∧
    ProgAdequate ExampleNestedBor2.prog ∧
    ProgAdequate ExampleSelfRefBor.prog ∧
    ProgAdequate RefIncr.prog ∧
    ProgAdequate Choose.prog ∧
    ProgAdequate CallChoose.prog ∧
    ProgAdequate NestedMutBor.prog ∧
    ProgAdequate SharedBorrows.prog ∧
    ProgAdequate SharedBorrowMutate.prog ∧
    ProgAdequate OptionMatch.prog ∧
    ProgAdequate Swap.prog ∧
    ProgAdequate PreciseReborrowShr.prog ∧
    ProgAdequate PreciseReborrowMut.prog ∧
    ProgAdequate BranchJoin.prog ∧
    ProgAdequate LoopReborrow.prog ∧
    ProgAdequate NestedLoop.prog ∧
    ProgAdequate GetFst.prog ∧
    ProgAdequate IdShr.prog ∧
    ProgAdequate SharedBorrowBug.prog ∧
    ProgAdequate CompositeBorrowLoop.prog ∧
    ProgAdequate EarlyReturnBranch.prog ∧
    ProgAdequate MultiContinueLoop.prog ∧
    ProgAdequate MultiRegionSig.prog ∧
    ProgAdequate PostReorg.prog ∧
    ProgAdequate PostReorgLoop.prog ∧
    ProgAdequate PureValueLoop.prog ∧
    ProgAdequate SharedBorrowLoop.prog ∧
    ProgAdequate TwoPhaseBorrow.prog :=
  ⟨Example1.prog_adequacy,
   ExampleNestedBor1.prog_adequacy,
   ExampleNestedBor2.prog_adequacy,
   ExampleSelfRefBor.prog_adequacy,
   RefIncr.prog_adequacy,
   Choose.prog_adequacy,
   CallChoose.prog_adequacy,
   NestedMutBor.prog_adequacy,
   SharedBorrows.prog_adequacy,
   SharedBorrowMutate.prog_adequacy,
   OptionMatch.prog_adequacy,
   Swap.prog_adequacy,
   PreciseReborrowShr.prog_adequacy,
   PreciseReborrowMut.prog_adequacy,
   BranchJoin.prog_adequacy,
   LoopReborrow.prog_adequacy,
   NestedLoop.prog_adequacy,
   GetFst.prog_adequacy,
   IdShr.prog_adequacy,
   SharedBorrowBug.prog_adequacy,
   CompositeBorrowLoop.prog_adequacy,
   EarlyReturnBranch.prog_adequacy,
   MultiContinueLoop.prog_adequacy,
   MultiRegionSig.prog_adequacy,
   PostReorg.prog_adequacy,
   PostReorgLoop.prog_adequacy,
   PureValueLoop.prog_adequacy,
   SharedBorrowLoop.prog_adequacy,
   TwoPhaseBorrow.prog_adequacy⟩

#print axioms all_examples_adequate

/-- Combined HLLC soundness theorem across all 29 example programs:
for every function in every example, there exists a translated HLLC function that satisfies `BorrowChecksHLLC`. -/
theorem all_examples_borrowChecksHLLC :
    (∀ fd ∈ LLBCSharp.toSymbolic Example1.prog, ∃ fd_hllc ∈ Example1.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic Example1.prog) Example1.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic ExampleNestedBor1.prog, ∃ fd_hllc ∈ ExampleNestedBor1.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic ExampleNestedBor1.prog) ExampleNestedBor1.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic ExampleNestedBor2.prog, ∃ fd_hllc ∈ ExampleNestedBor2.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic ExampleNestedBor2.prog) ExampleNestedBor2.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic ExampleSelfRefBor.prog, ∃ fd_hllc ∈ ExampleSelfRefBor.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic ExampleSelfRefBor.prog) ExampleSelfRefBor.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic RefIncr.prog, ∃ fd_hllc ∈ RefIncr.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic RefIncr.prog) RefIncr.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic Choose.prog, ∃ fd_hllc ∈ Choose.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic Choose.prog) Choose.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic CallChoose.prog, ∃ fd_hllc ∈ CallChoose.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic CallChoose.prog) CallChoose.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic NestedMutBor.prog, ∃ fd_hllc ∈ NestedMutBor.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic NestedMutBor.prog) NestedMutBor.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic SharedBorrows.prog, ∃ fd_hllc ∈ SharedBorrows.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic SharedBorrows.prog) SharedBorrows.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic SharedBorrowMutate.prog, ∃ fd_hllc ∈ SharedBorrowMutate.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic SharedBorrowMutate.prog) SharedBorrowMutate.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic OptionMatch.prog, ∃ fd_hllc ∈ OptionMatch.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic OptionMatch.prog) OptionMatch.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic Swap.prog, ∃ fd_hllc ∈ Swap.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic Swap.prog) Swap.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic PreciseReborrowShr.prog, ∃ fd_hllc ∈ PreciseReborrowShr.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic PreciseReborrowShr.prog) PreciseReborrowShr.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic PreciseReborrowMut.prog, ∃ fd_hllc ∈ PreciseReborrowMut.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic PreciseReborrowMut.prog) PreciseReborrowMut.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic BranchJoin.prog, ∃ fd_hllc ∈ BranchJoin.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic BranchJoin.prog) BranchJoin.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic LoopReborrow.prog, ∃ fd_hllc ∈ LoopReborrow.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic LoopReborrow.prog) LoopReborrow.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic NestedLoop.prog, ∃ fd_hllc ∈ NestedLoop.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic NestedLoop.prog) NestedLoop.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic GetFst.prog, ∃ fd_hllc ∈ GetFst.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic GetFst.prog) GetFst.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic IdShr.prog, ∃ fd_hllc ∈ IdShr.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic IdShr.prog) IdShr.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic SharedBorrowBug.prog, ∃ fd_hllc ∈ SharedBorrowBug.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic SharedBorrowBug.prog) SharedBorrowBug.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic CompositeBorrowLoop.prog, ∃ fd_hllc ∈ CompositeBorrowLoop.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic CompositeBorrowLoop.prog) CompositeBorrowLoop.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic EarlyReturnBranch.prog, ∃ fd_hllc ∈ EarlyReturnBranch.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic EarlyReturnBranch.prog) EarlyReturnBranch.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic MultiContinueLoop.prog, ∃ fd_hllc ∈ MultiContinueLoop.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic MultiContinueLoop.prog) MultiContinueLoop.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic MultiRegionSig.prog, ∃ fd_hllc ∈ MultiRegionSig.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic MultiRegionSig.prog) MultiRegionSig.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic PostReorg.prog, ∃ fd_hllc ∈ PostReorg.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic PostReorg.prog) PostReorg.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic PostReorgLoop.prog, ∃ fd_hllc ∈ PostReorgLoop.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic PostReorgLoop.prog) PostReorgLoop.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic PureValueLoop.prog, ∃ fd_hllc ∈ PureValueLoop.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic PureValueLoop.prog) PureValueLoop.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic SharedBorrowLoop.prog, ∃ fd_hllc ∈ SharedBorrowLoop.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic SharedBorrowLoop.prog) SharedBorrowLoop.prog_hllc_raw fd fd_hllc) ∧
    (∀ fd ∈ LLBCSharp.toSymbolic TwoPhaseBorrow.prog, ∃ fd_hllc ∈ TwoPhaseBorrow.prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolic TwoPhaseBorrow.prog) TwoPhaseBorrow.prog_hllc_raw fd fd_hllc) :=
  ⟨Example1.prog_borrowChecksHLLC,
   ExampleNestedBor1.prog_borrowChecksHLLC,
   ExampleNestedBor2.prog_borrowChecksHLLC,
   ExampleSelfRefBor.prog_borrowChecksHLLC,
   RefIncr.prog_borrowChecksHLLC,
   Choose.prog_borrowChecksHLLC,
   CallChoose.prog_borrowChecksHLLC,
   NestedMutBor.prog_borrowChecksHLLC,
   SharedBorrows.prog_borrowChecksHLLC,
   SharedBorrowMutate.prog_borrowChecksHLLC,
   OptionMatch.prog_borrowChecksHLLC,
   Swap.prog_borrowChecksHLLC,
   PreciseReborrowShr.prog_borrowChecksHLLC,
   PreciseReborrowMut.prog_borrowChecksHLLC,
   BranchJoin.prog_borrowChecksHLLC,
   LoopReborrow.prog_borrowChecksHLLC,
   NestedLoop.prog_borrowChecksHLLC,
   GetFst.prog_borrowChecksHLLC,
   IdShr.prog_borrowChecksHLLC,
   SharedBorrowBug.prog_borrowChecksHLLC,
   CompositeBorrowLoop.prog_borrowChecksHLLC,
   EarlyReturnBranch.prog_borrowChecksHLLC,
   MultiContinueLoop.prog_borrowChecksHLLC,
   MultiRegionSig.prog_borrowChecksHLLC,
   PostReorg.prog_borrowChecksHLLC,
   PostReorgLoop.prog_borrowChecksHLLC,
   PureValueLoop.prog_borrowChecksHLLC,
   SharedBorrowLoop.prog_borrowChecksHLLC,
   TwoPhaseBorrow.prog_borrowChecksHLLC⟩

#print axioms all_examples_borrowChecksHLLC

/-- Combined well-typedness theorem across all 29 example programs in HLLC. -/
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
    HLLC.ProgWellTyped SharedBorrowBug.prog_hllc ∧
    HLLC.ProgWellTyped CompositeBorrowLoop.prog_hllc ∧
    HLLC.ProgWellTyped EarlyReturnBranch.prog_hllc ∧
    HLLC.ProgWellTyped MultiContinueLoop.prog_hllc ∧
    HLLC.ProgWellTyped MultiRegionSig.prog_hllc ∧
    HLLC.ProgWellTyped PostReorg.prog_hllc ∧
    HLLC.ProgWellTyped PostReorgLoop.prog_hllc ∧
    HLLC.ProgWellTyped PureValueLoop.prog_hllc ∧
    HLLC.ProgWellTyped SharedBorrowLoop.prog_hllc ∧
    HLLC.ProgWellTyped TwoPhaseBorrow.prog_hllc :=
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
   SharedBorrowBug.prog_well_typed,
   CompositeBorrowLoop.prog_well_typed,
   EarlyReturnBranch.prog_well_typed,
   MultiContinueLoop.prog_well_typed,
   MultiRegionSig.prog_well_typed,
   PostReorg.prog_well_typed,
   PostReorgLoop.prog_well_typed,
   PureValueLoop.prog_well_typed,
   SharedBorrowLoop.prog_well_typed,
   TwoPhaseBorrow.prog_well_typed⟩

#print axioms all_examples_prog_well_typed

/-- Combined HLLC adequacy theorem (`ProgAdequateHLLC`) across all 29 example programs. -/
theorem all_examples_adequate_hllc :
    ProgAdequateHLLC Example1.prog Example1.prog_hllc ∧
    ProgAdequateHLLC ExampleNestedBor1.prog ExampleNestedBor1.prog_hllc ∧
    ProgAdequateHLLC ExampleNestedBor2.prog ExampleNestedBor2.prog_hllc ∧
    ProgAdequateHLLC ExampleSelfRefBor.prog ExampleSelfRefBor.prog_hllc ∧
    ProgAdequateHLLC RefIncr.prog RefIncr.prog_hllc ∧
    ProgAdequateHLLC Choose.prog Choose.prog_hllc ∧
    ProgAdequateHLLC CallChoose.prog CallChoose.prog_hllc ∧
    ProgAdequateHLLC NestedMutBor.prog NestedMutBor.prog_hllc ∧
    ProgAdequateHLLC SharedBorrows.prog SharedBorrows.prog_hllc ∧
    ProgAdequateHLLC SharedBorrowMutate.prog SharedBorrowMutate.prog_hllc ∧
    ProgAdequateHLLC OptionMatch.prog OptionMatch.prog_hllc ∧
    ProgAdequateHLLC Swap.prog Swap.prog_hllc ∧
    ProgAdequateHLLC PreciseReborrowShr.prog PreciseReborrowShr.prog_hllc ∧
    ProgAdequateHLLC PreciseReborrowMut.prog PreciseReborrowMut.prog_hllc ∧
    ProgAdequateHLLC BranchJoin.prog BranchJoin.prog_hllc ∧
    ProgAdequateHLLC LoopReborrow.prog LoopReborrow.prog_hllc ∧
    ProgAdequateHLLC NestedLoop.prog NestedLoop.prog_hllc ∧
    ProgAdequateHLLC GetFst.prog GetFst.prog_hllc ∧
    ProgAdequateHLLC IdShr.prog IdShr.prog_hllc ∧
    ProgAdequateHLLC SharedBorrowBug.prog SharedBorrowBug.prog_hllc ∧
    ProgAdequateHLLC CompositeBorrowLoop.prog CompositeBorrowLoop.prog_hllc ∧
    ProgAdequateHLLC EarlyReturnBranch.prog EarlyReturnBranch.prog_hllc ∧
    ProgAdequateHLLC MultiContinueLoop.prog MultiContinueLoop.prog_hllc ∧
    ProgAdequateHLLC MultiRegionSig.prog MultiRegionSig.prog_hllc ∧
    ProgAdequateHLLC PostReorg.prog PostReorg.prog_hllc ∧
    ProgAdequateHLLC PostReorgLoop.prog PostReorgLoop.prog_hllc ∧
    ProgAdequateHLLC PureValueLoop.prog PureValueLoop.prog_hllc ∧
    ProgAdequateHLLC SharedBorrowLoop.prog SharedBorrowLoop.prog_hllc ∧
    ProgAdequateHLLC TwoPhaseBorrow.prog TwoPhaseBorrow.prog_hllc :=
  ⟨Example1.prog_adequate_hllc,
   ExampleNestedBor1.prog_adequate_hllc,
   ExampleNestedBor2.prog_adequate_hllc,
   ExampleSelfRefBor.prog_adequate_hllc,
   RefIncr.prog_adequate_hllc,
   Choose.prog_adequate_hllc,
   CallChoose.prog_adequate_hllc,
   NestedMutBor.prog_adequate_hllc,
   SharedBorrows.prog_adequate_hllc,
   SharedBorrowMutate.prog_adequate_hllc,
   OptionMatch.prog_adequate_hllc,
   Swap.prog_adequate_hllc,
   PreciseReborrowShr.prog_adequate_hllc,
   PreciseReborrowMut.prog_adequate_hllc,
   BranchJoin.prog_adequate_hllc,
   LoopReborrow.prog_adequate_hllc,
   NestedLoop.prog_adequate_hllc,
   GetFst.prog_adequate_hllc,
   IdShr.prog_adequate_hllc,
   SharedBorrowBug.prog_adequate_hllc,
   CompositeBorrowLoop.prog_adequate_hllc,
   EarlyReturnBranch.prog_adequate_hllc,
   MultiContinueLoop.prog_adequate_hllc,
   MultiRegionSig.prog_adequate_hllc,
   PostReorg.prog_adequate_hllc,
   PostReorgLoop.prog_adequate_hllc,
   PureValueLoop.prog_adequate_hllc,
   SharedBorrowLoop.prog_adequate_hllc,
   TwoPhaseBorrow.prog_adequate_hllc⟩

#print axioms all_examples_adequate_hllc
#print axioms Choose.choose_prog_adequate_hllc

#print axioms Choose.choose_main_never_panics
#print axioms Choose.choose_end_to_end_safety

/-- Combined absence-of-panic theorem across all 13 panic examples stated on the compiled `PL` level. -/
theorem all_panic_examples_never_panic :
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg Choose.prog) n Choose.mainDecl.initPLState (PL.compileLLBCToPLStmt Choose.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg BranchJoin.prog) n BranchJoin.mainDecl.initPLState (PL.compileLLBCToPLStmt BranchJoin.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg CallChoose.prog) n CallChoose.mainDecl.initPLState (PL.compileLLBCToPLStmt CallChoose.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg GetFst.prog) n GetFst.mainDecl.initPLState (PL.compileLLBCToPLStmt GetFst.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg NestedLoop.prog) n NestedLoop.mainDecl.initPLState (PL.compileLLBCToPLStmt NestedLoop.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg NestedMutBor.prog) n NestedMutBor.mainDecl.initPLState (PL.compileLLBCToPLStmt NestedMutBor.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg OptionMatch.prog) n OptionMatch.mainDecl.initPLState (PL.compileLLBCToPLStmt OptionMatch.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg PreciseReborrowMut.prog) n PreciseReborrowMut.mainDecl.initPLState (PL.compileLLBCToPLStmt PreciseReborrowMut.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg PreciseReborrowShr.prog) n PreciseReborrowShr.mainDecl.initPLState (PL.compileLLBCToPLStmt PreciseReborrowShr.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg RefIncr.prog) n RefIncr.mainDecl.initPLState (PL.compileLLBCToPLStmt RefIncr.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg SharedBorrowBug.prog) n SharedBorrowBug.mainDecl.initPLState (PL.compileLLBCToPLStmt SharedBorrowBug.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg SharedBorrowMutate.prog) n SharedBorrowMutate.mainDecl.initPLState (PL.compileLLBCToPLStmt SharedBorrowMutate.mainDecl.body) (.done .panic Ω'_pl)) ∧
    (∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg Swap.prog) n Swap.mainDecl.initPLState (PL.compileLLBCToPLStmt Swap.mainDecl.body) (.done .panic Ω'_pl)) :=
  ⟨Choose.choose_main_never_panics,
   BranchJoin.main_never_panics,
   CallChoose.main_never_panics,
   GetFst.main_never_panics,
   NestedLoop.main_never_panics,
   NestedMutBor.main_never_panics,
   OptionMatch.main_never_panics,
   PreciseReborrowMut.main_never_panics,
   PreciseReborrowShr.main_never_panics,
   RefIncr.main_never_panics,
   SharedBorrowBug.main_never_panics,
   SharedBorrowMutate.main_never_panics,
   Swap.main_never_panics⟩

#print axioms all_panic_examples_never_panic
#print axioms IdShr.idShrDecl_safe_inhabited

end LeanDev.LLBC
