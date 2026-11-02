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

#eval runAllExamples

/-- Combined adequacy theorem across all 19 example programs. -/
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
    ProgAdequate IdShr.prog :=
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
   IdShr.prog_adequacy⟩

#print axioms all_examples_adequate

end LeanDev.LLBC
