import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.Translation
import LeanDev.Adequacy

namespace LeanDev.LLBCSharp

/-! ## End-to-End Adequacy of Borrow-Checked Programs

The theorems below connect the computable borrow checker (`checkBorrowChecks` →
`borrowChecks_of_checkBorrowChecks` in `LeanDev.Examples.Utils.BorrowCheck`) to the
`ProgAdequate` soundness statement of `LeanDev.Adequacy`. They are kept in a separate module so that
the executable borrow checker itself only depends on the `LeanDev.LLBCSharp.Basic.*` semantics. -/

/-- End-to-end adequacy theorem for a program with borrow-checked functions. -/
theorem progAdequate_of_borrowChecks {prog : LeanDev.LLBC.Prog}
    (hbc : ∀ fd' ∈ toSymbolic prog, BorrowChecks (toSymbolic prog) fd') :
    LeanDev.ProgAdequate prog :=
  LeanDev.progAdequate_of_borrowChecks hbc

theorem progAdequate_singleton {fd : LeanDev.LLBC.FunDecl}
    (hbc : BorrowChecks (toSymbolic [fd]) (toSymbolic fd)) :
    LeanDev.ProgAdequate [fd] :=
  progAdequate_of_borrowChecks (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_singleton] at hmem
    subst hmem
    exact hbc)

theorem progAdequate_pair {fd₁ fd₂ : LeanDev.LLBC.FunDecl}
    (h₁ : BorrowChecks (toSymbolic [fd₁, fd₂]) (toSymbolic fd₁))
    (h₂ : BorrowChecks (toSymbolic [fd₁, fd₂]) (toSymbolic fd₂)) :
    LeanDev.ProgAdequate [fd₁, fd₂] :=
  progAdequate_of_borrowChecks (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact h₁
    · exact h₂)

theorem progAdequate_triple {fd₁ fd₂ fd₃ : LeanDev.LLBC.FunDecl}
    (h₁ : BorrowChecks (toSymbolic [fd₁, fd₂, fd₃]) (toSymbolic fd₁))
    (h₂ : BorrowChecks (toSymbolic [fd₁, fd₂, fd₃]) (toSymbolic fd₂))
    (h₃ : BorrowChecks (toSymbolic [fd₁, fd₂, fd₃]) (toSymbolic fd₃)) :
    LeanDev.ProgAdequate [fd₁, fd₂, fd₃] :=
  progAdequate_of_borrowChecks (by
    intro fd' hmem
    simp only [toSymbolic_prog_eq, toSymbolicProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact h₁
    · exact h₂
    · exact h₃)

end LeanDev.LLBCSharp
