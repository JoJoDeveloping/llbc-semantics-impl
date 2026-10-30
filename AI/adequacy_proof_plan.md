# Adequacy Proof Completion Plan

This document tracks the concrete tasks to eliminate all remaining `sorry`s, axiom bundles, and ad-hoc hypotheses in `lean-dev/LeanDev/LLBCSharp`, completing the paper adequacy proof.

## Checklist

### Phase 1: Quick Wins (`[P1-3]` & `substLoan` Commutation)
- [x] **1.1 (`[P1-3]`)**: Prove `Val.isPlainVal_of_hasNoBorrowsOrBot_of_hasNoLoansOrBorrows` in `LeanDev/LLBCSharp/ReorgPreservation.lean` and eliminate `(hnoIgn : ...)` from `Reorg.endAbstraction_toAbs_mem_of_noIgnored`, yielding an unconditional `Reorg.endAbstraction_toAbs_mem_holds` and discharging `ReorgEdgeCaseHyp.endAbstraction_toAbs_mem`.
- [x] **1.2**: Prove the `sorry` in `endSharedLoan_not_insideAbs_comm_substLoan` (`LeanDev/LLBCSharp/ReorgPreservation.lean:11519-11525`).

### Phase 2: State Well-Formedness (`State.WF` / `StateWF`) Architecture & Invariant Alignment
- [x] **2.0 (`StateWF.lean` specification)**: Create `LeanDev/LLBCSharp/StateWF.lean` stating `State.WF` (bundling `AllUniqueAbs`, `NoMixedLoans`, `UniqueSym`, `UniqueLoanMut`, `UniqueBorrowMut`) and the statements of all preservation theorems across `StateRel`, `Reorg`, `CopyVal`, `EvalOp`, `EvalRval`, `InitVars`, `PassArgs`, `DropVars`, `PopReturn`, and `StepEvalStmt`.
- [ ] **2.1 (Component preservation proofs)**: Prove the components of `StateRel.preserves_wf` (`preserves_allUniqueAbs`, `preserves_noMixedLoans`, `preserves_uniqueSym`, `preserves_uniqueLoanMut`, `preserves_uniqueBorrowMut`) and basic constructors (`empty`, `set_bot`, `erase`).
- [ ] **2.2 (Operational preservation proofs)**: Prove `Reorg.preserves_wf`, `CopyVal.preserves_wf`, `EvalOp.preserves_wf`, `EvalRval.preserves_wf`, `InitVars.preserves_wf`, `PassArgs.preserves_wf`, `DropVars.preserves_wf`, `PopReturn.preserves_wf`, and `StepEvalStmt.preserves_wf`.
- [ ] **2.3 (`State.WF` threading)**: Replace `hΩ_l : Ω_l.isConcrete` with `hΩ_l : Ω_l.WF` in `EvalRval.preserves_rel` and `StepEvalStmt.preserves_rel_of_reorg`, thread `Ω_l.WF` through `RvalEdgeCaseHyp`, `ReorgEdgeCaseHyp`, `Reorg.preserves_rel`, and `SimPreservationHyp`.

### Phase 3: Complete `EvalRval.sharedBorrow` Preservation & Eliminate `RvalEdgeCaseHyp` (`[P1-1]`)
- [ ] **3.1**: Add `(hnotAbs : (∀ ℓ₀ v₀, v ≠ .loanShr ℓ₀ v₀) → h.insideAbs = Bool.false := by first | trivial | decide)` to `EvalRval.sharedBorrow` in `LeanDev/LLBCSharp/Semantics.lean` and thread it to `RvalEdgeCaseHyp.sharedBorrow_preserves` and `sharedBorrow_preserves_holds` in `LLBCPlusPreservation.lean`.
- [ ] **3.2**: Prove Subcase 2b (`p = .deref p'` via `.derefSharedBorrow`, line 14959 of `LLBCPlusPreservation.lean`) in `sharedBorrow_preserves_holds`.
- [ ] **3.3**: Prove Subcase 2a (`h_r.insideSharedValue = Bool.true`, line 14958 of `LLBCPlusPreservation.lean`) in `sharedBorrow_preserves_holds`.
- [ ] **3.4**: Instantiate and remove `RvalEdgeCaseHyp` from `LeanDev/LLBCSharp/LLBCPlusPreservation.lean` and `LeanDev/LLBCSharp/CallFraming.lean`.

### Phase 4: Complete Function-Call Framing in `CallFraming.lean` (`[P2-2]`)
- [ ] **4.1**: Prove the `.pair` branch of `StateRel.frame_single_arg` in `LeanDev/LLBCSharp/CallFraming.lean` (lines 11214–11216) by chaining `ih₀` at `h₀ = .step h .fst` and `ih₁` at `h₁ = .step h .snd`.
- [ ] **4.2**: Complete `callSymbolic_preserves` in `LeanDev/LLBCSharp/CallFraming.lean` (lines 11567–11593) by applying multi-argument framing over `fd.params`.

### Phase 5: Complete `ReorgPreservation.lean` & Eliminate `ReorgEdgeCaseHyp` / `SimPreservationHyp` (`[P2-1]`)
- [ ] **5.1**: Complete `endSharedLoan_not_insideAbs_edge` in `LeanDev/LLBCSharp/ReorgPreservation.lean`.
- [ ] **5.2**: Complete `expandPair_edge` in `LeanDev/LLBCSharp/ReorgPreservation.lean`.
- [ ] **5.3**: Complete `endSharedReservedBorrow_edge` in `LeanDev/LLBCSharp/ReorgPreservation.lean`.
- [ ] **5.4**: Complete `endMutBorrow_edge` in `LeanDev/LLBCSharp/ReorgPreservation.lean`.
- [ ] **5.5**: Complete `endAbstraction_edge` in `LeanDev/LLBCSharp/ReorgPreservation.lean`.
- [ ] **5.6**: Delete `ReorgEdgeCaseHyp` and `SimPreservationHyp`, making `FunSafe` and `ProgAdequate` unconditional in `LeanDev/Adequacy.lean`.

### Phase 6: Examples & Final Verification (`[P2-3]`)
- [ ] **6.1**: Remove `(by sorry)` from `main_llbc_safe` and `main_bisimilar` in `LeanDev/Examples/Example1.lean` (lines 67, 71) and check all example files in `LeanDev/Examples/`.
- [ ] **6.2**: Run full `lake build` in `lean-dev/` and verify 0 `sorry`s, 0 errors, and only standard Lean axioms.
