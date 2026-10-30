# Adequacy Theorem Proof & Instantiation Plan

## Goal
1. Eliminate **all** remaining hypothesis bundles (`RvalEdgeCaseHyp`, `ReorgEdgeCaseHyp`, `SimPreservationHyp`) from the `LLBC# → LLBC+` forward simulation and top-level `ProgAdequate` theorem without sneaking in extra assumptions or custom axioms.
2. Prove every underlying preservation and framing lemma following Appendix C and Appendix D of `pdf/2404.02680.pdf` (with all mathematical fixes documented in `AI/found_fixes.md`).
3. Instantiate `prog_adequacy` across **all 16 examples** in `LeanDev/Examples/` (`Example1`, `NestedBor1`, `NestedBor2`, `SelfRefBor`, `RefIncr`, `Choose`, `CallChoose`, `NestedMutBor`, `SharedBorrows`, `SharedBorrowMutate`, `OptionMatch`, `Swap`, `PreciseReborrowShr`, `PreciseReborrowMut`, `BranchJoin`, `LoopReborrow`) to derive concrete `main_wellTyped`, `main_init_rel`, `main_llbc_safe`, `main_bisimilar`, and `main_pl_safe` theorems with **zero `sorry`s** and only standard Lean kernel axioms (`[propext, Classical.choice, Quot.sound]`).

---

## Consolidated Main Development Snapshot (Updated 2026-10-30 14:15)

All subagent work has been stopped and consolidated back into the main development (`LeanDev/LLBCSharp/LLBCPlusPreservation.lean`, `LeanDev/LLBCSharp/ReorgPreservation.lean`, `LeanDev/LLBCSharp/CallFraming.lean`, and `LeanDev/LLBCSharp/SubstAndFrame.lean`), with all proved theorems, helper lemmas, and completed proof cases compiling cleanly (`0` compile errors across `166 / 166` targets) and only the not-yet-proven lemmas/subcases left as `sorry`.

### Summary by Stage

- **Foundation (Fixes #1–#17 & Core Rebuild)**:
  - **100% Complete (`166 / 166` targets build cleanly under `lake build`, `0` compile errors, all 16 example `BorrowChecks` proofs verified, public helpers exported in `SubstAndFrame.lean`, `0` custom axioms)**.
- **Stage 1 (`RvalEdgeCaseHyp` in `LeanDev/LLBCSharp/LLBCPlusPreservation.lean`, `16,527` lines)**:
  - **5 of 6 top-level theorems 100% proved (`0 sorry`s)** + **Case 1 of `sharedBorrow_preserves_holds` 100% proved (`0 sorry`s)**:
    - `evalOp_pair_preserves` (`0 sorry`s)
    - `matchBranch_preserves_holds` (`0 sorry`s)
    - `copy_preserves_holds` / `evalOpCopy_preserves_holds` (`0 sorry`s)
    - `mutBorrow_preserves_holds` (`0 sorry`s)
    - `borrowEdge_preserves_holds (isShr : Bool)` (`0 sorry`s)
    - `reservedBorrow_preserves_holds := borrowEdge_preserves_holds false` (`0 sorry`s)
    - `finish_sharedBorrow_step`, `ResolvePlace.imm_cases_of_not_mut`, `ResolvePlace.imm_of_mut`, and Case 1 (`ResolvePlace Ω_r .mut p h_r`) of `sharedBorrow_preserves_holds` (`0 sorry`s)
  - **Remaining `sorry`s in `LLBCPlusPreservation.lean` (2 subcases of `sharedBorrow_preserves_holds`)**:
    - Subcase 2a (`hin : h_r.insideSharedValue = true`, line `16518`)
    - Subcase 2b (`derefSharedBorrow` step in `ResolvePlace Ω_r .imm p h_r`, line `16523`)
- **Stage 2 (`ReorgEdgeCaseHyp` in `LeanDev/LLBCSharp/ReorgPreservation.lean`, `11,648` lines)**:
  - **2 of 8 top-level theorems 100% proved (`0 sorry`s)** + **9 of 10 single-step commutation helpers for `endSharedLoan_not_insideAbs_edge` 100% proved (`0 sorry`s)**:
    - `Reorg.endAbstraction_toSymbolic_in_abs` (`0 sorry`s)
    - `Reorg.activateReserved_edge_holds` across all 22 `StateRel` constructors (`0 sorry`s)
    - `not_containsBorrowShrRes_of_updateAbsVals` (`0 sorry`s)
    - `endSharedLoan_not_insideAbs_comm_toSymbolic` (`0 sorry`s)
    - `endSharedLoan_not_insideAbs_comm_abs_only` (`clearAbs`, `absClearValue`, `absDeconstructPair`, `absDeconstructSum`, `absPerm` — `0 sorry`s)
    - `endSharedLoan_not_insideAbs_comm_toAbs` (`0 sorry`s)
    - `endSharedLoan_not_insideAbs_comm_moveValue` (`0 sorry`s)
    - `endSharedLoan_not_insideAbs_comm_freshMutLoan` (`0 sorry`s)
    - `endSharedLoan_not_insideAbs_comm_freshSharedLoan` (`0 sorry`s)
    - `endSharedLoan_not_insideAbs_comm_freshSharedBorrow` (`0 sorry`s)
    - `endSharedLoan_not_insideAbs_comm_anonValue` (`0 sorry`s)
  - **Remaining `sorry`s in `ReorgPreservation.lean`**:
    - `endSharedLoan_not_insideAbs_comm_substLoan` (line `11641`)
    - Remaining abstraction/reborrow commutation cases and assembly of `ReorgEdgeCaseHyp` fields (`expandPair_edge`, `endAbstraction_toAbs_mem`, `endAbstraction_edge`, `endSharedLoan_not_insideAbs_edge`, `endSharedReservedBorrow_edge`, `endMutBorrow_edge`, lines `11645–11647`)
- **Stage 3 (`SimPreservationHyp` in `LeanDev/LLBCSharp/CallFraming.lean`, `11,537` lines, & `LeanDev/LLBCSharp/SubstAndFrame.lean`, `7,109` lines)**:
  - **2 of 3 top-level theorems 100% proved (`0 sorry`s)** + **Chunks 1, 2A, 2B, 2C, and Steps 1, 2a, 2b-1, and `.symbolic`/`.shared`/`.mut` branches of Step 2b-2 (`StateRel.frame_single_arg`) for `callSymbolic_preserves` 100% proved (`0 sorry`s)**:
    - `ifSymbolic_preserves` (`0 sorry`s)
    - `matchSymbolic_preserves` (`0 sorry`s)
    - `ExtBorrowInv` forward preservation across `StateRel`, `Reorg`, `EvalOp`, `EvalRval`, `SymEvalStmt` (`0 sorry`s)
    - `CallFrameSubst` substitution framing across `StateRel`, `CopyVal`, `EvalOp`, `SharedLoanStep`, `EvalRval`, `EvalArgs`, `ReleaseAbsVals`, `Reorg`, `ProjOutput`, `InstSig`, `SymEvalStmt`, `SymEvalCont`, `SymEvalLoopCont` (`0 sorry`s)
    - `concrete_args_preserves`, `IdSubst.callFrame_inj`, `instSig_pullback_coarsen`, `StateRel.call_entry_evalOps` (`0 sorry`s)
    - `StateRel.frame_arg_symbolic`, `StateRel.frame_arg_mut`, `StateRel.frame_arg_shared` (`0 sorry`s)
    - `StateRel.frame_single_arg`: `.symbolic`, `.shared`, and `.mut` branches 100% proved (`0 sorry`s)
  - **Remaining `sorry`s in `CallFraming.lean` (2 `sorry`s)**:
    - `.pair` inductive branch of `StateRel.frame_single_arg` (line `11502`)
    - Final assembly of `callSymbolic_preserves` via `StateRel.frame_all_args` + `SymEvalStmt.subst_callFrame` + `instSig_pullback_coarsen` (line `11530`)

---

## Detailed Stage Breakdown & Checklist

### Stage 1: Eliminate `RvalEdgeCaseHyp` in `LLBCPlusPreservation.lean` (Appendix C, Lemma C.1)

- [x] **`evalOp_pair_preserves`**: Proved via fresh variable bindings `y₀, y₁` and `StateRel.double_swap` (Fix #1).
- [x] **`matchBranch_preserves`**: **Proved (`0 sorry`s)** — established `State.ImmStepRel` across all 22 single-step `StateRel` constructors (including `splitSharedLoan` and `SharedReborrowVal`) and proved `matchBranch_preserves_holds`.
- [x] **`copy_preserves`**: **Proved (`0 sorry`s)** — combined `ResolvePlace.of_immStepRel` with `CopyVal.exists_of_immValRel_fresh` and `StateRel.substLoan` loan-ID alignment across all 22 `StateRel` constructors (`copy_preserves_holds`).
- [x] **`mutBorrow_preserves`**: **Proved (`0 sorry`s)** — factored through `StateRel.swapVarHole` with pure-literal dummy value `τ.dummyVal` followed by `StateRel.wrap_var_borrowMutHole` and `StateRel.substLoan` across all 22 `StateRel` constructors (`mutBorrow_preserves_holds`).
- [x] **Shared/reserved borrow invariant infrastructure ("Part 4A")**: **Proved (`0 sorry`s)** — `State.AllUniqueAbs`, `State.AnyValTree`, `StateRel.preserves_noMixedLoans` across all 22 constructors, and `StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans`.
- [x] **`borrowEdge_preserves_holds (isShr : Bool)` & `reservedBorrow_preserves` ("Part 4B")**: **Proved (`0 sorry`s)** — parameterized `borrowEdge_aux` and `borrowEdge_preserves_holds` over `(isShr : Bool)` across all 22 `StateRel` constructors and derived `reservedBorrow_preserves_holds := borrowEdge_preserves_holds false`.
- [ ] **`sharedBorrow_preserves` ("Part 4B")**:
  - [x] `finish_sharedBorrow_step`, `ResolvePlace.imm_cases_of_not_mut`, `ResolvePlace.imm_of_mut`, and Case 1 (`ResolvePlace Ω_r .mut p h_r` via `borrowEdge_preserves_holds true`) proved (`0 sorry`s).
  - [ ] Subcase 2a (`hin : h_r.insideSharedValue = true`, line `16518`) and Subcase 2b (`derefSharedBorrow` step in `ResolvePlace Ω_r .imm p h_r`, line `16523`).
- [ ] **Cleanup**:
  - Delete `structure RvalEdgeCaseHyp` from `LLBCPlusPreservation.lean` and remove `(hhyp : RvalEdgeCaseHyp)` / `(hrval : RvalEdgeCaseHyp)` from `LLBCPlusPreservation.lean` and `CallFraming.lean`.

---

### Stage 2: Eliminate `ReorgEdgeCaseHyp` in `ReorgPreservation.lean` (Appendix C, Lemma C.3)

*(Note: Does **not** assume `Ω_l.isConcrete`, as `StateRel.trans` inducts over hybrid intermediate states `Ω_mid`.)*

- [x] **Shared pullback & loan-substitution infrastructure ("Block 1" & "Subsection 7")**: **Proved (`0 sorry`s)** — `State.UniqueSym`, `StateRel.substLoan` commutativity, `MoveValueRel.step_pullback`, and `FreshMutLoanRel.step_pullback`.
- [x] **`endAbstraction_toSymbolic_in_abs`**: **Proved (`0 sorry`s)** — commutes `ReleaseAbsVals` across `.toSymbolic` inside `A` (`ReleaseAbsValsMin.pullback_update`).
- [x] **`activateReserved_edge`**: **Proved (`0 sorry`s)** — `activateReserved_edge_step` and `Reorg.activateReserved_edge_holds` verified across all 22 `StateRel` constructors (`lines 5000–11051`).
- [ ] **`endSharedLoan_not_insideAbs_edge`**:
  - [x] Proved 9 single-step commutation lemmas (`0 sorry`s): `not_containsBorrowShrRes_of_updateAbsVals`, `endSharedLoan_not_insideAbs_comm_toSymbolic`, `endSharedLoan_not_insideAbs_comm_abs_only`, `endSharedLoan_not_insideAbs_comm_toAbs`, `endSharedLoan_not_insideAbs_comm_moveValue`, `endSharedLoan_not_insideAbs_comm_freshMutLoan`, `endSharedLoan_not_insideAbs_comm_freshSharedLoan`, `endSharedLoan_not_insideAbs_comm_freshSharedBorrow`, and `endSharedLoan_not_insideAbs_comm_anonValue`.
  - [ ] Remaining single-step commutation helpers (`substLoan` at line `11641`, `reborrowMutBorrow`, `absEnd*`, `mergeAbs`, `reborrowSharedLoan`, `reborrowSharedBorrow`, `splitSharedLoan`) and top-level `StateRel` induction.
- [ ] **`expandPair_edge`**, **`endAbstraction_toAbs_mem` & `endAbstraction_edge`**, **`endSharedReservedBorrow_edge`**, **`endMutBorrow_edge`**:
  - Induct on `StateRel Ω_l Ω_r` across the 22 constructors (`lines 11645–11647`).
- [ ] **Cleanup**:
  - Delete `structure ReorgEdgeCaseHyp` and remove `(hhyp : ReorgEdgeCaseHyp)` / `(hreorg : ReorgEdgeCaseHyp)` from `ReorgPreservation.lean`, `LLBCPlusPreservation.lean`, and `CallFraming.lean`.

---

### Stage 3: Eliminate `SimPreservationHyp` in `CallFraming.lean` & `Adequacy.lean` (Appendix D, Lemmas D.5–D.7)

- [x] **`ifSymbolic_preserves`**: **Proved (`0 sorry`s)** — evaluates `op` on concrete `Ω_l` via `EvalOp.preserves_rel`, inverts `v_l` to `.lit (.bool b)` using `Ω_l.isConcrete`, and applies `StateRel.of_substSym_bool` via `UnsharedSymUnique`.
- [x] **`matchSymbolic_preserves` (via `StateCoarsen` Factorization)**: **Proved (`0 sorry`s)** — factors `StateRel Ω_l Ω_r` from concrete `Ω_l` into `StateRel Ω_l Ω_mid` (`Ω_mid` symbol-free) followed by `StateCoarsen Ω_mid Ω_r`, derives `GlobalSymUnique Ω_r`, inverts the symbol-free sum subtree in `Ω_mid` to `.left`/`.right`, reconstructs `StateRel Ω_mid (Ω_r.substSym ...)` via `StateRel.of_stateCoarsen`, and pulls back `MatchBranch` across `Ω_l ≤ Ω_mid`.
- [ ] **`callSymbolic_preserves`**:
  - [x] **Sub-step 1 ("Chunk 1")**: **Proved (`0 sorry`s)** — `CopyVal.lift_stateCoarsen`, `EvalArgs.to_passArgs_bindVars`, `InitVars.of_bindBotVars` (concrete argument/local-variable bridging).
  - [x] **Sub-step 2a ("Chunk 2A")**: **Proved (`0 sorry`s)** — `Val.closedUnder`, `State.ClosedFor`, `ExtBorrowInv`, and hole-update closure `ExtBorrowInv.of_update_preserve` (tracking external borrows in `As_reb`).
  - [x] **Sub-step 2b ("Chunk 2B")**: **Proved (`0 sorry`s)** — Forward preservation of `ExtBorrowInv` across `StateRel` (`of_stateRel`), `Reorg` (`of_reorg`), `EvalOp` (`of_evalOp_closed`), `EvalRval` (`of_evalRval`), and `SymEvalStmt` (`of_symEvalStmt`, `lines 6689–9122`).
  - [x] **Sub-step 2c ("Chunk 2C")**: **Proved (`0 sorry`s)** — `CallFrameSubst` substitution framing under `ExtBorrowInv` across `StateRel`, `CopyVal`, `EvalOp`, `SharedLoanStep`, `EvalRval`, `EvalArgs`, `ReleaseAbsVals`, `Reorg`, `ProjOutput`, `InstSig`, `SymEvalStmt`, `SymEvalCont`, and `SymEvalLoopCont` (`lines 9130–10585`).
  - [ ] **Sub-step 3 ("Chunk 3")**:
    - [x] `concrete_args_preserves`, `IdSubst.callFrame_inj`, `instSig_pullback_coarsen`, `StateRel.call_entry_evalOps` (`0 sorry`s).
    - [x] `StateRel.frame_arg_symbolic`, `StateRel.frame_arg_mut`, `StateRel.frame_arg_shared`, and `.symbolic`, `.shared`, `.mut` branches of `StateRel.frame_single_arg` (`0 sorry`s, `lines 10827–11500`).
    - [ ] `.pair` inductive branch of `StateRel.frame_single_arg` (`line 11502`) and final assembly of `callSymbolic_preserves` (`line 11530`).
- [ ] **Cleanup**:
  - Delete `structure SimPreservationHyp` from `CallFraming.lean`, make `forward_simulation_llbcSharp_to_llbcPlus` and `ProgAdequate` completely unconditional, and update `Adequacy.lean` and `Examples/Utils.lean`.

---

### Stage 4: Instantiate Adequacy Across All 16 Examples in `LeanDev/Examples/`

- [ ] Remove `(by sorry)` from `LeanDev/Examples/Example1.lean`.
- [ ] Add reusable helpers (`PL.State.allocBotVars`, `LLBC.FunDecl.initPLState`, `LLBC.FunDecl.initState_pl_rel`) in `LeanDev/Adequacy.lean` / `LeanDev/Examples/Utils.lean`.
- [ ] Prove `main_wellTyped`, `main_init_rel`, `main_llbc_safe`, `main_bisimilar`, and `main_pl_safe` (plus `#print axioms` checks) in **all 16 example files**.
- [ ] Extend `LeanDev/Examples.lean` (`all_examples_pl_safe`) and run full `lake build` verifying 0 errors, 0 `sorry`s, and only `[propext, Classical.choice, Quot.sound]` axioms across the entire project.
