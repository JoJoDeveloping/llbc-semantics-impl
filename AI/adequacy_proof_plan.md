# Adequacy Theorem Proof & Instantiation Plan

## Goal
1. Eliminate **all** remaining hypothesis bundles (`RvalEdgeCaseHyp`, `ReorgEdgeCaseHyp`, `SimPreservationHyp`) from the `LLBC# → LLBC+` forward simulation and top-level `ProgAdequate` theorem without sneaking in extra assumptions or custom axioms.
2. Prove every underlying preservation and framing lemma following Appendix C and Appendix D of `pdf/2404.02680.pdf` (with all mathematical fixes documented in `AI/found_fixes.md`).
3. Instantiate `prog_adequacy` across **all 16 examples** in `LeanDev/Examples/` (`Example1`, `NestedBor1`, `NestedBor2`, `SelfRefBor`, `RefIncr`, `Choose`, `CallChoose`, `NestedMutBor`, `SharedBorrows`, `SharedBorrowMutate`, `OptionMatch`, `Swap`, `PreciseReborrowShr`, `PreciseReborrowMut`, `BranchJoin`, `LoopReborrow`) to derive concrete `main_wellTyped`, `main_init_rel`, `main_llbc_safe`, `main_bisimilar`, and `main_pl_safe` theorems with **zero `sorry`s** and only standard Lean kernel axioms (`[propext, Classical.choice, Quot.sound]`).

---

## Live Status Snapshot (Updated 2026-10-30 02:06)

- **Foundation (Fixes #1–#17 & Core Rebuild)**: **100% Complete (`166 / 166` targets built cleanly under `lake build`, `0 sorry`s in core library, all 16 example `BorrowChecks` proofs verified)**.
- **All Active Subagents Running on `Gemini Pro Next` (`Model: "pro"`)**: `9aba417a` (Stage 1), `09136530` (Stage 2), `c73f93b0` (Stage 3).
- **Stage 1 (`RvalEdgeCaseHyp` in `LLBCPlusPreservation.lean`, `14,736` lines, `+22` lines — Subagent A3 on `Gemini Pro Next`)**: **5 of 6 theorems proved & standalone-`lean` verified (`0 sorry`s through line `14,714`)**:
  - Done: `evalOp_pair_preserves`, `matchBranch_preserves`, `copy_preserves`, `mutBorrow_preserves`, and `reservedBorrow_preserves` (`reservedBorrow_preserves_holds`).
  - In progress: Subagent A3 (`9aba417a`) has added the signature of `sharedBorrow_preserves_holds` and is proving `Val.ImmValRel.canTakeImmBor` and the `.imm`-resolved `SharedLoanStep` lifting helpers across `StateRel`.
- **Stage 2 (`ReorgEdgeCaseHyp` in `ReorgPreservation.lean`, `11,197` lines, `+146` lines — Subagent B2 on `Gemini Pro Next`)**: **2 of 8 theorems complete (`Reorg.activateReserved_edge_holds` + `Reorg.endAbstraction_toSymbolic_in_abs` standalone-`lean` verified)**:
  - Done: `UniqueSym` & `substLoan` toolkit, `MoveValueRel`/`FreshMutLoanRel`/`BorrowMutTagRel` pullbacks, `endAbstraction_toSymbolic_in_abs`, and `Reorg.activateReserved_edge_holds`.
  - In progress: Subagent B2 (`09136530`) killed its child `flash` helpers as instructed, scaffolded the 22-constructor step proofs for `endSharedLoan_not_insideAbs_edge_step`, `expandPair_edge_step`, and `endMutBorrow_edge_step` (`+146` lines), verified the `abs_only` cases for `endSharedLoan_not_insideAbs`, and is now filling in the `insideAbs = true` and single-hole cases.
- **Stage 3 (`SimPreservationHyp` in `CallFraming.lean`, `9,447` lines — Subagent C2 on `Gemini Pro Next`)**: **2 of 3 theorems + ALL `ExtBorrowInv` forward preservation (`ExtBorrowInv.of_symEvalStmt`) standalone-`lean` verified (`0 sorry`s through line `9,447`)**:
  - Done: `ifSymbolic_preserves`, `matchSymbolic_preserves`, `EvalArgs.to_passArgs_bindVars`, `ExtBorrowInv.of_update_preserve`, `ExtBorrowInv.of_stateRel`, `ExtBorrowInv.of_reorg`, `ExtBorrowInv.of_evalRval`, and `ExtBorrowInv.of_symEvalStmt`.
  - In progress: Subagent C2 (`c73f93b0`) has drafted `CallFrameSubst`, `frame_applySubst_of_callFrame`, `callSymbolic_preserves`, and `simPreservationHyp_of_edges` in `/tmp/CallFramingSorry.lean`, aligned the theorem signatures against `lean`, and is filling in the inductive `ExtBorrowInv` threading and `callSymbolic_preserves` body.
- **Pre-Cleanup & Hypothesis Deletion (Fixes #18–#19 + deleting all 3 `Hyp` structures)**: **Pending** (runs immediately once Stages 1–3 finish).
- **Stage 4 (Instantiate Adequacy Across All 16 Examples)**: **Pending**.

---

## Completed Foundation
- [x] **Blocker 2 (`canEnd`)**: Removed `canEnd : Bool` from `RegionAbs` and all downstream definitions and proofs.
- [x] **Blocker 3 (`InitSym`)**: Internalized `InitSym` into `WellTypedInput` with parameterless inversion helpers (`WellTypedInput.initState`).
- [x] **Blocker 1 — Chunk 1 (Concreteness & Symbolic Operators)**: Threaded `(hΩ_l : Ω_l.isConcrete)` through `LLBCPlusPreservation.lean` and `CallFraming.lean`; proved and removed `unOpNegSym_preserves`, `unOpNotSym_preserves`, `binOpArithSym_preserves`, and `binOpCmpSym_preserves` from `RvalEdgeCaseHyp`.
- [x] **Fixes #1–#17 (`AI/found_fixes.md`)**: Implemented Fixes #1–#16 across `Syntax`, `Holes`, `Refinement`, `Semantics`, `Simulation`, `HoleLemmas`, `Translation`, and `Join` (`0 sorry`s), plus Fix #17 (`State.UniqueSym`) in `ReorgPreservation.lean`.

---

## Detailed Stage Breakdown & Checklist

### Stage 1: Eliminate `RvalEdgeCaseHyp` in `LLBCPlusPreservation.lean` (Appendix C, Lemma C.1)

- [x] **`evalOp_pair_preserves`**: Proved via fresh variable bindings `y₀, y₁` and `StateRel.double_swap` (Fix #1).
- [x] **`matchBranch_preserves`**: **Proved & standalone-`lean` verified (`0 sorry`s)** — established `State.ImmStepRel` across all 20 single-step `StateRel` constructors (including `splitSharedLoan` and `SharedReborrowVal`) and proved `matchBranch_preserves_holds`.
- [x] **`copy_preserves`**: **Proved & standalone-`lean` verified (`0 sorry`s)** — combined `ResolvePlace.of_immStepRel` with `CopyVal.exists_of_immValRel_fresh` and `StateRel.substLoan` loan-ID alignment across all 20 `StateRel` constructors (`copy_preserves_holds`).
- [x] **`mutBorrow_preserves`**: **Proved & standalone-`lean` verified (`0 sorry`s)** — factored through `StateRel.swapVarHole` with pure-literal dummy value `τ.dummyVal` followed by `StateRel.wrap_var_borrowMutHole` and `StateRel.substLoan` across all 20 `StateRel` constructors (`mutBorrow_preserves_holds`).
- [x] **Shared/reserved borrow invariant infrastructure ("Part 4A")**: **Proved & standalone-`lean` verified (`0 sorry`s)** — `State.AllUniqueAbs`, `State.AnyValTree`, `StateRel.preserves_noMixedLoans` across all 22 constructors, and `StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans`.
- [ ] **`sharedBorrow_preserves` ("Part 4B")**:
  - Lift `ResolvePlace .imm p h_r` and `SharedLoanStep` across each single-step `StateRel` constructor (using `StateRel.freshSharedLoan`, `StateRel.splitSharedLoan`, and `StateRel.freshSharedBorrow` where needed).
- [x] **`reservedBorrow_preserves` ("Part 4B")**: **Proved & standalone-`lean` verified (`0 sorry`s)** — `reservedBorrow_aux` and `reservedBorrow_preserves_holds` (`lines 12529–14713`) verified across all 22 `StateRel` constructors.
- [ ] **Cleanup**:
  - Delete `structure RvalEdgeCaseHyp` from `LLBCPlusPreservation.lean` and remove `(hhyp : RvalEdgeCaseHyp)` / `(hrval : RvalEdgeCaseHyp)` from `LLBCPlusPreservation.lean` and `CallFraming.lean`.

---

### Stage 2: Eliminate `ReorgEdgeCaseHyp` in `ReorgPreservation.lean` (Appendix C, Lemma C.3)

*(Note: Does **not** assume `Ω_l.isConcrete`, as `StateRel.trans` inducts over hybrid intermediate states `Ω_mid`.)*

- [x] **Shared pullback & loan-substitution infrastructure ("Block 1" & "Subsection 7")**: **Proved & standalone-`lean` verified (`0 sorry`s)** — `State.UniqueSym`, `StateRel.substLoan` commutativity, `MoveValueRel.step_pullback`, and `FreshMutLoanRel.step_pullback`.
- [ ] **`expandPair_edge`** *(Batch 1 / "Milestone B-1")*:
  - Induct on `StateRel Ω_l Ω_r` using single-hole `Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r`.
- [x] **`endAbstraction_toSymbolic_in_abs`**: **Proved & verified** — commutes `ReleaseAbsVals` across `.toSymbolic` inside `A` (`ReleaseAbsValsMin.pullback_update`).
- [ ] **`endAbstraction_toAbs_mem` & `endAbstraction_edge`** *(Batch 2 / "Milestone B-2")*:
  - Handle `A ∈ As` created by `StateRel.toAbs` by decomposing the source anonymous value `v` on `Ω_l`, and induct over `StateRel` for remaining constructors (`trans`, `mergeAbs`, `reborrowSharedLoan`, `reborrowSharedBorrow`, `splitSharedLoan`, `substLoan`, and disjoint single-hole updates).
- [ ] **`endSharedLoan_not_insideAbs_edge`** *(Batch 1 / "Milestone B-1")* & **`endSharedLoan_insideAbs_edge`** *(Batch 2 / "Milestone B-2")*:
  - Induct on `StateRel Ω_l Ω_r`; handle cancellation when `ℓ` was created by `freshSharedLoan` / `reborrowSharedLoan` / `splitSharedLoan` (`Reorg.none` on `Ω_l`) and commute disjoint steps otherwise.
- [ ] **`endSharedReservedBorrow_edge`** *(Batch 2 / "Milestone B-2")*:
  - Induct on `StateRel Ω_l Ω_r`; handle `reborrowSharedLoan`, `reborrowSharedBorrow`, `splitSharedLoan`, abstraction steps (`absEndDupSharedBorrow` backed by `loan^s ℓ`), and single-hole steps.
- [x] **`activateReserved_edge`** *(Batch 1 / "Milestone B-1")*: **Proved & standalone-`lean` verified (`0 sorry`s)** — `activateReserved_edge_step` and `Reorg.activateReserved_edge_holds` verified across all 22 `StateRel` constructors (`lines 5000–11051`).
- [ ] **`endMutBorrow_edge`** *(Batch 1 / "Milestone B-1")*:
  - Induct on `StateRel Ω_l Ω_r`; handle cancellation with `freshMutLoan` and `reborrowMutBorrow`, and handle `h_loan.insideAbs = true` (`v.hasPlainTy τ = true`).
- [ ] **Cleanup**:
  - Delete `structure ReorgEdgeCaseHyp` and remove `(hhyp : ReorgEdgeCaseHyp)` / `(hreorg : ReorgEdgeCaseHyp)` from `ReorgPreservation.lean`, `LLBCPlusPreservation.lean`, and `CallFraming.lean`.

---

### Stage 3: Eliminate `SimPreservationHyp` in `CallFraming.lean` & `Adequacy.lean` (Appendix D, Lemmas D.5–D.7)

- [x] **`ifSymbolic_preserves`**: **Proved & standalone-`lean` verified (`0 sorry`s)** — evaluates `op` on concrete `Ω_l` via `EvalOp.preserves_rel`, inverts `v_l` to `.lit (.bool b)` using `Ω_l.isConcrete`, and applies `StateRel.of_substSym_bool` via `UnsharedSymUnique`.
- [x] **`matchSymbolic_preserves` (via `StateCoarsen` Factorization)**: **Proved & standalone-`lean` verified (`0 sorry`s)** — factors `StateRel Ω_l Ω_r` from concrete `Ω_l` into `StateRel Ω_l Ω_mid` (`Ω_mid` symbol-free) followed by `StateCoarsen Ω_mid Ω_r`, derives `GlobalSymUnique Ω_r`, inverts the symbol-free sum subtree in `Ω_mid` to `.left`/`.right`, reconstructs `StateRel Ω_mid (Ω_r.substSym ...)` via `StateRel.of_stateCoarsen`, and pulls back `MatchBranch` across `Ω_l ≤ Ω_mid`.
- [ ] **`callSymbolic_preserves`**:
  - [x] **Sub-step 1 ("Chunk 1")**: **Proved & standalone-`lean` verified** — `CopyVal.lift_stateCoarsen`, `EvalArgs.to_passArgs_bindVars`, `InitVars.of_bindBotVars` (concrete argument/local-variable bridging).
  - [x] **Sub-step 2a ("Chunk 2A")**: **Proved & standalone-`lean` verified** — `Val.closedUnder`, `State.ClosedFor`, `ExtBorrowInv`, and hole-update closure `ExtBorrowInv.of_update_preserve` (tracking external borrows in `As_reb`).
  - [x] **Sub-step 2b ("Chunk 2B")**: **Proved & standalone-`lean` verified (`0 sorry`s)** — Forward preservation of `ExtBorrowInv` across `StateRel` (`of_stateRel`), `Reorg` (`of_reorg`), `EvalOp` (`of_evalOp_closed`), `EvalRval` (`of_evalRval`), and `SymEvalStmt` (`of_symEvalStmt`, `lines 6689–9122`).
  - [ ] **Sub-step 2c & 3 ("Chunk 2C & Chunk 3")**: `CallFrameSubst` substitution framing under `ExtBorrowInv` + assemble `callSymbolic_preserves` and `simPreservationHyp_of_edges`.
- [ ] **Cleanup**:
  - Delete `structure SimPreservationHyp` from `CallFraming.lean`, make `forward_simulation_llbcSharp_to_llbcPlus` and `ProgAdequate` completely unconditional, and update `Adequacy.lean` and `Examples/Utils.lean`.

---

### Stage 4: Instantiate Adequacy Across All 16 Examples in `LeanDev/Examples/`

- [ ] Remove `(by sorry)` from `LeanDev/Examples/Example1.lean`.
- [ ] Add reusable helpers (`PL.State.allocBotVars`, `LLBC.FunDecl.initPLState`, `LLBC.FunDecl.initState_pl_rel`) in `LeanDev/Adequacy.lean` / `LeanDev/Examples/Utils.lean`.
- [ ] Prove `main_wellTyped`, `main_init_rel`, `main_llbc_safe`, `main_bisimilar`, and `main_pl_safe` (plus `#print axioms` checks) in **all 16 example files**:
  1. `Example1.lean`
  2. `NestedBor1.lean`
  3. `NestedBor2.lean`
  4. `SelfRefBor.lean`
  5. `RefIncr.lean`
  6. `Choose.lean`
  7. `CallChoose.lean`
  8. `NestedMutBor.lean`
  9. `SharedBorrows.lean`
  10. `SharedBorrowMutate.lean`
  11. `OptionMatch.lean`
  12. `Swap.lean`
  13. `PreciseReborrowShr.lean`
  14. `PreciseReborrowMut.lean`
  15. `BranchJoin.lean`
  16. `LoopReborrow.lean`
- [ ] Extend `LeanDev/Examples.lean` (`all_examples_pl_safe`) and run full `lake build` verifying 0 errors, 0 `sorry`s, and only `[propext, Classical.choice, Quot.sound]` axioms across the entire project.
