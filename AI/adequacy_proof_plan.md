# Adequacy Theorem Proof & Instantiation Plan

## Goal
1. Eliminate **all** remaining hypothesis bundles (`RvalEdgeCaseHyp`, `ReorgEdgeCaseHyp`, `SimPreservationHyp`) from the `LLBC# → LLBC+` forward simulation and top-level `ProgAdequate` theorem without sneaking in extra assumptions or custom axioms.
2. Prove every underlying preservation and framing lemma following Appendix C and Appendix D of `pdf/2404.02680.pdf` (with all mathematical fixes documented in `AI/found_fixes.md`).
3. Instantiate `prog_adequacy` across **all 16 examples** in `LeanDev/Examples/` (`Example1`, `NestedBor1`, `NestedBor2`, `SelfRefBor`, `RefIncr`, `Choose`, `CallChoose`, `NestedMutBor`, `SharedBorrows`, `SharedBorrowMutate`, `OptionMatch`, `Swap`, `PreciseReborrowShr`, `PreciseReborrowMut`, `BranchJoin`, `LoopReborrow`) to derive concrete `main_wellTyped`, `main_init_rel`, `main_llbc_safe`, `main_bisimilar`, and `main_pl_safe` theorems with **zero `sorry`s** and only standard Lean kernel axioms (`[propext, Classical.choice, Quot.sound]`).

---

## Live Status Snapshot (Updated 2026-10-29 23:11)

- **Phase 1 (Base Rule Fixes #1–#7)**: **Done** (verified across full build).
- **Phase 2a (Initial Parallel Edge-Case Proofs & Audit)**: **Done** — uncovered and resolved Fixes #8–#16 (`AI/found_fixes.md`) while proving:
  - **3 / 5** fields of `RvalEdgeCaseHyp` (`matchBranch_preserves`, `copy_preserves`, `mutBorrow_preserves`) with `0 sorry`s (draft archived to adapt to `SharedReborrowVal` / `splitSharedLoan`).
  - **2 / 8** fields of `ReorgEdgeCaseHyp` (`expandPair_edge`, `endAbstraction_toSymbolic_in_abs`) + 9 commutation helpers with `0 sorry`s.
  - **1 / 3** fields of `SimPreservationHyp` (`ifSymbolic_preserves` + `UnsharedSymUnique`) with `0 sorry`s.
- **Phase 2b — Step 1 (Atomic Rebuild for Fixes #8–#16)**: **100% Complete (166 / 166 targets built cleanly under `lake build`, `0 sorry`s in core library, all 16 example `BorrowChecks` proofs verified under the strengthened rules!)**:
  - [x] `LeanDev/LLBCSharp/Syntax.lean` — built (`0 sorry`s)
  - [x] `LeanDev/LLBCSharp/Holes.lean` — built (`0 sorry`s)
  - [x] `LeanDev/LLBCSharp/Refinement.lean` — built (`0 sorry`s)
  - [x] `LeanDev/LLBCSharp/Semantics.lean` — built (`0 sorry`s)
  - [x] `LeanDev/LLBCSharp/Simulation.lean` — built (`0 sorry`s)
  - [x] `LeanDev/LLBCSharp/HoleLemmas.lean` — built (`0 sorry`s)
  - [x] `LeanDev/LLBCSharp/Translation.lean` — built (`0 sorry`s)
  - [x] `LeanDev/LLBCSharp/Join.lean` — built (`0 sorry`s)
  - [x] `LeanDev/LLBCSharp/SubstAndFrame.lean` (`7,120` lines) — built (`0 sorry`s)
  - [x] `LeanDev/LLBCSharp/LLBCPlusPreservation.lean` (`5,629` lines) — built (`0 sorry`s; includes full `StateRel.swapVarHole` across all 20 `StateRel` constructors)
  - [x] `LeanDev/LLBCSharp/ReorgPreservation.lean` (`5,765` lines) — built (`0 sorry`s; includes `endAbstraction_toSymbolic_in_abs_holds` and commutation helpers)
  - [x] `LeanDev/LLBCSharp/CallFraming.lean` (`2,972` lines) — built (`0 sorry`s; includes `ifSymbolic_preserves`, `UnsharedSymUnique.of_stateRel`, `ReborrowExtSpec.mergeAndClearToSig`, and `StateRel.frame_*`)
  - [x] `LeanDev/Adequacy.lean` — built (`0 sorry`s)
  - [x] `LeanDev/Examples/Utils.lean` + all 16 example modules + `LeanDev/Examples.lean` — built (`166 / 166` jobs succeeded!)
- **Phase 2b — Step 2 (Parallel Completion of Remaining Phase 2 Proofs)**: **Ready to launch across all 3 idle subagents**:
  - `RvalEdgeCaseHyp`: restore & adapt `matchBranch_preserves`, `copy_preserves`, `mutBorrow_preserves`, and prove `sharedBorrow_preserves` & `reservedBorrow_preserves`.
  - `ReorgEdgeCaseHyp`: prove remaining 7 fields (`endAbstraction_toAbs_mem`, `endAbstraction_edge`, `endSharedLoan_not_insideAbs_edge`, `endSharedReservedBorrow_edge`, `activateReserved_edge`, `endMutBorrow_edge`, `expandPair_edge`) without assuming `Ω_l.isConcrete`.
  - `SimPreservationHyp`: prove `SymCoarsen` factorization + `matchSymbolic_preserves` and `callSymbolic_preserves`.
- **Phase 3 (Delete Hypothesis Bundles)**: **Pending**
- **Phase 4 (Instantiate Adequacy Across All 16 Examples)**: **Pending**

---

## Completed Foundation
- [x] **Blocker 2 (`canEnd`)**: Removed `canEnd : Bool` from `RegionAbs` and all downstream definitions and proofs.
- [x] **Blocker 3 (`InitSym`)**: Internalized `InitSym` into `WellTypedInput` with parameterless inversion helpers (`WellTypedInput.initState`).
- [x] **Blocker 1 — Chunk 1 (Concreteness & Symbolic Operators)**: Threaded `(hΩ_l : Ω_l.isConcrete)` through `LLBCPlusPreservation.lean` and `CallFraming.lean`; proved and removed `unOpNegSym_preserves`, `unOpNotSym_preserves`, `binOpArithSym_preserves`, and `binOpCmpSym_preserves` from `RvalEdgeCaseHyp`.
- [x] **Fixes #1–#16 (`AI/found_fixes.md`)**: Implemented across `Syntax`, `Holes`, `Refinement`, `Semantics`, `Simulation`, `HoleLemmas`, `Translation`, and `Join` (`0 sorry`s).

---

## Detailed Stage Breakdown & Checklist

### Stage 1: Eliminate `RvalEdgeCaseHyp` in `LLBCPlusPreservation.lean` (Appendix C, Lemma C.1)

- [x] **`evalOp_pair_preserves`**: Proved via fresh variable bindings `y₀, y₁` and `StateRel.double_swap` (Fix #1).
- [x] **`matchBranch_preserves`** *(proved pre-rebuild; adapting to `splitSharedLoan` & `SharedReborrowVal`)*:
  - Establish `State.ImmStepRel R Ω_l Ω_r` for every single-step `StateRel` constructor and apply `ReadPlace.matchBranch_of_immStepRel`.
- [x] **`copy_preserves`** *(proved pre-rebuild; adapting to `splitSharedLoan` & `SharedReborrowVal`)*:
  - Combine `ResolvePlace.of_immStepRel` with `CopyVal` lifting along `Val.ImmValRel R` (using concreteness of `Ω_l` when `CopyVal.sym` copies a symbolic value in `Ω_r`).
- [x] **`mutBorrow_preserves`** *(proved pre-rebuild; adapting to `splitSharedLoan` & `SharedReborrowVal`)*:
  - Allocate a fresh loan `ℓ_l` in `Ω_l`, update `h` with `.loanMut ℓ_l τ`, and establish `ValStateRel (.borrowMut ℓ_l v_l) Ω'_l (.borrowMut ℓ_r v_r) Ω'_r` by induction on `StateRel Ω_l Ω_r`.
- [ ] **`sharedBorrow_preserves`**:
  - Lift `ResolvePlace .imm p h_r` and `SharedLoanStep` across each single-step `StateRel` constructor (using `StateRel.freshSharedLoan`, `StateRel.splitSharedLoan`, and `StateRel.freshSharedBorrow` where needed).
- [ ] **`reservedBorrow_preserves`**:
  - Lift `.mut`-resolved hole `h` and `SharedLoanStep` across `StateRel Ω_l Ω_r` and establish `ValStateRel (.borrowRes ℓ_l) Ω'_l (.borrowRes ℓ_r) Ω'_r`.
- [ ] **Cleanup**:
  - Delete `structure RvalEdgeCaseHyp` from `LLBCPlusPreservation.lean` and remove `(hhyp : RvalEdgeCaseHyp)` / `(hrval : RvalEdgeCaseHyp)` from `LLBCPlusPreservation.lean` and `CallFraming.lean`.

---

### Stage 2: Eliminate `ReorgEdgeCaseHyp` in `ReorgPreservation.lean` (Appendix C, Lemma C.3)

*(Note: Does **not** assume `Ω_l.isConcrete`, as `StateRel.trans` inducts over hybrid intermediate states `Ω_mid`.)*

- [x] **`expandPair_edge`** *(proved pre-rebuild; adapting to updated constructors)*:
  - Induct on `StateRel Ω_l Ω_r` using single-hole `Ω_r.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_r`.
- [x] **`endAbstraction_toSymbolic_in_abs`** *(proved pre-rebuild; adapting to updated constructors)*:
  - Commute `ReleaseAbsVals` across `.toSymbolic` inside `A` (`ReleaseAbsValsMin.pullback_update`).
- [ ] **`endAbstraction_toAbs_mem` & `endAbstraction_edge`**:
  - Handle `A ∈ As` created by `StateRel.toAbs` by decomposing the source anonymous value `v` on `Ω_l`, and induct over `StateRel` for remaining constructors (`trans`, `mergeAbs`, `reborrowSharedLoan`, `reborrowSharedBorrow`, `splitSharedLoan`, `substLoan`, and disjoint single-hole updates).
- [ ] **`endSharedLoan_not_insideAbs_edge` & `endSharedLoan_insideAbs_edge`**:
  - Induct on `StateRel Ω_l Ω_r`; handle cancellation when `ℓ` was created by `freshSharedLoan` / `reborrowSharedLoan` / `splitSharedLoan` (`Reorg.none` on `Ω_l`) and commute disjoint steps otherwise.
- [ ] **`endSharedReservedBorrow_edge`**:
  - Induct on `StateRel Ω_l Ω_r`; handle `reborrowSharedLoan`, `reborrowSharedBorrow`, `splitSharedLoan`, abstraction steps (`absEndDupSharedBorrow` backed by `loan^s ℓ`), and single-hole steps.
- [ ] **`activateReserved_edge`**:
  - Induct on `StateRel Ω_l Ω_r`; since `h_loan` and `h_borrow` are outside abstractions (`insideAbs = false`) and `Ω₂_r.FreshLoan ℓ` ensures no other borrows/loans of `ℓ` exist, `ℓ` commutes cleanly across every `StateRel` constructor.
- [ ] **`endMutBorrow_edge`**:
  - Induct on `StateRel Ω_l Ω_r`; handle cancellation with `freshMutLoan` and `reborrowMutBorrow`, and handle `h_loan.insideAbs = true` (`v.hasPlainTy τ = true`).
- [ ] **Cleanup**:
  - Delete `structure ReorgEdgeCaseHyp` and remove `(hhyp : ReorgEdgeCaseHyp)` / `(hreorg : ReorgEdgeCaseHyp)` from `ReorgPreservation.lean`, `LLBCPlusPreservation.lean`, and `CallFraming.lean`.

---

### Stage 3: Eliminate `SimPreservationHyp` in `CallFraming.lean` & `Adequacy.lean` (Appendix D, Lemmas D.5–D.7)

- [x] **`ifSymbolic_preserves`** *(proved pre-rebuild; adapting to updated constructors)*:
  - Evaluate `op` on concrete `Ω_l` via `EvalOp.preserves_rel`, end any outer shared loans on `v_l` via `ReorgStar`, invert `v_l` to `.lit (.bool b)` using `Ω_l.isConcrete`, and apply `StateRel.of_substSym_bool` via `UnsharedSymUnique`.
- [ ] **`matchSymbolic_preserves` (via `SymCoarsen` Factorization)**:
  - Factor `StateRel Ω_l Ω_r` from concrete (`isSymFree`) `Ω_l` into `StateRel Ω_l Ω_mid` (`Ω_mid.isSymFree`) followed by `SymCoarsen Ω_mid Ω_r` (replacing pairwise disjoint plain subtrees by pairwise distinct fresh symbols).
  - Derive `GlobalSymUnique Ω_r` directly from `SymCoarsen Ω_mid Ω_r`, invert the symbol-free sum subtree in `Ω_mid` to `.left` or `.right`, refine the coarsening by `.sym σ₀ τ₀` / `.sym σ₁ τ₁`, and pull back `MatchBranch` across `Ω_l ≤ Ω_mid` via `matchBranch_preserves`.
- [ ] **`callSymbolic_preserves`**:
  - Frame caller state `Ω_l` with callee symbolic input state using `frame_body_params`, invoke the induction hypothesis at fuel `k` on `(fd.shiftVars _).body` via `BorrowChecks prog fd`, instantiate symbolic values via `SymEvalStmt.frame_applySubst_of_avoids`, and merge callee abstractions into `InstSig` abstractions `As` via `ReborrowExtSpec.mergeAndClearToSig`.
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
