# Handoff: `@endabs` (`ReorgEdge_EndAbstraction.lean`) — COMPLETE

## 1. Status
- **`Reorg.endAbstraction_edge_holds` is proven** (end of `lean-dev/LeanDev/LLBCSharp/ReorgEdge_EndAbstraction.lean`).
- `lake --dir lean-dev build LeanDev.LLBCSharp.ReorgEdge_EndAbstraction` succeeds, 0 `sorry`s in the file, and
  `#print axioms Reorg.endAbstraction_edge_holds` reports only `[propext, Classical.choice, Quot.sound]`
  (i.e. all transitive dependencies, including `ReorgEdge_EndAbsHelpers.lean`, are sorry-free).
- File is ~4900 lines.

## 2. What was done in this session
1. Fixed ~40 latent errors in lines 2600–3320 (previously never build-verified):
   `List.map_id''` misuse, duplicate `Val.containsLoan_of_containsBorrowShrRes`, `find?/filter_replaceAt`,
   unnamed `A_st` after `rcases` (new helper `IsEndAbsWithLoans.stripAbs_step` returns a named `A`),
   `of_set_none_local`/`findAbs?_of_update_ne_root_absId` state-argument mismatches, etc.
2. Step B helpers: `State.freshLoan_stripAbs_iff`, `State.FreshLoan.stripAbs_of_update`,
   `Val.update_allLoansShr_perm`, `List.flatMap_set_perm_append`, `State.findAbs?_update_in_abs_perm`,
   `IsEndAbsWithLoans.stripFresh`, generic lifts `lift_isEndAbsWithLoans_update_in_abs`,
   `lift_isEndAbsWithLoans_updateAbsVals_self`, `freshLoan_removeAbs_of_updateAbsVals`.
3. All remaining `endAbsWithLoans_comm_*` cases:
   `absPerm`, `absClearValue`, `absDeconstructPair`, `absDeconstructSum` (both `= a` / `≠ a`),
   `toSymbolic_in_abs`, `freshSharedLoan_eq`, `reborrowMutBorrow_in_abs`, `substLoan`
   (+ `State.stripAbs_substLoan`, `State.validSubstLoan_stripAbs`, …),
   `splitSharedLoan_ne`/`_eq` (+ `RewriteBorrowShr.stripAbs/freshLoan_stripAbs_back/containsLoanShr_of/findAbs?_perm`),
   `reborrowSharedBorrow_ne`, `reborrowSharedLoan_ne` (+ `RewriteBorrowShrRes` analogues,
   `SharedReborrowVal.containsLoan_split`), `mergeAbs_ne` (+ `MergeAbs.containsLoan_cases`).
4. Step E: `endAbsWithLoans_comm_stateRelM_zero` (structural induction, `AtMostOneEndAbsSeq` output),
   `MergeAbsStep`, `StateRelM.decompose_last_mergeAbs`, `endAbsOrLoanSeq_comm_stateRelM`
   (strong induction on `m`, inner induction on the `IsEndAbsOrLoanSeq`), and `Reorg.endAbstraction_edge_holds`.

## 3. Remaining (outside this file)
- `ReorgEdgeCaseHyp` is not instantiated anywhere yet; nothing imports `ReorgEdge_EndAbstraction` so far.
  Wiring `endAbstraction_edge := Reorg.endAbstraction_edge_holds` into a `ReorgEdgeCaseHyp` instance is a
  separate step (together with the other `*_edge_holds` theorems).
