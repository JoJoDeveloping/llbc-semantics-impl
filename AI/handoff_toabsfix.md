# Handoff: `@toabsfix` (Changes 1 & 2 Across `LeanDev/` Outside `ReorgEdge_EndAbstraction.lean`)

> **UPDATE (2026-10-31 03:57) — DONE.** All remaining steps below are complete:
> - Fixed `Val.isPlainOrIgnored_substLoan` in `ReorgPreservation.lean` (~line 1724; the old `cases v <;> simp` left
>   `isPlainVal` goals open).
> - `lake build` succeeds for `StateWF`, `LLBCPlusPreservation`, `ReorgPreservation`, `CallFraming`, `Join`,
>   all `ReorgEdge_*` (incl. `ReorgEdge_EndAbstraction`), `Examples.Utils`, and `LeanDev.Examples` (94 jobs).
> - `ReorgEdge_EndAbstraction.lean` was updated for both changes (see `handoff_endabs.md`; `Reorg.endAbstraction_edge_holds` is now proven).
> - Remaining `sorry`s in `LeanDev/` belong to other sessions: `LLBCPlusPreservation.lean` (3, `sharedBorrow_preserves_holds` work)
>   and `Examples/Example1.lean` (2).

## 1. Current Status

**All code edits for both Change 1 and Change 2 are written, saved, and syntactically clean** across every file in `LeanDev/` outside `LeanDev/LLBCSharp/ReorgEdge_EndAbstraction.lean` (which was left untouched for `@endabs`).

### Change 1: `ReleaseAbsVals.mutBorrow` & `ReleaseAbsValsMin.mutBorrow` tightened to `v'.isPlainOrIgnored = Bool.true`
- **`LeanDev/LLBCSharp/Syntax.lean` (lines 569–593)**:
  - Added `Val.isEnvVal_of_isPlainVal`
  - Added `Val.isPlainOrIgnored : Val → Bool` (`| .ignored _ => Bool.true | v => v.isPlainVal`)
  - Added `Val.hasNoLoansOrBorrows_of_isPlainOrIgnored`
  - Added `Val.isPlainVal_of_isPlainOrIgnored_of_isEnvVal`
- **`LeanDev/LLBCSharp/Semantics.lean` (line 331)**:
  - Updated `ReleaseAbsVals.mutBorrow` parameter `(hv' : v'.isPlainOrIgnored = Bool.true := by rfl)`.
- **`LeanDev/LLBCSharp/SubstAndFrame.lean` (lines 222–225)**:
  - Added `@[simp] theorem Val.isPlainOrIgnored_applySubst` (so all `ReleaseAbsVals.applySubst` / `frame_applySubst_*` proofs in `SubstAndFrame.lean` and `CallFraming.lean` work seamlessly).
- **`LeanDev/LLBCSharp/StateWF.lean` (lines ~3676 & ~3708)**:
  - Updated `ReleaseAbsVals.preserves_atMostOneBorrowMut_of_zero_sum` and `ReleaseAbsVals.preserves_atMostOneBorrowMut_of_zero` to pass `(Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv')` to `Val.countBorrowMut_of_hasNoLoansOrBorrows`. (Verified 0 diagnostics on both theorems via `lake env lean`.)
- **`LeanDev/LLBCSharp/ReorgPreservation.lean`**:
  - Line 1153: Updated `ReleaseAbsValsMin.mutBorrow` parameter `(hv' : v'.isPlainOrIgnored = Bool.true := by rfl)`.
  - Lines 1719–1727 & 1807–1808: Moved `Val.isPlainVal_substLoan` above `ReleaseAbsValsMin.of_substLoan`, added `@[simp] theorem Val.isPlainOrIgnored_substLoan`, and updated `ReleaseAbsValsMin.of_substLoan` (`hv'' : v'.isPlainOrIgnored = Bool.true`).
  - Lines 3666–3719 & 3781–3788: Moved `Val.isPlainVal_of_lookup_update` above `ReleaseAbsVals.of_set_update_sym`, added `Val.not_update_sym_eq_ignored`, and updated `ReleaseAbsVals.of_set_update_sym` to establish `v'_l.isPlainOrIgnored = Bool.true`.
- **`LeanDev/LLBCSharp/ReorgEdge_EndAbsHelpers.lean`**:
  - Updated all `ReleaseAbsVals` / `ReleaseAbsValsMin` `.mutBorrow` sites (`valHole_eq_here_of_lookup_borrowMut` at line 311, `not_lookup_loanShr` at line 484, `valHole_eq_here_of_lookup_borrowShr` at line 567, `not_lookup_borrowRes` at line 588, `containsBorrowShrRes_of_vals` at line 1206, `containsLoanMut_false_of_mem` at line 2585) with `Val.hasNoLoansOrBorrows_of_isPlainOrIgnored`.
  - Updated `ReleaseAbsVals.snoc_mutBorrow` signature at line 1675 to `(hv' : v'.isPlainOrIgnored = Bool.true)`.
  - Also fixed 3 tiny residual proof-polishing errors at the very end of `endAbsWithLoans_comm_reborrowSharedLoan_eq` (lines 3811 `(ℓ := ℓ₁)`, 3823 `Ne.symm hf`, 3839 `hne'_0 hEq₀`).
- **`LeanDev/LLBCSharp/CallFraming.lean` (lines 8193–8194)**:
  - Updated `ReleaseAbsVals.ext_preserve` to pass `(Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv')`.
- **`LeanDev/Examples/Utils.lean` (line 1228)**:
  - Updated computable `releaseAbsVals?` to check `v'.isPlainOrIgnored` (`releaseAbsVals_of_releaseAbsVals?` immediately below uses `hv'` directly).

### Change 2: `ToAbs.sharedLoan` strengthened with `(henv : v.isEnvVal = Bool.true := by rfl)`
- **`LeanDev/LLBCSharp/Refinement.lean` (lines 77–84)**:
  - Added `(henv : v.isEnvVal = Bool.true := by rfl)` to `ToAbs.sharedLoan` with the `FIXME` docstring noting this ought to live in `State.WF` and will be moved there later.
- **`LeanDev/LLBCSharp/StateWF.lean` (lines 152–154)**:
  - Added `-- FIXME:` comment immediately above `structure State.WF` noting `envIsEnvVal : ∀ id v, Ω id = some v → v.isEnvVal = Bool.true` ought to be in `State.WF` and will be moved here at a later time.
- **`LeanDev/LLBCSharp/HoleLemmas.lean` (lines 491–547)**:
  - Added `Val.isEnvVal_of_lookup` and `Val.isEnvVal_update`.
- **`LeanDev/LLBCSharp/Utils.lean` (lines 886, 1584)**, **`LeanDev/LLBCSharp/SubstAndFrame.lean` (lines 217–220, 1258)**, **`LeanDev/LLBCSharp/Join.lean` (line 198)**:
  - Added `@[simp] theorem Val.isEnvVal_applySubst` and updated all `ToAbs` inductions / `ToAbs.sharedLoan` constructors.
- **`LeanDev/LLBCSharp/ReorgPreservation.lean` (lines 940, 969, 996, 3854, 3928, 6639)**:
  - Updated all 6 `ToAbs.sharedLoan` pattern-matches.
- **`LeanDev/LLBCSharp/ReorgEdge_EndShrResBorrow.lean` (line 384)** & **`LeanDev/LLBCSharp/ReorgEdge_ExpandPairHelpers.lean` (lines 1209, 1583–1600)**:
  - Updated `ToAbs` pattern-matches and `ToAbs.expandPair` (`Val.isEnvVal_update`).
- **`LeanDev/LLBCSharp/ReorgEdge_EndMutBorrow.lean` (lines 4444–4454)**:
  - Updated `ToAbs.update_loanMut` (`Val.isEnvVal_update (v := .loanShr ℓ' v₀) (v' := .loanShr ℓ' v'₀)`).
- **`LeanDev/LLBCSharp/ReorgEdge_EndAbsHelpers.lean` (lines 2100–2104)**:
  - Added `@[simp] theorem Val.stripLoansShr_isEnvVal`.
- **`LeanDev/LLBCSharp/LLBCPlusPreservation.lean` (lines 6186, 15547–15656, 15841–15855)**:
  - Threaded `v.isEnvVal = Bool.true` through `ToAbs.exists_lookup_loanShr`, `ToAbs.exists_slot_loanShr_priv`, and `sharedBorrow_toAbs`.
- **`LeanDev/LLBCSharp/CallFraming.lean` (lines 1955, 3217, 3737–3743, 4417–4422, 6865)**:
  - Added `ValCoarsen.isEnvVal_eq` and updated `ToAbs.coarsen` and all other `ToAbs` pattern-matches.

---

## 2. Build Verification Status

- **Already built & verified (`lake build`, exit code 0, 0 `sorry`s)**:
  - `LeanDev.LLBCSharp.Syntax`
  - `LeanDev.LLBCSharp.Semantics`
  - `LeanDev.LLBCSharp.Refinement`
  - `LeanDev.LLBCSharp.HoleLemmas`
  - `LeanDev.LLBCSharp.Utils`
  - `LeanDev.LLBCSharp.SubstAndFrame`
  - `LeanDev.LLBCSharp.Join`
  - `LeanDev.LLBCSharp.Translation`
- **Blocked on `StateWF.lean` in-flight edits from the `StateWF` session when timer fired**:
  - `LLBCPlusPreservation` and `ReorgPreservation` (and transitively `CallFraming`, `ReorgEdge_*`, `Examples.Utils`) import `LeanDev.LLBCSharp.StateWF`.
  - When the stop/handoff message `#29` arrived, the separate `StateWF.lean` session still had ~8 minor errors in its new `private theorem State.AnyValTree.to_update` (~lines 2387–2424, `u.treeSum` vs `v₀.treeSum`) and `private theorem StateRel.preserves_borrowHasLoan` (~lines 2882–3239). None of those errors are in `@toabsfix`'s edits.

---

## 3. Exact Remaining Next Steps

1. **Finish `LeanDev/LLBCSharp/StateWF.lean`** so `lake --dir /usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev build LeanDev.LLBCSharp.StateWF` succeeds cleanly.
2. **Run full downstream `lake build` verification** (outside `ReorgEdge_EndAbstraction.lean`):
   ```bash
   lake --dir /usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev build \
     LeanDev.LLBCSharp.StateWF \
     LeanDev.LLBCSharp.LLBCPlusPreservation \
     LeanDev.LLBCSharp.CallFraming \
     LeanDev.LLBCSharp.Join \
     LeanDev.LLBCSharp.ReorgEdge_ExpandPair \
     LeanDev.LLBCSharp.ReorgEdge_EndAbsHelpers \
     LeanDev.LLBCSharp.ReorgEdge_EndMutBorrow \
     LeanDev.LLBCSharp.ReorgEdge_EndSharedLoan \
     LeanDev.Examples.Utils \
     LeanDev.Examples
   ```
   Fix any minor elaboration issue if any surfaces in `LLBCPlusPreservation`, `ReorgPreservation`, `CallFraming`, `ReorgEdge_EndAbsHelpers`, `ReorgEdge_EndMutBorrow`, or `Examples.Utils`, and verify `0` `sorry`s across those files.
3. **Update `LeanDev/LLBCSharp/ReorgEdge_EndAbstraction.lean`** (coordinate with `handoff_endabs.md`):
   - Update `| sharedLoan` pattern-matches on `ToAbs` to take the 5th argument `henv : v.isEnvVal = Bool.true` (and supply `henv` when constructing `.sharedLoan`).
   - Update `ReleaseAbsVals.mutBorrow` / `ReleaseAbsValsMin.mutBorrow` arms where `hv'` now has type `v'.isPlainOrIgnored = Bool.true`:
     - Use `Val.isPlainVal_of_isPlainOrIgnored_of_isEnvVal hv' henv` to discharge the former `FIXME` `sorry` where `v'.isPlainVal = Bool.true` is needed from `ToAbs.sharedLoan` + `ReleaseAbsVals.mutBorrow`!
     - Use `Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv'` wherever `v'.hasNoLoansOrBorrows = Bool.true` is still needed.
     - Available `isEnvVal` helpers: `@[simp] Val.stripLoansShr_isEnvVal`, `Val.isEnvVal_of_isPlainVal`, `Val.isEnvVal_of_lookup`, `Val.isEnvVal_update`, `@[simp] Val.isEnvVal_applySubst`.
