# Proof Status & Next Steps: `sharedBorrow_preserves_holds`

Target theorem: `sharedBorrow_preserves_holds` (wired into `rvalEdgeCaseHyp_holds`) at the end of
`lean-dev/LeanDev/LLBCSharp/LLBCPlusPreservation.lean`.

---

## 1. Current Status (20 / 22 constructors proved; 3 isolated `sorry` stubs)

- **LSP / `lake build`**: 0 errors. Exactly 3 declarations use `sorry`, all private stubs with precise
  statements (search for `sorry` in the file):
  1. `sharedBorrow_absEndSharedLoan_stacked_priv` — the stacked-`loanShr` corner of `absEndSharedLoan`
     (see §3; **probably unprovable as stated**, needs a design decision).
  2. `sharedBorrow_reborrowSharedBorrow` — whole constructor.
  3. `sharedBorrow_reborrowSharedLoan` — whole constructor.
- **No wildcard arm any more**: `sharedBorrow_preserves_base_priv` now takes 9 per-constructor
  hypotheses (`h_toAbs`, `h_mergeAbs`, `h_freshSharedLoan`, `h_splitSharedLoan`, `h_reborrowSharedLoan`,
  `h_absEndSharedLoan`, `h_reborrowSharedBorrow`, `h_absDeconstructPair`, `h_absDeconstructSum`), each
  phrased with the abbreviation `SharedBorrowStepGoal Ω_a Ω_b p`; `sharedBorrow_preserves_holds`
  instantiates them with the standalone `sharedBorrow_*` lemmas. Filling the 3 stubs finishes the theorem.

### Completed constructors (20 / 22)
Inline in `sharedBorrow_preserves_base_priv` (13): `refl`, `trans`, `clearAbs`, `freshSharedBorrow`,
`anonValue`, `substLoan`, `toSymbolic`, `reborrowMutBorrow`, `moveValue`, `freshMutLoan`, `absPerm`,
`absClearValue`, `absEndDupSharedBorrow`.

Standalone lemmas (7): `sharedBorrow_toAbs`, `sharedBorrow_mergeAbs`, `sharedBorrow_freshSharedLoan`,
`sharedBorrow_splitSharedLoan`, `sharedBorrow_absDeconstructPair`, `sharedBorrow_absDeconstructSum`,
`sharedBorrow_absEndSharedLoan` (all sub-cases except the stacked corner).

### Infrastructure added in this round (all right above `sharedBorrow_preserves_holds`)
- `hasNoBorrows_of_loanShr_update_priv` — `hasNoBorrows` stable under inserting a `.loanShr` wrapper
  inside a `.loanShr` slot (used by both `absDeconstruct*`).
- `ResolvePlace.unwrap_absEndSharedLoan_priv` — hole pull-back across `Ω_r = Ω_l[h₀ ← v]` with
  `Ω_l(h₀) = loanˢ ℓ v`: result is (a) same hole when `¬ h₀.IsPrefixOf h_r`, (b) `(h₀.step .loanShr).append vh`
  when `h_r = h₀.append vh`, or (c) `h₀` itself when `h_r = h₀` was reached by a *projection* rule.
- `absEndSharedLoan_post_rel_priv` — closes every `absEndSharedLoan` sub-case with
  `StateRel.absEndSharedLoan` after adding `x ↦ borrowˢ ℓ'`, `ℓ' ≠ ℓ`.
- `sharedBorrow_absEndSharedLoan_not_prefix_priv` — case (a): disjoint → `finish_sharedBorrow_same_hole`;
  strict prefix → `finish_sharedLoan_fresh` + `State.wrapLoanShr_prefix_lookup_update`.
- `sharedBorrow_absEndSharedLoan` — dispatch; case (b) via `State.update_append_inv` + `State.update_idem`;
  case (c) with `v` not a `.loanShr` via `StateRel.substLoan` (`State.substLoan_of_update_loanShr_fresh`),
  or `refl` when `ℓ_r = ℓ`; case (c) with `v = .loanShr ℓ_r w₀` delegated to the stacked stub.

### Older reusable reduction infrastructure
- Same-hole: `ResolvePlace.of_same_hole_imm`, `ResolvePlace.of_lookup_eq_on_prop`, `finish_sharedBorrow_same_hole`.
- `.loanShr`-container: `ResolvePlace.decompose_not_mut_imm`, `sharedBorrow_reduce_to_loanShr`,
  `finish_sharedBorrow_loanShr_pair` (both assume the **same** loan content `w_r` on both sides).
- Region-abstraction slots: `sharedBorrow_updateAbsVals_slot_rel`, `val_congr_of_lookup_update_priv`.
- Shared-loan unwrapping: `ResolvePlace.unwrap_freshSharedLoan_priv`, `RewriteBorrowShr.lookup_preserve_priv`,
  `ResolvePlace.unwrap_rewriteBorrowShr_split_priv`, `ResolvePlace.unwrap_absEndSharedLoan_priv`.

---

## 2. Remaining work

### `reborrowSharedBorrow` / `reborrowSharedLoan` (2 stubs)
Right-hand state: `Ω₂.pushAbs A_new` with `A_new.vals = [borrowˢ ℓ₀, loanˢ ℓ₁ v_fresh]` (resp.
`[borrowˢ ℓ₁, loanˢ ℓ₀ v_keep]`), `Ω₂` = `RewriteBorrowShr(Res) ℓ₀ ℓ₁` of `Ω_l[h_loan ← loanˢ ℓ₀ v_keep]`
(resp. `loanˢ ℓ₁ v_fresh`), with `SharedReborrowVal Ω_l v v_keep v_fresh`.

Why the existing reduction does not apply: `v_keep` / `v_fresh` differ from `v` (inner `.loanShr` wrappers
are partitioned between them; plain subtrees of `v_fresh` may be coarsened to fresh `.sym`). Both
`sharedBorrow_reduce_to_loanShr`'s `hlift` and `finish_sharedBorrow_loanShr_pair` require identical loan
contents, and derefs of rewritten `borrowˢ ℓ₁` jump into `A_new` on the right but into `h_loan` on the left.

Needed pieces:
1. A `ResolvePlace` lifting lemma through `SharedReborrowVal` (paths in `v_keep`/`v_fresh` map to paths in
   `v` with extra `.loanShr` steps; `.sym` leaves are atomic so right-hand paths never enter them), covering
   resolution into `A_new` slot 1 and into `h_loan`, plus the `RewriteBorrowShr(Res)` borrow renaming
   (`borrowˢ ℓ₁` right ↔ `borrowˢ ℓ₀` left) — generalising `ResolvePlace.unwrap_rewriteBorrowShr_split_priv`.
2. `SharedReborrowVal` closure under inserting a `.loanShr ℓ'` wrapper at a position of `v_keep`
   (`loanShr_keep`) or `v_fresh` (`loanShr_fresh`, including over a coarsened `.sym` leaf), to re-establish
   `StateRel.reborrowShared*` on the post-states; `SharedReborrowVal.of_update_loanShr` /
   `set_of_not_containsSym_fresh` exist for updates outside `h_loan` (see `borrowEdge_reborrowSharedBorrow`,
   which handles exactly the `h` ∉ abs / ∉ shared-value situation and is the template for the outer cases).
3. **Corner cases of the same flavour as §3** (to isolate, not solve):
   - stacked: `SharedReborrowVal` strips an outer `loanˢ ℓ_a` exposing a nested `loanˢ ℓ_b`; right reuses `ℓ_b`,
     left reuses `ℓ_a`.
   - moved loan: `v` has `loanˢ ℓ_r w` at a position that is *moved* to the other side; the side where it was
     stripped now holds plain `w`, so the right takes a *fresh* loan while the left reuses `ℓ_r` (or vice versa).
     `SharedReborrowVal` preserves loan ids, so the post-states are not related by `reborrowShared*` with a
     modified partition either.

### Final build verification
`lake --dir=lean-dev build LeanDev.LLBCSharp.LLBCPlusPreservation` (0 errors; 3 `sorry` warnings expected).

---

## 3. Stacked-`loanShr` corner (decision pending)
**Full write-up: `AI/stacked_loanshr_corner.md`** (ingredients, concrete instance, forced choices,
invariant-based non-derivability argument, derivable sub-case, semantic assessment, recurrence in the
reborrow rules, options with costs, checklist).

Short version:
`Ω_l = {y ↦ bˢ ℓ_r, z ↦ bˢ ℓ_a, A[lˢ ℓ_a (pair (lˢ ℓ (lˢ ℓ_r 5)) 7)]}`, `Ω_r = Ω_l[h₀ ← lˢ ℓ_r 5]` (valid
`absEndSharedLoan`), `p = (*z).fst`. Right reuses `ℓ_r`; left is forced to `h_l = h₀` and reuses the outer `ℓ`.
Target `{x ↦ bˢ ℓ, …} ≤ {x ↦ bˢ ℓ_r, …}` appears underivable: no rule removes a borrowed loan, and every
borrow-rewriting rule targets a *fresh* loan (never the live `ℓ_r` that `y` also borrows). Derivable only if
`ℓ_r` has no other borrower (`absEndSharedLoan ℓ_r`, then `substLoan`). Semantically harmless (both states
behave the same) — an incompleteness of `StateRel`, not an unsoundness.

Candidate fixes: (1) new `StateRel` rule collapsing `lˢ ℓ₀ (lˢ ℓ₁ v)` + rewriting `ℓ₀`-borrows to `ℓ₁`;
(2) `SharedLoanStep` reuses the innermost loan of a `.loanShr` stack; (3) side-condition `v ≠ .loanShr _ _`
on `absEndSharedLoan` (and analogues for the reborrow rules' partitions).
