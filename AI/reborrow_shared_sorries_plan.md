# Plan: closing `sharedBorrow_reborrowSharedBorrow` and `sharedBorrow_reborrowSharedLoan`

Status: **Updated for Fix C**.
The stacked-loan corner is completely eliminated by `NoStackedLoanShr.not_lookup_stacked` (Sorry #1 closed in 1 line).
For Sorries #2 and #3, inner splitting is fused directly into `SharedReborrowVal` (`loanShr_split_keep` / `loanShr_split_fresh`),
and `reborrowSharedBorrow` / `reborrowSharedLoan` carry `hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃`, eliminating `splitSharedLoan`
and allowing the moved-loan fresh-wrap sub-case to be handled in a single reborrow step.

---

## 0. TL;DR

1. **Do not reprove resolution.** Call the existing `sharedBorrow_reduce_to_loanShr` (l. 14114) with the
   `ImmStepRel` witnesses that already exist:
   - `immStepRel_reborrowSharedBorrow` (l. 7006)
   - `immStepRel_reborrowSharedLoan` (l. 6704)

   These two lemmas already settle two of the three ways `p` can resolve on the right:
   - **`p` resolves with `.mut` on the right** → `borrowEdge_preserves_holds`, which already covers both
     reborrow constructors via `borrowEdge_reborrowShared*`.
   - **`p = *p'` lands directly on a loan** → `sharedBorrow_deref_preserves`, which already has
     reborrow arms (l. 13392 / 13519).

   **The only work left is the `h_in_case` obligation:** the right target `h_r` sits strictly inside the
   value `w_r` of some shared loan `loanˢ ℓ_b w_r` at hole `h₀_r`.
2. Split `h_in_case` by where `h₀_r` / `h_r` sit relative to `h_loan` and to the new abstraction
   `A_new` (§3). This gives three real sub-lemmas: **outside**, **in-fresh**, **in-keep**, plus one
   isolated stub for the stacked corner.
3. Main new infrastructure:
   - a path-correspondence lemma for `SharedReborrowVal` (§4.2);
   - a generalized `decompose_not_mut_imm` whose `hlift` accepts *related* loan contents, not only
     identical ones (§4.1);
   - closure of `SharedReborrowVal` under wrapping and splitting (§4.3);
   - a version of `borrowEdge_reborrowShared*` without the `hnotAbs`/`hnotShr` assumptions (§4.4).
4. `reborrowSharedLoan` mirrors `reborrowSharedBorrow` (§7): keep and fresh swap places, and the rewrite
   is `RewriteBorrowShrRes`, which changes the side conditions `hnoLoanShr` / `hnoMut`.

---

## 1. Goal shapes

Abbreviations for `reborrowSharedBorrow`. The input step is
`StateRel.reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq`.

```
Ω_l(h_loan) = loanˢ ℓ₀ v           SharedReborrowVal Ω_l v v_keep v_fresh
Ω₁ = Ω_l[h_loan ← loanˢ ℓ₀ v_keep]  RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω_r   (some borrowˢ ℓ₀ ↦ borrowˢ ℓ₁)
Ω_R = Ω_r.pushAbs A_new,  A_new = {absId, vals := [borrowˢ ℓ₀, loanˢ ℓ₁ v_fresh]}
```

Given `ResolvePlace Ω_R .imm p h_r`, `Ω_R(h_r) = v_r`, `v_r.canTakeImmBor`,
`SharedLoanStep Ω_R v_r v'_r ℓ_r` and `Ω_R[h_r ← v'_r] = Ω'_R`, produce `h_l, v_l, v'_l, ℓ_l, Ω'_l` with
`ResolvePlace Ω_l .imm p h_l`, `SharedLoanStep Ω_l v_l v'_l ℓ_l`, `Ω_l[h_l ← v'_l] = Ω'_l` and
`ValStateRel (borrowˢ ℓ_l) Ω'_l (borrowˢ ℓ_r) Ω'_R`.

`ValStateRel` unfolds to: for every fresh `x`,
`StateRel (Ω'_l.set x (borrowˢ ℓ_l)) (Ω'_R.set x (borrowˢ ℓ_r))`.
In every case below, this is closed by re-applying `StateRel.reborrowSharedBorrow`, possibly with a
modified partition and possibly preceded by `StateRel.splitSharedLoan` (`StateRel.trans`), after adding
`x`:
- if `ℓ_l = ℓ_r`, `x`'s borrow is left alone (`RewriteBorrowShr.set_ne_root`);
- if `ℓ_l = ℓ₀` and `ℓ_r = ℓ₁`, add `x`'s hole as one more `RewriteBorrowShr.step`. This is the same
  trick `finish_sharedBorrow_deref_step` / `hphase1` already uses (l. 13207).

`SharedLoanStep` either **reuses** an outermost `loanˢ ℓ` (state unchanged) or **wraps** a non-loan
value in a fresh `loanˢ ℓ`.

---

## 2. Existing infrastructure to reuse (all in `LLBCPlusPreservation.lean`)

| Lemma | Line | Use |
|---|---|---|
| `sharedBorrow_reduce_to_loanShr` | 14114 | Top-level reduction: handles the `.mut` and deref-on-loan cases; leaves `h_in_case`. |
| `immStepRel_reborrowSharedBorrow` / `immStepRel_reborrowSharedLoan(_refl)` | 7006 / 6704 / 6869 | `hstep` argument. `R ℓ_l ℓ_r := ℓ_l ≠ ℓ₁ ∧ ((ℓ_r = ℓ₁ ∧ ℓ_l = ℓ₀) ∨ (ℓ_r ≠ ℓ₁ ∧ ℓ_l = ℓ_r))`. |
| `ResolvePlace.of_immStepRel`, `ResolvePlaceIn.of_immStepRel`, `ResolvePlaceIn.strip_borrowShr_of_immValRel` | 3860 / 13181 | Left resolution + `Val.ImmValRel R v_l v_r` (the relation allows extra `loanShr` wrappers on either side, `sym` coarsening on the right, and borrow renaming). |
| `ResolvePlace.decompose_not_mut_imm` | 14003 | Produces `h_r = (h₀_r.step .loanShr).append vh` and the `hlift` replay. **To be generalized (§4.1).** |
| `borrowEdge_reborrowSharedBorrow` / `borrowEdge_reborrowSharedLoan` | 12133 / 12334 | Template for re-establishing the reborrow rule after reuse or fresh wrap at a hole *outside* `h_loan` (disjoint or strict prefix). Currently assumes `hnotAbs`, `hnotShr` and the same hole on both sides. **To be generalized (§4.4).** |
| `finish_sharedLoan_fresh` | 10626 | Picks a loan `ℓ` fresh on both sides and reduces the fresh-wrap case to a `StateRel` obligation. |
| `State.wrapLoanShr_prefix_lookup_update`, `State.wrapLoanShr_disjoint_lookup_update` | 10712 / 10739 | Commute "wrap `h` in `loanˢ ℓ`" with the update at `h_loan`. |
| `RewriteBorrowShr.of_wrapLoanShr`, `RewriteBorrowShrRes.of_wrapLoanShr` | 10781 / 10807 | Commute a wrap with the borrow rewrite. |
| `SharedReborrowVal.of_update_loanShr`, `.set_of_not_containsSym_fresh`, `.sizeof_and_canTakeImmBor` | 11044 / 7680 / 189 | Partition is stable under outside updates and under `set x`; sizes and imm-borrowability transfer. |
| `StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans` | 10459 | Re-establishes `hnoMut` for `reborrowSharedLoan` after adding `x`. |
| `RewriteBorrowShr.lookup_preserve_priv`, `ResolvePlace.unwrap_rewriteBorrowShr_split_priv` | 16678 / 16769 | Lookup and shape facts across the rewrite. |
| `State.update_pushAbs_of_not_insideAbs` | 11921 | Update commutes with `pushAbs A_new`. Need a sibling for holes in *other* abstractions (§4.4). |

`LLBCPlusPreservation` imports neither `ReorgPreservation` nor any `ReorgEdge_*` file. Similar helpers in
`ReorgEdge_SharedHelpers` (e.g. `State.update_pushAbs_of_absId?_ne`) must be re-proved locally with a
`_priv` suffix to avoid name clashes later.

---

## 3. Case analysis inside `h_in_case`

`h_in_case` gives `h_r = (h₀_r.step .loanShr).append vh`, `Ω_R(h₀_r) = loanˢ ℓ_b w_r`,
`w_r.lookup vh = some v_r`. Then either:
- **(a)** `h₀_r` is an environment hole: rooted at a variable, not inside an abstraction, not inside a
  shared value; or
- **(b)** `h₀_r` was reached through `*` of some `borrowˢ ℓ_b`, with `R ℓ_l ℓ_b` for a known `ℓ_l`.

By picking the innermost shared loan on the path, we may assume `vh` takes no `.loanShr` step into a
loan that has its own case below. Without loss of generality, `h₀_r` is the last loan hole on the path.

| # | Position of `h₀_r` / `h_r` on the right | Left hole `h_l` | Sub-lemma |
|---|---|---|---|
| O1 | `h₀_r` disjoint from `h_loan`, not in `A_new` | `h_r` (same hole) | `…_outside_priv` |
| O2 | `h₀_r` strictly contains `h_loan`, `h_r` not inside `h_loan` (disjoint or strict prefix) | `h_r` | `…_outside_priv` |
| F1 | `h₀_r = .abs absId 1` (`ℓ_b = ℓ₁`, `w_r = v_fresh`; origin (b) via a rewritten `borrowˢ ℓ₁`, `ℓ_l = ℓ₀`) | `h_loan.loanShr ++ ι_f(vh)` | `…_fresh_priv` |
| F2 | `h₀_r` strictly inside `A_new` slot 1 (an inner loan of `v_fresh`; origin (b)) | `h_loan.loanShr ++ ι_f(vh₀ ++ .loanShr ++ vh)` | `…_fresh_priv` |
| K1 | `h₀_r = h_loan` (`ℓ_b = ℓ₀`, `w_r = v_keep`; origin (a), or (b) via a non-rewritten `borrowˢ ℓ₀`) | `h_loan.loanShr ++ ι_k(vh)` | `…_keep_priv` |
| K2 | `h₀_r` strictly inside `v_keep` at `h_loan` (an inner kept loan; origin (b)) | analogous | `…_keep_priv` |
| — | `h₀_r` = slot 0 of `A_new` | impossible: slot 0 is a borrow, not a loan | `cases` |

`ι_f` / `ι_k` insert the `.loanShr` steps of the wrappers that sit on the *other* side of the partition
(§4.2).

### Per-case strategy

**O1 / O2 (outside).**
- The left resolves `p` to the **same hole** (`ResolvePlace.of_immStepRel` plus the hole-preservation
  part of `immStepRel_reborrowSharedBorrow`).
- `v_l` and `v_r` agree on their outer shape: `outerLoanShr?` is equal (`lookup_preserve_priv`).
- **Reuse:** `ℓ_l = ℓ_r`. If `ℓ_r = ℓ₀` then `h_r = h_loan`, which is case K1. Re-establish the rule with
  `x ↦ borrowˢ ℓ_r` exactly as in the reuse branch of `borrowEdge_reborrowSharedBorrow` (l. 12160ff).
- **Fresh:** `finish_sharedLoan_fresh`, then re-establish with the partition unchanged:
  - O1: `wrapLoanShr_disjoint_lookup_update` + `RewriteBorrowShr.of_wrapLoanShr` +
    `SharedReborrowVal.of_update_loanShr`;
  - O2: `wrapLoanShr_prefix_lookup_update`, which relocates `h_loan` to
    `(h_r.loanShr).append vh_loan`.

  This is literally the code of `borrowEdge_reborrowSharedBorrow`, minus its two flag assumptions
  (§4.4).

**F1 / F2 (inside `v_fresh`).** §4.2 gives `v.lookup vh_l = some (wrapKept ks u_l)` with
`SharedReborrowVal Ω_l u_l u_k u_f` and `u_f = v_r`. The left hole is `h_l = h_loan.loanShr ++ vh_l`. It
lands **above** the kept wrappers `ks`, because a final `ResolvePlace` hole cannot end with a `.loanShr`
step.
- **Fresh wrap** (`v_r` not a loan):
  - `ks = []`: both sides wrap with the same fresh `ℓ` (`finish_sharedLoan_fresh`). The new partition is
    `v[vh_l ← loanˢ ℓ u_l]`, `v_keep` unchanged, `v_fresh[vh ← loanˢ ℓ v_r]`
    (`SharedReborrowVal.wrap_fresh`, §4.3). Re-apply `StateRel.reborrowSharedBorrow`. `hnodupInner` and
    `huniqInner` survive because `ℓ` is fresh.
  - `ks = ℓ_a :: _` (**moved-loan case**; derivable): the left reuses the kept `ℓ_a`, the right takes a
    fresh `ℓ_r`. Close with
    `StateRel.trans (StateRel.splitSharedLoan …) (StateRel.reborrowSharedBorrow …)`:
    - split `loanˢ ℓ_a rest` into `loanˢ ℓ_a (loanˢ ℓ_r rest)`, rewriting **only** `x`'s `borrowˢ ℓ_a`
      to `ℓ_r`;
    - re-partition with `ℓ_a` kept and `ℓ_r` fresh, directly below it
      (`SharedReborrowVal.split_kept`, §4.3).

    Side conditions:
    - `ℓ_r` fresh in `Ω_l`: §4.5.
    - `hnoInner` of the split: inner loans of `v` are distinct (`hnodupInner`) and there are no mutable
      loans or borrows on `ℓ_a` (`NoMixedLoans`).
    - `hnoOuter` of the split: from `huniqInner` plus `hnodupInner`.
- **Reuse** (`v_r = loanˢ ℓ_r w`, so `ℓ_r` is a fresh-side loan of `v`):
  - `ks = []`: the left's `v_l = loanˢ ℓ_r _`, so reuse `ℓ_r`. Both states are unchanged; re-establish
    the rule with `x` added (`set_of_not_containsSym_fresh`, `RewriteBorrowShr.set_ne_root`).
  - `ks ≠ []`: **stacked corner** (§6). The left is forced to reuse the kept `ℓ_a` while the right
    reuses the live `ℓ_r`. Delegate to the stub.
- Coarsening: the right path never enters a `.sym` leaf (no steps out of `sym`). If `v_r` is itself a
  coarsened `sym σ τ`, the left's `u_l` is plain. The fresh wrap gives `loanˢ ℓ (sym σ τ)` against
  `loanˢ ℓ u_l`, still a valid `SharedReborrowVal` via `loanShr_fresh` over `sym`, and `FreshSym σ` still
  holds in the updated left state.

**K1 / K2 (inside `v_keep` at `h_loan`).** Mirror of F with keep and fresh swapped. The wrappers the left
has that `v_keep` lacks are fresh-side loans (call them `fs`).
- Fresh wrap, `fs = []`: `SharedReborrowVal.wrap_keep`.
- Fresh wrap, `fs = ℓ_a :: _`: split `ℓ_a`, re-partition with `ℓ_a` fresh and `ℓ_r` kept
  (`SharedReborrowVal.split_fresh`).
- Reuse, `fs = []`: reuse.
- Reuse, `fs ≠ []`: stacked corner (§6).
- K1 where `p` resolves exactly to `h_loan` by projection: `v_r = loanˢ ℓ₀ v_keep` is a loan, so this is
  reuse of `ℓ₀`. The left `v_l = loanˢ ℓ₀ v` also reuses `ℓ₀`; this is the reuse branch of the existing
  `borrowEdge` code.

---

## 4. New infrastructure (in order)

### 4.1 `ResolvePlace.decompose_not_mut_imm_rel` (generalize l. 14003)
Same conclusion as the original, but `hlift` is stated for a **related** left content:
```lean
(∀ Ω_l h₀_l ℓ_l w_l vh_l,
   ResolvePlace Ω_l .imm p₀ h₀_l →
   Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_l) →
   Val.PathLift w_l w_r vh vh_l →
   ResolvePlace Ω_l .imm p ((h₀_l.step .loanShr).append vh_l))
```
- `Val.PathLift w_l w_r vh vh_l` is an inductive on `vh` that replays `fst`, `snd`, `left`, `right`,
  `borrowMut` and `loanShr` steps on matching constructors. It also lets the left take **extra
  `.loanShr` steps before each step** (legal through `ResolvePlaceIn.sharedLoan`), and requires equal
  `fst` sizes for `snd`. At `here` there are no extra trailing steps, since the final hole is never a
  `.loanShr` step.
- The original lemma becomes the special case `PathLift.refl`. Proof: rerun the original induction,
  inserting `ResolvePlaceIn.sharedLoan` for each extra step. About 80 lines.
- Also add `sharedBorrow_reduce_to_loanShr_rel`, a copy of l. 14114 whose `h_in_case` receives the
  generalized `hlift`. About 40 lines: only the last branch changes.

### 4.2 Path correspondence through `SharedReborrowVal`
```lean
/-- Stack of loan wrappers. -/
def Val.wrapLoansShr : List Loan → Val → Val
  | [], u => u
  | ℓ :: ls, u => .loanShr ℓ (wrapLoansShr ls u)

theorem SharedReborrowVal.path_fresh {Ω v v_k v_f vh_f u_f}
    (h : SharedReborrowVal Ω v v_k v_f) (hl : v_f.lookup vh_f = some u_f) :
  ∃ vh_l ks u_l u_k vh_k,
    Val.PathLift v v_f vh_f vh_l ∧
    v.lookup vh_l = some (Val.wrapLoansShr ks u_l) ∧        -- ks = kept wrappers just above
    v_k.lookup vh_k = some (Val.wrapLoansShr ks u_k) ∧
    SharedReborrowVal Ω u_l u_k u_f ∧
    (∀ ℓ w, u_l ≠ .loanShr ℓ w ∨ ∃ w_k, u_k ≠ .loanShr ℓ w_k)  -- ks maximal (top of u_l not kept)
```
- `path_keep` is the mirror statement with fresh wrappers `fs` on the keep side.
- Proof: induction on `hpart`, generalizing `vh_f` (cases via `Hole.ValHole.cases_head`).
  `loanShr_keep` adds to `ks` or extends `vh_l` with a `.loanShr` step; `sym` has no proper sub-paths;
  `pair` needs the `hfst` size equality from `sizeof_and_canTakeImmBor`.
- About 150–200 lines each. Factor out a common "path into a partition" lemma if possible.

### 4.3 Closure of `SharedReborrowVal` under the two rewrites
- `wrap_fresh`: from `path_fresh` with `ks = []`, `u_f` not a loan and `u_l` not a loan:
  `SharedReborrowVal Ω' (v[vh_l ← loanˢ ℓ u_l]) v_k (v_f[vh_f ← loanˢ ℓ u_f])`, for any `Ω'` that keeps
  the needed `FreshSym` facts (use `mono_freshSym`).
- `wrap_keep`: mirror.
- `split_kept`: with `ks = ℓ_a :: ks'`, splitting at the hole of `ℓ_a` gives
  `SharedReborrowVal Ω' v'' v_k (v_f[vh_f ← loanˢ ℓ_r u_f])`, where
  `v'' = v[vh_l ← loanˢ ℓ_a (loanˢ ℓ_r (wrapLoansShr ks' u_l))]`. Uses `loanShr_keep ∘ loanShr_fresh`.
- `split_fresh`: mirror.
- Bookkeeping lemmas, about 30 lines each:
  - `allLoansShr` of the new value is a permutation of the old one with `ℓ` / `ℓ_r` added
    (`hnodupInner`);
  - `huniqInner` transfers.
- All four are inductions on `hpart` along the path, ~60–100 lines each. They are easier if 4.2 returns a
  "zipper" (context plus focus) instead of raw lookups. Decide before starting.

### 4.4 Generalize `borrowEdge_reborrowShared*` (l. 12133 / 12334)
- Replace `hnotAbs` / `hnotShr` with explicit positional hypotheses:
  - `(hpos : h_loan.Disjoint h ∨ (h.IsPrefixOf h_loan ∧ h ≠ h_loan))`;
  - `(hnotNew : h.absId? ≠ some absId)`;
  - uniqueness from `Ω_l.WF` (`allUniqueAbs.uniqueAbsIn`).
- Where the flags were used, use instead:
  - `Hole.not_strict_prefix_of_loanShr_not_insideSharedValue` → `hpos` directly;
  - `update_pushAbs_of_not_insideAbs` → new `State.update_pushAbs_of_absId?_ne_priv`, plus the matching
    lookup lemma;
  - `update_self_of_lookup_not_insideAbs` → `update_self_of_lookup_uniqueAbsIn`.
- Keep the old lemmas as wrappers so that `borrowEdge_preserves_holds` (l. 12939 / 13003) is unchanged.
- About 50 lines of diff per lemma.

### 4.5 Freshness transfer
```lean
theorem reborrowSB_freshLoan_back : Ω_R.FreshLoan ℓ → Ω_l.FreshLoan ℓ ∧ ℓ ≠ ℓ₀ ∧ ℓ ≠ ℓ₁
```
`SharedReborrowVal` preserves loan identifiers (plain subtrees have none), the rewrite only renames
borrows, and both `ℓ₀` and `ℓ₁` occur in `A_new`. A `reborrowSL` twin is needed too.

---

## 5. Assembly

```lean
private theorem sharedBorrow_reborrowSharedBorrow … := by
  have hrel := StateRel.reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq
  refine sharedBorrow_reduce_to_loanShr_rel hΩ_l hrel
    (immStepRel_reborrowSharedBorrow hloan hpart hfreshLoan hupd hrew) hres_r hlook_r himm_r hloan_r hupd_r ?_
  intro p₀ h₀_r ℓ_b w_r vh rfl hlook₀_r hlook_vh horigin
  -- classify h₀_r (§3 table) with Hole.IsPrefixOf / Disjoint and decompose_lookup
  rcases … with O | F | K
  · exact sharedBorrow_reborrowSharedBorrow_outside_priv …
  · exact sharedBorrow_reborrowSharedBorrow_fresh_priv …   -- may call the stacked stub
  · exact sharedBorrow_reborrowSharedBorrow_keep_priv …    -- may call the stacked stub
```
- `…_outside_priv`: about 150 lines, mostly calls to the generalized `borrowEdge` from §4.4.
- `…_fresh_priv` and `…_keep_priv`: about 250 lines each.

---

## 6. The stacked-reuse corner (shared with sorry #1)

**Statement of the stub** `sharedBorrow_reborrow_stacked_priv`. The right reuses a loan `ℓ_r` sitting in
`v_fresh` (or `v_keep`). On the left, the same loan is directly nested under a non-empty stack of
other-side wrappers `ks = ℓ_a :: _`. The left's resolution is forced to stop on top of `ℓ_a`, so it can
only reuse `ℓ_a`. The required
`StateRel (Ω_l + x ↦ borrowˢ ℓ_a) (Ω_R + x ↦ borrowˢ ℓ_r)` has the same shape as in §3 of
`shared_borrow_preserves_plan.md`: a borrow of a live, already-borrowed loan cannot be redirected by any
current rule.

Notes for the decision, beyond the candidates already listed in `shared_borrow_preserves_plan.md` §3:
- **No partition restriction removes both variants.**
  - The corner occurs in a fresh-under-kept stack on the `v_fresh` side (F) and in a kept-under-fresh
    stack on the `v_keep` side (K).
  - "Direct stacks go entirely to one side" removes both corners, but **breaks the moved-loan fresh-wrap
    case** in §3: the split there puts a fresh loan directly under a kept one.
  - Changing `SharedLoanStep` to reuse the innermost loan instead of the outermost just moves the
    mismatch to the other variant.
- **A new `StateRel` rule** would fix #1, #2 and #3 together. The candidate shifts a borrow from an outer
  loan to the directly nested one: `x ↦ borrowˢ ℓ_a` becomes `x ↦ borrowˢ ℓ_b` under
  `loanˢ ℓ_a (loanˢ ℓ_b v)`.
  - Cost: one new case in every `StateRel` induction, including all `ReorgEdge_*` files,
    `LLBCPlusPreservation`, `CallFraming` and `StateWF` preservation.
  - The `endSharedLoan` edges are the soundness risk: on the right, `ℓ_a` may end before `x` dies.
- **Normal-form argument.** If all left states that actually occur, i.e. concrete LLBC+ states, have no
  directly nested `loanˢ`, the corner may be avoidable. But the `trans` case of the `StateRel` induction
  feeds intermediate states that may have nested loans (from `splitSharedLoan`). This would need a
  re-architecture, e.g. normalising derivations.

**Recommendation:** implement everything in §3–§5 with the stacked case delegated to the single stub, so
that #1, #2 and #3 reduce to **one** open lemma. Then take the design decision once.

---

## 7. `reborrowSharedLoan`: deltas

```
Ω₁ = Ω_l[h_loan ← loanˢ ℓ₁ v_fresh]   (fresh side stays at h_loan)
RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂        (shared AND reserved borrows of ℓ₀ ↦ ℓ₁)
Ω_R = Ω₂.pushAbs {borrowˢ ℓ₁, loanˢ ℓ₀ v_keep}
side conditions: hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀,
                 hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀)
```
- Roles swap:
  - **F-cases** are now at `h_loan` (environment side): the left content is `v`, the right is
    `v_fresh`, reached via rewritten `borrowˢ ℓ₁` or via `.mut` resolution.
  - **K-cases** are in `A_new` slot 1: the right is `v_keep`, reached via *non-rewritten*
    `borrowˢ ℓ₀`.

  The same §4.2 / §4.3 lemmas apply with the sides exchanged.
- The `hstep` witness is `immStepRel_reborrowSharedLoan`. When `Ω₁ = Ω₂`, `immStepRel_reborrowSharedLoan_refl`
  gives a sharper `R`. Follow the `hnoMut` split as in `sharedBorrow_deref_preserves` (l. 13392 vs
  13432).
- Re-establishing the side conditions after adding `x ↦ borrowˢ ℓ` or wrapping:
  - **`hnoLoanShr`:** the new loan `ℓ` is `≠ ℓ₀` by §4.5; `x` adds no loan.
  - **`hnoMut`:** if `x`'s borrow gets rewritten (`ℓ_l = ℓ₀`, `ℓ_r = ℓ₁`), the derivation is no longer
    `Ω₁ = Ω₂`. Use `StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans` (l. 10459), as
    `borrowEdge_reborrowSharedLoan` does (l. 12405).
  - **The split:** the `splitSharedLoan` + reborrow composition in the moved-loan case needs `hnoMut`
    for the composed derivation. Prove a small lemma that `hnoMut` is stable under extending the
    rewrite.
  - `RewriteBorrowShrRes.of_wrapLoanShr` already exists.
- `borrowRes` holes cannot be dereferenced (`derefSharedBorrow` only follows `borrowShr`). Their rewriting
  only affects lookups (`lookup_preserve` analogue for `Res`; check whether a `_priv` version exists,
  else ~40 lines).

Estimated size: about 70% of the `reborrowSharedBorrow` effort on top of shared infrastructure.

---

## 8. Milestones (each ≤ ~150 lines and LSP-verified before moving on)

| # | Deliverable | Verify |
|---|---|---|
| M0 | §4.4: generalized `borrowEdge_reborrowShared*_priv` + old lemmas as wrappers | `lean_diagnostic_messages` with `start_line`/`end_line` around l. 12100–12600; `borrowEdge_preserves_holds` still compiles |
| M1 | §4.1: `Val.PathLift`, `decompose_not_mut_imm_rel`, `sharedBorrow_reduce_to_loanShr_rel` | the existing callers still compile; optionally switch one caller as a smoke test |
| M2 | §4.5: freshness transfer (both constructors) | — |
| M3 | §4.2: `path_fresh`, `path_keep` | `lean_goal` spot checks |
| M4 | §4.3: `wrap_fresh/keep`, `split_kept/fresh`, `allLoansShr` bookkeeping | — |
| M5 | `…_outside_priv` (O1/O2) for `reborrowSharedBorrow` | — |
| M6 | `…_fresh_priv` (F1/F2) incl. moved-loan split; stacked → stub | — |
| M7 | `…_keep_priv` (K1/K2); stacked → stub | — |
| M8 | Assemble `sharedBorrow_reborrowSharedBorrow` (§5) | `sorry` count in file drops by one |
| M9 | `reborrowSharedLoan` mirror (§7) | `sorry` count drops by one |
| M10 | Design decision for the stacked stub (with #1) | `#print axioms rvalEdgeCaseHyp_holds` has no `sorryAx` |

**Workflow notes**
- `LLBCPlusPreservation.lean` is about 18k lines. Use `lean_diagnostic_messages` with
  `start_line`/`end_line` and `timeout_s`, and `lean_multi_attempt` for tactic exploration. Do one
  `lake build LeanDev.LLBCSharp.LLBCPlusPreservation` per milestone.
- Put new lemmas directly above `sharedBorrow_reborrowSharedBorrow` (≈ l. 17750). They need many
  `private` helpers from this file, so a separate file is not an option.
- Another session may be editing this file (it happened on 2026-10-31). Coordinate before starting, or
  work in a `share` / `branch` workspace.

**Risks / open checks**
1. **`decompose_not_mut_imm` and the innermost loan.** If it does not pick the innermost loan on the
   path, either add a "last loan" variant or handle O2/K paths that pass through a nested loan by
   re-decomposing.
2. **Mixed stacks in the moved-loan split.** The split needs every wrapper in `ks'` below `ℓ_a` to stay
   on the keep side, so check that `split_kept` handles a mixed `ks'` correctly.
3. **Fresh symbols.** `FreshSym` for the coarsened symbols must survive the updates at `h_l` and `x`
   (`set_of_not_containsSym_fresh` needs the inserted values to be symbol-free — true for `borrowˢ` and
   `loanˢ ℓ u_l` with `u_l` from `Ω_l`).
4. **Size of §4.2.** If the `ValHole`-based statements get unwieldy, switch to an explicit zipper /
   context representation of partitions before M4.
