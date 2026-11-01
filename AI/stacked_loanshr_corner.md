# The Stacked‑`loanShr` Corner of `sharedBorrow_preserves_holds`

Status: **RESOLVED via Fix C (Eliminating Stacked Shared Loans and Fusing Splitting)**.
See implementation plan:
- Adding `NoStackedLoanShr` invariant to `State.WF` (forbidding directly nested `.loanShr _ (.loanShr _ _)`).
- Deleting `StateRel.splitSharedLoan` (which was the only rule producing stacked shared loans).
- Adding `hnotStepShr : ∀ h', h ≠ .step h' .loanShr` to `StateRel.freshSharedLoan`.
- Extending `SharedReborrowVal` with `splits : List (Loan × Loan)` and constructors `loanShr_split_keep` and `loanShr_split_fresh`.
- Upgrading `StateRel.reborrowSharedBorrow` and `StateRel.reborrowSharedLoan` with `RewriteBorrowShrList splits Ω₂ Ω₃`.
- The unreachable `vh = .here` branch in `sharedBorrow_freshSharedLoan` (the only non-inductive call site of `splitSharedLoan`) is discarded by `ResolvePlace.ne_step_loanShr_of_not_loanShr`.
- `sharedBorrow_absEndSharedLoan_stacked_priv` closes trivially by contradiction with `hΩ_l.noStackedLoanShr.not_lookup_stacked`.

---

## 1. TL;DR

`absEndSharedLoan` may end a *dead* shared loan `loanˢ ℓ` whose content is itself a shared loan
`loanˢ ℓ_r w` (a "stack" `loanˢ ℓ (loanˢ ℓ_r w)`, as produced by `splitSharedLoan` and the two
reborrow rules). Afterwards the abstract state holds `loanˢ ℓ_r w` where the concrete state holds the
stack. If a place `p` resolves *by a projection rule* exactly to that hole, `E-SharedBorrow` on the
abstract side reuses the inner loan `ℓ_r`, while on the concrete side `SharedLoanStep` is forced to
reuse the **outer** loan `ℓ` — resurrecting a dead loan. The resulting pair of states
`{x ↦ borrowˢ ℓ, …}` vs. `{x ↦ borrowˢ ℓ_r, …}` is not related by any `StateRel` derivation as soon as
`ℓ_r` has another borrower (an invariant argument is in §5). It *is* related when `ℓ_r` has no other
borrower (§6). Operationally the two states are indistinguishable (§7), so this is an incompleteness
of the refinement relation, not an unsoundness of the semantics.

---

## 2. Ingredients (Lean definitions involved)

| Item | Where | What matters here |
|---|---|---|
| `SharedLoanStep Ω v v' ℓ` | `Semantics.lean` | `(∃ v'', v = .loanShr ℓ v'' ∧ v' = v) ∨ ((∀ ℓ₀ v'', v ≠ .loanShr ℓ₀ v'') ∧ Ω.FreshLoan ℓ ∧ v' = .loanShr ℓ v)`. **If `v` is a `.loanShr`, the outermost loan id is reused; there is no choice.** |
| `EvalRval.sharedBorrow` (`E-SharedBorrow`) | `Semantics.lean` | `ResolvePlace Ω .imm p h`, `Ω.lookup h = some v`, `v.canTakeImmBor`, `SharedLoanStep Ω v v' ℓ`, `Ω.update h v' = some Ω'` ⇒ result `borrowˢ ℓ`. |
| `ResolvePlace` / `ResolvePlaceIn` | `Holes.lean` | In `imm` mode, `ResolvePlaceIn.sharedLoan` may step *through* a `loanˢ` **before** a projection; `ResolvePlace` itself always ends with `base`, a projection (`projPair*`, `projSum*`), `derefMutBorrow` or `derefSharedBorrow`. Hence a `loanˢ` sitting *at* the resolved hole is never skipped. |
| `StateRel.absEndSharedLoan` | `Refinement.lean` | `h.insideAbs`, `Ω_l(h) = loanˢ ℓ v`, `¬ Ω_l.containsBorrowShrRes ℓ`, `Ω_l[h ← v] = Ω_r`, `Ω_r.FreshLoan ℓ`. **No side condition on the shape of `v`.** |
| `StateRel.splitSharedLoan` | `Refinement.lean` | `Ω[loanˢ ℓ₀ v, borrowˢ ℓ₀…] ≤ Ω[loanˢ ℓ₀ (loanˢ ℓ₁ v), borrowˢ ℓ₁…]` — creates a stack whose *outer* loan is dead. |
| `StateRel.reborrowSharedBorrow/Loan` + `SharedReborrowVal` | `Refinement.lean` | `loanShr_keep` / `loanShr_fresh` move inner `loanˢ` wrappers between `v_keep` and `v_fresh`; placing `v_keep`/`v_fresh` under `loanˢ ℓ₀`/`loanˢ ℓ₁` also creates stacks. |
| `sharedBorrow_preserves` (field of `RvalEdgeCaseHyp`) | `LLBCPlusPreservation.lean` | Given `Ω_l ≤ Ω_r` and an `E-SharedBorrow` step on `Ω_r`, produce an `E-SharedBorrow` step on `Ω_l` with `ValStateRel (borrowˢ ℓ_l) Ω'_l (borrowˢ ℓ_r) Ω'_r`, i.e. `∀ x fresh, Ω'_l[x ↦ borrowˢ ℓ_l] ≤ Ω'_r[x ↦ borrowˢ ℓ_r]`. |

How stacks `loanˢ ℓ (loanˢ ℓ' w)` arise in the range of `≤`:
- `splitSharedLoan` (by construction);
- `reborrowSharedBorrow` with `SharedReborrowVal.loanShr_keep` at the root of `v` (`h_loan` then holds `loanˢ ℓ₀ (loanˢ ℓ' v_k)`), or `loanShr_fresh` at the root (slot 1 of the new abstraction holds `loanˢ ℓ₁ (loanˢ ℓ' v_f)`);
- `reborrowSharedLoan` symmetrically.
`freshSharedLoan` and the fresh branch of `SharedLoanStep` explicitly refuse to wrap a `.loanShr`, so stacks never arise from the operational semantics itself — only from the refinement rules.

---

## 3. Where the corner sits in the proof

`sharedBorrow_absEndSharedLoan` first applies `ResolvePlace.unwrap_absEndSharedLoan_priv`
(`Ω_r = Ω_l[h₀ ← v]`, `Ω_l(h₀) = loanˢ ℓ v`), which classifies the right‑hand resolution `h_r`:

| Case | Left hole | Status |
|---|---|---|
| (a) `¬ h₀.IsPrefixOf h_r` | `h_r` itself | proved (`…_not_prefix_priv`) |
| (b) `h_r = h₀.append vh` | `(h₀.step .loanShr).append vh` | proved |
| (c) `h_r = h₀`, reached by a **projection** rule | `h₀` itself (value `loanˢ ℓ v`) | `v` not a `.loanShr`: proved via `substLoan`; **`v = .loanShr ℓ_r w₀`: the stub** |

Why (c) cannot be redirected: when `h₀ = h'.step δ` is produced by `projPairFst` etc., the last rule
fixes the hole; `ResolvePlace` has no rule that appends a `.loanShr` step after a projection. The
`derefSharedBorrow` way of reaching `h₀` (through a `borrowˢ ℓ_r`) is *not* in case (c): the pull‑back
lemma sends it to case (b) with `vh = .here`, i.e. to `h₀.step .loanShr` on the left, where everything
works. So the corner is exactly "projection into a stacked loan".

In (c) with `v = .loanShr ℓ_r w₀` every component of the left step is forced:
`h_l = h₀`, `v_l = loanˢ ℓ (loanˢ ℓ_r w₀)`, `SharedLoanStep` ⇒ `ℓ_l = ℓ`, `v'_l = v_l`, `Ω'_l = Ω_l`
(`update_self`). On the right: `SharedLoanStep` ⇒ `ℓ_r` reused, `Ω'_r = Ω_r`. The stub's statement is
therefore precisely the remaining obligation:

```lean
ValStateRel (.borrowShr ℓ) Ω_l (.borrowShr ℓ_r) Ω_r
-- i.e. ∀ x fresh, StateRel (Ω_l.set x (borrowˢ ℓ)) (Ω_r.set x (borrowˢ ℓ_r))
```

---

## 4. A concrete instance

Loans `ℓ_a, ℓ, ℓ_r` pairwise distinct, abstraction id `A`, variables `x y z`.

```
Ω_l = { y ↦ borrowˢ ℓ_r,  z ↦ borrowˢ ℓ_a,
        A[ loanˢ ℓ_a (pair (loanˢ ℓ (loanˢ ℓ_r 5)) 7) ] }

Ω_r = { y ↦ borrowˢ ℓ_r,  z ↦ borrowˢ ℓ_a,
        A[ loanˢ ℓ_a (pair (loanˢ ℓ_r 5)          7) ] }

h₀  = ((Hole.abs A 0).step .loanShr).step .fst
p   = (*z).fst
```

Checks:
- `Ω_l.WF`: one abstraction (`AllUniqueAbs`), no loan id appears as both `loanˢ` and `loanᵐ`
  (`NoMixedLoans`), no symbolic values, no mutable loans/borrows, every `borrowˢ` has a `loanˢ`
  (`BorrowShrResHasLoan`: `ℓ_r` and `ℓ_a` both have loans).
- `StateRel.absEndSharedLoan` applies: `h₀.insideAbs = true`; `Ω_l.lookup h₀ = some (loanˢ ℓ (loanˢ ℓ_r 5))`;
  `¬ Ω_l.containsBorrowShrRes ℓ` (nobody borrows `ℓ`); `Ω_l.update h₀ (loanˢ ℓ_r 5) = some Ω_r`;
  `Ω_r.FreshLoan ℓ`; `h₀.UniqueAbsIn Ω_l`.
- Right‑hand `E-SharedBorrow` on `p`:
  `base z` → `derefSharedBorrow` (`z ↦ borrowˢ ℓ_a`, loan at `Hole.abs A 0`) → `ResolvePlaceIn.sharedLoan`
  (`(abs A 0).step .loanShr` holds the pair) → `projPairFst` ⇒ `h_r = h₀`;
  `v_r = loanˢ ℓ_r 5`, `canTakeImmBor` holds (`5`), `SharedLoanStep` reuses `ℓ_r`, `Ω'_r = Ω_r`,
  result `borrowˢ ℓ_r`.
- Left‑hand resolution is the same derivation (the pair is still a pair), so `h_l = h₀`,
  `v_l = loanˢ ℓ (loanˢ ℓ_r 5)`, `canTakeImmBor` holds, `SharedLoanStep` reuses `ℓ`, `Ω'_l = Ω_l`,
  result `borrowˢ ℓ`.

Required conclusion, for every fresh `x`:

```
L := { x ↦ borrowˢ ℓ,   y ↦ borrowˢ ℓ_r, z ↦ borrowˢ ℓ_a, A[loanˢ ℓ_a (pair (loanˢ ℓ (loanˢ ℓ_r 5)) 7)] }
  ≤
R := { x ↦ borrowˢ ℓ_r, y ↦ borrowˢ ℓ_r, z ↦ borrowˢ ℓ_a, A[loanˢ ℓ_a (pair (loanˢ ℓ_r 5)          7)] }
```

---

## 5. Why `L ≤ R` is not derivable (invariant argument)

Claim: the predicate

> **P(Ω)**: if `Ω (.var x) = some (borrowˢ a)` and `Ω (.var y) = some (borrowˢ b)` then `a ≠ b`

is preserved by every `StateRel` constructor. `P(L)` holds (`ℓ ≠ ℓ_r`), `P(R)` fails (both `ℓ_r`),
hence no derivation of `L ≤ R` exists (by induction on the derivation, `refl`/`trans` being trivial).

Preservation, rule by rule. Two facts drive it:

1. **No rule writes a `borrowˢ` into an environment variable that did not already hold a `borrowˢ`.**
   The rules that create `borrowˢ` values put them into *unnamed* bindings (`freshSharedBorrow`,
   `moveValue`) or into abstractions (`toAbs`, `reborrowShared*` slot 0). Rules that update an
   arbitrary hole `h` produce a `.sym` (`toSymbolic`, needs a plain value), `⊥` (`moveValue`),
   `loanᵐ`/`borrowᵐ` (`freshMutLoan`, `reborrowMutBorrow`), a `loanˢ` wrapper (`freshSharedLoan`,
   `splitSharedLoan`), or the loan *content* (`absEndSharedLoan`, reborrows). So after a step, if `x`
   holds `borrowˢ a'`, it held some `borrowˢ a` before.
2. **Every rule that changes the loan id of an existing `borrowˢ` renames it to a loan that is fresh
   in the pre‑state**, and applies the same renaming to every borrow it touches:
   - `substLoan ℓ_new ℓ_old` — `ℓ_new` fresh, all occurrences of `ℓ_old` renamed;
   - `splitSharedLoan` (`RewriteBorrowShr ℓ₀ ℓ₁`), `reborrowSharedBorrow` (`RewriteBorrowShr ℓ₀ ℓ₁`),
     `reborrowSharedLoan` (`RewriteBorrowShrRes ℓ₀ ℓ₁`) — `ℓ₁` fresh (`hfreshLoan`), some or all
     `borrowˢ ℓ₀` become `borrowˢ ℓ₁`.
   All other rules (`toAbs`, `mergeAbs`, `clearAbs`, `absPerm`, `absClearValue`, `absDeconstruct*`,
   `absEndDupSharedBorrow`, `absEndSharedLoan`, `anonValue`, `freshSharedBorrow`, `freshSharedLoan`,
   `freshMutLoan`, `reborrowMutBorrow`, `toSymbolic`, `moveValue`) leave the loan ids of environment
   `borrowˢ` values unchanged (they may delete the binding, which keeps `P` vacuously true).

Given `P(Ω)` with `x ↦ borrowˢ a`, `y ↦ borrowˢ b`, `a ≠ b`: a renaming `c ↦ ℓ₁` with `ℓ₁` fresh sends
`{a, b}` to `{a, ℓ₁}`, `{ℓ₁, b}` or (only if `a = b`, excluded) `{ℓ₁, ℓ₁}`; in every case the images
stay distinct because `ℓ₁ ∉ {a, b}`. Hence `P` is preserved. ∎ (informal; a Lean proof would be a
straightforward but long induction over `StateRel`.)

Intuition: `≤` can *split* a loan into fresh pieces, *end* loans without borrowers, and *rename*
loans to fresh ones, but it can never *merge* two live loans, and that is what `L ≤ R` asks for.

---

## 6. The sub‑case that *is* derivable

If `ℓ_r` has no borrower other than the new `x` (drop `y` from §4):

```
L' = { x ↦ borrowˢ ℓ, z ↦ …, A[loanˢ ℓ_a (pair (loanˢ ℓ (loanˢ ℓ_r 5)) 7)] }
   ≤  (absEndSharedLoan on ℓ_r: inside abs, no borrowers, fresh afterwards)
     { x ↦ borrowˢ ℓ, z ↦ …, A[loanˢ ℓ_a (pair (loanˢ ℓ 5) 7)] }
   ≤  (substLoan ℓ_r ℓ: ℓ_r now fresh, ℓ is a valid shared loan)
     { x ↦ borrowˢ ℓ_r, z ↦ …, A[loanˢ ℓ_a (pair (loanˢ ℓ_r 5) 7)] } = R'
```

So the stub could be proved under the extra hypothesis `¬ Ω_r.containsBorrowShrRes ℓ_r` (plus the
`UniqueAbsIn`/`FreshLoan` bookkeeping), but that hypothesis is not available in general.

---

## 7. Semantic assessment: incompleteness, not unsoundness

The simulation direction (Lemma C.1 of the paper) is "every abstract step is matched by a concrete
step into a related state". Here the abstract step exists and the concrete step exists; only the
*relation* between the results is missing. Operationally `L` and `R` behave the same:

- Reading `*x`: `derefSharedBorrow` lands on `h₀` in both; `Copy-SharedLoan` strips any number of
  `loanˢ` wrappers, so `copy *x = 5` in both.
- Re‑borrowing `&*x`: `L` yields `borrowˢ ℓ`, `R` yields `borrowˢ ℓ_r` — the same discrepancy again,
  not a new one.
- Ending: in `L`, `ℓ` cannot be ended while `x` lives, and `ℓ_r` cannot be ended while `y` lives;
  in `R`, `ℓ_r` cannot be ended while `x` or `y` lives. Since the outer loan `ℓ` in `L` only ever
  guards exactly the value that `ℓ_r` guards, the abstract state never permits an action that the
  concrete state would reject.

Mutable borrows and reserved borrows are unaffected: `E-MutBorrow`/`E-ReservedBorrow` resolve with
`.mut`, which never enters a region abstraction (and `absEndSharedLoan` only ends loans inside
abstractions), and the corresponding `borrowEdge_*`/`reservedBorrow_*` lemmas are already proved.

---

## 8. Where the same corner recurs

The two unproved reborrow constructors contain two variants, both created by `SharedReborrowVal`
and both only reachable through `.imm` resolution landing *strictly inside* the reborrowed value:

1. **Stacked** (same as above): `loanShr_keep`/`loanShr_fresh` strips an outer `loanˢ ℓ_a` on one side
   exposing a nested `loanˢ ℓ_b`; a projection to that position reuses `ℓ_b` on the stripped side and
   `ℓ_a` on the other.
2. **Moved loan**: `v` contains `loanˢ ℓ_r w` at a position that is moved to the *other* side. The side
   where it was stripped now holds plain `w`, so `E-SharedBorrow` there takes a *fresh* loan `ℓ'` while
   the other side reuses `ℓ_r`. The post‑states would need `SharedReborrowVal` to relate
   `loanˢ ℓ_r w` with `loanˢ ℓ' w` on the stripped side, but `SharedReborrowVal` preserves loan ids.
   (The §5 invariant argument adapts: after the step, one side has `x ↦ borrowˢ ℓ_r` sharing a loan
   with whoever else borrows `ℓ_r`, the other side has `x ↦ borrowˢ ℓ'` with `ℓ'` fresh.)

---

## 9. Options

| Option | Change | Pros | Cons / cost |
|---|---|---|---|
| **(1) Add a collapse rule** to `StateRel`: `Ω[loanˢ ℓ₀ (loanˢ ℓ₁ v), borrowˢ ℓ₀…] ≤ Ω[loanˢ ℓ₁ v, borrowˢ ℓ₁…]` (end the outer loan of a stack and re‑point its borrowers to the inner loan; the converse of `splitSharedLoan`). | `Refinement.lean` + every `*_preserves`/`immStepRel_*`/`borrowEdge_*` case analysis gains one arm. | Closes §4 and the stacked reborrow variant directly; keeps the semantics untouched. | ~22 new proof arms across the file (most are easy "disjoint hole" cases, but the `imm` ones need an unwrap lemma like `unwrap_absEndSharedLoan_priv`). Does **not** close the "moved loan" variant (that one needs a loan *merge*, which is a different rule: `Ω[loanˢ ℓ' w, borrowˢ ℓ'…] ≤ Ω[loanˢ ℓ_r w, borrowˢ ℓ_r…]` when … — hard to justify). |
| **(2) Make `SharedLoanStep` reuse the innermost loan** of a `.loanShr` stack. | `Semantics.lean` (`SharedLoanStep`), then every lemma that pattern‑matches `SharedLoanStep` (`finish_sharedBorrow_*`, `finish_sharedLoan_fresh`, `borrowEdge_*`, …). | Removes the asymmetry at the source: both sides then reuse `ℓ_r` in §4. | Changes the operational semantics of `&p` (deviates from Aeneas/paper, where the place value is never a stack); large re‑proof surface; the "moved loan" variant remains. |
| **(3) Side conditions on the refinement rules**: `absEndSharedLoan` requires `∀ ℓ' w, v ≠ .loanShr ℓ' w`; `SharedReborrowVal.loanShr_keep/fresh` require the inner value not to start with a `.loanShr` (no stacks exposed), and forbid moving a `loanˢ` whose position can be projected to… | `Refinement.lean` constructors; existing proofs only get extra hypotheses (never weaker goals), so they keep compiling; users of the rules (`Join.lean`, `Simulation.lean`, examples) must supply the side conditions. | Cheapest for this file; `sharedBorrow_absEndSharedLoan_stacked_priv` becomes vacuous. | Weakens `≤`: the composite `splitSharedLoan ; absEndSharedLoan` (ending the dead outer loan of a split) becomes unavailable — but `substLoan` already covers that use (rename `ℓ₀ ↦ ℓ₁` instead of splitting). The "moved loan" variant needs an analogous restriction on `SharedReborrowVal` (e.g. only *plain* subtrees may be coarsened and inner loans may only be moved when no projection path reaches them — i.e. restrict `loanShr_fresh`/`loanShr_keep` to the root), which may be too restrictive for whatever `reborrowShared*` is used for in `Join.lean`. |
| **(4) Weaken the theorem**: add `¬ (∃ ℓ' w, v_l = .loanShr ℓ' (.loanShr … ))`‑style preconditions to `sharedBorrow_preserves`. | `RvalEdgeCaseHyp` + its single use site. | No change to rules or semantics. | Just moves the obligation to the user of `RvalEdgeCaseHyp` (`EvalRval` preservation), where it is equally unprovable — not a real option unless the overall simulation statement is also weakened. |

Recommendation for a first pass: **(3) for `absEndSharedLoan`** (one‑line change, no proof breaks, and
`substLoan` covers the lost composite), then decide between (1) and a restricted `SharedReborrowVal`
once the two reborrow lemmas are attempted and the exact set of problematic partitions is known.

---

## 10. Checklist once a decision is made

- Option (3): change the constructor in `Refinement.lean`; in `sharedBorrow_absEndSharedLoan`, case (c),
  the `⟨w₀, rfl, rfl⟩` branch becomes `exact absurd rfl (hnotLoanShr _ _)`; delete the stub; `grep`
  for `StateRel.absEndSharedLoan` call sites (≈ 12 in `LLBCPlusPreservation.lean`, plus
  `ReorgEdge_*`, `Join.lean`) and supply the new hypothesis (usually `by rintro _ _ ⟨⟩` or from
  `hnotLoanShr` of an enclosing `freshSharedLoan`).
- Option (1): add the constructor; extend `sharedBorrow_preserves_base_priv`'s hypothesis list,
  `immStepRel_*`, `borrowEdge_preserves_holds`, `sharedBorrow_deref_preserves`, `matchBranch`, `copy`,
  `ReorgEdge_*` case analyses; prove the new `sharedBorrow_collapseSharedLoan` with the same structure as
  `sharedBorrow_absEndSharedLoan` (its unwrap lemma is identical; the post‑relation is the new rule itself).
- Either way: re‑run `lake build LeanDev.LLBCSharp.LLBCPlusPreservation` and update
  `AI/shared_borrow_preserves_plan.md`.
