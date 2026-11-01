# Counterexample: Missing `borrowShrHasLoan` Invariant in `State.WF`

This document gives a fully grounded counterexample showing that **`Reorg.endAbstraction` does not preserve `StateRel` under the current `State.WF`** (`LeanDev/LLBCSharp/StateWF.lean:140-145`) unless `State.WF` also requires that every shared borrow `.borrowShr ℓ` in the state is backed by a shared loan `.loanShr ℓ _` (`borrowShrHasLoan`).

This gap affects **only** `Reorg.endAbstraction` (`IsEndAbsWithLoans`) commuting across:
1. `StateRel.reborrowSharedBorrow` (`a = absId`), and
2. `StateRel.reborrowSharedLoan` (`a = absId`).

---

## 1. Initial Left State `Ω_l`

Define `Ω_l : LeanDev.LLBCSharp.State` (`LeanDev/LLBCSharp/Syntax.lean:996-998`) by:
```lean
Ω_l : State :=
  ((State.empty
    ).set (.unnamed 0) (.loanShr 1 (.borrowShr 99))
    ).set (.unnamed 9) (.borrowMut 50 (.borrowShr 1))
```
Explicitly:
```lean
Ω_l = {
  env := {
    .unnamed 0 ↦ .loanShr 1 (.borrowShr 99),
    .unnamed 9 ↦ .borrowMut 50 (.borrowShr 1)
    -- all other id : Ident map to none
  },
  abs := []
}
```

### Key Anomaly in `Ω_l`
- `.unnamed 0` contains `.borrowShr 99`, **but there is no `.loanShr 99 _` anywhere in `Ω_l`** (`¬ Ω_l.containsLoanShr 99`).
-*(Note: `.unnamed 9 ↦ .borrowMut 50 (.borrowShr 1)` is included solely to keep loan `1` live while keeping `.borrowShr 1` inside a mutable borrow, making `Ω_l` completely normal under `Reorg .llbcPlus` — see Section 5.1.)*

### Verification of Current `Ω_l.WF` (`LeanDev/LLBCSharp/StateWF.lean:140-145`)
1. **`allUniqueAbs`**: `Ω_l.abs = []`, so pairwise uniqueness of `absId`s holds vacuously.
2. **`noMixedLoans`**:
   - Loan `1`: occurs only as `.loanShr 1` and `.borrowShr 1` (no `.loanMut 1` or `.borrowMut 1`).
   - Loan `50`: occurs only as `.borrowMut 50` (no `.loanShr 50`, `.borrowShr 50`, or `.borrowRes 50`).
   - Loan `99`: occurs only as `.borrowShr 99` (no `.loanMut 99` or `.borrowMut 99`).
3. **`uniqueSym`**: zero `.sym` values occur anywhere in `Ω_l`.
4. **`uniqueLoanMut`**: zero `.loanMut` values occur anywhere in `Ω_l`.
5. **`uniqueBorrowMut`**: `.borrowMut 50 _` occurs once (at `.unnamed 9`), and `0` times for all `ℓ ≠ 50`.

Hence **`Ω_l.WF` holds** under the current definition of `State.WF`.

---

## 2. Step 1 of `StateRel Ω_l Ω_r`: `StateRel.reborrowSharedBorrow` (`Ω_l ≤ Ω_mid`)

Instantiate `StateRel.reborrowSharedBorrow` (`LeanDev/LLBCSharp/Refinement.lean:406-421`) with fully grounded arguments:
- `Ω_l := Ω_l`
- `Ω₁ := Ω_l`
- `Ω_r` (the pre-`pushAbs` state in the constructor) `:= Ω_l`
- `h_loan := Hole.ident (.unnamed 0)`
- `ℓ₀ := 1`
- `ℓ₁ := 2`
- `v := .borrowShr 99`
- `v_keep := .borrowShr 99`
- `v_fresh := .borrowShr 99`
- `absId := 10`
- `regions := ([] : List RegionVar)`

### Verification of Premises of `StateRel.reborrowSharedBorrow`
- `hloan : Ω_l.lookup (Hole.ident (.unnamed 0)) = some (.loanShr 1 (.borrowShr 99))` — holds by definition of `Ω_l`.
- `hpart : SharedReborrowVal Ω_l (.borrowShr 99) (.borrowShr 99) (.borrowShr 99)` — holds by `SharedReborrowVal.borrowShr (Ω := Ω_l) 99` (`Refinement.lean:201-202`), which duplicates `.borrowShr 99` into both `v_keep` and `v_fresh` without checking `Ω_l.containsLoanShr 99`.
- `hfreshLoan : Ω_l.FreshLoan 2` — holds since only loans `{1, 50, 99}` occur in `Ω_l`.
- `hfreshAbs : Ω_l.FreshAbsId 10` — holds since `Ω_l.abs = []`.
- `hupd : Ω_l.update (Hole.ident (.unnamed 0)) (.loanShr 1 (.borrowShr 99)) = some Ω_l` — holds identically.
- `hrew : RewriteBorrowShr 1 2 Ω_l Ω_l` — holds by `RewriteBorrowShr.refl Ω_l` (rewriting **zero** occurrences of `.borrowShr 1` to `.borrowShr 2`).
- `hnodupInner : (Val.borrowShr 99).allLoansShr.Nodup` — `([] : List Loan).Nodup`.
- `huniqInner` — vacuous since `(Val.borrowShr 99).allLoansShr = []`.
- `huniq : (Hole.ident (.unnamed 0)).UniqueAbsIn Ω_l` — `True`.

### Resulting Intermediate State `Ω_mid`
```lean
Ω_mid = {
  env := {
    .unnamed 0 ↦ .loanShr 1 (.borrowShr 99),
    .unnamed 9 ↦ .borrowMut 50 (.borrowShr 1)
    -- all other id : Ident map to none
  },
  abs := [
    { absId := 10, regions := [], vals := [.borrowShr 1, .loanShr 2 (.borrowShr 99)] }
  ]
}
```
Notice that `.borrowShr 99` now appears **both** in `Ω_mid.env` (inside `.unnamed 0`) **and** in `Ω_mid.abs` (inside `.loanShr 2 (.borrowShr 99)` in abstraction `10`).

---

## 3. Step 2 of `StateRel Ω_l Ω_r`: `StateRel.absEndSharedLoan` (`Ω_mid ≤ Ω_r`)

Because `RewriteBorrowShr.refl` rewrote zero borrows to loan `2`, `¬ Ω_mid.containsBorrowShrRes 2` holds. Instantiate `StateRel.absEndSharedLoan` (`LeanDev/LLBCSharp/Refinement.lean:385-392`) on `Ω_mid` with:
- `h := Hole.abs 10 1` (abstraction `10`, index `1` of `vals`, which holds `.loanShr 2 (.borrowShr 99)`)
- `ℓ := 2`
- `v := .borrowShr 99`

### Resulting Right State `Ω_r`
```lean
Ω_r = {
  env := {
    .unnamed 0 ↦ .loanShr 1 (.borrowShr 99),
    .unnamed 9 ↦ .borrowMut 50 (.borrowShr 1)
    -- all other id : Ident map to none
  },
  abs := [
    { absId := 10, regions := [], vals := [.borrowShr 1, .borrowShr 99] }
  ]
}
```

### Verification of Premises of `StateRel.absEndSharedLoan`
- `hinAbs : (Hole.abs 10 1).insideAbs = Bool.true` — holds.
- `hlook : Ω_mid.lookup (Hole.abs 10 1) = some (.loanShr 2 (.borrowShr 99))` — holds.
- `hnoBor : ¬ Ω_mid.containsBorrowShrRes 2` — holds (only `.loanShr 2` existed).
- `hupd : Ω_mid.update (Hole.abs 10 1) (.borrowShr 99) = some Ω_r` — holds.
- `hfreshLoan : Ω_r.FreshLoan 2` — holds (`2` no longer occurs anywhere in `Ω_r`).
- `huniq : (Hole.abs 10 1).UniqueAbsIn Ω_mid` — holds (`countP (absId == 10) = 1`).

By `StateRel.trans`, we have **`StateRel Ω_l Ω_r`**.

---

## 4. Reorganization Step on `Ω_r`: `Reorg.endAbstraction` (`Ω_r ↪ Ω'_r`)

In `Ω_r`, abstraction `10` has `vals = [.borrowShr 1, .borrowShr 99]` (no active loans). Instantiate `Reorg.endAbstraction` (`LeanDev/LLBCSharp/Semantics.lean:410-415`) with:
- `m := .llbcPlus` (or `.llbcSharp`)
- `A := { absId := 10, regions := [], vals := [.borrowShr 1, .borrowShr 99] }`
- `Ω_r.removeAbs 10 = Ω_l`
- `hrel : ReleaseAbsVals Ω_l [.borrowShr 1, .borrowShr 99] Ω'_r`, built from:
  1. `ReleaseAbsVals.sharedBorrow` with `ℓ := 1`, `u := (1 : Unnamed)` (`Ω_l (.unnamed 1) = none`), setting `.unnamed 1 ↦ .borrowShr 1`;
  2. `ReleaseAbsVals.sharedBorrow` with `ℓ := 99`, `u := (2 : Unnamed)` (`(Ω_l.set (.unnamed 1) (.borrowShr 1)) (.unnamed 2) = none`), setting `.unnamed 2 ↦ .borrowShr 99`;
  3. `ReleaseAbsVals.nil`.

### Resulting Post-Reorganization Right State `Ω'_r`
```lean
Ω'_r = {
  env := {
    .unnamed 0 ↦ .loanShr 1 (.borrowShr 99),
    .unnamed 9 ↦ .borrowMut 50 (.borrowShr 1),
    .unnamed 1 ↦ .borrowShr 1,
    .unnamed 2 ↦ .borrowShr 99
    -- all other id : Ident map to none
  },
  abs := []
}
```

---

## 5. Proof That Simulation Fails (`∀ Ω'_l, (Ω'_l = Ω_l ∨ Reorg .llbcPlus Ω_l Ω'_l) → ¬ StateRel Ω'_l Ω'_r`)

### 5.1. `Ω_l` Admits No Non-Trivial `Reorg .llbcPlus` Step (`Ω'_l = Ω_l`)
Checking every constructor of `Reorg .llbcPlus` (`Semantics.lean:336-420`) on `Ω_l`:
1. **`endMutBorrow`**: requires `.loanMut ℓ τ` in `Ω_l`; none exists.
2. **`endSharedReservedBorrow`**: requires `h.insideBorrowedValue = Bool.false` and `Ω_l.lookup h_loan = some (.loanShr ℓ v')`:
   - `.borrowShr 99` at `.unnamed 0` is inside `.loanShr 1` (`insideBorrowedValue = true`) and has no `.loanShr 99 _`.
   - `.borrowShr 1` at `.unnamed 9` is inside `.borrowMut 50` (`insideBorrowedValue = true`).
3. **`endSharedLoan`**: the only `.loanShr` in `Ω_l` is `.loanShr 1 _` at `.unnamed 0`, which is blocked because `Ω_l.containsBorrowShrRes 1` holds (`.borrowShr 1` is inside `.unnamed 9`).
4. **`activateReserved`**: requires `.borrowRes ℓ` in `Ω_l`; none exists.
5. **`expandPair`**: requires `.sym σ (.pair τ₀ τ₁)` in `Ω_l`; none exists.
6. **`endAbstraction`**: requires `Ω_l.abs ≠ []`, whereas `Ω_l.abs = []`.
7. **`seq`**: by induction on both sub-derivations, impossible.

Therefore, any matching left state `Ω'_l` must satisfy **`Ω'_l = Ω_l`**.

### 5.2. `¬ StateRel Ω_l Ω'_r`
Define `envCountBorrowShr (ℓ : Loan) (Ω : State) : Nat` to be the total number of occurrences of `.borrowShr ℓ` across all values in **`Ω.env`** (excluding `Ω.abs`).
- In `Ω_l`:
  - `envCountBorrowShr 99 Ω_l = 1` (only inside `.unnamed 0 ↦ .loanShr 1 (.borrowShr 99)`),
  - `¬ Ω_l.containsLoanShr 99` and `¬ Ω_l.containsLoanMut 99`,
  - `¬ Ω_l.FreshLoan 99` (because `.borrowShr 99` occurs in `Ω_l`).
- In `Ω'_r`:
  - `envCountBorrowShr 99 Ω'_r = 2` (inside `.unnamed 0 ↦ .loanShr 1 (.borrowShr 99)` **and** at `.unnamed 2 ↦ .borrowShr 99`).

Starting from `Ω_l`, every `StateRel` constructor preserves the invariant:
`¬ Ω.containsLoanShr 99 ∧ ¬ Ω.containsLoanMut 99 ∧ containsBorrowShr 99 Ω ∧ envCountBorrowShr 99 Ω ≤ 1`:
1. **Loan `99` can never become backed by `.loanShr 99 _` or renamed**:
   - Because `.borrowShr 99` is always present (`¬ Ω.FreshLoan 99`), `freshSharedLoan`, `reborrowSharedLoan`, `reborrowSharedBorrow`, `splitSharedLoan`, and `substLoan` (`FreshLoan ℓ_new`) can never allocate `99` as a fresh loan ID.
   - Because `¬ Ω.containsLoanMut 99 ∧ ¬ Ω.containsLoanShr 99`, `Ω.ValidSubstLoan 99` is false, so `StateRel.substLoan` can never rename `99` away either.
   - Nor can `.borrowShr 99` ever be completely erased: `absClearValue` requires `hasNoLoansOrBorrows`, `absEndDupSharedBorrow` requires `containsLoanShr 99` (and leaves one copy), and `MergeAbs.sharedCancel` requires `.loanShr 99 _ ∈ A₀.vals`.
2. **While `¬ Ω.containsLoanShr 99`, no `StateRel` constructor can increase `envCountBorrowShr 99 Ω`**:
   - `StateRel.freshSharedBorrow` (`_u ↦ .borrowShr ℓ`) requires `Ω.lookup h = some (.loanShr ℓ v)`, which **fails for `ℓ = 99`** because `¬ Ω.containsLoanShr 99`.
   - `StateRel.reborrowSharedBorrow` and `StateRel.reborrowSharedLoan` do not increase `.borrowShr 99` at `h_loan` (`SharedReborrowVal` maps each `.borrowShr 99` in `v` to at most one `.borrowShr 99` in `v_keep` and one in `v_fresh`) and place the second copy inside `Ω.abs`, **not** `Ω.env`.
   - `StateRel.moveValue` requires `h.insideAbs = Bool.false`, so **no `StateRel` constructor ever moves values from `Ω.abs` back into `Ω.env`**.
   - All remaining `StateRel` constructors rearrange `env` 1-for-1 (`moveValue`, `freshMutLoan`, `freshSharedLoan`, `reborrowMutBorrow`, `splitSharedLoan`), erase from `env` into `abs` (`toAbs`), replace plain subtrees (`toSymbolic`), add `.bot` (`anonValue`), or touch only `abs`.

Since `envCountBorrowShr 99 Ω_l = 1 ≤ 1` whereas `envCountBorrowShr 99 Ω'_r = 2`, **`StateRel Ω_l Ω'_r` does not hold**.

*(Symmetric counterexample for `StateRel.reborrowSharedLoan`: applying `StateRel.reborrowSharedLoan` on the exact same `Ω_l` with `h_loan := Hole.ident (.unnamed 0)`, `ℓ₀ := 1, ℓ₁ := 2`, `v = v_keep = v_fresh = .borrowShr 99`, `absId := 10`, `RewriteBorrowShrRes.stepShr (.refl _) ...` rewriting `.unnamed 9` to `.borrowMut 50 (.borrowShr 2)`, followed by `StateRel.absEndSharedLoan` on `ℓ := 1` inside `A₁₀` and `Reorg.endAbstraction` on `A₁₀`, produces `.borrowShr 99` twice in `Ω'_r.env` while `Ω_l` is stuck.)*

---

## 6. Comparison with the Paper & Fix in `State.WF`

- **Paper (`pdf/2404.02680.pdf`, Figure 37, p. 62)**: `Le-Reborrow-SharedLoan` and `Le-Reborrow-SharedBorrow` carry the premise `⊥, loan^m, borrow^{s,r,m} ∉ v`, forbidding nested `.borrowShr` inside `v` altogether. Our formalization generalizes this via `SharedReborrowVal.borrowShr` (`Refinement.lean:201-202`) to support nested shared references (`&'a &'b T`).
- **Why not add `Ω.containsLoanShr ℓ` to `SharedReborrowVal.borrowShr`**: In `BorrowChecks` (`CallFraming.lean` / `SubstAndFrame.lean`), symbolic execution runs on *partial* callee states `Ω_a` where an external shared borrow `ℓ_ext` has its backing `.loanShr ℓ_ext _` in the disjoint caller frame `Ω_f` rather than in `Ω_a`.
- **Clean fix in `State.WF` (`StateWF.lean`)**: `State.WF` is only ever assumed on **full** states reachable from concrete `LLBC` inputs (`Adequacy.lean:246`, `CallFraming.lean:14406`). Adding
  ```lean
  borrowShrHasLoan : ∀ ℓ : Loan, Ω.containsBorrowShrRes ℓ → Ω.containsLoanShr ℓ
  ```
  (or `containsBorrowShr ℓ → containsLoanShr ℓ`) to `State.WF` holds on `State.empty` and all well-typed concrete `LLBC` states, is preserved by all `StepEvalStmt`, `Reorg`, and `StateRel` steps, and immediately resolves the counterexample: if `Ω_l` contains `.loanShr 99 w` at some hole `h_99`, then `StateRel Ω_l Ω'_r` holds in two steps via `StateRel.freshSharedBorrow` on loan `1` (`.unnamed 1 ↦ .borrowShr 1`) followed by `StateRel.freshSharedBorrow` on loan `99` (`.unnamed 2 ↦ .borrowShr 99`).
