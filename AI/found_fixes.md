# Found Fixes in Paper Proofs and Lean Formalization (`LLBC` / `LLBC+` / `LLBC#`)

This document tracks all mathematical gaps, rule edge cases, and formalization discrepancies discovered while proving the `LLBC# → LLBC+ → LLBC → PL` adequacy theorem against `pdf/2404.02680.pdf`. Keep this file updated whenever new fixes are discovered during the proof.

---

## 1. Pair Operand Evaluation (`EvalOp.pair`) & Lemma C.1 `ValStateRel` Induction

- **Paper Reference**: Appendix C.1, Lemma C.1 (`Case Adt constructor`, p. 65 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  1. **Broken direct induction in Lemma C.1**: Evaluating `(op₀, op₁)` evaluates `op₀` from `Ω₀` to `(v₀, Ω₁)` and then `op₁` from `Ω₁` to `(v₁, Ω₂)`. However, the first inductive hypothesis yields `(v₀_l, Ω₁_l) ≤ (v₀_r, Ω₁_r)` (`ValStateRel`), *not* `Ω₁_l ≤ Ω₁_r` (`StateRel`): `v₀` has been moved out of `Ω₀` onto the expression evaluation stack, so `Ω₁_l ≤ Ω₁_r` does not hold in general if `v₀` contains borrows or loans. Thus the second inductive hypothesis on `op₁` cannot be instantiated directly on `Ω₁_l` and `Ω₁_r`.
  2. **Stack-symbol collision in `EvalOp.pair`**: If `op₀ = move x` moves a symbolic value `σ` out of `Ω₀` (`x ↦ ⊥` in `Ω₁`), `σ` is now fresh in `Ω₁` even though it is sitting on the stack in `v₀`! Evaluating `op₁ = copy y` from `Ω₁` could then allocate the *same* `σ` via `Copy-Symbolic`, producing `(σ, σ)` on the right while concrete execution produces `(0, 1)` on the left — violating `ValStateRel`.
- **Fix (Implemented)**:
  1. Added stack-symbol disjointness `hdisj` to `EvalOp.pair` in `LeanDev/LLBCSharp/Semantics.lean`: any symbol `σ` in `v₀` that is no longer in `Ω₁` cannot be freshly allocated in `v₁`.
  2. Proved `EvalOp.pair` preservation in `LeanDev/LLBCSharp/LLBCPlusPreservation.lean` by binding `(v₀_l, v₀_r)` to a fresh temporary variable `y₀` (turning `ValStateRel` back into `StateRel`), framing `op₁` across `y₀`, binding `(v₁_l, v₁_r)` to a second fresh variable `y₁`, and reassembling `(v₀, v₁)` via `StateRel.double_swap`.

---

## 2. Symbolic Unary/Binary Operators in Lemma C.1b Require Concrete Lower Bound

- **Paper Reference**: Appendix C.1, Lemma C.1 (`Case unary/binary operations`, p. 65 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  - Lemma C.1 states rvalue preservation for arbitrary hybrid `LLBC+` states `Ω_l ≤ Ω_r`.
  - However, for mixed binary operations (e.g. `0 + σ`), if `Ω_l` is hybrid rather than concrete or if symbolic unops/binops are considered in full generality without knowing `Ω_l` evaluates to concrete literals, one has to reconcile concrete arithmetic (`E-BinOp-Arith`) on the left with `E-BinOp-Arith-Symbolic` on the right. More subtly, if `Ω_l` were hybrid and evaluated `σ₀ + 1` symbolically while `Ω_r` evaluated `σ₀ + σ₁`, `Ω_l` also allocates a fresh symbol.
- **Fix (Implemented)**:
  - Threaded `hΩ_l : Ω_l.isConcrete` into `EvalRval.preserves_rel`, `StepEvalStmt.preserves_rel`, and `SimPreservationHyp.assign_preserves` (`LLBCPlusPreservation.lean`, `CallFraming.lean`). Since `Ω_l` is concrete, `EvalOp` on `Ω_l` always produces concrete literals `n₀, n₁` (never symbolic values), executes the concrete operator rule (`n₀ + n₁`), and relates `(n₀ + n₁, Ω₂_l) ≤ (σ', Ω₂_r)` in one step via `StateRel.toSymbolic`.

---

## 3. Sibling Fresh-Symbol Collision in `CopyVal.pair`

- **Paper Reference**: Figure 36 (`Copy-Symbolic`, p. 61) & Appendix C.1, Lemma C.1 (`Case copy p`, p. 60 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  - The paper's proof of `Case copy p` (p. 60) inducts on `Ω_l ≤ Ω_r` without structural induction on `CopyVal`.
  - In `CopyVal.pair`, both `CopyVal m Ω v₀ v'₀` and `CopyVal m Ω v₁ v'₁` check symbol freshness against the same state `Ω`. Copying `(σ₀, σ₁)` can therefore legally produce `(σ', σ')` using the **same** fresh `σ'` in both components, whereas concrete `(0, 1)` copies to `(0, 1)` — and `(0, 1)` cannot refine `(σ', σ')` under `StateRel`.
- **Fix (Implemented)**:
  - Added sibling symbol disjointness `(hdisj : ∀ σ : SymId, v'₀.containsSym σ = Bool.true → v'₁.containsSym σ = Bool.false)` to `CopyVal.pair` in `LeanDev/LLBCSharp/Semantics.lean` (matching `EvalOp.pair`), and threaded a monotonically incrementing symbol counter (`copyValAux?`) through `copyVal?` in `LeanDev/Examples/Utils.lean`.

---

## 4. Multi-Hole Vector Borrows & Value Factoring in `Le-Reborrow-SharedLoan` and `Le-Reborrow-SharedBorrow`

- **Paper Reference**: Figure 37 (p. 62), Appendix C.1 (`Cases &p, &reserved`, p. 64), and Figure 47 (`Join-SharedLoans`, p. 82).
- **Issues Found**:
  1. **Vector of borrows $\overrightarrow{\text{borrow}^s\,\ell_0}$ (Formalization vs. Paper)**:
     - Figure 37 of the paper rewrites a *vector* of borrows $\overrightarrow{\text{borrow}^s\,\ell_0} \mapsto \overrightarrow{\text{borrow}^s\,\ell_1}$ in both `Le-Reborrow-SharedLoan` and `Le-Reborrow-SharedBorrow`.
     - Our earlier formalization had simplified `reborrowSharedBorrow` to a single hole and split `reborrowSharedLoan` into global `substLoan` vs. 0-hole `reborrowSharedLoanZero`:
       - Single-hole `reborrowSharedBorrow` fails on `x := copy r` when `r ↦ borrow^s ℓ₁` is a reborrowed shared borrow (producing two `borrow^s ℓ₁`s backed by the *same* `A₀`).
       - All-or-nothing `reborrowSharedLoan` fails on `x := &s` when `s ↦ loan^s ℓ₁ σ` was created with 0 rewritten borrows while another `r ↦ borrow^s ℓ₀` already existed (`x` gets `borrow^s ℓ₁` on the right and `borrow^s ℓ₀` on the left, while `r` keeps `borrow^s ℓ₀` on both sides).
  2. **Hardcoded bare symbol `loan^s ℓ₁ σ` vs. symbolic refinement (Paper Gap)**:
     - Because the paper omitted `Reorg-SymbolicPair`, `E-IfThenElse-Symbolic`, and `E-Match-Symbolic` from the proofs of Lemma C.3 (pp. 66–69) and Lemma D.5 (p. 75), it missed what happens when `σ` inside `loan^s ℓ₁ σ` is subsequently refined!
     - Example: `Join-SharedLoans` (Figure 47, p. 82) joins two shared loans on `x = Left 0` into `x ↦ loan^s ℓ₂ σ, A { borrow^s ℓ₂, loan^s ℓ₀ (Left 0) }` via `Le-Reborrow-SharedLoan`. Executing `match x` next applies `E-Match-Symbolic`, substituting `σ ↦ Left σ'₀` to yield `x ↦ loan^s ℓ₂ (Left σ'₀), A { ... }`. Literal Figure 37 cannot derive `x ↦ loan^s ℓ₀ (Left 0) ≤ x ↦ loan^s ℓ₂ (Left σ'₀), A { ... }` because `Le-Reborrow-SharedLoan` only produces a bare symbol `loan^s ℓ₁ σ`! (The exact same failure occurs for `Reorg-SymbolicPair` producing `loan^s ℓ₁ (σ₀, σ₁)` and `E-IfThenElse-Symbolic` producing `loan^s ℓ₁ true`.)
- **Fix (Implemented)**:
  - Parameterized `StateRel.reborrowSharedLoan` (`RewriteBorrowShrRes`, `0..n` shared/reserved borrows) and `StateRel.reborrowSharedBorrow` (`RewriteBorrowShr`, `0..n` shared borrows) in `LeanDev/LLBCSharp/Refinement.lean`.
  - Factored out `σ` so the primitive constructors place `loan^s ℓ₁ v` (keeping the plain value `v`), and proved derived lemmas (`StateRel.reborrowSharedLoanZero`, `StateRel.reborrowSharedBorrow_sym` in `HoleLemmas.lean`) that compose with `StateRel.toSymbolic` inside `loan^s ℓ₁ [...]` to recover Figure 37's `loan^s ℓ₁ σ` in 1 step — while also allowing `loan^s ℓ₁ (Left σ'₀)`, `loan^s ℓ₁ (σ₀, σ₁)`, and `loan^s ℓ₁ true` via `StateRel.toSymbolic` on sub-values of `v`.

---

## 5. Single-Hole Context Update in `Reorg.expandPair` (`Reorg-SymbolicPair`)

- **Paper Reference**: Figure 36 (`Reorg-SymbolicPair`, p. 61) & Appendix C.1, Lemma C.3 (pp. 66–69 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  - Figure 36 (p. 61) defines `Reorg-SymbolicPair` as a **single-hole context rewrite** `Ω[σ : (τ₀, τ₁)] ↪ Ω[(σ₀, σ₁)]`, whereas our `LeanDev/LLBCSharp/Semantics.lean` had formalized `Reorg.expandPair` using global `Ω.substSym σ (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))`.
  - Global `substSym` breaks `Reorg.preserves_rel` across arbitrary `StateRel` chains (`StateRel.trans Ω_l Ω_mid Ω_r`, where `Ω_mid` is not concrete): if `Ω_l` contains multiple occurrences of `σ` (`x ↦ σ, y ↦ σ, z ↦ σ`) and `Le-ToSymbolic` rewrites `z` to `σ'`, expanding `σ'` on the right leaves `x, y` as `σ`, whereas `substSym σ` on the left expands all three and `Le-ToSymbolic` cannot collapse both `x` and `y` back to the same `σ`. (Assuming `Ω_l.isConcrete` is also invalid for `StateRel` induction because `Ω_mid` in `StateRel.trans` is not concrete.)
- **Fix (Implemented)**:
  - Changed `Reorg.expandPair` in `LeanDev/LLBCSharp/Semantics.lean` from `Ω.substSym` to single-hole update `Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'`, matching Figure 36 verbatim, and updated `reorgExpandPair?` in `LeanDev/Examples/Utils.lean`.

---

## 6. Removal of Ghost `canEnd : Bool` Flag & Internalization of `InitSym` (API / Adequacy Cleanups)

- **Issue Found**:
  1. `RegionAbs` carried an artificial `canEnd : Bool` flag not present in Figure 35 of the paper (`A ::= A_id { [v] }`).
  2. Top-level adequacy (`prog_adequacy`) exposed an existential `InitSym` witness in user-facing hypotheses rather than encapsulating well-typed initial states inside `WellTypedInput`.
- **Fix (Implemented)**:
  1. Removed `canEnd : Bool` from `RegionAbs` across the entire repository; active loans inside `A.vals` alone govern whether `ReleaseAbsVals` can end `A`.
  2. Internalized `InitSym` into `WellTypedInput` in `LeanDev/Adequacy.lean`.

---

## 7. Loan Uniqueness Side Condition (`¬ Ω₁.containsLoanShr ℓ₀`) in `Le-Reborrow-SharedLoan`

- **Paper Reference**: Figure 37 (`Le-Reborrow-SharedLoan`, p. 62) & Figure 24 (`Le-Merge-Locs`, p. 40 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  - `StateRel` intentionally carries **no** global state well-formedness assumption (paper pp. 46, 66).
  - If an arbitrary state `Ω_l` contained a duplicate `loan^s ℓ₀ w` outside the target hole `h_loan` (e.g., `x ↦ loan^s ℓ₀ 1, y ↦ borrow^s ℓ₀, z ↦ loan^s ℓ₀ 2`), applying `Le-Reborrow-SharedLoan` at `h_loan = x` and rewriting `y ↦ borrow^s ℓ₁` produces `Ω_r` with `¬ Ω_r.containsBorrowShrRes ℓ₀`. Then `Reorg.endSharedLoan` can end `z ↦ 2` at `h = z` (`h.insideAbs = false`) in `Ω_r`, whereas `Ω_l` is stuck (`y ↦ borrow^s ℓ₀` blocks `Reorg.endSharedLoan`, and `Le-Abs-End-SharedLoan` requires `insideAbs = true`).
- **Fix (Implemented)**:
  - Analogously to `Le-Merge-Locs` in Figure 24 (`∀ v', loc ℓ' v' ∉ Ω[loc ℓ v]`) and `Reorg-Activate-Reserved` in Figure 18 (`ℓ ∉ Ω[., .], v`), added `(hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)` to `StateRel.reborrowSharedLoan` (where `Ω_l.update h_loan (.loanShr ℓ₁ v) = some Ω₁`), i.e., no other `loan^s ℓ₀ _` remains in `Ω₁`, and threaded the matching check into `JoinVal.sharedLoans` (`Join.lean`).

---

## 8. Post-Update Loan Freshness in `Le-Abs-End-SharedLoan` and Abstraction `Reorg-End-SharedLoan`

- **Paper Reference**: Figure 37 (`Le-Abs-End-SharedLoan`, p. 62), Figure 18 (`Reorg-End-SharedLoan`, p. 36), and Appendix C.1, Lemma C.1 (`Cases &p, &reserved`, p. 64 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  - `StateRel.absEndSharedLoan` (`(Ω', A[loan^s ℓ v]) ≤ (Ω', A[v])`) checks only `¬ Ω_l.containsBorrowShrRes ℓ` without checking that `ℓ` no longer occurs anywhere in the post-update state `Ω_r` (`Ω_r.FreshLoan ℓ`), unlike `Reorg-Activate-Reserved` (`ℓ ∉ Ω[., .], v`).
  - Because `StateRel` carries no global state well-formedness invariant, two counterexamples arise when evaluating `&p` or `&reserved p` across `Le-Abs-End-SharedLoan`:
    1. **Bogus `loan^m ℓ` / `borrow^m ℓ` collision**: Suppose `Ω_l` contains `x ↦ borrow^s ℓ'`, `_u ↦ loan^m ℓ`, and `A { loan^s ℓ' (loan^s ℓ (), ()) }`, and `Le-Abs-End-SharedLoan` ends `loan^s ℓ ()` to yield `Ω_r` with `A { loan^s ℓ' ((), ()) }`. Evaluating `z := &((*x).0)` in `Ω_r` allocates a fresh loan `ℓ_r ≠ ℓ`, whereas `Ω_l` hits the existing `loan^s ℓ ()` and must reuse `ℓ` (`SharedLoanStep` left branch) — and `substLoan` cannot α-rename `ℓ` to `ℓ_r` without corrupting `_u ↦ loan^m ℓ`.
    2. **Duplicate `loan^s ℓ` outside `A`**: If `Ω_l` also has `p ↦ loan^s ℓ ()` outside `A` (with no active borrows of `ℓ`), `Le-Abs-End-SharedLoan` ends the copy inside `A` while leaving `p ↦ loan^s ℓ ()` in `Ω_r`. Evaluating `z := &reserved p` (or `z := &p`) reuses `ℓ` on both sides, introducing `z ↦ borrow^r ℓ` (or `borrow^s ℓ`) and invalidating the premise `¬ containsBorrowShrRes ℓ` needed to re-apply `Le-Abs-End-SharedLoan`.
- **Fix (Implemented)**:
  - Added `(hfreshLoan : Ω_r.FreshLoan ℓ)` and `(huniq : h.UniqueAbsIn Ω_l)` to `StateRel.absEndSharedLoan` in `LeanDev/LLBCSharp/Refinement.lean`, and added `(hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ)` and `(huniq : h.UniqueAbsIn Ω)` to `Reorg.endSharedLoan` in `LeanDev/LLBCSharp/Semantics.lean` (so concrete `LLBC` reorganizations where `h.insideAbs = false` are completely unchanged in `Translation.lean`, while ending a shared loan inside an abstraction in `LLBC+` / `LLBC#` supplies `Ω'.FreshLoan ℓ` to `Reorg.endSharedLoan_of_insideAbs`).

---

## 9. Sub-Place Shared Borrows (`&((*x).0)`) Across `Le-Reborrow-SharedBorrow` and `Le-Reborrow-SharedLoan`

- **Paper Reference**: Figure 37 (`Le-Reborrow-SharedLoan`, `Le-Reborrow-SharedBorrow`, p. 62), Figure 40 (`Le-DeconstructSharedLoans`, p. 63), and Appendix C.1, Lemma C.1 (`Cases &p, &reserved`, p. 64 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  - Triggered by the 5-line Safe Rust program:
    ```rust
    let y = ((), ());
    let py = &y;
    let x = id_shr(move py);
    let z = &((*x).0);
    ```
  - After `id_shr(move py)`, concrete `LLBC` has `Ω_l = { x ↦ borrow^s 0, y ↦ loan^s 0 ((), ()) }`, while symbolic `LLBC+` has `Ω_r = { x ↦ borrow^s 1, y ↦ loan^s 0 ((), ()), A₀ { borrow^s 0, loan^s 1 (σ₀, σ₁) } }` (`Ω_l ≤ Ω_r` via `Le-Reborrow-SharedBorrow` + `Le-ToSymbolic`).
  - Evaluating `z := &((*x).0)`:
    - In `Ω_r`, `*x` resolves into `A₀`'s `loan^s 1`, producing `Σ_r = { x ↦ borrow^s 1, y ↦ loan^s 0 ((), ()), z ↦ borrow^s 2, A₀ { borrow^s 0, loan^s 1 (loan^s 2 σ₀, σ₁) } }`.
    - In `Ω_l`, `*x` resolves into `y`'s `loan^s 0`, producing `Σ_l = { x ↦ borrow^s 0, y ↦ loan^s 0 (loan^s 2 (), ()), z ↦ borrow^s 2 }`.
  - **No derivation in Figure 37 can relate `Σ_l ≤ Σ_r`!** In `Σ_l`, `y` contains nested `loan^s 0 (loan^s 2 (), ())`, whereas in `Σ_r`, `y` contains `loan^s 0 ((), ())` (without `loan^s 2`) and `loan^s 2` lives inside `A₀`'s `loan^s 1 (loan^s 2 σ₀, σ₁)` while `z ↦ borrow^s 2` is live outside `A₀`. (Also note that Figure 40's `Le-DeconstructSharedLoans` is itself not derivable from Figure 37 because `Le-Reborrow-SharedLoan` leaves `borrow^s ℓ_tmp` inside the merged abstraction, blocking `Le-Abs-End-SharedLoan`.)
  - Furthermore, if `let w = &(y.0)` was taken *before* `id_shr(move py)` (`y ↦ loan^s 0 (loan^s 9 (), ()), w ↦ borrow^s 9`), then `let u = &((*x).0)` reuses `borrow^s 9` in concrete `LLBC` (`u ↦ borrow^s 9`) while allocating a fresh `loan^s 2` inside `A₀` in symbolic `LLBC+` (`u ↦ borrow^s 2`), splitting `w` and `u` across `9` and `2`.
- **Fix (Implemented)**:
  1. Generalized `StateRel.reborrowSharedLoan` and `StateRel.reborrowSharedBorrow` via `SharedReborrowVal Ω_l v v_keep v_fresh` (with uniqueness of `v.allLoansShr`), allowing inner `loan^s ℓ' _` wrappers of `v` to be partitioned between `v_keep` and `v_fresh` while coarsening plain subtrees of `v_fresh` into fresh distinct symbolic values.
  2. Added inner shared-loan splitting (`StateRel.splitSharedLoan` for holes with `insideSharedValue = true`) so that when `&((*x).0)` allocates a fresh `loan^s ℓ_new` on a stripped side while concrete execution reuses an inner `loan^s ℓ'`, `ℓ'` splits cleanly into `loan^s ℓ' (loan^s ℓ_mid w)` before partitioning `ℓ'` to `v_keep` and `ℓ_mid` to `v_fresh`.

---

## 10. Concrete Aliasing Counterexamples in `Le-MoveValue` and `Le-Fresh-MutLoan`

- **Paper Reference**: Figure 37 (`Le-MoveValue`, `Le-Fresh-MutLoan`, p. 62) & Appendix C.1, Lemma C.3 (pp. 66–69 of `pdf/2404.02680.pdf`).
- **Issues Found**:
  1. **`Le-MoveValue` inside a mutable borrow (`insideBorrowedValue = true`)**:
     - Figure 37 requires only "hole of `Ω[.]` not inside a shared loan or a region abstraction" (`h.insideSharedValue = false`), *allowing* `Le-MoveValue` inside `borrow^m`!
     - **Counterexample (concrete-reachable Safe Rust state)**: `Ω_l = { z ↦ loan^m 99, m ↦ borrow^m 99 (borrow^s 5, 1), y ↦ loan^s 5 42 }`. Applying `Le-MoveValue` at `m.borrow^m.0` pulls `borrow^s 5` out of `borrow^m 99` into `_u ↦ borrow^s 5`. Then `Reorg-End-SharedReservedBorrow` + `Reorg-End-SharedLoan` ends loan `5` in `Ω_r` **without** ending mutable borrow `99` (so `*m.1` can still be read afterwards!), whereas concrete `Ω_l` cannot end `borrow^s 5` inside `borrow^m 99` (`Reorg-End-SharedReservedBorrow` forbids `insideBorrowedValue = true`) without ending `99`.
  2. **`Le-Fresh-MutLoan` inside a shared loan or abstraction**:
     - Figure 37 states `Le-Fresh-MutLoan` (`Ω[v] ≤ Ω[loan^m ℓ], _u ↦ borrow^m ℓ v`) with *no* hole restriction at all!
     - **Counterexample (concrete-reachable Safe Rust state `let mut x = (42, 1); let r = &reserved x.0; let s = &x;`)**: `Ω_l = { x ↦ loan^s 88 (loan^s 5 42, 1), r ↦ borrow^r 5, s ↦ borrow^s 88 }`. Applying `Le-Fresh-MutLoan` at `x.loan^s` pulls `(loan^s 5 42, 1)` out from under `loan^s 88` into `_u ↦ borrow^m 99 (loan^s 5 42, 1)`, where `insideSharedValue` is now `false`! Then `Reorg-Activate-Reserved` mutably activates `r` (`5`) in `Ω_r` while shared borrow `s` (`88`) is still live — whereas concrete `Ω_l` rightly blocks activation!
- **Fix (Implemented)**:
  1. Strengthened `Le-MoveValue` (`Refinement.lean`) and `WFJoinHole` (`Join.lean`) from `h.insideSharedValue = false` to `h.insideBorrowedValue = false` (and defined `Val.canBeRval` for stack/rvalue invariants).
  2. Added `h.insideSharedValue = false` and `h.insideAbs = false` to `StateRel.freshMutLoan` (`Refinement.lean`) and `h.insideSharedValue = false` to `JoinVal` mutable-loan rules (`Join.lean`).

---

## 11. Symbolic ID Duplication in `Le-Reborrow-SharedLoan` / `Le-Reborrow-SharedBorrow` Under Single-Hole `Reorg-SymbolicPair`

- **Paper Reference**: Figure 36 (`Reorg-SymbolicPair`, p. 61) & Figure 37 (`Le-Reborrow-SharedLoan`, `Le-Reborrow-SharedBorrow`, p. 62).
- **Issue Found**:
  - When `reborrowSharedLoan` / `reborrowSharedBorrow` duplicates a value `v` containing a symbolic value `σ : (τ₀, τ₁)` directly into `loan^s ℓ₁ v` (rather than replacing subtrees with fresh symbolic IDs as in Figure 37's `loan^s ℓ₁ σ`), two reborrows can place the *same* `σ` in `x`, `A₀`, and `A₁`. A single-hole `Reorg.expandPair` at `x` then expands `x` to `(σ₀, σ₁)` while leaving `σ` unexpanded in both `A₀` and `A₁`, unreachable from concrete `x ↦ loan^s 0 (1, 2)`.
  - Conversely, `v_fresh` on `ℓ₁` cannot refine an unexpanded `σ_y` of `v` into `(σ₀, σ₁)` or `Left σ₀`, because `ReadPlace` / `MatchBranch` in `LLBC+` would succeed on `Ω_r` while getting stuck on an intermediate hybrid state `Ω_mid`.
- **Fix (Implemented)**:
  - Unified Fixes #4, #9, and #11 via `SharedReborrowVal Ω_l v v_keep v_fresh` (`Refinement.lean`), where `v_fresh` coarsens plain subtrees of `v` into fresh distinct symbolic values (`Ω_l.FreshSym`, sibling symbol disjointness) without ever duplicating an existing `.sym`, and partitions inner `loan^s` wrappers with `v_keep`. Every call to `reborrowSharedLoanZero` / `reborrowSharedBorrow_sym` (`HoleLemmas.lean`) instantiates `v_fresh = .sym σ τ` directly in 1 step via `SharedReborrowVal.sym`.

---

## 12. Missing Uniqueness & Disjointness Side Conditions on Abstraction & Reborrow Rules (`ReorgPreservation` Audit)

- **Paper Reference**: Figures 37 & 39 (pp. 62–63) & Appendix C.1, Lemma C.3 (pp. 66–69 of `pdf/2404.02680.pdf`).
- **Issues Found** (due to `StateRel` carrying no global well-formedness invariant):
  1. **`MergeAbs.sharedCancel` / `MergeAbs.mutCancel` with duplicate loans outside `(A₀, A₁)`**:
     - Cancelling `borrow^s ℓ ∈ A₁` against `loan^s ℓ ∈ A₀` when another `loan^s ℓ` exists outside `A₀` allows `Reorg.endSharedLoan` on the outside `loan^s ℓ` in `Ω_r` while `borrow^s ℓ ∈ A₁` blocks `Ω_l`.
     - Cancelling `loan^m ℓ ∈ A₀` with `borrow^m ℓ _ ∈ A₁` when `loan^s ℓ` + `borrow^r ℓ` exist outside `(A₀, A₁)` makes `ℓ` fresh for `Reorg.activateReserved` in `Ω_r` while `loan^m ℓ ∈ A₀` blocks `Ω_l`.
  2. **`MergeAbs` target `A.absId` & duplicate `absId`s in `Ω.abs`**:
     - `State.findAbs?` returns the first match in `Ω.abs`, while `State.removeAbs` / `State.updateAbsVals` act on all matches; merging into an already-occupied `A.absId` or acting on duplicate `absId`s corrupts unrelated abstractions.
  3. **`Le-Reborrow-SharedLoan` with simultaneous `loan^m ℓ₀` / `borrow^m ℓ₀`**:
     - If `Ω_l` has `loan^s 0` alongside bogus `loan^m 0, borrow^m 0`, rewriting `borrow^s 0 ↦ borrow^s 1` + `absEndSharedLoan 0` + `Reorg.endAbstraction` yields `abs = []` with `1` on shared items and `0` on mutable items (`substLoan 1 0` would also rename the mutable items).
- **Fix (Implemented)**:
  - Added `hnoDupShr`, `hnoDupMut`, and `((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId` to `StateRel.mergeAbs` (`Refinement.lean`) and `Collapse.mergeAbs` (`Join.lean`).
  - Added local per-hole / per-abstraction uniqueness (`State.UniqueAbsAt`, `Hole.UniqueAbsIn`) to abstraction-touching `StateRel`, `Reorg`, `EvalRval`, and `Collapse` rules (avoiding a global `UniqueAbsId` hypothesis that would burden `StateRel.refl` callers).
  - Added `hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀)` to `StateRel.reborrowSharedLoan`.

---

## 13. Plainness, Backing-Loan, and `.ignored` Conditions in `ReleaseAbsVals`, `ToAbs`, `Le-Abs-*`, and `Reorg.endMutBorrow`

- **Paper Reference**: Figures 36, 37, & 38 (pp. 61–62 of `pdf/2404.02680.pdf`).
- **Issues Found**:
  1. **`ReleaseAbsVals.mutBorrow`**: replaces `v'` in `.borrowMut ℓ v'` with fresh `.sym σ τ` when ending `A`; if `v'` contained loans or borrows, ending `A` would silently destroy them (`v'` in well-formed abstractions is always `.ignored τ`, which has no loans or borrows).
  2. **`Le-Abs-End-DupSharedBorrow`**: deduplicating `[borrow^s ℓ, borrow^s ℓ] ↦ [borrow^s ℓ]` without `loan^s ℓ ∈ Ω_l` allows `Reorg.endAbstraction` to leave one `borrow^s ℓ` in `Ω'_r` while `Ω'_l` has two `borrow^s ℓ`s and `Reorg.endSharedReservedBorrow` cannot drop the extra copy without `loan^s ℓ ∈ Ω_l`.
  3. **`Le-Abs-DeconstructPair` & `Le-Abs-DeconstructSum`**: deconstructing `(borrow^s 5, borrow^s 6)` in `A` enables `Reorg.endAbstraction` in `Ω_r` whereas `ReleaseAbsVals` has no `.pair`/sum rule in `Ω_l` unless the components satisfy `hasNoLoansOrBorrows = true`.
  4. **`Reorg.endMutBorrow` inside an abstraction (`h_loan.insideAbs = true`)**: checking only `v.isPlainVal = true` and `v.sizeof = τ.sizeof` allows ending `.borrowMut 5 (.int 42)` into `.loanMut 5 .bool` inside `A` (`sizeof = 1` for both `.int` and `.bool`!), after which `endAbstraction` releases `.sym σ .bool` (`if` steps symbolically) while concrete execution puts `.int 42` (`if` gets stuck!).
  5. **`Val.hasNoBorrowsOrBot` on `.ignored τ`**: `Val.hasNoBorrowsOrBot` previously returned `true` on `.ignored τ`, allowing `ToAbs.mutBorrow` + `ToAbs.empty` on `.borrowMut ℓ (.ignored τ)` in an anonymous variable `_u`, which `Reorg.endAbstraction` would turn into `.borrowMut ℓ (.sym σ τ)` even though `.ignored τ` cannot refine `.sym σ τ` (`isPlainVal (.ignored τ) = false`).
- **Fix (Implemented)**:
  - Set `Val.hasNoBorrowsOrBot (.ignored _) = Bool.false` (`Syntax.lean`).
  - Added `v'.hasNoLoansOrBorrows = true` to `ReleaseAbsVals.mutBorrow` (`Semantics.lean`), `∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan)` to `StateRel.absEndDupSharedBorrow`, `hasNoLoansOrBorrows = true` to `absDeconstructPair` / `absDeconstructSum`, and strengthened `hplain_abs` in `Reorg.endMutBorrow` (`Semantics.lean`) to `h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true`.

---

## 14. Missing `Nodup` of Declared Variables and Regions in `InitSym.mk` (`CallFraming` Audit)

- **Paper Reference**: Figures 9, 10, & 44 (`BorrowChecks` / `InitSym`, pp. 18, 70 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  1. Concrete call evaluation (`StepEvalStmt.callRet` / `callPanic` / `callDiv`) executes `PassArgs` + `InitVars`, requiring `Ω (.var x) = none` at every declared parameter, `retVar`, and local variable. By contrast, `FunDecl.initSymState` binds variables via `State.set` (silently overwriting duplicates), so a degenerate `FunDecl` with duplicate parameter/local/`retVar` names could pass `BorrowChecks` while getting stuck at runtime in `InitVars`.
  2. Without `fd.regions.Nodup`, duplicate region entries in `fd.regions` cause `InitSym` to push duplicate abstractions holding the *same* external mutable loan `ℓ_ext`, violating loan uniqueness when framing a call.
- **Fix (Implemented)**:
  - Added `(hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup)` and `(hnodupRegions : fd.regions.Nodup)` to `InitSym.mk` in `LeanDev/LLBCSharp/Semantics.lean`.

---

## 15. Well-Formed Loan Premise (`State.ValidSubstLoan`) in `StateRel.substLoan` for Partial Callee Framing & `ReorgPreservation`

- **Paper Reference**: Appendix D, Lemma D.1 & Lemma D.3 (`Frame-Preserves-Rel`, pp. 71–73 of `pdf/2404.02680.pdf`).
- **Issues Found**:
  1. `StateRel.substLoan` (`Ω_l ≤ [ℓ_new / ℓ_old] Ω_l`) previously checked only `Ω_l.FreshLoan ℓ_new` without checking that `Ω_l` actually owns a loan `ℓ_old`. In `BorrowChecks`, symbolic evaluation runs on a *partial* callee state `Ω` containing dangling external borrows `L_ext` (whose backing loans live in the caller frame `Ω_f`). Without loan ownership, `StateRel.substLoan` on `Ω` can rename a dangling external borrow `10 ∈ L_ext` to `99` even though `Ω` owns zero loans (`Ω_f.Disjoint Ω` holds!), breaking `StateRel (Ω_f.union Ω) (Ω_f.union (Ω.substLoan 99 10))`.
  2. Furthermore, in `ReorgPreservation`, requiring *only* loan ownership (`containsLoanMut ℓ_old ∨ containsLoanShr ℓ_old`) is not preserved across `Reorg.endMutBorrow` / `Reorg.endSharedLoan` if `Ω_l` contained bogus mixed or duplicate borrows (e.g. `{ x ↦ loan^m ℓ_old, r ↦ borrow^m ℓ_old 42, z ↦ borrow^m ℓ_old 99 }`, where ending `(x, r)` eliminates `loan^m ℓ_old` while leaving `z` renamed on the right and unrenamed on the left).
- **Fix (Implemented)**:
  - Added `(hvalid : Ω_l.ValidSubstLoan ℓ_old)` to `StateRel.substLoan` (`Syntax.lean`, `Refinement.lean`), requiring either `(Ω_l.containsLoanMut ℓ_old ∧ Ω_l.AtMostOneBorrowMut ℓ_old ∧ ¬ Ω_l.containsLoanShr ℓ_old ∧ ¬ Ω_l.containsBorrowShrRes ℓ_old)` or `(Ω_l.containsLoanShr ℓ_old ∧ ¬ Ω_l.containsLoanMut ℓ_old ∧ ¬ Ω_l.containsBorrowMut ℓ_old)`. This implies `Ω_l.containsLoan ℓ_old` (so `SubstAvoidsFrame.freshLoan` frames it across `Ω_f.union`) and is closed under every `Reorg` step (either remaining `ValidSubstLoan` in `Ω'_l` or becoming `FreshLoan ℓ_old` so `Ω'_l = Ω'_r`).

---

## 16. `SymCoarsen` Factorization for `matchSymbolic_preserves` (Non-Symbol-Free Intermediate States in `StateRel.trans`)

- **Paper Reference**: Appendix D, Lemma D.6 (`matchSymbolic` preservation, p. 76 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  - Direct induction on `StateRel Ω_l Ω_r` with fixed intermediate state `Ω_mid` in `StateRel.trans` cannot propagate `matchSymbolic` when `σ` sits inside a shared loan! Counterexample:
    `Ω_0 = { y ↦ loan^s 0 (Left 42), x ↦ borrow^s 0 } ≤[toSymbolic] Ω_1 = { y ↦ loan^s 0 σ_mid, x ↦ borrow^s 0 } ≤[reborrowSharedBorrow] Ω_2 = { y ↦ loan^s 0 σ_mid, x ↦ borrow^s 1, A_0 { borrow^s 0, loan^s 1 σ } }`.
    After `match (*x)` substitutes `σ ↦ Left σ_0`, `Ω_0 ≤ Ω'_2` holds, whereas `Ω_1 ≤ Ω'_2` is **false** (`match (*x)` steps in `LLBC+` on `Ω'_2` while getting stuck on `Ω_1`!).
- **Fix (Design Ready for `CallFraming.lean`)**:
  - Because `SharedReborrowVal` has no verbatim `.sym ↦ (.sym, .sym)` constructor (plain subtrees containing `.sym` are only coarsened via `SharedReborrowVal.sym`), every `StateRel Ω_l Ω_r` starting from a symbol-free (`isSymFree`) state `Ω_l` (implied by `Ω_l.isConcrete`) factors into `StateRel Ω_l Ω_mid` with **`Ω_mid.isSymFree`** followed by `SymCoarsen Ω_mid Ω_r` (replacing pairwise disjoint plain subtrees in `Ω_mid` by pairwise distinct fresh symbols).
  - This yields both `GlobalSymUnique Ω_r` and `matchSymbolic_preserves` (since the plain sum subtree in `Ω_mid` is symbol-free, it must be `.left` or `.right`, refining `SymCoarsen` directly and pulling `MatchBranch` back across `Ω_l ≤ Ω_mid`).

---

## 17. Symbol Linearity Invariant (`State.UniqueSym`) for Hybrid Intermediate States in `Reorg.preserves_rel`

- **Paper Reference**: Appendix C.2, Lemma C.3 (`Reorg` preservation across `≤`, p. 69 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  - While `Ω_l.isConcrete` cannot be assumed in `Reorg.preserves_rel` because `StateRel.trans` inducts over hybrid intermediate states `Ω_mid` containing symbols and region abstractions, completely arbitrary ill-formed states `Ω_l` with *duplicate* occurrences of the same symbolic value `σ` break `expandPair` commutation across `SharedReborrowVal.sym`:
    Suppose `Ω_l = { x ↦ σ_7 : (int, int), y ↦ loan^s 0 (σ_7 : (int, int)), z ↦ borrow^s 0 }` (`countSym 7 Ω_l = 2`). Applying `reborrowSharedLoan` on `y` via `SharedReborrowVal.sym` produces `Ω_r = { x ↦ σ_7, y ↦ loan^s 1 σ_8, z ↦ borrow^s 1, A { borrow^s 1, loan^s 0 σ_7 } }`, and `Reorg.expandPair` on `y.loanShr` produces `Ω'_r` with `y ↦ loan^s 1 (σ_9, σ_10)`. On `Ω_l`, expanding `y.loanShr` prevents re-coarsening `A`'s copy back to `σ_7` (since `x` still holds `σ_7`, violating `FreshSym 7`), while not expanding `y.loanShr` leaves `σ_7` in `y` unable to refine `(σ_9, σ_10)`.
- **Fix (Implemented in `ReorgPreservation.lean`)**:
  - Thread `State.UniqueSym Ω_l` (every `σ : SymId` occurs at most once across `Ω_l.env` and `Ω_l.abs`) through `Reorg.preserves_rel`. Unlike `isConcrete`, `State.UniqueSym` holds trivially on concrete states (`Ω.isConcrete → Ω.UniqueSym`) **and** is preserved by all 20 `StateRel` constructors (`StateRel Ω_a Ω_b → Ω_a.UniqueSym → Ω_b.UniqueSym`) as well as `Reorg`, so `StateRel.trans` inducts cleanly across arbitrary reachable hybrid intermediate states `Ω_mid`.

---

## 18. Count-Based Cancellation Premise in `StateRel.mergeAbs` (`hnoDupMut`) to Avoid Global `UniqueLoanMut`

- **Paper Reference**: Figure 39 (`MergeAbs`, p. 63) & Appendix C.2, Lemma C.3 (`Reorg.endMutBorrow` across `StateRel.mergeAbs`, p. 68 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  - In Fix #12, `StateRel.mergeAbs`'s `hnoDupMut` premise triggered on `A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false`. If a bogus `A₀` contained *two* copies of `loan^m ℓ` and `MergeAbs.mutCancel` cancelled only one of them (leaving `A.containsLoanMut ℓ = Bool.true`), `hnoDupMut` did not fire. Then `Reorg.endMutBorrow` on the surviving `loan^m ℓ ∈ A` in `Ω_r` could not commute unless `Ω_l` satisfied a global `UniqueLoanMut` invariant (which `Ω_l.isConcrete` does not by itself imply).
- **Fix (Scheduled for Phase 3 in `Refinement.lean`)**:
  - Strengthen `hnoDupMut`'s trigger in `StateRel.mergeAbs` (and `Collapse.mergeAbs`) to `A.countLoanMut ℓ < A₀.countLoanMut ℓ + A₁.countLoanMut ℓ → ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false`. Whenever `h_loan` is inside `A` (`A.containsLoan ℓ = true`), contrapositive gives `A.countLoanMut ℓ = A₀.countLoanMut ℓ + A₁.countLoanMut ℓ` (no `mutCancel` ever cancelled `ℓ`), eliminating any need for `UniqueLoanMut` on `Ω_l`.

---

## 19. Removing the `Ω₁ = Ω₂` Shortcut in `StateRel.reborrowSharedLoan` (`hnoMut`)

- **Paper Reference**: Figure 37 (`Le-Reborrow-SharedLoan`, p. 62) & Appendix C.1, Lemma C.1 (`EvalRval.sharedBorrow` / `reservedBorrow` across `StateRel.reborrowSharedLoan`, p. 66 of `pdf/2404.02680.pdf`).
- **Issue Found**:
  - In Fix #12.3, `StateRel.reborrowSharedLoan` included `hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀)` so that 0-borrow calls (`reborrowSharedLoanZero` / `JoinVal.sharedLoans`) would discharge `hnoMut` via `Or.inl rfl`. However, on a bogus state `Ω_l = { x ↦ loan^s 0 42, y ↦ loan^m 0 .int, z ↦ borrow^m 0 99 }`, `Ω₁ = Ω₂` holds initially, and then evaluating `&reserved x` (`EvalRval.reservedBorrow`) produces `borrow^r 1` on `Ω_r` and `borrow^r 0` on `Ω_l`. Relating the post-borrow states requires `RewriteBorrowShrRes` to rewrite `borrow^r 0 ↦ borrow^r 1` (`Ω'₁ ≠ Ω'₂`), where `Or.inr` fails because `y ↦ loan^m 0` violates `FreshLoan 0`.
- **Fix (Scheduled for Phase 3 in `Refinement.lean`, `HoleLemmas.lean`, `Join.lean`)**:
  - Replace `hnoMut` in `StateRel.reborrowSharedLoan` with `(hnoMut : ¬ Ω₁.containsLoanMut ℓ₀ ∧ ¬ Ω₁.containsBorrowMut ℓ₀)` (which together with `hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀` unconditionally implies `¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀`), and add the matching decidable side condition to `StateRel.reborrowSharedLoanZero` and `JoinVal.sharedLoans` (`0` external callers in `Examples/`), eliminating any need for a `NoMixedLoans` hypothesis on `Ω_l`.

---

## Summary of Active Execution Plan

1. **Phase 1 — Base Rule Fixes in Main Workspace**:
   - Apply Fix #3 (`CopyVal.pair` sibling disjointness in `Semantics.lean` & `Examples/Utils.lean`).
   - Apply Fix #4 (multi-hole `RewriteBorrowShr` / `RewriteBorrowShrRes` + `loan^s ℓ₁ v` factoring in `Refinement.lean`, with derived `σ` wrappers for `Join.lean` & `CallFraming.lean`, and update `StateRel` inductions in `HoleLemmas.lean`, `SubstAndFrame.lean`, `LLBCPlusPreservation.lean`).
   - Apply Fix #5 (single-hole `Ω.update h` in `Reorg.expandPair` in `Semantics.lean`, `Simulation.lean`, `SubstAndFrame.lean`, `ReorgPreservation.lean`, `Examples/Utils.lean`).
   - Verify clean `lake build` (`166/166` targets).
2. **Phase 2 — Parallel Proof Completion (3 Disjoint Subagents)**:
   - **Subagent A (`LLBCPlusPreservation.lean`)**: Prove all 5 fields of `RvalEdgeCaseHyp` (`matchBranch_preserves`, `copy_preserves`, `mutBorrow_preserves`, `sharedBorrow_preserves`, `reservedBorrow_preserves`).
   - **Subagent B (`ReorgPreservation.lean`)**: Prove all 8 fields of `ReorgEdgeCaseHyp` (Lemma C.3, including single-hole `expandPair_edge` without `isConcrete`).
   - **Subagent C (`CallFraming.lean` / `SubstAndFrame.lean`)**: Prove `ifSymbolic_preserves`, `matchSymbolic_preserves`, and `callSymbolic_preserves` (Lemmas D.5–D.7).
3. **Phase 3 — Merge & Delete Hypothesis Bundles**:
   - Merge Subagents A, B, C and delete `RvalEdgeCaseHyp`, `ReorgEdgeCaseHyp`, and `SimPreservationHyp` across `LLBCPlusPreservation.lean`, `ReorgPreservation.lean`, `CallFraming.lean`, `Adequacy.lean`, and `Examples/Utils.lean`.
4. **Phase 4 — End-to-End Verification on All 16 Examples**:
   - Instantiate `prog_adequacy` across all 16 files in `LeanDev/Examples/` (`Example1`, `NestedBor1`, `NestedBor2`, `SelfRefBor`, `RefIncr`, `Choose`, `CallChoose`, `NestedMutBor`, `SharedBorrows`, `SharedBorrowMutate`, `OptionMatch`, `Swap`, `PreciseReborrowShr`, `PreciseReborrowMut`, `BranchJoin`, `LoopReborrow`) with **zero `sorry`s** and only `[propext, Classical.choice, Quot.sound]`.
