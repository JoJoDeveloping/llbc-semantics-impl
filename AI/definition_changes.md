# Log of Changes to Core Definitions (`Syntax.lean`, `Holes.lean`, `Semantics.lean`)

This file documents all modifications made to the core language definitions in `lean-dev/LeanDev/LLBC/` during the formalization of the forward simulation proofs (`LeanDev/Simulations/`).

---

## 1. `Reorg.endLoc` in `LeanDev/LLBC/Semantics.lean`

- **Location**: `LeanDev/LLBC/Semantics.lean`, constructor `Reorg.endLoc` (lines 338–344).
- **Change**: Added the hypothesis `(hnoBor : m = .hlplPlus → ¬ Ω.containsBorrowShrRes ℓ)` to `Reorg.endLoc`:
  ```lean
  | endLoc {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .hlpl ∨ m = .hlplPlus)
      (hlook : Ω.lookup h = some (.loc ℓ v))
      (hnoPtr : ¬ Ω.containsPtr ℓ)
      (hnoBor : m = .hlplPlus → ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω') :
      Reorg m Ω Ω'
  ```
- **Reason**:
  - In `paper.tex` (line 7252, rule `HLPL+-Reorg-End-Loc`), ending a location `loc ℓ v` in `HLPL+` requires **both** `ptr ℓ ∉ Ω` and `borrow^{s,r} ℓ ∉ Ω` (mirroring `HLPL+-Reorg-End-SharedLoan`, which requires both `borrow^{s,r} ℓ ∉ Ω` and `ptr ℓ ∉ Ω` in `HLPL+`).
  - Without `m = .hlplPlus → ¬ Ω.containsBorrowShrRes ℓ`, a state `Ω_r` in `HLPL+` could end `loc ℓ v` while still containing a `borrow^{s,r} ℓ` that was refined to `ptr ℓ` in `Ω_l` via `StateRel.sharedReservedToPtr`. In `Ω_l`, the resulting `ptr ℓ` would then block `Reorg.endLoc`, breaking `Reorg-Preserves-HLPL+-Rel`.
  - In pure `HLPL` (`m = .hlpl`), `hnoBor` is vacuous (`m = .hlplPlus` is false), so the `HLPL` semantics is unchanged.

---

## 2. Finite-Map `State` (`Std.ExtTreeMap Ident Val compare`) in `LeanDev/LLBC/Syntax.lean`

- **Location**: `LeanDev/LLBC/Syntax.lean` (`Ident` ordering instances and `State`).
- **Change**:
  - Replaced `abbrev State := Ident → Option Val` with `abbrev State := Std.ExtTreeMap Ident Val compare` (using `Iris.Std.HeapInstances` for `LawfulFiniteMap` and `CoeFun` for `Ω id := Iris.Std.PartialMap.get? Ω id`).
  - Defined `State.empty`, `State.set`, `State.erase`, and `State.substLoan` via `Iris.Std.PartialMap` (`empty`, `insert`, `delete`, `map`), along with `@[ext] theorem State.ext` and `@[simp]` lookup lemmas (`empty_apply`, `set_apply`, `erase_apply`, `substLoan_apply`).
  - Restored `StateRel.subst` (`Le-Subst`) in `LeanDev/LLBC/Semantics.lean` to `[ℓ_new / ℓ_old] Ω_r ≤ Ω_r` with `(hfresh : Ω_r.FreshLoan ℓ_new)` and removed the infinite-state `swapLoan` workaround.
- **Reason**:
  - Matches Figure 1 of `pdf/rules.pdf` (`Ω : id ⇀_fin v`) and `Iris.HeapLang`, ensuring every state has a finite domain and mentions only finitely many anonymous variables and loan/location identifiers.
