/-
  Well-Formedness Invariants (`State.WF` / `StateWF`) on LLBC+ / LLBC# States
  and Statements of Preservation Across Refinement and Operational Semantics.
-/
import LeanDev.LLBCSharp.Utils

namespace LeanDev.LLBCSharp

/-! ## 1. Invariant Components of State Well-Formedness -/

/-- All region abstractions in `Ω.abs` have distinct abstraction identifiers (`absId`). -/
def State.AllUniqueAbs (Ω : State) : Prop :=
  (Ω.abs.map RegionAbs.absId).Nodup

/-- No loan `ℓ` in `Ω` is simultaneously a shared loan (`containsLoanShr ℓ`)
    and a mutable loan/borrow (`containsLoanMut ℓ` or `containsBorrowMut ℓ`). -/
def State.NoMixedLoans (Ω : State) : Prop :=
  ∀ ℓ : Loan, Ω.containsLoanShr ℓ → ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ

/-- Number of occurrences of symbolic value `σ` anywhere in `v`. -/
def Val.countSym (σ : SymId) : Val → Nat
  | .sym σ' _ => if σ == σ' then 1 else 0
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ignored _ => 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.countSym σ
  | .pair v₀ v₁ => v₀.countSym σ + v₁.countSym σ

theorem Val.containsSym_iff_countSym_pos {v : Val} {σ : SymId} :
    v.containsSym σ = Bool.true ↔ 1 ≤ v.countSym σ := by
  induction v with
  | sym σ' _ =>
    simp only [Val.containsSym, Val.countSym]
    by_cases hEq : (σ == σ') = Bool.true
    · simp [hEq]
    · simp [hEq]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    simp [Val.containsSym, Val.countSym]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsSym, Val.countSym] using ih
  | pair _ _ ih₁ ih₂ =>
    simp only [Val.containsSym, Val.countSym, Bool.or_eq_true, ih₁, ih₂]
    omega

/-- Number of occurrences of symbolic value `σ` across all values of region abstraction `A`. -/
def RegionAbs.countSym (σ : SymId) (A : RegionAbs) : Nat :=
  (A.vals.map (Val.countSym σ)).sum

theorem RegionAbs.containsSym_iff_countSym_pos {σ : SymId} {A : RegionAbs} :
    A.containsSym σ = Bool.true ↔ 1 ≤ A.countSym σ := by
  rcases A with ⟨absId, regions, vals⟩
  simp only [RegionAbs.containsSym, RegionAbs.countSym]
  induction vals with
  | nil => simp
  | cons v vs ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons, Bool.or_eq_true,
      Val.containsSym_iff_countSym_pos, ih]
    omega

/-- Total number of symbolic value `σ` occurrences across all region abstractions in `Ω.abs`. -/
def State.absCountSym (Ω : State) (σ : SymId) : Nat :=
  (Ω.abs.map (RegionAbs.countSym σ)).sum

/-- At most one occurrence of symbolic value `σ` appears anywhere in `Ω` (`env` and `abs`). -/
def State.AtMostOneSym (Ω : State) (σ : SymId) : Prop :=
  (∀ id v, Ω id = some v → v.countSym σ ≤ 1) ∧
  (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω id₁ = some v₁ → Ω id₂ = some v₂ →
    v₁.containsSym σ = Bool.true → v₂.containsSym σ = Bool.false) ∧
  Ω.absCountSym σ ≤ 1 ∧
  ¬ ((∃ id v, Ω id = some v ∧ v.containsSym σ = Bool.true) ∧ 1 ≤ Ω.absCountSym σ)

/-- Every symbolic value identifier `σ` appears at most once across `Ω`. -/
def State.UniqueSym (Ω : State) : Prop :=
  ∀ σ : SymId, Ω.AtMostOneSym σ

/-- Number of occurrences of `loan^m ℓ _` anywhere in `v`. -/
def Val.countLoanMut (ℓ : Loan) : Val → Nat
  | .loanMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.countLoanMut ℓ
  | .pair v₀ v₁ => v₀.countLoanMut ℓ + v₁.countLoanMut ℓ

theorem Val.containsLoanMut_iff_countLoanMut_pos {v : Val} {ℓ : Loan} :
    v.containsLoanMut ℓ = Bool.true ↔ 1 ≤ v.countLoanMut ℓ := by
  induction v with
  | loanMut ℓ' _ =>
    simp only [Val.containsLoanMut, Val.countLoanMut]
    by_cases hEq : (ℓ == ℓ') = Bool.true
    · simp [hEq]
    · simp [hEq]
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanMut, Val.countLoanMut]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.containsLoanMut, Val.countLoanMut] using ih
  | pair _ _ ih₁ ih₂ =>
    simp only [Val.containsLoanMut, Val.countLoanMut, Bool.or_eq_true, ih₁, ih₂]
    omega

/-- Number of occurrences of `loan^m ℓ _` across all values of region abstraction `A`. -/
def RegionAbs.countLoanMut (ℓ : Loan) (A : RegionAbs) : Nat :=
  (A.vals.map (Val.countLoanMut ℓ)).sum

theorem RegionAbs.containsLoanMut_iff_countLoanMut_pos {ℓ : Loan} {A : RegionAbs} :
    A.containsLoanMut ℓ = Bool.true ↔ 1 ≤ A.countLoanMut ℓ := by
  rcases A with ⟨absId, regions, vals⟩
  simp only [RegionAbs.containsLoanMut, RegionAbs.countLoanMut]
  induction vals with
  | nil => simp
  | cons v vs ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons, Bool.or_eq_true,
      Val.containsLoanMut_iff_countLoanMut_pos, ih]
    omega

/-- Total number of `loan^m ℓ _` occurrences across all region abstractions in `Ω.abs`. -/
def State.absCountLoanMut (Ω : State) (ℓ : Loan) : Nat :=
  (Ω.abs.map (RegionAbs.countLoanMut ℓ)).sum

/-- At most one `loan^m ℓ _` occurs anywhere in `Ω` (across `Ω.env` and `Ω.abs`). -/
def State.AtMostOneLoanMut (Ω : State) (ℓ : Loan) : Prop :=
  (∀ id v, Ω id = some v → v.countLoanMut ℓ ≤ 1) ∧
  (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω id₁ = some v₁ → Ω id₂ = some v₂ →
    v₁.containsLoanMut ℓ = Bool.true → v₂.containsLoanMut ℓ = Bool.false) ∧
  Ω.absCountLoanMut ℓ ≤ 1 ∧
  ¬ ((∃ id v, Ω id = some v ∧ v.containsLoanMut ℓ = Bool.true) ∧ 1 ≤ Ω.absCountLoanMut ℓ)

/-- Every mutable loan identifier `ℓ` appears at most once as `loan^m ℓ _` across `Ω`. -/
def State.UniqueLoanMut (Ω : State) : Prop :=
  ∀ ℓ : Loan, Ω.AtMostOneLoanMut ℓ

/-- Every mutable borrow identifier `ℓ` appears at most once as `borrow^m ℓ _` across `Ω`. -/
def State.UniqueBorrowMut (Ω : State) : Prop :=
  ∀ ℓ : Loan, Ω.AtMostOneBorrowMut ℓ

/-- Every shared or reserved borrow (`borrow^s ℓ` or `borrow^r ℓ`) in `Ω`
    has a corresponding shared loan (`loan^s ℓ _`) in `Ω`. -/
def State.BorrowShrResHasLoan (Ω : State) : Prop :=
  ∀ ℓ : Loan, Ω.containsBorrowShrRes ℓ → Ω.containsLoanShr ℓ

/-- Every mutable borrow (`borrow^m ℓ _`) in `Ω`
    has a corresponding mutable loan (`loan^m ℓ _`) in `Ω`. -/
def State.BorrowMutHasLoan (Ω : State) : Prop :=
  ∀ ℓ : Loan, Ω.containsBorrowMut ℓ → Ω.containsLoanMut ℓ

/-- Invariant preventing stacked `loanShr`s: no shared loan `loan^s ℓ v` contains another
    shared loan `loan^s ℓ' v'` directly at the outer layer. -/
def State.NoStackedLoanShr (Ω : State) : Prop :=
  (∀ id v, Ω id = some v → v.noStackedLoanShr = Bool.true) ∧
  (∀ A ∈ Ω.abs, ∀ v ∈ A.vals, v.noStackedLoanShr = Bool.true)

/-- Every environment binding in `Ω` stores an environment value (`Val.isEnvVal`),
i.e., contains no `.ignored` sub-values (Figure 35, p. 60). -/
def State.EnvIsEnvVal (Ω : State) : Prop :=
  ∀ id v, Ω id = some v → v.isEnvVal = Bool.true

/-! ## 2. Unified Well-Formedness Predicate `State.WF` / `StateWF` -/

/-- State well-formedness invariant on LLBC+ / LLBC# states:
    1. `allUniqueAbs`: pairwise distinct abstraction IDs in `Ω.abs`.
    2. `noMixedLoans`: no loan ID is shared and mutable at the same time.
    3. `uniqueSym`: every symbolic value identifier `σ` occurs at most once across `Ω`.
    4. `uniqueLoanMut`: every mutable loan `loan^m ℓ _` occurs at most once across `Ω`.
    5. `uniqueBorrowMut`: every mutable borrow `borrow^m ℓ _` occurs at most once across `Ω`.
    6. `borrowShrResHasLoan`: every shared/reserved borrow `borrow^{s,r} ℓ` has a backing `loan^s ℓ _`.
    7. `borrowMutHasLoan`: every mutable borrow `borrow^m ℓ _` has a backing `loan^m ℓ _`.
    8. `noStackedLoanShr`: no stacked shared loans `loan^s _ (loan^s _ _)`.
    9. `envIsEnvVal`: every environment binding stores an environment value (`Val.isEnvVal`). -/
structure State.WF (Ω : State) : Prop where
  allUniqueAbs : Ω.AllUniqueAbs
  noMixedLoans : Ω.NoMixedLoans
  uniqueSym : Ω.UniqueSym
  uniqueLoanMut : Ω.UniqueLoanMut
  uniqueBorrowMut : Ω.UniqueBorrowMut
  borrowShrResHasLoan : Ω.BorrowShrResHasLoan
  borrowMutHasLoan : Ω.BorrowMutHasLoan
  noStackedLoanShr : Ω.NoStackedLoanShr
  envIsEnvVal : Ω.EnvIsEnvVal

/-- Alias for `State.WF`. -/
abbrev StateWF (Ω : State) : Prop := Ω.WF

/-- In any well-formed state `Ω`, every loan/borrow identifier `ℓ` occurring in `Ω`
    satisfies `Ω.ValidSubstLoan ℓ` (either a well-formed mutable loan with no shared
    counterparts and at most one mutable borrow, or a shared loan with no mutable counterparts). -/
theorem State.WF.validSubstLoan_of_containsLoan {Ω : State} (hΩ : Ω.WF) {ℓ : Loan}
    (hcon : Ω.containsLoan ℓ) : Ω.ValidSubstLoan ℓ := by
  have hdecomp : ∀ u : Val, 1 ≤ u.treeSum (fLoanAny ℓ) →
      1 ≤ u.treeSum (fLoanMut ℓ) ∨ 1 ≤ u.treeSum (fLoanShr ℓ) ∨
      1 ≤ u.treeSum (fBorMut ℓ) ∨ 1 ≤ u.treeSum (fBorShrRes ℓ) := by
    intro u
    induction u with
    | lit _ | bot _ | sym _ _ | ignored _ =>
      simp [Val.treeSum, fLoanAny]
    | loanMut ℓ' _ =>
      by_cases h : (ℓ == ℓ') = Bool.true <;> simp [Val.treeSum, fLoanAny, fLoanMut, h]
    | borrowShr ℓ' | borrowRes ℓ' =>
      by_cases h : (ℓ == ℓ') = Bool.true <;> simp [Val.treeSum, fLoanAny, fBorShrRes, h]
    | borrowMut ℓ' u ih =>
      simp only [Val.treeSum, fLoanAny, fBorMut]
      by_cases h : (ℓ == ℓ') = Bool.true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        intro hp
        rcases ih hp with h₁ | h₂ | h₃ | h₄
        · exact Or.inl (by simp [fLoanMut]; omega)
        · exact Or.inr (Or.inl (by simp [fLoanShr]; omega))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by simp [fBorShrRes]; omega)))
    | loanShr ℓ' u ih =>
      simp only [Val.treeSum, fLoanAny, fLoanShr]
      by_cases h : (ℓ == ℓ') = Bool.true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        intro hp
        rcases ih hp with h₁ | h₂ | h₃ | h₄
        · exact Or.inl (by simp [fLoanMut]; omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inl (by simp [fBorMut]; omega)))
        · exact Or.inr (Or.inr (Or.inr (by simp [fBorShrRes]; omega)))
    | left u _ ih | right u _ ih =>
      intro hp
      rcases ih (by simpa [Val.treeSum, fLoanAny] using hp) with h₁ | h₂ | h₃ | h₄
      · exact Or.inl (by simpa [Val.treeSum, fLoanMut] using h₁)
      · exact Or.inr (Or.inl (by simpa [Val.treeSum, fLoanShr] using h₂))
      · exact Or.inr (Or.inr (Or.inl (by simpa [Val.treeSum, fBorMut] using h₃)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [Val.treeSum, fBorShrRes] using h₄)))
    | pair u₀ u₁ ih₀ ih₁ =>
      simp only [Val.treeSum]
      intro hp
      have hsplit : 1 ≤ u₀.treeSum (fLoanAny ℓ) ∨ 1 ≤ u₁.treeSum (fLoanAny ℓ) := by omega
      rcases hsplit with hp₀ | hp₁
      · rcases ih₀ hp₀ with h₁ | h₂ | h₃ | h₄
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
      · rcases ih₁ hp₁ with h₁ | h₂ | h₃ | h₄
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
  have hcases : Ω.containsLoanMut ℓ ∨ Ω.containsLoanShr ℓ := by
    rw [State.containsLoan_iff_anyValTree] at hcon
    rcases hcon with ⟨id, u, hid, hp⟩ | ⟨A, hA, u, hu, hp⟩
    · rcases hdecomp u hp with h₁ | h₂ | h₃ | h₄
      · exact Or.inl ((State.containsLoanMut_iff_anyValTree Ω ℓ).mpr (Or.inl ⟨id, u, hid, h₁⟩))
      · exact Or.inr ((State.containsLoanShr_iff_anyValTree Ω ℓ).mpr (Or.inl ⟨id, u, hid, h₂⟩))
      · exact Or.inl (hΩ.borrowMutHasLoan ℓ
          ((State.containsBorrowMut_iff_anyValTree Ω ℓ).mpr (Or.inl ⟨id, u, hid, h₃⟩)))
      · exact Or.inr (hΩ.borrowShrResHasLoan ℓ
          ((State.containsBorrowShrRes_iff_anyValTree Ω ℓ).mpr (Or.inl ⟨id, u, hid, h₄⟩)))
    · rcases hdecomp u hp with h₁ | h₂ | h₃ | h₄
      · exact Or.inl ((State.containsLoanMut_iff_anyValTree Ω ℓ).mpr (Or.inr ⟨A, hA, u, hu, h₁⟩))
      · exact Or.inr ((State.containsLoanShr_iff_anyValTree Ω ℓ).mpr (Or.inr ⟨A, hA, u, hu, h₂⟩))
      · exact Or.inl (hΩ.borrowMutHasLoan ℓ
          ((State.containsBorrowMut_iff_anyValTree Ω ℓ).mpr (Or.inr ⟨A, hA, u, hu, h₃⟩)))
      · exact Or.inr (hΩ.borrowShrResHasLoan ℓ
          ((State.containsBorrowShrRes_iff_anyValTree Ω ℓ).mpr (Or.inr ⟨A, hA, u, hu, h₄⟩)))
  rcases hcases with hlm | hls
  · have hnls : ¬ Ω.containsLoanShr ℓ := fun hls => (hΩ.noMixedLoans ℓ hls).1 hlm
    have hnbsr : ¬ Ω.containsBorrowShrRes ℓ := fun hbsr => hnls (hΩ.borrowShrResHasLoan ℓ hbsr)
    exact Or.inl ⟨hlm, hΩ.uniqueBorrowMut ℓ, hnls, hnbsr⟩
  · obtain ⟨hnlm, hnbm⟩ := hΩ.noMixedLoans ℓ hls
    exact Or.inr ⟨hls, hnlm, hnbm⟩

theorem State.WF.validSubstLoan_of_not_freshLoan {Ω : State} (hΩ : Ω.WF) {ℓ : Loan}
    (hnot : ¬ Ω.FreshLoan ℓ) : Ω.ValidSubstLoan ℓ :=
  hΩ.validSubstLoan_of_containsLoan (Classical.not_not.mp hnot)

/-! ## 2b. Preservation Lemmas for `State.NoStackedLoanShr` -/

theorem State.NoStackedLoanShr.empty : (State.empty).NoStackedLoanShr := by
  refine ⟨fun id v h => ?_, fun A hA v hv => by cases hA⟩
  rw [State.empty_apply] at h; cases h

theorem State.NoStackedLoanShr.set {Ω : State} (h : Ω.NoStackedLoanShr) (id : Ident) {v : Val}
    (hv : v.noStackedLoanShr = Bool.true) : (Ω.set id v).NoStackedLoanShr := by
  refine ⟨fun id' v' hg => ?_, fun A hA v' hv' => h.2 A hA v' hv'⟩
  by_cases hEq : id' = id
  · subst hEq
    rw [State.set_self] at hg
    injection hg with hEq'; subst hEq'
    exact hv
  · rw [State.set_ne _ _ hEq] at hg
    exact h.1 id' v' hg

theorem State.NoStackedLoanShr.erase {Ω : State} (h : Ω.NoStackedLoanShr) (id : Ident) :
    (Ω.erase id).NoStackedLoanShr := by
  refine ⟨fun id' v' hg => ?_, fun A hA v' hv' => h.2 A hA v' hv'⟩
  rw [State.erase_apply] at hg
  split at hg <;> try contradiction
  exact h.1 id' v' hg

theorem State.NoStackedLoanShr.pushAbs {Ω : State} (h : Ω.NoStackedLoanShr) (A : RegionAbs)
    (hA : ∀ v ∈ A.vals, v.noStackedLoanShr = Bool.true) : (Ω.pushAbs A).NoStackedLoanShr := by
  refine ⟨h.1, fun A' hA' v' hv' => ?_⟩
  rcases List.mem_append.mp hA' with hA' | hA'
  · exact h.2 A' hA' v' hv'
  · simp only [List.mem_singleton] at hA'
    subst hA'
    exact hA v' hv'

theorem State.NoStackedLoanShr.pushAbsList {Ω : State} (h : Ω.NoStackedLoanShr) {As : List RegionAbs}
    (hAs : ∀ A ∈ As, ∀ v ∈ A.vals, v.noStackedLoanShr = Bool.true) : (Ω.pushAbsList As).NoStackedLoanShr := by
  refine ⟨h.1, fun A' hA' v' hv' => ?_⟩
  rcases List.mem_append.mp hA' with hA' | hA'
  · exact h.2 A' hA' v' hv'
  · exact hAs A' hA' v' hv'

theorem State.NoStackedLoanShr.updateAbsVals {Ω : State} (h : Ω.NoStackedLoanShr) (absId : AbsId)
    (vals : List Val) (hvals : ∀ v ∈ vals, v.noStackedLoanShr = Bool.true) :
    (Ω.updateAbsVals absId vals).NoStackedLoanShr := by
  refine ⟨h.1, fun A hA v' hv' => ?_⟩
  rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
  by_cases hEq : A₀.absId = absId
  · simp [hEq] at hv'
    exact hvals v' hv'
  · simp [hEq] at hv'
    exact h.2 A₀ hA₀ v' hv'

theorem State.NoStackedLoanShr.removeAbs {Ω : State} (h : Ω.NoStackedLoanShr) (absId : AbsId) :
    (Ω.removeAbs absId).NoStackedLoanShr := by
  refine ⟨h.1, fun A hA v' hv' => ?_⟩
  have hA' := List.mem_filter.mp hA
  exact h.2 A hA'.1 v' hv'

theorem State.NoStackedLoanShr.substLoan {Ω : State} (h : Ω.NoStackedLoanShr) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).NoStackedLoanShr := by
  refine ⟨fun id v hg => ?_, fun A hA v hv => ?_⟩
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hg
    obtain ⟨v₀, hv₀, rfl⟩ := hg
    rw [Val.noStackedLoanShr_substLoan]
    exact h.1 id v₀ hv₀
  · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
    simp only [RegionAbs.substLoan, List.mem_map] at hv
    rcases hv with ⟨v₀, hv₀, rfl⟩
    rw [Val.noStackedLoanShr_substLoan]
    exact h.2 A₀ hA₀ v₀ hv₀

theorem State.NoStackedLoanShr.of_lookup {Ω : State} (h : Ω.NoStackedLoanShr)
    {hl : Hole} {v : Val} (hlook : Ω.lookup hl = some v) : v.noStackedLoanShr = Bool.true := by
  induction hl generalizing v with
  | id i => exact h.1 i v hlook
  | abs absId idx =>
    simp only [State.lookup] at hlook
    split at hlook <;> try contradiction
    rename_i A hfind
    exact h.2 A (List.mem_of_find?_eq_some hfind) v (List.mem_of_getElem? hlook)
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction)
    · rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      have hpair := ih hmatch
      simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hpair
      exact hpair.1
    · rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      have hpair := ih hmatch
      simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hpair
      exact hpair.2
    · rename_i v' τ hmatch
      injection hlook with hEq; subst hEq
      have hleft := ih hmatch
      simp only [Val.noStackedLoanShr] at hleft
      exact hleft
    · rename_i v' τ hmatch
      injection hlook with hEq; subst hEq
      have hright := ih hmatch
      simp only [Val.noStackedLoanShr] at hright
      exact hright
    · rename_i ℓ v' hmatch
      injection hlook with hEq; subst hEq
      have hbor := ih hmatch
      simp only [Val.noStackedLoanShr] at hbor
      exact hbor
    · rename_i ℓ v' hmatch
      injection hlook with hEq; subst hEq
      have hloan := ih hmatch
      simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hloan
      exact hloan.2

theorem State.NoStackedLoanShr.not_lookup_stacked {Ω : State} (h : Ω.NoStackedLoanShr)
    {hl : Hole} {ℓ ℓ' : Loan} {v : Val}
    (hlook : Ω.lookup hl = some (.loanShr ℓ (.loanShr ℓ' v))) : False := by
  have hns := h.of_lookup hlook
  simp [Val.noStackedLoanShr, Val.outerLoanShr?] at hns

theorem State.NoStackedLoanShr.ne_step_loanShr_of_lookup_loanShr {Ω : State} (h : Ω.NoStackedLoanShr)
    {hl : Hole} {ℓ : Loan} {v : Val} (hlook : Ω.lookup hl = some (.loanShr ℓ v)) :
    ∀ h', hl ≠ .step h' .loanShr := by
  rintro h' rfl
  simp only [State.lookup] at hlook
  split at hlook <;> try contradiction
  rename_i ℓ' v' hmatch
  injection hlook with hEq; subst hEq
  exact h.not_lookup_stacked hmatch

theorem State.NoStackedLoanShr.of_update {Ω Ω' : State} (hns : Ω.NoStackedLoanShr)
    {h : Hole} {w : Val} (hupd : Ω.update h w = some Ω')
    (hw : w.noStackedLoanShr = Bool.true)
    (hnotShr : w.outerLoanShr?.isNone = Bool.true ∨ ∀ h', h ≠ .step h' .loanShr) :
    Ω'.NoStackedLoanShr := by
  induction h generalizing w with
  | id i =>
    simp only [State.update] at hupd
    injection hupd with hEq; subst hEq
    exact hns.set i hw
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    rename_i A hfind
    split at hupd <;> try contradiction
    injection hupd with hEq; subst hEq
    have hA := List.mem_of_find?_eq_some hfind
    refine hns.updateAbsVals absId (A.vals.set idx w) ?_
    intro v' hv'
    rcases List.mem_or_eq_of_mem_set hv' with hmem | rfl
    · exact hns.2 A hA v' hmem
    · exact hw
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction)
    · rename_i v₀ v₁ hmatch
      have hpair := hns.of_lookup hmatch
      simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hpair
      have hw' : (Val.pair w v₁).noStackedLoanShr = Bool.true := by
        simp [Val.noStackedLoanShr, hw, hpair.2]
      exact ih hupd hw' (Or.inl rfl)
    · rename_i v₀ v₁ hmatch
      have hpair := hns.of_lookup hmatch
      simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hpair
      have hw' : (Val.pair v₀ w).noStackedLoanShr = Bool.true := by
        simp [Val.noStackedLoanShr, hw, hpair.1]
      exact ih hupd hw' (Or.inl rfl)
    · rename_i v' τ hmatch
      have hw' : (Val.left w τ).noStackedLoanShr = Bool.true := by
        simp [Val.noStackedLoanShr, hw]
      exact ih hupd hw' (Or.inl rfl)
    · rename_i v' τ hmatch
      have hw' : (Val.right w τ).noStackedLoanShr = Bool.true := by
        simp [Val.noStackedLoanShr, hw]
      exact ih hupd hw' (Or.inl rfl)
    · rename_i ℓ v' hmatch
      have hw' : (Val.borrowMut ℓ w).noStackedLoanShr = Bool.true := by
        simp [Val.noStackedLoanShr, hw]
      exact ih hupd hw' (Or.inl rfl)
    · rename_i ℓ v' hmatch
      have hnone : w.outerLoanShr?.isNone = Bool.true := by
        rcases hnotShr with hnone | hnot
        · exact hnone
        · exact False.elim (hnot h rfl)
      have hw' : (Val.loanShr ℓ w).noStackedLoanShr = Bool.true := by
        simp [Val.noStackedLoanShr, hw, hnone]
      have hnot_h : ∀ h', h ≠ .step h' .loanShr :=
        hns.ne_step_loanShr_of_lookup_loanShr hmatch
      exact ih hupd hw' (Or.inr hnot_h)

theorem ToAbs.noStackedLoanShr {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (hns : v.noStackedLoanShr = Bool.true) :
    ∀ A ∈ As, ∀ u ∈ A.vals, u.noStackedLoanShr = Bool.true := by
  induction hto with
  | empty => intro _ h; cases h
  | plain absId regions hplain =>
    intro A hA u hu
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu; subst hu
    exact Val.noStackedLoanShr_of_isPlainVal hplain
  | sumLeft _ ih =>
    simp only [Val.noStackedLoanShr] at hns
    exact ih hns
  | sumRight _ ih =>
    simp only [Val.noStackedLoanShr] at hns
    exact ih hns
  | pair _ _ _ ih_l ih_r =>
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hns
    intro A hA u hu
    rcases List.mem_append.mp hA with hA | hA
    · exact ih_l hns.1 A hA u hu
    · exact ih_r hns.2 A hA u hu
  | sharedBorrow =>
    intro A hA u hu
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu; subst hu
    rfl
  | sharedLoan =>
    intro A hA u hu
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu; subst hu
    exact hns
  | mutLoan =>
    intro A hA u hu
    simp only [List.mem_singleton] at hA; subst hA
    simp only [List.mem_singleton] at hu; subst hu
    rfl
  | mutBorrow absId regions hnoBorBot hinner hnotMem hsize hty ih =>
    simp only [Val.noStackedLoanShr] at hns
    intro A hA u hu
    simp only [List.mem_singleton] at hA; subst hA
    rcases List.mem_cons.mp hu with rfl | hu
    · rfl
    · rcases List.mem_flatMap.mp hu with ⟨A', hA', hu'⟩
      exact ih hns A' hA' u hu'

theorem MergeAbs.noStackedLoanShr {A₀ A₁ A : RegionAbs}
    (hmerge : MergeAbs A₀ A₁ A)
    (h₀ : ∀ v ∈ A₀.vals, v.noStackedLoanShr = Bool.true)
    (h₁ : ∀ v ∈ A₁.vals, v.noStackedLoanShr = Bool.true) :
    ∀ v ∈ A.vals, v.noStackedLoanShr = Bool.true := by
  induction hmerge with
  | union =>
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact h₀ v hv
    · exact h₁ v hv
  | @mutCancel B₀ B₁ B ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    apply ih
    · intro v hv
      have hv_in : v ∈ B₀.vals := by
        rw [hvals₀]
        rcases List.mem_append.mp hv with hv | hv
        · exact List.mem_append_left _ (List.mem_append_left _ hv)
        · exact List.mem_append_right _ hv
      exact h₀ v hv_in
    · intro v hv
      have hv_in : v ∈ B₁.vals := by
        rw [hvals₁]
        rcases List.mem_append.mp hv with hv | hv
        · exact List.mem_append_left _ (List.mem_append_left _ hv)
        · exact List.mem_append_right _ hv
      exact h₁ v hv_in
  | @sharedCancel B₀ B₁ B ℓ v pre₁ suf₁ hloan hvals₁ _ ih =>
    apply ih h₀
    intro v hv
    have hv_in : v ∈ B₁.vals := by
      rw [hvals₁]
      rcases List.mem_append.mp hv with hv | hv
      · exact List.mem_append_left _ (List.mem_append_left _ hv)
      · exact List.mem_append_right _ hv
    exact h₁ v hv_in

theorem RewriteBorrowShr.preserves_noStackedLoanShr {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (h : Ω₁.NoStackedLoanShr) : Ω₂.NoStackedLoanShr := by
  induction hrew with
  | refl => exact h
  | step _ _ hupd _ ih =>
    exact State.NoStackedLoanShr.of_update ih hupd rfl (Or.inl rfl)

theorem RewriteBorrowShrRes.preserves_noStackedLoanShr {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (h : Ω₁.NoStackedLoanShr) : Ω₂.NoStackedLoanShr := by
  induction hrew with
  | refl => exact h
  | stepShr _ _ hupd _ ih =>
    exact State.NoStackedLoanShr.of_update ih hupd rfl (Or.inl rfl)
  | stepRes _ _ hupd _ ih =>
    exact State.NoStackedLoanShr.of_update ih hupd rfl (Or.inl rfl)

theorem RewriteBorrowShrList.preserves_noStackedLoanShr {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (h : Ω₁.NoStackedLoanShr) : Ω₂.NoStackedLoanShr := by
  induction hrew with
  | nil _ => exact h
  | cons hstep _ ih =>
    exact ih (RewriteBorrowShr.preserves_noStackedLoanShr hstep h)

/-! ## 2c. Preservation Lemmas for `State.EnvIsEnvVal` -/

theorem Val.isEnvVal_of_isAnonClearable {v : Val} (h : v.isAnonClearable = Bool.true) :
    v.isEnvVal = Bool.true := by
  induction v <;> simp_all [Val.isAnonClearable, Val.isEnvVal]

@[simp]
theorem Val.isEnvVal_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).isEnvVal = v.isEnvVal := by
  induction v <;> simp_all [Val.substLoan, Val.isEnvVal]

theorem Val.isEnvVal_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.isEnvVal = Bool.true := by
  induction v <;> simp_all [Val.canTakeMutBor, Val.isEnvVal]

theorem Val.isEnvVal_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) :
    v.isEnvVal = Bool.true := by
  induction v <;> simp_all [Val.canEndMutBor, Val.isEnvVal]

theorem SharedReborrowVal.isEnvVal {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.isEnvVal = Bool.true ∧ v_f.isEnvVal = Bool.true := by
  induction h with
  | lit _ => exact ⟨rfl, rfl⟩
  | borrowShr _ => exact ⟨rfl, rfl⟩
  | sym hplain _ _ _ => exact ⟨Val.isEnvVal_of_isPlainVal hplain, rfl⟩
  | left _ _ ih => exact ⟨ih.1, ih.2⟩
  | right _ _ ih => exact ⟨ih.1, ih.2⟩
  | pair _ _ _ ih₁ ih₂ =>
    simp [Val.isEnvVal, ih₁.1, ih₁.2, ih₂.1, ih₂.2]
  | loanShr_keep _ ih =>
    simp [Val.isEnvVal, ih.1, ih.2]
  | loanShr_fresh _ ih =>
    simp [Val.isEnvVal, ih.1, ih.2]
  | loanShr_split_keep _ ih =>
    simp [Val.isEnvVal, ih.1, ih.2]
  | loanShr_split_fresh _ ih =>
    simp [Val.isEnvVal, ih.1, ih.2]

theorem State.EnvIsEnvVal.empty : (State.empty).EnvIsEnvVal := by
  intro id v h
  rw [State.empty_apply] at h; cases h

theorem State.EnvIsEnvVal.set {Ω : State} (h : Ω.EnvIsEnvVal) (id : Ident) {v : Val}
    (hv : v.isEnvVal = Bool.true) : (Ω.set id v).EnvIsEnvVal := by
  intro id' v' hg
  by_cases hEq : id' = id
  · subst hEq
    rw [State.set_self] at hg
    injection hg with hEq'; subst hEq'
    exact hv
  · rw [State.set_ne _ _ hEq] at hg
    exact h id' v' hg

theorem State.EnvIsEnvVal.erase {Ω : State} (h : Ω.EnvIsEnvVal) (id : Ident) :
    (Ω.erase id).EnvIsEnvVal := by
  intro id' v' hg
  rw [State.erase_apply] at hg
  split at hg <;> try contradiction
  exact h id' v' hg

theorem State.EnvIsEnvVal.pushAbs {Ω : State} (h : Ω.EnvIsEnvVal) (A : RegionAbs) :
    (Ω.pushAbs A).EnvIsEnvVal := by
  intro id v hg
  exact h id v hg

theorem State.EnvIsEnvVal.pushAbsList {Ω : State} (h : Ω.EnvIsEnvVal) (As : List RegionAbs) :
    (Ω.pushAbsList As).EnvIsEnvVal := by
  intro id v hg
  exact h id v hg

theorem State.EnvIsEnvVal.updateAbsVals {Ω : State} (h : Ω.EnvIsEnvVal) (absId : AbsId)
    (vals : List Val) : (Ω.updateAbsVals absId vals).EnvIsEnvVal := by
  intro id v hg
  exact h id v hg

theorem State.EnvIsEnvVal.removeAbs {Ω : State} (h : Ω.EnvIsEnvVal) (absId : AbsId) :
    (Ω.removeAbs absId).EnvIsEnvVal := by
  intro id v hg
  exact h id v hg

theorem State.EnvIsEnvVal.substLoan {Ω : State} (h : Ω.EnvIsEnvVal) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).EnvIsEnvVal := by
  intro id v hg
  simp only [State.substLoan_apply, Option.map_eq_some_iff] at hg
  obtain ⟨v₀, hv₀, rfl⟩ := hg
  rw [Val.isEnvVal_substLoan]
  exact h id v₀ hv₀

theorem State.EnvIsEnvVal.of_lookup {Ω : State} (h : Ω.EnvIsEnvVal)
    {hl : Hole} {v : Val} (hlook : Ω.lookup hl = some v)
    (hnotAbs : hl.insideAbs = Bool.false) : v.isEnvVal = Bool.true := by
  induction hl generalizing v with
  | id i => exact h i v hlook
  | abs absId idx => cases hnotAbs
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction)
    · rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      have hpair := ih hmatch hnotAbs
      simp only [Val.isEnvVal, Bool.and_eq_true] at hpair
      exact hpair.1
    · rename_i v₀ v₁ hmatch
      injection hlook with hEq; subst hEq
      have hpair := ih hmatch hnotAbs
      simp only [Val.isEnvVal, Bool.and_eq_true] at hpair
      exact hpair.2
    · rename_i v' τ hmatch
      injection hlook with hEq; subst hEq
      have hleft := ih hmatch hnotAbs
      simp only [Val.isEnvVal] at hleft
      exact hleft
    · rename_i v' τ hmatch
      injection hlook with hEq; subst hEq
      have hright := ih hmatch hnotAbs
      simp only [Val.isEnvVal] at hright
      exact hright
    · rename_i ℓ v' hmatch
      injection hlook with hEq; subst hEq
      have hbor := ih hmatch hnotAbs
      simp only [Val.isEnvVal] at hbor
      exact hbor
    · rename_i ℓ v' hmatch
      injection hlook with hEq; subst hEq
      have hloan := ih hmatch hnotAbs
      simp only [Val.isEnvVal] at hloan
      exact hloan

theorem State.EnvIsEnvVal.of_update {Ω Ω' : State} (h : Ω.EnvIsEnvVal)
    {hl : Hole} {w : Val} (hupd : Ω.update hl w = some Ω')
    (hw : hl.insideAbs = Bool.false → w.isEnvVal = Bool.true) :
    Ω'.EnvIsEnvVal := by
  induction hl generalizing w Ω' with
  | id i =>
    simp only [State.update] at hupd
    injection hupd with hEq; subst hEq
    exact h.set i (hw rfl)
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    rename_i A hfind
    split at hupd <;> try contradiction
    injection hupd with hEq; subst hEq
    exact h.updateAbsVals absId (A.vals.set idx w)
  | step hl δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction)
    · rename_i v₀ v₁ hmatch
      have hpair : hl.insideAbs = Bool.false → (Val.pair w v₁).isEnvVal = Bool.true := by
        intro hna
        have hprev := h.of_lookup hmatch hna
        simp only [Val.isEnvVal, Bool.and_eq_true] at hprev ⊢
        exact ⟨hw hna, hprev.2⟩
      exact ih hupd hpair
    · rename_i v₀ v₁ hmatch
      have hpair : hl.insideAbs = Bool.false → (Val.pair v₀ w).isEnvVal = Bool.true := by
        intro hna
        have hprev := h.of_lookup hmatch hna
        simp only [Val.isEnvVal, Bool.and_eq_true] at hprev ⊢
        exact ⟨hprev.1, hw hna⟩
      exact ih hupd hpair
    · rename_i v' τ hmatch
      have hleft : hl.insideAbs = Bool.false → (Val.left w τ).isEnvVal = Bool.true := by
        intro hna
        simp only [Val.isEnvVal]
        exact hw hna
      exact ih hupd hleft
    · rename_i v' τ hmatch
      have hright : hl.insideAbs = Bool.false → (Val.right w τ).isEnvVal = Bool.true := by
        intro hna
        simp only [Val.isEnvVal]
        exact hw hna
      exact ih hupd hright
    · rename_i ℓ v' hmatch
      have hbm : hl.insideAbs = Bool.false → (Val.borrowMut ℓ w).isEnvVal = Bool.true := by
        intro hna
        simp only [Val.isEnvVal]
        exact hw hna
      exact ih hupd hbm
    · rename_i ℓ v' hmatch
      have hls : hl.insideAbs = Bool.false → (Val.loanShr ℓ w).isEnvVal = Bool.true := by
        intro hna
        simp only [Val.isEnvVal]
        exact hw hna
      exact ih hupd hls

theorem RewriteBorrowShr.preserves_envIsEnvVal {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (h : Ω₁.EnvIsEnvVal) : Ω₂.EnvIsEnvVal := by
  induction hrew with
  | refl => exact h
  | step _ _ hupd _ ih =>
    exact State.EnvIsEnvVal.of_update ih hupd (fun _ => rfl)

theorem RewriteBorrowShrRes.preserves_envIsEnvVal {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (h : Ω₁.EnvIsEnvVal) : Ω₂.EnvIsEnvVal := by
  induction hrew with
  | refl => exact h
  | stepShr _ _ hupd _ ih =>
    exact State.EnvIsEnvVal.of_update ih hupd (fun _ => rfl)
  | stepRes _ _ hupd _ ih =>
    exact State.EnvIsEnvVal.of_update ih hupd (fun _ => rfl)

theorem RewriteBorrowShrList.preserves_envIsEnvVal {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (h : Ω₁.EnvIsEnvVal) : Ω₂.EnvIsEnvVal := by
  induction hrew with
  | nil _ => exact h
  | cons hstep _ ih =>
    exact ih (RewriteBorrowShr.preserves_envIsEnvVal hstep h)

/-! ## 3. Counting Additivity & At-Most-One Equivalence Lemmas -/

theorem valStepAdditive_countSym (σ : SymId) : ValStepAdditive (Val.countSym σ) where
  lit_zero _ := rfl
  bot_zero _ := rfl
  ignored_zero _ := rfl
  borrowShr_zero _ := rfl
  borrowRes_zero _ := rfl
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  loanShr_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := by simp [Val.countSym]; omega

theorem valStepAdditive_countLoanMut (ℓ : Loan) : ValStepAdditive (Val.countLoanMut ℓ) where
  lit_zero _ := rfl
  bot_zero _ := rfl
  ignored_zero _ := rfl
  borrowShr_zero _ := rfl
  borrowRes_zero _ := rfl
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  loanShr_eq _ _ := rfl
  borrowMut_ge _ _ := Nat.le_refl _
  borrowMut_diff _ _ _ := by simp [Val.countLoanMut]; omega

theorem valStepAdditive_countBorrowMut (ℓ : Loan) : ValStepAdditive (Val.countBorrowMut ℓ) where
  lit_zero _ := rfl
  bot_zero _ := rfl
  ignored_zero _ := rfl
  borrowShr_zero _ := rfl
  borrowRes_zero _ := rfl
  pair_add _ _ := rfl
  left_eq _ _ := rfl
  right_eq _ _ := rfl
  loanShr_eq _ _ := rfl
  borrowMut_ge _ _ := by simp [Val.countBorrowMut]
  borrowMut_diff _ _ _ := by simp [Val.countBorrowMut]; omega

theorem atMostOneSym_iff {Ω : State} {σ : SymId} :
    Ω.AtMostOneSym σ ↔ AtMostOneOf (Val.countSym σ) Ω := by
  have hzero : ∀ v : Val, v.containsSym σ = Bool.false ↔ v.countSym σ = 0 := by
    intro v
    constructor
    · intro hf
      cases hc : v.countSym σ with
      | zero => rfl
      | succ n =>
        have ht := Val.containsSym_iff_countSym_pos (v := v) (σ := σ).mpr (by omega)
        rw [hf] at ht; cases ht
    · intro hz
      apply Bool.eq_false_iff.mpr
      intro ht
      have hp := Val.containsSym_iff_countSym_pos.mp ht
      omega
  have habs : Ω.absCountSym σ = absSumCnt (Val.countSym σ) Ω.abs := rfl
  simp only [State.AtMostOneSym, AtMostOneOf, habs, Val.containsSym_iff_countSym_pos, hzero]

theorem atMostOneLoanMut_iff {Ω : State} {ℓ : Loan} :
    Ω.AtMostOneLoanMut ℓ ↔ AtMostOneOf (Val.countLoanMut ℓ) Ω := by
  have hzero : ∀ v : Val, v.containsLoanMut ℓ = Bool.false ↔ v.countLoanMut ℓ = 0 := by
    intro v
    constructor
    · intro hf
      cases hc : v.countLoanMut ℓ with
      | zero => rfl
      | succ n =>
        have ht := Val.containsLoanMut_iff_countLoanMut_pos (v := v) (ℓ := ℓ).mpr (by omega)
        rw [hf] at ht; cases ht
    · intro hz
      apply Bool.eq_false_iff.mpr
      intro ht
      have hp := Val.containsLoanMut_iff_countLoanMut_pos.mp ht
      omega
  have habs : Ω.absCountLoanMut ℓ = absSumCnt (Val.countLoanMut ℓ) Ω.abs := rfl
  simp only [State.AtMostOneLoanMut, AtMostOneOf, habs, Val.containsLoanMut_iff_countLoanMut_pos, hzero]

theorem atMostOneBorrowMut_iff {Ω : State} {ℓ : Loan} :
    Ω.AtMostOneBorrowMut ℓ ↔ AtMostOneOf (Val.countBorrowMut ℓ) Ω := by
  have hzero : ∀ v : Val, v.containsBorrowMut ℓ = Bool.false ↔ v.countBorrowMut ℓ = 0 := by
    intro v
    constructor
    · exact Val.countBorrowMut_eq_zero_of_containsBorrowMut_false
    · intro hz
      apply Bool.eq_false_iff.mpr
      intro ht
      have hp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp ht
      omega
  have habs : Ω.absCountBorrowMut ℓ = absSumCnt (Val.countBorrowMut ℓ) Ω.abs := rfl
  simp only [State.AtMostOneBorrowMut, AtMostOneOf, habs, Val.containsBorrowMut_iff_countBorrowMut_pos, hzero]

theorem sharedReborrowVal_countSym {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (σ : SymId) :
    v_k.countSym σ = v.countSym σ ∧
    v_f.countSym σ ≤ 1 ∧
    (1 ≤ v_f.countSym σ → Ω.FreshSym σ) := by
  induction hpart with
  | lit _ | borrowShr _ =>
    refine ⟨rfl, by simp [Val.countSym], fun h => by simp [Val.countSym] at h⟩
  | @sym w σ' τ _ hfresh _ _ =>
    refine ⟨rfl, ?_, ?_⟩
    · simp only [Val.countSym]; split <;> omega
    · intro hpos
      simp only [Val.countSym] at hpos
      by_cases hEq : σ == σ'
      · rw [eq_of_beq hEq]; exact hfresh
      · simp [hEq] at hpos
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.countSym] using ih
  | @pair a a_k a_f b b_k b_f _ _ _ _ hdisj ih₁ ih₂ =>
    rcases ih₁ with ⟨hk₁, hf₁, hfr₁⟩
    rcases ih₂ with ⟨hk₂, hf₂, hfr₂⟩
    have hdisj_cnt : a_f.countSym σ = 0 ∨ b_f.countSym σ = 0 := by
      rcases hdisj σ with ha | hb
      · left
        cases hc : a_f.countSym σ with
        | zero => rfl
        | succ n =>
          have ht := (Val.containsSym_iff_countSym_pos (v := a_f) (σ := σ)).mpr (by omega)
          rw [ha] at ht; cases ht
      · right
        cases hc : b_f.countSym σ with
        | zero => rfl
        | succ n =>
          have ht := (Val.containsSym_iff_countSym_pos (v := b_f) (σ := σ)).mpr (by omega)
          rw [hb] at ht; cases ht
    refine ⟨by simp [Val.countSym, hk₁, hk₂], ?_, ?_⟩
    · simp only [Val.countSym]; omega
    · intro hpos
      simp only [Val.countSym] at hpos
      by_cases hp₁ : 1 ≤ a_f.countSym σ
      · exact hfr₁ hp₁
      · exact hfr₂ (by omega)

theorem sharedReborrowVal_countLoanMut_zero {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 ∧ v_k.countLoanMut ℓ = 0 ∧ v_f.countLoanMut ℓ = 0 := by
  induction hpart with
  | lit _ | borrowShr _ => simp [Val.countLoanMut]
  | @sym w _ _ hplain _ _ _ =>
    have hf : w.containsLoanMut ℓ = Bool.false := by
      cases hc : w.containsLoanMut ℓ with
      | false => rfl
      | true =>
        have hl := Val.containsLoan_of_containsLoanMut hc
        rw [Val.containsLoan_false_of_isPlainVal hplain ℓ] at hl; cases hl
    have hz : w.countLoanMut ℓ = 0 := by
      cases hc : w.countLoanMut ℓ with
      | zero => rfl
      | succ n =>
        have ht := (Val.containsLoanMut_iff_countLoanMut_pos (v := w) (ℓ := ℓ)).mpr (by omega)
        rw [hf] at ht; cases ht
    exact ⟨hz, hz, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.countLoanMut] using ih
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.countLoanMut]
    omega

theorem sharedReborrowVal_countBorrowMut_zero {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v.countBorrowMut ℓ = 0 ∧ v_k.countBorrowMut ℓ = 0 ∧ v_f.countBorrowMut ℓ = 0 := by
  induction hpart with
  | lit _ | borrowShr _ => simp [Val.countBorrowMut]
  | @sym w _ _ hplain _ _ _ =>
    have hf : w.containsBorrowMut ℓ = Bool.false := by
      cases hc : w.containsBorrowMut ℓ with
      | false => rfl
      | true =>
        have hl := Val.containsLoan_of_containsBorrowMut hc
        rw [Val.containsLoan_false_of_isPlainVal hplain ℓ] at hl; cases hl
    have hz : w.countBorrowMut ℓ = 0 := by
      cases hc : w.countBorrowMut ℓ with
      | zero => rfl
      | succ n =>
        have ht := (Val.containsBorrowMut_iff_countBorrowMut_pos (v := w) (ℓ := ℓ)).mpr (by omega)
        rw [hf] at ht; cases ht
    exact ⟨hz, hz, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.countBorrowMut] using ih
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.countBorrowMut]
    omega

theorem isZeroOf_countSym_of_freshSym {Ω : State} {σ : SymId} (hf : Ω.FreshSym σ) :
    IsZeroOf (Val.countSym σ) Ω := by
  refine ⟨?_, ?_⟩
  · intro id v hg
    cases hc : v.countSym σ with
    | zero => rfl
    | succ n =>
      exfalso
      exact hf (Or.inl ⟨id, v, hg, (Val.containsSym_iff_countSym_pos (v := v) (σ := σ)).mpr (by omega)⟩)
  · simp only [absSumCnt]
    rw [list_sum_eq_zero_iff]
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
    cases hc : listSumCnt (Val.countSym σ) A.vals with
    | zero => rfl
    | succ n =>
      exfalso
      have hcon : A.containsSym σ = Bool.true :=
        (RegionAbs.containsSym_iff_countSym_pos (A := A) (σ := σ)).mpr
          (by change 1 ≤ listSumCnt (Val.countSym σ) A.vals; omega)
      exact hf (Or.inr ⟨A, hA, hcon⟩)

theorem isZeroOf_countLoanMut_of_freshLoan {Ω : State} {ℓ : Loan} (hf : Ω.FreshLoan ℓ) :
    IsZeroOf (Val.countLoanMut ℓ) Ω := by
  refine ⟨?_, ?_⟩
  · intro id v hg
    cases hc : v.countLoanMut ℓ with
    | zero => rfl
    | succ n =>
      exfalso
      exact hf (State.containsLoan_of_containsLoanMut
        (Or.inl ⟨id, v, hg, (Val.containsLoanMut_iff_countLoanMut_pos (v := v) (ℓ := ℓ)).mpr (by omega)⟩))
  · simp only [absSumCnt]
    rw [list_sum_eq_zero_iff]
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
    cases hc : listSumCnt (Val.countLoanMut ℓ) A.vals with
    | zero => rfl
    | succ n =>
      exfalso
      have hcon : A.containsLoanMut ℓ = Bool.true :=
        (RegionAbs.containsLoanMut_iff_countLoanMut_pos (A := A) (ℓ := ℓ)).mpr
          (by change 1 ≤ listSumCnt (Val.countLoanMut ℓ) A.vals; omega)
      exact hf (State.containsLoan_of_containsLoanMut (Or.inr ⟨A, hA, hcon⟩))

theorem isZeroOf_countBorrowMut_of_freshLoan {Ω : State} {ℓ : Loan} (hf : Ω.FreshLoan ℓ) :
    IsZeroOf (Val.countBorrowMut ℓ) Ω := by
  refine ⟨?_, ?_⟩
  · intro id v hg
    cases hc : v.countBorrowMut ℓ with
    | zero => rfl
    | succ n =>
      exfalso
      exact hf (State.containsLoan_of_containsBorrowMut
        (Or.inl ⟨id, v, hg, (Val.containsBorrowMut_iff_countBorrowMut_pos (v := v) (ℓ := ℓ)).mpr (by omega)⟩))
  · simp only [absSumCnt]
    rw [list_sum_eq_zero_iff]
    intro x hx
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
    cases hc : listSumCnt (Val.countBorrowMut ℓ) A.vals with
    | zero => rfl
    | succ n =>
      exfalso
      have hcon : A.containsBorrowMut ℓ = Bool.true :=
        (RegionAbs.containsBorrowMut_iff_countBorrowMut_pos (A := A) (ℓ := ℓ)).mpr
          (by change 1 ≤ listSumCnt (Val.countBorrowMut ℓ) A.vals; omega)
      exact hf (State.containsLoan_of_containsBorrowMut (Or.inr ⟨A, hA, hcon⟩))

theorem State.isConcrete.uniqueSym {Ω : State} (hconc : Ω.isConcrete) : Ω.UniqueSym := by
  intro σ
  rw [atMostOneSym_iff]
  apply AtMostOneOf.of_zero
  apply isZeroOf_countSym_of_freshSym
  rintro (⟨id, v, hg, hcon⟩ | ⟨A, hA, _⟩)
  · rw [Val.containsSym_eq_false_of_isConcrete (hconc.2 id v hg) σ] at hcon
    cases hcon
  · rw [hconc.1] at hA; cases hA

theorem val_countSym_substLoan (ℓ_new ℓ_old : Loan) (v : Val) (σ : SymId) :
    (v.substLoan ℓ_new ℓ_old).countSym σ = v.countSym σ := by
  induction v <;> simp_all [Val.substLoan, Val.countSym]

theorem val_countLoanMut_substLoan (ℓ_new ℓ_old : Loan) (v : Val) (ℓ : Loan) :
    (v.substLoan ℓ_new ℓ_old).countLoanMut ℓ =
      if ℓ == ℓ_new then
        (if ℓ_old == ℓ_new then v.countLoanMut ℓ_new else v.countLoanMut ℓ_new + v.countLoanMut ℓ_old)
      else if ℓ == ℓ_old then 0
      else v.countLoanMut ℓ := by
  induction v with
  | loanMut ℓ' τ =>
    simp only [Val.substLoan, Val.countLoanMut]
    by_cases h₁ : ℓ' = ℓ_old
    · subst h₁
      by_cases h₂ : ℓ = ℓ_new
      · subst h₂
        by_cases h₃ : ℓ' = ℓ
        · subst h₃; simp
        · simp [beq_false_of_ne h₃, beq_false_of_ne (Ne.symm h₃)]
      · by_cases h₃ : ℓ = ℓ'
        · subst h₃; simp [h₂]
        · simp [h₂, h₃]
    · simp only [beq_false_of_ne h₁, Bool.false_eq_true, ite_false]
      by_cases h₂ : ℓ = ℓ_new
      · subst h₂
        by_cases h₃ : ℓ_old = ℓ
        · subst h₃; simp
        · simp [beq_false_of_ne h₃, beq_false_of_ne (Ne.symm h₁)]
      · by_cases h₃ : ℓ = ℓ_old
        · subst h₃; simp [beq_false_of_ne (Ne.symm h₁), beq_false_of_ne h₂]
        · simp [beq_false_of_ne h₂, beq_false_of_ne h₃]
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, Val.countLoanMut]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.countLoanMut] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.countLoanMut, ih₀, ih₁]
    split <;> try split
    all_goals omega

theorem val_countBorrowMut_substLoan (ℓ_new ℓ_old : Loan) (v : Val) (ℓ : Loan) :
    (v.substLoan ℓ_new ℓ_old).countBorrowMut ℓ =
      if ℓ == ℓ_new then
        (if ℓ_old == ℓ_new then v.countBorrowMut ℓ_new else v.countBorrowMut ℓ_new + v.countBorrowMut ℓ_old)
      else if ℓ == ℓ_old then 0
      else v.countBorrowMut ℓ := by
  induction v with
  | borrowMut ℓ' u ih =>
    simp only [Val.substLoan, Val.countBorrowMut, ih]
    by_cases h₁ : ℓ' = ℓ_old
    · subst h₁
      by_cases h₂ : ℓ = ℓ_new
      · subst h₂
        by_cases h₃ : ℓ' = ℓ
        · subst h₃; simp
        · simp [beq_false_of_ne h₃, beq_false_of_ne (Ne.symm h₃)]; omega
      · by_cases h₃ : ℓ = ℓ'
        · subst h₃; simp [h₂]
        · simp [h₂, h₃]
    · simp only [beq_false_of_ne h₁, Bool.false_eq_true, ite_false]
      by_cases h₂ : ℓ = ℓ_new
      · subst h₂
        by_cases h₃ : ℓ_old = ℓ
        · subst h₃; simp
        · simp [beq_false_of_ne h₃, beq_false_of_ne (Ne.symm h₁)]; omega
      · by_cases h₃ : ℓ = ℓ_old
        · subst h₃; simp [beq_false_of_ne (Ne.symm h₁), beq_false_of_ne h₂]
        · simp [beq_false_of_ne h₂, beq_false_of_ne h₃]
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, Val.countBorrowMut]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.countBorrowMut] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.countBorrowMut, ih₀, ih₁]
    split <;> try split
    all_goals omega

/-! ## 4. Preservation of Basic Well-Formedness -/

/-- Any value with zero `fLoanShr` treeSum for all loans has no outer or stacked shared loans. -/
theorem Val.noStackedLoanShr_of_treeSum_fLoanShr_zero {v : Val}
    (hz : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0) :
    v.outerLoanShr?.isNone = Bool.true ∧ v.noStackedLoanShr = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    exact ⟨rfl, rfl⟩
  | left u _ ih | right u _ ih | borrowMut _ u ih =>
    exact ⟨rfl, (ih (fun ℓ => by simpa [Val.treeSum, fLoanShr] using hz ℓ)).2⟩
  | pair u₀ u₁ ih₀ ih₁ =>
    obtain ⟨_, hns₀⟩ := ih₀ (fun ℓ => by have := hz ℓ; simp only [Val.treeSum] at this; omega)
    obtain ⟨_, hns₁⟩ := ih₁ (fun ℓ => by have := hz ℓ; simp only [Val.treeSum] at this; omega)
    exact ⟨rfl, by simp [Val.noStackedLoanShr, hns₀, hns₁]⟩
  | loanShr ℓ u _ =>
    have := hz ℓ
    simp [Val.treeSum, fLoanShr] at this

/-- The empty state satisfies `State.WF`. -/
theorem State.WF.empty : State.empty.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, State.NoStackedLoanShr.empty, State.EnvIsEnvVal.empty⟩
  · simp [State.AllUniqueAbs]
  · intro ℓ hshr
    rcases hshr with ⟨id, u, hid, _⟩ | ⟨A, hA, _⟩
    · cases hid
    · cases hA
  · intro σ; rw [atMostOneSym_iff]
    apply AtMostOneOf.of_zero
    refine ⟨fun id v h => ?_, rfl⟩
    rw [State.empty_apply] at h; cases h
  · intro ℓ; rw [atMostOneLoanMut_iff]
    apply AtMostOneOf.of_zero
    refine ⟨fun id v h => ?_, rfl⟩
    rw [State.empty_apply] at h; cases h
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    apply AtMostOneOf.of_zero
    refine ⟨fun id v h => ?_, rfl⟩
    rw [State.empty_apply] at h; cases h
  · intro ℓ hbsr
    rcases hbsr with ⟨_, _, hid, _⟩ | ⟨_, hA, _⟩
    · cases hid
    · cases hA
  · intro ℓ hbm
    rcases hbm with ⟨_, _, hid, _⟩ | ⟨_, hA, _⟩
    · cases hid
    · cases hA

/-- Setting an environment identifier (whose overwritten value contains no loans) to a value `v`
    with zero loan/mutable-borrow/symbolic counts and backed shared/reserved borrows preserves `State.WF`. -/
theorem State.WF.set_of_zero_counts {Ω : State} (hΩ : Ω.WF) (id : Ident) {v : Val}
    (hnoLoans : ∀ w, Ω id = some w →
      ∀ ℓ, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false)
    (hz_shr : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0)
    (hz_mut : ∀ ℓ, v.treeSum (fLoanMut ℓ) = 0)
    (hz_bm : ∀ ℓ, v.treeSum (fBorMut ℓ) = 0)
    (h_bsr : ∀ ℓ, 1 ≤ v.treeSum (fBorShrRes ℓ) → Ω.containsLoanShr ℓ)
    (hz_sym : ∀ σ, v.countSym σ = 0)
    (hz_lm : ∀ ℓ, v.countLoanMut ℓ = 0)
    (hz_lbm : ∀ ℓ, v.countBorrowMut ℓ = 0)
    (hv_env : v.isEnvVal = Bool.true := by rfl) :
    (Ω.set id v).WF := by
  have hkeep_shr : ∀ ℓ', Ω.containsLoanShr ℓ' → (Ω.set id v).containsLoanShr ℓ' := by
    intro ℓ' hls
    rcases hls with ⟨id', w, hid', hc⟩ | hA
    · have hne : id' ≠ id := fun heq => by
        subst heq
        rw [(hnoLoans w hid' ℓ').1] at hc
        cases hc
      exact Or.inl ⟨id', w, by rw [State.set_ne _ _ hne, hid'], hc⟩
    · exact Or.inr (by rw [State.set_abs]; exact hA)
  have hkeep_mut : ∀ ℓ', Ω.containsLoanMut ℓ' → (Ω.set id v).containsLoanMut ℓ' := by
    intro ℓ' hlm
    rcases hlm with ⟨id', w, hid', hc⟩ | hA
    · have hne : id' ≠ id := fun heq => by
        subst heq
        rw [(hnoLoans w hid' ℓ').2] at hc
        cases hc
      exact Or.inl ⟨id', w, by rw [State.set_ne _ _ hne, hid'], hc⟩
    · exact Or.inr (by rw [State.set_abs]; exact hA)
  refine ⟨hΩ.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_,
    hΩ.noStackedLoanShr.set id (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero hz_shr).2,
    hΩ.envIsEnvVal.set id hv_env⟩
  · intro ℓ' hshr
    have hshr_l : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases hshr with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hid'; cases hid'
          rw [hz_shr ℓ'] at hpos; omega
        · rw [State.set_ne _ _ heq] at hid'
          exact Or.inl ⟨id', w, hid', hpos⟩
      · exact Or.inr hA
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hid'; cases hid'
          rw [hz_mut ℓ'] at hpos; omega
        · rw [State.set_ne _ _ heq] at hid'
          exact Or.inl ⟨id', w, hid', hpos⟩
      · exact Or.inr hA
    · rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = id
        · subst heq; rw [State.set_self] at hid'; cases hid'
          rw [hz_bm ℓ'] at hpos; omega
        · rw [State.set_ne _ _ heq] at hid'
          exact Or.inl ⟨id', w, hid', hpos⟩
      · exact Or.inr hA
  · intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_set_zero_general id (hz_sym σ')
  · intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_set_zero_general id (hz_lm ℓ')
  · intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_set_zero_general id (hz_lbm ℓ')
  · intro ℓ' hbsr
    rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
    rcases hbsr with ⟨id', w, hid', hpos⟩ | hA
    · by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hid'; cases hid'
        exact hkeep_shr ℓ' (h_bsr ℓ' hpos)
      · rw [State.set_ne _ _ heq] at hid'
        exact hkeep_shr ℓ' (hΩ.borrowShrResHasLoan ℓ'
          ((State.containsBorrowShrRes_iff_anyValTree Ω ℓ').mpr (Or.inl ⟨id', w, hid', hpos⟩)))
    · rw [State.set_abs] at hA
      exact hkeep_shr ℓ' (hΩ.borrowShrResHasLoan ℓ'
        ((State.containsBorrowShrRes_iff_anyValTree Ω ℓ').mpr (Or.inr hA)))
  · intro ℓ' hbm
    rw [State.containsBorrowMut_iff_anyValTree] at hbm
    rcases hbm with ⟨id', w, hid', hpos⟩ | hA
    · by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hid'; cases hid'
        rw [hz_bm ℓ'] at hpos; omega
      · rw [State.set_ne _ _ heq] at hid'
        exact hkeep_mut ℓ' (hΩ.borrowMutHasLoan ℓ'
          ((State.containsBorrowMut_iff_anyValTree Ω ℓ').mpr (Or.inl ⟨id', w, hid', hpos⟩)))
    · rw [State.set_abs] at hA
      exact hkeep_mut ℓ' (hΩ.borrowMutHasLoan ℓ'
        ((State.containsBorrowMut_iff_anyValTree Ω ℓ').mpr (Or.inr hA)))

/-- Setting a loan-free environment identifier to `⊥` preserves `State.WF`. -/
theorem State.WF.set_bot {Ω : State} (hΩ : Ω.WF) (id : Ident) (τ : Ty)
    (hnoLoans : ∀ w, Ω id = some w →
      ∀ ℓ, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    (Ω.set id (.bot τ)).WF := by
  refine hΩ.set_of_zero_counts id hnoLoans ?_ ?_ ?_ (fun _ h => by simp [Val.treeSum, fBorShrRes] at h) ?_ ?_ ?_
    <;> intro _ <;> rfl

/-- Erasing a loan-free environment identifier preserves `State.WF`. -/
theorem State.WF.erase {Ω : State} (hΩ : Ω.WF) (id : Ident)
    (hnoLoans : ∀ w, Ω id = some w →
      ∀ ℓ, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    (Ω.erase id).WF := by
  have hkeep_shr : ∀ ℓ', Ω.containsLoanShr ℓ' → (Ω.erase id).containsLoanShr ℓ' := by
    intro ℓ' hls
    rcases hls with ⟨id', w, hid', hc⟩ | hA
    · have hne : id' ≠ id := fun heq => by
        subst heq
        rw [(hnoLoans w hid' ℓ').1] at hc
        cases hc
      refine Or.inl ⟨id', w, ?_, hc⟩
      simp [State.erase_apply, beq_false_of_ne hne, hid']
    · exact Or.inr hA
  have hkeep_mut : ∀ ℓ', Ω.containsLoanMut ℓ' → (Ω.erase id).containsLoanMut ℓ' := by
    intro ℓ' hlm
    rcases hlm with ⟨id', w, hid', hc⟩ | hA
    · have hne : id' ≠ id := fun heq => by
        subst heq
        rw [(hnoLoans w hid' ℓ').2] at hc
        cases hc
      refine Or.inl ⟨id', w, ?_, hc⟩
      simp [State.erase_apply, beq_false_of_ne hne, hid']
    · exact Or.inr hA
  refine ⟨hΩ.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_, hΩ.noStackedLoanShr.erase id, hΩ.envIsEnvVal.erase id⟩
  · intro ℓ hshr
    have hshr_orig : Ω.containsLoanShr ℓ := by
      rcases hshr with ⟨id', w, hid', hc⟩ | hA
      · rw [State.erase_apply] at hid'
        split at hid' <;> try contradiction
        exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr_orig
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · rw [State.erase_apply] at hid'
        split at hid' <;> try contradiction
        exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · rw [State.erase_apply] at hid'
        split at hid' <;> try contradiction
        exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
  · intro σ; rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_erase id
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ)).of_erase id
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)).of_erase id
  · intro ℓ hbsr
    have hbsr_orig : Ω.containsBorrowShrRes ℓ := by
      rcases hbsr with ⟨id', w, hid', hc⟩ | hA
      · rw [State.erase_apply] at hid'
        split at hid' <;> try contradiction
        exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    exact hkeep_shr ℓ (hΩ.borrowShrResHasLoan ℓ hbsr_orig)
  · intro ℓ hbm
    have hbm_orig : Ω.containsBorrowMut ℓ := by
      rcases hbm with ⟨id', w, hid', hc⟩ | hA
      · rw [State.erase_apply] at hid'
        split at hid' <;> try contradiction
        exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    exact hkeep_mut ℓ (hΩ.borrowMutHasLoan ℓ hbm_orig)

/-! ## 5. Preservation Across Refinement (`StateRel`) -/

theorem State.AllUniqueAbs.of_abs_nil {Ω : State} (h : Ω.abs = []) : Ω.AllUniqueAbs := by
  simp [State.AllUniqueAbs, h]

theorem State.AllUniqueAbs.of_isConcrete {Ω : State} (h : Ω.isConcrete) : Ω.AllUniqueAbs :=
  State.AllUniqueAbs.of_abs_nil h.1

theorem State.AllUniqueAbs.uniqueAbsAt {Ω : State} (h : Ω.AllUniqueAbs) (a : AbsId) :
    Ω.UniqueAbsAt a := by
  unfold State.UniqueAbsAt
  unfold State.AllUniqueAbs at h
  generalize Ω.abs = As at h ⊢
  induction As with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases h with ⟨hnot, hBs⟩
    simp only [List.countP_cons]
    by_cases hEq : (B.absId == a) = Bool.true
    · have ha : B.absId = a := eq_of_beq hEq
      have hzero : Bs.countP (fun C => C.absId == a) = 0 := by
        rw [List.countP_eq_zero]
        intro C hC
        simp only [beq_iff_eq]
        intro hCa
        exact hnot ⟨C, hC, hCa.trans ha.symm⟩
      simp [hEq, hzero]
    · simp only [Bool.not_eq_true] at hEq
      simpa [hEq] using ih hBs

theorem State.AllUniqueAbs.uniqueAbsIn {Ω : State} (h : Ω.AllUniqueAbs) (h₀ : Hole) :
    h₀.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases h₀.absId? with
  | none => trivial
  | some a => exact h.uniqueAbsAt a

theorem State.AllUniqueAbs.pushAbsList {Ω : State} {As : List RegionAbs}
    (h : Ω.AllUniqueAbs)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, Ω.FreshAbsId A.absId) :
    (Ω.pushAbsList As).AllUniqueAbs := by
  unfold State.AllUniqueAbs at h ⊢
  simp only [State.pushAbsList, List.map_append, List.nodup_append]
  refine ⟨h, hnodup, ?_⟩
  intro a ha b hb hEq
  subst hEq
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
  obtain ⟨A, hA, hA_eq⟩ := List.mem_map.mp hb
  exact hfresh A hA ⟨B, hB, hA_eq.symm⟩

theorem State.AllUniqueAbs.pushAbs {Ω : State} {A : RegionAbs}
    (h : Ω.AllUniqueAbs) (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).AllUniqueAbs :=
  h.pushAbsList (As := [A]) (by simp) (by intro B hB; simp at hB; subst hB; exact hfresh)

theorem State.AllUniqueAbs.removeAbs {Ω : State} (h : Ω.AllUniqueAbs) (a : AbsId) :
    (Ω.removeAbs a).AllUniqueAbs := by
  unfold State.AllUniqueAbs at h ⊢
  simp only [State.removeAbs]
  generalize Ω.abs = As at h ⊢
  induction As with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases h with ⟨hnot, hBs⟩
    simp only [List.filter_cons]
    cases hne : B.absId != a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hBs
    · simp only [↓reduceIte, List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih hBs⟩
      rintro ⟨C, hC, hCB⟩
      exact hnot ⟨C, (List.mem_filter.mp hC).1, hCB⟩

/-- `StateRel` preserves `State.AllUniqueAbs`. -/
theorem StateRel.preserves_allUniqueAbs {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (h : Ω_l.AllUniqueAbs) : Ω_r.AllUniqueAbs := by
  induction hrel with
  | refl => exact h
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | toSymbolic _ _ _ hupd _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | moveValue _ _ _ _ hupd _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | @toAbs Ω₀ u _ _ _ _ hnodup hfresh =>
    exact (show (Ω₀.erase (.unnamed u)).AllUniqueAbs from h).pushAbsList hnodup (fun A hA => hfresh A hA)
  | mergeAbs _ _ _ _ _ _ hfreshAbs _ _ =>
    exact ((h.removeAbs _).removeAbs _).pushAbs hfreshAbs
  | clearAbs _ _ _ =>
    exact h.removeAbs _
  | freshMutLoan _ _ hupd _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | freshSharedLoan _ _ hupd _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | reborrowMutBorrow _ _ hupd _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | freshSharedBorrow _ _ =>
    exact h
  | reborrowSharedLoan _ _ _ hfreshAbs hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have heq := (hrewSplits.abs_map_absId_eq).trans ((hrew.abs_map_absId_eq).trans (State.abs_map_absId_update hupd))
    exact State.AllUniqueAbs.pushAbs (by unfold State.AllUniqueAbs at h ⊢; rwa [heq])
      (State.FreshAbsId.of_abs_map_eq heq hfreshAbs)
  | absEndSharedLoan _ _ _ hupd _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | absEndDupSharedBorrow _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | reborrowSharedBorrow _ _ _ hfreshAbs hupd hrew _ _ _ _ _ _ hrewSplits =>
    have heq := (hrewSplits.abs_map_absId_eq).trans ((hrew.abs_map_absId_eq).trans (State.abs_map_absId_update hupd))
    exact State.AllUniqueAbs.pushAbs (by unfold State.AllUniqueAbs at h ⊢; rwa [heq])
      (State.FreshAbsId.of_abs_map_eq heq hfreshAbs)
  | absClearValue _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | absDeconstructPair _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | absDeconstructSum _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | anonValue _ _ =>
    exact h
  | absPerm _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | @substLoan Ω₀ ℓ_new ℓ_old _ _ =>
    unfold State.AllUniqueAbs at h ⊢
    have heq : (Ω₀.substLoan ℓ_new ℓ_old).abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
      simp only [State.substLoan, List.map_map]
      congr 1
    rwa [heq]

/-- `StateRel` preserves `State.NoMixedLoans`. -/
theorem StateRel.preserves_noMixedLoans {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hno : Ω_l.NoMixedLoans) :
    Ω_r.NoMixedLoans := by
  have hf_shr : ∀ ℓ, (∀ l, fLoanShr ℓ (.lit l) = 0) ∧ (∀ τ, fLoanShr ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fLoanShr ℓ (.sym σ τ) = 0) ∧ (∀ τ, fLoanShr ℓ (.ignored τ) = 0) ∧
      (∀ ℓ', fLoanShr ℓ (.borrowShr ℓ') = 0) ∧ (∀ ℓ', fLoanShr ℓ (.borrowRes ℓ') = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hf_lm : ∀ ℓ, (∀ l, fLoanMut ℓ (.lit l) = 0) ∧ (∀ τ, fLoanMut ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fLoanMut ℓ (.sym σ τ) = 0) ∧ (∀ τ, fLoanMut ℓ (.ignored τ) = 0) ∧
      (∀ ℓ', fLoanMut ℓ (.borrowShr ℓ') = 0) ∧ (∀ ℓ', fLoanMut ℓ (.borrowRes ℓ') = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hf_bm : ∀ ℓ, (∀ l, fBorMut ℓ (.lit l) = 0) ∧ (∀ τ, fBorMut ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fBorMut ℓ (.sym σ τ) = 0) ∧ (∀ τ, fBorMut ℓ (.ignored τ) = 0) ∧
      (∀ ℓ', fBorMut ℓ (.borrowShr ℓ') = 0) ∧ (∀ ℓ', fBorMut ℓ (.borrowRes ℓ') = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  induction hrel with
  | refl => exact hno
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hno)
  | @toSymbolic Ω₀ _ _ _ _ _ _ _ _ hupd _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_shr ℓ) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr)
        (Or.inl ⟨_, _, hupd, rfl⟩))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_lm ℓ) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h)
          (Or.inl ⟨_, _, hupd, rfl⟩))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_bm ℓ) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)
          (Or.inl ⟨_, _, hupd, rfl⟩)))⟩
  | @moveValue Ω₀ Ω₁ _ _ _ _ hlook _ _ _ hupd _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_shr ℓ) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr)
        (Or.inr (Or.inl ⟨_, _, _, _, _, hlook, hupd, rfl⟩)))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_lm ℓ) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inl ⟨_, _, _, _, _, hlook, hupd, rfl⟩)))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_bm ℓ) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inl ⟨_, _, _, _, _, hlook, hupd, rfl⟩))))⟩
  | @toAbs Ω₀ _ _ _ hlook hto _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_shr ℓ) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr)
        (Or.inr (Or.inr (Or.inl ⟨_, _, _, hlook, hto, rfl⟩))))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_lm ℓ) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inl ⟨_, _, _, hlook, hto, rfl⟩))))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_bm ℓ) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inl ⟨_, _, _, hlook, hto, rfl⟩)))))⟩
  | @mergeAbs Ω₀ _ _ _ hA₀ hA₁ _ hmerge _ _ _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_shr ℓ) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hA₀, hA₁, hmerge, rfl⟩)))))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_lm ℓ) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hA₀, hA₁, hmerge, rfl⟩)))))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_bm ℓ) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hA₀, hA₁, hmerge, rfl⟩))))))⟩
  | @clearAbs Ω₀ A _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_shr ℓ) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, rfl⟩)))))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_lm ℓ) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, rfl⟩)))))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_bm ℓ) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, rfl⟩))))))⟩
  | @freshMutLoan Ω₀ Ω₁ h v ℓ₀ τ u hlook hfreshLoan hupd _ _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases hshr with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hpos
          exact State.AnyValTree.of_lookup hlook hpos
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hm
          · exact hΩ
          · simp [Val.treeSum, fLoanShr] at hm
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hm
        · exact hΩ
        · simp [Val.treeSum, fLoanShr] at hm
    have hne : ℓ ≠ ℓ₀ := fun heq => hfreshLoan (heq ▸ State.containsLoan_of_containsLoanShr hshr_l)
    have hbeq : (ℓ == ℓ₀) = Bool.false := beq_false_of_ne hne
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hpos
          exact State.AnyValTree.of_lookup hlook hpos
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hm
          · exact hΩ
          · simp [Val.treeSum, fLoanMut, hbeq] at hm
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hm
        · exact hΩ
        · simp [Val.treeSum, fLoanMut, hbeq] at hm
    · rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp only [Val.treeSum, fBorMut, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
          exact State.AnyValTree.of_lookup hlook hpos
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hm
          · exact hΩ
          · simp [Val.treeSum, fBorMut] at hm
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hm
        · exact hΩ
        · simp [Val.treeSum, fBorMut] at hm
  | @freshSharedLoan Ω₀ Ω₁ h v ℓ₀ hlook hfreshLoan hupd _ _ =>
    intro ℓ hshr
    have hlm_imp : Ω₁.containsLoanMut ℓ → Ω₀.containsLoanMut ℓ := by
      intro h; rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases State.AnyValTree.of_update hupd h with hΩ | hv
      · exact hΩ
      · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hv
        exact State.AnyValTree.of_lookup hlook hv
    have hbm_imp : Ω₁.containsBorrowMut ℓ → Ω₀.containsBorrowMut ℓ := by
      intro h; rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
      rcases State.AnyValTree.of_update hupd h with hΩ | hv
      · exact hΩ
      · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hv
        exact State.AnyValTree.of_lookup hlook hv
    by_cases heq : ℓ = ℓ₀
    · subst heq
      exact ⟨fun h => hfreshLoan (State.containsLoan_of_containsLoanMut (hlm_imp h)),
        fun h => hfreshLoan (State.containsLoan_of_containsBorrowMut (hbm_imp h))⟩
    · have hbeq : (ℓ == ℓ₀) = Bool.false := beq_false_of_ne heq
      have hshr_l : Ω₀.containsLoanShr ℓ := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd hshr with hΩ | hv
        · exact hΩ
        · simp only [Val.treeSum, fLoanShr, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook hv
      exact ⟨fun h => (hno ℓ hshr_l).1 (hlm_imp h), fun h => (hno ℓ hshr_l).2 (hbm_imp h)⟩
  | @reborrowMutBorrow Ω₀ Ω₁ h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases hshr with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp [Val.treeSum, fLoanShr] at hpos
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hv
          · exact hΩ
          · simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hv
            exact State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]; exact hv)
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hv
        · exact hΩ
        · simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]; exact hv)
    have hne : ℓ ≠ ℓ₁ := fun heq => hfreshLoan (heq ▸ State.containsLoan_of_containsLoanShr hshr_l)
    have hbeq : (ℓ == ℓ₁) = Bool.false := beq_false_of_ne hne
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp [Val.treeSum, fLoanMut, hbeq] at hpos
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hv
          · exact hΩ
          · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hv
            exact State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanMut]; exact hv)
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hv
        · exact hΩ
        · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanMut]; exact hv)
    · rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
      rcases h with ⟨id', w, hid', hpos⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          simp only [Val.treeSum, fBorMut, Nat.add_zero] at hpos
          exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum, fBorMut]; omega)
        · rw [State.set_ne _ _ heq] at hid'
          rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ | hv
          · exact hΩ
          · simp only [Val.treeSum, fBorMut, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
            exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum, fBorMut]; omega)
      · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ | hv
        · exact hΩ
        · simp only [Val.treeSum, fBorMut, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum, fBorMut]; omega)
  | @freshSharedBorrow Ω₀ _ ℓ₀ _ u _ hfreshAnon =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := by
      rcases hshr with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'; simp [Val.containsLoanShr] at hc
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'; simp [Val.containsLoanMut] at hc
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'; simp [Val.containsBorrowMut] at hc
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
  | @reborrowSharedLoan Ω₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan _ hupd _ hrew _ _ _ _ hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro ℓ hshr
    have hpull_mut : ∀ f, (∀ σ τ, f (.sym σ τ) = 0) →
        (∀ ℓ', f (.borrowShr ℓ') = 0) → (∀ ℓ', f (.borrowRes ℓ') = 0) →
        (∀ ℓ', f (.loanShr ℓ' .unit) = 0) →
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }).AnyValTree f →
        Ω₀.AnyValTree f := by
      intro f hsym hbs hbr hls hany
      have h₂ : Ω₂.AnyValTree f ∨ 1 ≤ v_keep.treeSum f := by
        rcases hany with hE | ⟨B, hB, w, hw, hpos⟩
        · exact Or.inl (hrewSplits.anyValTree_imp hbs (Or.inl hE))
        · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hold | rfl
          · exact Or.inl (hrewSplits.anyValTree_imp hbs (Or.inr ⟨B, hold, w, hw, hpos⟩))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · simp [Val.treeSum, hbs] at hpos
            · simp only [Val.treeSum, hls, Nat.zero_add] at hpos; exact Or.inr hpos
      rcases h₂ with h₂' | hvk
      · rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp hbs hbr h₂') with hΩ | hvf
        · exact hΩ
        · simp only [Val.treeSum, hls, Nat.zero_add] at hvf
          exact State.AnyValTree.of_lookup hlook (by
            simp only [Val.treeSum, hls, Nat.zero_add]
            exact hpart.treeSum_pos_imp hsym (Or.inr hvf) (fun p _ => hls p.2))
      · exact State.AnyValTree.of_lookup hlook (by
          simp only [Val.treeSum, hls, Nat.zero_add]
          exact hpart.treeSum_pos_imp hsym (Or.inl hvk) (fun p _ => hls p.2))
    have hlm_imp : (Ω₃.pushAbs _).containsLoanMut ℓ → Ω₀.containsLoanMut ℓ := fun h =>
      (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpull_mut (fLoanMut ℓ) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))
    have hbm_imp : (Ω₃.pushAbs _).containsBorrowMut ℓ → Ω₀.containsBorrowMut ℓ := fun h =>
      (State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull_mut (fBorMut ℓ) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h))
    by_cases heq : ℓ = ℓ₁
    · subst heq
      exact ⟨fun h => hfreshLoan (State.containsLoan_of_containsLoanMut (hlm_imp h)),
        fun h => hfreshLoan (State.containsLoan_of_containsBorrowMut (hbm_imp h))⟩
    · by_cases hsp : ∃ p ∈ splits, ℓ = p.2
      · rcases hsp with ⟨p, hp, rfl⟩
        have hfresh_p := hfreshSplits p hp
        exact ⟨fun h => hfresh_p (State.containsLoan_of_containsLoanMut (hlm_imp h)),
          fun h => hfresh_p (State.containsLoan_of_containsBorrowMut (hbm_imp h))⟩
      · have hne_sp : ∀ p ∈ splits, ℓ ≠ p.2 := fun p hp heq => hsp ⟨p, hp, heq⟩
        have hbeq₁ : (ℓ == ℓ₁) = Bool.false := beq_false_of_ne heq
        have hsplit_zero : ∀ p ∈ splits, fLoanShr ℓ (.loanShr p.2 .unit) = 0 := by
          intro p hp
          simp [fLoanShr, beq_false_of_ne (hne_sp p hp)]
        have hshr_l : Ω₀.containsLoanShr ℓ := by
          rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
          rcases hshr with hE | ⟨B, hB, w, hw, hpos⟩
          · have h₂ := hrewSplits.anyValTree_imp (fun _ => rfl) (Or.inl hE)
            rcases State.AnyValTree.of_update hupd
                (hrew.anyValTree_imp (fun _ => rfl) (fun _ => rfl) h₂) with hΩ | hvf
            · exact hΩ
            · simp only [Val.treeSum, fLoanShr, hbeq₁, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hvf
              exact State.AnyValTree.of_lookup hlook (by
                have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf) hsplit_zero
                simp only [Val.treeSum]; omega)
          · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
            rcases hB with hold | rfl
            · have h₂ := hrewSplits.anyValTree_imp (fun _ => rfl) (Or.inr ⟨B, hold, w, hw, hpos⟩)
              rcases State.AnyValTree.of_update hupd
                  (hrew.anyValTree_imp (fun _ => rfl) (fun _ => rfl) h₂) with hΩ | hvf
              · exact hΩ
              · simp only [Val.treeSum, fLoanShr, hbeq₁, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hvf
                exact State.AnyValTree.of_lookup hlook (by
                  have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf) hsplit_zero
                  simp only [Val.treeSum]; omega)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · simp [Val.treeSum, fLoanShr] at hpos
              · simp only [Val.treeSum] at hpos
                rcases (show 1 ≤ fLoanShr ℓ (.loanShr ℓ₀ .unit) ∨ 1 ≤ v_keep.treeSum (fLoanShr ℓ) by omega) with h₀ | hvk
                · exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum]; omega)
                · exact State.AnyValTree.of_lookup hlook (by
                    have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inl hvk) hsplit_zero
                    simp only [Val.treeSum]; omega)
        exact ⟨fun h => (hno ℓ hshr_l).1 (hlm_imp h), fun h => (hno ℓ hshr_l).2 (hbm_imp h)⟩
  | @absEndSharedLoan Ω₀ Ω₁ h ℓ₀ v _ hlook _ hupd _ _ =>
    intro ℓ hshr
    have hp : ∀ f, Ω₁.AnyValTree f → Ω₀.AnyValTree f := by
      intro f hany
      rcases State.AnyValTree.of_update hupd hany with hΩ | hv
      · exact hΩ
      · exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum]; omega)
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @absEndDupSharedBorrow Ω₀ A ℓ₀ pre suf hA hvals _ _ =>
    intro ℓ hshr
    have hp : ∀ f, (∀ ℓ', f (.borrowShr ℓ') = 0) →
        (Ω₀.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)).AnyValTree f → Ω₀.AnyValTree f := by
      intro f hbs
      refine State.AnyValTree.of_updateAbsVals hA ?_
      intro u hu hpos
      rw [hvals]
      rcases List.mem_append.mp hu with hps | hs
      · rcases List.mem_append.mp hps with hp' | hb
        · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp'), hpos⟩
        · simp only [List.mem_singleton] at hb; subst hb; simp [Val.treeSum, hbs] at hpos
      · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ (fun _ => rfl) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ (fun _ => rfl) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ (fun _ => rfl) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @reborrowSharedBorrow Ω₀ Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions
      hlook hpart hfreshLoan _ hupd hrew _ _ _ hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro ℓ hshr
    have hpull_mut : ∀ f, (∀ σ τ, f (.sym σ τ) = 0) →
        (∀ ℓ', f (.borrowShr ℓ') = 0) → (∀ ℓ', f (.loanShr ℓ' .unit) = 0) →
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }).AnyValTree f →
        Ω₀.AnyValTree f := by
      intro f hsym hbs hls hany
      have h₂ : Ω₂.AnyValTree f ∨ 1 ≤ v_fresh.treeSum f := by
        rcases hany with hE | ⟨B, hB, w, hw, hpos⟩
        · exact Or.inl (hrewSplits.anyValTree_imp hbs (Or.inl hE))
        · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hold | rfl
          · exact Or.inl (hrewSplits.anyValTree_imp hbs (Or.inr ⟨B, hold, w, hw, hpos⟩))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl
            · simp [Val.treeSum, hbs] at hpos
            · simp only [Val.treeSum, hls, Nat.zero_add] at hpos; exact Or.inr hpos
      rcases h₂ with h₂' | hvf
      · rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp hbs h₂') with hΩ | hvk
        · exact hΩ
        · simp only [Val.treeSum, hls, Nat.zero_add] at hvk
          exact State.AnyValTree.of_lookup hlook (by
            simp only [Val.treeSum, hls, Nat.zero_add]
            exact hpart.treeSum_pos_imp hsym (Or.inl hvk) (fun p _ => hls p.2))
      · exact State.AnyValTree.of_lookup hlook (by
          simp only [Val.treeSum, hls, Nat.zero_add]
          exact hpart.treeSum_pos_imp hsym (Or.inr hvf) (fun p _ => hls p.2))
    have hlm_imp : (Ω_r.pushAbs _).containsLoanMut ℓ → Ω₀.containsLoanMut ℓ := fun h =>
      (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpull_mut (fLoanMut ℓ) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))
    have hbm_imp : (Ω_r.pushAbs _).containsBorrowMut ℓ → Ω₀.containsBorrowMut ℓ := fun h =>
      (State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull_mut (fBorMut ℓ) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
          ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h))
    by_cases heq : ℓ = ℓ₁
    · subst heq
      exact ⟨fun h => hfreshLoan (State.containsLoan_of_containsLoanMut (hlm_imp h)),
        fun h => hfreshLoan (State.containsLoan_of_containsBorrowMut (hbm_imp h))⟩
    · by_cases hsp : ∃ p ∈ splits, ℓ = p.2
      · rcases hsp with ⟨p, hp, rfl⟩
        have hfresh_p := hfreshSplits p hp
        exact ⟨fun h => hfresh_p (State.containsLoan_of_containsLoanMut (hlm_imp h)),
          fun h => hfresh_p (State.containsLoan_of_containsBorrowMut (hbm_imp h))⟩
      · have hne_sp : ∀ p ∈ splits, ℓ ≠ p.2 := fun p hp heq => hsp ⟨p, hp, heq⟩
        have hbeq₁ : (ℓ == ℓ₁) = Bool.false := beq_false_of_ne heq
        have hsplit_zero : ∀ p ∈ splits, fLoanShr ℓ (.loanShr p.2 .unit) = 0 := by
          intro p hp
          simp [fLoanShr, beq_false_of_ne (hne_sp p hp)]
        have hshr_l : Ω₀.containsLoanShr ℓ := by
          rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
          rcases hshr with hE | ⟨B, hB, w, hw, hpos⟩
          · have h₂ := hrewSplits.anyValTree_imp (fun _ => rfl) (Or.inl hE)
            rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp (fun _ => rfl) h₂) with hΩ | hvk
            · exact hΩ
            · simp only [Val.treeSum] at hvk
              rcases (show 1 ≤ fLoanShr ℓ (.loanShr ℓ₀ .unit) ∨ 1 ≤ v_keep.treeSum (fLoanShr ℓ) by omega) with h₀ | hvk'
              · exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum]; omega)
              · exact State.AnyValTree.of_lookup hlook (by
                  have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inl hvk') hsplit_zero
                  simp only [Val.treeSum]; omega)
          · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
            rcases hB with hold | rfl
            · have h₂ := hrewSplits.anyValTree_imp (fun _ => rfl) (Or.inr ⟨B, hold, w, hw, hpos⟩)
              rcases State.AnyValTree.of_update hupd
                  (hrew.anyValTree_imp (fun _ => rfl) h₂) with hΩ | hvk
              · exact hΩ
              · simp only [Val.treeSum] at hvk
                rcases (show 1 ≤ fLoanShr ℓ (.loanShr ℓ₀ .unit) ∨ 1 ≤ v_keep.treeSum (fLoanShr ℓ) by omega) with h₀ | hvk'
                · exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum]; omega)
                · exact State.AnyValTree.of_lookup hlook (by
                    have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inl hvk') hsplit_zero
                    simp only [Val.treeSum]; omega)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · simp [Val.treeSum, fLoanShr] at hpos
              · simp only [Val.treeSum, fLoanShr, hbeq₁, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
                exact State.AnyValTree.of_lookup hlook (by
                  have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hpos) hsplit_zero
                  simp only [Val.treeSum]; omega)
        exact ⟨fun h => (hno ℓ hshr_l).1 (hlm_imp h), fun h => (hno ℓ hshr_l).2 (hbm_imp h)⟩
  | @absClearValue Ω₀ A v pre suf hA _ hvals _ =>
    intro ℓ hshr
    have hp : ∀ f, (Ω₀.updateAbsVals A.absId (pre ++ suf)).AnyValTree f → Ω₀.AnyValTree f := fun _ =>
      State.AnyValTree.of_updateAbsVals hA fun u hu hpos => by
        rw [hvals]
        rcases List.mem_append.mp hu with hp' | hs
        · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp'), hpos⟩
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @absDeconstructPair Ω₀ A v₀ v₁ pre suf hA hvals _ _ _ =>
    intro ℓ hshr
    have hp : ∀ f, (Ω₀.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).AnyValTree f → Ω₀.AnyValTree f := fun _ =>
      State.AnyValTree.of_updateAbsVals hA fun u hu hpos => by
        rw [hvals]
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp' | hpair
          · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp'), hpos⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
            rcases hpair with rfl | rfl
            · exact ⟨.pair u v₁, List.mem_append_left _ (List.mem_append_right _ (by simp)), by simp only [Val.treeSum]; omega⟩
            · exact ⟨.pair v₀ u, List.mem_append_left _ (List.mem_append_right _ (by simp)), by simp only [Val.treeSum]; omega⟩
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @absDeconstructSum Ω₀ A w v τ pre suf hA hw hvals _ _ =>
    intro ℓ hshr
    have hp : ∀ f, (Ω₀.updateAbsVals A.absId (pre ++ [v] ++ suf)).AnyValTree f → Ω₀.AnyValTree f := fun _ =>
      State.AnyValTree.of_updateAbsVals hA fun u hu hpos => by
        rw [hvals]
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp' | hv'
          · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp'), hpos⟩
          · simp only [List.mem_singleton] at hv'; subst hv'
            refine ⟨w, List.mem_append_left _ (List.mem_append_right _ (by simp)), ?_⟩
            rcases hw with rfl | rfl <;> simpa [Val.treeSum] using hpos
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @anonValue Ω₀ u v _ hclear =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := by
      rcases hshr with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          rw [Val.containsLoanShr_false_of_isAnonClearable hclear ℓ] at hc; cases hc
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          have h0 := Val.containsLoan_false_of_isAnonClearable hclear ℓ
          rw [Val.containsLoan_of_containsLoanMut hc] at h0; cases h0
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          have h0 := Val.containsLoan_false_of_isAnonClearable hclear ℓ
          rw [Val.containsLoan_of_containsBorrowMut hc] at h0; cases h0
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
  | @absPerm Ω₀ A vals' hA hperm _ =>
    intro ℓ hshr
    have hp : ∀ f, (Ω₀.updateAbsVals A.absId vals').AnyValTree f → Ω₀.AnyValTree f := fun _ =>
      State.AnyValTree.of_updateAbsVals hA fun u hu hpos => ⟨u, hperm.symm.subset hu, hpos⟩
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @substLoan Ω₀ ℓ_new ℓ_old hfresh _ =>
    intro ℓ hshr
    rcases State.substLoan_containsLoanShr_imp hshr with ⟨rfl, hshr_old⟩ | ⟨hne, hshr_l⟩
    · obtain ⟨hlm_old, hbm_old⟩ := hno ℓ_old hshr_old
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases State.substLoan_containsLoanMut_imp h with ⟨_, hm⟩ | ⟨_, hm⟩
        · exact hlm_old hm
        · exact hfresh (State.containsLoan_of_containsLoanMut hm)
      · rcases State.substLoan_containsBorrowMut_imp h with ⟨_, hm⟩ | ⟨_, hm⟩
        · exact hbm_old hm
        · exact hfresh (State.containsLoan_of_containsBorrowMut hm)
    · obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
      have hne_new : ℓ ≠ ℓ_new := fun heq => hfresh (heq ▸ State.containsLoan_of_containsLoanShr hshr_l)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases State.substLoan_containsLoanMut_imp h with ⟨heq, _⟩ | ⟨_, hm⟩
        · exact hne_new heq
        · exact hlm hm
      · rcases State.substLoan_containsBorrowMut_imp h with ⟨heq, _⟩ | ⟨_, hm⟩
        · exact hne_new heq
        · exact hbm hm

/-- `StateRel` preserves `State.UniqueSym` across all 22 constructors. -/
theorem StateRel.preserves_uniqueSym {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (huniqSym : Ω_l.UniqueSym) : Ω_r.UniqueSym := by
  induction hrel with
  | refl _ => exact huniqSym
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ huniqSym)
  | @toSymbolic Ω_l Ω_r h v σ τ hlook _ hfresh hupd _ _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    have hamo := (atMostOneSym_iff).mp (huniqSym σ')
    have hadd := valStepAdditive_countSym σ'
    by_cases hEq : σ' = σ
    · subst hEq
      exact AtMostOneOf.of_zero_update hadd (isZeroOf_countSym_of_freshSym hfresh)
        hlook hupd huniq (by simp [Val.countSym])
    · have hzero : (Val.sym σ τ).countSym σ' = 0 := by simp [Val.countSym, hEq]
      exact hamo.of_update_le hadd hlook hupd huniq (by omega)
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_move_to_set (valStepAdditive_countSym σ')
      hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl hfresh (Nat.le_refl _)
  | toAbs hlook htoAbs _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_erase_pushAbsList hlook
      (toAbs_absSumCnt_le (valStepAdditive_countSym σ') (fun _ _ => Nat.le_refl _) htoAbs (fun _ _ => Nat.zero_le _))
  | mergeAbs hA₀ hA₁ hne hmerge _ _ _ _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact atMostOneOf_mergeAbs ((atMostOneSym_iff).mp (huniqSym σ')) hA₀ hA₁ hne hmerge
  | @clearAbs Ω_l A _ _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    have hle := absSumCnt_removeAbs_le (Val.countSym σ') Ω_l.abs A.absId
    exact ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
  | freshMutLoan hlook _ hupd hfreshAnon _ _ hnotInAbs =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_move_to_set (valStepAdditive_countSym σ')
      hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl hfreshAnon (Nat.le_refl _)
  | freshSharedLoan hlook _ hupd _ huniq _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le (valStepAdditive_countSym σ')
      hlook hupd huniq (Nat.le_refl _)
  | reborrowMutBorrow hlook _ hupd hfreshAnon _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    have h₁ := ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le (valStepAdditive_countSym σ')
      hlook hupd huniq (Nat.le_refl _)
    exact h₁.of_set_zero hfreshAnon rfl
  | freshSharedBorrow _ hfreshAnon =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_set_zero hfreshAnon rfl
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hlook hpart _ _ hupd _ hrew _ _ _ huniq _ _ _ hrewSplits =>
    intro σ'
    rw [atMostOneSym_iff]
    have hadd := valStepAdditive_countSym σ'
    obtain ⟨hk, hf_le, hf_fr⟩ := sharedReborrowVal_countSym hpart σ'
    by_cases hpos : 1 ≤ v_fresh.countSym σ'
    · have hz := isZeroOf_countSym_of_freshSym (hf_fr hpos)
      have hv_z : v_keep.countSym σ' = 0 := by
        rw [hk]
        obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
        cases hin : h_loan.insideAbs with
        | false =>
          obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hfalse hin
          have := hz.1 id v₀ hv₀; simp [Val.countSym] at hle; omega
        | true =>
          obtain ⟨_, hle, _⟩ := htrue hin
          have := hz.2; simp [Val.countSym] at hle; omega
      have h₁ := AtMostOneOf.of_zero_update hadd hz hlook hupd huniq (by simpa [Val.countSym] using hf_le)
      have h₂ := rewriteBorrowShrRes_preserves_atMostOneOf hadd hrew h₁
      have h₃ := rewriteBorrowShrList_preserves_atMostOneOf hadd hrewSplits h₂
      exact h₃.of_pushAbs_zero (by simp [listSumCnt, Val.countSym, hv_z])
    · have hvf_z : v_fresh.countSym σ' = 0 := by omega
      have hamo₀ := (atMostOneSym_iff).mp (huniqSym σ')
      cases hcv : (Val.loanShr ℓ₀ v).countSym σ' with
      | zero =>
        have h₁ := hamo₀.of_update_le hadd hlook hupd huniq (by simp [Val.countSym, hvf_z])
        have h₂ := rewriteBorrowShrRes_preserves_atMostOneOf hadd hrew h₁
        have h₃ := rewriteBorrowShrList_preserves_atMostOneOf hadd hrewSplits h₂
        simp only [Val.countSym] at hcv
        exact h₃.of_pushAbs_zero (by simp [listSumCnt, Val.countSym, hk, hcv])
      | succ n =>
        obtain ⟨hu1, hz₁⟩ := hamo₀.zero_of_update_pos hadd hlook hupd huniq (by omega)
          (by simp [Val.countSym, hvf_z])
        have hz₂ := rewriteBorrowShrRes_preserves_isZeroOf hadd hrew hz₁
        have hz₃ := rewriteBorrowShrList_preserves_isZeroOf hadd hrewSplits hz₂
        simp only [Val.countSym] at hu1
        exact AtMostOneOf.of_zero_pushAbs hz₃ (by simp [listSumCnt, Val.countSym, hk, hu1])
  | absEndSharedLoan _ hlook _ hupd _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le (valStepAdditive_countSym σ')
      hlook hupd huniq (Nat.le_refl _)
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ')
      (pre ++ [.borrowShr ℓ] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countSym σ') A.vals =
        listSumCnt (Val.countSym σ') pre + listSumCnt (Val.countSym σ') suf := by
      simp [hvals, listSumCnt, Val.countSym]
    have hnew_sum : listSumCnt (Val.countSym σ') (pre ++ [.borrowShr ℓ] ++ suf) =
        listSumCnt (Val.countSym σ') pre + listSumCnt (Val.countSym σ') suf := by
      simp [listSumCnt, Val.countSym]
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)).abs ≤
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hloan hpart _ _ hupd hrew _ _ huniq _ _ _ hrewSplits =>
    intro σ'
    rw [atMostOneSym_iff]
    have hadd := valStepAdditive_countSym σ'
    obtain ⟨hk, hf_le, hf_fr⟩ := sharedReborrowVal_countSym hpart σ'
    by_cases hpos : 1 ≤ v_fresh.countSym σ'
    · have hz := isZeroOf_countSym_of_freshSym (hf_fr hpos)
      have hv_z : v_keep.countSym σ' = 0 := by
        rw [hk]
        obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hloan hupd huniq
        cases hin : h_loan.insideAbs with
        | false =>
          obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hfalse hin
          have := hz.1 id v₀ hv₀; simp [Val.countSym] at hle; omega
        | true =>
          obtain ⟨_, hle, _⟩ := htrue hin
          have := hz.2; simp [Val.countSym] at hle; omega
      have hz₁ := hz.of_update_zero hadd hloan hupd huniq (by simp [Val.countSym, hv_z])
      have hz₂ := rewriteBorrowShr_preserves_isZeroOf hadd hrew hz₁
      have hz₃ := rewriteBorrowShrList_preserves_isZeroOf hadd hrewSplits hz₂
      exact AtMostOneOf.of_zero_pushAbs hz₃ (by simpa [listSumCnt, Val.countSym] using hf_le)
    · have hvf_z : v_fresh.countSym σ' = 0 := by omega
      have h₁ := ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le hadd hloan hupd huniq
        (by simp [Val.countSym, hk])
      have h₂ := rewriteBorrowShr_preserves_atMostOneOf hadd hrew h₁
      have h₃ := rewriteBorrowShrList_preserves_atMostOneOf hadd hrewSplits h₂
      exact h₃.of_pushAbs_zero (by simp [listSumCnt, Val.countSym, hvf_z])
  | @absClearValue Ω_l A v pre suf hA _ hvals huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ') (pre ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countSym σ') A.vals =
        listSumCnt (Val.countSym σ') pre + v.countSym σ' + listSumCnt (Val.countSym σ') suf := by
      simp [hvals, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countSym σ') (pre ++ suf) =
        listSumCnt (Val.countSym σ') pre + listSumCnt (Val.countSym σ') suf :=
      listSumCnt_append _ _ _
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs ≤
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals _ _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ') (pre ++ [v₀, v₁] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countSym σ') A.vals =
        listSumCnt (Val.countSym σ') pre + (v₀.countSym σ' + v₁.countSym σ') + listSumCnt (Val.countSym σ') suf := by
      rw [hvals, listSumCnt_append, listSumCnt_append, listSumCnt_cons]; simp [listSumCnt, Val.countSym]
    have hnew_sum : listSumCnt (Val.countSym σ') (pre ++ [v₀, v₁] ++ suf) =
        listSumCnt (Val.countSym σ') pre + (v₀.countSym σ' + v₁.countSym σ') + listSumCnt (Val.countSym σ') suf := by
      rw [listSumCnt_append, listSumCnt_append, listSumCnt_cons, listSumCnt_cons]; simp [listSumCnt]
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).abs ≤
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ') (pre ++ [v] ++ suf) hA huniq
    have hw_eq : w.countSym σ' = v.countSym σ' := by rcases hw with rfl | rfl <;> rfl
    have hA_sum : listSumCnt (Val.countSym σ') A.vals =
        listSumCnt (Val.countSym σ') pre + v.countSym σ' + listSumCnt (Val.countSym σ') suf := by
      simp [hvals, hw_eq, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countSym σ') (pre ++ [v] ++ suf) =
        listSumCnt (Val.countSym σ') pre + v.countSym σ' + listSumCnt (Val.countSym σ') suf := by
      simp [listSumCnt, Nat.add_assoc]
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).abs ≤
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @anonValue Ω_l u v hfreshAnon hclear =>
    intro σ'
    rw [atMostOneSym_iff]
    have hz : v.countSym σ' = 0 := by
      have hf := Val.containsSym_false_of_isAnonClearable hclear σ'
      cases hc : v.countSym σ' with
      | zero => rfl
      | succ n =>
        have ht := (Val.containsSym_iff_countSym_pos (v := v) (σ := σ')).mpr (by omega)
        rw [hf] at ht; cases ht
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_set_zero hfreshAnon hz
  | @absPerm Ω_l A vals' hA hperm huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ') vals' hA huniq
    have hp : listSumCnt (Val.countSym σ') vals' = listSumCnt (Val.countSym σ') A.vals :=
      (list_perm_sum_eq (hperm.map (Val.countSym σ'))).symm
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId vals').abs =
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @substLoan Ω_l ℓ_new ℓ_old _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    have habs_eq : absSumCnt (Val.countSym σ') (Ω_l.substLoan ℓ_new ℓ_old).abs =
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.substLoan, absSumCnt, List.map_map]
      congr 1; apply List.map_congr_left
      intro A _
      simp only [RegionAbs.substLoan, listSumCnt, List.map_map, Function.comp_def]
      congr 1; apply List.map_congr_left
      intro u _; exact val_countSym_substLoan ℓ_new ℓ_old u σ'
    refine ⟨?_, ?_, by omega, ?_⟩
    · intro id v hg
      rw [State.substLoan_apply] at hg
      obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.mp hg
      rw [val_countSym_substLoan]; exact hcnt id v₀ hv₀
    · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
      rw [State.substLoan_apply] at h₁ h₂
      obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      rw [val_countSym_substLoan] at hp₁ ⊢
      exact hpair id₁ id₂ u₁ u₂ hne hu₁ hu₂ hp₁
    · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
      rw [State.substLoan_apply] at hg
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
      rw [val_countSym_substLoan] at hp
      exact hcross ⟨⟨id, u, hu, hp⟩, by omega⟩

/-- `StateRel` preserves `State.UniqueLoanMut` across all 22 constructors. -/
theorem StateRel.preserves_uniqueLoanMut {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (huniqMut : Ω_l.UniqueLoanMut) : Ω_r.UniqueLoanMut := by
  induction hrel with
  | refl _ => exact huniqMut
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ huniqMut)
  | toSymbolic hlook _ _ hupd _ _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (Nat.zero_le _)
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_move_to_set (valStepAdditive_countLoanMut ℓ')
      hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl hfresh (Nat.le_refl _)
  | toAbs hlook htoAbs _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_erase_pushAbsList hlook
      (toAbs_absSumCnt_le (valStepAdditive_countLoanMut ℓ') (fun _ _ => Nat.le_refl _) htoAbs (fun _ _ => Nat.zero_le _))
  | mergeAbs hA₀ hA₁ hne hmerge _ _ _ _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact atMostOneOf_mergeAbs ((atMostOneLoanMut_iff).mp (huniqMut ℓ')) hA₀ hA₁ hne hmerge
  | @clearAbs Ω_l A _ _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    have hle := absSumCnt_removeAbs_le (Val.countLoanMut ℓ') Ω_l.abs A.absId
    exact ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u hlook hfreshLoan hupd hfreshAnon _ _ hnotInAbs =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hadd := valStepAdditive_countLoanMut ℓ'
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_l) hnotInAbs
    by_cases hEq : ℓ' = ℓ
    · subst hEq
      have hz := isZeroOf_countLoanMut_of_freshLoan hfreshLoan
      have hv_z : v.countLoanMut ℓ' = 0 := by
        obtain ⟨hfalse, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
        obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hfalse hnotInAbs
        have := hz.1 id v₀ hv₀; omega
      have h₁ := AtMostOneOf.of_zero_update hadd hz hlook hupd huniq (by simp [Val.countLoanMut])
      exact h₁.of_set_zero hfreshAnon (by simp [Val.countLoanMut, hv_z])
    · have hzero : (Val.loanMut ℓ τ).countLoanMut ℓ' = 0 := by simp [Val.countLoanMut, hEq]
      exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_move_to_set hadd
        hlook hupd huniq hzero hfreshAnon (by simp [Val.countLoanMut])
  | freshSharedLoan hlook _ hupd _ huniq _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (Nat.le_refl _)
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hadd := valStepAdditive_countLoanMut ℓ'
    by_cases hEq : ℓ' = ℓ₁
    · subst hEq
      have hz := isZeroOf_countLoanMut_of_freshLoan hfreshLoan
      have hv_z : v.countLoanMut ℓ' = 0 := by
        obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
        cases hin : h.insideAbs with
        | false =>
          obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hfalse hin
          have := hz.1 id v₀ hv₀; simp [Val.countLoanMut] at hle; omega
        | true =>
          obtain ⟨_, hle, _⟩ := htrue hin
          have := hz.2; simp [Val.countLoanMut] at hle; omega
      have hz₁ := hz.of_update_zero hadd hlook hupd huniq (by simp [Val.countLoanMut, hv_z])
      exact AtMostOneOf.of_zero_set hz₁ (.unnamed u) (by simp [Val.countLoanMut])
    · have h₁ := ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le hadd hlook hupd huniq
        (Nat.le_refl _)
      exact h₁.of_set_zero hfreshAnon (by simp [Val.countLoanMut, hEq])
  | freshSharedBorrow _ hfreshAnon =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_set_zero hfreshAnon rfl
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ huniq _ _ _ hrewSplits =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hadd := valStepAdditive_countLoanMut ℓ'
    obtain ⟨hv, hvk, hvf⟩ := sharedReborrowVal_countLoanMut_zero hpart ℓ'
    have h₁ := ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le hadd hlook hupd huniq
      (by simp [Val.countLoanMut, hv, hvf])
    have h₂ := rewriteBorrowShrRes_preserves_atMostOneOf hadd hrew h₁
    have h₃ := rewriteBorrowShrList_preserves_atMostOneOf hadd hrewSplits h₂
    exact h₃.of_pushAbs_zero (by simp [listSumCnt, Val.countLoanMut, hvk])
  | absEndSharedLoan _ hlook _ hupd _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (Nat.le_refl _)
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ')
      (pre ++ [.borrowShr ℓ] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countLoanMut ℓ') A.vals =
        listSumCnt (Val.countLoanMut ℓ') pre + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [hvals, listSumCnt, Val.countLoanMut]
    have hnew_sum : listSumCnt (Val.countLoanMut ℓ') (pre ++ [.borrowShr ℓ] ++ suf) =
        listSumCnt (Val.countLoanMut ℓ') pre + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [listSumCnt, Val.countLoanMut]
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)).abs ≤
        absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | reborrowSharedBorrow hloan hpart _ _ hupd hrew _ _ huniq _ _ _ hrewSplits =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hadd := valStepAdditive_countLoanMut ℓ'
    obtain ⟨hv, hvk, hvf⟩ := sharedReborrowVal_countLoanMut_zero hpart ℓ'
    have h₁ := ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le hadd hloan hupd huniq
      (by simp [Val.countLoanMut, hv, hvk])
    have h₂ := rewriteBorrowShr_preserves_atMostOneOf hadd hrew h₁
    have h₃ := rewriteBorrowShrList_preserves_atMostOneOf hadd hrewSplits h₂
    exact h₃.of_pushAbs_zero (by simp [listSumCnt, Val.countLoanMut, hvf])
  | @absClearValue Ω_l A v pre suf hA _ hvals huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ') (pre ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countLoanMut ℓ') A.vals =
        listSumCnt (Val.countLoanMut ℓ') pre + v.countLoanMut ℓ' + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [hvals, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countLoanMut ℓ') (pre ++ suf) =
        listSumCnt (Val.countLoanMut ℓ') pre + listSumCnt (Val.countLoanMut ℓ') suf :=
      listSumCnt_append _ _ _
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs ≤
        absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals _ _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ') (pre ++ [v₀, v₁] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countLoanMut ℓ') A.vals =
        listSumCnt (Val.countLoanMut ℓ') pre + (v₀.countLoanMut ℓ' + v₁.countLoanMut ℓ') + listSumCnt (Val.countLoanMut ℓ') suf := by
      rw [hvals, listSumCnt_append, listSumCnt_append, listSumCnt_cons]; simp [listSumCnt, Val.countLoanMut]
    have hnew_sum : listSumCnt (Val.countLoanMut ℓ') (pre ++ [v₀, v₁] ++ suf) =
        listSumCnt (Val.countLoanMut ℓ') pre + (v₀.countLoanMut ℓ' + v₁.countLoanMut ℓ') + listSumCnt (Val.countLoanMut ℓ') suf := by
      rw [listSumCnt_append, listSumCnt_append, listSumCnt_cons, listSumCnt_cons]; simp [listSumCnt]
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).abs ≤
        absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ') (pre ++ [v] ++ suf) hA huniq
    have hw_eq : w.countLoanMut ℓ' = v.countLoanMut ℓ' := by rcases hw with rfl | rfl <;> rfl
    have hA_sum : listSumCnt (Val.countLoanMut ℓ') A.vals =
        listSumCnt (Val.countLoanMut ℓ') pre + v.countLoanMut ℓ' + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [hvals, hw_eq, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countLoanMut ℓ') (pre ++ [v] ++ suf) =
        listSumCnt (Val.countLoanMut ℓ') pre + v.countLoanMut ℓ' + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [listSumCnt, Nat.add_assoc]
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).abs ≤
        absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @anonValue Ω_l u v hfreshAnon hclear =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hz : v.countLoanMut ℓ' = 0 := by
      have hf := Val.containsLoan_false_of_isAnonClearable hclear ℓ'
      cases hc : v.countLoanMut ℓ' with
      | zero => rfl
      | succ n =>
        have ht := Val.containsLoan_of_containsLoanMut
          ((Val.containsLoanMut_iff_countLoanMut_pos (v := v) (ℓ := ℓ')).mpr (by omega))
        rw [hf] at ht; cases ht
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_set_zero hfreshAnon hz
  | @absPerm Ω_l A vals' hA hperm huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ') vals' hA huniq
    have hp : listSumCnt (Val.countLoanMut ℓ') vals' = listSumCnt (Val.countLoanMut ℓ') A.vals :=
      (list_perm_sum_eq (hperm.map (Val.countLoanMut ℓ'))).symm
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId vals').abs =
        absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @substLoan Ω_l ℓ_new ℓ_old hfresh _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    by_cases hEq_new : ℓ' = ℓ_new
    · subst hEq_new
      have hz_new := isZeroOf_countLoanMut_of_freshLoan hfresh
      rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ_old) with ⟨hcnt, hpair, habs, hcross⟩
      have hvals_le : ∀ vs : List Val,
          listSumCnt (Val.countLoanMut ℓ') (vs.map (Val.substLoan ℓ' ℓ_old)) ≤
            listSumCnt (Val.countLoanMut ℓ_old) vs + listSumCnt (Val.countLoanMut ℓ') vs := by
        intro vs
        induction vs with
        | nil => simp [listSumCnt]
        | cons w ws ihw =>
          simp only [List.map_cons, listSumCnt_cons]
          rw [val_countLoanMut_substLoan]
          simp only [beq_self_eq_true, ite_true]
          split <;> omega
      have habs_eq : ∀ Xs : List RegionAbs,
          absSumCnt (Val.countLoanMut ℓ') (Xs.map (RegionAbs.substLoan ℓ' ℓ_old)) ≤
            absSumCnt (Val.countLoanMut ℓ_old) Xs + absSumCnt (Val.countLoanMut ℓ') Xs := by
        intro Xs
        induction Xs with
        | nil => simp [absSumCnt]
        | cons A As ih =>
          have hA : listSumCnt (Val.countLoanMut ℓ') (A.substLoan ℓ' ℓ_old).vals ≤
              listSumCnt (Val.countLoanMut ℓ_old) A.vals + listSumCnt (Val.countLoanMut ℓ') A.vals :=
            hvals_le A.vals
          simp only [List.map_cons, absSumCnt_cons]
          omega
      have habs_le : absSumCnt (Val.countLoanMut ℓ') (Ω_l.substLoan ℓ' ℓ_old).abs ≤
          absSumCnt (Val.countLoanMut ℓ_old) Ω_l.abs + absSumCnt (Val.countLoanMut ℓ') Ω_l.abs :=
        habs_eq Ω_l.abs
      have hz_abs := hz_new.2
      refine ⟨?_, ?_, by omega, ?_⟩
      · intro id v hg
        rw [State.substLoan_apply] at hg
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
        have huz := hz_new.1 id u hu
        have hule := hcnt id u hu
        rw [val_countLoanMut_substLoan]; simp only [beq_self_eq_true, ite_true]; split <;> omega
      · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
        rw [State.substLoan_apply] at h₁ h₂
        obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
        have hz₁ := hz_new.1 id₁ u₁ hu₁
        have hz₂ := hz_new.1 id₂ u₂ hu₂
        rw [val_countLoanMut_substLoan] at hp₁ ⊢
        simp only [beq_self_eq_true, ite_true] at hp₁ ⊢
        by_cases he : ℓ_old = ℓ'
        · subst he; simp only [beq_self_eq_true, ite_true] at hp₁ ⊢; omega
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false] at hp₁ ⊢
          have hp_old := hpair id₁ id₂ u₁ u₂ hne hu₁ hu₂ (by omega)
          omega
      · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
        rw [State.substLoan_apply] at hg
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
        have huz := hz_new.1 id u hu
        rw [val_countLoanMut_substLoan] at hp
        simp only [beq_self_eq_true, ite_true] at hp
        by_cases he : ℓ_old = ℓ'
        · subst he; simp only [beq_self_eq_true, ite_true] at hp; omega
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false] at hp
          exact hcross ⟨⟨id, u, hu, by omega⟩, by omega⟩
    · by_cases hEq_old : ℓ' = ℓ_old
      · subst hEq_old
        apply AtMostOneOf.of_zero
        refine ⟨?_, ?_⟩
        · intro id v hg
          rw [State.substLoan_apply] at hg
          obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hg
          rw [val_countLoanMut_substLoan]
          simp [beq_false_of_ne hEq_new]
        · simp only [State.substLoan, absSumCnt]
          rw [list_sum_eq_zero_iff]
          intro x hx
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
          obtain ⟨A, _, rfl⟩ := List.mem_map.mp hB
          simp only [RegionAbs.substLoan, listSumCnt]
          rw [list_sum_eq_zero_iff]
          intro y hy
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
          rw [val_countLoanMut_substLoan]
          simp [beq_false_of_ne hEq_new]
      · rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
        have hval_eq : ∀ u : Val, (u.substLoan ℓ_new ℓ_old).countLoanMut ℓ' = u.countLoanMut ℓ' := by
          intro u; rw [val_countLoanMut_substLoan]
          simp [beq_false_of_ne hEq_new, beq_false_of_ne hEq_old]
        have habs_eq : absSumCnt (Val.countLoanMut ℓ') (Ω_l.substLoan ℓ_new ℓ_old).abs =
            absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
          simp only [State.substLoan, absSumCnt, List.map_map]
          congr 1; apply List.map_congr_left
          intro A _
          simp only [RegionAbs.substLoan, listSumCnt, List.map_map, Function.comp_def]
          congr 1; apply List.map_congr_left
          intro u _; exact hval_eq u
        refine ⟨?_, ?_, by omega, ?_⟩
        · intro id v hg
          rw [State.substLoan_apply] at hg
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
          rw [hval_eq]; exact hcnt id u hu
        · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
          rw [State.substLoan_apply] at h₁ h₂
          obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
          obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
          rw [hval_eq] at hp₁ ⊢
          exact hpair id₁ id₂ u₁ u₂ hne hu₁ hu₂ hp₁
        · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
          rw [State.substLoan_apply] at hg
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
          rw [hval_eq] at hp
          exact hcross ⟨⟨id, u, hu, hp⟩, by omega⟩

/-- `StateRel` preserves `State.UniqueBorrowMut` across all 22 constructors. -/
theorem StateRel.preserves_uniqueBorrowMut {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (huniqBorrow : Ω_l.UniqueBorrowMut) : Ω_r.UniqueBorrowMut := by
  induction hrel with
  | refl _ => exact huniqBorrow
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ huniqBorrow)
  | toSymbolic hlook _ _ hupd _ _ huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_update_le (valStepAdditive_countBorrowMut ℓ')
      hlook hupd huniq (Nat.zero_le _)
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_move_to_set (valStepAdditive_countBorrowMut ℓ')
      hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl hfresh (Nat.le_refl _)
  | toAbs hlook htoAbs _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_erase_pushAbsList hlook
      (toAbs_absSumCnt_le (valStepAdditive_countBorrowMut ℓ') (fun _ _ => Nat.le_refl _) htoAbs (fun _ _ => Nat.zero_le _))
  | mergeAbs hA₀ hA₁ hne hmerge _ _ _ _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact atMostOneOf_mergeAbs ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')) hA₀ hA₁ hne hmerge
  | @clearAbs Ω_l A _ _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    have hle := absSumCnt_removeAbs_le (Val.countBorrowMut ℓ') Ω_l.abs A.absId
    exact ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u hlook hfreshLoan hupd hfreshAnon _ _ hnotInAbs =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    have hadd := valStepAdditive_countBorrowMut ℓ'
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_l) hnotInAbs
    by_cases hEq : ℓ' = ℓ
    · subst hEq
      have hz := isZeroOf_countBorrowMut_of_freshLoan hfreshLoan
      have hv_z : v.countBorrowMut ℓ' = 0 := by
        obtain ⟨hfalse, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
        obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hfalse hnotInAbs
        have := hz.1 id v₀ hv₀; omega
      have hz₁ := hz.of_update_zero hadd hlook hupd huniq rfl
      exact AtMostOneOf.of_zero_set hz₁ (.unnamed u) (by simp [Val.countBorrowMut, hv_z])
    · have hzero : (Val.loanMut ℓ τ).countBorrowMut ℓ' = 0 := rfl
      exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_move_to_set hadd
        hlook hupd huniq hzero hfreshAnon (by simp [Val.countBorrowMut, beq_false_of_ne hEq])
  | freshSharedLoan hlook _ hupd _ huniq _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_update_le (valStepAdditive_countBorrowMut ℓ')
      hlook hupd huniq (Nat.le_refl _)
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon _ huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    have hadd := valStepAdditive_countBorrowMut ℓ'
    by_cases hEq : ℓ' = ℓ₁
    · subst hEq
      have hz := isZeroOf_countBorrowMut_of_freshLoan hfreshLoan
      have hbm_z : (Val.borrowMut ℓ₀ v).countBorrowMut ℓ' = 0 := by
        obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
        cases hin : h.insideAbs with
        | false =>
          obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hfalse hin
          have := hz.1 id v₀ hv₀; omega
        | true =>
          obtain ⟨_, hle, _⟩ := htrue hin
          have := hz.2; omega
      simp only [Val.countBorrowMut] at hbm_z
      have h₁ := AtMostOneOf.of_zero_update hadd hz hlook hupd huniq
        (by simp only [Val.countBorrowMut, beq_self_eq_true, ite_true]; omega)
      exact h₁.of_set_zero hfreshAnon (by simp only [Val.countBorrowMut]; omega)
    · by_cases hEq₀ : ℓ' = ℓ₀
      · subst hEq₀
        have hamo₀ := (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')
        have hu_le : (Val.borrowMut ℓ' v).countBorrowMut ℓ' ≤ 1 := by
          obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
          cases hin : h.insideAbs with
          | false =>
            obtain ⟨id, v₀, _, hv₀, _, hle, _⟩ := hfalse hin
            have := hamo₀.1 id v₀ hv₀; omega
          | true =>
            obtain ⟨_, hle, _⟩ := htrue hin
            have := hamo₀.2.2.1; omega
        simp only [Val.countBorrowMut, beq_self_eq_true, ite_true] at hu_le
        have hw_z : (Val.borrowMut ℓ₁ v).countBorrowMut ℓ' = 0 := by
          simp [Val.countBorrowMut, hEq]; omega
        obtain ⟨_, hz₁⟩ := hamo₀.zero_of_update_pos hadd hlook hupd huniq (by simp [Val.countBorrowMut]) hw_z
        exact AtMostOneOf.of_zero_set hz₁ (.unnamed u) (by simp [Val.countBorrowMut])
      · have h₁ := ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_update_le hadd hlook hupd huniq
          (by simp [Val.countBorrowMut, hEq, hEq₀])
        exact h₁.of_set_zero hfreshAnon (by simp [Val.countBorrowMut, hEq₀])
  | freshSharedBorrow _ hfreshAnon =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_set_zero hfreshAnon rfl
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ huniq _ _ _ hrewSplits =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    have hadd := valStepAdditive_countBorrowMut ℓ'
    obtain ⟨hv, hvk, hvf⟩ := sharedReborrowVal_countBorrowMut_zero hpart ℓ'
    have h₁ := ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_update_le hadd hlook hupd huniq
      (by simp [Val.countBorrowMut, hv, hvf])
    have h₂ := rewriteBorrowShrRes_preserves_atMostOneOf hadd hrew h₁
    have h₃ := rewriteBorrowShrList_preserves_atMostOneOf hadd hrewSplits h₂
    exact h₃.of_pushAbs_zero (by simp [listSumCnt, Val.countBorrowMut, hvk])
  | absEndSharedLoan _ hlook _ hupd _ huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_update_le (valStepAdditive_countBorrowMut ℓ')
      hlook hupd huniq (Nat.le_refl _)
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals _ huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countBorrowMut ℓ')
      (pre ++ [.borrowShr ℓ] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countBorrowMut ℓ') A.vals =
        listSumCnt (Val.countBorrowMut ℓ') pre + listSumCnt (Val.countBorrowMut ℓ') suf := by
      simp [hvals, listSumCnt, Val.countBorrowMut]
    have hnew_sum : listSumCnt (Val.countBorrowMut ℓ') (pre ++ [.borrowShr ℓ] ++ suf) =
        listSumCnt (Val.countBorrowMut ℓ') pre + listSumCnt (Val.countBorrowMut ℓ') suf := by
      simp [listSumCnt, Val.countBorrowMut]
    have hle : absSumCnt (Val.countBorrowMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)).abs ≤
        absSumCnt (Val.countBorrowMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | reborrowSharedBorrow hloan hpart _ _ hupd hrew _ _ huniq _ _ _ hrewSplits =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    have hadd := valStepAdditive_countBorrowMut ℓ'
    obtain ⟨hv, hvk, hvf⟩ := sharedReborrowVal_countBorrowMut_zero hpart ℓ'
    have h₁ := ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_update_le hadd hloan hupd huniq
      (by simp [Val.countBorrowMut, hv, hvk])
    have h₂ := rewriteBorrowShr_preserves_atMostOneOf hadd hrew h₁
    have h₃ := rewriteBorrowShrList_preserves_atMostOneOf hadd hrewSplits h₂
    exact h₃.of_pushAbs_zero (by simp [listSumCnt, Val.countBorrowMut, hvf])
  | @absClearValue Ω_l A v pre suf hA _ hvals huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countBorrowMut ℓ') (pre ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countBorrowMut ℓ') A.vals =
        listSumCnt (Val.countBorrowMut ℓ') pre + v.countBorrowMut ℓ' + listSumCnt (Val.countBorrowMut ℓ') suf := by
      simp [hvals, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countBorrowMut ℓ') (pre ++ suf) =
        listSumCnt (Val.countBorrowMut ℓ') pre + listSumCnt (Val.countBorrowMut ℓ') suf :=
      listSumCnt_append _ _ _
    have hle : absSumCnt (Val.countBorrowMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs ≤
        absSumCnt (Val.countBorrowMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals _ _ huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countBorrowMut ℓ') (pre ++ [v₀, v₁] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countBorrowMut ℓ') A.vals =
        listSumCnt (Val.countBorrowMut ℓ') pre + (v₀.countBorrowMut ℓ' + v₁.countBorrowMut ℓ') + listSumCnt (Val.countBorrowMut ℓ') suf := by
      rw [hvals, listSumCnt_append, listSumCnt_append, listSumCnt_cons]; simp [listSumCnt, Val.countBorrowMut]
    have hnew_sum : listSumCnt (Val.countBorrowMut ℓ') (pre ++ [v₀, v₁] ++ suf) =
        listSumCnt (Val.countBorrowMut ℓ') pre + (v₀.countBorrowMut ℓ' + v₁.countBorrowMut ℓ') + listSumCnt (Val.countBorrowMut ℓ') suf := by
      rw [listSumCnt_append, listSumCnt_append, listSumCnt_cons, listSumCnt_cons]; simp [listSumCnt]
    have hle : absSumCnt (Val.countBorrowMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).abs ≤
        absSumCnt (Val.countBorrowMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals _ huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countBorrowMut ℓ') (pre ++ [v] ++ suf) hA huniq
    have hw_eq : w.countBorrowMut ℓ' = v.countBorrowMut ℓ' := by rcases hw with rfl | rfl <;> rfl
    have hA_sum : listSumCnt (Val.countBorrowMut ℓ') A.vals =
        listSumCnt (Val.countBorrowMut ℓ') pre + v.countBorrowMut ℓ' + listSumCnt (Val.countBorrowMut ℓ') suf := by
      simp [hvals, hw_eq, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countBorrowMut ℓ') (pre ++ [v] ++ suf) =
        listSumCnt (Val.countBorrowMut ℓ') pre + v.countBorrowMut ℓ' + listSumCnt (Val.countBorrowMut ℓ') suf := by
      simp [listSumCnt, Nat.add_assoc]
    have hle : absSumCnt (Val.countBorrowMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).abs ≤
        absSumCnt (Val.countBorrowMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @anonValue Ω_l u v hfreshAnon hclear =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    have hz : v.countBorrowMut ℓ' = 0 := by
      have hf := Val.containsLoan_false_of_isAnonClearable hclear ℓ'
      cases hc : v.countBorrowMut ℓ' with
      | zero => rfl
      | succ n =>
        have ht := Val.containsLoan_of_containsBorrowMut
          ((Val.containsBorrowMut_iff_countBorrowMut_pos (v := v) (ℓ := ℓ')).mpr (by omega))
        rw [hf] at ht; cases ht
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_set_zero hfreshAnon hz
  | @absPerm Ω_l A vals' hA hperm huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countBorrowMut ℓ') vals' hA huniq
    have hp : listSumCnt (Val.countBorrowMut ℓ') vals' = listSumCnt (Val.countBorrowMut ℓ') A.vals :=
      (list_perm_sum_eq (hperm.map (Val.countBorrowMut ℓ'))).symm
    have hle : absSumCnt (Val.countBorrowMut ℓ') (Ω_l.updateAbsVals A.absId vals').abs =
        absSumCnt (Val.countBorrowMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
  | @substLoan Ω_l ℓ_new ℓ_old hfresh _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    by_cases hEq_new : ℓ' = ℓ_new
    · subst hEq_new
      have hz_new := isZeroOf_countBorrowMut_of_freshLoan hfresh
      rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ_old) with ⟨hcnt, hpair, habs, hcross⟩
      have hvals_le : ∀ vs : List Val,
          listSumCnt (Val.countBorrowMut ℓ') (vs.map (Val.substLoan ℓ' ℓ_old)) ≤
            listSumCnt (Val.countBorrowMut ℓ_old) vs + listSumCnt (Val.countBorrowMut ℓ') vs := by
        intro vs
        induction vs with
        | nil => simp [listSumCnt]
        | cons w ws ihw =>
          simp only [List.map_cons, listSumCnt_cons]
          rw [val_countBorrowMut_substLoan]
          simp only [beq_self_eq_true, ite_true]
          split <;> omega
      have habs_eq : ∀ Xs : List RegionAbs,
          absSumCnt (Val.countBorrowMut ℓ') (Xs.map (RegionAbs.substLoan ℓ' ℓ_old)) ≤
            absSumCnt (Val.countBorrowMut ℓ_old) Xs + absSumCnt (Val.countBorrowMut ℓ') Xs := by
        intro Xs
        induction Xs with
        | nil => simp [absSumCnt]
        | cons A As ih =>
          have hA : listSumCnt (Val.countBorrowMut ℓ') (A.substLoan ℓ' ℓ_old).vals ≤
              listSumCnt (Val.countBorrowMut ℓ_old) A.vals + listSumCnt (Val.countBorrowMut ℓ') A.vals :=
            hvals_le A.vals
          simp only [List.map_cons, absSumCnt_cons]
          omega
      have habs_le : absSumCnt (Val.countBorrowMut ℓ') (Ω_l.substLoan ℓ' ℓ_old).abs ≤
          absSumCnt (Val.countBorrowMut ℓ_old) Ω_l.abs + absSumCnt (Val.countBorrowMut ℓ') Ω_l.abs :=
        habs_eq Ω_l.abs
      have hz_abs := hz_new.2
      refine ⟨?_, ?_, by omega, ?_⟩
      · intro id v hg
        rw [State.substLoan_apply] at hg
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
        have huz := hz_new.1 id u hu
        have hule := hcnt id u hu
        rw [val_countBorrowMut_substLoan]; simp only [beq_self_eq_true, ite_true]; split <;> omega
      · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
        rw [State.substLoan_apply] at h₁ h₂
        obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
        have hz₁ := hz_new.1 id₁ u₁ hu₁
        have hz₂ := hz_new.1 id₂ u₂ hu₂
        rw [val_countBorrowMut_substLoan] at hp₁ ⊢
        simp only [beq_self_eq_true, ite_true] at hp₁ ⊢
        by_cases he : ℓ_old = ℓ'
        · subst he; simp only [beq_self_eq_true, ite_true] at hp₁ ⊢; omega
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false] at hp₁ ⊢
          have hp_old := hpair id₁ id₂ u₁ u₂ hne hu₁ hu₂ (by omega)
          omega
      · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
        rw [State.substLoan_apply] at hg
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
        have huz := hz_new.1 id u hu
        rw [val_countBorrowMut_substLoan] at hp
        simp only [beq_self_eq_true, ite_true] at hp
        by_cases he : ℓ_old = ℓ'
        · subst he; simp only [beq_self_eq_true, ite_true] at hp; omega
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ite_false] at hp
          exact hcross ⟨⟨id, u, hu, by omega⟩, by omega⟩
    · by_cases hEq_old : ℓ' = ℓ_old
      · subst hEq_old
        apply AtMostOneOf.of_zero
        refine ⟨?_, ?_⟩
        · intro id v hg
          rw [State.substLoan_apply] at hg
          obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hg
          rw [val_countBorrowMut_substLoan]
          simp [beq_false_of_ne hEq_new]
        · simp only [State.substLoan, absSumCnt]
          rw [list_sum_eq_zero_iff]
          intro x hx
          obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
          obtain ⟨A, _, rfl⟩ := List.mem_map.mp hB
          simp only [RegionAbs.substLoan, listSumCnt]
          rw [list_sum_eq_zero_iff]
          intro y hy
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
          rw [val_countBorrowMut_substLoan]
          simp [beq_false_of_ne hEq_new]
      · rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ') with ⟨hcnt, hpair, habs, hcross⟩
        have hval_eq : ∀ u : Val, (u.substLoan ℓ_new ℓ_old).countBorrowMut ℓ' = u.countBorrowMut ℓ' := by
          intro u; rw [val_countBorrowMut_substLoan]
          simp [beq_false_of_ne hEq_new, beq_false_of_ne hEq_old]
        have habs_eq : absSumCnt (Val.countBorrowMut ℓ') (Ω_l.substLoan ℓ_new ℓ_old).abs =
            absSumCnt (Val.countBorrowMut ℓ') Ω_l.abs := by
          simp only [State.substLoan, absSumCnt, List.map_map]
          congr 1; apply List.map_congr_left
          intro A _
          simp only [RegionAbs.substLoan, listSumCnt, List.map_map, Function.comp_def]
          congr 1; apply List.map_congr_left
          intro u _; exact hval_eq u
        refine ⟨?_, ?_, by omega, ?_⟩
        · intro id v hg
          rw [State.substLoan_apply] at hg
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
          rw [hval_eq]; exact hcnt id u hu
        · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
          rw [State.substLoan_apply] at h₁ h₂
          obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
          obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
          rw [hval_eq] at hp₁ ⊢
          exact hpair id₁ id₂ u₁ u₂ hne hu₁ hu₂ hp₁
        · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
          rw [State.substLoan_apply] at hg
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
          rw [hval_eq] at hp
          exact hcross ⟨⟨id, u, hu, hp⟩, by omega⟩

private theorem eq_of_find?_of_countP_le_one {As : List RegionAbs} {absId : AbsId} {A B : RegionAbs}
    (hfind : As.find? (fun C => C.absId == absId) = some A)
    (huniq : As.countP (fun C => C.absId == absId) ≤ 1)
    (hB : B ∈ As) (hEq : (B.absId == absId) = Bool.true) : B = A := by
  induction As with
  | nil => nomatch hB
  | cons C Cs ih =>
    by_cases hC : (C.absId == absId) = Bool.true
    · simp only [List.find?_cons, hC] at hfind
      injection hfind with hCA; subst hCA
      simp only [List.countP_cons, hC, ite_true] at huniq
      have hz : Cs.countP (fun D => D.absId == absId) = 0 := by omega
      rcases List.mem_cons.mp hB with rfl | hBCs
      · rfl
      · exfalso; exact List.countP_eq_zero.mp hz B hBCs hEq
    · have hf : (C.absId == absId) = Bool.false := Bool.eq_false_iff.mpr hC
      simp only [List.find?_cons, hf] at hfind
      simp only [List.countP_cons, hf, Bool.false_eq_true, ite_false] at huniq
      rcases List.mem_cons.mp hB with rfl | hBCs
      · rw [hf] at hEq; cases hEq
      · exact ih hfind huniq hBCs

private theorem State.AnyValTree.to_update {f : Val → Nat} {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hany : Ω.AnyValTree f) :
    Ω'.AnyValTree f ∨ 1 ≤ u.treeSum f := by
  induction h generalizing u w Ω' with
  | id i =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd
    subst hupd
    rcases hany with ⟨id', z, hid', hpos⟩ | hA
    · by_cases heq : id' = i
      · subst heq; rw [hlook] at hid'; injection hid' with hz; subst hz; exact Or.inr hpos
      · exact Or.inl (Or.inl ⟨id', z, by rw [State.set_ne _ _ heq, hid'], hpos⟩)
    · exact Or.inl (Or.inr hA)
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hfind : Ω.findAbs? absId with
    | none => rw [hfind] at hlook; cases hlook
    | some A₀ =>
      simp only [hfind] at hlook hupd
      have hlt : idx < A₀.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      simp only [hlt, ite_true, Option.some.injEq] at hupd
      subst hupd
      rcases hany with hE | ⟨B, hB, z, hz, hpos⟩
      · exact Or.inl (Or.inl hE)
      · by_cases hEq : (B.absId == absId) = Bool.true
        · obtain rfl := eq_of_find?_of_countP_le_one hfind huniq hB hEq
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
          by_cases hji : j = idx
          · subst hji
            rw [List.getElem?_eq_getElem hj] at hlook
            injection hlook with hu; subst hu
            exact Or.inr hpos
          · refine Or.inl (Or.inr ⟨{ B with vals := B.vals.set idx w }, ?_, B.vals[j], ?_, hpos⟩)
            · simp only [State.updateAbsVals, List.mem_map]
              exact ⟨B, hB, by simp [hEq]⟩
            · have hj' : j < (B.vals.set idx w).length := by simp [hj]
              have hget : (B.vals.set idx w)[j]'hj' = B.vals[j] :=
                List.getElem_set_ne (Ne.symm hji) hj'
              exact hget ▸ List.getElem_mem hj'
        · have hf : (B.absId == absId) = Bool.false := Bool.eq_false_iff.mpr hEq
          refine Or.inl (Or.inr ⟨B, ?_, z, hz, hpos⟩)
          simp only [State.updateAbsVals, List.mem_map]
          exact ⟨B, hB, by simp [hf]⟩
  | step h δ ih =>
    have huniq_h : h.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      rcases ih hpair hupd huniq_h with hΩ' | hpos
      · exact Or.inl hΩ'
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ v₀.treeSum f ∨ 1 ≤ v₁.treeSum f by omega) with hu | hv₁
        · exact Or.inr hu
        · exact Or.inl (State.AnyValTree.of_lookup (State.lookup_of_update hupd)
            (by simp only [Val.treeSum]; omega))
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      rcases ih hpair hupd huniq_h with hΩ' | hpos
      · exact Or.inl hΩ'
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ v₀.treeSum f ∨ 1 ≤ v₁.treeSum f by omega) with hv₀ | hu
        · exact Or.inl (State.AnyValTree.of_lookup (State.lookup_of_update hupd)
            (by simp only [Val.treeSum]; omega))
        · exact Or.inr hu
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft; injection hlook with hu; subst hu; rw [hleft] at hupd
      rcases ih hleft hupd huniq_h with hΩ' | hpos
      · exact Or.inl hΩ'
      · exact Or.inr (by simpa [Val.treeSum] using hpos)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright; injection hlook with hu; subst hu; rw [hright] at hupd
      rcases ih hright hupd huniq_h with hΩ' | hpos
      · exact Or.inl hΩ'
      · exact Or.inr (by simpa [Val.treeSum] using hpos)
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor; injection hlook with hu; subst hu; rw [hbor] at hupd
      rcases ih hbor hupd huniq_h with hΩ' | hpos
      · exact Or.inl hΩ'
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ f (.borrowMut ℓ' .unit) ∨ 1 ≤ v₀.treeSum f by omega) with hb | hu
        · exact Or.inl (State.AnyValTree.of_lookup (State.lookup_of_update hupd)
            (by simp only [Val.treeSum]; omega))
        · exact Or.inr hu
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan; injection hlook with hu; subst hu; rw [hloan] at hupd
      rcases ih hloan hupd huniq_h with hΩ' | hpos
      · exact Or.inl hΩ'
      · simp only [Val.treeSum] at hpos
        rcases (show 1 ≤ f (.loanShr ℓ' .unit) ∨ 1 ≤ v₀.treeSum f by omega) with hl | hu
        · exact Or.inl (State.AnyValTree.of_lookup (State.lookup_of_update hupd)
            (by simp only [Val.treeSum]; omega))
        · exact Or.inr hu

private theorem State.AnyValTree.to_update_le {f : Val → Nat} {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hle : u.treeSum f ≤ w.treeSum f)
    (hany : Ω.AnyValTree f) :
    Ω'.AnyValTree f := by
  rcases State.AnyValTree.to_update hlook hupd huniq hany with h' | hpos
  · exact h'
  · exact State.AnyValTree.of_lookup (State.lookup_of_update hupd) (by omega)

private theorem State.AnyValTree.to_removeAbs {f : Val → Nat} {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hany : Ω.AnyValTree f) :
    (Ω.removeAbs A.absId).AnyValTree f ∨ ∃ u ∈ A.vals, 1 ≤ u.treeSum f := by
  rcases hany with hE | ⟨B, hB, u, hu, hpos⟩
  · exact Or.inl (Or.inl hE)
  · by_cases hEq : (B.absId == A.absId) = Bool.true
    · obtain rfl := eq_of_find?_of_countP_le_one hA huniq hB hEq
      exact Or.inr ⟨u, hu, hpos⟩
    · have hbne : (B.absId != A.absId) = Bool.true := by
        simp [bne, Bool.eq_false_iff.mpr hEq]
      exact Or.inl (Or.inr ⟨B, List.mem_filter.mpr ⟨hB, hbne⟩, u, hu, hpos⟩)

private theorem State.AnyValTree.to_updateAbsVals {f : Val → Nat} {Ω : State} {A : RegionAbs}
    {vals' : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hsub : ∀ u ∈ A.vals, 1 ≤ u.treeSum f → ∃ w ∈ vals', 1 ≤ w.treeSum f)
    (hany : Ω.AnyValTree f) :
    (Ω.updateAbsVals A.absId vals').AnyValTree f := by
  rcases hany with hE | ⟨B, hB, u, hu, hpos⟩
  · exact Or.inl hE
  · by_cases hEq : (B.absId == A.absId) = Bool.true
    · obtain rfl := eq_of_find?_of_countP_le_one hA huniq hB hEq
      obtain ⟨w, hw, hw_pos⟩ := hsub u hu hpos
      refine Or.inr ⟨{ B with vals := vals' }, ?_, w, hw, hw_pos⟩
      simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, by simp⟩
    · have hf : (B.absId == A.absId) = Bool.false := Bool.eq_false_iff.mpr hEq
      refine Or.inr ⟨B, ?_, u, hu, hpos⟩
      simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, by simp [hf]⟩

private theorem State.AnyValTree.of_set_or {f : Val → Nat} {Ω : State} {id : Ident} {w : Val}
    (hany : (Ω.set id w).AnyValTree f) :
    Ω.AnyValTree f ∨ 1 ≤ w.treeSum f := by
  rcases hany with ⟨id', u, hid', hpos⟩ | hA
  · by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hid'; cases hid'; exact Or.inr hpos
    · rw [State.set_ne _ _ heq] at hid'; exact Or.inl (Or.inl ⟨id', u, hid', hpos⟩)
  · exact Or.inl (Or.inr hA)

private theorem State.AnyValTree.to_set_of_none {f : Val → Nat} {Ω : State} {id : Ident} (w : Val)
    (hnone : Ω id = none) (hany : Ω.AnyValTree f) :
    (Ω.set id w).AnyValTree f := by
  rcases hany with ⟨id', u, hid', hpos⟩ | hA
  · have hne : id' ≠ id := fun e => by subst e; rw [hnone] at hid'; cases hid'
    exact Or.inl ⟨id', u, by rw [State.set_ne _ _ hne, hid'], hpos⟩
  · exact Or.inr hA

private theorem State.AnyValTree.to_pushAbs {f : Val → Nat} {Ω : State} (A : RegionAbs)
    (hany : Ω.AnyValTree f) : (Ω.pushAbs A).AnyValTree f := by
  rcases hany with hE | ⟨B, hB, u, hu, hpos⟩
  · exact Or.inl hE
  · exact Or.inr ⟨B, List.mem_append_left _ hB, u, hu, hpos⟩

private theorem State.AnyValTree.of_pushAbs_or {f : Val → Nat} {Ω : State} {A : RegionAbs}
    (hany : (Ω.pushAbs A).AnyValTree f) :
    Ω.AnyValTree f ∨ ∃ u ∈ A.vals, 1 ≤ u.treeSum f := by
  rcases hany with hE | ⟨B, hB, u, hu, hpos⟩
  · exact Or.inl (Or.inl hE)
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hold | rfl
    · exact Or.inl (Or.inr ⟨B, hold, u, hu, hpos⟩)
    · exact Or.inr ⟨u, hu, hpos⟩

private theorem RewriteBorrowShr.to_anyValTree {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf : ∀ ℓ, f (.borrowShr ℓ) = 0)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₁.AnyValTree f) : Ω₂.AnyValTree f := by
  induction hrew with
  | refl => exact hany
  | step _ hlook hupd huniq ih =>
    exact State.AnyValTree.to_update_le hlook hupd huniq (by simp [Val.treeSum, hf]) ih

private theorem RewriteBorrowShrRes.to_anyValTree {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf_s : ∀ ℓ, f (.borrowShr ℓ) = 0)
    (hf_r : ∀ ℓ, f (.borrowRes ℓ) = 0)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₁.AnyValTree f) : Ω₂.AnyValTree f := by
  induction hrew with
  | refl => exact hany
  | stepShr _ hlook hupd huniq ih =>
    exact State.AnyValTree.to_update_le hlook hupd huniq (by simp [Val.treeSum, hf_s]) ih
  | stepRes _ hlook hupd huniq ih =>
    exact State.AnyValTree.to_update_le hlook hupd huniq (by simp [Val.treeSum, hf_r]) ih

private theorem RewriteBorrowShr.fBorShrRes_imp {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hne : ℓ ≠ ℓ₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₂.AnyValTree (fBorShrRes ℓ)) : Ω₁.AnyValTree (fBorShrRes ℓ) := by
  induction hrew with
  | refl => exact hany
  | step _ _ hupd _ ih =>
    rcases State.AnyValTree.of_update hupd hany with h₁ | hpos
    · exact ih h₁
    · simp [Val.treeSum, fBorShrRes, beq_false_of_ne hne] at hpos

private theorem RewriteBorrowShrRes.fBorShrRes_imp {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hne : ℓ ≠ ℓ₁)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₂.AnyValTree (fBorShrRes ℓ)) : Ω₁.AnyValTree (fBorShrRes ℓ) := by
  induction hrew with
  | refl => exact hany
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    rcases State.AnyValTree.of_update hupd hany with h₁ | hpos
    · exact ih h₁
    · simp [Val.treeSum, fBorShrRes, beq_false_of_ne hne] at hpos

private theorem RewriteBorrowShrList.to_anyValTree {f : Val → Nat} {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hf : ∀ ℓ, f (.borrowShr ℓ) = 0)
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hany : Ω₁.AnyValTree f) : Ω₂.AnyValTree f := by
  induction hrew with
  | nil => exact hany
  | cons hhead _ ih => exact ih (hhead.to_anyValTree hf hany)

private theorem RewriteBorrowShrList.fBorShrRes_imp {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ : State}
    (hne : ∀ p ∈ splits, ℓ ≠ p.2)
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hany : Ω₂.AnyValTree (fBorShrRes ℓ)) : Ω₁.AnyValTree (fBorShrRes ℓ) := by
  induction hrew with
  | nil => exact hany
  | cons hhead _ ih =>
    exact hhead.fBorShrRes_imp (hne _ (List.mem_cons.mpr (Or.inl rfl)))
      (ih (fun p hp => hne p (List.mem_cons_of_mem _ hp)) hany)

private theorem SharedReborrowVal.treeSum_le_add (f : Val → Nat) {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) :
    v.treeSum f ≤ v_k.treeSum f + v_f.treeSum f := by
  induction hpart with
  | lit _ | borrowShr _ | sym _ _ _ _ => omega
  | left _ _ ih | right _ _ ih => simpa [Val.treeSum] using ih
  | pair _ _ _ ih₁ ih₂ => simp only [Val.treeSum]; omega
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => simp only [Val.treeSum]; omega

private theorem ToAbs.to_loan_exists {f : Val → Nat} {v : Val} {As : List RegionAbs}
    (h0 : (∀ l, f (.lit l) = 0) ∧ (∀ τ, f (.bot τ) = 0) ∧
      (∀ σ τ, f (.sym σ τ) = 0) ∧ (∀ τ, f (.ignored τ) = 0) ∧
      (∀ ℓ, f (.borrowMut ℓ .unit) = 0))
    (hto : ToAbs v As) (hpos : 1 ≤ v.treeSum f) :
    ∃ A ∈ As, ∃ u ∈ A.vals, 1 ≤ u.treeSum f := by
  induction hto with
  | empty hplain =>
    rw [Val.treeSum_zero_of_hasNoLoansOrBorrows
      ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩ hplain] at hpos
    omega
  | plain _ _ _ | sharedBorrow _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    exact ⟨_, List.mem_singleton.mpr rfl, _, List.mem_singleton.mpr rfl, hpos⟩
  | sumLeft _ ih | sumRight _ ih =>
    exact ih (by simpa [Val.treeSum] using hpos)
  | @pair v_l v_r As_l As_r _ _ _ ihl ihr =>
    simp only [Val.treeSum] at hpos
    rcases (show 1 ≤ v_l.treeSum f ∨ 1 ≤ v_r.treeSum f by omega) with hl | hr
    · obtain ⟨A, hA, u, hu, hp⟩ := ihl hl
      exact ⟨A, List.mem_append_left _ hA, u, hu, hp⟩
    · obtain ⟨A, hA, u, hu, hp⟩ := ihr hr
      exact ⟨A, List.mem_append_right _ hA, u, hu, hp⟩
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [Val.treeSum, h0.2.2.2.2, Nat.zero_add] at hpos
    obtain ⟨A_in, hA_in, u, hu, hp⟩ := ih hpos
    exact ⟨_, List.mem_singleton.mpr rfl, u,
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨A_in, hA_in, hu⟩), hp⟩

private theorem MergeAbs.preserves_fLoanShr {A₀ A₁ A : RegionAbs} {ℓ : Loan}
    (hmerge : MergeAbs A₀ A₁ A)
    (hpos : (∃ u ∈ A₀.vals, 1 ≤ u.treeSum (fLoanShr ℓ)) ∨
      (∃ u ∈ A₁.vals, 1 ≤ u.treeSum (fLoanShr ℓ))) :
    ∃ w ∈ A.vals, 1 ≤ w.treeSum (fLoanShr ℓ) := by
  induction hmerge with
  | union B₀ B₁ _ =>
    rcases hpos with ⟨u, hu, hp⟩ | ⟨u, hu, hp⟩
    · exact ⟨u, List.mem_append_left _ hu, hp⟩
    · exact ⟨u, List.mem_append_right _ hu, hp⟩
  | @mutCancel B₀ B₁ B ℓ' τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    apply ih
    rcases hpos with ⟨u, hu, hp⟩ | ⟨u, hu, hp⟩
    · rw [hvals₀] at hu
      rcases List.mem_append.mp hu with hps | hs
      · rcases List.mem_append.mp hps with hp₀ | hm
        · exact Or.inl ⟨u, List.mem_append_left _ hp₀, hp⟩
        · simp only [List.mem_singleton] at hm; subst hm
          simp [Val.treeSum, fLoanShr] at hp
      · exact Or.inl ⟨u, List.mem_append_right _ hs, hp⟩
    · rw [hvals₁] at hu
      rcases List.mem_append.mp hu with hps | hs
      · rcases List.mem_append.mp hps with hp₁ | hm
        · exact Or.inr ⟨u, List.mem_append_left _ hp₁, hp⟩
        · simp only [List.mem_singleton] at hm; subst hm
          simp [Val.treeSum, fLoanShr] at hp
      · exact Or.inr ⟨u, List.mem_append_right _ hs, hp⟩
  | @sharedCancel B₀ B₁ B ℓ' v pre₁ suf₁ _ hvals₁ _ ih =>
    apply ih
    rcases hpos with h₀ | ⟨u, hu, hp⟩
    · exact Or.inl h₀
    · rw [hvals₁] at hu
      rcases List.mem_append.mp hu with hps | hs
      · rcases List.mem_append.mp hps with hp₁ | hm
        · exact Or.inr ⟨u, List.mem_append_left _ hp₁, hp⟩
        · simp only [List.mem_singleton] at hm; subst hm
          simp [Val.treeSum, fLoanShr] at hp
      · exact Or.inr ⟨u, List.mem_append_right _ hs, hp⟩

private theorem MergeAbs.preserves_right_fLoanMut {A₀ A₁ A : RegionAbs} {ℓ : Loan}
    (hmerge : MergeAbs A₀ A₁ A)
    (hpos : ∃ u ∈ A₁.vals, 1 ≤ u.treeSum (fLoanMut ℓ)) :
    ∃ w ∈ A.vals, 1 ≤ w.treeSum (fLoanMut ℓ) := by
  induction hmerge with
  | union B₀ B₁ _ =>
    obtain ⟨u, hu, hp⟩ := hpos
    exact ⟨u, List.mem_append_right _ hu, hp⟩
  | @mutCancel B₀ B₁ B ℓ' τ pre₀ suf₀ pre₁ suf₁ _ hvals₁ _ ih =>
    obtain ⟨u, hu, hp⟩ := hpos
    rw [hvals₁] at hu
    apply ih
    rcases List.mem_append.mp hu with hps | hs
    · rcases List.mem_append.mp hps with hp₁ | hm
      · exact ⟨u, List.mem_append_left _ hp₁, hp⟩
      · simp only [List.mem_singleton] at hm; subst hm
        simp [Val.treeSum, fLoanMut] at hp
    · exact ⟨u, List.mem_append_right _ hs, hp⟩
  | @sharedCancel B₀ B₁ B ℓ' v pre₁ suf₁ _ hvals₁ _ ih =>
    obtain ⟨u, hu, hp⟩ := hpos
    rw [hvals₁] at hu
    apply ih
    rcases List.mem_append.mp hu with hps | hs
    · rcases List.mem_append.mp hps with hp₁ | hm
      · exact ⟨u, List.mem_append_left _ hp₁, hp⟩
      · simp only [List.mem_singleton] at hm; subst hm
        simp [Val.treeSum, fLoanMut] at hp
    · exact ⟨u, List.mem_append_right _ hs, hp⟩

private theorem Val.substLoan_containsBorrowShrRes_imp {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (v.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ = Bool.true) :
    (ℓ = ℓ_new ∧ v.containsBorrowShrRes ℓ_old = Bool.true) ∨
      (ℓ ≠ ℓ_old ∧ v.containsBorrowShrRes ℓ = Bool.true) := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsBorrowShrRes] at hc
  | borrowShr ℓ' | borrowRes ℓ' =>
    simp only [Val.substLoan, Val.containsBorrowShrRes] at hc
    by_cases heq : ℓ' = ℓ_old
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hc
      exact Or.inl ⟨hc, by simp [Val.containsBorrowShrRes]⟩
    · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
      subst hc; exact Or.inr ⟨heq, by simp [Val.containsBorrowShrRes]⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.containsBorrowShrRes] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsBorrowShrRes, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · rcases ih₀ h₀ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsBorrowShrRes, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsBorrowShrRes, h]⟩
    · rcases ih₁ h₁ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsBorrowShrRes, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsBorrowShrRes, h]⟩

private theorem State.substLoan_containsBorrowShrRes_imp {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsBorrowShrRes ℓ) :
    (ℓ = ℓ_new ∧ Ω.containsBorrowShrRes ℓ_old) ∨ (ℓ ≠ ℓ_old ∧ Ω.containsBorrowShrRes ℓ) := by
  rcases hc with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases Val.substLoan_containsBorrowShrRes_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨id, v, hv, h⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨id, v, hv, h⟩⟩
  · simp only [State.substLoan, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.substLoan, RegionAbs.containsBorrowShrRes, List.any_map, List.any_eq_true] at hu
    obtain ⟨v, hv, hu⟩ := hu
    rcases Val.substLoan_containsBorrowShrRes_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩

private theorem Val.containsLoanShr_substLoan {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : v.containsLoanShr ℓ = Bool.true) :
    (v.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ == ℓ_old then ℓ_new else ℓ) = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanShr] at hc
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.substLoan, Val.containsLoanShr] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
    simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true]
    exact hc.imp ih₀ ih₁
  | loanShr ℓ' v ih =>
    simp only [Val.containsLoanShr, Bool.or_eq_true] at hc
    simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true]
    rcases hc with hhead | htail
    · have hEq : ℓ = ℓ' := by simpa [beq_iff_eq] using hhead
      subst hEq
      exact Or.inl (beq_self_eq_true _)
    · exact Or.inr (ih htail)

private theorem State.containsLoanShr_substLoan {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : Ω.containsLoanShr ℓ) :
    (Ω.substLoan ℓ_new ℓ_old).containsLoanShr (if ℓ == ℓ_old then ℓ_new else ℓ) := by
  rcases hc with ⟨id, v, hv, hc⟩ | ⟨A, hA, hc⟩
  · refine Or.inl ⟨id, v.substLoan ℓ_new ℓ_old, ?_, Val.containsLoanShr_substLoan hc⟩
    simp [State.substLoan_apply, hv]
  · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hc
    obtain ⟨v, hv, hc⟩ := hc
    refine Or.inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, ?_⟩
    simp only [RegionAbs.substLoan, RegionAbs.containsLoanShr, List.any_map, List.any_eq_true]
    exact ⟨v, hv, Val.containsLoanShr_substLoan hc⟩

private theorem Val.containsLoanMut_substLoan {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : v.containsLoanMut ℓ = Bool.true) :
    (v.substLoan ℓ_new ℓ_old).containsLoanMut (if ℓ == ℓ_old then ℓ_new else ℓ) = Bool.true := by
  induction v with
  | lit _ | bot _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [Val.containsLoanMut] at hc
  | loanMut ℓ' _ =>
    have hEq : ℓ = ℓ' := by simpa [Val.containsLoanMut, beq_iff_eq] using hc
    subst hEq
    exact beq_self_eq_true _
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.containsLoanMut] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoanMut, Bool.or_eq_true] at hc
    simp only [Val.substLoan, Val.containsLoanMut, Bool.or_eq_true]
    exact hc.imp ih₀ ih₁

private theorem State.containsLoanMut_substLoan {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : Ω.containsLoanMut ℓ) :
    (Ω.substLoan ℓ_new ℓ_old).containsLoanMut (if ℓ == ℓ_old then ℓ_new else ℓ) := by
  rcases hc with ⟨id, v, hv, hc⟩ | ⟨A, hA, hc⟩
  · refine Or.inl ⟨id, v.substLoan ℓ_new ℓ_old, ?_, Val.containsLoanMut_substLoan hc⟩
    simp [State.substLoan_apply, hv]
  · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc
    obtain ⟨v, hv, hc⟩ := hc
    refine Or.inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map_of_mem hA, ?_⟩
    simp only [RegionAbs.substLoan, RegionAbs.containsLoanMut, List.any_map, List.any_eq_true]
    exact ⟨v, hv, Val.containsLoanMut_substLoan hc⟩

theorem StateRel.preserves_noStackedLoanShr {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (h : Ω_l.NoStackedLoanShr) : Ω_r.NoStackedLoanShr := by
  induction hrel with
  | refl => exact h
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | toSymbolic _ _ _ hupd _ _ _ =>
    exact h.of_update hupd rfl (Or.inl rfl)
  | moveValue hlook _ _ _ hupd _ _ =>
    exact (h.of_update hupd rfl (Or.inl rfl)).set _ (h.of_lookup hlook)
  | toAbs hlook hto _ _ =>
    exact (h.erase _).pushAbsList (hto.noStackedLoanShr (h.1 (.unnamed _) _ hlook))
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ _ hmerge _ _ _ _ _ =>
    exact ((h.removeAbs _).removeAbs _).pushAbs A
      (hmerge.noStackedLoanShr (h.2 A₀ (List.mem_of_find?_eq_some hA₀))
        (h.2 A₁ (List.mem_of_find?_eq_some hA₁)))
  | clearAbs _ _ _ =>
    exact h.removeAbs _
  | freshMutLoan hlook _ hupd _ _ _ _ =>
    exact (h.of_update hupd rfl (Or.inl rfl)).set _ (by simpa [Val.noStackedLoanShr] using h.of_lookup hlook)
  | @freshSharedLoan Ω_l Ω_r h_l v ℓ hlook _ hupd hnotLoanShr _ hnotStepShr =>
    have hv_ns : v.noStackedLoanShr = Bool.true := h.of_lookup hlook
    have hv_out : v.outerLoanShr?.isNone = Bool.true :=
      Val.outerLoanShr?_isNone_iff.mpr hnotLoanShr
    exact h.of_update hupd (by simp [Val.noStackedLoanShr, hv_out, hv_ns]) (Or.inr hnotStepShr)
  | reborrowMutBorrow hlook _ hupd _ _ _ =>
    have hv_ns : (Val.borrowMut _ _).noStackedLoanShr = Bool.true := h.of_lookup hlook
    exact (h.of_update hupd hv_ns (Or.inl rfl)).set _ rfl
  | freshSharedBorrow _ _ =>
    exact h.set _ rfl
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have hl_ns := h.of_lookup hlook
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hl_ns
    obtain ⟨h_step, hvk_ns, hvf_ns⟩ := hpart.outerLoanShr?_isNone_of_isNone hl_ns.2
    obtain ⟨hvk_out, hvf_out⟩ := h_step hl_ns.1
    have hnotStep := h.ne_step_loanShr_of_lookup_loanShr hlook
    have h₁ := h.of_update hupd (by simp [Val.noStackedLoanShr, hvf_out, hvf_ns]) (Or.inr hnotStep)
    have h₂ := hrewSplits.preserves_noStackedLoanShr (hrew.preserves_noStackedLoanShr h₁)
    refine h₂.pushAbs { absId := _, regions := _, vals := _ } ?_
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rfl
    · simp [Val.noStackedLoanShr, hvk_out, hvk_ns]
  | absEndSharedLoan _ hlook _ hupd _ _ =>
    have hl_ns := h.of_lookup hlook
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hl_ns
    exact h.of_update hupd hl_ns.2 (Or.inr (h.ne_step_loanShr_of_lookup_loanShr hlook))
  | @absEndDupSharedBorrow Ω_l A ℓ pre suf hA hvals _ _ =>
    have hA_ns := h.2 A (List.mem_of_find?_eq_some hA)
    refine h.updateAbsVals A.absId _ ?_
    intro u hu
    rcases List.mem_append.mp hu with hps | hs
    · rcases List.mem_append.mp hps with hp | hb
      · exact hA_ns u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp))
      · simp only [List.mem_singleton] at hb; subst hb; rfl
    · exact hA_ns u (by rw [hvals]; exact List.mem_append_right _ hs)
  | reborrowSharedBorrow hlook hpart _ _ hupd hrew _ _ _ _ _ _ hrewSplits =>
    have hl_ns := h.of_lookup hlook
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hl_ns
    obtain ⟨h_step, hvk_ns, hvf_ns⟩ := hpart.outerLoanShr?_isNone_of_isNone hl_ns.2
    obtain ⟨hvk_out, hvf_out⟩ := h_step hl_ns.1
    have hnotStep := h.ne_step_loanShr_of_lookup_loanShr hlook
    have h₁ := h.of_update hupd (by simp [Val.noStackedLoanShr, hvk_out, hvk_ns]) (Or.inr hnotStep)
    have h₂ := hrewSplits.preserves_noStackedLoanShr (hrew.preserves_noStackedLoanShr h₁)
    refine h₂.pushAbs { absId := _, regions := _, vals := _ } ?_
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rfl
    · simp [Val.noStackedLoanShr, hvf_out, hvf_ns]
  | @absClearValue Ω_l A v pre suf hA _ hvals _ =>
    have hA_ns := h.2 A (List.mem_of_find?_eq_some hA)
    refine h.updateAbsVals A.absId _ ?_
    intro u hu
    rcases List.mem_append.mp hu with hp | hs
    · exact hA_ns u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp))
    · exact hA_ns u (by rw [hvals]; exact List.mem_append_right _ hs)
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals _ _ _ =>
    have hA_ns := h.2 A (List.mem_of_find?_eq_some hA)
    have hp_ns := hA_ns (.pair v₀ v₁) (by rw [hvals]; simp)
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hp_ns
    refine h.updateAbsVals A.absId _ ?_
    intro u hu
    rcases List.mem_append.mp hu with hps | hs
    · rcases List.mem_append.mp hps with hp | hpair
      · exact hA_ns u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
        rcases hpair with rfl | rfl
        · exact hp_ns.1
        · exact hp_ns.2
    · exact hA_ns u (by rw [hvals]; exact List.mem_append_right _ hs)
  | @absDeconstructSum Ω_l A w v τ pre suf hA hw hvals _ _ =>
    have hA_ns := h.2 A (List.mem_of_find?_eq_some hA)
    have hw_ns := hA_ns w (by rw [hvals]; simp)
    have hv_ns : v.noStackedLoanShr = Bool.true := by
      rcases hw with rfl | rfl <;> exact hw_ns
    refine h.updateAbsVals A.absId _ ?_
    intro u hu
    rcases List.mem_append.mp hu with hps | hs
    · rcases List.mem_append.mp hps with hp | hv'
      · exact hA_ns u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp))
      · simp only [List.mem_singleton] at hv'; subst hv'; exact hv_ns
    · exact hA_ns u (by rw [hvals]; exact List.mem_append_right _ hs)
  | @anonValue Ω_l u v _ hclear =>
    have hz_shr : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0 := by
      intro ℓ
      have hf := Val.containsLoan_false_of_isAnonClearable hclear ℓ
      cases hs : v.containsLoanShr ℓ
      · cases ht : v.treeSum (fLoanShr ℓ) with
        | zero => rfl
        | succ _ => rw [(Val.containsLoanShr_iff_treeSum_pos ℓ v).mpr (by omega)] at hs; cases hs
      · rw [Val.containsLoan_of_containsLoanShr hs] at hf; cases hf
    exact h.set _ (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero hz_shr).2
  | @absPerm Ω_l A vals' hA hperm _ =>
    have hA_ns := h.2 A (List.mem_of_find?_eq_some hA)
    exact h.updateAbsVals A.absId vals' (fun u hu => hA_ns u (hperm.symm.subset hu))
  | substLoan _ _ =>
    exact h.substLoan _ _

theorem StateRel.preserves_envIsEnvVal {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (h : Ω_l.EnvIsEnvVal) : Ω_r.EnvIsEnvVal := by
  induction hrel with
  | refl => exact h
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | toSymbolic _ _ _ hupd _ _ _ =>
    exact h.of_update hupd (fun _ => rfl)
  | moveValue hlook _ _ hnotInAbs hupd _ _ =>
    exact (h.of_update hupd (fun _ => rfl)).set _ (h.of_lookup hlook hnotInAbs)
  | toAbs =>
    exact (h.erase _).pushAbsList _
  | mergeAbs =>
    exact ((h.removeAbs _).removeAbs _).pushAbs _
  | clearAbs =>
    exact h.removeAbs _
  | freshMutLoan hlook _ hupd _ _ _ hnotInAbs =>
    exact (h.of_update hupd (fun _ => rfl)).set _ (by simpa [Val.isEnvVal] using h.of_lookup hlook hnotInAbs)
  | freshSharedLoan hlook _ hupd _ _ _ =>
    exact h.of_update hupd (fun hna => by simpa [Val.isEnvVal] using h.of_lookup hlook hna)
  | reborrowMutBorrow hlook _ hupd _ _ _ =>
    exact (h.of_update hupd (fun hna => by simpa [Val.isEnvVal] using h.of_lookup hlook hna)).set _ rfl
  | freshSharedBorrow =>
    exact h.set _ rfl
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have h₁ := h.of_update hupd (fun _ => by simp [Val.isEnvVal, hpart.isEnvVal.2])
    exact (hrewSplits.preserves_envIsEnvVal (hrew.preserves_envIsEnvVal h₁)).pushAbs _
  | absEndSharedLoan hinAbs _ _ hupd _ _ =>
    exact h.of_update hupd (fun hna => by rw [hinAbs] at hna; cases hna)
  | absEndDupSharedBorrow =>
    exact h.updateAbsVals _ _
  | reborrowSharedBorrow hlook hpart _ _ hupd hrew _ _ _ _ _ _ hrewSplits =>
    have h₁ := h.of_update hupd (fun _ => by simp [Val.isEnvVal, hpart.isEnvVal.1])
    exact (hrewSplits.preserves_envIsEnvVal (hrew.preserves_envIsEnvVal h₁)).pushAbs _
  | absClearValue =>
    exact h.updateAbsVals _ _
  | absDeconstructPair =>
    exact h.updateAbsVals _ _
  | absDeconstructSum =>
    exact h.updateAbsVals _ _
  | anonValue _ hclear =>
    exact h.set _ (Val.isEnvVal_of_isAnonClearable hclear)
  | absPerm =>
    exact h.updateAbsVals _ _
  | substLoan _ _ =>
    exact h.substLoan _ _

private theorem StateRel.preserves_borrowHasLoan {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hΩ : Ω_l.WF) :
    Ω_r.BorrowShrResHasLoan ∧ Ω_r.BorrowMutHasLoan := by
  induction hrel with
  | refl =>
    exact ⟨hΩ.borrowShrResHasLoan, hΩ.borrowMutHasLoan⟩
  | trans h₁ _ ih₁ ih₂ =>
    obtain ⟨hs₁, hm₁⟩ := ih₁ hΩ
    exact ih₂ ⟨h₁.preserves_allUniqueAbs hΩ.allUniqueAbs,
      h₁.preserves_noMixedLoans hΩ.noMixedLoans,
      h₁.preserves_uniqueSym hΩ.uniqueSym,
      h₁.preserves_uniqueLoanMut hΩ.uniqueLoanMut,
      h₁.preserves_uniqueBorrowMut hΩ.uniqueBorrowMut,
      hs₁, hm₁,
      h₁.preserves_noStackedLoanShr hΩ.noStackedLoanShr,
      h₁.preserves_envIsEnvVal hΩ.envIsEnvVal⟩
  | @toSymbolic Ω₀ Ω₁ h v σ τ hlook hplain _ hupd _ _ huniq =>
    have hv_noloan : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0 ∧ v.treeSum (fLoanMut ℓ) = 0 := by
      intro ℓ
      have hc := Val.containsLoan_false_of_isPlainVal hplain ℓ
      refine ⟨?_, ?_⟩
      · cases hs : v.containsLoanShr ℓ
        · cases ht : v.treeSum (fLoanShr ℓ) with
          | zero => rfl
          | succ _ =>
            rw [(Val.containsLoanShr_iff_treeSum_pos ℓ v).mpr (by omega)] at hs; cases hs
        · rw [Val.containsLoan_of_containsLoanShr hs] at hc; cases hc
      · cases hm : v.containsLoanMut ℓ
        · cases ht : v.treeSum (fLoanMut ℓ) with
          | zero => rfl
          | succ _ =>
            rw [(Val.containsLoanMut_iff_treeSum_pos ℓ v).mpr (by omega)] at hm; cases hm
        · rw [Val.containsLoan_of_containsLoanMut hm] at hc; cases hc
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
      rcases State.AnyValTree.of_update hupd hbsr with hbsr₀ | hpos
      · have hls₀ := hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₀)
        rw [State.containsLoanShr_iff_anyValTree] at hls₀ ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq (by rw [(hv_noloan ℓ).1]; omega) hls₀
      · simp [Val.treeSum, fBorShrRes] at hpos
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      rcases State.AnyValTree.of_update hupd hbm with hbm₀ | hpos
      · have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₀)
        rw [State.containsLoanMut_iff_anyValTree] at hlm₀ ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq (by rw [(hv_noloan ℓ).2]; omega) hlm₀
      · simp [Val.treeSum, fBorMut] at hpos
  | @moveValue Ω₀ Ω₁ h v u τ hlook _ _ hnotInAbs hupd hfresh _ =>
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω₀) hnotInAbs
    have hpull : ∀ f, (∀ τ', f (.bot τ') = 0) → (Ω₁.set (.unnamed u) v).AnyValTree f → Ω₀.AnyValTree f := by
      intro f hbot hany
      rcases State.AnyValTree.of_set_or hany with h₁ | hv
      · rcases State.AnyValTree.of_update hupd h₁ with h₀ | hb
        · exact h₀
        · simp [Val.treeSum, hbot] at hb
      · exact State.AnyValTree.of_lookup hlook hv
    have hpush : ∀ f, Ω₀.AnyValTree f → (Ω₁.set (.unnamed u) v).AnyValTree f := by
      intro f hany
      rcases State.AnyValTree.to_update hlook hupd huniq hany with h₁ | hv
      · exact State.AnyValTree.to_set_of_none v hfresh h₁
      · exact Or.inl ⟨.unnamed u, v, State.set_self .., hv⟩
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
      have hls₀ := hΩ.borrowShrResHasLoan ℓ
        ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr (hpull _ (fun _ => rfl) hbsr))
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (hpush _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hls₀))
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      have hlm₀ := hΩ.borrowMutHasLoan ℓ
        ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hpull _ (fun _ => rfl) hbm))
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpush _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hlm₀))
  | @toAbs Ω₀ u v As hlook hto _ _ =>
    have hpull : ∀ f, (∀ τ, f (.ignored τ) = 0) →
        ((Ω₀.erase (.unnamed u)).pushAbsList As).AnyValTree f → Ω₀.AnyValTree f := by
      intro f hign hany
      rcases hany with ⟨id', w, hid', hpos⟩ | ⟨B, hB, w, hw, hpos⟩
      · simp only [State.pushAbsList_apply, State.erase_apply] at hid'
        cases heq : id' == .unnamed u <;> simp [heq] at hid'
        exact Or.inl ⟨id', w, hid', hpos⟩
      · simp only [State.pushAbsList, List.mem_append] at hB
        rcases hB with hold | hnew
        · exact Or.inr ⟨B, hold, w, hw, hpos⟩
        · exact Or.inl ⟨.unnamed u, v, hlook, ToAbs.treeSum_pos_imp hign hto hnew hw hpos⟩
    have hpush : ∀ f,
        ((∀ l, f (.lit l) = 0) ∧ (∀ τ, f (.bot τ) = 0) ∧
          (∀ σ τ, f (.sym σ τ) = 0) ∧ (∀ τ, f (.ignored τ) = 0) ∧
          (∀ ℓ, f (.borrowMut ℓ .unit) = 0)) →
        Ω₀.AnyValTree f → ((Ω₀.erase (.unnamed u)).pushAbsList As).AnyValTree f := by
      intro f h0 hany
      rcases hany with ⟨id', w, hid', hpos⟩ | ⟨B, hB, w, hw, hpos⟩
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [hlook] at hid'; injection hid' with hw; subst hw
          obtain ⟨A, hA, z, hz, hp⟩ := ToAbs.to_loan_exists h0 hto hpos
          exact Or.inr ⟨A, List.mem_append_right _ hA, z, hz, hp⟩
        · refine Or.inl ⟨id', w, ?_, hpos⟩
          simp [State.pushAbsList_apply, State.erase_apply, beq_false_of_ne heq, hid']
      · exact Or.inr ⟨B, List.mem_append_left _ hB, w, hw, hpos⟩
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
      have hls₀ := hΩ.borrowShrResHasLoan ℓ
        ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr (hpull _ (fun _ => rfl) hbsr))
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (hpush _ ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
          ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hls₀))
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      have hlm₀ := hΩ.borrowMutHasLoan ℓ
        ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hpull _ (fun _ => rfl) hbm))
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpush _ ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hlm₀))
  | @mergeAbs Ω₀ A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ _ _ hnoDupMut =>
    let Ω_rem := (Ω₀.removeAbs A₀.absId).removeAbs A₁.absId
    have hA₁_rem : (Ω₀.removeAbs A₀.absId).findAbs? A₁.absId = some A₁ := by
      rw [State.findAbs?_removeAbs_ne Ω₀ hne.symm, hA₁]
    have huniq₁_rem : (Ω₀.removeAbs A₀.absId).UniqueAbsAt A₁.absId := by
      have hle : ∀ As : List RegionAbs,
          (As.filter (fun B => B.absId != A₀.absId)).countP (fun B => B.absId == A₁.absId) ≤
          As.countP (fun B => B.absId == A₁.absId) := by
        intro As
        induction As with
        | nil => simp
        | cons B Bs ih =>
          simp only [List.filter_cons, List.countP_cons]
          split
          · simp only [List.countP_cons]; split <;> omega
          · split <;> omega
      exact Nat.le_trans (hle Ω₀.abs) huniq₁
    have hpull : ∀ f, (Ω_rem.pushAbs A).AnyValTree f → Ω₀.AnyValTree f := by
      intro f hany
      rcases State.AnyValTree.of_pushAbs_or hany with hrem | ⟨w, hw, hpos⟩
      · rcases hrem with hE | ⟨B, hB, w, hw, hpos⟩
        · exact Or.inl hE
        · simp only [Ω_rem, State.removeAbs, List.mem_filter] at hB
          exact Or.inr ⟨B, hB.1.1, w, hw, hpos⟩
      · rcases MergeAbs.vals_subset hmerge hw with hw₀ | hw₁
        · exact Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, w, hw₀, hpos⟩
        · exact Or.inr ⟨A₁, List.mem_of_find?_eq_some hA₁, w, hw₁, hpos⟩
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · have hls₀ := hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr)))
      rw [State.containsLoanShr_iff_anyValTree] at hls₀ ⊢
      rcases State.AnyValTree.to_removeAbs hA₀ huniq₀ hls₀ with h₁ | hA₀_pos
      · rcases State.AnyValTree.to_removeAbs hA₁_rem huniq₁_rem h₁ with hrem | hA₁_pos
        · exact State.AnyValTree.to_pushAbs A hrem
        · obtain ⟨w, hw, hpos⟩ := MergeAbs.preserves_fLoanShr hmerge (Or.inr hA₁_pos)
          exact Or.inr ⟨A, List.mem_append_right _ (List.mem_singleton.mpr rfl), w, hw, hpos⟩
      · obtain ⟨w, hw, hpos⟩ := MergeAbs.preserves_fLoanShr hmerge (Or.inl hA₀_pos)
        exact Or.inr ⟨A, List.mem_append_right _ (List.mem_singleton.mpr rfl), w, hw, hpos⟩
    · have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm)))
      rw [State.containsLoanMut_iff_anyValTree] at hlm₀
      rcases State.AnyValTree.to_removeAbs hA₀ huniq₀ hlm₀ with h₁ | ⟨u₀, hu₀, hpos₀⟩
      · rcases State.AnyValTree.to_removeAbs hA₁_rem huniq₁_rem h₁ with hrem | hA₁_pos
        · exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr (State.AnyValTree.to_pushAbs A hrem)
        · obtain ⟨w, hw, hpos⟩ := MergeAbs.preserves_right_fLoanMut hmerge hA₁_pos
          exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
            (Or.inr ⟨A, List.mem_append_right _ (List.mem_singleton.mpr rfl), w, hw, hpos⟩)
      · cases hAlm : A.containsLoanMut ℓ with
        | true =>
          exact Or.inr ⟨A, List.mem_append_right _ (List.mem_singleton.mpr rfl), hAlm⟩
        | false =>
          exfalso
          have hA₀_lm : A₀.containsLoanMut ℓ = Bool.true :=
            List.any_eq_true.mpr ⟨u₀, hu₀, (Val.containsLoanMut_iff_treeSum_pos ℓ u₀).mpr hpos₀⟩
          obtain ⟨hfresh_rem, hA_no⟩ := hnoDupMut ℓ hA₀_lm hAlm
          have hcon_r : (Ω_rem.pushAbs A).containsLoan ℓ := State.containsLoan_of_containsBorrowMut hbm
          rcases hcon_r with ⟨id', w, hid', hw⟩ | ⟨B, hB, hBw⟩
          · exact hfresh_rem (Or.inl ⟨id', w, hid', hw⟩)
          · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
            rcases hB with hold | rfl
            · exact hfresh_rem (Or.inr ⟨B, hold, hBw⟩)
            · rw [hA_no] at hBw; cases hBw
  | @clearAbs Ω₀ A hA hempty huniq =>
    have hpull : ∀ f, (Ω₀.removeAbs A.absId).AnyValTree f → Ω₀.AnyValTree f := by
      intro f hany
      rcases hany with hE | ⟨B, hB, w, hw, hpos⟩
      · exact Or.inl hE
      · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, w, hw, hpos⟩
    have hpush : ∀ f, Ω₀.AnyValTree f → (Ω₀.removeAbs A.absId).AnyValTree f := by
      intro f hany
      rcases State.AnyValTree.to_removeAbs hA huniq hany with hrem | ⟨u, hu, _⟩
      · exact hrem
      · rw [hempty] at hu; nomatch hu
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · have hls₀ := hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr)))
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (hpush _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hls₀))
    · have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm)))
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpush _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hlm₀))
  | @freshMutLoan Ω₀ Ω₁ h v ℓ₀ τ u hlook _ hupd hfreshAnon _ _ hnotInAbs =>
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω₀) hnotInAbs
    have hpush_loan : ∀ f, (f (.borrowMut ℓ₀ .unit) = 0) →
        Ω₀.AnyValTree f → (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ v)).AnyValTree f := by
      intro f hbm0 hany
      rcases State.AnyValTree.to_update hlook hupd huniq hany with h₁ | hv
      · exact State.AnyValTree.to_set_of_none _ hfreshAnon h₁
      · exact Or.inl ⟨.unnamed u, .borrowMut ℓ₀ v, State.set_self .., by simp [Val.treeSum, hbm0, hv]⟩
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
      have hbsr₀ : Ω₀.AnyValTree (fBorShrRes ℓ) := by
        rcases State.AnyValTree.of_set_or hbsr with h₁ | hpos
        · rcases State.AnyValTree.of_update hupd h₁ with h₀ | hm
          · exact h₀
          · simp [Val.treeSum, fBorShrRes] at hm
        · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hpos
          exact State.AnyValTree.of_lookup hlook hpos
      have hls₀ := hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₀)
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (hpush_loan _ rfl ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hls₀))
    · by_cases heq : ℓ = ℓ₀
      · subst heq
        have hlm₁ : Ω₁.AnyValTree (fLoanMut ℓ) :=
          State.AnyValTree.of_lookup (State.lookup_of_update hupd) (by simp [Val.treeSum, fLoanMut])
        exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none _ hfreshAnon hlm₁)
      · rw [State.containsBorrowMut_iff_anyValTree] at hbm
        have hbm₀ : Ω₀.AnyValTree (fBorMut ℓ) := by
          rcases State.AnyValTree.of_set_or hbm with h₁ | hpos
          · rcases State.AnyValTree.of_update hupd h₁ with h₀ | hm
            · exact h₀
            · simp [Val.treeSum, fBorMut] at hm
          · simp only [Val.treeSum, fBorMut, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
            exact State.AnyValTree.of_lookup hlook hpos
        have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₀)
        exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (hpush_loan _ rfl ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hlm₀))
  | @freshSharedLoan Ω₀ Ω₁ h v ℓ₀ hlook _ hupd _ huniq _ =>
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
      have hbsr₀ : Ω₀.AnyValTree (fBorShrRes ℓ) := by
        rcases State.AnyValTree.of_update hupd hbsr with h₀ | hv
        · exact h₀
        · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook hv
      have hls₀ := hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₀)
      rw [State.containsLoanShr_iff_anyValTree] at hls₀ ⊢
      exact State.AnyValTree.to_update_le hlook hupd huniq (by simp only [Val.treeSum]; omega) hls₀
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      have hbm₀ : Ω₀.AnyValTree (fBorMut ℓ) := by
        rcases State.AnyValTree.of_update hupd hbm with h₀ | hv
        · exact h₀
        · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hv
          exact State.AnyValTree.of_lookup hlook hv
      have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₀)
      rw [State.containsLoanMut_iff_anyValTree] at hlm₀ ⊢
      exact State.AnyValTree.to_update_le hlook hupd huniq (by simp only [Val.treeSum]; omega) hlm₀
  | @reborrowMutBorrow Ω₀ Ω₁ h ℓ₀ ℓ₁ v τ u hlook _ hupd hfreshAnon _ huniq =>
    have hpush_loan : ∀ f, (∀ ℓ', f (.borrowMut ℓ' .unit) = 0) →
        Ω₀.AnyValTree f → (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).AnyValTree f := by
      intro f hbm0 hany
      have h₁ := State.AnyValTree.to_update_le hlook hupd huniq
        (by simp [Val.treeSum, hbm0]) hany
      exact State.AnyValTree.to_set_of_none _ hfreshAnon h₁
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
      have hbsr₀ : Ω₀.AnyValTree (fBorShrRes ℓ) := by
        rcases State.AnyValTree.of_set_or hbsr with h₁ | hpos
        · rcases State.AnyValTree.of_update hupd h₁ with h₀ | hv
          · exact h₀
          · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hv
            exact State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fBorShrRes] using hv)
        · simp [Val.treeSum, fBorShrRes] at hpos
      have hls₀ := hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₀)
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (hpush_loan _ (fun _ => rfl) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hls₀))
    · by_cases heq₁ : ℓ = ℓ₁
      · subst heq₁
        exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (Or.inl ⟨.unnamed u, .borrowMut ℓ₀ (.loanMut ℓ τ), State.set_self ..,
            by simp [Val.treeSum, fLoanMut]⟩)
      · rw [State.containsBorrowMut_iff_anyValTree] at hbm
        have hbm₀ : Ω₀.AnyValTree (fBorMut ℓ) := by
          rcases State.AnyValTree.of_set_or hbm with h₁ | hpos
          · rcases State.AnyValTree.of_update hupd h₁ with h₀ | hv
            · exact h₀
            · simp only [Val.treeSum, fBorMut, beq_false_of_ne heq₁, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
              exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum, fBorMut]; omega)
          · simp only [Val.treeSum, fBorMut, Nat.add_zero] at hpos
            exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum, fBorMut]; omega)
        have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₀)
        exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (hpush_loan _ (fun _ => rfl) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hlm₀))
  | @freshSharedBorrow Ω₀ h ℓ₀ v u hlook hfreshAnon =>
    have hloan₀ : Ω₀.containsLoanShr ℓ₀ :=
      (State.containsLoanShr_iff_anyValTree _ ℓ₀).mpr
        (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
    have hwf_r : (Ω₀.set (.unnamed u) (.borrowShr ℓ₀)).WF := by
      refine hΩ.set_of_zero_counts (.unnamed u) (fun _ hw => by rw [hfreshAnon] at hw; cases hw)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      intro ℓ' hpos
      simp only [Val.treeSum, fBorShrRes] at hpos
      split at hpos
      · rename_i hEq; exact eq_of_beq hEq ▸ hloan₀
      · omega
    exact ⟨hwf_r.borrowShrResHasLoan, hwf_r.borrowMutHasLoan⟩
  | @reborrowSharedLoan Ω₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hlook hpart _ _ hupd _ hrew _ _ _ huniq hfreshSplits _ _ hrewSplits =>
    let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }
    have hA_mem : A_new ∈ (Ω₃.pushAbs A_new).abs :=
      List.mem_append_right _ (List.mem_singleton.mpr rfl)
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · by_cases h0 : ℓ = ℓ₀
      · subst h0
        exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (Or.inr ⟨A_new, hA_mem, .loanShr ℓ v_keep, by simp [A_new],
            by simp [Val.treeSum, fLoanShr]⟩)
      · by_cases h1 : ℓ = ℓ₁
        · subst h1
          have h₁ : Ω₁.AnyValTree (fLoanShr ℓ) :=
            State.AnyValTree.of_lookup (State.lookup_of_update hupd) (by simp [Val.treeSum, fLoanShr])
          have h₂ := hrewSplits.to_anyValTree (fun _ => rfl) (hrew.to_anyValTree (fun _ => rfl) (fun _ => rfl) h₁)
          exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (State.AnyValTree.to_pushAbs A_new h₂)
        · by_cases hsp : ∃ p ∈ splits, ℓ = p.2
          · obtain ⟨p, hp, rfl⟩ := hsp
            rcases hpart.split_has_loanShr hp with hvk | hvf
            · exact (State.containsLoanShr_iff_anyValTree _ p.2).mpr
                (Or.inr ⟨A_new, hA_mem, .loanShr ℓ₀ v_keep, by simp [A_new],
                  by simp only [Val.treeSum]; omega⟩)
            · have h₁ : Ω₁.AnyValTree (fLoanShr p.2) :=
                State.AnyValTree.of_lookup (State.lookup_of_update hupd)
                  (by simp only [Val.treeSum]; omega)
              have h₃ := hrewSplits.to_anyValTree (fun _ => rfl)
                (hrew.to_anyValTree (fun _ => rfl) (fun _ => rfl) h₁)
              exact (State.containsLoanShr_iff_anyValTree _ p.2).mpr (State.AnyValTree.to_pushAbs A_new h₃)
          · have hne_sp : ∀ p ∈ splits, ℓ ≠ p.2 := fun p hp heq => hsp ⟨p, hp, heq⟩
            rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
            have hbsr₀ : Ω₀.AnyValTree (fBorShrRes ℓ) := by
              rcases State.AnyValTree.of_pushAbs_or hbsr with h₃ | ⟨w, hw, hpos⟩
              · have h₂ := hrewSplits.fBorShrRes_imp hne_sp h₃
                rcases State.AnyValTree.of_update hupd (hrew.fBorShrRes_imp h1 h₂) with h₀ | hvf
                · exact h₀
                · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hvf
                  exact State.AnyValTree.of_lookup hlook (by
                    simp only [Val.treeSum, fBorShrRes, Nat.zero_add]
                    exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · simp [Val.treeSum, fBorShrRes, beq_false_of_ne h1] at hpos
                · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hpos
                  exact State.AnyValTree.of_lookup hlook (by
                    simp only [Val.treeSum, fBorShrRes, Nat.zero_add]
                    exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inl hpos))
            have hls₀ := (State.containsLoanShr_iff_anyValTree _ ℓ).mp
              (hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₀))
            rw [State.containsLoanShr_iff_anyValTree]
            rcases State.AnyValTree.to_update hlook hupd huniq hls₀ with h₁ | hv
            · exact State.AnyValTree.to_pushAbs A_new
                (hrewSplits.to_anyValTree (fun _ => rfl) (hrew.to_anyValTree (fun _ => rfl) (fun _ => rfl) h₁))
            · simp only [Val.treeSum, fLoanShr, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
              have hle := hpart.treeSum_le_add (fLoanShr ℓ)
              rcases (show 1 ≤ v_keep.treeSum (fLoanShr ℓ) ∨ 1 ≤ v_fresh.treeSum (fLoanShr ℓ) by omega) with hvk | hvf
              · exact Or.inr ⟨A_new, hA_mem, .loanShr ℓ₀ v_keep, by simp [A_new],
                  by simp only [Val.treeSum]; omega⟩
              · have h₁ : Ω₁.AnyValTree (fLoanShr ℓ) :=
                  State.AnyValTree.of_lookup (State.lookup_of_update hupd)
                    (by simp only [Val.treeSum]; omega)
                exact State.AnyValTree.to_pushAbs A_new
                  (hrewSplits.to_anyValTree (fun _ => rfl) (hrew.to_anyValTree (fun _ => rfl) (fun _ => rfl) h₁))
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      have hbm₀ : Ω₀.AnyValTree (fBorMut ℓ) := by
        rcases State.AnyValTree.of_pushAbs_or hbm with h₃ | ⟨w, hw, hpos⟩
        · have h₂ := hrewSplits.anyValTree_imp (fun _ => rfl) h₃
          rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp (fun _ => rfl) (fun _ => rfl) h₂) with h₀ | hvf
          · exact h₀
          · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hvf
            exact State.AnyValTree.of_lookup hlook (by
              simp only [Val.treeSum, fBorMut, Nat.zero_add]
              exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · simp [Val.treeSum, fBorMut] at hpos
          · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hpos
            exact State.AnyValTree.of_lookup hlook (by
              simp only [Val.treeSum, fBorMut, Nat.zero_add]
              exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inl hpos))
      have hlm₀ := (State.containsLoanMut_iff_anyValTree _ ℓ).mp
        (hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₀))
      have hv_z : v.treeSum (fLoanMut ℓ) = 0 := by
        have hcz := (sharedReborrowVal_countLoanMut_zero hpart ℓ).1
        cases ht : v.treeSum (fLoanMut ℓ) with
        | zero => rfl
        | succ _ =>
          have hp := (Val.containsLoanMut_iff_countLoanMut_pos (v := v) (ℓ := ℓ)).mp
            ((Val.containsLoanMut_iff_treeSum_pos ℓ v).mpr (by omega))
          omega
      have h₁ := State.AnyValTree.to_update_le hlook hupd huniq
        (by simp [Val.treeSum, fLoanMut, hv_z]) hlm₀
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.AnyValTree.to_pushAbs A_new
          (hrewSplits.to_anyValTree (fun _ => rfl) (hrew.to_anyValTree (fun _ => rfl) (fun _ => rfl) h₁)))
  | @absEndSharedLoan Ω₀ Ω₁ h ℓ₀ v _ hlook hnoBor hupd _ huniq =>
    have hpull : ∀ f, Ω₁.AnyValTree f → Ω₀.AnyValTree f := by
      intro f hany
      rcases State.AnyValTree.of_update hupd hany with h₀ | hv
      · exact h₀
      · exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum]; omega)
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · have hbsr₀ := (State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr))
      have hne : ℓ ≠ ℓ₀ := fun heq => hnoBor (heq ▸ hbsr₀)
      have hls₀ := (State.containsLoanShr_iff_anyValTree _ ℓ).mp (hΩ.borrowShrResHasLoan ℓ hbsr₀)
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (State.AnyValTree.to_update_le hlook hupd huniq
          (by simp [Val.treeSum, fLoanShr, beq_false_of_ne hne]) hls₀)
    · have hbm₀ := (State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm))
      have hlm₀ := (State.containsLoanMut_iff_anyValTree _ ℓ).mp (hΩ.borrowMutHasLoan ℓ hbm₀)
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.AnyValTree.to_update_le hlook hupd huniq (by simp [Val.treeSum, fLoanMut]) hlm₀)
  | @absEndDupSharedBorrow Ω₀ A ℓ₀ pre suf hA hvals _ huniq =>
    have hpull : ∀ f, (Ω₀.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)).AnyValTree f → Ω₀.AnyValTree f :=
      fun _ => State.AnyValTree.of_updateAbsVals hA fun u hu hpos => by
        rw [hvals]
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp | hb
          · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp), hpos⟩
          · simp only [List.mem_singleton] at hb; subst hb
            exact ⟨.borrowShr ℓ₀, List.mem_append_left _ (List.mem_append_right _ (by simp)), hpos⟩
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hpush : ∀ f, (∀ ℓ', f (.borrowShr ℓ') = 0) →
        Ω₀.AnyValTree f → (Ω₀.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)).AnyValTree f :=
      fun _ hbs => State.AnyValTree.to_updateAbsVals hA huniq fun u hu hpos => by
        rw [hvals] at hu
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp | hb
          · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp), hpos⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl <;> simp [Val.treeSum, hbs] at hpos
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · have hls₀ := hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr)))
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (hpush _ (fun _ => rfl) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hls₀))
    · have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm)))
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpush _ (fun _ => rfl) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hlm₀))
  | @reborrowSharedBorrow Ω₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hlook hpart _ _ hupd hrew _ _ huniq hfreshSplits _ _ hrewSplits =>
    let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }
    have hA_mem : A_new ∈ (Ω₃.pushAbs A_new).abs :=
      List.mem_append_right _ (List.mem_singleton.mpr rfl)
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · by_cases h0 : ℓ = ℓ₀
      · subst h0
        have h₁ : Ω₁.AnyValTree (fLoanShr ℓ) :=
          State.AnyValTree.of_lookup (State.lookup_of_update hupd) (by simp [Val.treeSum, fLoanShr])
        have h₂ := hrewSplits.to_anyValTree (fun _ => rfl) (hrew.to_anyValTree (fun _ => rfl) h₁)
        exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_pushAbs A_new h₂)
      · by_cases h1 : ℓ = ℓ₁
        · subst h1
          exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
            (Or.inr ⟨A_new, hA_mem, .loanShr ℓ v_fresh, by simp [A_new],
              by simp [Val.treeSum, fLoanShr]⟩)
        · by_cases hsp : ∃ p ∈ splits, ℓ = p.2
          · obtain ⟨p, hp, rfl⟩ := hsp
            rcases hpart.split_has_loanShr hp with hvk | hvf
            · have h₁ : Ω₁.AnyValTree (fLoanShr p.2) :=
                State.AnyValTree.of_lookup (State.lookup_of_update hupd)
                  (by simp only [Val.treeSum]; omega)
              have h₃ := hrewSplits.to_anyValTree (fun _ => rfl) (hrew.to_anyValTree (fun _ => rfl) h₁)
              exact (State.containsLoanShr_iff_anyValTree _ p.2).mpr (State.AnyValTree.to_pushAbs A_new h₃)
            · exact (State.containsLoanShr_iff_anyValTree _ p.2).mpr
                (Or.inr ⟨A_new, hA_mem, .loanShr ℓ₁ v_fresh, by simp [A_new],
                  by simp only [Val.treeSum]; omega⟩)
          · have hne_sp : ∀ p ∈ splits, ℓ ≠ p.2 := fun p hp heq => hsp ⟨p, hp, heq⟩
            rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
            have hbsr₀ : Ω₀.AnyValTree (fBorShrRes ℓ) := by
              rcases State.AnyValTree.of_pushAbs_or hbsr with h₃ | ⟨w, hw, hpos⟩
              · have h₂ := hrewSplits.fBorShrRes_imp hne_sp h₃
                rcases State.AnyValTree.of_update hupd (hrew.fBorShrRes_imp h1 h₂) with h₀ | hvk
                · exact h₀
                · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hvk
                  exact State.AnyValTree.of_lookup hlook (by
                    simp only [Val.treeSum, fBorShrRes, Nat.zero_add]
                    exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inl hvk))
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · simp [Val.treeSum, fBorShrRes, beq_false_of_ne h0] at hpos
                · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hpos
                  exact State.AnyValTree.of_lookup hlook (by
                    simp only [Val.treeSum, fBorShrRes, Nat.zero_add]
                    exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hpos))
            have hls₀ := (State.containsLoanShr_iff_anyValTree _ ℓ).mp
              (hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₀))
            rw [State.containsLoanShr_iff_anyValTree]
            rcases State.AnyValTree.to_update hlook hupd huniq hls₀ with h₁ | hv
            · exact State.AnyValTree.to_pushAbs A_new
                (hrewSplits.to_anyValTree (fun _ => rfl) (hrew.to_anyValTree (fun _ => rfl) h₁))
            · simp only [Val.treeSum, fLoanShr, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
              have hle := hpart.treeSum_le_add (fLoanShr ℓ)
              rcases (show 1 ≤ v_keep.treeSum (fLoanShr ℓ) ∨ 1 ≤ v_fresh.treeSum (fLoanShr ℓ) by omega) with hvk | hvf
              · have h₁ : Ω₁.AnyValTree (fLoanShr ℓ) :=
                  State.AnyValTree.of_lookup (State.lookup_of_update hupd)
                    (by simp only [Val.treeSum]; omega)
                exact State.AnyValTree.to_pushAbs A_new
                  (hrewSplits.to_anyValTree (fun _ => rfl) (hrew.to_anyValTree (fun _ => rfl) h₁))
              · exact Or.inr ⟨A_new, hA_mem, .loanShr ℓ₁ v_fresh, by simp [A_new],
                  by simp only [Val.treeSum]; omega⟩
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      have hbm₀ : Ω₀.AnyValTree (fBorMut ℓ) := by
        rcases State.AnyValTree.of_pushAbs_or hbm with h₃ | ⟨w, hw, hpos⟩
        · have h₂ := hrewSplits.anyValTree_imp (fun _ => rfl) h₃
          rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp (fun _ => rfl) h₂) with h₀ | hvk
          · exact h₀
          · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hvk
            exact State.AnyValTree.of_lookup hlook (by
              simp only [Val.treeSum, fBorMut, Nat.zero_add]
              exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inl hvk))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · simp [Val.treeSum, fBorMut] at hpos
          · simp only [Val.treeSum, fBorMut, Nat.zero_add] at hpos
            exact State.AnyValTree.of_lookup hlook (by
              simp only [Val.treeSum, fBorMut, Nat.zero_add]
              exact hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hpos))
      have hlm₀ := (State.containsLoanMut_iff_anyValTree _ ℓ).mp
        (hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₀))
      have hv_z : v.treeSum (fLoanMut ℓ) = 0 := by
        have hcz := (sharedReborrowVal_countLoanMut_zero hpart ℓ).1
        cases ht : v.treeSum (fLoanMut ℓ) with
        | zero => rfl
        | succ _ =>
          have hp := (Val.containsLoanMut_iff_countLoanMut_pos (v := v) (ℓ := ℓ)).mp
            ((Val.containsLoanMut_iff_treeSum_pos ℓ v).mpr (by omega))
          omega
      have h₁ := State.AnyValTree.to_update_le hlook hupd huniq
        (by simp [Val.treeSum, fLoanMut, hv_z]) hlm₀
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.AnyValTree.to_pushAbs A_new
          (hrewSplits.to_anyValTree (fun _ => rfl) (hrew.to_anyValTree (fun _ => rfl) h₁)))
  | @absClearValue Ω₀ A v pre suf hA hplain hvals huniq =>
    have hpull : ∀ f, (Ω₀.updateAbsVals A.absId (pre ++ suf)).AnyValTree f → Ω₀.AnyValTree f :=
      fun _ => State.AnyValTree.of_updateAbsVals hA fun u hu hpos => by
        rw [hvals]
        rcases List.mem_append.mp hu with hp | hs
        · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp), hpos⟩
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hpush : ∀ f,
        ((∀ l, f (.lit l) = 0) ∧ (∀ τ, f (.bot τ) = 0) ∧
          (∀ σ τ, f (.sym σ τ) = 0) ∧ (∀ τ, f (.ignored τ) = 0)) →
        Ω₀.AnyValTree f → (Ω₀.updateAbsVals A.absId (pre ++ suf)).AnyValTree f :=
      fun f h0 => State.AnyValTree.to_updateAbsVals hA huniq fun u hu hpos => by
        rw [hvals] at hu
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp | hv
          · exact ⟨u, List.mem_append_left _ hp, hpos⟩
          · simp only [List.mem_singleton] at hv; subst hv
            rw [Val.treeSum_zero_of_hasNoLoansOrBorrows h0 hplain] at hpos; omega
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · have hls₀ := hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr)))
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (hpush _ ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
          ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hls₀))
    · have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm)))
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpush _ ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hlm₀))
  | @absDeconstructPair Ω₀ A v₀ v₁ pre suf hA hvals _ _ huniq =>
    have hpull : ∀ f, (Ω₀.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).AnyValTree f → Ω₀.AnyValTree f :=
      fun _ => State.AnyValTree.of_updateAbsVals hA fun u hu hpos => by
        rw [hvals]
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp | hpair
          · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp), hpos⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
            rcases hpair with rfl | rfl
            · exact ⟨.pair u v₁, List.mem_append_left _ (List.mem_append_right _ (by simp)),
                by simp only [Val.treeSum]; omega⟩
            · exact ⟨.pair v₀ u, List.mem_append_left _ (List.mem_append_right _ (by simp)),
                by simp only [Val.treeSum]; omega⟩
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hpush : ∀ f, Ω₀.AnyValTree f → (Ω₀.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).AnyValTree f :=
      fun f => State.AnyValTree.to_updateAbsVals hA huniq fun u hu hpos => by
        rw [hvals] at hu
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp | hpair
          · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp), hpos⟩
          · simp only [List.mem_singleton] at hpair; subst hpair
            simp only [Val.treeSum] at hpos
            rcases (show 1 ≤ v₀.treeSum f ∨ 1 ≤ v₁.treeSum f by omega) with h₀ | h₁
            · exact ⟨v₀, List.mem_append_left _ (List.mem_append_right _ (by simp)), h₀⟩
            · exact ⟨v₁, List.mem_append_left _ (List.mem_append_right _ (by simp)), h₁⟩
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · have hls₀ := hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr)))
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (hpush _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hls₀))
    · have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm)))
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpush _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hlm₀))
  | @absDeconstructSum Ω₀ A w v τ pre suf hA hw hvals _ huniq =>
    have hpull : ∀ f, (Ω₀.updateAbsVals A.absId (pre ++ [v] ++ suf)).AnyValTree f → Ω₀.AnyValTree f :=
      fun _ => State.AnyValTree.of_updateAbsVals hA fun u hu hpos => by
        rw [hvals]
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp | hv
          · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp), hpos⟩
          · simp only [List.mem_singleton] at hv; subst hv
            refine ⟨w, List.mem_append_left _ (List.mem_append_right _ (by simp)), ?_⟩
            rcases hw with rfl | rfl <;> simpa [Val.treeSum] using hpos
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hpush : ∀ f, Ω₀.AnyValTree f → (Ω₀.updateAbsVals A.absId (pre ++ [v] ++ suf)).AnyValTree f :=
      fun _ => State.AnyValTree.to_updateAbsVals hA huniq fun u hu hpos => by
        rw [hvals] at hu
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp | hw'
          · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp), hpos⟩
          · simp only [List.mem_singleton] at hw'; subst hw'
            refine ⟨v, List.mem_append_left _ (List.mem_append_right _ (by simp)), ?_⟩
            rcases hw with rfl | rfl <;> simpa [Val.treeSum] using hpos
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · have hls₀ := hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr)))
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (hpush _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hls₀))
    · have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm)))
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpush _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hlm₀))
  | @anonValue Ω₀ u v hfreshAnon hclear =>
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · have hbsr₀ : Ω₀.containsBorrowShrRes ℓ := by
        rcases hbsr with ⟨id', w, hid', hc⟩ | hA
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [State.set_self] at hid'; cases hid'
            have h0 := Val.containsLoan_false_of_isAnonClearable hclear ℓ
            rw [Val.containsBorrowShrRes_imp_containsLoan hc] at h0; cases h0
          · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
        · exact Or.inr hA
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (State.AnyValTree.to_set_of_none v hfreshAnon
          ((State.containsLoanShr_iff_anyValTree _ ℓ).mp (hΩ.borrowShrResHasLoan ℓ hbsr₀)))
    · have hbm₀ : Ω₀.containsBorrowMut ℓ := by
        rcases hbm with ⟨id', w, hid', hc⟩ | hA
        · by_cases heq : id' = .unnamed u
          · subst heq; rw [State.set_self] at hid'; cases hid'
            have h0 := Val.containsLoan_false_of_isAnonClearable hclear ℓ
            rw [Val.containsLoan_of_containsBorrowMut hc] at h0; cases h0
          · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
        · exact Or.inr hA
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.AnyValTree.to_set_of_none v hfreshAnon
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp (hΩ.borrowMutHasLoan ℓ hbm₀)))
  | @absPerm Ω₀ A vals' hA hperm huniq =>
    have hpull : ∀ f, (Ω₀.updateAbsVals A.absId vals').AnyValTree f → Ω₀.AnyValTree f :=
      fun _ => State.AnyValTree.of_updateAbsVals hA fun u hu hpos => ⟨u, hperm.symm.subset hu, hpos⟩
    have hpush : ∀ f, Ω₀.AnyValTree f → (Ω₀.updateAbsVals A.absId vals').AnyValTree f :=
      fun _ => State.AnyValTree.to_updateAbsVals hA huniq fun u hu hpos => ⟨u, hperm.subset hu, hpos⟩
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · have hls₀ := hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr)))
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (hpush _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hls₀))
    · have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm)))
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpush _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hlm₀))
  | @substLoan Ω₀ ℓ_new ℓ_old _ _ =>
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · rcases State.substLoan_containsBorrowShrRes_imp hbsr with ⟨rfl, hbsr_old⟩ | ⟨hne, hbsr_l⟩
      · simpa using State.containsLoanShr_substLoan (ℓ_new := ℓ) (ℓ_old := ℓ_old)
          (hΩ.borrowShrResHasLoan ℓ_old hbsr_old)
      · simpa [beq_false_of_ne hne] using State.containsLoanShr_substLoan (ℓ_new := ℓ_new) (ℓ_old := ℓ_old)
          (hΩ.borrowShrResHasLoan ℓ hbsr_l)
    · rcases State.substLoan_containsBorrowMut_imp hbm with ⟨rfl, hbm_old⟩ | ⟨hne, hbm_l⟩
      · simpa using State.containsLoanMut_substLoan (ℓ_new := ℓ) (ℓ_old := ℓ_old)
          (hΩ.borrowMutHasLoan ℓ_old hbm_old)
      · simpa [beq_false_of_ne hne] using State.containsLoanMut_substLoan (ℓ_new := ℓ_new) (ℓ_old := ℓ_old)
          (hΩ.borrowMutHasLoan ℓ hbm_l)

theorem StateRel.preserves_borrowShrResHasLoan {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hΩ : Ω_l.WF) : Ω_r.BorrowShrResHasLoan :=
  (hrel.preserves_borrowHasLoan hΩ).1

theorem StateRel.preserves_borrowMutHasLoan {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hΩ : Ω_l.WF) : Ω_r.BorrowMutHasLoan :=
  (hrel.preserves_borrowHasLoan hΩ).2

/-- Forward preservation of `State.WF` under refinement `StateRel`. -/
theorem StateRel.preserves_wf {Ω_l Ω_r : State}
    (hrel : StateRel Ω_l Ω_r) (hΩ : Ω_l.WF) : Ω_r.WF :=
  ⟨hrel.preserves_allUniqueAbs hΩ.allUniqueAbs,
   hrel.preserves_noMixedLoans hΩ.noMixedLoans,
   hrel.preserves_uniqueSym hΩ.uniqueSym,
   hrel.preserves_uniqueLoanMut hΩ.uniqueLoanMut,
   hrel.preserves_uniqueBorrowMut hΩ.uniqueBorrowMut,
   hrel.preserves_borrowShrResHasLoan hΩ,
   hrel.preserves_borrowMutHasLoan hΩ,
   hrel.preserves_noStackedLoanShr hΩ.noStackedLoanShr,
   hrel.preserves_envIsEnvVal hΩ.envIsEnvVal⟩

/-! ## 6. Preservation Across Operational Semantics -/


theorem Val.treeSum_fLoanShr_of_canEndMutBor {v : Val} (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanShr ℓ) = 0 := by
  induction v with
  | lit _ | bot _ | borrowShr _ | sym _ _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowRes _ | ignored _ => cases hv
  | left u _ ih | right u _ ih | borrowMut _ u ih =>
    have hcan : u.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
    simp only [treeSum, fLoanShr, Nat.zero_add, ih hcan]
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at hv
    simp only [treeSum, ih₀ hv.1, ih₁ hv.2, Nat.add_zero]

theorem Val.treeSum_fLoanMut_of_canEndMutBor {v : Val} (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanMut ℓ) = 0 := by
  induction v with
  | lit _ | bot _ | borrowShr _ | sym _ _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowRes _ | ignored _ => cases hv
  | left u _ ih | right u _ ih | borrowMut _ u ih =>
    have hcan : u.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
    simp only [treeSum, fLoanMut, Nat.zero_add, ih hcan]
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at hv
    simp only [treeSum, ih₀ hv.1, ih₁ hv.2, Nat.add_zero]

theorem Val.treeSum_loanMut_eq (ℓ : Loan) (u : Val) :
    u.treeSum (fLoanMut ℓ) = u.countLoanMut ℓ := by
  induction u <;> simp_all [Val.treeSum, fLoanMut, Val.countLoanMut]

theorem Val.countLoanMut_of_canEndMutBor {v : Val} (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 :=
  (Val.treeSum_loanMut_eq ℓ v).symm.trans (Val.treeSum_fLoanMut_of_canEndMutBor hv ℓ)

theorem Val.canEndMutBor_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.canEndMutBor = Bool.true := by
  induction v with
  | lit _ | borrowShr _ | sym _ _ => rfl
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ | ignored _ => cases h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canTakeMutBor, Val.canEndMutBor, Bool.and_eq_true] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2⟩

theorem Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor {v : Val}
    (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanShr ℓ) = 0 :=
  Val.treeSum_fLoanShr_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor h) ℓ

theorem Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor {v : Val}
    (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanMut ℓ) = 0 :=
  Val.treeSum_fLoanMut_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor h) ℓ

theorem Val.countLoanMut_eq_zero_of_canTakeMutBor {v : Val}
    (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 :=
  Val.countLoanMut_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor h) ℓ

theorem Val.treeSum_fBorMut_borrowMut (ℓ : Loan) (v : Val) (ℓ' : Loan) :
    v.treeSum (fBorMut ℓ') ≤ (Val.borrowMut ℓ v).treeSum (fBorMut ℓ') := by
  simp only [Val.treeSum]
  exact Nat.le_add_left _ _

theorem Val.treeSum_loanShr_ge (f : Val → Nat) (ℓ : Loan) (v : Val) :
    v.treeSum f ≤ (Val.loanShr ℓ v).treeSum f := by
  simp only [Val.treeSum]
  exact Nat.le_add_left _ _

theorem AtMostOneOf.of_relocate_seq {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ Ω' : State} {h_src h_dst : Hole} {u_src u_dst w_src w_dst : Val}
    (hamo : AtMostOneOf cnt Ω)
    (hlook_src : Ω.lookup h_src = some u_src)
    (hlook_dst₁ : Ω₁.lookup h_dst = some u_dst)
    (hupd₁ : Ω.update h_src w_src = some Ω₁)
    (hupd₂ : Ω₁.update h_dst w_dst = some Ω')
    (huniq_src : h_src.UniqueAbsIn Ω)
    (huniq_dst₁ : h_dst.UniqueAbsIn Ω₁)
    (hw_src : cnt w_src = 0)
    (hu_dst : cnt u_dst = 0)
    (hw_dst : cnt w_dst ≤ cnt u_src) :
    AtMostOneOf cnt Ω' := by
  cases hcu : cnt u_src with
  | zero =>
    have h_s := hamo.of_update_le hadd hlook_src hupd₁ huniq_src (by omega)
    exact h_s.of_update_le hadd hlook_dst₁ hupd₂ huniq_dst₁ (by omega)
  | succ n =>
    obtain ⟨hu1, hz_s⟩ := hamo.zero_of_update_pos hadd hlook_src hupd₁ huniq_src (by omega) hw_src
    exact AtMostOneOf.of_zero_update hadd hz_s hlook_dst₁ hupd₂ huniq_dst₁ (by omega)

theorem ReleaseAbsVals.abs_eq {Ω Ω' : State} {vs : List Val} (hrel : ReleaseAbsVals Ω vs Ω') :
    Ω'.abs = Ω.abs := by
  induction hrel with
  | nil => rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ ih => exact ih
  | mutBorrow _ _ _ _ _ _ ih => exact ih

theorem ReleaseAbsVals.not_containsLoanShr {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan} (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ Ω'.containsLoanShr ℓ := by
  induction hrel with
  | nil => exact hno
  | plain _ _ ih => exact ih hno
  | @sharedBorrow Ω_i _ ℓ₀ rest u hfresh _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon _ _ _ _ _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem ReleaseAbsVals.not_containsLoanMut {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan} (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ Ω'.containsLoanMut ℓ := by
  induction hrel with
  | nil => exact hno
  | plain _ _ ih => exact ih hno
  | @sharedBorrow Ω_i _ ℓ₀ rest u hfresh _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon _ _ _ _ _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem ReleaseAbsVals.not_containsBorrowMut {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan} (hno : ¬ Ω.containsBorrowMut ℓ)
    (hvs : ∀ w ∈ vs, w.containsBorrowMut ℓ = Bool.false) :
    ¬ Ω'.containsBorrowMut ℓ := by
  induction hrel with
  | nil => exact hno
  | @plain _ _ v rest hplain _ ih =>
    apply ih hno (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
  | @sharedBorrow Ω_i _ ℓ₀ rest u hfresh _ ih =>
    apply ih
    · rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
      · by_cases hEq : id' = .unnamed u
        · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
          subst hid'; cases hcon
        · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
      · exact hno (Or.inr ⟨A, hA, hcon⟩)
    · intro w hw
      exact hvs w (List.mem_cons_of_mem _ hw)
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon _ _ _ _ _ ih =>
    have hhead : (Val.borrowMut ℓ₀ v').containsBorrowMut ℓ = Bool.false :=
      hvs _ (by simp)
    have hne : ℓ ≠ ℓ₀ := by
      intro heq
      subst heq
      simp [Val.containsBorrowMut] at hhead
    have hbeq : (ℓ == ℓ₀) = Bool.false := beq_false_of_ne hne
    apply ih
    · rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
      · by_cases hEq : id' = .unnamed u
        · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
          subst hid'
          simp [Val.containsBorrowMut, hbeq] at hcon
        · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
      · exact hno (Or.inr ⟨A, hA, hcon⟩)
    · intro w hw
      exact hvs w (List.mem_cons_of_mem _ hw)

theorem ReleaseAbsVals.preserves_atMostOneSym {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (σ' : SymId) (hamo : AtMostOneOf (Val.countSym σ') Ω) :
    AtMostOneOf (Val.countSym σ') Ω' := by
  induction hrel with
  | nil => exact hamo
  | plain _ _ ih => exact ih hamo
  | @sharedBorrow Ω_i _ ℓ₀ rest u hfresh _ ih =>
    apply ih
    exact AtMostOneOf.of_set_zero_general hamo (.unnamed u) (by simp [Val.countSym])
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon hfreshSym _ _ _ _ ih =>
    apply ih
    by_cases hEq : σ' = σ
    · subst hEq
      have hz := isZeroOf_countSym_of_freshSym hfreshSym
      exact AtMostOneOf.of_zero_set hz (.unnamed u) (by simp [Val.countSym])
    · have hzero : (Val.borrowMut ℓ₀ (.sym σ τ)).countSym σ' = 0 := by
        simp [Val.countSym, beq_false_of_ne hEq]
      exact AtMostOneOf.of_set_zero_general hamo (.unnamed u) hzero

theorem Val.containsLoan_eq_false_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false :=
  Val.containsLoan_false_of_hasNoLoansOrBorrows h ℓ

theorem Val.containsBorrowMut_eq_false_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsBorrowMut ℓ = Bool.false := by
  cases hb : v.containsBorrowMut ℓ
  · rfl
  · rw [Val.containsLoan_of_containsBorrowMut hb] at h; cases h

theorem Val.countBorrowMut_of_hasNoLoansOrBorrows {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.countBorrowMut ℓ = 0 :=
  Val.countBorrowMut_eq_zero_of_containsBorrowMut_false
    (Val.containsBorrowMut_eq_false_of_containsLoan_false
      (Val.containsLoan_eq_false_of_hasNoLoansOrBorrows h ℓ))

theorem ReleaseAbsVals.preserves_atMostOneBorrowMut_of_zero_sum {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countBorrowMut ℓ) Ω)
    (hzero : listSumCnt (Val.countBorrowMut ℓ) vs = 0) :
    AtMostOneOf (Val.countBorrowMut ℓ) Ω' := by
  induction hrel with
  | nil => exact hamo
  | @plain _ _ v rest hplain _ ih =>
    have hv_z := Val.countBorrowMut_of_hasNoLoansOrBorrows hplain ℓ
    apply ih hamo
    simp [listSumCnt, hv_z] at hzero ⊢
    exact hzero
  | @sharedBorrow Ω_i _ ℓ₀ rest u hfresh _ ih =>
    apply ih
    · exact AtMostOneOf.of_set_zero_general hamo (.unnamed u) (by simp [Val.countBorrowMut])
    · simpa [listSumCnt, Val.countBorrowMut] using hzero
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon _ _ _ _ hv' ih =>
    have hv'_z := Val.countBorrowMut_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ
    have hne : ℓ ≠ ℓ₀ := by
      intro heq
      subst heq
      simp [listSumCnt, Val.countBorrowMut] at hzero
    have hzero_w : (Val.borrowMut ℓ₀ (.sym σ τ)).countBorrowMut ℓ = 0 := by
      simp [Val.countBorrowMut, beq_false_of_ne hne]
    apply ih
    · exact AtMostOneOf.of_set_zero_general hamo (.unnamed u) hzero_w
    · simpa [listSumCnt, Val.countBorrowMut, beq_false_of_ne hne, hv'_z] using hzero

theorem ReleaseAbsVals.preserves_atMostOneBorrowMut_of_zero {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan}
    (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω)
    (hsum : listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1) :
    AtMostOneOf (Val.countBorrowMut ℓ) Ω' := by
  induction hrel with
  | nil => exact AtMostOneOf.of_zero hz
  | @plain _ _ v rest hplain _ ih =>
    have hv_z := Val.countBorrowMut_of_hasNoLoansOrBorrows hplain ℓ
    apply ih hz
    simpa [listSumCnt, hv_z] using hsum
  | @sharedBorrow Ω_i _ ℓ₀ rest u hfresh _ ih =>
    have hz_set : IsZeroOf (Val.countBorrowMut ℓ) (Ω_i.set (.unnamed u) (.borrowShr ℓ₀)) := by
      refine ⟨fun id v hg => ?_, by simp [State.set_abs, hz.2]⟩
      by_cases heq : id = .unnamed u
      · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv
        simp [Val.countBorrowMut]
      · rw [State.set_ne _ _ heq] at hg; exact hz.1 id v hg
    apply ih hz_set
    simpa [listSumCnt, Val.countBorrowMut] using hsum
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon _ _ _ _ hv' ih =>
    have hv'_z := Val.countBorrowMut_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ
    by_cases hEq : ℓ = ℓ₀
    · subst hEq
      have hrest_zero : listSumCnt (Val.countBorrowMut ℓ) rest = 0 := by
        unfold listSumCnt at hsum ⊢
        simp [Val.countBorrowMut, hv'_z] at hsum
        omega
      have hw_le : (Val.borrowMut ℓ (.sym σ τ)).countBorrowMut ℓ ≤ 1 := by
        simp [Val.countBorrowMut]
      have hamo_set : AtMostOneOf (Val.countBorrowMut ℓ) (Ω_i.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) :=
        AtMostOneOf.of_zero_set hz (.unnamed u) hw_le
      exact ReleaseAbsVals.preserves_atMostOneBorrowMut_of_zero_sum ‹_› hamo_set hrest_zero
    · have hne : (ℓ == ℓ₀) = Bool.false := beq_false_of_ne hEq
      have hz_set : IsZeroOf (Val.countBorrowMut ℓ) (Ω_i.set (.unnamed u) (.borrowMut ℓ₀ (.sym σ τ))) := by
        refine ⟨fun id v hg => ?_, by simp [State.set_abs, hz.2]⟩
        by_cases heq : id = .unnamed u
        · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv
          simp [Val.countBorrowMut, hne]
        · rw [State.set_ne _ _ heq] at hg; exact hz.1 id v hg
      have hrest_le : listSumCnt (Val.countBorrowMut ℓ) rest ≤ 1 := by
        simp [listSumCnt, Val.countBorrowMut, hne, hv'_z] at hsum
        exact hsum
      exact ih hz_set hrest_le

theorem ReleaseAbsVals.preserves_atMostOneLoanMut {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (ℓ : Loan) (hamo : AtMostOneOf (Val.countLoanMut ℓ) Ω) :
    AtMostOneOf (Val.countLoanMut ℓ) Ω' := by
  induction hrel with
  | nil => exact hamo
  | plain _ _ ih => exact ih hamo
  | sharedBorrow _ _ ih =>
    apply ih
    exact AtMostOneOf.of_set_zero_general hamo (.unnamed _) (by simp [Val.countLoanMut])
  | mutBorrow _ _ _ _ _ _ ih =>
    apply ih
    exact AtMostOneOf.of_set_zero_general hamo (.unnamed _) (by simp [Val.countLoanMut])

private theorem not_containsBorrowMut_of_isZeroOf {Ω : State} {ℓ : Loan}
    (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω) : ¬ Ω.containsBorrowMut ℓ := by
  rintro (⟨id, u, hg, hcon⟩ | ⟨B, hB, hcon⟩)
  · have hp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hcon
    have := hz.1 id u hg
    omega
  · simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hcon
    obtain ⟨u, hu, hcon⟩ := hcon
    have hp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hcon
    have hBz : listSumCnt (Val.countBorrowMut ℓ) B.vals = 0 :=
      list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map_of_mem hB)
    have huz : u.countBorrowMut ℓ = 0 :=
      list_sum_eq_zero_iff.mp hBz _ (List.mem_map_of_mem hu)
    omega

private theorem Val.treeSum_loans_zero_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanShr ℓ) = 0 ∧ v.treeSum (fLoanMut ℓ) = 0 := by
  have hc := Val.containsLoan_false_of_hasNoLoansOrBorrows h ℓ
  refine ⟨?_, ?_⟩
  · cases hs : v.containsLoanShr ℓ
    · cases ht : v.treeSum (fLoanShr ℓ) with
      | zero => rfl
      | succ _ => rw [(Val.containsLoanShr_iff_treeSum_pos ℓ v).mpr (by omega)] at hs; cases hs
    · rw [Val.containsLoan_of_containsLoanShr hs] at hc; cases hc
  · cases hm : v.containsLoanMut ℓ
    · cases ht : v.treeSum (fLoanMut ℓ) with
      | zero => rfl
      | succ _ => rw [(Val.containsLoanMut_iff_treeSum_pos ℓ v).mpr (by omega)] at hm; cases hm
    · rw [Val.containsLoan_of_containsLoanMut hm] at hc; cases hc

private theorem ReleaseAbsVals.to_anyValTree {f : Val → Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (hany : Ω.AnyValTree f) : Ω'.AnyValTree f := by
  induction hrel with
  | nil => exact hany
  | plain _ _ ih => exact ih hany
  | sharedBorrow hfresh _ ih => exact ih (State.AnyValTree.to_set_of_none _ hfresh hany)
  | mutBorrow hfreshAnon _ _ _ _ _ ih => exact ih (State.AnyValTree.to_set_of_none _ hfreshAnon hany)

private theorem ReleaseAbsVals.vals_treeSum_loans_zero {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (ℓ : Loan) :
    ∀ u ∈ vs, u.treeSum (fLoanShr ℓ) = 0 ∧ u.treeSum (fLoanMut ℓ) = 0 := by
  induction hrel with
  | nil => intro _ h; nomatch h
  | @plain _ _ v _ hplain _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact Val.treeSum_loans_zero_of_hasNoLoansOrBorrows hplain ℓ
    · exact ih u hmem
  | @sharedBorrow _ _ _ _ _ _ _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact ⟨rfl, rfl⟩
    · exact ih u hmem
  | @mutBorrow _ _ _ v' _ _ _ _ _ _ _ _ _ hv' ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · obtain ⟨hs, hm⟩ := Val.treeSum_loans_zero_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ
      exact ⟨by simpa [Val.treeSum, fLoanShr] using hs,
             by simpa [Val.treeSum, fLoanMut] using hm⟩
    · exact ih u hmem

private theorem ReleaseAbsVals.fBorShrRes_imp {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan}
    (hany : Ω'.AnyValTree (fBorShrRes ℓ)) :
    Ω.AnyValTree (fBorShrRes ℓ) ∨ ∃ u ∈ vs, 1 ≤ u.treeSum (fBorShrRes ℓ) := by
  induction hrel with
  | nil => exact Or.inl hany
  | plain _ _ ih =>
    rcases ih hany with h₀ | ⟨u, hu, hp⟩
    · exact Or.inl h₀
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hp⟩
  | @sharedBorrow _ _ ℓ₀ _ _ _ _ ih =>
    rcases ih hany with hset | ⟨u, hu, hp⟩
    · rcases State.AnyValTree.of_set_or hset with h₀ | hp
      · exact Or.inl h₀
      · exact Or.inr ⟨.borrowShr ℓ₀, by simp, hp⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hp⟩
  | @mutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hany with hset | ⟨u, hu, hp⟩
    · rcases State.AnyValTree.of_set_or hset with h₀ | hp
      · exact Or.inl h₀
      · simp [Val.treeSum, fBorShrRes] at hp
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hp⟩

theorem ReleaseAbsVals.preserves_noStackedLoanShr {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (h : Ω.NoStackedLoanShr) : Ω'.NoStackedLoanShr := by
  induction hrel with
  | nil => exact h
  | plain _ _ ih => exact ih h
  | sharedBorrow _ _ ih => exact ih (h.set (.unnamed _) rfl)
  | mutBorrow _ _ _ _ _ _ ih => exact ih (h.set (.unnamed _) rfl)

theorem ReleaseAbsVals.preserves_envIsEnvVal {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (h : Ω.EnvIsEnvVal) : Ω'.EnvIsEnvVal := by
  induction hrel with
  | nil => exact h
  | plain _ _ ih => exact ih h
  | sharedBorrow _ _ ih => exact ih (h.set (.unnamed _) rfl)
  | mutBorrow _ _ _ _ _ _ ih => exact ih (h.set (.unnamed _) rfl)

theorem ResolvePlace.ne_step_loanShr_of_mut {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω .mut p h) : ∀ h', h ≠ .step h' .loanShr := by
  rintro h' rfl
  cases hres

/-- State reorganization `Reorg` preserves `State.WF`. -/
theorem Reorg.preserves_wf {m : SymMode} {Ω Ω' : State}
    (hΩ : Ω.WF) (hreorg : Reorg m Ω Ω') : Ω'.WF := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain huniq =>
    rename_i Ω Ω₁ Ω' h_loan h_borrow ℓ τ v
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [State.abs_map_absId_update hupd₂, State.abs_map_absId_update hupd₁]
      exact hΩ.allUniqueAbs
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
        · have hln := hloan
          rw [State.lookup_append hbor, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hv_look : v.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    have hlook_loan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁, hloan]
    have huniq_loan₁ : h_loan.UniqueAbsIn Ω₁ := huniq.of_update hupd₁
    have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ' hshr
      rw [State.containsLoanShr_iff_anyValTree] at hshr
      rcases State.AnyValTree.of_update hupd₂ hshr with hshr₁ | hshr_v
      · rcases State.AnyValTree.of_update hupd₁ hshr₁ with hshr_Ω | hshr_bot
        · obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' ((State.containsLoanShr_iff_anyValTree _ _).mpr hshr_Ω)
          refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
          · rw [State.containsLoanMut_iff_anyValTree] at hlm'
            rcases State.AnyValTree.of_update hupd₂ hlm' with hlm₁ | hlm_v
            · rcases State.AnyValTree.of_update hupd₁ hlm₁ with hlm_Ω | hlm_bot
              · exact hlm ((State.containsLoanMut_iff_anyValTree _ _).mpr hlm_Ω)
              · simp [Val.treeSum, fLoanMut] at hlm_bot
            · rw [Val.treeSum_fLoanMut_of_canEndMutBor hvalid] at hlm_v; omega
          · rw [State.containsBorrowMut_iff_anyValTree] at hbm'
            rcases State.AnyValTree.of_update hupd₂ hbm' with hbm₁ | hbm_v
            · rcases State.AnyValTree.of_update hupd₁ hbm₁ with hbm_Ω | hbm_bot
              · exact hbm ((State.containsBorrowMut_iff_anyValTree _ _).mpr hbm_Ω)
              · simp [Val.treeSum, fBorMut] at hbm_bot
            · apply hbm
              rw [State.containsBorrowMut_iff_anyValTree]
              exact State.AnyValTree.of_lookup hbor (by
                have := Val.treeSum_fBorMut_borrowMut ℓ v ℓ'
                omega)
        · simp [Val.treeSum, fLoanShr] at hshr_bot
      · rw [Val.treeSum_fLoanShr_of_canEndMutBor hvalid] at hshr_v; omega
    have h_sym : Ω'.UniqueSym := by
      intro σ
      rw [atMostOneSym_iff]
      have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
      have hadd := valStepAdditive_countSym σ
      have hu_dst : (Val.loanMut ℓ τ).countSym σ = 0 := rfl
      have hw_dst : v.countSym σ ≤ (Val.borrowMut ℓ v).countSym σ := by simp [Val.countSym]
      exact AtMostOneOf.of_relocate_seq hadd hamo hbor hlook_loan₁ hupd₁ hupd₂ huniq_bor huniq_loan₁ (hadd.bot_zero _) hu_dst hw_dst
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      have hamo := (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')
      have hadd := valStepAdditive_countLoanMut ℓ'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        have hv_z : v.countLoanMut ℓ' = 0 := Val.countLoanMut_of_canEndMutBor hvalid ℓ'
        have h₁ := hamo.of_update_le hadd hbor hupd₁ huniq_bor (by simp [Val.countLoanMut, hv_z])
        have h₂ := h₁.of_update_le hadd hlook_loan₁ hupd₂ huniq_loan₁ (by simp [Val.countLoanMut, hv_z])
        exact h₂
      · have hu_dst : (Val.loanMut ℓ τ).countLoanMut ℓ' = 0 := by
          simp [Val.countLoanMut, beq_false_of_ne hEq]
        have hw_dst : v.countLoanMut ℓ' ≤ (Val.borrowMut ℓ v).countLoanMut ℓ' := by simp [Val.countLoanMut]
        exact AtMostOneOf.of_relocate_seq hadd hamo hbor hlook_loan₁ hupd₁ hupd₂ huniq_bor huniq_loan₁ (hadd.bot_zero _) hu_dst hw_dst
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')
      have hadd := valStepAdditive_countBorrowMut ℓ'
      have hu_dst : (Val.loanMut ℓ τ).countBorrowMut ℓ' = 0 := rfl
      have hw_dst : v.countBorrowMut ℓ' ≤ (Val.borrowMut ℓ v).countBorrowMut ℓ' := by
        simp only [Val.countBorrowMut]
        split <;> omega
      exact AtMostOneOf.of_relocate_seq hadd hamo hbor hlook_loan₁ hupd₁ hupd₂ huniq_bor huniq_loan₁ (hadd.bot_zero _) hu_dst hw_dst
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      have hbsr_Ω : Ω.containsBorrowShrRes ℓ' := by
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
        rcases State.AnyValTree.of_update hupd₂ hbsr' with h₁ | hv
        · rcases State.AnyValTree.of_update hupd₁ h₁ with h₀ | hbot
          · exact h₀
          · simp [Val.treeSum, fBorShrRes] at hbot
        · exact State.AnyValTree.of_lookup hbor
            (by simp only [Val.treeSum, fBorShrRes, Nat.zero_add]; exact hv)
      have hls_Ω := hΩ.borrowShrResHasLoan ℓ' hbsr_Ω
      rw [State.containsLoanShr_iff_anyValTree] at hls_Ω ⊢
      have hls₁ := State.AnyValTree.to_update_le hbor hupd₁ huniq_bor
        (by simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_of_canEndMutBor hvalid ℓ']) hls_Ω
      exact State.AnyValTree.to_update_le hlook_loan₁ hupd₂ huniq_loan₁
        (by simp [Val.treeSum, fLoanShr]) hls₁
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        have hadd := valStepAdditive_countBorrowMut ℓ'
        have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')
        obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hbor hupd₁ huniq_bor
          (by simp [Val.countBorrowMut]) rfl
        have hv_z : v.countBorrowMut ℓ' = 0 := by
          simp [Val.countBorrowMut] at hu1; omega
        have hz' := hz₁.of_update_zero hadd hlook_loan₁ hupd₂ huniq_loan₁ hv_z
        exact absurd hbm' (not_containsBorrowMut_of_isZeroOf hz')
      · have hbm_Ω : Ω.containsBorrowMut ℓ' := by
          rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
          rcases State.AnyValTree.of_update hupd₂ hbm' with h₁ | hv
          · rcases State.AnyValTree.of_update hupd₁ h₁ with h₀ | hbot
            · exact h₀
            · simp [Val.treeSum, fBorMut] at hbot
          · exact State.AnyValTree.of_lookup hbor (by
              have := Val.treeSum_fBorMut_borrowMut ℓ v ℓ'
              omega)
        have hlm_Ω := hΩ.borrowMutHasLoan ℓ' hbm_Ω
        rw [State.containsLoanMut_iff_anyValTree] at hlm_Ω ⊢
        have hlm₁ := State.AnyValTree.to_update_le hbor hupd₁ huniq_bor
          (by simp [Val.treeSum, fLoanMut, Val.treeSum_fLoanMut_of_canEndMutBor hvalid ℓ']) hlm_Ω
        exact State.AnyValTree.to_update_le hlook_loan₁ hupd₂ huniq_loan₁
          (by simp [Val.treeSum, fLoanMut, beq_false_of_ne hEq]) hlm₁
    obtain ⟨hv_out, hv_ns⟩ := Val.noStackedLoanShr_of_treeSum_fLoanShr_zero (Val.treeSum_fLoanShr_of_canEndMutBor hvalid)
    have h_ns : Ω'.NoStackedLoanShr :=
      (hΩ.noStackedLoanShr.of_update hupd₁ rfl (Or.inl rfl)).of_update hupd₂ hv_ns (Or.inl hv_out)
    have h_env : Ω'.EnvIsEnvVal :=
      (hΩ.envIsEnvVal.of_update hupd₁ (fun _ => rfl)).of_update hupd₂ (fun _ => Val.isEnvVal_of_canEndMutBor hvalid)
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan, h_ns, h_env⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    rename_i Ω Ω' h h_loan ℓ v v'
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [State.abs_map_absId_update hupd]
      exact hΩ.allUniqueAbs
    have huniq : h.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ' hshr
      rw [State.containsLoanShr_iff_anyValTree] at hshr
      rcases State.AnyValTree.of_update hupd hshr with hshr_Ω | hshr_bot
      · obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' ((State.containsLoanShr_iff_anyValTree _ _).mpr hshr_Ω)
        refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
        · rw [State.containsLoanMut_iff_anyValTree] at hlm'
          rcases State.AnyValTree.of_update hupd hlm' with hlm_Ω | hlm_bot
          · exact hlm ((State.containsLoanMut_iff_anyValTree _ _).mpr hlm_Ω)
          · simp [Val.treeSum, fLoanMut] at hlm_bot
        · rw [State.containsBorrowMut_iff_anyValTree] at hbm'
          rcases State.AnyValTree.of_update hupd hbm' with hbm_Ω | hbm_bot
          · exact hbm ((State.containsBorrowMut_iff_anyValTree _ _).mpr hbm_Ω)
          · simp [Val.treeSum, fBorMut] at hbm_bot
      · simp [Val.treeSum, fLoanShr] at hshr_bot
    have h_sym : Ω'.UniqueSym := by
      intro σ
      rw [atMostOneSym_iff]
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_update_le
        (valStepAdditive_countSym σ) hlook hupd huniq (by simp [Val.countSym])
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
        (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut])
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le
        (valStepAdditive_countBorrowMut ℓ') hlook hupd huniq (by simp [Val.countBorrowMut])
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr'
      rcases State.AnyValTree.of_update hupd hbsr' with hbsr_Ω | hbsr_bot
      · have hls_Ω := hΩ.borrowShrResHasLoan ℓ' ((State.containsBorrowShrRes_iff_anyValTree _ _).mpr hbsr_Ω)
        rw [State.containsLoanShr_iff_anyValTree] at hls_Ω ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq
          (by rcases hv with rfl | rfl <;> simp [Val.treeSum, fLoanShr]) hls_Ω
      · simp [Val.treeSum, fBorShrRes] at hbsr_bot
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      rw [State.containsBorrowMut_iff_anyValTree] at hbm'
      rcases State.AnyValTree.of_update hupd hbm' with hbm_Ω | hbm_bot
      · have hlm_Ω := hΩ.borrowMutHasLoan ℓ' ((State.containsBorrowMut_iff_anyValTree _ _).mpr hbm_Ω)
        rw [State.containsLoanMut_iff_anyValTree] at hlm_Ω ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq
          (by rcases hv with rfl | rfl <;> simp [Val.treeSum, fLoanMut]) hlm_Ω
      · simp [Val.treeSum, fBorMut] at hbm_bot
    have h_env : Ω'.EnvIsEnvVal :=
      hΩ.envIsEnvVal.of_update hupd (fun _ => by rcases hv with rfl | rfl <;> rfl)
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan,
      hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl), h_env⟩
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    rename_i Ω Ω' h ℓ v
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [State.abs_map_absId_update hupd]
      exact hΩ.allUniqueAbs
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ' hshr
      have hshr_Ω : Ω.containsLoanShr ℓ' := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd hshr with h | hv
        · exact h
        · exact State.AnyValTree.of_lookup hlook (by
            have := Val.treeSum_loanShr_ge (fLoanShr ℓ') ℓ v
            omega)
      obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
      refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
      · apply hlm
        rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
        rcases State.AnyValTree.of_update hupd hlm' with h | hv
        · exact h
        · exact State.AnyValTree.of_lookup hlook (by
            have := Val.treeSum_loanShr_ge (fLoanMut ℓ') ℓ v
            omega)
      · apply hbm
        rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
        rcases State.AnyValTree.of_update hupd hbm' with h | hv
        · exact h
        · exact State.AnyValTree.of_lookup hlook (by
            have := Val.treeSum_loanShr_ge (fBorMut ℓ') ℓ v
            omega)
    have h_sym : Ω'.UniqueSym := by
      intro σ
      rw [atMostOneSym_iff]
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_update_le
        (valStepAdditive_countSym σ) hlook hupd huniq (by simp [Val.countSym])
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
        (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut])
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le
        (valStepAdditive_countBorrowMut ℓ') hlook hupd huniq (by simp [Val.countBorrowMut])
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      have hbsr_Ω : Ω.containsBorrowShrRes ℓ' := by
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
        rcases State.AnyValTree.of_update hupd hbsr' with h₀ | hv
        · exact h₀
        · exact State.AnyValTree.of_lookup hlook (by
            have := Val.treeSum_loanShr_ge (fBorShrRes ℓ') ℓ v
            omega)
      by_cases hEq : ℓ' = ℓ
      · subst hEq; exact absurd hbsr_Ω hnoBor
      · have hls_Ω := hΩ.borrowShrResHasLoan ℓ' hbsr_Ω
        rw [State.containsLoanShr_iff_anyValTree] at hls_Ω ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq
          (by simp [Val.treeSum, fLoanShr, beq_false_of_ne hEq]) hls_Ω
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      have hbm_Ω : Ω.containsBorrowMut ℓ' := by
        rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
        rcases State.AnyValTree.of_update hupd hbm' with h₀ | hv
        · exact h₀
        · exact State.AnyValTree.of_lookup hlook (by
            have := Val.treeSum_loanShr_ge (fBorMut ℓ') ℓ v
            omega)
      have hlm_Ω := hΩ.borrowMutHasLoan ℓ' hbm_Ω
      rw [State.containsLoanMut_iff_anyValTree] at hlm_Ω ⊢
      exact State.AnyValTree.to_update_le hlook hupd huniq
        (by simp [Val.treeSum, fLoanMut]) hlm_Ω
    have hl_ns := hΩ.noStackedLoanShr.of_lookup hlook
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hl_ns
    have h_env : Ω'.EnvIsEnvVal :=
      hΩ.envIsEnvVal.of_update hupd (fun hna => by simpa [Val.isEnvVal] using hΩ.envIsEnvVal.of_lookup hlook hna)
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan,
      hΩ.noStackedLoanShr.of_update hupd hl_ns.2 (Or.inr (hΩ.noStackedLoanShr.ne_step_loanShr_of_lookup_loanShr hlook)),
      h_env⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    rename_i Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ v
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [State.abs_map_absId_update hupd₂, State.abs_map_absId_update hupd₁]
      exact hΩ.allUniqueAbs
    have hdisj_bor_loan : h_borrow.Disjoint h_loan := by
      rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
        · have hbr := hbor
          rw [State.lookup_append hloan, Val.lookup_prepend] at hbr
          cases δ <;> try (simp [Val.lookup] at hbr)
          have hv_look : v.lookup vh' = some (.borrowRes ℓ) := by simpa [Val.lookup] using hbr
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    obtain ⟨Ω_mid', hupd_loan, _⟩ := State.update_lookup_self hloan (.loanMut ℓ τ)
    obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan hupd₁ hupd_loan
    rw [hupd₂] at hc₁; injection hc₁ with hEq; subst hEq
    have hlook_bor_mid' : Ω_mid'.lookup h_borrow = some (.borrowRes ℓ) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hupd_loan, hbor]
    have huniq_loan : h_loan.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
    have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
    have huniq_bor_mid' : h_borrow.UniqueAbsIn Ω_mid' := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
    have h13 : Ω₁.update h_borrow (.borrowMut ℓ v) = some Ω₃ :=
      (State.update_idem hclear₁ _).trans hupd₁
    obtain ⟨Ω_mid, hm₁, hm₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hclear₂ h13
    have hm_end : Ω_mid.update h_loan (.loanMut ℓ τ) = some Ω' :=
      (State.update_idem hm₂ _).trans hupd₂
    have hlook_2_bor : Ω₂.lookup h_borrow = some .bot := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hclear₂]
      exact State.lookup_of_update hclear₁
    have hlook_mid_loan : Ω_mid.lookup h_loan = some v := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hm₁]
      exact State.lookup_of_update hclear₂
    have huniq_bor_2 : h_borrow.UniqueAbsIn Ω₂ := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
    have huniq_loan_mid : h_loan.UniqueAbsIn Ω_mid := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ' hshr
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        exfalso
        rw [State.containsLoanShr_iff_anyValTree] at hshr
        rcases State.AnyValTree.of_update hm_end hshr with hmid | hmut
        · rcases State.AnyValTree.of_update hm₁ hmid with h₂ | hbor_tree
          · exact State.not_containsLoanShr_of_freshLoan hnoLoan ((State.containsLoanShr_iff_anyValTree _ _).mpr h₂)
          · simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hbor_tree
            rw [Val.treeSum_fLoanShr_of_canEndMutBor hvalid] at hbor_tree; omega
        · simp [Val.treeSum, fLoanShr] at hmut
      · have hshr_Ω : Ω.containsLoanShr ℓ' := by
          rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
          rcases State.AnyValTree.of_update hupd₂ hshr with h₃ | hmut
          · rcases State.AnyValTree.of_update hupd₁ h₃ with h | hbor_tree
            · exact h
            · simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hbor_tree
              rw [Val.treeSum_fLoanShr_of_canEndMutBor hvalid] at hbor_tree; omega
          · simp [Val.treeSum, fLoanShr] at hmut
        obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
        refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
        · apply hlm
          rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
          rcases State.AnyValTree.of_update hupd₂ hlm' with h₃ | hmut
          · rcases State.AnyValTree.of_update hupd₁ h₃ with h | hbor_tree
            · exact h
            · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hbor_tree
              rw [Val.treeSum_fLoanMut_of_canEndMutBor hvalid] at hbor_tree; omega
          · simp only [Val.treeSum, fLoanMut] at hmut
            rw [beq_false_of_ne hEq] at hmut
            simp at hmut
        · apply hbm
          rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
          rcases State.AnyValTree.of_update hupd₂ hbm' with h₃ | hmut
          · rcases State.AnyValTree.of_update hupd₁ h₃ with h | hbor_tree
            · exact h
            · apply State.AnyValTree.of_lookup hloan
              simp only [Val.treeSum, fBorMut] at hbor_tree ⊢
              rw [beq_false_of_ne hEq] at hbor_tree
              simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hbor_tree
              have := Val.treeSum_loanShr_ge (fBorMut ℓ') ℓ v
              omega
          · simp [Val.treeSum, fBorMut] at hmut
    have h_sym : Ω'.UniqueSym := by
      intro σ
      rw [atMostOneSym_iff]
      have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
      have hadd := valStepAdditive_countSym σ
      have hw_src : (Val.loanMut ℓ τ).countSym σ = 0 := rfl
      have hu_dst : (Val.borrowRes ℓ).countSym σ = 0 := rfl
      have hw_dst : (Val.borrowMut ℓ v).countSym σ ≤ (Val.loanShr ℓ v).countSym σ := by simp [Val.countSym]
      exact AtMostOneOf.of_relocate_seq hadd hamo hloan hlook_bor_mid' hupd_loan hc₂ huniq_loan huniq_bor_mid' hw_src hu_dst hw_dst
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      have hadd := valStepAdditive_countLoanMut ℓ'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        have hz_lm := isZeroOf_countLoanMut_of_freshLoan hnoLoan
        have hv_z : v.countLoanMut ℓ' = 0 := Val.countLoanMut_of_canEndMutBor hvalid ℓ'
        have hz_mid := hz_lm.of_update_zero hadd hlook_2_bor hm₁ huniq_bor_2 (by simp [Val.countLoanMut, hv_z])
        exact AtMostOneOf.of_zero_update hadd hz_mid hlook_mid_loan hm_end huniq_loan_mid (by simp [Val.countLoanMut])
      · have hamo := (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')
        have hw_src : (Val.loanMut ℓ τ).countLoanMut ℓ' = 0 := by simp [Val.countLoanMut, beq_false_of_ne hEq]
        have hu_dst : (Val.borrowRes ℓ).countLoanMut ℓ' = 0 := rfl
        have hw_dst : (Val.borrowMut ℓ v).countLoanMut ℓ' ≤ (Val.loanShr ℓ v).countLoanMut ℓ' := by simp [Val.countLoanMut]
        exact AtMostOneOf.of_relocate_seq hadd hamo hloan hlook_bor_mid' hupd_loan hc₂ huniq_loan huniq_bor_mid' hw_src hu_dst hw_dst
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      have hadd := valStepAdditive_countBorrowMut ℓ'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        have hz_bm := isZeroOf_countBorrowMut_of_freshLoan hnoLoan
        have hvl_no : v.containsLoan ℓ' = Bool.false :=
          State.FreshLoan.containsLoan_false_of_lookup hnoLoan (State.lookup_of_update hclear₂)
        have hv_bm : v.countBorrowMut ℓ' = 0 := by
          cases hc : v.countBorrowMut ℓ' with
          | zero => rfl
          | succ _ =>
            have hcon := Val.containsLoan_of_containsBorrowMut
              (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr (by rw [hc]; omega))
            rw [hvl_no] at hcon; cases hcon
        have hamo_mid := AtMostOneOf.of_zero_update hadd hz_bm hlook_2_bor hm₁ huniq_bor_2 (by simp [Val.countBorrowMut, hv_bm])
        exact hamo_mid.of_update_le hadd hlook_mid_loan hm_end huniq_loan_mid (by simp [Val.countBorrowMut])
      · have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')
        have hw_src : (Val.loanMut ℓ τ).countBorrowMut ℓ' = 0 := rfl
        have hu_dst : (Val.borrowRes ℓ).countBorrowMut ℓ' = 0 := rfl
        have hw_dst : (Val.borrowMut ℓ v).countBorrowMut ℓ' ≤ (Val.loanShr ℓ v).countBorrowMut ℓ' := by
          simp only [Val.countBorrowMut]
          rw [beq_false_of_ne hEq]
          simp
        exact AtMostOneOf.of_relocate_seq hadd hamo hloan hlook_bor_mid' hupd_loan hc₂ huniq_loan huniq_bor_mid' hw_src hu_dst hw_dst
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        exfalso
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr'
        have h₂ : Ω₂.AnyValTree (fBorShrRes ℓ') := by
          rcases State.AnyValTree.of_update hm_end hbsr' with hmid | hmut
          · rcases State.AnyValTree.of_update hm₁ hmid with h₂ | hbor_tree
            · exact h₂
            · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hbor_tree
              exact State.AnyValTree.of_lookup (State.lookup_of_update hclear₂) hbor_tree
          · simp [Val.treeSum, fBorShrRes] at hmut
        have hle : ∀ u : Val, u.treeSum (fBorShrRes ℓ') ≤ u.treeSum (fLoanAny ℓ') := by
          intro u; induction u <;> simp only [Val.treeSum, fBorShrRes, fLoanAny] <;> omega
        apply hnoLoan
        rw [State.containsLoan_iff_anyValTree]
        rcases h₂ with ⟨i, u, hi, hp⟩ | ⟨B, hB, u, hu, hp⟩
        · exact Or.inl ⟨i, u, hi, Nat.le_trans hp (hle u)⟩
        · exact Or.inr ⟨B, hB, u, hu, Nat.le_trans hp (hle u)⟩
      · have hbsr_Ω : Ω.containsBorrowShrRes ℓ' := by
          rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
          rcases State.AnyValTree.of_update hupd₂ hbsr' with h₃ | hmut
          · rcases State.AnyValTree.of_update hupd₁ h₃ with h₀ | hbor_tree
            · exact h₀
            · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hbor_tree
              exact State.AnyValTree.of_lookup hloan (by
                have := Val.treeSum_loanShr_ge (fBorShrRes ℓ') ℓ v
                omega)
          · simp [Val.treeSum, fBorShrRes] at hmut
        have hls_Ω := hΩ.borrowShrResHasLoan ℓ' hbsr_Ω
        rw [State.containsLoanShr_iff_anyValTree] at hls_Ω ⊢
        have hls_mid' := State.AnyValTree.to_update_le hloan hupd_loan huniq_loan
          (by simp [Val.treeSum, fLoanShr, beq_false_of_ne hEq,
                Val.treeSum_fLoanShr_of_canEndMutBor hvalid ℓ']) hls_Ω
        exact State.AnyValTree.to_update_le hlook_bor_mid' hc₂ huniq_bor_mid'
          (by simp [Val.treeSum, fLoanShr]) hls_mid'
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        rw [State.containsLoanMut_iff_anyValTree]
        exact State.AnyValTree.of_lookup (State.lookup_of_update hupd₂)
          (by simp [Val.treeSum, fLoanMut])
      · have hbm_Ω : Ω.containsBorrowMut ℓ' := by
          rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
          rcases State.AnyValTree.of_update hupd₂ hbm' with h₃ | hmut
          · rcases State.AnyValTree.of_update hupd₁ h₃ with h₀ | hbor_tree
            · exact h₀
            · apply State.AnyValTree.of_lookup hloan
              simp only [Val.treeSum, fBorMut, beq_false_of_ne hEq, Bool.false_eq_true, ite_false, Nat.zero_add] at hbor_tree
              have := Val.treeSum_loanShr_ge (fBorMut ℓ') ℓ v
              omega
          · simp [Val.treeSum, fBorMut] at hmut
        have hlm_Ω := hΩ.borrowMutHasLoan ℓ' hbm_Ω
        rw [State.containsLoanMut_iff_anyValTree] at hlm_Ω ⊢
        have hlm_mid' := State.AnyValTree.to_update_le hloan hupd_loan huniq_loan
          (by simp [Val.treeSum, fLoanMut, Val.treeSum_fLoanMut_of_canEndMutBor hvalid ℓ']) hlm_Ω
        exact State.AnyValTree.to_update_le hlook_bor_mid' hc₂ huniq_bor_mid'
          (by simp [Val.treeSum, fLoanMut]) hlm_mid'
    have hl_ns := hΩ.noStackedLoanShr.of_lookup hloan
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hl_ns
    have h_ns : Ω'.NoStackedLoanShr :=
      (hΩ.noStackedLoanShr.of_update hupd_loan rfl (Or.inl rfl)).of_update hc₂ hl_ns.2 (Or.inl rfl)
    have h_env : Ω'.EnvIsEnvVal :=
      (hΩ.envIsEnvVal.of_update hupd_loan (fun _ => rfl)).of_update hc₂ (fun _ => by simpa [Val.isEnvVal] using Val.isEnvVal_of_canEndMutBor hvalid)
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan, h_ns, h_env⟩
  | expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    rename_i Ω Ω' h σ σ₀ σ₁ τ₀ τ₁
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [State.abs_map_absId_update hupd]
      exact hΩ.allUniqueAbs
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ' hshr
      have hshr_Ω : Ω.containsLoanShr ℓ' := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd hshr with h | hpos
        · exact h
        · simp [Val.treeSum, fLoanShr] at hpos
      obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
      refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
      · apply hlm
        rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
        rcases State.AnyValTree.of_update hupd hlm' with h | hpos
        · exact h
        · simp [Val.treeSum, fLoanMut] at hpos
      · apply hbm
        rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
        rcases State.AnyValTree.of_update hupd hbm' with h | hpos
        · exact h
        · simp [Val.treeSum, fBorMut] at hpos
    have h_sym : Ω'.UniqueSym := by
      intro σ'
      rw [atMostOneSym_iff]
      have hadd := valStepAdditive_countSym σ'
      by_cases h0 : σ' = σ₀
      · have hw : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).countSym σ' ≤ 1 := by
          simp [Val.countSym, h0, beq_false_of_ne hne]
        exact AtMostOneOf.of_zero_update hadd (h0 ▸ isZeroOf_countSym_of_freshSym hfresh₀) hlook hupd huniq hw
      · by_cases h1 : σ' = σ₁
        · have hw : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).countSym σ' ≤ 1 := by
            simp [Val.countSym, h1, beq_false_of_ne (Ne.symm hne)]
          exact AtMostOneOf.of_zero_update hadd (h1 ▸ isZeroOf_countSym_of_freshSym hfresh₁) hlook hupd huniq hw
        · have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ')
          have hw : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).countSym σ' ≤ (Val.sym σ (.pair τ₀ τ₁)).countSym σ' := by
            simp [Val.countSym, beq_false_of_ne h0, beq_false_of_ne h1]
          exact hamo.of_update_le hadd hlook hupd huniq hw
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      have hamo := (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')
      have hadd := valStepAdditive_countLoanMut ℓ'
      have hw : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).countLoanMut ℓ' ≤ (Val.sym σ (.pair τ₀ τ₁)).countLoanMut ℓ' := by
        simp [Val.countLoanMut]
      exact hamo.of_update_le hadd hlook hupd huniq hw
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')
      have hadd := valStepAdditive_countBorrowMut ℓ'
      have hw : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).countBorrowMut ℓ' ≤ (Val.sym σ (.pair τ₀ τ₁)).countBorrowMut ℓ' := by
        simp [Val.countBorrowMut]
      exact hamo.of_update_le hadd hlook hupd huniq hw
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr'
      rcases State.AnyValTree.of_update hupd hbsr' with hbsr_Ω | hpos
      · have hls_Ω := hΩ.borrowShrResHasLoan ℓ' ((State.containsBorrowShrRes_iff_anyValTree _ _).mpr hbsr_Ω)
        rw [State.containsLoanShr_iff_anyValTree] at hls_Ω ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq (by simp [Val.treeSum, fLoanShr]) hls_Ω
      · simp [Val.treeSum, fBorShrRes] at hpos
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      rw [State.containsBorrowMut_iff_anyValTree] at hbm'
      rcases State.AnyValTree.of_update hupd hbm' with hbm_Ω | hpos
      · have hlm_Ω := hΩ.borrowMutHasLoan ℓ' ((State.containsBorrowMut_iff_anyValTree _ _).mpr hbm_Ω)
        rw [State.containsLoanMut_iff_anyValTree] at hlm_Ω ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq (by simp [Val.treeSum, fLoanMut]) hlm_Ω
      · simp [Val.treeSum, fBorMut] at hpos
    have h_env : Ω'.EnvIsEnvVal :=
      hΩ.envIsEnvVal.of_update hupd (fun _ => rfl)
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan,
      hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl), h_env⟩
  | endAbstraction hm hA hrel huniq =>
    rename_i Ω Ω' A
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [hrel.abs_eq]
      exact hΩ.allUniqueAbs.removeAbs A.absId
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ hshr
      have hshr_rem : (Ω.removeAbs A.absId).containsLoanShr ℓ := by
        by_cases h : (Ω.removeAbs A.absId).containsLoanShr ℓ
        · exact h
        · exfalso; exact (hrel.not_containsLoanShr h) hshr
      have hshr_Ω : Ω.containsLoanShr ℓ := by
        rcases hshr_rem with ⟨id, v, hg, hcon⟩ | ⟨B, hB, hcon⟩
        · exact Or.inl ⟨id, v, hg, hcon⟩
        · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩
      obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr_Ω
      refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
      · apply hlm
        have hlm_rem : (Ω.removeAbs A.absId).containsLoanMut ℓ := by
          by_cases h : (Ω.removeAbs A.absId).containsLoanMut ℓ
          · exact h
          · exfalso; exact (hrel.not_containsLoanMut h) hlm'
        rcases hlm_rem with ⟨id, v, hg, hcon⟩ | ⟨B, hB, hcon⟩
        · exact Or.inl ⟨id, v, hg, hcon⟩
        · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩
      · have hno_rem : ¬ (Ω.removeAbs A.absId).containsBorrowMut ℓ := fun h => by
          rcases h with ⟨id, v, hg, hcon⟩ | ⟨B, hB, hcon⟩
          · exact hbm (Or.inl ⟨id, v, hg, hcon⟩)
          · exact hbm (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
        have hno_vals : ∀ w ∈ A.vals, w.containsBorrowMut ℓ = Bool.false := fun w hw => by
          cases hc : w.containsBorrowMut ℓ
          · rfl
          · exfalso
            have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
            exact hbm (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩)
        exact (hrel.not_containsBorrowMut hno_rem hno_vals) hbm'
    have h_sym : Ω'.UniqueSym := by
      intro σ'
      rw [atMostOneSym_iff]
      have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ')
      rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
      have hle := absSumCnt_removeAbs_le (Val.countSym σ') Ω.abs A.absId
      have hamo_rem : AtMostOneOf (Val.countSym σ') (Ω.removeAbs A.absId) :=
        ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
      exact hrel.preserves_atMostOneSym σ' hamo_rem
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      have hamo := (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')
      rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
      have hle := absSumCnt_removeAbs_le (Val.countLoanMut ℓ') Ω.abs A.absId
      have hamo_rem : AtMostOneOf (Val.countLoanMut ℓ') (Ω.removeAbs A.absId) :=
        ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
      exact hrel.preserves_atMostOneLoanMut ℓ' hamo_rem
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')
      rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
      have hfind := absSumCnt_removeAbs_add_of_find (Val.countBorrowMut ℓ') (As := Ω.abs) hA
      by_cases hpos : 1 ≤ listSumCnt (Val.countBorrowMut ℓ') A.vals
      · have habs_rem_z : absSumCnt (Val.countBorrowMut ℓ') (Ω.removeAbs A.absId).abs = 0 := by
          change absSumCnt (Val.countBorrowMut ℓ') (Ω.abs.filter (fun B => B.absId != A.absId)) = 0
          omega
        have henv_z : ∀ id v, (Ω.removeAbs A.absId) id = some v → (Val.countBorrowMut ℓ') v = 0 := by
          intro id v hg
          cases hc : (Val.countBorrowMut ℓ') v with
          | zero => rfl
          | succ n =>
            exfalso
            apply hcross
            refine ⟨⟨id, v, hg, by omega⟩, by omega⟩
        have hz : IsZeroOf (Val.countBorrowMut ℓ') (Ω.removeAbs A.absId) := ⟨henv_z, habs_rem_z⟩
        have hsum_le : listSumCnt (Val.countBorrowMut ℓ') A.vals ≤ 1 := by omega
        exact hrel.preserves_atMostOneBorrowMut_of_zero hz hsum_le
      · have hzero : listSumCnt (Val.countBorrowMut ℓ') A.vals = 0 := by omega
        have hle := absSumCnt_removeAbs_le (Val.countBorrowMut ℓ') Ω.abs A.absId
        have hamo_rem : AtMostOneOf (Val.countBorrowMut ℓ') (Ω.removeAbs A.absId) :=
          ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
        exact hrel.preserves_atMostOneBorrowMut_of_zero_sum hamo_rem hzero
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      have hbsr_Ω : Ω.containsBorrowShrRes ℓ' := by
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
        rcases hrel.fBorShrRes_imp hbsr' with hrem | ⟨u, hu, hp⟩
        · rcases hrem with hE | ⟨B, hB, u, hu, hp⟩
          · exact Or.inl hE
          · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, u, hu, hp⟩
        · exact Or.inr ⟨A, List.mem_of_find?_eq_some hA, u, hu, hp⟩
      have hls_Ω := (State.containsLoanShr_iff_anyValTree _ _).mp (hΩ.borrowShrResHasLoan ℓ' hbsr_Ω)
      rcases State.AnyValTree.to_removeAbs hA huniq hls_Ω with hls_rem | ⟨u, hu, hp⟩
      · exact (State.containsLoanShr_iff_anyValTree _ _).mpr (hrel.to_anyValTree hls_rem)
      · rw [(hrel.vals_treeSum_loans_zero ℓ' u hu).1] at hp; omega
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      have hbm_Ω : Ω.containsBorrowMut ℓ' := by
        by_cases h : Ω.containsBorrowMut ℓ'
        · exact h
        · exfalso
          have hno_rem : ¬ (Ω.removeAbs A.absId).containsBorrowMut ℓ' := fun hr => by
            rcases hr with ⟨id, v, hg, hcon⟩ | ⟨B, hB, hcon⟩
            · exact h (Or.inl ⟨id, v, hg, hcon⟩)
            · exact h (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
          have hno_vals : ∀ w ∈ A.vals, w.containsBorrowMut ℓ' = Bool.false := fun w hw => by
            cases hc : w.containsBorrowMut ℓ'
            · rfl
            · exfalso
              exact h (Or.inr ⟨A, List.mem_of_find?_eq_some hA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩)
          exact (hrel.not_containsBorrowMut hno_rem hno_vals) hbm'
      have hlm_Ω := (State.containsLoanMut_iff_anyValTree _ _).mp (hΩ.borrowMutHasLoan ℓ' hbm_Ω)
      rcases State.AnyValTree.to_removeAbs hA huniq hlm_Ω with hlm_rem | ⟨u, hu, hp⟩
      · exact (State.containsLoanMut_iff_anyValTree _ _).mpr (hrel.to_anyValTree hlm_rem)
      · rw [(hrel.vals_treeSum_loans_zero ℓ' u hu).2] at hp; omega
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan,
      hrel.preserves_noStackedLoanShr (hΩ.noStackedLoanShr.removeAbs A.absId),
      hrel.preserves_envIsEnvVal (hΩ.envIsEnvVal.removeAbs A.absId)⟩
  | seq h₁ h₂ ih₁ ih₂ =>
    exact ih₂ (ih₁ hΩ)
  | none =>
    exact hΩ


theorem CopyVal.canTakeMutBor_true {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') : v'.canTakeMutBor = Bool.true := by
  induction hcopy with
  | scalar _ | sharedBorrow _ | sym _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.canTakeMutBor, ih₀, ih₁]

theorem CopyVal.treeSum_fLoanShr_eq_zero {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (ℓ : Loan) :
    v'.treeSum (fLoanShr ℓ) = 0 :=
  Val.treeSum_fLoanShr_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor hcopy.canTakeMutBor_true) ℓ

theorem CopyVal.treeSum_fLoanMut_eq_zero {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (ℓ : Loan) :
    v'.treeSum (fLoanMut ℓ) = 0 :=
  Val.treeSum_fLoanMut_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor hcopy.canTakeMutBor_true) ℓ

theorem CopyVal.countLoanMut_eq_zero {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (ℓ : Loan) :
    v'.countLoanMut ℓ = 0 :=
  Val.countLoanMut_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor hcopy.canTakeMutBor_true) ℓ

theorem CopyVal.countBorrowMut_eq_zero {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (ℓ : Loan) :
    v'.countBorrowMut ℓ = 0 := by
  induction hcopy with
  | scalar l => cases l <;> rfl
  | sharedBorrow | sym => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.countBorrowMut, ih₀, ih₁]

theorem CopyVal.treeSum_fBorMut_eq_zero {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (ℓ : Loan) :
    v'.treeSum (fBorMut ℓ) = 0 :=
  (Val.treeSum_borMut_eq ℓ v').trans (hcopy.countBorrowMut_eq_zero ℓ)

theorem CopyVal.countSym_le_one {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (σ : SymId) :
    v'.countSym σ ≤ 1 := by
  induction hcopy with
  | scalar l => cases l <;> simp [Val.countSym]
  | sharedBorrow => simp [Val.countSym]
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih => exact ih
  | sumRight _ ih => exact ih
  | pair hc₀ hc₁ hdisj ih₀ ih₁ =>
    rename_i v₀ v'₀ v₁ v'₁
    simp only [Val.countSym]
    by_cases hpos₀ : 1 ≤ v'₀.countSym σ
    · have hcon₀ : v'₀.containsSym σ = Bool.true :=
        (Val.containsSym_iff_countSym_pos).mpr hpos₀
      have hcon₁ : v'₁.containsSym σ = Bool.false := hdisj σ hcon₀
      have hz₁ : v'₁.countSym σ = 0 := by
        cases hc : v'₁.countSym σ with
        | zero => rfl
        | succ n =>
          have ht := (Val.containsSym_iff_countSym_pos (v := v'₁) (σ := σ)).mpr (by omega)
          rw [hcon₁] at ht; cases ht
      omega
    · have hz₀ : v'₀.countSym σ = 0 := by omega
      omega
  | sym _ _ =>
    simp only [Val.countSym]
    split <;> omega

theorem CopyVal.freshSym_of_countSym_pos {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (σ : SymId) (hpos : 1 ≤ v'.countSym σ) :
    Ω.FreshSym σ := by
  induction hcopy with
  | scalar l => cases l <;> simp [Val.countSym] at hpos
  | sharedBorrow => simp [Val.countSym] at hpos
  | sharedLoan _ ih => exact ih hpos
  | sumLeft _ ih => exact ih hpos
  | sumRight _ ih => exact ih hpos
  | @pair v₀ v'₀ v₁ v'₁ _ _ _ ih₀ ih₁ =>
    simp only [Val.countSym] at hpos
    by_cases h : 1 ≤ v'₀.countSym σ
    · exact ih₀ h
    · exact ih₁ (by omega)
  | @sym σ_in σ_out τ _ hfresh =>
    simp only [Val.countSym] at hpos
    split at hpos
    · rename_i hEq
      have : σ = σ_out := eq_of_beq hEq
      subst this
      exact hfresh
    · omega

theorem State.anyValTree_set_of_treeSum_zero {f : Val → Nat} {Ω : State} {id : Ident}
    (hnone : Ω id = none) {v : Val} (hz : v.treeSum f = 0) :
    (Ω.set id v).AnyValTree f ↔ Ω.AnyValTree f := by
  simp only [State.AnyValTree, State.set_abs]
  constructor
  · rintro (⟨id', u, hg, hp⟩ | hA)
    · by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hg; injection hg with hu; subst hu; omega
      · rw [State.set_ne Ω v heq] at hg; exact Or.inl ⟨id', u, hg, hp⟩
    · exact Or.inr hA
  · rintro (⟨id', u, hg, hp⟩ | hA)
    · have heq : id' ≠ id := fun h => by subst h; rw [hnone] at hg; cases hg
      refine Or.inl ⟨id', u, ?_, hp⟩
      rw [State.set_ne Ω v heq, hg]
    · exact Or.inr hA

theorem CopyVal.containsBorrowShrRes_imp {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') {ℓ : Loan} (h : v'.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction hcopy with
  | scalar _ | sym _ _ => simp [Val.containsBorrowShrRes] at h
  | sharedBorrow _ => exact h
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsBorrowShrRes] using ih (by simpa [Val.containsBorrowShrRes] using h)
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h ⊢
    exact h.imp ih₀ ih₁

/-- Copying a backed value into a fresh environment binding preserves `State.WF`. -/
theorem CopyVal.preserves_wf {m : SymMode} {Ω : State} {v v' : Val}
    (hΩ : Ω.WF) (hcopy : CopyVal m Ω v v')
    (hbacked : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ)
    {id : Ident} (hfresh : Ω id = none) :
    (Ω.set id v').WF := by
  have hz_shr := hcopy.treeSum_fLoanShr_eq_zero
  have hz_mut := hcopy.treeSum_fLoanMut_eq_zero
  have hz_bm := hcopy.treeSum_fBorMut_eq_zero
  have hz_cnt_mut := hcopy.countLoanMut_eq_zero
  have hz_cnt_bm := hcopy.countBorrowMut_eq_zero
  have hsym_le := hcopy.countSym_le_one
  refine ⟨hΩ.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_,
    hΩ.noStackedLoanShr.set id (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero hz_shr).2,
    hΩ.envIsEnvVal.set id (Val.isEnvVal_of_canTakeMutBor hcopy.canTakeMutBor_true)⟩
  · intro ℓ
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_shr ℓ),
        ← State.containsLoanShr_iff_anyValTree]
    intro hshr
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr
    refine ⟨?_, ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_mut ℓ),
          ← State.containsLoanMut_iff_anyValTree]
      exact hlm
    · rw [State.containsBorrowMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_bm ℓ),
          ← State.containsBorrowMut_iff_anyValTree]
      exact hbm
  · intro σ
    rw [atMostOneSym_iff]
    by_cases hpos : 1 ≤ v'.countSym σ
    · have hfr := hcopy.freshSym_of_countSym_pos σ hpos
      have hz := isZeroOf_countSym_of_freshSym hfr
      exact AtMostOneOf.of_zero_set hz id (hsym_le σ)
    · have hz : v'.countSym σ = 0 := by omega
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_set_zero hfresh hz
  · intro ℓ
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ)).of_set_zero hfresh (hz_cnt_mut ℓ)
  · intro ℓ
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)).of_set_zero hfresh (hz_cnt_bm ℓ)
  · intro ℓ hbsr
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_shr ℓ),
        ← State.containsLoanShr_iff_anyValTree]
    rcases hbsr with ⟨id', w, hid', hc⟩ | hA
    · by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hid'; injection hid' with hw; subst hw
        exact hbacked ℓ (hcopy.containsBorrowShrRes_imp hc)
      · rw [State.set_ne _ _ heq] at hid'
        exact hΩ.borrowShrResHasLoan ℓ (Or.inl ⟨id', w, hid', hc⟩)
    · rw [State.set_abs] at hA
      exact hΩ.borrowShrResHasLoan ℓ (Or.inr hA)
  · intro ℓ hbm
    rw [State.containsBorrowMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_bm ℓ),
        ← State.containsBorrowMut_iff_anyValTree] at hbm
    rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_mut ℓ),
        ← State.containsLoanMut_iff_anyValTree]
    exact hΩ.borrowMutHasLoan ℓ hbm



theorem AtMostOneOf.of_set_eq {cnt : Val → Nat} {Ω : State} {i : Ident} {v v' : Val}
    (heq : cnt v' = cnt v) (hamo : AtMostOneOf cnt (Ω.set i v)) :
    AtMostOneOf cnt (Ω.set i v') := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨?_, ?_, habs, ?_⟩
  · intro i' w hi'
    by_cases he : i' = i
    · subst he; rw [State.set_self] at hi'; injection hi' with hw; subst hw
      rw [heq]; exact hcnt i' v (State.set_self ..)
    · rw [State.set_ne _ _ he] at hi'
      exact hcnt i' w (by rw [State.set_ne _ _ he]; exact hi')
  · intro i₁ i₂ w₁ w₂ hne h₁ h₂ hp₁
    by_cases he₁ : i₁ = i
    · subst he₁
      rw [State.set_self] at h₁; injection h₁ with hw₁; subst hw₁
      rw [State.set_ne _ _ hne.symm] at h₂
      have hp₁' : 1 ≤ cnt v := by rwa [heq] at hp₁
      have h₂' : (Ω.set i₁ v) i₂ = some w₂ := by rw [State.set_ne _ _ hne.symm]; exact h₂
      exact hpair i₁ i₂ v w₂ hne (State.set_self ..) h₂' hp₁'
    · rw [State.set_ne _ _ he₁] at h₁
      have h₁' : (Ω.set i v) i₁ = some w₁ := by rw [State.set_ne _ _ he₁]; exact h₁
      by_cases he₂ : i₂ = i
      · subst he₂
        rw [State.set_self] at h₂; injection h₂ with hw₂; subst hw₂
        rw [heq]
        exact hpair i₁ i₂ w₁ v hne h₁' (State.set_self ..) hp₁
      · rw [State.set_ne _ _ he₂] at h₂
        have h₂' : (Ω.set i v) i₂ = some w₂ := by rw [State.set_ne _ _ he₂]; exact h₂
        exact hpair i₁ i₂ w₁ w₂ hne h₁' h₂' hp₁
  · rintro ⟨⟨i', w, hi', hp⟩, ha⟩
    by_cases he : i' = i
    · subst he; rw [State.set_self] at hi'; injection hi' with hw; subst hw
      have hp' : 1 ≤ cnt v := by rwa [heq] at hp
      exact hcross ⟨⟨i', v, (State.set_self ..), hp'⟩, ha⟩
    · rw [State.set_ne _ _ he] at hi'
      exact hcross ⟨⟨i', w, by rw [State.set_ne _ _ he]; exact hi', hp⟩, ha⟩

theorem AtMostOneOf.isZeroOf_of_set {cnt : Val → Nat} {Ω : State} {id : Ident} {v : Val}
    (hnone : Ω id = none) (hamo : AtMostOneOf cnt (Ω.set id v)) (hpos : 1 ≤ cnt v) :
    IsZeroOf cnt Ω := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨?_, ?_⟩
  · intro id' w hw
    have hne : id ≠ id' := fun he => by subst he; rw [hnone] at hw; cases hw
    have hget_id : (Ω.set id v) id = some v := State.set_self ..
    have hget_id' : (Ω.set id v) id' = some w := by rw [State.set_ne _ _ hne.symm]; exact hw
    exact hpair id id' v w hne hget_id hget_id' hpos
  · by_cases hc : absSumCnt cnt Ω.abs = 0
    · exact hc
    · have h1 : 1 ≤ absSumCnt cnt Ω.abs := by omega
      have h2 : 1 ≤ absSumCnt cnt (Ω.set id v).abs := by rwa [State.set_abs]
      have hex : ∃ id' v', (Ω.set id v) id' = some v' ∧ 1 ≤ cnt v' :=
        ⟨id, v, State.set_self .., hpos⟩
      exact False.elim (hcross ⟨hex, h2⟩)

theorem State.anyValTree_set_eq {f : Val → Nat} (Ω : State) (i : Ident) {v v' : Val}
    (heq : v'.treeSum f = v.treeSum f) :
    (Ω.set i v').AnyValTree f ↔ (Ω.set i v).AnyValTree f := by
  simp only [State.AnyValTree, State.set_abs]
  have henv : (∃ id w, (Ω.set i v') id = some w ∧ 1 ≤ w.treeSum f) ↔
      (∃ id w, (Ω.set i v) id = some w ∧ 1 ≤ w.treeSum f) := by
    constructor <;> rintro ⟨id, w, hg, hc⟩ <;> by_cases he : id = i
    · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
      exact ⟨id, v, State.set_self .., heq ▸ hc⟩
    · rw [State.set_ne _ _ he] at hg
      exact ⟨id, w, by rw [State.set_ne _ _ he]; exact hg, hc⟩
    · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
      exact ⟨id, v', State.set_self .., heq.symm ▸ hc⟩
    · rw [State.set_ne _ _ he] at hg
      exact ⟨id, w, by rw [State.set_ne _ _ he]; exact hg, hc⟩
  rw [henv]

theorem State.WF.of_set_eq_counts {Ω : State} {i : Ident} {v v' : Val}
    (h : (Ω.set i v).WF)
    (h_shr : ∀ ℓ, v'.treeSum (fLoanShr ℓ) = v.treeSum (fLoanShr ℓ))
    (h_mut : ∀ ℓ, v'.treeSum (fLoanMut ℓ) = v.treeSum (fLoanMut ℓ))
    (h_bm : ∀ ℓ, v'.treeSum (fBorMut ℓ) = v.treeSum (fBorMut ℓ))
    (h_bsr : ∀ ℓ, v'.treeSum (fBorShrRes ℓ) = v.treeSum (fBorShrRes ℓ))
    (h_sym : ∀ σ, v'.countSym σ = v.countSym σ)
    (h_lm : ∀ ℓ, v'.countLoanMut ℓ = v.countLoanMut ℓ)
    (h_lbm : ∀ ℓ, v'.countBorrowMut ℓ = v.countBorrowMut ℓ)
    (h_ns : v'.noStackedLoanShr = v.noStackedLoanShr := by rfl)
    (h_env : v'.isEnvVal = v.isEnvVal := by rfl) :
    (Ω.set i v').WF := by
  refine ⟨h.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_eq Ω i (h_shr ℓ),
        ← State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm, hbm⟩ := h.noMixedLoans ℓ hshr
    refine ⟨?_, ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_eq Ω i (h_mut ℓ),
          ← State.containsLoanMut_iff_anyValTree]
      exact hlm
    · rw [State.containsBorrowMut_iff_anyValTree, State.anyValTree_set_eq Ω i (h_bm ℓ),
          ← State.containsBorrowMut_iff_anyValTree]
      exact hbm
  · intro σ; rw [atMostOneSym_iff]
    exact AtMostOneOf.of_set_eq (h_sym σ) ((atMostOneSym_iff).mp (h.uniqueSym σ))
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact AtMostOneOf.of_set_eq (h_lm ℓ) ((atMostOneLoanMut_iff).mp (h.uniqueLoanMut ℓ))
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    exact AtMostOneOf.of_set_eq (h_lbm ℓ) ((atMostOneBorrowMut_iff).mp (h.uniqueBorrowMut ℓ))
  · intro ℓ hbsr
    rw [State.containsBorrowShrRes_iff_anyValTree, State.anyValTree_set_eq Ω i (h_bsr ℓ),
        ← State.containsBorrowShrRes_iff_anyValTree] at hbsr
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_eq Ω i (h_shr ℓ),
        ← State.containsLoanShr_iff_anyValTree]
    exact h.borrowShrResHasLoan ℓ hbsr
  · intro ℓ hbm
    rw [State.containsBorrowMut_iff_anyValTree, State.anyValTree_set_eq Ω i (h_bm ℓ),
        ← State.containsBorrowMut_iff_anyValTree] at hbm
    rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_eq Ω i (h_mut ℓ),
        ← State.containsLoanMut_iff_anyValTree]
    exact h.borrowMutHasLoan ℓ hbm
  · refine ⟨fun id' w hg => ?_, h.noStackedLoanShr.2⟩
    by_cases he : id' = i
    · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
      rw [h_ns]; exact h.noStackedLoanShr.1 id' v (State.set_self ..)
    · rw [State.set_ne _ _ he] at hg
      exact h.noStackedLoanShr.1 id' w (by rw [State.set_ne _ _ he]; exact hg)
  · intro id' w hg
    by_cases he : id' = i
    · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
      rw [h_env]; exact h.envIsEnvVal id' v (State.set_self ..)
    · rw [State.set_ne _ _ he] at hg
      exact h.envIsEnvVal id' w (by rw [State.set_ne _ _ he]; exact hg)

theorem State.WF.set_left {Ω : State} {i : Ident} {v : Val} {τ₁ : Ty}
    (h : (Ω.set i v).WF) : (Ω.set i (v.left τ₁)).WF :=
  h.of_set_eq_counts (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem State.WF.set_right {Ω : State} {i : Ident} {v : Val} {τ₀ : Ty}
    (h : (Ω.set i v).WF) : (Ω.set i (v.right τ₀)).WF :=
  h.of_set_eq_counts (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem EvalOp.preserves_allUniqueAbs {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (h : Ω.AllUniqueAbs) : Ω'.AllUniqueAbs := by
  induction heval with
  | move _ _ _ hupd _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | copy _ _ | const _ => exact h
  | sumLeft _ ih | sumRight _ ih => exact ih h
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ h)

theorem EvalOp.containsLoanShr_imp {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') {ℓ : Loan} (hshr : Ω'.containsLoanShr ℓ) :
    Ω.containsLoanShr ℓ := by
  induction heval with
  | move _ _ _ hupd _ =>
    rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
    rcases State.AnyValTree.of_update hupd hshr with h | hbot
    · exact h
    · simp [Val.treeSum, fLoanShr] at hbot
  | copy _ _ | const _ => exact hshr
  | sumLeft _ ih | sumRight _ ih => exact ih hshr
  | pair _ _ _ ih₀ ih₁ => exact ih₀ (ih₁ hshr)

private theorem EvalOp.preserves_containsLoanShr {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hΩ : Ω.AllUniqueAbs) {ℓ : Loan}
    (hshr : Ω.containsLoanShr ℓ) : Ω'.containsLoanShr ℓ := by
  induction heval with
  | move _ hlook hvalid hupd _ =>
    rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
    exact State.AnyValTree.to_update_le hlook hupd (hΩ.uniqueAbsIn _)
      (by rw [Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid ℓ]; omega) hshr
  | copy _ _ | const _ => exact hshr
  | sumLeft _ ih | sumRight _ ih => exact ih hΩ hshr
  | @pair _ _ _ _ _ _ _ heval₀ _ _ ih₀ ih₁ =>
    exact ih₁ (heval₀.preserves_allUniqueAbs hΩ) (ih₀ hΩ hshr)

private theorem EvalOp.preserves_containsLoanMut {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hΩ : Ω.AllUniqueAbs) {ℓ : Loan}
    (hlm : Ω.containsLoanMut ℓ) : Ω'.containsLoanMut ℓ := by
  induction heval with
  | move _ hlook hvalid hupd _ =>
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    exact State.AnyValTree.to_update_le hlook hupd (hΩ.uniqueAbsIn _)
      (by rw [Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hvalid ℓ]; omega) hlm
  | copy _ _ | const _ => exact hlm
  | sumLeft _ ih | sumRight _ ih => exact ih hΩ hlm
  | @pair _ _ _ _ _ _ _ heval₀ _ _ ih₀ ih₁ =>
    exact ih₁ (heval₀.preserves_allUniqueAbs hΩ) (ih₀ hΩ hlm)

theorem EvalOp.canTakeMutBor_true {m : SymMode} {Ω₀ : State} {op : Operand} {v : Val} {Ω₁ : State}
    (heval : EvalOp m Ω₀ op v Ω₁) : v.canTakeMutBor = Bool.true := by
  induction heval with
  | move _ _ hvalid _ _ => exact hvalid
  | copy _ hcopy => exact hcopy.canTakeMutBor_true
  | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.canTakeMutBor, ih₀, ih₁]

theorem EvalOp.isZeroOf_countBorrowMut {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hΩ : Ω.AllUniqueAbs) {ℓ : Loan}
    (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω) :
    v.countBorrowMut ℓ = 0 ∧ IsZeroOf (Val.countBorrowMut ℓ) Ω' := by
  induction heval with
  | @move Ω_st Ω_fin p h v_m hres hlook _ hupd _ =>
    have hadd := valStepAdditive_countBorrowMut ℓ
    have huniq := hΩ.uniqueAbsIn h
    have hin : h.insideAbs = Bool.false := hres.insideAbs_false_of_ne_imm (by decide)
    obtain ⟨hf, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle, heq⟩ := hf hin
    have hv₀_z := hz.1 id v₀ hv₀
    simp only [Val.countBorrowMut] at heq
    have hu_z : v_m.countBorrowMut ℓ = 0 := by omega
    have hv₀'_z : v₀'.countBorrowMut ℓ = 0 := by omega
    have hz' : IsZeroOf (Val.countBorrowMut ℓ) (Ω_st.set id v₀') := by
      refine ⟨?_, by rw [State.set_abs]; exact hz.2⟩
      intro id' w hw
      by_cases he : id' = id
      · subst he; rw [State.set_self] at hw; injection hw with hw; subst hw; exact hv₀'_z
      · rw [State.set_ne _ _ he] at hw; exact hz.1 id' w hw
    exact ⟨hu_z, hz'⟩
  | copy _ hcopy => exact ⟨hcopy.countBorrowMut_eq_zero ℓ, hz⟩
  | const _ => exact ⟨rfl, hz⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hΩ hz
  | @pair _ Ω_mid _ _ _ v_a v_b heval_a _ _ ih₀ ih₁ =>
    have ⟨hv₀_z, hz₁⟩ := ih₀ hΩ hz
    have ⟨hv₁_z, hz₂⟩ := ih₁ (heval_a.preserves_allUniqueAbs hΩ) hz₁
    exact ⟨by simp [Val.countBorrowMut, hv₀_z, hv₁_z], hz₂⟩

theorem EvalOp.isZeroOf_countSym {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hΩ : Ω.AllUniqueAbs) {σ : SymId}
    (hz : IsZeroOf (Val.countSym σ) Ω) :
    IsZeroOf (Val.countSym σ) Ω' := by
  induction heval with
  | @move Ω_st Ω_fin p h v_m hres hlook _ hupd _ =>
    have hadd := valStepAdditive_countSym σ
    have huniq := hΩ.uniqueAbsIn h
    have hin : h.insideAbs = Bool.false := hres.insideAbs_false_of_ne_imm (by decide)
    obtain ⟨hf, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle, heq⟩ := hf hin
    have hv₀_z := hz.1 id v₀ hv₀
    simp only [Val.countSym] at heq
    have hv₀'_z : v₀'.countSym σ = 0 := by omega
    refine ⟨?_, by rw [State.set_abs]; exact hz.2⟩
    intro id' w hw
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hw; injection hw with hw; subst hw; exact hv₀'_z
    · rw [State.set_ne _ _ he] at hw; exact hz.1 id' w hw
  | copy _ _ | const _ => exact hz
  | sumLeft _ ih | sumRight _ ih => exact ih hΩ hz
  | @pair _ Ω_mid _ _ _ _ _ heval_a _ _ ih₀ ih₁ =>
    exact ih₁ (heval_a.preserves_allUniqueAbs hΩ) (ih₀ hΩ hz)

/-- Operand evaluation `EvalOp` preserves `State.WF`, both for the resulting state
    and when the evaluated value is bound at a fresh variable. -/
theorem EvalOp.preserves_wf {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.WF) (heval : EvalOp m Ω op v Ω') :
    Ω'.WF ∧ ∀ id : Ident, Ω' id = none → (Ω'.set id v).WF := by
  induction heval with
  | @move Ω Ω' p h v hres hlook hvalid hupd hsize =>
    have huniq : h.UniqueAbsIn Ω := hΩ.allUniqueAbs.uniqueAbsIn h
    have hz_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid
    have hz_mut := Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hvalid
    have hz_cnt_mut := Val.countLoanMut_eq_zero_of_canTakeMutBor hvalid
    have hΩ' : Ω'.WF := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl),
        hΩ.envIsEnvVal.of_update hupd (fun _ => rfl)⟩
      · unfold State.AllUniqueAbs
        rw [State.abs_map_absId_update hupd]
        exact hΩ.allUniqueAbs
      · intro ℓ hshr
        have hshr_Ω : Ω.containsLoanShr ℓ := by
          rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
          rcases State.AnyValTree.of_update hupd hshr with h' | hbot
          · exact h'
          · simp [Val.treeSum, fLoanShr] at hbot
        obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr_Ω
        refine ⟨fun h_lm => hlm ?_, fun h_bm => hbm ?_⟩
        · rw [State.containsLoanMut_iff_anyValTree] at h_lm ⊢
          rcases State.AnyValTree.of_update hupd h_lm with h' | hbot
          · exact h'
          · simp [Val.treeSum, fLoanMut] at hbot
        · rw [State.containsBorrowMut_iff_anyValTree] at h_bm ⊢
          rcases State.AnyValTree.of_update hupd h_bm with h' | hbot
          · exact h'
          · simp [Val.treeSum, fBorMut] at hbot
      · intro σ
        rw [atMostOneSym_iff]
        have hadd := valStepAdditive_countSym σ
        have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
        exact hamo.of_update_le hadd hlook hupd huniq (Nat.zero_le _)
      · intro ℓ
        rw [atMostOneLoanMut_iff]
        have hadd := valStepAdditive_countLoanMut ℓ
        have hamo := (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ)
        exact hamo.of_update_le hadd hlook hupd huniq (Nat.zero_le _)
      · intro ℓ
        rw [atMostOneBorrowMut_iff]
        have hadd := valStepAdditive_countBorrowMut ℓ
        have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)
        exact hamo.of_update_le hadd hlook hupd huniq (Nat.zero_le _)
      · intro ℓ hbsr
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
        rcases State.AnyValTree.of_update hupd hbsr with hbsr₀ | hbot
        · have hls₀ := (State.containsLoanShr_iff_anyValTree _ ℓ).mp
            (hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₀))
          exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.to_update_le hlook hupd huniq (by rw [hz_shr ℓ]; omega) hls₀)
        · simp [Val.treeSum, fBorShrRes] at hbot
      · intro ℓ hbm
        rw [State.containsBorrowMut_iff_anyValTree] at hbm
        rcases State.AnyValTree.of_update hupd hbm with hbm₀ | hbot
        · have hlm₀ := (State.containsLoanMut_iff_anyValTree _ ℓ).mp
            (hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₀))
          exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.to_update_le hlook hupd huniq (by rw [hz_mut ℓ]; omega) hlm₀)
        · simp [Val.treeSum, fBorMut] at hbot
    refine ⟨hΩ', fun id hnone => ?_⟩
    refine ⟨hΩ'.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_,
      hΩ'.noStackedLoanShr.set id (hΩ.noStackedLoanShr.of_lookup hlook),
      hΩ'.envIsEnvVal.set id (Val.isEnvVal_of_canTakeMutBor hvalid)⟩
    · intro ℓ hshr
      rw [State.containsLoanShr_iff_anyValTree,
          State.anyValTree_set_of_treeSum_zero hnone (hz_shr ℓ),
          ← State.containsLoanShr_iff_anyValTree] at hshr
      have hshr_Ω : Ω.containsLoanShr ℓ := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd hshr with h' | hbot
        · exact h'
        · simp [Val.treeSum, fLoanShr] at hbot
      obtain ⟨hlm_orig, hbm_orig⟩ := hΩ.noMixedLoans ℓ hshr_Ω
      obtain ⟨hlm', hbm'⟩ := hΩ'.noMixedLoans ℓ hshr
      refine ⟨?_, ?_⟩
      · rw [State.containsLoanMut_iff_anyValTree,
            State.anyValTree_set_of_treeSum_zero hnone (hz_mut ℓ),
            ← State.containsLoanMut_iff_anyValTree]
        exact hlm'
      · intro hbm
        rw [State.containsBorrowMut_iff_anyValTree] at hbm
        rcases hbm with ⟨id', w, hid', hc⟩ | hA
        · by_cases heq : id' = id
          · subst heq; rw [State.set_self] at hid'; injection hid' with hw; subst hw
            have hlook_bm : Ω.AnyValTree (fBorMut ℓ) := State.AnyValTree.of_lookup hlook hc
            rw [← State.containsBorrowMut_iff_anyValTree] at hlook_bm
            exact hbm_orig hlook_bm
          · rw [State.set_ne _ _ heq] at hid'
            have hbm_Ω' : Ω'.containsBorrowMut ℓ := by
              rw [State.containsBorrowMut_iff_anyValTree]
              exact Or.inl ⟨id', w, hid', hc⟩
            exact hbm' hbm_Ω'
        · have hbm_Ω' : Ω'.containsBorrowMut ℓ := by
            rw [State.containsBorrowMut_iff_anyValTree]
            exact Or.inr hA
          exact hbm' hbm_Ω'
    · intro σ
      rw [atMostOneSym_iff]
      have hadd := valStepAdditive_countSym σ
      have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
      exact AtMostOneOf.of_move_to_set hadd hamo hlook hupd huniq rfl hnone (Nat.le_refl _)
    · intro ℓ
      rw [atMostOneLoanMut_iff]
      exact ((atMostOneLoanMut_iff).mp (hΩ'.uniqueLoanMut ℓ)).of_set_zero hnone (hz_cnt_mut ℓ)
    · intro ℓ
      rw [atMostOneBorrowMut_iff]
      have hadd := valStepAdditive_countBorrowMut ℓ
      have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)
      exact AtMostOneOf.of_move_to_set hadd hamo hlook hupd huniq rfl hnone (Nat.le_refl _)
    · intro ℓ hbsr
      rcases State.AnyValTree.of_set_or ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr) with hbsr' | hv
      · exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none v hnone
            ((State.containsLoanShr_iff_anyValTree _ ℓ).mp
              (hΩ'.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr'))))
      · have hls₀ := (State.containsLoanShr_iff_anyValTree _ ℓ).mp
          (hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.of_lookup hlook hv)))
        exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none v hnone
            (State.AnyValTree.to_update_le hlook hupd huniq (by rw [hz_shr ℓ]; omega) hls₀))
    · intro ℓ hbm
      rcases State.AnyValTree.of_set_or ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm) with hbm' | hv
      · exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none v hnone
            ((State.containsLoanMut_iff_anyValTree _ ℓ).mp
              (hΩ'.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm'))))
      · have hlm₀ := (State.containsLoanMut_iff_anyValTree _ ℓ).mp
          (hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.of_lookup hlook hv)))
        exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none v hnone
            (State.AnyValTree.to_update_le hlook hupd huniq (by rw [hz_mut ℓ]; omega) hlm₀))
  | @copy Ω_c _ v _ hread hcopy =>
    refine ⟨hΩ, fun id hnone => CopyVal.preserves_wf hΩ hcopy ?_ hnone⟩
    intro ℓ hv
    rcases hread with ⟨_, hlook, _⟩
    exact hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree Ω_c ℓ).mpr
      (State.AnyValTree.of_lookup hlook ((Val.containsBorrowShrRes_iff_treeSum_pos ℓ v).mp hv)))
  | const l =>
    exact ⟨hΩ, fun id hnone => CopyVal.preserves_wf (m := m) hΩ (CopyVal.scalar (m := m) l)
      (fun _ h => by simp [Val.containsBorrowShrRes] at h) hnone⟩
  | sumLeft heval ih =>
    obtain ⟨hΩ', ih_set⟩ := ih hΩ
    exact ⟨hΩ', fun id hnone => State.WF.set_left (ih_set id hnone)⟩
  | sumRight heval ih =>
    obtain ⟨hΩ', ih_set⟩ := ih hΩ
    exact ⟨hΩ', fun id hnone => State.WF.set_right (ih_set id hnone)⟩
  | @pair Ω₀ Ω₁ Ω₂ op₀ op₁ v₀ v₁ heval₀ heval₁ hdisj ih₀ ih₁ =>
    obtain ⟨hΩ₁, ih₀_set⟩ := ih₀ hΩ
    obtain ⟨hΩ₂, ih₁_set⟩ := ih₁ hΩ₁
    obtain ⟨u, hu⟩ := State.exists_fresh_unnamed Ω₁
    have hwf_u := ih₀_set (.unnamed u) hu
    have hv₀_can := heval₀.canTakeMutBor_true
    have hv₁_can := heval₁.canTakeMutBor_true
    have hpair_can : (Val.pair v₀ v₁).canTakeMutBor = Bool.true := by
      simp [Val.canTakeMutBor, hv₀_can, hv₁_can]
    refine ⟨hΩ₂, fun id hnone => ?_⟩
    refine ⟨hΩ₂.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_,
      hΩ₂.noStackedLoanShr.set id (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero (Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hpair_can)).2,
      hΩ₂.envIsEnvVal.set id (Val.isEnvVal_of_canTakeMutBor hpair_can)⟩
    · -- noMixedLoans
      intro ℓ hshr
      have hz_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hpair_can ℓ
      have hz_mut := Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hpair_can ℓ
      rw [State.containsLoanShr_iff_anyValTree,
          State.anyValTree_set_of_treeSum_zero hnone hz_shr,
          ← State.containsLoanShr_iff_anyValTree] at hshr
      have ⟨hlm_Ω₂, hbm_Ω₂⟩ := hΩ₂.noMixedLoans ℓ hshr
      refine ⟨?_, ?_⟩
      · rw [State.containsLoanMut_iff_anyValTree,
            State.anyValTree_set_of_treeSum_zero hnone hz_mut,
            ← State.containsLoanMut_iff_anyValTree]
        exact hlm_Ω₂
      · intro hbm
        rw [State.containsBorrowMut_iff_anyValTree] at hbm
        rcases hbm with ⟨id', w, hid', hc⟩ | hA
        · by_cases heq : id' = id
          · subst heq
            rw [State.set_self] at hid'; injection hid' with hw; subst hw
            simp only [Val.treeSum] at hc
            have : 1 ≤ v₀.treeSum (fBorMut ℓ) ∨ 1 ≤ v₁.treeSum (fBorMut ℓ) := by omega
            rcases this with hc₀ | hc₁
            · have hshr₁ : Ω₁.containsLoanShr ℓ := heval₁.containsLoanShr_imp hshr
              have hz₀_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hv₀_can ℓ
              have hshr_u : (Ω₁.set (.unnamed u) v₀).containsLoanShr ℓ := by
                rw [State.containsLoanShr_iff_anyValTree,
                    State.anyValTree_set_of_treeSum_zero hu hz₀_shr,
                    ← State.containsLoanShr_iff_anyValTree]
                exact hshr₁
              have ⟨_, hbm_u⟩ := hwf_u.noMixedLoans ℓ hshr_u
              have : (Ω₁.set (.unnamed u) v₀).containsBorrowMut ℓ := by
                rw [State.containsBorrowMut_iff_anyValTree]
                exact Or.inl ⟨.unnamed u, v₀, State.set_self .., hc₀⟩
              exact hbm_u this
            · have hz₁_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hv₁_can ℓ
              have hshr_v₁ : (Ω₂.set id' v₁).containsLoanShr ℓ := by
                rw [State.containsLoanShr_iff_anyValTree,
                    State.anyValTree_set_of_treeSum_zero hnone hz₁_shr,
                    ← State.containsLoanShr_iff_anyValTree]
                exact hshr
              have ⟨_, hbm_v₁⟩ := (ih₁_set id' hnone).noMixedLoans ℓ hshr_v₁
              have : (Ω₂.set id' v₁).containsBorrowMut ℓ := by
                rw [State.containsBorrowMut_iff_anyValTree]
                exact Or.inl ⟨id', v₁, State.set_self .., hc₁⟩
              exact hbm_v₁ this
          · rw [State.set_ne _ _ heq] at hid'
            have : Ω₂.containsBorrowMut ℓ := by
              rw [State.containsBorrowMut_iff_anyValTree]
              exact Or.inl ⟨id', w, hid', hc⟩
            exact hbm_Ω₂ this
        · have : Ω₂.containsBorrowMut ℓ := by
            rw [State.containsBorrowMut_iff_anyValTree]
            exact Or.inr hA
          exact hbm_Ω₂ this
    · -- uniqueSym
      intro σ
      rw [atMostOneSym_iff]
      by_cases hv₀ : v₀.countSym σ = 0
      · have heq : (Val.pair v₀ v₁).countSym σ = v₁.countSym σ := by
          simp [Val.countSym, hv₀]
        have hamo := (atMostOneSym_iff).mp ((ih₁_set id hnone).uniqueSym σ)
        exact AtMostOneOf.of_set_eq heq hamo
      · have hpos : 1 ≤ v₀.countSym σ := by omega
        have hamo_u := (atMostOneSym_iff).mp (hwf_u.uniqueSym σ)
        have hz₁ := AtMostOneOf.isZeroOf_of_set hu hamo_u hpos
        have hv₀_c : v₀.containsSym σ = Bool.true := by
          rwa [Val.containsSym_iff_countSym_pos]
        have hdisj_all : (∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false) := by
          intro id' w hw
          have : w.countSym σ = 0 := hz₁.1 id' w hw
          cases hc : w.containsSym σ with
          | false => rfl
          | true =>
            rw [Val.containsSym_iff_countSym_pos] at hc
            omega
        have hv₁_not_sym := hdisj σ hv₀_c hdisj_all
        have hv₁ : v₁.countSym σ = 0 := by
          by_cases hc : v₁.countSym σ = 0
          · exact hc
          · have : 1 ≤ v₁.countSym σ := by omega
            have : v₁.containsSym σ = Bool.true := Val.containsSym_iff_countSym_pos.mpr this
            rw [this] at hv₁_not_sym
            cases hv₁_not_sym
        have hz₂ := heval₁.isZeroOf_countSym hΩ₁.allUniqueAbs hz₁
        have hv₀_le : v₀.countSym σ ≤ 1 := by
          have hget : (Ω₁.set (.unnamed u) v₀) (.unnamed u) = some v₀ := State.set_self ..
          exact hamo_u.1 (.unnamed u) v₀ hget
        have hle : (Val.pair v₀ v₁).countSym σ ≤ 1 := by
          simp [Val.countSym, hv₁, hv₀_le]
        exact AtMostOneOf.of_zero_set hz₂ id hle
    · -- uniqueLoanMut
      intro ℓ
      rw [atMostOneLoanMut_iff]
      have hz := Val.countLoanMut_eq_zero_of_canTakeMutBor hpair_can ℓ
      exact ((atMostOneLoanMut_iff).mp (hΩ₂.uniqueLoanMut ℓ)).of_set_zero hnone hz
    · -- uniqueBorrowMut
      intro ℓ
      rw [atMostOneBorrowMut_iff]
      by_cases hv₀ : v₀.countBorrowMut ℓ = 0
      · have heq : (Val.pair v₀ v₁).countBorrowMut ℓ = v₁.countBorrowMut ℓ := by
          simp [Val.countBorrowMut, hv₀]
        have hamo := (atMostOneBorrowMut_iff).mp ((ih₁_set id hnone).uniqueBorrowMut ℓ)
        exact AtMostOneOf.of_set_eq heq hamo
      · have hpos : 1 ≤ v₀.countBorrowMut ℓ := by omega
        have hamo_u := (atMostOneBorrowMut_iff).mp (hwf_u.uniqueBorrowMut ℓ)
        have hz₁ := AtMostOneOf.isZeroOf_of_set hu hamo_u hpos
        obtain ⟨hv₁, hz₂⟩ := heval₁.isZeroOf_countBorrowMut hΩ₁.allUniqueAbs hz₁
        have hv₀_le : v₀.countBorrowMut ℓ ≤ 1 := by
          have hget : (Ω₁.set (.unnamed u) v₀) (.unnamed u) = some v₀ := State.set_self ..
          exact hamo_u.1 (.unnamed u) v₀ hget
        have hle : (Val.pair v₀ v₁).countBorrowMut ℓ ≤ 1 := by
          simp [Val.countBorrowMut, hv₁, hv₀_le]
        exact AtMostOneOf.of_zero_set hz₂ id hle
    · intro ℓ hbsr
      rcases State.AnyValTree.of_set_or ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr) with hbsr₂ | hp
      · exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none _ hnone
            ((State.containsLoanShr_iff_anyValTree _ ℓ).mp
              (hΩ₂.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₂))))
      · simp only [Val.treeSum] at hp
        rcases (show 1 ≤ v₀.treeSum (fBorShrRes ℓ) ∨ 1 ≤ v₁.treeSum (fBorShrRes ℓ) by omega) with hp₀ | hp₁
        · have hls_u := hwf_u.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
            (Or.inl ⟨.unnamed u, v₀, State.set_self .., hp₀⟩))
          rw [State.containsLoanShr_iff_anyValTree,
              State.anyValTree_set_of_treeSum_zero hu (Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hv₀_can ℓ),
              ← State.containsLoanShr_iff_anyValTree] at hls_u
          exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.to_set_of_none _ hnone
              ((State.containsLoanShr_iff_anyValTree _ ℓ).mp (heval₁.preserves_containsLoanShr hΩ₁.allUniqueAbs hls_u)))
        · have hls_v₁ := (ih₁_set id hnone).borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
            (Or.inl ⟨id, v₁, State.set_self .., hp₁⟩))
          rw [State.containsLoanShr_iff_anyValTree,
              State.anyValTree_set_of_treeSum_zero hnone (Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hv₁_can ℓ)] at hls_v₁
          exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (State.AnyValTree.to_set_of_none _ hnone hls_v₁)
    · intro ℓ hbm
      rcases State.AnyValTree.of_set_or ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm) with hbm₂ | hp
      · exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none _ hnone
            ((State.containsLoanMut_iff_anyValTree _ ℓ).mp
              (hΩ₂.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₂))))
      · simp only [Val.treeSum] at hp
        rcases (show 1 ≤ v₀.treeSum (fBorMut ℓ) ∨ 1 ≤ v₁.treeSum (fBorMut ℓ) by omega) with hp₀ | hp₁
        · have hlm_u := hwf_u.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
            (Or.inl ⟨.unnamed u, v₀, State.set_self .., hp₀⟩))
          rw [State.containsLoanMut_iff_anyValTree,
              State.anyValTree_set_of_treeSum_zero hu (Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hv₀_can ℓ),
              ← State.containsLoanMut_iff_anyValTree] at hlm_u
          exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.to_set_of_none _ hnone
              ((State.containsLoanMut_iff_anyValTree _ ℓ).mp (heval₁.preserves_containsLoanMut hΩ₁.allUniqueAbs hlm_u)))
        · have hlm_v₁ := (ih₁_set id hnone).borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
            (Or.inl ⟨id, v₁, State.set_self .., hp₁⟩))
          rw [State.containsLoanMut_iff_anyValTree,
              State.anyValTree_set_of_treeSum_zero hnone (Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hv₁_can ℓ)] at hlm_v₁
          exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr (State.AnyValTree.to_set_of_none _ hnone hlm_v₁)


theorem State.WF.set_borrowShr {Ω : State} (hΩ : Ω.WF) {id : Ident} (hnone : Ω id = none)
    {ℓ : Loan} (hloan : Ω.containsLoanShr ℓ) :
    (Ω.set id (.borrowShr ℓ)).WF := by
  refine hΩ.set_of_zero_counts id (fun _ hw => by rw [hnone] at hw; cases hw)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  intro ℓ' hpos
  simp only [Val.treeSum, fBorShrRes] at hpos
  split at hpos
  · rename_i hEq; exact eq_of_beq hEq ▸ hloan
  · omega

theorem State.WF.set_borrowRes {Ω : State} (hΩ : Ω.WF) {id : Ident} (hnone : Ω id = none)
    {ℓ : Loan} (hloan : Ω.containsLoanShr ℓ) :
    (Ω.set id (.borrowRes ℓ)).WF := by
  refine hΩ.set_of_zero_counts id (fun _ hw => by rw [hnone] at hw; cases hw)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  intro ℓ' hpos
  simp only [Val.treeSum, fBorShrRes] at hpos
  split at hpos
  · rename_i hEq; exact eq_of_beq hEq ▸ hloan
  · omega

theorem State.WF.set_lit {Ω : State} (hΩ : Ω.WF) {id : Ident} (hnone : Ω id = none) (l : Lit) :
    (Ω.set id (.lit l)).WF := by
  refine hΩ.set_of_zero_counts id (fun _ hw => by rw [hnone] at hw; cases hw)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ h => by simp [Val.treeSum, fBorShrRes] at h)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem State.WF.set_fresh_sym {Ω : State} (hΩ : Ω.WF) {σ : SymId} (hfresh : Ω.FreshSym σ)
    {id : Ident} (hnone : Ω id = none) (τ : Ty) :
    (Ω.set id (.sym σ τ)).WF := by
  refine ⟨hΩ.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_, hΩ.noStackedLoanShr.set id rfl, hΩ.envIsEnvVal.set id rfl⟩
  · intro ℓ' hshr
    rw [State.containsLoanShr_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone rfl,
        ← State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr
    refine ⟨?_, ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree,
          State.anyValTree_set_of_treeSum_zero hnone rfl,
          ← State.containsLoanMut_iff_anyValTree]
      exact hlm
    · rw [State.containsBorrowMut_iff_anyValTree,
          State.anyValTree_set_of_treeSum_zero hnone rfl,
          ← State.containsBorrowMut_iff_anyValTree]
      exact hbm
  · intro σ'
    rw [atMostOneSym_iff]
    by_cases heq : σ' = σ
    · subst heq
      have hz := isZeroOf_countSym_of_freshSym hfresh
      exact AtMostOneOf.of_zero_set hz id (by simp [Val.countSym])
    · have hz : (Val.sym σ τ).countSym σ' = 0 := by simp [Val.countSym, beq_false_of_ne heq]
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_set_zero hnone hz
  · intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_set_zero hnone rfl
  · intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_set_zero hnone rfl
  · intro ℓ' hbsr
    rw [State.containsBorrowShrRes_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone rfl,
        ← State.containsBorrowShrRes_iff_anyValTree] at hbsr
    rw [State.containsLoanShr_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone rfl,
        ← State.containsLoanShr_iff_anyValTree]
    exact hΩ.borrowShrResHasLoan ℓ' hbsr
  · intro ℓ' hbm
    rw [State.containsBorrowMut_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone rfl,
        ← State.containsBorrowMut_iff_anyValTree] at hbm
    rw [State.containsLoanMut_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone rfl,
        ← State.containsLoanMut_iff_anyValTree]
    exact hΩ.borrowMutHasLoan ℓ' hbm

/-- Assignable rvalue evaluation `EvalRval` preserves `State.WF`. -/
theorem EvalRval.preserves_wf {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : Ω.WF) (heval : EvalRval m Ω rv v Ω') :
    Ω'.WF ∧ ∀ id : Ident, Ω' id = none → (Ω'.set id v).WF := by
  induction heval with
  | op heval =>
    exact EvalOp.preserves_wf hΩ heval
  | @mutBorrow Ω' p h v ℓ τ hres hlook hvalid hfresh hupd _hsize =>
    have hnotInAbs : h.insideAbs = Bool.false :=
      ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
    have hset : ∀ id : Ident, Ω' id = none → (Ω'.set id (.borrowMut ℓ v)).WF := by
      intro id hnone
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
        (hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl)).set id (by simpa [Val.noStackedLoanShr] using hΩ.noStackedLoanShr.of_lookup hlook),
        (hΩ.envIsEnvVal.of_update hupd (fun _ => rfl)).set id (by simpa [Val.isEnvVal] using hΩ.envIsEnvVal.of_lookup hlook hnotInAbs)⟩
      · have hall := hΩ.allUniqueAbs
        unfold State.AllUniqueAbs at hall ⊢
        rw [State.set_abs]
        have heq := State.abs_map_absId_update hupd
        rwa [heq]
      · intro ℓ_shr hshr
        have hshr_l : Ω.containsLoanShr ℓ_shr := by
          rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
          rcases hshr with ⟨id', w, hid', hpos⟩ | hA
          · by_cases heq : id' = id
            · subst heq; rw [State.set_self] at hid'; cases hid'
              simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hpos
              exact State.AnyValTree.of_lookup hlook hpos
            · rw [State.set_ne _ _ heq] at hid'
              rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ' | hm
              · exact hΩ'
              · simp [Val.treeSum, fLoanShr] at hm
          · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ' | hm
            · exact hΩ'
            · simp [Val.treeSum, fLoanShr] at hm
        have hne : ℓ_shr ≠ ℓ := fun heq => hfresh (heq ▸ State.containsLoan_of_containsLoanShr hshr_l)
        have hbeq : (ℓ_shr == ℓ) = Bool.false := beq_false_of_ne hne
        obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ_shr hshr_l
        refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
        · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
          rcases h with ⟨id', w, hid', hpos⟩ | hA
          · by_cases heq : id' = id
            · subst heq; rw [State.set_self] at hid'; cases hid'
              simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hpos
              exact State.AnyValTree.of_lookup hlook hpos
            · rw [State.set_ne _ _ heq] at hid'
              rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ' | hm
              · exact hΩ'
              · simp [Val.treeSum, fLoanMut, hbeq] at hm
          · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ' | hm
            · exact hΩ'
            · simp [Val.treeSum, fLoanMut, hbeq] at hm
        · rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
          rcases h with ⟨id', w, hid', hpos⟩ | hA
          · by_cases heq : id' = id
            · subst heq; rw [State.set_self] at hid'; cases hid'
              simp only [Val.treeSum, fBorMut, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
              exact State.AnyValTree.of_lookup hlook hpos
            · rw [State.set_ne _ _ heq] at hid'
              rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ' | hm
              · exact hΩ'
              · simp [Val.treeSum, fBorMut] at hm
          · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ' | hm
            · exact hΩ'
            · simp [Val.treeSum, fBorMut] at hm
      · intro σ'
        rw [atMostOneSym_iff]
        exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_move_to_set (valStepAdditive_countSym σ')
          hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl hnone (Nat.le_refl _)
      · intro ℓ'
        rw [atMostOneLoanMut_iff]
        have hadd := valStepAdditive_countLoanMut ℓ'
        have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hnotInAbs
        by_cases hEq : ℓ' = ℓ
        · subst hEq
          have hz := isZeroOf_countLoanMut_of_freshLoan hfresh
          have hv_z : v.countLoanMut ℓ' = 0 := by
            obtain ⟨hfalse, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
            obtain ⟨id₀, v₀, _, hv₀, _, hle, _⟩ := hfalse hnotInAbs
            have := hz.1 id₀ v₀ hv₀; omega
          have h₁ := AtMostOneOf.of_zero_update hadd hz hlook hupd huniq (by simp [Val.countLoanMut])
          exact h₁.of_set_zero hnone (by simp [Val.countLoanMut, hv_z])
        · have hzero : (Val.loanMut ℓ τ).countLoanMut ℓ' = 0 := by simp [Val.countLoanMut, hEq]
          exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_move_to_set hadd
            hlook hupd huniq hzero hnone (by simp [Val.countLoanMut])
      · intro ℓ'
        rw [atMostOneBorrowMut_iff]
        have hadd := valStepAdditive_countBorrowMut ℓ'
        have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hnotInAbs
        by_cases hEq : ℓ' = ℓ
        · subst hEq
          have hz := isZeroOf_countBorrowMut_of_freshLoan hfresh
          have hv_z : v.countBorrowMut ℓ' = 0 := by
            obtain ⟨hfalse, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
            obtain ⟨id₀, v₀, _, hv₀, _, hle, _⟩ := hfalse hnotInAbs
            have := hz.1 id₀ v₀ hv₀; omega
          have hz₁ := hz.of_update_zero hadd hlook hupd huniq rfl
          exact AtMostOneOf.of_zero_set hz₁ id (by simp [Val.countBorrowMut, hv_z])
        · have hzero : (Val.loanMut ℓ τ).countBorrowMut ℓ' = 0 := rfl
          exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_move_to_set hadd
            hlook hupd huniq hzero hnone (by simp [Val.countBorrowMut, beq_false_of_ne hEq])
      · intro ℓ' hbsr
        have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hnotInAbs
        have hbsr₀ : Ω.AnyValTree (fBorShrRes ℓ') := by
          rcases State.AnyValTree.of_set_or ((State.containsBorrowShrRes_iff_anyValTree _ ℓ').mp hbsr) with h₁ | hpos
          · rcases State.AnyValTree.of_update hupd h₁ with h₀ | hm
            · exact h₀
            · simp [Val.treeSum, fBorShrRes] at hm
          · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hpos
            exact State.AnyValTree.of_lookup hlook hpos
        have hls₀ := (State.containsLoanShr_iff_anyValTree _ ℓ').mp
          (hΩ.borrowShrResHasLoan ℓ' ((State.containsBorrowShrRes_iff_anyValTree _ ℓ').mpr hbsr₀))
        have hls₁ := State.AnyValTree.to_update_le hlook hupd huniq
          (by rw [Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid ℓ']; omega) hls₀
        exact (State.containsLoanShr_iff_anyValTree _ ℓ').mpr
          (State.AnyValTree.to_set_of_none _ hnone hls₁)
      · intro ℓ' hbm
        have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hnotInAbs
        by_cases hEq : ℓ' = ℓ
        · subst hEq
          have hlm₁ : Ω'.AnyValTree (fLoanMut ℓ') :=
            State.AnyValTree.of_lookup (State.lookup_of_update hupd) (by simp [Val.treeSum, fLoanMut])
          exact (State.containsLoanMut_iff_anyValTree _ ℓ').mpr
            (State.AnyValTree.to_set_of_none _ hnone hlm₁)
        · have hbm₀ : Ω.AnyValTree (fBorMut ℓ') := by
            rcases State.AnyValTree.of_set_or ((State.containsBorrowMut_iff_anyValTree _ ℓ').mp hbm) with h₁ | hpos
            · rcases State.AnyValTree.of_update hupd h₁ with h₀ | hm
              · exact h₀
              · simp [Val.treeSum, fBorMut] at hm
            · simp only [Val.treeSum, fBorMut, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
              exact State.AnyValTree.of_lookup hlook hpos
          have hlm₀ := (State.containsLoanMut_iff_anyValTree _ ℓ').mp
            (hΩ.borrowMutHasLoan ℓ' ((State.containsBorrowMut_iff_anyValTree _ ℓ').mpr hbm₀))
          have hlm₁ := State.AnyValTree.to_update_le hlook hupd huniq
            (by rw [Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hvalid ℓ']; omega) hlm₀
          exact (State.containsLoanMut_iff_anyValTree _ ℓ').mpr
            (State.AnyValTree.to_set_of_none _ hnone hlm₁)
    obtain ⟨u, hu⟩ := Ω'.exists_fresh_unnamed
    have hwf_set := hset (.unnamed u) hu
    have hwf_erase := hwf_set.erase (.unnamed u) (by
      intro w hw ℓ'
      rw [State.set_self] at hw; cases hw
      have hz_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid ℓ'
      have hz_mut := Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hvalid ℓ'
      refine ⟨?_, ?_⟩
      · cases hc : (Val.borrowMut ℓ v).containsLoanShr ℓ' with
        | false => rfl
        | true =>
          have hp := (Val.containsLoanShr_iff_treeSum_pos ℓ' v).mp (by simpa [Val.containsLoanShr] using hc)
          omega
      · cases hc : (Val.borrowMut ℓ v).containsLoanMut ℓ' with
        | false => rfl
        | true =>
          have hp := (Val.containsLoanMut_iff_treeSum_pos ℓ' v).mp (by simpa [Val.containsLoanMut] using hc)
          omega)
    rw [State.erase_set_of_none hu] at hwf_erase
    exact ⟨hwf_erase, hset⟩
  | @sharedBorrow Ω' p h v v' ℓ _hres hlook _hvalid hloan hupd huniq =>
    have hloan' : Ω'.containsLoanShr ℓ := by
      rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> {
        have hlook' := State.lookup_of_update hupd
        exact (State.containsLoanShr_iff_anyValTree Ω' ℓ).mpr
          (State.AnyValTree.of_lookup hlook' (by simp [Val.treeSum, fLoanShr]))
      }
    have hwf : Ω'.WF := by
      rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
      · have hself := State.update_self_of_lookup_uniqueAbsIn huniq hlook
        rw [hself] at hupd
        injection hupd with heq
        subst heq
        exact hΩ
      · have hrel := StateRel.freshSharedLoan hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
          (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ _hres) (heq ▸ hlook) (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl))
        exact hrel.preserves_wf hΩ
    exact ⟨hwf, fun id hnone => hwf.set_borrowShr hnone hloan'⟩
  | @reservedBorrow Ω' p h v v' ℓ hres hlook _hvalid hloan hupd =>
    have huniq : h.UniqueAbsIn Ω := hΩ.allUniqueAbs.uniqueAbsIn h
    have hloan' : Ω'.containsLoanShr ℓ := by
      rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨_, _, rfl⟩ <;> {
        have hlook' := State.lookup_of_update hupd
        exact (State.containsLoanShr_iff_anyValTree Ω' ℓ).mpr
          (State.AnyValTree.of_lookup hlook' (by simp [Val.treeSum, fLoanShr]))
      }
    have hwf : Ω'.WF := by
      rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
      · have hself := State.update_self_of_lookup_uniqueAbsIn huniq hlook
        rw [hself] at hupd
        injection hupd with heq
        subst heq
        exact hΩ
      · have hrel := StateRel.freshSharedLoan hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
          (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook) (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl))
        exact hrel.preserves_wf hΩ
    exact ⟨hwf, fun id hnone => hwf.set_borrowRes hnone hloan'⟩
  | @unOpNeg Ω' o n heval =>
    have hwf := (EvalOp.preserves_wf hΩ heval).1
    exact ⟨hwf, fun id hnone => hwf.set_lit hnone (.int (-n))⟩
  | @unOpNot Ω' o b heval =>
    have hwf := (EvalOp.preserves_wf hΩ heval).1
    exact ⟨hwf, fun id hnone => hwf.set_lit hnone (.bool (!b))⟩
  | @binOpAdd Ω₁ Ω₂ o₀ o₁ n₀ n₁ heval₀ heval₁ =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_lit hnone (.int (n₀ + n₁))⟩
  | @binOpSub Ω₁ Ω₂ o₀ o₁ n₀ n₁ heval₀ heval₁ =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_lit hnone (.int (n₀ - n₁))⟩
  | @binOpMul Ω₁ Ω₂ o₀ o₁ n₀ n₁ heval₀ heval₁ =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_lit hnone (.int (n₀ * n₁))⟩
  | @binOpLe Ω₁ Ω₂ o₀ o₁ n₀ n₁ heval₀ heval₁ =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_lit hnone (.bool (decide (n₀ ≤ n₁)))⟩
  | @binOpEq Ω₁ Ω₂ o₀ o₁ n₀ n₁ heval₀ heval₁ =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_lit hnone (.bool (decide (n₀ = n₁)))⟩
  | @unOpNegSym Ω' o σ σ' _hm heval hfresh =>
    have hwf := (EvalOp.preserves_wf hΩ heval).1
    exact ⟨hwf, fun id hnone => hwf.set_fresh_sym hfresh hnone .int⟩
  | @unOpNotSym Ω' o σ σ' _hm heval hfresh =>
    have hwf := (EvalOp.preserves_wf hΩ heval).1
    exact ⟨hwf, fun id hnone => hwf.set_fresh_sym hfresh hnone .bool⟩
  | @binOpArithSym Ω₁ Ω₂ bop o₀ o₁ v₀ v₁ σ' _hm _hbop heval₀ heval₁ _hv₀ _hv₁ _hsym hfresh =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_fresh_sym hfresh hnone .int⟩
  | @binOpCmpSym Ω₁ Ω₂ bop o₀ o₁ v₀ v₁ σ' _hm _hbop heval₀ heval₁ _hv₀ _hv₁ _hsym hfresh =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_fresh_sym hfresh hnone .bool⟩


/-- Variable initialization `InitVars` preserves `State.WF`. -/
theorem InitVars.preserves_wf {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.WF) (hinit : InitVars Ω xs Ω') : Ω'.WF := by
  induction hinit with
  | nil =>
    exact hΩ
  | cons hfresh _hrest ih =>
    exact ih (hΩ.set_bot (.var _) _ (fun _ hw => by rw [hfresh] at hw; cases hw))


/-- Call argument passing `PassArgs` preserves `State.WF`. -/
theorem PassArgs.preserves_wf {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.WF) (hargs : PassArgs m Ω xs ops Ω') : Ω'.WF := by
  induction hargs with
  | nil =>
    exact hΩ
  | cons hop hfresh hrest hsize _ ih =>
    have ⟨_, hset⟩ := EvalOp.preserves_wf hΩ hop
    exact ih (hset _ hfresh)


theorem AtMostOneOf.of_set_none {cnt : Val → Nat} {Ω : State} {id : Ident} {v : Val}
    (hnone : Ω id = none) (hamo : AtMostOneOf cnt (Ω.set id v)) :
    AtMostOneOf cnt Ω := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have hget : ∀ {id' w}, Ω id' = some w → (Ω.set id v) id' = some w := by
    intro id' w h
    have hne : id' ≠ id := fun e => by subst e; rw [hnone] at h; cases h
    rw [State.set_ne _ _ hne, h]
  exact ⟨fun id' w h => hcnt id' w (hget h),
    fun id₁ id₂ w₁ w₂ hne h₁ h₂ hp₁ => hpair id₁ id₂ w₁ w₂ hne (hget h₁) (hget h₂) hp₁,
    habs,
    fun ⟨⟨id', w, h, hp⟩, ha⟩ => hcross ⟨⟨id', w, hget h, hp⟩, ha⟩⟩

theorem anyValTree_assign {f : Val → Nat}
    {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none)
    (hpos : (Ω''.set (.unnamed u) v_p).AnyValTree f) :
    (Ω'.set (.unnamed u) v).AnyValTree f := by
  have hfresh_orig : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  have h_Ω' : Ω'.AnyValTree f → (Ω'.set (.unnamed u) v).AnyValTree f := by
    intro hA
    rcases hA with ⟨id', w, hid', hp'⟩ | hA'
    · by_cases heq : id' = .unnamed u
      · subst heq; rw [hfresh_orig] at hid'; contradiction
      · exact Or.inl ⟨id', w, by rw [State.set_ne _ _ heq, hid'], hp'⟩
    · exact Or.inr (by rw [State.set_abs]; exact hA')
  have h_v : 1 ≤ v.treeSum f → (Ω'.set (.unnamed u) v).AnyValTree f := by
    intro hp
    exact Or.inl ⟨.unnamed u, v, State.set_self _ _ _, hp⟩
  rcases hpos with ⟨id', w, hid', hp'⟩ | hA
  · by_cases heq : id' = .unnamed u
    · subst heq
      rw [State.set_self] at hid'
      injection hid' with hw; subst hw
      exact h_Ω' (State.AnyValTree.of_lookup hlook hp')
    · rw [State.set_ne _ _ heq] at hid'
      rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hp'⟩) with h₁ | hv
      · exact h_Ω' h₁
      · exact h_v hv
  · simp only [State.set_abs] at hA
    rcases State.AnyValTree.of_update hupd (Or.inr hA) with h₁ | hv
    · exact h_Ω' h₁
    · exact h_v hv

private theorem anyValTree_assign_symm {f : Val → Nat}
    {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none)
    (huniq : h.UniqueAbsIn Ω')
    (hpos : (Ω'.set (.unnamed u) v).AnyValTree f) :
    (Ω''.set (.unnamed u) v_p).AnyValTree f := by
  rcases State.AnyValTree.of_set_or hpos with hΩ' | hv
  · rcases State.AnyValTree.to_update hlook hupd huniq hΩ' with hΩ'' | hv_p
    · exact State.AnyValTree.to_set_of_none v_p hfresh hΩ''
    · exact Or.inl ⟨.unnamed u, v_p, State.set_self .., hv_p⟩
  · exact State.AnyValTree.to_set_of_none v_p hfresh
      (State.AnyValTree.of_lookup (State.lookup_of_update hupd) hv)

theorem atMostOneOf_assign {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hamo : AtMostOneOf cnt (Ω'.set (.unnamed u) v))
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none)
    (huniq : h.UniqueAbsIn Ω') :
    AtMostOneOf cnt (Ω''.set (.unnamed u) v_p) := by
  have hfresh_orig : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  cases hcv : cnt v with
  | zero =>
    exact AtMostOneOf.of_move_to_set hadd (hamo.of_set_none hfresh_orig)
      hlook hupd huniq hcv hfresh (Nat.le_refl _)
  | succ k =>
    have hpos : 1 ≤ cnt v := by omega
    have hz : IsZeroOf cnt Ω' := AtMostOneOf.isZeroOf_of_set hfresh_orig hamo hpos
    have hv_le : cnt v ≤ 1 := hamo.1 (.unnamed u) v (State.set_self ..)
    have hamo'' : AtMostOneOf cnt Ω'' :=
      AtMostOneOf.of_zero_update hadd hz hlook hupd huniq hv_le
    have hv_p_z : cnt v_p = 0 := by
      obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
      cases hin : h.insideAbs with
      | false =>
        obtain ⟨id₀, v₀, _, hv₀, _, hle, _⟩ := hfalse hin
        have := hz.1 id₀ v₀ hv₀; omega
      | true =>
        obtain ⟨_, hle, _⟩ := htrue hin
        have := hz.2; omega
    exact hamo''.of_set_zero_general (.unnamed u) hv_p_z

/-- Writing a value `v` (such that `(Ω'.set (.unnamed u) v).WF`) into hole `h` of `Ω'`
    and moving the overwritten value `v_p` into the fresh anonymous binding `.unnamed u`
    preserves `State.WF`. Unifies `DropVars`, `PopReturn`, and `StepEvalStmt.assign`. -/
theorem State.WF.of_assign_write {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hwf : (Ω'.set (.unnamed u) v).WF)
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none)
    (hnotStepShr : v.outerLoanShr?.isNone = Bool.true ∨ ∀ h', h ≠ .step h' .loanShr := by exact Or.inl rfl)
    (hnotInAbs : h.insideAbs = Bool.false := by rfl) :
    (Ω''.set (.unnamed u) v_p).WF := by
  have huniq : h.UniqueAbsIn Ω' := hwf.allUniqueAbs.uniqueAbsIn h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold State.AllUniqueAbs
    rw [State.set_abs, State.abs_map_absId_update hupd]
    exact hwf.allUniqueAbs
  · intro ℓ hshr
    have hshr' : (Ω'.set (.unnamed u) v).containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      exact anyValTree_assign hlook hupd hfresh hshr
    obtain ⟨hlm, hbm⟩ := hwf.noMixedLoans ℓ hshr'
    refine ⟨fun hlm_res => hlm ?_, fun hbm_res => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at hlm_res ⊢
      exact anyValTree_assign hlook hupd hfresh hlm_res
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm_res ⊢
      exact anyValTree_assign hlook hupd hfresh hbm_res
  · intro σ
    rw [atMostOneSym_iff]
    exact atMostOneOf_assign (valStepAdditive_countSym σ)
      ((atMostOneSym_iff).mp (hwf.uniqueSym σ)) hlook hupd hfresh huniq
  · intro ℓ
    rw [atMostOneLoanMut_iff]
    exact atMostOneOf_assign (valStepAdditive_countLoanMut ℓ)
      ((atMostOneLoanMut_iff).mp (hwf.uniqueLoanMut ℓ)) hlook hupd hfresh huniq
  · intro ℓ
    rw [atMostOneBorrowMut_iff]
    exact atMostOneOf_assign (valStepAdditive_countBorrowMut ℓ)
      ((atMostOneBorrowMut_iff).mp (hwf.uniqueBorrowMut ℓ)) hlook hupd hfresh huniq
  · intro ℓ hbsr
    have hbsr' : (Ω'.set (.unnamed u) v).containsBorrowShrRes ℓ :=
      (State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
        (anyValTree_assign hlook hupd hfresh ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr))
    exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (anyValTree_assign_symm hlook hupd hfresh huniq
        ((State.containsLoanShr_iff_anyValTree _ ℓ).mp (hwf.borrowShrResHasLoan ℓ hbsr')))
  · intro ℓ hbm
    have hbm' : (Ω'.set (.unnamed u) v).containsBorrowMut ℓ :=
      (State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (anyValTree_assign hlook hupd hfresh ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm))
    exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
      (anyValTree_assign_symm hlook hupd hfresh huniq
        ((State.containsLoanMut_iff_anyValTree _ ℓ).mp (hwf.borrowMutHasLoan ℓ hbm')))
  · have hfresh_orig : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
    have hv_ns : v.noStackedLoanShr = Bool.true := hwf.noStackedLoanShr.1 (.unnamed u) v (State.set_self ..)
    have hns_Ω' : Ω'.NoStackedLoanShr :=
      ⟨fun id' w hg => hwf.noStackedLoanShr.1 id' w (by
        rw [State.set_ne _ _ (fun e => by subst e; rw [hfresh_orig] at hg; cases hg)]; exact hg),
       hwf.noStackedLoanShr.2⟩
    have hvp_ns : v_p.noStackedLoanShr = Bool.true := hns_Ω'.of_lookup hlook
    exact (hns_Ω'.of_update hupd hv_ns hnotStepShr).set (.unnamed u) hvp_ns
  · have hfresh_orig : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
    have h_env_Ω' : Ω'.EnvIsEnvVal := fun id' w hg => hwf.envIsEnvVal id' w (by
      rw [State.set_ne _ _ (fun e => by subst e; rw [hfresh_orig] at hg; cases hg)]; exact hg)
    have hv_env : v.isEnvVal = Bool.true := hwf.envIsEnvVal (.unnamed u) v (State.set_self ..)
    have hvp_env : v_p.isEnvVal = Bool.true := h_env_Ω'.of_lookup hlook hnotInAbs
    exact (h_env_Ω'.of_update hupd (fun _ => hv_env)).set (.unnamed u) hvp_env

/-- Frame variable dropping `DropVars` preserves `State.WF`. -/
theorem DropVars.preserves_wf {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.WF) (hdrop : DropVars m Ω xs Ω') : Ω'.WF := by
  induction hdrop with
  | nil =>
    exact hΩ
  | @cons Ω₀ Ω₁ Ω₂ x τ xs h v_p u hres hlook _ hupd hfresh _ _ ih =>
    have hfresh₀ : Ω₀ (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
    have hwf_set := State.WF.of_assign_write
      (hΩ.set_bot (.unnamed u) τ (fun _ hw => by rw [hfresh₀] at hw; cases hw)) hlook hupd hfresh
      (hnotInAbs := by cases hres; rfl)
    have hx_bot : (Ω₁.set (.unnamed u) v_p) (.var x) = some (.bot τ) := by
      cases hres
      simp only [State.update, Option.some.injEq] at hupd
      subst hupd
      rw [State.set_ne _ _ (fun h => Ident.noConfusion h), State.set_self]
    exact ih (hwf_set.erase (.var x) (fun w hw _ => by rw [hx_bot] at hw; cases hw; exact ⟨rfl, rfl⟩))

/-- Returning from a call `PopReturn` preserves `State.WF`. -/
theorem PopReturn.preserves_wf {m : SymMode} {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.WF) (hpop : PopReturn m Ω retVar retTy dest Ω') : Ω'.WF := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    rename_i Ω₁ Ω₂ h v_ret v_p u
    have hfresh' : (Ω₁.erase (.var retVar)) (.unnamed u) = none :=
      State.update_eq_none_of_eq_none hupd hfresh
    have hfresh₁ : Ω₁ (.unnamed u) = none := by
      simpa [State.erase_apply] using hfresh'
    have hret_bot : (Ω₁.set (.unnamed u) v_ret) (.var retVar) = some (.bot retTy) := by
      rcases hmove with ⟨hres_ret, _, _, hupd_ret, _⟩
      cases hres_ret
      simp only [State.update, Option.some.injEq] at hupd_ret
      subst hupd_ret
      rw [State.set_ne _ _ (fun h => Ident.noConfusion h), State.set_self]
      rfl
    have hwf₁ : ((Ω₁.set (.unnamed u) v_ret).erase (.var retVar)).WF :=
      ((EvalOp.preserves_wf hΩ hmove).2 (.unnamed u) hfresh₁).erase (.var retVar)
        (fun w hw _ => by rw [hret_bot] at hw; cases hw; exact ⟨rfl, rfl⟩)
    have hcomm : (Ω₁.set (.unnamed u) v_ret).erase (.var retVar) =
        (Ω₁.erase (.var retVar)).set (.unnamed u) v_ret := by
      ext id
      · simp only [State.erase_apply, State.set_apply]
        by_cases h₁ : id == .var retVar <;> by_cases h₂ : id == .unnamed u
        · have e₁ := eq_of_beq h₁; have e₂ := eq_of_beq h₂; subst e₁; cases e₂
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
      · rfl
    rw [hcomm] at hwf₁
    exact State.WF.of_assign_write hwf₁ hlook hupd hfresh (Or.inr (ResolvePlace.ne_step_loanShr_of_mut hres))
      (hres.insideAbs_false_of_ne_imm (by decide))

theorem assign_preserves_wf {m : SymMode} {Ω Ω' Ω'' : State} {rv : Rval}
    {p : Place} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hΩ : Ω.WF)
    (hrv : EvalRval m Ω rv v Ω')
    (_hres : ResolvePlace Ω' .mut p h)
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none) :
    (Ω''.set (.unnamed u) v_p).WF := by
  have ⟨_, hset⟩ := EvalRval.preserves_wf hΩ hrv
  have hfresh_orig : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  exact State.WF.of_assign_write (hset (.unnamed u) hfresh_orig) hlook hupd hfresh (Or.inr (ResolvePlace.ne_step_loanShr_of_mut _hres))
    (_hres.insideAbs_false_of_ne_imm (by decide))

theorem StepEvalStmt.preserves_wf_aux {m : SymMode} {prog : Prog} {n : Nat} {Ω : State}
    {s : Stmt} {res : StepResult}
    (heval : StepEvalStmt m prog n Ω s res) :
    ∀ {r : Outcome} {Ω' : State}, res = .done r Ω' → Ω.WF → Ω'.WF := by
  induction heval with
  | zero => intro _ _ hres; contradiction
  | reorg hreorg heval ih =>
    intro r Ω' hres hΩ₀
    have hΩ₁ := Reorg.preserves_wf hΩ₀ hreorg
    exact ih hres hΩ₁
  | skip _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | seqUnit _ _ ih₀ ih₁ =>
    intro r Ω' hres hΩ₀
    have hΩ₁ := ih₀ rfl hΩ₀
    exact ih₁ hres hΩ₁
  | seqPropagate _ _ ih₀ =>
    intro r Ω' hres hΩ
    exact ih₀ hres hΩ
  | seqDiv _ _ =>
    intro _ _ hres; contradiction
  | ifTrue hcond _ ih =>
    intro r Ω' hres hΩ
    have hΩ'cond := (EvalOp.preserves_wf hΩ hcond).1
    exact ih hres hΩ'cond
  | ifFalse hcond _ ih =>
    intro r Ω' hres hΩ
    have hΩ'cond := (EvalOp.preserves_wf hΩ hcond).1
    exact ih hres hΩ'cond
  | matchSum _ _ _ ih =>
    intro r Ω' hres hΩ
    exact ih hres hΩ
  | output _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | assign hrv hres hlook _ hupd hfresh _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact assign_preserves_wf hΩ hrv hres hlook hupd hfresh
  | ret _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | panic _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | brk _ _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | cont _ _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | loopBreakInner _ ih =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact ih rfl hΩ
  | loopBreakOuter _ ih =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact ih rfl hΩ
  | loopContinueInner _ _ ih₁ ih₂ =>
    intro r Ω'' hres hΩ
    have hΩ' := ih₁ rfl hΩ
    exact ih₂ hres hΩ'
  | loopContinueOuter _ ih =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact ih rfl hΩ
  | loopPanic _ ih =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact ih rfl hΩ
  | loopReturn _ ih =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact ih rfl hΩ
  | loopDiv _ _ =>
    intro _ _ hres; contradiction
  | callRet _ hargs hinit _ hdrop hpop ih =>
    intro r Ω' hres hΩ₀
    injection hres with _ hΩ'eq
    subst hΩ'eq
    have hΩ₁ := PassArgs.preserves_wf hΩ₀ hargs
    have hΩ₂ := InitVars.preserves_wf hΩ₁ hinit
    have hΩ₃ := ih rfl hΩ₂
    have hΩ₄ := DropVars.preserves_wf hΩ₃ hdrop
    exact PopReturn.preserves_wf hΩ₄ hpop
  | callPanic _ hargs hinit _ ih =>
    intro r Ω' hres hΩ₀
    injection hres with _ hΩ'eq
    subst hΩ'eq
    have hΩ₁ := PassArgs.preserves_wf hΩ₀ hargs
    have hΩ₂ := InitVars.preserves_wf hΩ₁ hinit
    exact ih rfl hΩ₂
  | callDiv _ _ _ _ _ =>
    intro _ _ hres; contradiction

/-- Step-indexed statement evaluation `StepEvalStmt` preserves `State.WF`. -/
theorem StepEvalStmt.preserves_wf {m : SymMode} {prog : Prog} {n : Nat} {Ω Ω' : State}
    {s : Stmt} {r : Outcome}
    (hΩ : Ω.WF) (heval : StepEvalStmt m prog n Ω s (.done r Ω')) : Ω'.WF :=
  StepEvalStmt.preserves_wf_aux heval rfl hΩ


end LeanDev.LLBCSharp
