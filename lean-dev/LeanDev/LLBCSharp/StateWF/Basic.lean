/-
  Well-Formedness Invariants (`State.WF` / `StateWF`) on LLBC+ / LLBC# States
  and Statements of Preservation Across Refinement and Operational Semantics.
-/
import LeanDev.LLBCSharp.StateWF.Counting
import LeanDev.LLBCSharp.Basic.Simulation
import LeanDev.LLBCSharp.LLBCPlus.RenameAnon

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
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => 0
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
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
  | .lit _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => 0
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
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

/-- Every shared loan ID `ℓ` has a canonical pointee type `τ_ref` (up to regions) matched by
    all `loan^s ℓ u` (`EqUpToRegions u.ty τ_ref`) and all `borrow^{s,r} ℓ τ` (`EqUpToRegions τ τ_ref`). -/
def State.SharedLoansTyped (Ω : State) : Prop :=
  ∀ ℓ : Loan, ∃ τ_ref : Ty,
    IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω ∧
    IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω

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
    9. `envIsEnvVal`: every environment binding stores an environment value (`Val.isEnvVal`).
    10. `sharedLoansTyped`: all `loan^s ℓ u` and `borrow^{s,r} ℓ τ` agree on pointee type up to regions. -/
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
  sharedLoansTyped : Ω.SharedLoansTyped

/-- Alias for `State.WF`. -/
abbrev StateWF (Ω : State) : Prop := Ω.WF

theorem eqUpToRegions_of_isZeroOf_badLoanShrTy {Ω : State} {h : Hole} {ℓ : Loan} {v : Val} {τ_ref : Ty}
    (hz : IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω) (huniq : h.UniqueAbsIn Ω)
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) : EqUpToRegions v.ty τ_ref :=
  Classical.byContradiction fun hnot =>
    not_isZeroOf_badLoanShrTy_of_lookup_pos hlook huniq (by simp [Val.badLoanShrTy, hnot]) hz

theorem eqUpToRegions_of_isZeroOf_badBorrowShrResTy {Ω : State} {h : Hole} {ℓ : Loan} {τ_b τ_ref : Ty}
    (hz : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) (huniq : h.UniqueAbsIn Ω)
    (hlook : Ω.lookup h = some (.borrowShr ℓ τ_b) ∨ Ω.lookup h = some (.borrowRes ℓ τ_b)) :
    EqUpToRegions τ_b τ_ref :=
  Classical.byContradiction fun hnot => by
    rcases hlook with hl | hl
    · exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hl huniq
        (by simp [Val.badBorrowShrResTy, hnot]) hz
    · exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hl huniq
        (by simp [Val.badBorrowShrResTy, hnot]) hz

private theorem hole_uniqueAbsIn_of_allUniqueAbs {Ω : State} (hall : Ω.AllUniqueAbs) (h : Hole) :
    h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn; cases h.absId? with
  | none => trivial
  | some a =>
    unfold State.AllUniqueAbs at hall
    unfold State.UniqueAbsAt
    generalize Ω.abs = As at hall ⊢
    induction As with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hall
      simp only [List.countP_cons]
      by_cases hB : (B.absId == a) = Bool.true
      · have hz0 : Bs.countP (fun C => C.absId == a) = 0 :=
          List.countP_eq_zero.mpr fun C hC hCa =>
            hall.1 ⟨C, hC, (eq_of_beq hCa).trans (eq_of_beq hB).symm⟩
        simp [hB, hz0]
      · simp only [Bool.not_eq_true] at hB; simpa [hB] using ih hall.2

theorem State.WF.eqUpToRegions_of_loanShr_borrowShrRes {Ω : State} (hΩ : Ω.WF)
    {h₁ h₂ : Hole} {ℓ : Loan} {v : Val} {τ_b : Ty}
    (hlook₁ : Ω.lookup h₁ = some (.loanShr ℓ v))
    (hlook₂ : Ω.lookup h₂ = some (.borrowShr ℓ τ_b) ∨ Ω.lookup h₂ = some (.borrowRes ℓ τ_b)) :
    EqUpToRegions v.ty τ_b := by
  obtain ⟨τ_ref, hz_l, hz_b⟩ := hΩ.sharedLoansTyped ℓ
  exact (eqUpToRegions_of_isZeroOf_badLoanShrTy hz_l
      (hole_uniqueAbsIn_of_allUniqueAbs hΩ.allUniqueAbs h₁) hlook₁).trans
    (eqUpToRegions_of_isZeroOf_badBorrowShrResTy hz_b
      (hole_uniqueAbsIn_of_allUniqueAbs hΩ.allUniqueAbs h₂) hlook₂).symm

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
    | borrowShr ℓ' _ | borrowRes ℓ' _ =>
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
  | @sharedCancel B₀ B₁ B ℓ τ v pre₁ suf₁ hloan hvals₁ _ ih =>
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
  | borrowShr _ _ => exact ⟨rfl, rfl⟩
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
  borrowShr_zero _ _ := rfl
  borrowRes_zero _ _ := rfl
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
  borrowShr_zero _ _ := rfl
  borrowRes_zero _ _ := rfl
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
  borrowShr_zero _ _ := rfl
  borrowRes_zero _ _ := rfl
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
  | lit _ | borrowShr _ _ =>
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
  | lit _ | borrowShr _ _ => simp [Val.countLoanMut]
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
  | lit _ | borrowShr _ _ => simp [Val.countBorrowMut]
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
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

theorem isZeroOf_badShr_of_freshLoan {Ω : State} {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ) (τ_ref : Ty) :
    IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω ∧ IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω := by
  have himp : ∀ u : Val, u.containsBorrowShrRes ℓ = Bool.true → u.containsLoan ℓ = Bool.true := fun u => by
    induction u with
    | pair _ _ ih₀ ih₁ => simp only [Val.containsBorrowShrRes, Val.containsLoan, Bool.or_eq_true]; exact Or.imp ih₀ ih₁
    | _ => simp_all [Val.containsBorrowShrRes, Val.containsLoan]
  refine ⟨IsZeroOf.mono (Val.badLoanShrTy_le_countLoanShr ℓ τ_ref)
      (isZeroOf_countLoanShr_iff.mpr (fun h => hfresh (State.containsLoan_of_containsLoanShr h))),
    IsZeroOf.mono (Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_ref)
      (isZeroOf_countBorrowShrRes_iff.mpr fun h => hfresh ?_)⟩
  rcases h with ⟨id, u, hg, hc⟩ | ⟨A, hA, hc⟩
  · exact Or.inl ⟨id, u, hg, himp u hc⟩
  · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
    obtain ⟨u, hu, hc⟩ := hc
    exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, himp u hc⟩⟩

/-- The empty state satisfies `State.WF`. -/
theorem State.WF.empty : State.empty.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, State.NoStackedLoanShr.empty, State.EnvIsEnvVal.empty, ?_⟩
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
  · intro ℓ
    refine ⟨.unit, ⟨fun id v h => ?_, rfl⟩, ⟨fun id v h => ?_, rfl⟩⟩
    · rw [State.empty_apply] at h; cases h
    · rw [State.empty_apply] at h; cases h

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
    (hv_env : v.isEnvVal = Bool.true := by rfl)
    (h_bsr_ty : ∀ ℓ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω →
      IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω → v.badBorrowShrResTy ℓ τ_ref = 0 :=
      by intro _ _ _ _; rfl) :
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
    hΩ.envIsEnvVal.set id hv_env, ?_⟩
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
  · intro ℓ'
    obtain ⟨τ_ref, hz_l, hz_b⟩ := hΩ.sharedLoansTyped ℓ'
    have hcnt_eq : ∀ u : Val, u.countLoanShr ℓ' = u.treeSum (fLoanShr ℓ') := fun u => by
      induction u <;> simp_all [Val.countLoanShr, Val.treeSum, fLoanShr]
    have hv_l : v.badLoanShrTy ℓ' τ_ref = 0 := by
      have := Val.badLoanShrTy_le_countLoanShr ℓ' τ_ref v
      rw [hcnt_eq, hz_shr ℓ'] at this; omega
    exact ⟨τ_ref, hz_l.of_set_zero_general id hv_l,
      hz_b.of_set_zero_general id (h_bsr_ty ℓ' τ_ref hz_l hz_b)⟩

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
  refine ⟨hΩ.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_, hΩ.noStackedLoanShr.erase id, hΩ.envIsEnvVal.erase id,
    fun ℓ => let ⟨τ_ref, hz_l, hz_b⟩ := hΩ.sharedLoansTyped ℓ; ⟨τ_ref, hz_l.of_erase id, hz_b.of_erase id⟩⟩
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

end LeanDev.LLBCSharp
