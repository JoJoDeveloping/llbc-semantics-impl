import LeanDev.LLBCSharp.IrisWP.ReorgSoundSplitPendingFinal
import LeanDev.LLBCSharp.IrisWP.OwnValShrSplit
import LeanDev.LLBCSharp.StateWF.DagWF

/-!
# Stage 2b DAG `splitPendingMutBorrowMulti` Soundness (`ReorgSoundSplitPendingMulti`)

Proves Iris simulation soundness (`reorg_splitPendingMutBorrowMulti_sound`) for
`ReorgITreeM.splitPendingMutBorrowMulti`, supporting:
1. multi-inner splitting across pairwise region-disjoint `targets`,
2. depth-≥-3 `.loanMut ℓ_r τ_r` leaves (`nestedMutShapeOk`, `!τ_r.hasShrBorrows`), and
3. nested `.borrowMut ℓ_m w` (`τ'.hasBorrows = true`) resolved via `ctx'.resBor ℓ_m := emp`
   under `hnoPendNestedBor` + `htargetNoOverlap`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section SplitPendingMultiSoundness

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ## Section 1: Pure DAG Split-Pending Helpers & Structural Lemmas -/

/-- Type side-condition for `.loanMut _ τ_r` under `SplitPendingArgOKDag`:
    either `τ_r` has no borrows, or `τ_r = .refMut ρ' _` with `ρ' ∈ R`, `nestedMutShapeOk`,
    and no shared borrows (`!τ_r.hasShrBorrows`). -/
def LoanSplitTyOKDag (R : List RegionVar) (τ : Ty) : Prop :=
  τ.hasBorrows = Bool.false ∨
  ∃ ρ' τ', τ = .refMut ρ' τ' ∧ R.contains ρ' = Bool.true ∧
    τ.hasBorrows = Bool.true ∧ τ.nestedMutShapeOk = Bool.true ∧ τ.hasShrBorrows = Bool.false

private theorem loanSplitTyOKDag_of_bool {R : List RegionVar} {τ : Ty}
    (hb : (τ.hasBorrows == Bool.false ||
      match τ with
      | .refMut ρ' _ => R.contains ρ' && τ.hasBorrows && !τ.hasShrBorrows && τ.nestedMutShapeOk
      | _ => Bool.false) = Bool.true) : LoanSplitTyOKDag R τ := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with h0 | hm
  · exact .inl h0
  · cases τ with
    | refMut ρ' τ' =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
      exact .inr ⟨ρ', τ', rfl, hm.1.1.1, hm.1.1.2, hm.2, hm.1.2⟩
    | _ => simp at hm

private theorem isNestedMutSlot_of_loanSplitTyOKDag {R : List RegionVar} {τ : Ty}
    (h : LoanSplitTyOKDag R τ) :
    isNestedMutSlot τ = Bool.true ↔ τ.hasBorrows = Bool.true := by
  rcases h with h0 | ⟨_, _, rfl, _, hb, hnm, _⟩
  · simp [isNestedMutSlot, h0]
  · simp [isNestedMutSlot, hb, hnm]

/-- Subset monotonicity for `Ty.containsAnyRegion`. -/
private theorem containsAnyRegion_mono {R₁ R₂ : List RegionVar} {τ : Ty}
    (hsub : ∀ ρ ∈ R₁, ρ ∈ R₂) (h : τ.containsAnyRegion R₁ = Bool.true) :
    τ.containsAnyRegion R₂ = Bool.true := by
  simp only [Ty.containsAnyRegion, List.any_eq_true] at h ⊢
  obtain ⟨ρ, hρ, hc⟩ := h
  exact ⟨ρ, hsub ρ hρ, hc⟩

/-- Subset monotonicity for `noShrRefIn`. -/
private theorem noShrRefIn_mono {R₁ R₂ : List RegionVar}
    (hsub : ∀ ρ ∈ R₁, ρ ∈ R₂) :
    ∀ {τ : Ty}, noShrRefIn R₂ τ = Bool.true → noShrRefIn R₁ τ = Bool.true := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => intro _; rfl
  | ref ρ τ' ih =>
    intro h
    simp only [noShrRefIn, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, ih h.2⟩
    have hm := hsub ρ (List.contains_iff_mem.mp hc)
    rw [List.contains_iff_mem.mpr hm] at h
    exact Bool.false_ne_true h.1.symm
  | refMut _ _ ih => intro h; exact ih h
  | pair _ _ ih0 ih1 | sum _ _ ih0 ih1 =>
    intro h
    simp only [noShrRefIn, Bool.and_eq_true] at h ⊢
    exact ⟨ih0 h.1, ih1 h.2⟩

/-- Subset monotonicity for `noShrProjIn`. -/
private theorem noShrProjIn_mono {R₁ R₂ : List RegionVar}
    (hsub : ∀ ρ ∈ R₁, ρ ∈ R₂) :
    ∀ {τ : Ty}, noShrProjIn R₂ τ = Bool.true → noShrProjIn R₁ τ = Bool.true := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ => intro _; rfl
  | ref ρ τ' _ =>
    intro h
    simp only [noShrProjIn, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    refine ⟨Bool.eq_false_iff.mpr fun hc => ?_, noShrRefIn_mono hsub h.2⟩
    have hm := hsub ρ (List.contains_iff_mem.mp hc)
    rw [List.contains_iff_mem.mpr hm] at h
    exact Bool.false_ne_true h.1.symm
  | refMut _ _ _ => intro h; exact noShrRefIn_mono hsub h
  | adt s =>
    intro h
    simp only [noShrProjIn, List.all_eq_true] at h ⊢
    intro idx hidx
    have h1 := h idx hidx
    cases hra : s.regionArgs[idx]? with
    | none => simp only
    | some ρ =>
      cases hrb : s.regionBackModels[idx]? with
      | none => simp only
      | some ob =>
        cases ob with
        | some _ => simp only
        | none =>
          simp only [hra, hrb, Bool.not_eq_true'] at h1 ⊢
          exact Bool.eq_false_iff.mpr fun hc => by
            rw [List.contains_iff_mem.mpr (hsub ρ (List.contains_iff_mem.mp hc))] at h1
            cases h1
  | pair _ _ ih0 ih1 | sum _ _ ih0 ih1 =>
    intro h
    simp only [noShrProjIn, Bool.and_eq_true] at h ⊢
    exact ⟨ih0 h.1, ih1 h.2⟩

/-- Subset monotonicity for `noShrPipeSymB`. -/
private theorem noShrPipeSymB_mono {R₁ R₂ : List RegionVar}
    (hsub : ∀ ρ ∈ R₁, ρ ∈ R₂) :
    ∀ {v : Val}, noShrPipeSymB R₂ v = Bool.true → noShrPipeSymB R₁ v = Bool.true := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | loanMut _ _
  | borrowRes _ _ | ignored _ => intro _; rfl
  | borrowShr _ _ => intro h; exact h
  | symB _ τ_s =>
    intro h
    simp only [noShrPipeSymB, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
    rcases h with hno | hproj
    · by_cases hc : τ_s.containsAnyRegion R₁ = Bool.true
      · rw [containsAnyRegion_mono hsub hc] at hno; cases hno
      · exact .inl (Bool.eq_false_iff.mpr hc)
    · exact .inr (noShrProjIn_mono hsub hproj)
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => intro h; exact ih h
  | pair _ _ ih0 ih1 =>
    intro h
    simp only [noShrPipeSymB, Bool.and_eq_true] at h ⊢
    exact ⟨ih0 h.1, ih1 h.2⟩

/-- Aggregate fractional borrow map for concrete `.borrowShr` leaves matching `R`. -/
def borLeavesFrac (R : List RegionVar) (bs : List (RegionVar × Loan × PosFrac)) : FracMap :=
  bs.foldr (fun e acc => if R.contains e.1 then FracMap.add (FracMap.single e.2.1 e.2.2.toShrFrac) acc else acc) FracMap.empty

theorem borLeavesFrac_nil (R : List RegionVar) : borLeavesFrac R [] = FracMap.empty := rfl

theorem borLeavesFrac_empty_reg (bs : List (RegionVar × Loan × PosFrac)) :
    borLeavesFrac [] bs = FracMap.empty := by
  induction bs with
  | nil => rfl
  | cons e rest ih => simp [borLeavesFrac] at ih ⊢; exact ih

theorem borLeavesFrac_append (R : List RegionVar) (bs₀ bs₁ : List (RegionVar × Loan × PosFrac)) :
    borLeavesFrac R (bs₀ ++ bs₁) = FracMap.add (borLeavesFrac R bs₀) (borLeavesFrac R bs₁) := by
  induction bs₀ with
  | nil => simp [borLeavesFrac]
  | cons e rest ih =>
    dsimp only [List.cons_append, borLeavesFrac, List.foldr_cons] at ih ⊢
    split
    · rw [ih, FracMap.add_assoc]
    · exact ih

theorem borLeavesFrac_append_disjoint {R₁ R₂ : List RegionVar} (hdisj : R₁.Disjoint R₂)
    (bs : List (RegionVar × Loan × PosFrac)) :
    FracMap.add (borLeavesFrac R₁ bs) (borLeavesFrac R₂ bs) = borLeavesFrac (R₁ ++ R₂) bs := by
  induction bs with
  | nil => simp [borLeavesFrac]
  | cons e rest ih =>
    dsimp only [borLeavesFrac, List.foldr_cons] at ih ⊢
    by_cases h1 : R₁.contains e.1 = Bool.true
    · have h2 : R₂.contains e.1 = Bool.false := Bool.eq_false_iff.mpr fun hm =>
        hdisj (List.contains_iff_mem.mp h1) (List.contains_iff_mem.mp hm)
      have h12 : (R₁ ++ R₂).contains e.1 = Bool.true :=
        List.contains_iff_mem.mpr (List.mem_append_left _ (List.contains_iff_mem.mp h1))
      simp only [h1, h2, h12, Bool.false_eq_true, ↓reduceIte]
      rw [FracMap.add_assoc, ih]
    · have h1f : R₁.contains e.1 = Bool.false := Bool.eq_false_iff.mpr h1
      by_cases h2 : R₂.contains e.1 = Bool.true
      · have h12 : (R₁ ++ R₂).contains e.1 = Bool.true :=
          List.contains_iff_mem.mpr (List.mem_append_right _ (List.contains_iff_mem.mp h2))
        simp only [h1f, h2, h12, Bool.false_eq_true, ↓reduceIte]
        rw [← FracMap.add_assoc, FracMap.add_comm _ (FracMap.single _ _), FracMap.add_assoc, ih]
      · have h2f : R₂.contains e.1 = Bool.false := Bool.eq_false_iff.mpr h2
        have h12f : (R₁ ++ R₂).contains e.1 = Bool.false := Bool.eq_false_iff.mpr fun hm => by
          rcases List.mem_append.mp (List.contains_iff_mem.mp hm) with hm1 | hm2
          · exact h1 (List.contains_iff_mem.mpr hm1)
          · exact h2 (List.contains_iff_mem.mpr hm2)
        simp only [h1f, h2f, h12f, Bool.false_eq_true, ↓reduceIte]
        exact ih

theorem borLeavesFrac_targets_foldr :
    ∀ {targets : List SplitPendingTarget},
      targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) →
      ∀ (bs : List (RegionVar × Loan × PosFrac)),
        targets.foldr (fun t acc => FracMap.add (borLeavesFrac t.R_reg bs) acc) FracMap.empty =
          borLeavesFrac (targets.flatMap SplitPendingTarget.R_reg) bs
  | [], _, bs => by simp [borLeavesFrac_empty_reg]
  | t :: ts, hpw, bs => by
    obtain ⟨hdisj_hd, hpw_tl⟩ := List.pairwise_cons.mp hpw
    have hdisj_flat : t.R_reg.Disjoint (ts.flatMap SplitPendingTarget.R_reg) := by
      intro ρ h1 h2
      obtain ⟨t', ht', hρ'⟩ := List.mem_flatMap.mp h2
      exact hdisj_hd t' ht' h1 hρ'
    simp only [List.foldr_cons, List.flatMap_cons]
    rw [borLeavesFrac_targets_foldr hpw_tl bs, borLeavesFrac_append_disjoint hdisj_flat bs]

theorem SplitPendingArgOKDag.no_loanShr {R : List RegionVar} {v : Val} {τ : Ty}
    (h : SplitPendingArgOKDag R v τ = Bool.true) :
    ∀ ℓ, v.containsLoanShr ℓ = Bool.false := by
  intro ℓ
  induction v generalizing τ with
  | lit l => cases l <;> simp [Val.containsLoanShr]
  | rawPtr _ _ _ | sym _ _ | symB _ _ | loanMut _ _ | borrowShr _ _ => simp [Val.containsLoanShr]
  | borrowMut _ w ih =>
    cases τ with
    | refMut _ τ' => simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h; exact ih h.2
    | _ => simp [SplitPendingArgOKDag] at h
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ => simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h; exact ih h.2
    | _ => simp [SplitPendingArgOKDag] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      simp [Val.containsLoanShr, ih₀ h.1, ih₁ h.2]
    | _ => simp [SplitPendingArgOKDag] at h
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOKDag] at h

theorem splitPendingByTyDag_containsBorrowShrRes_exists {targets : List SplitPendingTarget}
    {v : Val} {τ : Ty} {ℓ : Loan}
    (hsplit : SplitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v τ = Bool.true)
    (hc : v.containsBorrowShrRes ℓ = Bool.true) :
    ∃ t ∈ targets, (splitPendingByTyDag t.R_reg v τ).2.1.any (Val.containsTopBorrowShrRes ℓ) = Bool.true := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes] at hc
  | borrowRes _ _ | loanShr _ _ => cases τ <;> simp [SplitPendingArgOKDag] at hsplit
  | borrowShr ℓ_s τ_v =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [Val.containsBorrowShrRes, beq_iff_eq] at hc
      have hmem : ρ' ∈ targets.flatMap SplitPendingTarget.R_reg := List.contains_iff_mem.mp hsplit.1.1.1.1
      obtain ⟨t, ht, hρ⟩ := List.mem_flatMap.mp hmem
      refine ⟨t, ht, ?_⟩
      simp only [splitPendingByTyDag, List.contains_iff_mem.mpr hρ, ↓reduceIte,
        List.any_cons, List.any_nil, Bool.or_false, Val.containsTopBorrowShrRes, hc, beq_self_eq_true]
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      obtain ⟨t, ht, hwt⟩ := ih hsplit.2 hc
      refine ⟨t, ht, ?_⟩
      dsimp only [splitPendingByTyDag]
      split
      · simp [hwt]
      · exact hwt
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | left w _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      exact ih hsplit.2 hc
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | right w _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      exact ih hsplit.2 hc
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hc
      rcases hc with hc0 | hc1
      · obtain ⟨t, ht, h0⟩ := ih₀ hsplit.1 hc0
        exact ⟨t, ht, by simp [splitPendingByTyDag, List.any_append, h0]⟩
      · obtain ⟨t, ht, h1⟩ := ih₁ hsplit.2 hc1
        exact ⟨t, ht, by simp [splitPendingByTyDag, List.any_append, h1]⟩
    | _ => simp [SplitPendingArgOKDag] at hsplit

/-- Collect loan IDs of nested Case-B `.loanMut ℓ_r τ_r` leaves under `R` (recursing across
    matching `.borrowMut` layers for depth ≥ 3). -/
def outerNestedLoanIdsDag (R : List RegionVar) : Val → Ty → List Loan
  | .loanMut ℓ_r τ_r, .refMut ρ' _ => if R.contains ρ' && τ_r.containsAnyRegion R then [ℓ_r] else []
  | .borrowMut _ w, .refMut ρ' τ' => if R.contains ρ' then outerNestedLoanIdsDag R w τ' else []
  | .left w _, .sum τ₀ _ => outerNestedLoanIdsDag R w τ₀
  | .right w _, .sum _ τ₁ => outerNestedLoanIdsDag R w τ₁
  | .pair v₀ v₁, .pair τ₀ τ₁ => outerNestedLoanIdsDag R v₀ τ₀ ++ outerNestedLoanIdsDag R v₁ τ₁
  | _, _ => []

/-- Collect `(ℓ_r, τ_r, v_full)` triples for Case-B `.loanMut` leaves in `v` matched with `v_full`,
    recursing across matching `.borrowMut` layers for depth ≥ 3. -/
def outerNestedLoanValsDag (R : List RegionVar) : Val → Ty → LLBC.Val → List (Loan × Ty × LLBC.Val)
  | .loanMut ℓ_r τ_r, .refMut ρ' _, v_full =>
      if R.contains ρ' && τ_r.containsAnyRegion R then [(ℓ_r, τ_r, v_full)] else []
  | .borrowMut _ w, .refMut ρ' τ', .borrowMut _ w_full =>
      if R.contains ρ' then outerNestedLoanValsDag R w τ' w_full else []
  | .left w _, .sum τ₀ _, .left w_full _ => outerNestedLoanValsDag R w τ₀ w_full
  | .right w _, .sum _ τ₁, .right w_full _ => outerNestedLoanValsDag R w τ₁ w_full
  | .pair v₀ v₁, .pair τ₀ τ₁, .pair v₀_f v₁_f =>
      outerNestedLoanValsDag R v₀ τ₀ v₀_f ++ outerNestedLoanValsDag R v₁ τ₁ v₁_f
  | _, _, _ => []

private theorem outerNestedLoanIdsDag_eq_nil_of_hasBorrows_false {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty},
      τ.hasBorrows = Bool.false → outerNestedLoanIdsDag R v τ = []
  | .loanMut _ _, τ, hb | .borrowMut _ _, τ, hb => by
    cases τ <;> simp [Ty.hasBorrows] at hb <;> simp [outerNestedLoanIdsDag]
  | .left w _, τ, hb => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simpa [outerNestedLoanIdsDag] using outerNestedLoanIdsDag_eq_nil_of_hasBorrows_false hb.1
    | _ => simp [outerNestedLoanIdsDag]
  | .right w _, τ, hb => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simpa [outerNestedLoanIdsDag] using outerNestedLoanIdsDag_eq_nil_of_hasBorrows_false hb.2
    | _ => simp [outerNestedLoanIdsDag]
  | .pair v₀ v₁, τ, hb => by
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [outerNestedLoanIdsDag,
        outerNestedLoanIdsDag_eq_nil_of_hasBorrows_false hb.1,
        outerNestedLoanIdsDag_eq_nil_of_hasBorrows_false hb.2]
    | _ => simp [outerNestedLoanIdsDag]
  | .lit _, τ, _ | .rawPtr _ _ _, τ, _ | .bot _, τ, _ | .sym _ _, τ, _
  | .loanShr _ _, τ, _ | .borrowShr _ _, τ, _ | .borrowRes _ _, τ, _
  | .symB _ _, τ, _ | .ignored _, τ, _ => by
    cases τ <;> simp [outerNestedLoanIdsDag]

private theorem splitPendingByTyDag_eq_of_containsAnyRegion_false {R R_all : List RegionVar} :
    ∀ {v : Val} {τ : Ty},
      SplitPendingArgOKDag R_all v τ = Bool.true →
      τ.containsAnyRegion R = Bool.false →
      (splitPendingByTyDag R v τ).2 = ([], [])
  | .lit _, τ, _, _ | .rawPtr _ _ _, τ, _, _ | .bot _, τ, _, _ | .sym _ _, τ, _, _
  | .loanShr _ _, τ, _, _ | .borrowRes _ _, τ, _, _ | .ignored _, τ, _, _ => by
    cases τ <;> simp [splitPendingByTyDag]
  | .borrowShr _ _, τ, _, hc => by
    cases τ with
    | ref ρ' τ' =>
      have hnotR : R.contains ρ' = Bool.false := Bool.eq_false_iff.mpr fun hmem => by
        have hc' : (Ty.ref ρ' τ').containsAnyRegion R = Bool.true := by
          simp only [Ty.containsAnyRegion, List.any_eq_true]
          exact ⟨ρ', List.contains_iff_mem.mp hmem, by simp [Ty.containsRegion]⟩
        rw [hc'] at hc; cases hc
      simp only [splitPendingByTyDag, hnotR, Bool.false_eq_true, ↓reduceIte]
    | _ => simp [splitPendingByTyDag]
  | .symB σ τ_s, τ, hok, hc => by
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨rfl, _⟩
    simp [splitPendingByTyDag, hc]
  | .loanMut ℓ_r τ_r, τ, hok, hc => by
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨rfl, _⟩
    cases τ_r <;> simp [splitPendingByTyDag, hc]
  | .borrowMut ℓ_b w, τ, hok, hc => by
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      have hρ_mem : ρ' ∈ (Ty.refMut ρ' τ').allRegions := by simp [Ty.allRegions]
      have hnotR : R.contains ρ' = Bool.false := Bool.eq_false_iff.mpr fun hmem => by
        have hc' : (Ty.refMut ρ' τ').containsAnyRegion R = Bool.true := by
          simp only [Ty.containsAnyRegion, List.any_eq_true]
          exact ⟨ρ', List.contains_iff_mem.mp hmem, by simp [Ty.containsRegion]⟩
        rw [hc'] at hc; cases hc
      have hsub_c : τ'.containsAnyRegion R = Bool.false := Bool.eq_false_iff.mpr fun hmem => by
        simp only [Ty.containsAnyRegion, List.any_eq_true] at hmem
        obtain ⟨ρ, hρ, hc_in⟩ := hmem
        have hc' : (Ty.refMut ρ' τ').containsAnyRegion R = Bool.true := by
          simp only [Ty.containsAnyRegion, List.any_eq_true]
          exact ⟨ρ, hρ, by simp [Ty.containsRegion, hc_in]⟩
        rw [hc'] at hc; cases hc
      have ih := splitPendingByTyDag_eq_of_containsAnyRegion_false (R := R) (R_all := R_all)
        (v := w) (τ := τ') hok.2 hsub_c
      dsimp only [splitPendingByTyDag]; rw [hnotR]; simp only [Bool.false_eq_true, ↓reduceIte, ih]
    | _ => simp [SplitPendingArgOKDag] at hok
  | .left w _, τ, hok, hc => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      have hc0 : τ₀.containsAnyRegion R = Bool.false := Bool.eq_false_iff.mpr fun hmem => by
        simp only [Ty.containsAnyRegion, List.any_eq_true] at hmem
        obtain ⟨ρ, hρ, hc_in⟩ := hmem
        have hc' : (Ty.sum τ₀ τ₁).containsAnyRegion R = Bool.true := by
          simp only [Ty.containsAnyRegion, List.any_eq_true]
          exact ⟨ρ, hρ, by simp [Ty.containsRegion, hc_in]⟩
        rw [hc'] at hc; cases hc
      have ih := splitPendingByTyDag_eq_of_containsAnyRegion_false (R := R) (R_all := R_all) hok.2 hc0
      dsimp only [splitPendingByTyDag]; simp [ih]
    | _ => simp [SplitPendingArgOKDag] at hok
  | .right w _, τ, hok, hc => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      have hc1 : τ₁.containsAnyRegion R = Bool.false := Bool.eq_false_iff.mpr fun hmem => by
        simp only [Ty.containsAnyRegion, List.any_eq_true] at hmem
        obtain ⟨ρ, hρ, hc_in⟩ := hmem
        have hc' : (Ty.sum τ₀ τ₁).containsAnyRegion R = Bool.true := by
          simp only [Ty.containsAnyRegion, List.any_eq_true]
          exact ⟨ρ, hρ, by simp [Ty.containsRegion, hc_in]⟩
        rw [hc'] at hc; cases hc
      have ih := splitPendingByTyDag_eq_of_containsAnyRegion_false (R := R) (R_all := R_all) hok.2 hc1
      dsimp only [splitPendingByTyDag]; simp [ih]
    | _ => simp [SplitPendingArgOKDag] at hok
  | .pair v₀ v₁, τ, hok, hc => by
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      have hc0 : τ₀.containsAnyRegion R = Bool.false := Bool.eq_false_iff.mpr fun hmem => by
        simp only [Ty.containsAnyRegion, List.any_eq_true] at hmem
        obtain ⟨ρ, hρ, hc_in⟩ := hmem
        have hc' : (Ty.pair τ₀ τ₁).containsAnyRegion R = Bool.true := by
          simp only [Ty.containsAnyRegion, List.any_eq_true]
          exact ⟨ρ, hρ, by simp [Ty.containsRegion, hc_in]⟩
        rw [hc'] at hc; cases hc
      have hc1 : τ₁.containsAnyRegion R = Bool.false := Bool.eq_false_iff.mpr fun hmem => by
        simp only [Ty.containsAnyRegion, List.any_eq_true] at hmem
        obtain ⟨ρ, hρ, hc_in⟩ := hmem
        have hc' : (Ty.pair τ₀ τ₁).containsAnyRegion R = Bool.true := by
          simp only [Ty.containsAnyRegion, List.any_eq_true]
          exact ⟨ρ, hρ, by simp [Ty.containsRegion, hc_in]⟩
        rw [hc'] at hc; cases hc
      have ih0 := splitPendingByTyDag_eq_of_containsAnyRegion_false (R := R) (R_all := R_all) hok.1 hc0
      have ih1 := splitPendingByTyDag_eq_of_containsAnyRegion_false (R := R) (R_all := R_all) hok.2 hc1
      dsimp only [splitPendingByTyDag]
      have h0a : (splitPendingByTyDag R v₀ τ₀).2.1 = [] := congrArg Prod.fst ih0
      have h0b : (splitPendingByTyDag R v₀ τ₀).2.2 = [] := congrArg Prod.snd ih0
      have h1a : (splitPendingByTyDag R v₁ τ₁).2.1 = [] := congrArg Prod.fst ih1
      have h1b : (splitPendingByTyDag R v₁ τ₁).2.2 = [] := congrArg Prod.snd ih1
      simp [h0a, h0b, h1a, h1b]
    | _ => simp [SplitPendingArgOKDag] at hok

theorem splitPendingByTyDag_outer_props {R : List RegionVar} {v : Val} {τ : Ty}
    (h : SplitPendingArgOKDag R v τ = Bool.true) :
    ((splitPendingByTyDag R v τ).1.containsBorrowMut = fun _ => Bool.false) ∧
    (∀ ℓ, (splitPendingByTyDag R v τ).1.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, (splitPendingByTyDag R v τ).1.containsBorrowShrRes ℓ = Bool.false) ∧
    (∀ ℓ_r τ_r, (ℓ_r, τ_r) ∈ activeLoanMutTys (splitPendingByTyDag R v τ).1 →
      LoanSplitTyOKDag R τ_r ∧ v.countLoanMut ℓ_r ≥ 1) ∧
    nestedAbsValNoNestedRef (splitPendingByTyDag R v τ).1 = Bool.true := by
  induction v generalizing τ with
  | lit l =>
    cases l <;> cases τ <;> simp [SplitPendingArgOKDag] at h <;>
      simp [splitPendingByTyDag, Val.containsBorrowMut, Val.containsLoanShr, Val.containsBorrowShrRes,
        activeLoanMutTys, nestedAbsValNoNestedRef]
  | rawPtr _ _ _ =>
    cases τ <;> simp [SplitPendingArgOKDag] at h
    simp [splitPendingByTyDag, Val.containsBorrowMut, Val.containsLoanShr, Val.containsBorrowShrRes,
      activeLoanMutTys, nestedAbsValNoNestedRef]
  | sym _ _ =>
    simp [splitPendingByTyDag, Val.containsBorrowMut, Val.containsLoanShr, Val.containsBorrowShrRes,
      activeLoanMutTys, nestedAbsValNoNestedRef]
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hb⟩
    have hok := loanSplitTyOKDag_of_bool hb
    have hfst : (splitPendingByTyDag R (.loanMut ℓ_r τ_r) τ_r).1 = .loanMut ℓ_r τ_r := by
      cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
      split <;> rfl
    rw [hfst]
    refine ⟨rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · intro ℓ' τ' hp
      simp only [activeLoanMutTys, List.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      exact ⟨hok, by simp [Val.countLoanMut]⟩
    · rcases hok with h0 | ⟨_, _, rfl, _, _, hnm, _⟩
      · simp [nestedAbsValNoNestedRef]
      · simp [nestedAbsValNoNestedRef]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      have ih' := ih h.2
      simp only [splitPendingByTyDag, h.1.1, ↓reduceIte]
      rcases ih' with ⟨hb, hls, hbr, halm, hnr⟩
      refine ⟨hb, hls, hbr, ?_, hnr⟩
      intro ℓ_r τ_r hp
      obtain ⟨hok, hcnt⟩ := halm ℓ_r τ_r hp
      exact ⟨hok, by simpa [Val.countLoanMut] using hcnt⟩
    | _ => simp [SplitPendingArgOKDag] at h
  | symB σ τ_s =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩
    dsimp only [splitPendingByTyDag]
    by_cases hc : τ_s.containsAnyRegion R = Bool.true
    · simp [hc, Val.containsBorrowMut, Val.containsLoanShr, Val.containsBorrowShrRes,
        activeLoanMutTys, nestedAbsValNoNestedRef]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl, (fun _ _ hp => by cases hp), rfl⟩
  | left w τ₁_v ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      obtain ⟨hb, hls, hbr, halm, hnr⟩ := ih h.2
      refine ⟨hb, hls, hbr, ?_, hnr⟩
      intro ℓ_r τ_r hp
      obtain ⟨hok, hcnt⟩ := halm ℓ_r τ_r hp
      exact ⟨hok, by simpa [Val.countLoanMut] using hcnt⟩
    | _ => simp [SplitPendingArgOKDag] at h
  | right w τ₀_v ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      obtain ⟨hb, hls, hbr, halm, hnr⟩ := ih h.2
      refine ⟨hb, hls, hbr, ?_, hnr⟩
      intro ℓ_r τ_r hp
      obtain ⟨hok, hcnt⟩ := halm ℓ_r τ_r hp
      exact ⟨hok, by simpa [Val.countLoanMut] using hcnt⟩
    | _ => simp [SplitPendingArgOKDag] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      obtain ⟨hb0, hls0, hbr0, halm0, hnr0⟩ := ih₀ h.1
      obtain ⟨hb1, hls1, hbr1, halm1, hnr1⟩ := ih₁ h.2
      dsimp only [splitPendingByTyDag]
      refine ⟨funext fun ℓ => by simp [Val.containsBorrowMut, congrFun hb0 ℓ, congrFun hb1 ℓ],
        fun ℓ => by simp [Val.containsLoanShr, hls0 ℓ, hls1 ℓ],
        fun ℓ => by simp [Val.containsBorrowShrRes, hbr0 ℓ, hbr1 ℓ], ?_, ?_⟩
      · intro ℓ_r τ_r hp
        simp only [activeLoanMutTys, List.mem_append] at hp
        rcases hp with hp | hp
        · obtain ⟨hok, hcnt⟩ := halm0 ℓ_r τ_r hp
          exact ⟨hok, by simp [Val.countLoanMut]; omega⟩
        · obtain ⟨hok, hcnt⟩ := halm1 ℓ_r τ_r hp
          exact ⟨hok, by simp [Val.countLoanMut]; omega⟩
      · simp [nestedAbsValNoNestedRef, hnr0, hnr1]
    | _ => simp [SplitPendingArgOKDag] at h
  | borrowShr _ _ =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      simp only [splitPendingByTyDag, h.1.1.1.1, ↓reduceIte]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl, (fun _ _ hp => by cases hp), rfl⟩
    | _ => simp [SplitPendingArgOKDag] at h
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOKDag] at h

theorem splitPendingByTyDag_sub_props {R R_all : List RegionVar} {v : Val} {τ : Ty}
    (_hsub : ∀ ρ ∈ R, ρ ∈ R_all)
    (hok : SplitPendingArgOKDag R_all v τ = Bool.true)
    (hnov : SplitPendingTargetNoOverlap R v τ = Bool.true) :
    (∀ w ∈ (splitPendingByTyDag R v τ).2.1,
      ((∃ ℓ_b τ', w = .borrowMut ℓ_b (.ignored τ') ∧
          τ'.nestedMutShapeOk = Bool.true ∧
          (τ'.hasBorrows = Bool.true → ℓ_b ∈ nestedBorrowMutIds v τ) ∧
          v.countBorrowMut ℓ_b ≥ 1) ∨
       (∃ ℓ_s τ_v, w = .borrowShr ℓ_s τ_v)) ∧
      w.containsLoanShr = (fun _ => Bool.false) ∧
      w.containsLoanMut = (fun _ => Bool.false) ∧
      valAllSymBs w = [] ∧
      nestedAbsValNoNestedRef w = Bool.true) ∧
    (∀ p ∈ (splitPendingByTyDag R v τ).2.2,
      (∃ σ τ_s, p = .projBorrows σ τ_s R ∧ v.containsSym σ = Bool.true ∧
        σ ∈ valAllSymBs v ∧ τ_s.containsAnyRegion R = Bool.true) ∨
      (∃ ℓ_r τ_r, p = .pendingProjBorrows ℓ_r τ_r R ∧
        ℓ_r ∈ outerNestedLoanIdsDag R_all v τ ∧
        LoanSplitTyOKDag R_all τ_r ∧
        τ_r.hasBorrows = Bool.true ∧
        τ_r.containsAnyRegion R = Bool.true ∧
        v.countLoanMut ℓ_r ≥ 1)) := by
  induction v generalizing τ with
  | lit l =>
    cases l <;> cases τ <;> simp [SplitPendingArgOKDag] at hok <;>
      exact ⟨fun _ hw => by simp [splitPendingByTyDag] at hw, fun _ hp => by simp [splitPendingByTyDag] at hp⟩
  | rawPtr _ _ _ =>
    cases τ <;> simp [SplitPendingArgOKDag] at hok
    exact ⟨fun _ hw => by simp [splitPendingByTyDag] at hw, fun _ hp => by simp [splitPendingByTyDag] at hp⟩
  | sym _ _ =>
    exact ⟨fun _ hw => by simp [splitPendingByTyDag] at hw, fun _ hp => by simp [splitPendingByTyDag] at hp⟩
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨rfl, hb⟩
    have hlo := loanSplitTyOKDag_of_bool hb
    cases hτ : τ_r with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTyDag]
      constructor
      · intro w hw; split at hw <;> cases hw
      · intro p hp; split at hp
        · rename_i hcon
          simp only [List.mem_singleton] at hp; subst hp
          rcases hlo with h0 | ⟨ρ₀, τ₀, heq, hmemAll, hb_true, hnm, hns⟩
          · rw [hτ] at h0
            rw [ty_containsAnyRegion_false_of_hasBorrows_false h0] at hcon; cases hcon
          · rw [hτ] at heq; cases heq
            have hconAll : τ_r.containsAnyRegion R_all = Bool.true := by
              rw [hτ]; simp only [Ty.containsAnyRegion, List.any_eq_true]
              exact ⟨ρ', List.contains_iff_mem.mp hmemAll, by simp [Ty.containsRegion]⟩
            refine .inr ⟨ℓ_r, .refMut ρ' τ', rfl, ?_, ?_, ?_, hcon, by simp [Val.countLoanMut]⟩
            · have hmemAll' : ρ' ∈ R_all := List.contains_iff_mem.mp hmemAll
              simp [outerNestedLoanIdsDag, hmemAll', hτ ▸ hconAll]
            · exact .inr ⟨ρ', τ', rfl, hmemAll, hτ ▸ hb_true, hτ ▸ hnm, hτ ▸ hns⟩
            · exact hτ ▸ hb_true
        · cases hp
    | _ =>
      exact ⟨fun _ hw => by simp [splitPendingByTyDag] at hw, fun _ hp => by simp [splitPendingByTyDag] at hp⟩
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      simp only [SplitPendingTargetNoOverlap, Bool.and_eq_true, Bool.not_eq_true'] at hnov
      rcases hok with ⟨⟨⟨hmemAll, hnm⟩, _⟩, hok_w⟩
      rcases hnov with ⟨hno_ov, hnov_w⟩
      by_cases hmem : R.contains ρ' = Bool.true
      · have hc_false : τ'.containsAnyRegion R = Bool.false := by
          simp only [hmem, Bool.true_and] at hno_ov; exact hno_ov
        have hnil := splitPendingByTyDag_eq_of_containsAnyRegion_false (R := R) (R_all := R_all) hok_w hc_false
        dsimp only [splitPendingByTyDag]; rw [hmem]
        have hws : (splitPendingByTyDag R w τ').2.1 = [] := congrArg Prod.fst hnil
        have hps : (splitPendingByTyDag R w τ').2.2 = [] := congrArg Prod.snd hnil
        rw [hws, hps, List.append_nil]
        constructor
        · intro z hz; simp only [↓reduceIte, List.mem_singleton] at hz; subst hz
          refine ⟨.inl ⟨ℓ_b, τ', rfl, hnm, fun hb => by simp [nestedBorrowMutIds, hb], by simp [Val.countBorrowMut]⟩,
            rfl, rfl, rfl, by simp [nestedAbsValNoNestedRef, nestedAbsBorrowMutPayloadOK]⟩
        · intro p hp; cases hp
      · dsimp only [splitPendingByTyDag]; rw [Bool.eq_false_iff.mpr hmem]
        obtain ⟨ihv, ihp⟩ := ih hok_w hnov_w
        constructor
        · intro z hz
          obtain ⟨hcase, h1, h2, h4, h5⟩ := ihv z hz
          refine ⟨?_, h1, h2, h4, h5⟩
          rcases hcase with ⟨ℓ', τ'', rfl, hnm', hbor', hcnt⟩ | ⟨ℓ_s, τ_v, rfl⟩
          · exact .inl ⟨ℓ', τ'', rfl, hnm', fun hb => by simp only [nestedBorrowMutIds, List.mem_append]; exact .inr (hbor' hb),
              by simp [Val.countBorrowMut]; omega⟩
          · exact .inr ⟨ℓ_s, τ_v, rfl⟩
        · intro p hp
          rcases ihp p hp with ⟨σ, τ_s, rfl, hs1, hs2, hs3⟩ | ⟨ℓ_r, τ_r, rfl, hl1, hl2, hl3, hl4, hl5⟩
          · exact .inl ⟨σ, τ_s, rfl, hs1, hs2, hs3⟩
          · refine .inr ⟨ℓ_r, τ_r, rfl, ?_, hl2, hl3, hl4, by simp [Val.countLoanMut]; omega⟩
            simp [outerNestedLoanIdsDag, List.contains_iff_mem.mp hmemAll, hl1]
    | _ => simp [SplitPendingArgOKDag] at hok
  | borrowShr ℓ_s τ_v =>
    cases τ with
    | ref ρ' τ' =>
      dsimp only [splitPendingByTyDag]
      split
      · constructor
        · intro w hw; simp only [List.mem_singleton] at hw; subst hw
          exact ⟨.inr ⟨ℓ_s, τ_v, rfl⟩, rfl, rfl, rfl, rfl⟩
        · intro p hp; cases hp
      · exact ⟨fun _ hw => (by cases hw), fun _ hp => (by cases hp)⟩
    | _ => simp [SplitPendingArgOKDag] at hok
  | symB σ τ_s =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨rfl, _⟩
    dsimp only [splitPendingByTyDag]
    constructor
    · intro w hw; split at hw <;> cases hw
    · intro p hp; split at hp
      · rename_i hc
        simp only [List.mem_singleton] at hp; subst hp
        exact .inl ⟨σ, τ_s, rfl, by simp [Val.containsSym], by simp [valAllSymBs], hc⟩
      · cases hp
  | left w τ₁_v ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      simp only [SplitPendingTargetNoOverlap] at hnov
      obtain ⟨ihv, ihp⟩ := ih hok.2 hnov
      dsimp only [splitPendingByTyDag]
      constructor
      · intro z hz
        obtain ⟨hcase, h1, h2, h4, h5⟩ := ihv z hz
        refine ⟨?_, h1, h2, h4, h5⟩
        rcases hcase with ⟨ℓ', τ'', rfl, hnm', hbor', hcnt⟩ | ⟨ℓ_s, τ_v, rfl⟩
        · exact .inl ⟨ℓ', τ'', rfl, hnm', hbor', by simpa [Val.countBorrowMut] using hcnt⟩
        · exact .inr ⟨ℓ_s, τ_v, rfl⟩
      · intro p hp
        rcases ihp p hp with ⟨σ, τ_s, rfl, hs1, hs2, hs3⟩ | ⟨ℓ_r, τ_r, rfl, hl1, hl2, hl3, hl4, hl5⟩
        · exact .inl ⟨σ, τ_s, rfl, hs1, hs2, hs3⟩
        · exact .inr ⟨ℓ_r, τ_r, rfl, hl1, hl2, hl3, hl4, by simpa [Val.countLoanMut] using hl5⟩
    | _ => simp [SplitPendingArgOKDag] at hok
  | right w τ₀_v ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      simp only [SplitPendingTargetNoOverlap] at hnov
      obtain ⟨ihv, ihp⟩ := ih hok.2 hnov
      dsimp only [splitPendingByTyDag]
      constructor
      · intro z hz
        obtain ⟨hcase, h1, h2, h4, h5⟩ := ihv z hz
        refine ⟨?_, h1, h2, h4, h5⟩
        rcases hcase with ⟨ℓ', τ'', rfl, hnm', hbor', hcnt⟩ | ⟨ℓ_s, τ_v, rfl⟩
        · exact .inl ⟨ℓ', τ'', rfl, hnm', hbor', by simpa [Val.countBorrowMut] using hcnt⟩
        · exact .inr ⟨ℓ_s, τ_v, rfl⟩
      · intro p hp
        rcases ihp p hp with ⟨σ, τ_s, rfl, hs1, hs2, hs3⟩ | ⟨ℓ_r, τ_r, rfl, hl1, hl2, hl3, hl4, hl5⟩
        · exact .inl ⟨σ, τ_s, rfl, hs1, hs2, hs3⟩
        · exact .inr ⟨ℓ_r, τ_r, rfl, hl1, hl2, hl3, hl4, by simpa [Val.countLoanMut] using hl5⟩
    | _ => simp [SplitPendingArgOKDag] at hok
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hok
      simp only [SplitPendingTargetNoOverlap, Bool.and_eq_true] at hnov
      obtain ⟨ihv0, ihp0⟩ := ih₀ hok.1 hnov.1
      obtain ⟨ihv1, ihp1⟩ := ih₁ hok.2 hnov.2
      dsimp only [splitPendingByTyDag]
      constructor
      · intro z hz; simp only [List.mem_append] at hz
        rcases hz with hz | hz
        · obtain ⟨hcase, h1, h2, h4, h5⟩ := ihv0 z hz
          refine ⟨?_, h1, h2, h4, h5⟩
          rcases hcase with ⟨ℓ', τ'', rfl, hnm', hbor', hcnt⟩ | ⟨ℓ_s, τ_v, rfl⟩
          · exact .inl ⟨ℓ', τ'', rfl, hnm', fun hb => List.mem_append_left _ (hbor' hb), by simp [Val.countBorrowMut]; omega⟩
          · exact .inr ⟨ℓ_s, τ_v, rfl⟩
        · obtain ⟨hcase, h1, h2, h4, h5⟩ := ihv1 z hz
          refine ⟨?_, h1, h2, h4, h5⟩
          rcases hcase with ⟨ℓ', τ'', rfl, hnm', hbor', hcnt⟩ | ⟨ℓ_s, τ_v, rfl⟩
          · exact .inl ⟨ℓ', τ'', rfl, hnm', fun hb => List.mem_append_right _ (hbor' hb), by simp [Val.countBorrowMut]; omega⟩
          · exact .inr ⟨ℓ_s, τ_v, rfl⟩
      · intro p hp; simp only [List.mem_append] at hp
        rcases hp with hp | hp
        · rcases ihp0 p hp with ⟨σ, τ_s, rfl, hs1, hs2, hs3⟩ | ⟨ℓ_r, τ_r, rfl, hl1, hl2, hl3, hl4, hl5⟩
          · exact .inl ⟨σ, τ_s, rfl, by simp [Val.containsSym, hs1], by simp [valAllSymBs, hs2], hs3⟩
          · exact .inr ⟨ℓ_r, τ_r, rfl, by simp [outerNestedLoanIdsDag, hl1], hl2, hl3, hl4,
              by simp [Val.countLoanMut]; omega⟩
        · rcases ihp1 p hp with ⟨σ, τ_s, rfl, hs1, hs2, hs3⟩ | ⟨ℓ_r, τ_r, rfl, hl1, hl2, hl3, hl4, hl5⟩
          · exact .inl ⟨σ, τ_s, rfl, by simp [Val.containsSym, hs1], by simp [valAllSymBs, hs2], hs3⟩
          · exact .inr ⟨ℓ_r, τ_r, rfl, by simp [outerNestedLoanIdsDag, hl1], hl2, hl3, hl4,
              by simp [Val.countLoanMut]; omega⟩
    | _ => simp [SplitPendingArgOKDag] at hok
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOKDag] at hok

theorem splitPendingByTyDag_counts {R : List RegionVar} {v : Val} {τ : Ty}
    (hsplit : SplitPendingArgOKDag R v τ = Bool.true) :
    (∀ σ, nestedCountSym σ (splitPendingByTyDag R v τ).1 ≤ nestedCountSym σ v) ∧
    (∀ ℓ', nestedCountLoanMut ℓ' (splitPendingByTyDag R v τ).1 ≤ nestedCountLoanMut ℓ' v) ∧
    (∀ σ, (valAllSymBs (splitPendingByTyDag R v τ).1).count σ ≤ (valAllSymBs v).count σ) := by
  induction v generalizing τ with
  | lit l =>
    cases l <;> cases τ <;> simp [SplitPendingArgOKDag] at hsplit <;>
      exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | rawPtr _ _ _ =>
    cases τ <;> simp [SplitPendingArgOKDag] at hsplit
    exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | sym _ _ => exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    have hfst : (splitPendingByTyDag R (.loanMut ℓ_r τ_r) τ_r).1 = .loanMut ℓ_r τ_r := by
      cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
      split <;> rfl
    rw [hfst]; exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      obtain ⟨h1, h2, h3⟩ := ih hsplit.2
      simp only [splitPendingByTyDag, hsplit.1.1, ↓reduceIte]
      refine ⟨fun σ => Nat.le_trans (h1 σ) (by simp [nestedCountSym]),
        fun ℓ' => Nat.le_trans (h2 ℓ') (by simp [nestedCountLoanMut]),
        fun σ => Nat.le_trans (h3 σ) (by simp [valAllSymBs])⟩
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | symB σ τ_s =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    dsimp only [splitPendingByTyDag]; split
    · exact ⟨fun _ => by simp [nestedCountSym], fun _ => by simp [nestedCountLoanMut],
        fun _ => by simp [valAllSymBs]⟩
    · exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | left w _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      obtain ⟨h1, h2, h3⟩ := ih hsplit.2
      exact ⟨h1, h2, h3⟩
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | right w _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      obtain ⟨h1, h2, h3⟩ := ih hsplit.2
      exact ⟨h1, h2, h3⟩
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      obtain ⟨h10, h20, h30⟩ := ih₀ hsplit.1
      obtain ⟨h11, h21, h31⟩ := ih₁ hsplit.2
      dsimp only [splitPendingByTyDag]
      exact ⟨fun σ => by have := h10 σ; have := h11 σ; simp [nestedCountSym]; omega,
        fun ℓ' => by have := h20 ℓ'; have := h21 ℓ'; simp [nestedCountLoanMut]; omega,
        fun σ => by have := h30 σ; have := h31 σ; simp [valAllSymBs, List.count_append]; omega⟩
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTyDag, hsplit.1.1.1.1, ↓reduceIte]
      exact ⟨fun _ => by simp [nestedCountSym], fun _ => by simp [nestedCountLoanMut],
        fun _ => by simp [valAllSymBs]⟩
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOKDag] at hsplit

theorem containsLoanMut_splitPendingByTyDag_fst {R : List RegionVar} {v : Val} {τ : Ty} {ℓ' : Loan}
    (h : (splitPendingByTyDag R v τ).1.containsLoanMut ℓ' = Bool.true) :
    v.containsLoanMut ℓ' = Bool.true := by
  induction v generalizing τ with
  | lit l => cases τ <;> simp [splitPendingByTyDag, Val.containsLoanMut] at h
  | rawPtr _ _ _ | bot _ | sym _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTyDag, Val.containsLoanMut] at h
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ => dsimp only [splitPendingByTyDag] at h; split at h <;> simp [Val.containsLoanMut] at h
    | _ => simp [splitPendingByTyDag, Val.containsLoanMut] at h
  | loanShr _ w => cases τ <;> simpa [splitPendingByTyDag] using h
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ =>
      dsimp only [splitPendingByTyDag] at h
      split at h <;> exact h
    | _ => simpa [splitPendingByTyDag] using h
  | borrowMut _ w ih =>
    cases τ with
    | refMut _ τ' =>
      dsimp only [splitPendingByTyDag] at h
      split at h
      · exact ih h
      · exact ih h
    | _ => simpa [splitPendingByTyDag] using h
  | symB _ _ =>
    dsimp only [splitPendingByTyDag] at h
    split at h
    · simp [Val.containsLoanMut] at h
    · exact h
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ => exact ih h
    | _ => simpa [splitPendingByTyDag] using h
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ => exact ih h
    | _ => simpa [splitPendingByTyDag] using h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTyDag, Val.containsLoanMut, Bool.or_eq_true] at h ⊢
      exact h.imp ih₀ ih₁
    | _ => simpa [splitPendingByTyDag] using h

theorem valContainsSym_splitPendingDag_fst {R : List RegionVar} {v : Val} {τ : Ty} {σ : SymId}
    (h : (splitPendingByTyDag R v τ).1.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction v generalizing τ with
  | lit l => cases τ <;> simp [splitPendingByTyDag, Val.containsSym] at h
  | rawPtr _ _ _ | bot _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTyDag, Val.containsSym] at h
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ => dsimp only [splitPendingByTyDag] at h; split at h <;> simp [Val.containsSym] at h
    | _ => simp [splitPendingByTyDag, Val.containsSym] at h
  | loanShr _ _ => cases τ <;> simpa [splitPendingByTyDag] using h
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ =>
      dsimp only [splitPendingByTyDag] at h
      split at h <;> exact h
    | _ => simpa [splitPendingByTyDag] using h
  | sym _ _ => simpa [splitPendingByTyDag] using h
  | borrowMut _ w ih =>
    cases τ with
    | refMut _ τ' =>
      dsimp only [splitPendingByTyDag] at h
      split at h
      · exact ih h
      · exact ih h
    | _ => simpa [splitPendingByTyDag] using h
  | symB _ _ =>
    dsimp only [splitPendingByTyDag] at h
    split at h
    · simp [Val.containsSym] at h
    · exact h
  | left w _ ih =>
    cases τ with
    | sum _ _ => exact ih h
    | _ => simpa [splitPendingByTyDag] using h
  | right w _ ih =>
    cases τ with
    | sum _ _ => exact ih h
    | _ => simpa [splitPendingByTyDag] using h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ =>
      simp only [splitPendingByTyDag, Val.containsSym, Bool.or_eq_true] at h ⊢
      exact h.imp ih₀ ih₁
    | _ => simpa [splitPendingByTyDag] using h

theorem valAllSymBs_splitPendingDag_sublist {R : List RegionVar} {v : Val} {τ : Ty}
    (hsplit : SplitPendingArgOKDag R v τ = Bool.true) :
    (valAllSymBs (splitPendingByTyDag R v τ).1).Sublist (valAllSymBs v) := by
  induction v generalizing τ with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOKDag] at hsplit <;> simp [splitPendingByTyDag]
  | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOKDag] at hsplit <;> simp [splitPendingByTyDag]
  | sym _ _ => simp [splitPendingByTyDag]
  | loanMut _ τ_r =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try exact .refl _
    split <;> exact .refl _
  | borrowMut _ w ih =>
    cases τ with
    | refMut _ τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTyDag, hsplit.1.1, ↓reduceIte, valAllSymBs]
      exact ih hsplit.2
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | symB σ τ_s =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    dsimp only [splitPendingByTyDag]; split <;> simp [valAllSymBs]
  | left w _ ih =>
    cases τ with
    | sum _ _ => simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit; exact ih hsplit.2
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | right w _ ih =>
    cases τ with
    | sum _ _ => simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit; exact ih hsplit.2
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      exact (ih₀ hsplit.1).append (ih₁ hsplit.2)
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | borrowShr _ _ =>
    cases τ with
    | ref _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTyDag, hsplit.1.1.1.1, ↓reduceIte, valAllSymBs]
      exact .refl _
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOKDag] at hsplit

theorem outerNestedLoanIdsDag_mem_count_pos {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {ℓ₁ : Loan},
      ℓ₁ ∈ outerNestedLoanIdsDag R v τ → 0 < v.countLoanMut ℓ₁
  | .loanMut ℓ_r τ_r, .refMut ρ' _, ℓ₁, h => by
    dsimp only [outerNestedLoanIdsDag] at h
    split at h
    · simp only [List.mem_singleton] at h; subst h; simp [Val.countLoanMut]
    · cases h
  | .borrowMut _ w, .refMut ρ' τ', ℓ₁, h => by
    dsimp only [outerNestedLoanIdsDag] at h
    split at h
    · simpa [Val.countLoanMut] using outerNestedLoanIdsDag_mem_count_pos h
    · cases h
  | .left w _, .sum τ₀ _, ℓ₁, h => by
    simpa [Val.countLoanMut] using outerNestedLoanIdsDag_mem_count_pos (v := w) (τ := τ₀) h
  | .right w _, .sum _ τ₁, ℓ₁, h => by
    simpa [Val.countLoanMut] using outerNestedLoanIdsDag_mem_count_pos (v := w) (τ := τ₁) h
  | .pair v₀ v₁, .pair τ₀ τ₁, ℓ₁, h => by
    simp only [outerNestedLoanIdsDag, List.mem_append] at h
    rcases h with h | h
    · have := outerNestedLoanIdsDag_mem_count_pos h; simp [Val.countLoanMut]; omega
    · have := outerNestedLoanIdsDag_mem_count_pos h; simp [Val.countLoanMut]; omega

theorem outerNestedLoanIdsDag_nodup {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty},
      (∀ ℓ₁, v.countLoanMut ℓ₁ ≤ 1) →
      (outerNestedLoanIdsDag R v τ).Nodup := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _
  | loanShr _ _ | borrowShr _ _ | borrowRes _ _
  | symB _ _ | ignored _ =>
    intro τ _; cases τ <;> simp [outerNestedLoanIdsDag]
  | loanMut ℓ_r τ_r =>
    intro τ _
    cases τ with
    | refMut _ _ => dsimp only [outerNestedLoanIdsDag]; split <;> simp
    | _ => simp [outerNestedLoanIdsDag]
  | borrowMut _ w ih =>
    intro τ hu
    cases τ with
    | refMut _ τ' =>
      dsimp only [outerNestedLoanIdsDag]; split
      · exact ih fun ℓ₁ => by simpa [Val.countLoanMut] using hu ℓ₁
      · simp
    | _ => simp [outerNestedLoanIdsDag]
  | left w _ ih =>
    intro τ hu
    cases τ with
    | sum τ₀ _ => exact ih fun ℓ₁ => by simpa [Val.countLoanMut] using hu ℓ₁
    | _ => simp [outerNestedLoanIdsDag]
  | right w _ ih =>
    intro τ hu
    cases τ with
    | sum _ τ₁ => exact ih fun ℓ₁ => by simpa [Val.countLoanMut] using hu ℓ₁
    | _ => simp [outerNestedLoanIdsDag]
  | pair v₀ v₁ ih0 ih1 =>
    intro τ hu
    cases τ with
    | pair τ₀ τ₁ =>
      dsimp only [outerNestedLoanIdsDag]
      refine List.nodup_append.mpr ⟨
        ih0 fun ℓ₁ => by have := hu ℓ₁; simp [Val.countLoanMut] at this; omega,
        ih1 fun ℓ₁ => by have := hu ℓ₁; simp [Val.countLoanMut] at this; omega,
        fun ℓ₁ h0 ℓ₂ h1 heq => ?_⟩
      subst heq
      have c0 := outerNestedLoanIdsDag_mem_count_pos h0
      have c1 := outerNestedLoanIdsDag_mem_count_pos h1
      have := hu ℓ₁; simp [Val.countLoanMut] at this; omega
    | _ => simp [outerNestedLoanIdsDag]

theorem nestedBorrowMutIds_mem_count_pos :
    ∀ {v : Val} {τ : Ty} {ℓ_b : Loan},
      ℓ_b ∈ nestedBorrowMutIds v τ → 0 < v.countBorrowMut ℓ_b
  | .borrowMut ℓ_b w, .refMut _ τ', ℓ', h => by
    simp only [nestedBorrowMutIds, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp only [List.mem_singleton] at h; subst h; simp [Val.countBorrowMut]; omega
      · cases h
    · have := nestedBorrowMutIds_mem_count_pos h
      simp [Val.countBorrowMut]; omega
  | .left w _, .sum τ₀ _, ℓ', h => by
    simpa [Val.countBorrowMut] using nestedBorrowMutIds_mem_count_pos (v := w) (τ := τ₀) h
  | .right w _, .sum _ τ₁, ℓ', h => by
    simpa [Val.countBorrowMut] using nestedBorrowMutIds_mem_count_pos (v := w) (τ := τ₁) h
  | .pair v₀ v₁, .pair τ₀ τ₁, ℓ', h => by
    simp only [nestedBorrowMutIds, List.mem_append] at h
    rcases h with h | h
    · have := nestedBorrowMutIds_mem_count_pos h; simp [Val.countBorrowMut]; omega
    · have := nestedBorrowMutIds_mem_count_pos h; simp [Val.countBorrowMut]; omega

/-! ## Section 2: `SplitPendingValMatchDag`, `OuterLoansMatchDag`, `splitLoanMultiCtx`, & `splitPendingOuterMulti` -/

inductive OuterLoansMatchDag (R : List RegionVar) (L : Loan → LLBC.Loan) (S_sym : SymCtx) :
    Val → Ty → LLBC.Val → LLBC.Val → ShrList → Prop where
  | bool (b : Bool) : OuterLoansMatchDag R L S_sym (.lit (.bool b)) .bool (.lit (.bool b)) (.lit (.bool b)) []
  | int (n : Int) : OuterLoansMatchDag R L S_sym (.lit (.int n)) .int (.lit (.int n)) (.lit (.int n)) []
  | unit : OuterLoansMatchDag R L S_sym (.lit .unit) .unit (.lit .unit) (.lit .unit) []
  | rawPtr (bi off : Nat) (τ_v τ : Ty) :
      OuterLoansMatchDag R L S_sym (.rawPtr bi off τ_v) (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off) []
  | sym (σ : SymId) (τ_s : Ty) (v_llbc : LLBC.Val) (hv : DataVal) :
      τ_s.hasBorrows = Bool.false → OwnPlainValTy τ_s v_llbc hv →
      OuterLoansMatchDag R L S_sym (.sym σ τ_s) τ_s v_llbc v_llbc []
  | loanMut (ℓ_r : Loan) (τ_r : Ty) (τ_llbc : LLBC.Ty) (v_full : LLBC.Val) (dv_r : DataVal) :
      LoanSplitTyOKDag R τ_r →
      τ_llbc.sizeof = τ_r.sizeof → SymTyMatchesOwn τ_r v_full dv_r →
      OuterLoansMatchDag R L S_sym (.loanMut ℓ_r τ_r) τ_r (.loanMut (L ℓ_r) τ_llbc) v_full []
  | borrowMut (ℓ_b : Loan) (ρ' : RegionVar) (w : Val) (τ' : Ty) (w_tpl w_full : LLBC.Val) (shr : ShrList) :
      R.contains ρ' = Bool.true → τ'.nestedMutShapeOk = Bool.true →
      OuterLoansMatchDag R L S_sym w τ' w_tpl w_full shr →
      OuterLoansMatchDag R L S_sym (.borrowMut ℓ_b w) (.refMut ρ' τ')
        (.borrowMut (L ℓ_b) w_tpl) (.borrowMut (L ℓ_b) w_full) shr
  | borrowShr (ℓ_s : Loan) (τ_v : Ty) (ρ' : RegionVar) (τ' : Ty)
      (q : PosFrac) (u_pl : LLBC.Val) (hv_s : DataVal) :
      R.contains ρ' = Bool.true → τ'.hasRef = Bool.false →
      SymTyMatchesShr τ' u_pl hv_s → u_pl.sizeof = τ'.sizeof →
      OuterLoansMatchDag R L S_sym (.borrowShr ℓ_s τ_v) (.ref ρ' τ')
        (.borrowShr (L ℓ_s)) (.borrowShr (L ℓ_s)) [(L ℓ_s, q, u_pl)]
  | symB (σ : SymId) (τ_s : Ty) (r : SymReal) :
      S_sym σ = some r → (τ_s.containsAnyRegion R = Bool.true ∨ τ_s.hasShrBorrows = Bool.false) →
      OuterLoansMatchDag R L S_sym (.symB σ τ_s) τ_s r.lv r.lv
        (if τ_s.containsAnyRegion R then r.shrOrig else [])
  | left (w : Val) (τ₁_v τ₀ τ₁ : Ty) (w_tpl w_full : LLBC.Val) (τ₁_llbc : LLBC.Ty) (shr : ShrList) :
      τ₁_llbc.sizeof = τ₁.sizeof → OuterLoansMatchDag R L S_sym w τ₀ w_tpl w_full shr →
      OuterLoansMatchDag R L S_sym (.left w τ₁_v) (.sum τ₀ τ₁) (.left w_tpl τ₁_llbc) (.left w_full τ₁_llbc) shr
  | right (w : Val) (τ₀_v τ₀ τ₁ : Ty) (w_tpl w_full : LLBC.Val) (τ₀_llbc : LLBC.Ty) (shr : ShrList) :
      τ₀_llbc.sizeof = τ₀.sizeof → OuterLoansMatchDag R L S_sym w τ₁ w_tpl w_full shr →
      OuterLoansMatchDag R L S_sym (.right w τ₀_v) (.sum τ₀ τ₁) (.right w_tpl τ₀_llbc) (.right w_full τ₀_llbc) shr
  | pair (v₀ v₁ : Val) (τ₀ τ₁ : Ty) (v₀_tpl v₁_tpl v₀_full v₁_full : LLBC.Val) (shr₀ shr₁ : ShrList) :
      OuterLoansMatchDag R L S_sym v₀ τ₀ v₀_tpl v₀_full shr₀ →
      OuterLoansMatchDag R L S_sym v₁ τ₁ v₁_tpl v₁_full shr₁ →
      OuterLoansMatchDag R L S_sym (.pair v₀ v₁) (.pair τ₀ τ₁) (.pair v₀_tpl v₁_tpl) (.pair v₀_full v₁_full) (shr₀ ++ shr₁)

inductive SplitPendingValMatchDag (R : List RegionVar) (L : Loan → LLBC.Loan)
    (S : ShrCtx) (S_sym : SymCtx) :
    Val → Ty → LLBC.Val → DataVal → ShrList → List (RegionVar × Loan × PosFrac) → Prop where
  | bool (b : Bool) : SplitPendingValMatchDag R L S S_sym (.lit (.bool b)) .bool (.lit (.bool b)) (.lit (.bool b)) [] []
  | int (n : Int) : SplitPendingValMatchDag R L S S_sym (.lit (.int n)) .int (.lit (.int n)) (.lit (.int n)) [] []
  | unit : SplitPendingValMatchDag R L S S_sym (.lit .unit) .unit (.lit .unit) (.lit .unit) [] []
  | rawPtr (bi off : Nat) (τ_v τ : Ty) :
      SplitPendingValMatchDag R L S S_sym (.rawPtr bi off τ_v) (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off) [] []
  | sym (σ : SymId) (τ_s : Ty) (v_llbc : LLBC.Val) (dv : DataVal) :
      τ_s.hasBorrows = Bool.false → OwnPlainValTy τ_s v_llbc dv →
      SplitPendingValMatchDag R L S S_sym (.sym σ τ_s) τ_s v_llbc dv [] []
  | loanMut (ℓ_r : Loan) (τ_r : Ty) (τ_llbc : LLBC.Ty) (dv : DataVal) :
      LoanSplitTyOKDag R τ_r → τ_llbc.sizeof = τ_r.sizeof →
      SplitPendingValMatchDag R L S S_sym (.loanMut ℓ_r τ_r) τ_r (.loanMut (L ℓ_r) τ_llbc) dv [] []
  | borrowMut (ℓ_b : Loan) (ρ' : RegionVar) (w : Val) (τ' : Ty) (w_tpl : LLBC.Val) (dv : DataVal)
      (shr : ShrList) (bs : List (RegionVar × Loan × PosFrac)) :
      R.contains ρ' = Bool.true → τ'.nestedMutShapeOk = Bool.true →
      SplitPendingValMatchDag R L S S_sym w τ' w_tpl dv shr bs →
      SplitPendingValMatchDag R L S S_sym (.borrowMut ℓ_b w) (.refMut ρ' τ') (.borrowMut (L ℓ_b) w_tpl) dv shr bs
  | borrowShr (ℓ_s : Loan) (τ_v : Ty) (ρ' : RegionVar) (τ' : Ty)
      (q : PosFrac) (u_pl : LLBC.Val) (hv_s : DataVal) :
      R.contains ρ' = Bool.true → τ'.hasRef = Bool.false →
      S ℓ_s = some (u_pl, hv_s) → SymTyMatchesShr τ' u_pl hv_s → u_pl.sizeof = τ'.sizeof →
      SplitPendingValMatchDag R L S S_sym (.borrowShr ℓ_s τ_v) (.ref ρ' τ')
        (.borrowShr (L ℓ_s)) hv_s [(L ℓ_s, q, u_pl)] [(ρ', ℓ_s, q)]
  | symB (σ : SymId) (τ_s : Ty) (r : SymReal) (dv : DataVal) :
      S_sym σ = some r → (τ_s.containsAnyRegion R = Bool.true ∨ τ_s.hasShrBorrows = Bool.false) →
      SymTyMatchesOwn τ_s r.lv dv → SymShrTokMatch r.shrOrig (symShrLeaves τ_s r.lv dv) →
      SplitPendingValMatchDag R L S S_sym (.symB σ τ_s) τ_s r.lv dv
        (if τ_s.containsAnyRegion R then r.shrOrig else []) []
  | left (w : Val) (τ₁_v τ₀ τ₁ : Ty) (w_tpl : LLBC.Val) (τ₁_llbc : LLBC.Ty) (dv₀ : DataVal)
      (shr : ShrList) (bs : List (RegionVar × Loan × PosFrac)) :
      τ₁_llbc.sizeof = τ₁.sizeof → SplitPendingValMatchDag R L S S_sym w τ₀ w_tpl dv₀ shr bs →
      SplitPendingValMatchDag R L S S_sym (.left w τ₁_v) (.sum τ₀ τ₁) (.left w_tpl τ₁_llbc) (.inl dv₀) shr bs
  | right (w : Val) (τ₀_v τ₀ τ₁ : Ty) (w_tpl : LLBC.Val) (τ₀_llbc : LLBC.Ty) (dv₁ : DataVal)
      (shr : ShrList) (bs : List (RegionVar × Loan × PosFrac)) :
      τ₀_llbc.sizeof = τ₀.sizeof → SplitPendingValMatchDag R L S S_sym w τ₁ w_tpl dv₁ shr bs →
      SplitPendingValMatchDag R L S S_sym (.right w τ₀_v) (.sum τ₀ τ₁) (.right w_tpl τ₀_llbc) (.inr dv₁) shr bs
  | pair (v₀ v₁ : Val) (τ₀ τ₁ : Ty) (v₀_tpl v₁_tpl : LLBC.Val) (dv₀ dv₁ : DataVal)
      (shr₀ shr₁ : ShrList) (bs₀ bs₁ : List (RegionVar × Loan × PosFrac)) :
      SplitPendingValMatchDag R L S S_sym v₀ τ₀ v₀_tpl dv₀ shr₀ bs₀ →
      SplitPendingValMatchDag R L S S_sym v₁ τ₁ v₁_tpl dv₁ shr₁ bs₁ →
      SplitPendingValMatchDag R L S S_sym (.pair v₀ v₁) (.pair τ₀ τ₁)
        (.pair v₀_tpl v₁_tpl) (.pair dv₀ dv₁) (shr₀ ++ shr₁) (bs₀ ++ bs₁)

private theorem splitPendingValMatchDag_borLeaves_mem_region {R : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv : DataVal} {shr : ShrList}
    {bs : List (RegionVar × Loan × PosFrac)}
    (hm : SplitPendingValMatchDag R L S S_sym v τ v_tpl dv shr bs) :
    ∀ e ∈ bs, τ.containsRegion e.1 = Bool.true := by
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | loanMut _ _ _ _ _ _ | symB _ _ _ _ _ _ _ _ =>
    intro e he; cases he
  | borrowMut _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro e he; simp [Ty.containsRegion, ih e he]
  | borrowShr _ _ ρ' _ _ _ _ _ _ _ _ _ =>
    intro e he; simp only [List.mem_singleton] at he; subst he; simp [Ty.containsRegion]
  | left _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro e he; simp [Ty.containsRegion, ih e he]
  | right _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro e he; simp [Ty.containsRegion, ih e he]
  | pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 =>
    intro e he; simp only [List.mem_append] at he
    rcases he with he | he
    · simp [Ty.containsRegion, ih0 e he]
    · simp [Ty.containsRegion, ih1 e he]

private theorem splitPendingValMatchDag_borLeaves_empty_of_containsAnyRegion_false
    {R_sub R_all : List RegionVar} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv : DataVal} {shr : ShrList}
    {bs : List (RegionVar × Loan × PosFrac)}
    (hm : SplitPendingValMatchDag R_all L S S_sym v τ v_tpl dv shr bs)
    (hcon : τ.containsAnyRegion R_sub = Bool.false) :
    borLeavesFrac R_sub bs = FracMap.empty := by
  have hmem := splitPendingValMatchDag_borLeaves_mem_region hm
  clear hm
  induction bs with
  | nil => rfl
  | cons e rest ih =>
    have hnotR : R_sub.contains e.1 = Bool.false := Bool.eq_false_iff.mpr fun h => by
      have hc' : τ.containsAnyRegion R_sub = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨e.1, List.contains_iff_mem.mp h, hmem e (.head _)⟩
      rw [hc'] at hcon; cases hcon
    dsimp only [borLeavesFrac, List.foldr_cons]
    rw [hnotR]; exact ih fun x hx => hmem x (.tail _ hx)

private theorem symShrLeaves_eq_nil_of_hasRef_false :
    ∀ {τ : Ty} {v : LLBC.Val} {dv : DataVal},
      τ.hasRef = Bool.false → symShrLeaves τ v dv = []
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _
  | .unsafeCell _, _, _, _ | .adt _, _, _, _ => by cases ‹LLBC.Val› <;> cases ‹DataVal› <;> rfl
  | .ref _ _, _, _, h => by simp [Ty.hasRef] at h
  | .refMut _ τ_in, v, dv, h => by
    cases v <;> simp [symShrLeaves, show τ_in.hasRef = Bool.false from h]
  | .pair τ₀ τ₁, v, dv, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v <;> cases dv <;> simp [symShrLeaves]
    exact ⟨symShrLeaves_eq_nil_of_hasRef_false h.1, symShrLeaves_eq_nil_of_hasRef_false h.2⟩
  | .sum τ₀ τ₁, v, dv, h => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v <;> cases dv <;> simp [symShrLeaves]
    · exact symShrLeaves_eq_nil_of_hasRef_false h.1
    · exact symShrLeaves_eq_nil_of_hasRef_false h.2

private theorem splitPendingValMatchDag_shr_bs_nil_of_hasRef_false {R : List RegionVar}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv : DataVal} {shr : ShrList}
    {bs : List (RegionVar × Loan × PosFrac)}
    (hm : SplitPendingValMatchDag R L S S_sym v τ v_tpl dv shr bs)
    (hno : τ.hasRef = Bool.false) :
    shr = [] ∧ bs = [] := by
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | loanMut _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | borrowMut _ _ _ _ _ _ _ _ _ _ _ ih => exact ih (by simpa [LLBCSharp.Ty.hasRef] using hno)
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ _ => simp [LLBCSharp.Ty.hasRef] at hno
  | symB _ _ r dv _ _ _ htok =>
    have hnil := symShrLeaves_eq_nil_of_hasRef_false (v := r.lv) (dv := dv) hno
    rw [hnil, SymShrTokMatch.nil_iff] at htok
    refine ⟨?_, rfl⟩
    split <;> simp [htok]
  | left _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno; exact ih hno.1
  | right _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno; exact ih hno.2
  | pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
    obtain ⟨hs0, hb0⟩ := ih0 hno.1
    obtain ⟨hs1, hb1⟩ := ih1 hno.2
    exact ⟨by simp [hs0, hs1], by simp [hb0, hb1]⟩

private theorem splitPendingValMatchDag_borLeaves_empty_of_noShrPipeSymB
    {R_sub R_all : List RegionVar} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv : DataVal} {shr : ShrList}
    {bs : List (RegionVar × Loan × PosFrac)}
    (hm : SplitPendingValMatchDag R_all L S S_sym v τ v_tpl dv shr bs)
    (hno : noShrPipeSymB R_sub v = Bool.true) :
    bs = [] := by
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | loanMut _ _ _ _ _ _ | symB _ _ _ _ _ _ _ _ => rfl
  | borrowMut _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hno
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ _ => simp [noShrPipeSymB] at hno
  | left _ _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hno
  | pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 =>
    simp only [noShrPipeSymB, Bool.and_eq_true] at hno
    simp [ih0 hno.1, ih1 hno.2]

private theorem splitPendingValMatchDag_borLeaves_isSome
    {R_sub R_all : List RegionVar} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv : DataVal} {shr : ShrList}
    {bs : List (RegionVar × Loan × PosFrac)}
    (hm : SplitPendingValMatchDag R_all L S S_sym v τ v_tpl dv shr bs) :
    ∀ ℓ', (borLeavesFrac R_sub bs ℓ').isSome =
      (splitPendingByTyDag R_sub v τ).2.1.any (Val.containsTopBorrowShrRes ℓ') := by
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ =>
    intro ℓ'; simp [borLeavesFrac, splitPendingByTyDag, FracMap.empty]
  | loanMut _ τ_r _ _ _ _ =>
    intro ℓ'; cases τ_r <;> dsimp only [splitPendingByTyDag, borLeavesFrac] <;> try simp [FracMap.empty]
    split <;> simp
  | borrowMut ℓ_b ρ' w τ' _ _ _ _ _ _ _ ih =>
    intro ℓ'
    dsimp only [splitPendingByTyDag]
    split
    · simp [Val.containsTopBorrowShrRes, ih ℓ']
    · exact ih ℓ'
  | borrowShr ℓ_s τ_v ρ' τ' q _ _ _ _ _ _ _ =>
    intro ℓ'
    dsimp only [borLeavesFrac, List.foldr_cons, List.foldr_nil, splitPendingByTyDag]
    by_cases hmem : R_sub.contains ρ' = Bool.true
    · simp only [hmem, ↓reduceIte, FracMap.add_empty, FracMap.single_apply,
        List.any_cons, List.any_nil, Bool.or_false, Val.containsTopBorrowShrRes]
      by_cases h : ℓ' = ℓ_s
      · subst h; simp
      · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
    · simp only [Bool.eq_false_iff.mpr hmem, Bool.false_eq_true, ↓reduceIte,
        FracMap.empty, Option.isSome_none, List.any_nil]
  | symB _ _ _ _ _ _ _ _ =>
    intro ℓ'; dsimp only [splitPendingByTyDag, borLeavesFrac]; split <;> simp [FracMap.empty]
  | left _ _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro ℓ'; simpa [splitPendingByTyDag] using ih ℓ'
  | pair _ _ _ _ _ _ _ _ _ _ bs₀ bs₁ _ _ ih0 ih1 =>
    intro ℓ'
    rw [borLeavesFrac_append, FracMap.add_apply]
    simp only [splitPendingByTyDag, List.any_append, ← ih0 ℓ', ← ih1 ℓ']
    cases borLeavesFrac R_sub bs₀ ℓ' <;> cases borLeavesFrac R_sub bs₁ ℓ' <;> simp [optQpAdd]

private theorem outerLoansMatchDag_splitPendingValMatchDag_shr_length_eq
    {R : List RegionVar} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {dv : DataVal}
    {shr_m shr_o : ShrList} {bs : List (RegionVar × Loan × PosFrac)}
    (hm : SplitPendingValMatchDag R L S S_sym v τ v_tpl dv shr_m bs)
    (ho : OuterLoansMatchDag R L S_sym v τ v_tpl v_full shr_o) :
    shr_m.length = shr_o.length := by
  induction ho generalizing dv shr_m bs with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | loanMut _ _ _ _ _ _ _ _ =>
    cases hm; rfl
  | borrowMut _ _ _ _ _ _ _ _ _ _ ih =>
    cases hm with | borrowMut _ _ _ _ _ _ _ _ _ _ hm_w => exact ih hm_w
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ =>
    cases hm; rfl
  | symB _ _ r hS _ =>
    generalize r.lv = u at hm
    cases hm with
    | symB _ _ r' _ hS' _ _ _ =>
      rw [hS] at hS'; cases hS'; rfl
  | left _ _ _ _ _ _ _ _ _ _ ih =>
    cases hm with | left _ _ _ _ _ _ _ _ _ _ hm0 => exact ih hm0
  | right _ _ _ _ _ _ _ _ _ _ ih =>
    cases hm with | right _ _ _ _ _ _ _ _ _ _ hm1 => exact ih hm1
  | pair _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 =>
    cases hm with
    | pair _ _ _ _ _ _ _ _ _ _ _ _ hm0 hm1 =>
      simp [List.length_append, ih0 hm0, ih1 hm1]

theorem ownValLoanFrac_splitPending_match_dag {S : ShrCtx} {S_sym : SymCtx} {ρ_e : DataEnv}
    {R : List RegionVar} {fb fl : FracMap} {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {dv : DataVal}
    (hsplit : SplitPendingArgOKDag R v τ = Bool.true)
    (hshr : ∀ ℓ_s, v.containsBorrowShrRes ℓ_s = Bool.true →
      ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
        EqUpToRegions w_shr.ty τ_ref ∧
        v.badBorrowShrResTy ℓ_s τ_ref = 0 ∧
        S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ_e w_shr u_pl hv_s S_sym) :
    OwnValLoanFrac (GF := GF) γt L S ρ_e fb fl v v_llbc dv S_sym -∗
      symRawShrBagOf γt S_sym (valAllSymBs v) -∗
      ∃ shr_full bs,
        ⌜fb = borLeavesFrac R bs ∧ fl = FracMap.empty ∧
         SplitPendingValMatchDag R L S S_sym v τ v_llbc dv shr_full bs⌝ ∗
        symRawShrBagOf γt S_sym (valAllSymBs (splitPendingByTyDag R v τ).1) ∗
        symRawShrTokBag γt shr_full := by
  induction v generalizing fb fl τ v_llbc dv with
  | lit l =>
    cases l <;> cases τ <;> simp [SplitPendingArgOKDag] at hsplit
    all_goals
      dsimp only [OwnValLoanFrac]; iintro ⟨%h1, %h2, %hfb, %hfl⟩ Hsb; subst h1 h2
      iexists [], []
      isplitl []; · ipureintro; exact ⟨hfb, hfl, by constructor⟩
      simp only [splitPendingByTyDag, valAllSymBs, symRawShrTokBag]
      isplitl [Hsb]; · iexact Hsb
      · ipureintro; trivial
  | rawPtr bi off τ_v =>
    cases τ <;> simp [SplitPendingArgOKDag] at hsplit
    dsimp only [OwnValLoanFrac]; iintro ⟨%h1, %h2, %hfb, %hfl⟩ Hsb; subst h1 h2
    iexists [], []
    isplitl []; · ipureintro; exact ⟨hfb, hfl, .rawPtr bi off _ _⟩
    simp only [splitPendingByTyDag, valAllSymBs, symRawShrTokBag]
    isplitl [Hsb]; · iexact Hsb
    · ipureintro; trivial
  | sym σ τ_s =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, hb⟩
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %hp, _, %hfb, %hfl⟩ Hsb
    iexists [], []
    isplitl []; · ipureintro; exact ⟨hfb, hfl, .sym σ τ_s v_llbc dv hb hp⟩
    simp only [splitPendingByTyDag, valAllSymBs, symRawShrTokBag]
    isplitl [Hsb]; · iexact Hsb
    · ipureintro; trivial
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, hb⟩
    dsimp only [OwnValLoanFrac]; iintro ⟨%τ_llbc, %h1, %hsz, %hfb, %hfl⟩ Hsb; subst h1
    iexists [], []
    isplitl []; · ipureintro; exact ⟨hfb, hfl, .loanMut ℓ_r τ_r τ_llbc dv (loanSplitTyOKDag_of_bool hb) hsz⟩
    have hfst : (splitPendingByTyDag R (.loanMut ℓ_r τ_r) τ_r).1 = .loanMut ℓ_r τ_r := by
      cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
      split <;> rfl
    rw [hfst]; simp only [valAllSymBs, symRawShrTokBag]
    isplitl [Hsb]; · iexact Hsb
    · ipureintro; trivial
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      rcases hsplit with ⟨⟨⟨hmem, hnm⟩, _⟩, hsub⟩
      dsimp only [OwnValLoanFrac, valAllSymBs]
      iintro ⟨%w_llbc, %h1, Hw⟩ Hsb; subst h1
      icases (ih hsub fun ℓ_s hc => hshr ℓ_s hc) $$ Hw Hsb with
        ⟨%shr_w, %bs_w, ⟨%hfb, %hfl, %hm⟩, Hsb_out, Htok⟩
      iexists shr_w, bs_w
      isplitl []; · ipureintro; exact ⟨hfb, hfl, .borrowMut ℓ_b ρ' w τ' w_llbc dv shr_w bs_w hmem hnm hm⟩
      simp only [splitPendingByTyDag, hmem, ↓reduceIte]
      iframe Hsb_out Htok
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | borrowShr ℓ_s τ_v =>
    cases τ with
    | ref ρ' τ' =>
      have hsplit_sp : SplitPendingArgOK R (.borrowShr ℓ_s τ_v) (.ref ρ' τ') = Bool.true := hsplit
      iintro Hvf Hsb
      icases (ownValLoanFrac_splitPending_match hsplit_sp hshr) $$ Hvf Hsb with
        ⟨%shr_full, ⟨%hfl, %hm_sp⟩, Hsb_out, Htok⟩
      cases hm_sp with
      | borrowShr _ _ _ _ q u_pl _ hmem hhref hS hsym hsz =>
        iexists [(L ℓ_s, q, u_pl)], [(ρ', ℓ_s, q)]
        isplitl []
        · ipureintro
          refine ⟨?_, hfl, .borrowShr ℓ_s τ_v ρ' τ' q u_pl dv hmem hhref hS hsym hsz⟩
          simp only [borLeavesFrac, List.foldr_cons, List.foldr_nil, hmem, ↓reduceIte, FracMap.add_empty]
        · irevert Hsb_out
          simp only [splitPendingByTy, splitPendingByTyDag, hmem, ↓reduceIte]
          iintro Hsb_out
          iframe Hsb_out Htok
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | symB σ τ_s =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hsplit
    rcases hsplit with ⟨rfl, hc⟩
    dsimp only [OwnValLoanFrac, valAllSymBs]
    iintro ⟨%shrOrig, _, %hS, %hm, %htok, _, %hfb, %hfl⟩ Hsb
    dsimp only [splitPendingByTyDag]
    by_cases hcon : τ_s.containsAnyRegion R = Bool.true
    · irevert Hsb
      simp only [hcon, ↓reduceIte, valAllSymBs, symRawShrBagOf, hS, SymReal.shrOrig]
      iintro ⟨Htok, _⟩
      iexists shrOrig, []
      isplitl []
      · ipureintro
        have hm' := SplitPendingValMatchDag.symB (R := R) (L := L) (S := S) σ τ_s (.owned v_llbc shrOrig) dv hS hc hm htok
        exact ⟨hfb, hfl, by simpa [hcon] using hm'⟩
      · isplitl []; · ipureintro; trivial
        · iexact Htok
    · simp only [hcon, Bool.false_eq_true, ↓reduceIte, valAllSymBs]
      iexists [], []
      isplitl []
      · ipureintro
        have hm' := SplitPendingValMatchDag.symB (R := R) (L := L) (S := S) σ τ_s (.owned v_llbc shrOrig) dv hS hc hm htok
        exact ⟨hfb, hfl, by simpa [hcon] using hm'⟩
      · dsimp only [symRawShrTokBag]
        isplitl [Hsb]; · iexact Hsb
        · ipureintro; trivial
  | left w τ₁_v ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
      dsimp only [OwnValLoanFrac, valAllSymBs]
      iintro ⟨%w_llbc, %τ₁_llbc, %dv₀, %hp, Hw⟩ Hsb
      rcases hp with ⟨rfl, hsz, rfl⟩
      icases (ih hsplit.2 fun ℓ_s hc => hshr ℓ_s hc) $$ Hw Hsb with
        ⟨%shr_w, %bs_w, ⟨%hfb, %hfl, %hm⟩, Hsb_out, Htok⟩
      iexists shr_w, bs_w
      isplitl []; · ipureintro; exact ⟨hfb, hfl, .left w τ₁_v τ₀ τ₁ w_llbc τ₁_llbc dv₀ shr_w bs_w (hsz.trans hsplit.1) hm⟩
      simp only [splitPendingByTyDag, valAllSymBs]
      iframe Hsb_out Htok
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | right w τ₀_v ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
      dsimp only [OwnValLoanFrac, valAllSymBs]
      iintro ⟨%w_llbc, %τ₀_llbc, %dv₁, %hp, Hw⟩ Hsb
      rcases hp with ⟨rfl, hsz, rfl⟩
      icases (ih hsplit.2 fun ℓ_s hc => hshr ℓ_s hc) $$ Hw Hsb with
        ⟨%shr_w, %bs_w, ⟨%hfb, %hfl, %hm⟩, Hsb_out, Htok⟩
      iexists shr_w, bs_w
      isplitl []; · ipureintro; exact ⟨hfb, hfl, .right w τ₀_v τ₀ τ₁ w_llbc τ₀_llbc dv₁ shr_w bs_w (hsz.trans hsplit.1) hm⟩
      simp only [splitPendingByTyDag, valAllSymBs]
      iframe Hsb_out Htok
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      dsimp only [OwnValLoanFrac, valAllSymBs]
      iintro ⟨%v₀_llbc, %v₁_llbc, %dv₀, %dv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H0, H1⟩ Hsb
      rcases hp with ⟨rfl, rfl, rfl, rfl⟩
      icases (symRawShrBagOf_append (valAllSymBs v₀) (valAllSymBs v₁)).mp $$ Hsb with ⟨Hsb0, Hsb1⟩
      have hshr₀ : ∀ ℓ_s, v₀.containsBorrowShrRes ℓ_s = Bool.true →
          ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
            EqUpToRegions w_shr.ty τ_ref ∧
            v₀.badBorrowShrResTy ℓ_s τ_ref = 0 ∧
            S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ_e w_shr u_pl hv_s S_sym := fun ℓ_s hc => by
        obtain ⟨w_shr, τ_ref, u_pl, hv_s, h1, h2, hbad, h4, h5, h6⟩ :=
          hshr ℓ_s (by simp [Val.containsBorrowShrRes, hc])
        simp only [Val.badBorrowShrResTy, Nat.add_eq_zero_iff] at hbad
        exact ⟨w_shr, τ_ref, u_pl, hv_s, h1, h2, hbad.1, h4, h5, h6⟩
      have hshr₁ : ∀ ℓ_s, v₁.containsBorrowShrRes ℓ_s = Bool.true →
          ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
            EqUpToRegions w_shr.ty τ_ref ∧
            v₁.badBorrowShrResTy ℓ_s τ_ref = 0 ∧
            S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ_e w_shr u_pl hv_s S_sym := fun ℓ_s hc => by
        obtain ⟨w_shr, τ_ref, u_pl, hv_s, h1, h2, hbad, h4, h5, h6⟩ :=
          hshr ℓ_s (by simp [Val.containsBorrowShrRes, hc])
        simp only [Val.badBorrowShrResTy, Nat.add_eq_zero_iff] at hbad
        exact ⟨w_shr, τ_ref, u_pl, hv_s, h1, h2, hbad.2, h4, h5, h6⟩
      icases (ih₀ hsplit.1 hshr₀) $$ H0 Hsb0 with ⟨%shr₀, %bs₀, ⟨%hfb0, %hfl0, %hm0⟩, Hsb0', Htok0⟩
      icases (ih₁ hsplit.2 hshr₁) $$ H1 Hsb1 with ⟨%shr₁, %bs₁, ⟨%hfb1, %hfl1, %hm1⟩, Hsb1', Htok1⟩
      subst hfl0 hfl1
      iexists (shr₀ ++ shr₁), (bs₀ ++ bs₁)
      isplitl []
      · ipureintro
        refine ⟨by rw [borLeavesFrac_append, hfb0, hfb1], by simp,
          .pair v₀ v₁ τ₀ τ₁ v₀_llbc v₁_llbc dv₀ dv₁ shr₀ shr₁ bs₀ bs₁ hm0 hm1⟩
      · simp only [splitPendingByTyDag, valAllSymBs]
        isplitl [Hsb0' Hsb1']
        · iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb0' Hsb1'
        · iapply (symRawShrTokBag_append γt shr₀ shr₁).mpr; iframe Htok0 Htok1
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOKDag] at hsplit

private theorem outerNestedLoanValsDag_map_fst {R : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList},
      OuterLoansMatchDag R L S_sym v τ v_tpl v_full shr_full →
      (outerNestedLoanValsDag R v τ v_full).map Prod.fst = outerNestedLoanIdsDag R v τ
  | _, _, _, _, _, .bool _ | _, _, _, _, _, .int _ | _, _, _, _, _, .unit
  | _, _, _, _, _, .rawPtr _ _ _ _ | _, _, _, _, _, .sym _ _ _ _ _ _
  | _, _, _, _, _, .borrowShr _ _ _ _ _ _ _ _ _ _ _ => rfl
  | _, _, _, _, _, .symB _ _ _ _ _ => rfl
  | _, _, _, _, _, .loanMut ℓ_r τ_r _ v_f _ _ _ _ => by
    cases τ_r <;> dsimp only [outerNestedLoanValsDag, outerNestedLoanIdsDag] <;> try rfl
    split <;> rfl
  | _, _, _, _, _, .borrowMut _ _ _ _ _ _ _ hmem _ ho => by
    simp only [outerNestedLoanValsDag, outerNestedLoanIdsDag, hmem, ↓reduceIte]
    exact outerNestedLoanValsDag_map_fst ho
  | _, _, _, _, _, .left _ _ _ _ _ _ _ _ _ ho => by
    dsimp only [outerNestedLoanValsDag, outerNestedLoanIdsDag]
    exact outerNestedLoanValsDag_map_fst ho
  | _, _, _, _, _, .right _ _ _ _ _ _ _ _ _ ho => by
    dsimp only [outerNestedLoanValsDag, outerNestedLoanIdsDag]
    exact outerNestedLoanValsDag_map_fst ho
  | _, _, _, _, _, .pair _ _ _ _ _ _ _ _ _ _ ho0 ho1 => by
    simp only [outerNestedLoanValsDag, outerNestedLoanIdsDag, List.map_append]
    rw [outerNestedLoanValsDag_map_fst ho0, outerNestedLoanValsDag_map_fst ho1]

private theorem absMutLoanInputsNested_nil_iff_nested_nil {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {nestedIns : List (LLBC.Val × ShrList)} :
    absMutLoanInputsNested (GF := GF) γt L [] [] nestedIns ⊢ ⌜nestedIns = []⌝ := by
  cases nestedIns with
  | nil => iintro _; ipureintro; rfl
  | cons _ _ => dsimp only [absMutLoanInputsNested]; iintro Hfalse; iexfalso; iexact Hfalse

private theorem absMutLoanInputsNested_split_outer {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      L₁.length = hvs₁.length →
      absMutLoanInputsNested (GF := GF) γt L (L₁ ++ L₂) (hvs₁ ++ hvs₂) nestedIns ⊢
        ∃ n₁ n₂, ⌜nestedIns = n₁ ++ n₂ ∧ n₁.length = (L₁.filter (fun p => isNestedMutSlot p.2)).length⌝ ∗
          absMutLoanInputsNested γt L L₁ hvs₁ n₁ ∗ absMutLoanInputsNested γt L L₂ hvs₂ n₂
  | [], L₂, [], hvs₂, nestedIns, _ => by
    dsimp only [List.nil_append, List.filter_nil, List.length_nil]
    iintro H; iexists [], nestedIns
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl []; · dsimp only [absMutLoanInputsNested]; ipureintro; trivial
    · iexact H
  | [], _, _ :: _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, h => by simp at h
  | (ℓ, τ) :: L₁, L₂, hv :: hvs₁, hvs₂, nestedIns, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    dsimp only [List.cons_append, absMutLoanInputsNested]
    by_cases hnest : isNestedMutSlot τ = Bool.true
    · simp only [hnest, ↓reduceIte]
      cases nestedIns with
      | nil => exact BI.false_elim
      | cons nr ns_rest =>
        rcases nr with ⟨v_gb, shr_gb⟩
        iintro ⟨Hhead, Hrest⟩
        icases absMutLoanInputsNested_split_outer hlen $$ Hrest with ⟨%n₁, %n₂, ⟨%hn_eq, %hn_len⟩, H₁, H₂⟩
        iexists ((v_gb, shr_gb) :: n₁), n₂
        isplitl []; · ipureintro; exact ⟨by simp [hn_eq], by simp [hnest, hn_len]⟩
        isplitl [Hhead H₁]
        · isplitl [Hhead]; · iexact Hhead
          · iexact H₁
        · iexact H₂
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hnest
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhead, Hrest⟩
      icases absMutLoanInputsNested_split_outer hlen $$ Hrest with ⟨%n₁, %n₂, ⟨%hn_eq, %hn_len⟩, H₁, H₂⟩
      iexists n₁, n₂
      isplitl []; · ipureintro; exact ⟨hn_eq, by simp [hnf, hn_len]⟩
      isplitl [Hhead H₁]
      · isplitl [Hhead]; · iexact Hhead
        · iexact H₁
      · iexact H₂

private theorem plug_outerLoans_dag_aux {R : List RegionVar} {S : ShrCtx} {S_sym : SymCtx}
    {remTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {a? : Option PL.Addr} {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv_v : DataVal}
      {shr_full : ShrList} {bs : List (RegionVar × Loan × PosFrac)}
      {ins : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      SplitPendingArgOKDag R v τ = Bool.true →
      SplitPendingValMatchDag R L S S_sym v τ v_tpl dv_v shr_full bs →
      LoanSlotLookupMatch remTable (activeLoanMutTys (splitPendingByTyDag R v τ).1) ins →
      LLBC.Iris.ownValCellsOpt (GF := GF) γt a? v_tpl -∗
        symRawShrTokBag γt shr_full -∗
        absMutLoanInputsNested γt L (activeLoanMutTys (splitPendingByTyDag R v τ).1) ins nestedIns -∗
        ∃ v_full,
          ⌜v_full.sizeof = v_tpl.sizeof ∧
           OuterLoansMatchDag R L S_sym v τ v_tpl v_full shr_full ∧
           SymTyMatchesOwn τ v_full (outerMergeLoansVal remTable (splitPendingByTyDag R v τ).1 dv_v) ∧
           SymShrTokMatch shr_full
             (symShrLeaves τ v_full (outerMergeLoansVal remTable (splitPendingByTyDag R v τ).1 dv_v)) ∧
           nestedIns = (outerNestedLoanValsDag R v τ v_full).map (fun q => (q.2.2, []))⌝ ∗
          LLBC.Iris.ownValCellsOpt γt a? v_full ∗
          symRawShrTokBag γt shr_full := by
  intro a? v τ v_tpl dv_v shr_full bs ins nestedIns hsplit hm hlook
  induction hm generalizing a? ins nestedIns with
  | bool _ =>
    simp only [splitPendingByTyDag, activeLoanMutTys, outerMergeLoansVal]
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists (.lit (.bool _))
      isplitl []
      · ipureintro; exact ⟨rfl, .bool _, .bool _, by simp [symShrLeaves], rfl⟩
      · iframe Hc Hshr
  | int _ =>
    simp only [splitPendingByTyDag, activeLoanMutTys, outerMergeLoansVal]
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists (.lit (.int _))
      isplitl []
      · ipureintro; exact ⟨rfl, .int _, .int _, by simp [symShrLeaves], rfl⟩
      · iframe Hc Hshr
  | unit =>
    simp only [splitPendingByTyDag, activeLoanMutTys, outerMergeLoansVal]
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists (.lit .unit)
      isplitl []
      · ipureintro; exact ⟨rfl, .unit, .unit, by simp [symShrLeaves], rfl⟩
      · iframe Hc Hshr
  | rawPtr bi off τ_v τ =>
    simp only [splitPendingByTyDag, activeLoanMutTys, outerMergeLoansVal]
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists (.rawPtr bi off)
      isplitl []
      · ipureintro; exact ⟨rfl, .rawPtr bi off τ_v τ, .rawPtr bi off τ, by simp [symShrLeaves], rfl⟩
      · iframe Hc Hshr
  | sym σ τ_s v_llbc dv hb hp =>
    simp only [splitPendingByTyDag, activeLoanMutTys, outerMergeLoansVal]
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists v_llbc
      isplitl []
      · ipureintro
        exact ⟨rfl, .sym σ τ_s v_llbc dv hb hp, .of_ownPlainValTy hp,
          by simp [symShrLeaves_eq_nil_of_hasRef_false (Ty.hasRef_eq_false_of_hasBorrows_false hb)],
          rfl⟩
      · iframe Hc Hshr
  | loanMut ℓ_r τ_r τ_llbc dv_r hlo hsz =>
    have hfst : (splitPendingByTyDag R (.loanMut ℓ_r τ_r) τ_r).1 = .loanMut ℓ_r τ_r := by
      cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
      split <;> rfl
    rw [hfst] at hlook ⊢
    cases ins with
    | nil => cases hlook
    | cons hv_in ins_tl =>
      cases ins_tl with
      | cons _ _ => cases hlook.2
      | nil =>
        rcases hlo with hb | ⟨ρ', τ', rfl, hmem, hb_true, hnm, hnot_shr⟩
        · have hne_nest : isNestedMutSlot τ_r = Bool.false := by simp [isNestedMutSlot, hb]
          simp only [activeLoanMutTys, absMutLoanInputsNested, hne_nest, Bool.false_eq_true, ↓reduceIte,
            outerMergeLoansVal]
          iintro Hc Hshr ⟨⟨%v_r, Hmut, %hp⟩, Hin_rest⟩
          icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin_rest with %hn_nil
          subst hn_nil
          ihave Hc' : LLBC.Iris.ownValCellsOpt (GF := GF) γt a? v_r $$ [Hc Hmut]
          · iapply LLBC.Iris.ownValCellsOpt_loanMut_to_val; iframe Hc Hmut
          iexists v_r
          isplitl []
          · ipureintro
            have heq_dv : lookupSlotDataVal remTable (.loan ℓ_r, eraseTyData τ_r) = hv_in := hlook.1
            rw [heq_dv]
            have hnv : outerNestedLoanValsDag R (.loanMut ℓ_r τ_r) τ_r v_r = [] := by
              cases τ_r <;> simp [Ty.hasBorrows] at hb <;> simp [outerNestedLoanValsDag]
            refine ⟨?_, .loanMut ℓ_r τ_r τ_llbc v_r hv_in (.inl hb) hsz (.of_ownPlainValTy hp),
              .of_ownPlainValTy hp,
              by simp [symShrLeaves_eq_nil_of_hasRef_false (Ty.hasRef_eq_false_of_hasBorrows_false hb)],
              by simp [hnv]⟩
            rw [(SymTyMatchesOwn.of_ownPlainValTy hp).sizeof_eq, ← hsz]; rfl
          iframe Hc' Hshr
        · have hnest : isNestedMutSlot (.refMut ρ' τ') = Bool.true := by
            simp only [isNestedMutSlot]; rw [hb_true, hnm]
          simp only [activeLoanMutTys, absMutLoanInputsNested, hnest, ↓reduceIte, outerMergeLoansVal]
          cases nestedIns with
          | nil => iintro _ _ Hfalse; iexfalso; iexact Hfalse
          | cons hd nested_tl =>
            rcases hd with ⟨v_gb, shr_gb⟩
            iintro Hc Hshr ⟨⟨Hmut, Hshr_gb, %hm_ty, %hm_tok⟩, Hin_rest⟩
            icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin_rest with %hn_nil
            subst hn_nil
            have hhref_false : (Ty.refMut ρ' τ').hasRef = Bool.false :=
              Ty.hasRef_eq_false_of_hasShrBorrows_false hnot_shr
            have hτ'_href_false : τ'.hasRef = Bool.false := by simpa [Ty.hasRef] using hhref_false
            have hshr_nil : symShrLeaves (.refMut ρ' τ') v_gb hv_in = [] := by
              cases v_gb <;> simp [symShrLeaves, hτ'_href_false]
            rw [hshr_nil, SymShrTokMatch.nil_iff] at hm_tok
            subst hm_tok
            ihave Hc' : LLBC.Iris.ownValCellsOpt (GF := GF) γt a? v_gb $$ [Hc Hmut]
            · iapply LLBC.Iris.ownValCellsOpt_loanMut_to_val; iframe Hc Hmut
            iexists v_gb
            isplitl []
            · ipureintro
              have heq_dv : lookupSlotDataVal remTable (.loan ℓ_r, eraseTyData (.refMut ρ' τ')) = hv_in := hlook.1
              rw [heq_dv]
              have hmem' : ρ' ∈ R := List.contains_iff_mem.mp hmem
              have hreg : (Ty.refMut ρ' τ').containsAnyRegion R = Bool.true := by
                simp only [Ty.containsAnyRegion, List.any_eq_true]
                exact ⟨ρ', hmem', by simp [Ty.containsRegion]⟩
              have hnv : outerNestedLoanValsDag R (.loanMut ℓ_r (.refMut ρ' τ')) (.refMut ρ' τ') v_gb =
                  [(ℓ_r, .refMut ρ' τ', v_gb)] := by
                simp [outerNestedLoanValsDag, hreg, hmem']
              refine ⟨?_, .loanMut ℓ_r (.refMut ρ' τ') τ_llbc v_gb hv_in
                (.inr ⟨ρ', τ', rfl, hmem, hb_true, hnm, hnot_shr⟩) hsz hm_ty, hm_ty,
                by simp [hshr_nil], by simp [hnv]⟩
              rw [hm_ty.sizeof_eq, ← hsz]; rfl
            iframe Hc' Hshr
  | borrowMut ℓ_b ρ' w τ' w_tpl dv shr_w bs_w hmem hnm hm_w ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    simp only [splitPendingByTyDag, hmem, ↓reduceIte] at hlook ⊢
    cases a? with
    | none =>
      simp only [LLBC.Iris.ownValCellsOpt_none, LLBC.Iris.ownValCellsNoAddr]
      iintro ⟨%a', Ha', Hw⟩ Hshr Hin
      ihave Hw_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some a') w_tpl $$ [Hw]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hw
      icases (ih (a? := some a') (nestedIns := nestedIns) hsplit.2 hlook) $$ Hw_opt Hshr Hin with
        ⟨%w_full, ⟨%_, %hm_o, %hm_ty, %hm_tok, %hn_eq⟩, Hw', Hshr'⟩
      iexists (.borrowMut (L ℓ_b) w_full)
      isplitl []
      · ipureintro
        refine ⟨rfl, .borrowMut ℓ_b ρ' w τ' w_tpl w_full shr_w hmem hnm hm_o,
          .refMut hm_ty.isLLBC hm_ty.hasOuterLoan_false hm_ty.hasNoLoanShr
            hm_ty.sizeof_eq hm_ty.valHasType (fun hnb => hm_ty.to_ownPlainValTy hnb) (fun _ => hm_ty),
          ?_, by simp only [outerNestedLoanValsDag, hmem, ↓reduceIte, hn_eq]⟩
        dsimp only [symShrLeaves]
        split
        · exact hm_tok
        · rename_i hnr
          have hnil : symShrLeaves τ' w_full (outerMergeLoansVal remTable (splitPendingByTyDag R w τ').1 dv) = [] :=
            symShrLeaves_eq_nil_of_hasRef_false (Bool.eq_false_iff.mpr hnr)
          rw [hnil] at hm_tok; exact hm_tok
      isplitr [Hshr']
      · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCellsNoAddr]
        iexists a'; iframe Ha'
        simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hw'
      · iexact Hshr'
    | some a =>
      simp only [LLBC.Iris.ownValCellsOpt_some, LLBC.Iris.ownValCells]
      iintro ⟨%a', Ha', Hcell, Hw⟩ Hshr Hin
      ihave Hw_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some a') w_tpl $$ [Hw]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hw
      icases (ih (a? := some a') (nestedIns := nestedIns) hsplit.2 hlook) $$ Hw_opt Hshr Hin with
        ⟨%w_full, ⟨%_, %hm_o, %hm_ty, %hm_tok, %hn_eq⟩, Hw', Hshr'⟩
      iexists (.borrowMut (L ℓ_b) w_full)
      isplitl []
      · ipureintro
        refine ⟨rfl, .borrowMut ℓ_b ρ' w τ' w_tpl w_full shr_w hmem hnm hm_o,
          .refMut hm_ty.isLLBC hm_ty.hasOuterLoan_false hm_ty.hasNoLoanShr
            hm_ty.sizeof_eq hm_ty.valHasType (fun hnb => hm_ty.to_ownPlainValTy hnb) (fun _ => hm_ty),
          ?_, by simp only [outerNestedLoanValsDag, hmem, ↓reduceIte, hn_eq]⟩
        dsimp only [symShrLeaves]
        split
        · exact hm_tok
        · rename_i hnr
          have hnil : symShrLeaves τ' w_full (outerMergeLoansVal remTable (splitPendingByTyDag R w τ').1 dv) = [] :=
            symShrLeaves_eq_nil_of_hasRef_false (Bool.eq_false_iff.mpr hnr)
          rw [hnil] at hm_tok; exact hm_tok
      isplitr [Hshr']
      · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCells]
        iexists a'; iframe Ha' Hcell
        simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hw'
      · iexact Hshr'
  | borrowShr ℓ_s τ_v ρ' τ' q u_pl hv_s hmem hhref _ hsym hsz =>
    simp only [splitPendingByTyDag, hmem, ↓reduceIte, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists (.borrowShr (L ℓ_s))
      isplitl []
      · ipureintro
        refine ⟨rfl, .borrowShr ℓ_s τ_v ρ' τ' q u_pl hv_s hmem hhref hsym hsz,
          .ref hsym.valHasType, ?_, by simp [outerNestedLoanValsDag]⟩
        simp only [symShrLeaves, SymShrTokMatch_cons_cons, hhref, Bool.false_eq_true, ↓reduceIte,
          SymShrTokMatch_nil_nil]
        exact ⟨trivial, hsym, hsz, trivial⟩
      iframe Hc Hshr
  | symB σ τ_s r dv hS hc hm_s htok =>
    dsimp only [splitPendingByTyDag, outerMergeLoansVal] at hlook ⊢
    by_cases hcon : τ_s.containsAnyRegion R = Bool.true
    · simp only [hcon, ↓reduceIte, activeLoanMutTys] at hlook ⊢
      cases ins with
      | cons _ _ => cases hlook
      | nil =>
        iintro Hc Hshr Hin
        icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
        subst hn_nil
        iexists r.lv
        isplitl []
        · ipureintro
          exact ⟨rfl, by simpa [hcon] using OuterLoansMatchDag.symB (R := R) (L := L) σ τ_s r hS hc,
            hm_s, htok, by simp [outerNestedLoanValsDag]⟩
        iframe Hc Hshr
    · simp only [hcon, Bool.false_eq_true, ↓reduceIte, activeLoanMutTys] at hlook ⊢
      have hnot_shr : τ_s.hasShrBorrows = Bool.false := by
        have hcon_f : τ_s.containsAnyRegion R = Bool.false := Bool.eq_false_iff.mpr hcon
        rcases hc with hc' | hn
        · rw [hcon_f] at hc'; cases hc'
        · exact hn
      cases ins with
      | cons _ _ => cases hlook
      | nil =>
        iintro Hc Hshr Hin
        icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
        subst hn_nil
        iexists r.lv
        isplitl []
        · ipureintro
          refine ⟨rfl, by simpa [hcon] using OuterLoansMatchDag.symB (R := R) (L := L) σ τ_s r hS hc,
            hm_s, ?_, by simp [outerNestedLoanValsDag]⟩
          simp [symShrLeaves_eq_nil_of_hasRef_false (Ty.hasRef_eq_false_of_hasShrBorrows_false hnot_shr)]
        iframe Hc Hshr
  | left w τ₁_v τ₀ τ₁ w_tpl τ₁_llbc dv₀ shr_w bs_w hsz hm_w ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    simp only [splitPendingByTyDag, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    cases a? with
    | none =>
      simp only [LLBC.Iris.ownValCellsOpt_none, LLBC.Iris.ownValCellsNoAddr]
      iintro Hc Hshr Hin
      ihave Hw₀ : LLBC.Iris.ownValCellsOpt (GF := GF) γt none w_tpl $$ [Hc]
      · simp only [LLBC.Iris.ownValCellsOpt_none]; iexact Hc
      icases (ih (a? := none) hsplit.2 hlook) $$ Hw₀ Hshr Hin with
        ⟨%w_full, ⟨%hsz_w, %hm_o, %hm_ty, %hm_tok, %hn_eq⟩, Hc', Hshr'⟩
      iexists (.left w_full τ₁_llbc)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz_w], .left w τ₁_v τ₀ τ₁ w_tpl w_full τ₁_llbc shr_w hsz hm_o,
          .left hm_ty hsz, hm_tok, by simpa [outerNestedLoanValsDag] using hn_eq⟩
      isplitr [Hshr']
      · ihave Hwc : LLBC.Iris.ownValCellsNoAddr γt w_full $$ [Hc']
        · simp only [← LLBC.Iris.ownValCellsOpt_none]; iexact Hc'
        dsimp only [LLBC.Iris.ownValCellsNoAddr]; iexact Hwc
      · iexact Hshr'
    | some a =>
      simp only [LLBC.Iris.ownValCellsOpt_some, LLBC.Iris.ownValCells]
      iintro ⟨Htag, Hw, Hpad⟩ Hshr Hin
      ihave Hw₀ : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some (a.shift 1)) w_tpl $$ [Hw]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hw
      icases (ih (a? := some (a.shift 1)) hsplit.2 hlook) $$ Hw₀ Hshr Hin with
        ⟨%w_full, ⟨%hsz_w, %hm_o, %hm_ty, %hm_tok, %hn_eq⟩, Hw', Hshr'⟩
      iexists (.left w_full τ₁_llbc)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz_w], .left w τ₁_v τ₀ τ₁ w_tpl w_full τ₁_llbc shr_w hsz hm_o,
          .left hm_ty hsz, hm_tok, by simpa [outerNestedLoanValsDag] using hn_eq⟩
      isplitr [Hshr']
      · dsimp only [LLBC.Iris.ownValCells]; rw [hsz_w]
        ihave Hwc : LLBC.Iris.ownValCells γt (a.shift 1) w_full $$ [Hw']
        · simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hw'
        iframe Htag Hwc Hpad
      · iexact Hshr'
  | right w τ₀_v τ₀ τ₁ w_tpl τ₀_llbc dv₁ shr_w bs_w hsz hm_w ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    simp only [splitPendingByTyDag, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    cases a? with
    | none =>
      simp only [LLBC.Iris.ownValCellsOpt_none, LLBC.Iris.ownValCellsNoAddr]
      iintro Hc Hshr Hin
      ihave Hw₀ : LLBC.Iris.ownValCellsOpt (GF := GF) γt none w_tpl $$ [Hc]
      · simp only [LLBC.Iris.ownValCellsOpt_none]; iexact Hc
      icases (ih (a? := none) hsplit.2 hlook) $$ Hw₀ Hshr Hin with
        ⟨%w_full, ⟨%hsz_w, %hm_o, %hm_ty, %hm_tok, %hn_eq⟩, Hc', Hshr'⟩
      iexists (.right w_full τ₀_llbc)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz_w], .right w τ₀_v τ₀ τ₁ w_tpl w_full τ₀_llbc shr_w hsz hm_o,
          .right hm_ty hsz, hm_tok, by simpa [outerNestedLoanValsDag] using hn_eq⟩
      isplitr [Hshr']
      · ihave Hwc : LLBC.Iris.ownValCellsNoAddr γt w_full $$ [Hc']
        · simp only [← LLBC.Iris.ownValCellsOpt_none]; iexact Hc'
        dsimp only [LLBC.Iris.ownValCellsNoAddr]; iexact Hwc
      · iexact Hshr'
    | some a =>
      simp only [LLBC.Iris.ownValCellsOpt_some, LLBC.Iris.ownValCells]
      iintro ⟨Htag, Hw, Hpad⟩ Hshr Hin
      ihave Hw₀ : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some (a.shift 1)) w_tpl $$ [Hw]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hw
      icases (ih (a? := some (a.shift 1)) hsplit.2 hlook) $$ Hw₀ Hshr Hin with
        ⟨%w_full, ⟨%hsz_w, %hm_o, %hm_ty, %hm_tok, %hn_eq⟩, Hw', Hshr'⟩
      iexists (.right w_full τ₀_llbc)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz_w], .right w τ₀_v τ₀ τ₁ w_tpl w_full τ₀_llbc shr_w hsz hm_o,
          .right hm_ty hsz, hm_tok, by simpa [outerNestedLoanValsDag] using hn_eq⟩
      isplitr [Hshr']
      · dsimp only [LLBC.Iris.ownValCells]; rw [hsz_w]
        ihave Hwc : LLBC.Iris.ownValCells γt (a.shift 1) w_full $$ [Hw']
        · simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hw'
        iframe Htag Hwc Hpad
      · iexact Hshr'
  | pair v₀ v₁ τ₀ τ₁ v₀_tpl v₁_tpl dv₀ dv₁ shr₀ shr₁ bs₀ bs₁ hm₀ hm₁ ih₀ ih₁ =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    simp only [splitPendingByTyDag, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    obtain ⟨hlen₀, hl0, hl1⟩ := loanSlotLookupMatch_append hlook
    rw [← List.take_append_drop (activeLoanMutTys (splitPendingByTyDag R v₀ τ₀).1).length ins]
    cases a? with
    | none =>
      simp only [LLBC.Iris.ownValCellsOpt_none, LLBC.Iris.ownValCellsNoAddr]
      iintro ⟨Hc₀, Hc₁⟩ Hshr Hin
      icases (symRawShrTokBag_append γt shr₀ shr₁).mp $$ Hshr with ⟨Hshr₀, Hshr₁⟩
      icases absMutLoanInputsNested_split_outer hlen₀.symm $$ Hin with ⟨%n₀, %n₁, ⟨%hn_split, _⟩, Hin₀, Hin₁⟩
      ihave Hc₀_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt none v₀_tpl $$ [Hc₀]
      · simp only [LLBC.Iris.ownValCellsOpt_none]; iexact Hc₀
      ihave Hc₁_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt none v₁_tpl $$ [Hc₁]
      · simp only [LLBC.Iris.ownValCellsOpt_none]; iexact Hc₁
      icases (ih₀ (a? := none) hsplit.1 hl0) $$ Hc₀_opt Hshr₀ Hin₀ with
        ⟨%v₀_full, ⟨%hsz0, %hmo0, %hmty0, %hmtok0, %hn0⟩, Hc₀', Hshr₀'⟩
      icases (ih₁ (a? := none) hsplit.2 hl1) $$ Hc₁_opt Hshr₁ Hin₁ with
        ⟨%v₁_full, ⟨%hsz1, %hmo1, %hmty1, %hmtok1, %hn1⟩, Hc₁', Hshr₁'⟩
      iexists (.pair v₀_full v₁_full)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz0, hsz1],
          .pair v₀ v₁ τ₀ τ₁ v₀_tpl v₁_tpl v₀_full v₁_full shr₀ shr₁ hmo0 hmo1,
          .pair hmty0 hmty1, by simp only [symShrLeaves]; exact hmtok0.append hmtok1,
          by simp [outerNestedLoanValsDag, hn_split, hn0, hn1]⟩
      isplitl [Hc₀' Hc₁']
      · ihave H0c : LLBC.Iris.ownValCellsNoAddr γt v₀_full $$ [Hc₀']
        · simp only [← LLBC.Iris.ownValCellsOpt_none]; iexact Hc₀'
        ihave H1c : LLBC.Iris.ownValCellsNoAddr γt v₁_full $$ [Hc₁']
        · simp only [← LLBC.Iris.ownValCellsOpt_none]; iexact Hc₁'
        dsimp only [LLBC.Iris.ownValCellsNoAddr]; iframe H0c H1c
      · iapply (symRawShrTokBag_append γt shr₀ shr₁).mpr; iframe Hshr₀' Hshr₁'
    | some a =>
      simp only [LLBC.Iris.ownValCellsOpt_some, LLBC.Iris.ownValCells]
      iintro ⟨Hc₀, Hc₁⟩ Hshr Hin
      icases (symRawShrTokBag_append γt shr₀ shr₁).mp $$ Hshr with ⟨Hshr₀, Hshr₁⟩
      icases absMutLoanInputsNested_split_outer hlen₀.symm $$ Hin with ⟨%n₀, %n₁, ⟨%hn_split, _⟩, Hin₀, Hin₁⟩
      ihave Hc₀_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some a) v₀_tpl $$ [Hc₀]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hc₀
      ihave Hc₁_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some (a.shift v₀_tpl.sizeof)) v₁_tpl $$ [Hc₁]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hc₁
      icases (ih₀ (a? := some a) hsplit.1 hl0) $$ Hc₀_opt Hshr₀ Hin₀ with
        ⟨%v₀_full, ⟨%hsz0, %hmo0, %hmty0, %hmtok0, %hn0⟩, Hc₀', Hshr₀'⟩
      icases (ih₁ (a? := some (a.shift v₀_tpl.sizeof)) hsplit.2 hl1) $$ Hc₁_opt Hshr₁ Hin₁ with
        ⟨%v₁_full, ⟨%hsz1, %hmo1, %hmty1, %hmtok1, %hn1⟩, Hc₁', Hshr₁'⟩
      iexists (.pair v₀_full v₁_full)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz0, hsz1],
          .pair v₀ v₁ τ₀ τ₁ v₀_tpl v₁_tpl v₀_full v₁_full shr₀ shr₁ hmo0 hmo1,
          .pair hmty0 hmty1, by simp only [symShrLeaves]; exact hmtok0.append hmtok1,
          by simp [outerNestedLoanValsDag, hn_split, hn0, hn1]⟩
      isplitl [Hc₀' Hc₁']
      · dsimp only [LLBC.Iris.ownValCells]; rw [hsz0]
        ihave H0c : LLBC.Iris.ownValCells γt a v₀_full $$ [Hc₀']
        · simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hc₀'
        ihave H1c : LLBC.Iris.ownValCells γt (a.shift v₀_tpl.sizeof) v₁_full $$ [Hc₁']
        · simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hc₁'
        iframe H0c H1c
      · iapply (symRawShrTokBag_append γt shr₀ shr₁).mpr; iframe Hshr₀' Hshr₁'

private theorem mutLoanTok_plug_outerLoans_dag {R : List RegionVar} {S : ShrCtx} {S_sym : SymCtx}
    {remTable : List ((SlotKey × DataTy) × DataVal)}
    {ℓ : Loan} {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv_v : DataVal}
    {shr_full : ShrList} {bs : List (RegionVar × Loan × PosFrac)}
    {ins : List DataVal} {nestedIns : List (LLBC.Val × ShrList)}
    (hsplit : SplitPendingArgOKDag R v τ = Bool.true)
    (hm : SplitPendingValMatchDag R L S S_sym v τ v_tpl dv_v shr_full bs)
    (hlook : LoanSlotLookupMatch remTable (activeLoanMutTys (splitPendingByTyDag R v τ).1) ins) :
    ((L ℓ ↦mut[γt] v_tpl) : IProp GF) -∗
      symRawShrTokBag γt shr_full -∗
      absMutLoanInputsNested γt L (activeLoanMutTys (splitPendingByTyDag R v τ).1) ins nestedIns -∗
      ∃ v_full,
        ⌜v_full.sizeof = v_tpl.sizeof ∧
         OuterLoansMatchDag R L S_sym v τ v_tpl v_full shr_full ∧
         SymTyMatchesOwn τ v_full (outerMergeLoansVal remTable (splitPendingByTyDag R v τ).1 dv_v) ∧
         SymShrTokMatch shr_full
           (symShrLeaves τ v_full (outerMergeLoansVal remTable (splitPendingByTyDag R v τ).1 dv_v)) ∧
         nestedIns = (outerNestedLoanValsDag R v τ v_full).map (fun q => (q.2.2, []))⌝ ∗
        (L ℓ ↦mut[γt] v_full) ∗
        symRawShrTokBag γt shr_full := by
  dsimp only [LLBC.Iris.mutLoanTok]
  iintro ⟨%a, #Ha, Hc⟩ Hshr Hin
  ihave Hc_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some a) v_tpl $$ [Hc]
  · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hc
  icases (plug_outerLoans_dag_aux (a? := some a) hsplit hm hlook) $$ Hc_opt Hshr Hin with
    ⟨%v_full, %hp, Hc', Hshr'⟩
  iexists v_full
  isplitl []; · ipureintro; exact hp
  isplitr [Hshr']
  · iexists a
    ihave Hc_cells : LLBC.Iris.ownValCells γt a v_full $$ [Hc']
    · simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hc'
    iframe Ha Hc_cells
  · iexact Hshr'

/-! ### `splitLoanMultiCtx` & Ghost Map Allocation -/

theorem allocSplitLoanGhostMapsMulti {keys : List Loan} (hnd : keys.Nodup) :
    ⊢@{IProp GF} |==>
      ∃ γOf : Loan → GName,
        [∗list] ℓ ∈ keys,
          Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
            (γOf ℓ) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val) := by
  induction keys with
  | nil =>
    iintro; imodintro; iexists (fun _ => default)
    iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons ℓ rest ih =>
    obtain ⟨hnot, hnd_r⟩ := List.nodup_cons.mp hnd
    iintro
    imod (Iris.ghost_map_alloc_empty
      (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)) with ⟨%γ₀, Hauth₀⟩
    imod (ih hnd_r) with ⟨%γOf, Hrest⟩
    imodintro
    iexists (fun ℓ' => if ℓ' == ℓ then γ₀ else γOf ℓ')
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hauth₀]
    · simp only [beq_self_eq_true, ↓reduceIte]; iexact Hauth₀
    · iapply (BI.BigSepL.bigSepL_mono (l := rest) fun {_ ℓ'} hlk => by
        have hm : ℓ' ∈ rest := List.mem_of_getElem? hlk
        have hne : (ℓ' == ℓ) = Bool.false := beq_false_of_ne (fun heq => hnot (heq ▸ hm))
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact .rfl) $$ Hrest

def splitLoanMultiCtx (ctx : NestedResCtx GF) (loanKeys borKeys : List Loan)
    (γOf : Loan → GName) : NestedResCtx GF :=
  { ctx with
    resLoan := fun ℓ v shr hv =>
      if ℓ ∈ loanKeys then iprop(⌜shr = []⌝ ∗ splitLoanGhostElem (γOf ℓ) v)
      else ctx.resLoan ℓ v shr hv
    resBor := fun ℓ v shr =>
      if ℓ ∈ borKeys then iprop(emp)
      else ctx.resBor ℓ v shr }

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem universalNestedCtxWF_splitLoanMultiCtx {ctx : NestedResCtx GF}
    {loanKeys borKeys : List Loan} {γOf : Loan → GName}
    (h : UniversalNestedCtxWF ctx) :
    UniversalNestedCtxWF (splitLoanMultiCtx ctx loanKeys borKeys γOf) where
  loanChildSlot_isChildOut := h.loanChildSlot_isChildOut
  hresLoan_indep := fun ℓ v shr hv₁ hv₂ => by
    dsimp only [splitLoanMultiCtx]; split
    · exact .rfl
    · exact h.hresLoan_indep ℓ v shr hv₁ hv₂
  hresLoan_dup := fun ℓ v shr hv => by
    dsimp only [splitLoanMultiCtx]; split
    · iintro #H; isplitl [] <;> iexact H
    · exact h.hresLoan_dup ℓ v shr hv
  hresBor_dup := fun ℓ v shr => by
    dsimp only [splitLoanMultiCtx]; split
    · exact BI.emp_sep.mpr
    · exact h.hresBor_dup ℓ v shr

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absNestedLoanResiduals_splitLoanMultiCtx_eq {ctx : NestedResCtx GF}
    {loanKeys borKeys : List Loan} {γOf : Loan → GName} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal} {ns : List (LLBC.Val × ShrList)},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.true → p.1 ∉ loanKeys) →
      absNestedLoanResiduals (splitLoanMultiCtx ctx loanKeys borKeys γOf) slots hvs ns =
        absNestedLoanResiduals ctx slots hvs ns
  | [], [], [], _ | [], [], _ :: _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, ns, hnot => by
    dsimp only [absNestedLoanResiduals]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · simp only [hn, ↓reduceIte]
      cases ns with
      | nil => rfl
      | cons nr resRest =>
        rcases nr with ⟨v_gb, shr_gb⟩
        have hℓ : ℓ ∉ loanKeys := hnot (ℓ, τ) (.head _) hn
        have hres : (splitLoanMultiCtx ctx loanKeys borKeys γOf).resLoan ℓ v_gb shr_gb hv =
            ctx.resLoan ℓ v_gb shr_gb hv := by simp [splitLoanMultiCtx, hℓ]
        dsimp only [absNestedLoanResiduals]
        rw [hres, absNestedLoanResiduals_splitLoanMultiCtx_eq
          fun p hp => hnot p (.tail _ hp)]
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      exact absNestedLoanResiduals_splitLoanMultiCtx_eq fun p hp => hnot p (.tail _ hp)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjOutputs_splitLoanMultiCtx_eq {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {loanKeys borKeys : List Loan} {γOf : Loan → GName}
    {inTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal)} :
    ∀ {ps : List AbsProj} {hvs : List DataVal},
      (∀ p ∈ ps, p.isPendingProjBorrows = Bool.true → ∀ k ∈ loanKeys, p.containsLoan k = Bool.false) →
      absPendingProjOutputs (GF := GF) γt M (splitLoanMultiCtx ctx loanKeys borKeys γOf) inTable ps hvs =
        absPendingProjOutputs γt M ctx inTable ps hvs
  | [], [], _ | [], _ :: _, _ => rfl
  | .pendingProjBorrows ℓ τ R :: ps, hvs, hnot => by
    have hℓ : ℓ ∉ loanKeys := fun hm => by
      have hf := hnot (.pendingProjBorrows ℓ τ R) (.head _) rfl ℓ hm
      simp [AbsProj.containsLoan] at hf
    have hres : ∀ v_gb shr_gb hv,
        (splitLoanMultiCtx ctx loanKeys borKeys γOf).resLoan ℓ v_gb shr_gb hv =
          ctx.resLoan ℓ v_gb shr_gb hv := fun v_gb shr_gb hv => by simp [splitLoanMultiCtx, hℓ]
    have hslot : (splitLoanMultiCtx ctx loanKeys borKeys γOf).loanChildSlot? = ctx.loanChildSlot? := rfl
    dsimp only [absPendingProjOutputs]
    cases giveBackDataTy? R τ with
    | none =>
      have hat : pendingProjBorrowShrAtom (GF := GF) γt M (splitLoanMultiCtx ctx loanKeys borKeys γOf) ℓ τ R =
          pendingProjBorrowShrAtom γt M ctx ℓ τ R := by
        dsimp only [pendingProjBorrowShrAtom]; simp only [hres]
      dsimp only
      rw [hat, absPendingProjOutputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)]
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons hv_ret hvs' =>
        have hlk : lookupPendingLoanInVal (splitLoanMultiCtx ctx loanKeys borKeys γOf) inTable ℓ τ =
            lookupPendingLoanInVal ctx inTable ℓ τ := by
          dsimp only [lookupPendingLoanInVal]; rw [hslot]
        have hat : pendingProjBorrowAtom (GF := GF) γt M (splitLoanMultiCtx ctx loanKeys borKeys γOf) ℓ τ R
            (lookupPendingLoanInVal (splitLoanMultiCtx ctx loanKeys borKeys γOf) inTable ℓ τ) hv_ret =
            pendingProjBorrowAtom γt M ctx ℓ τ R (lookupPendingLoanInVal ctx inTable ℓ τ) hv_ret := by
          dsimp only [pendingProjBorrowAtom]; simp only [hres, hlk]
        dsimp only
        have hih := absPendingProjOutputs_splitLoanMultiCtx_eq (γt := γt) (M := M)
          (ctx := ctx) (loanKeys := loanKeys) (borKeys := borKeys) (γOf := γOf)
          (inTable := inTable) (ps := ps) (hvs := hvs')
          fun p hp => hnot p (List.mem_cons_of_mem _ hp)
        change iprop(_ ∗ _) = iprop(_ ∗ _)
        rw [hat, hih]
  | .projLoans _ _ _ :: ps, hvs, hnot =>
    absPendingProjOutputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)
  | .projBorrows _ _ _ :: ps, hvs, hnot =>
    absPendingProjOutputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)
  | .pendingProjLoans _ _ _ :: ps, hvs, hnot =>
    absPendingProjOutputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_splitLoanMultiCtx_eq {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {loanKeys borKeys : List Loan} {γOf : Loan → GName} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isPendingProjBorrows = Bool.true → ∀ k ∈ loanKeys, p.containsLoan k = Bool.false) →
      absPendingProjShrOutputs (GF := GF) γt M (splitLoanMultiCtx ctx loanKeys borKeys γOf) ps =
        absPendingProjShrOutputs γt M ctx ps
  | [], _ => rfl
  | .pendingProjBorrows ℓ τ R :: ps, hnot => by
    have hℓ : ℓ ∉ loanKeys := fun hm => by
      have hf := hnot (.pendingProjBorrows ℓ τ R) (.head _) rfl ℓ hm
      simp [AbsProj.containsLoan] at hf
    have hat : pendingProjBorrowShrAtom (GF := GF) γt M (splitLoanMultiCtx ctx loanKeys borKeys γOf) ℓ τ R =
        pendingProjBorrowShrAtom γt M ctx ℓ τ R := by
      dsimp only [pendingProjBorrowShrAtom]; simp [splitLoanMultiCtx, hℓ]
    dsimp only [absPendingProjShrOutputs]
    rw [hat, absPendingProjShrOutputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)]
  | .projLoans _ _ _ :: ps, hnot =>
    absPendingProjShrOutputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)
  | .projBorrows _ _ _ :: ps, hnot =>
    absPendingProjShrOutputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)
  | .pendingProjLoans _ _ _ :: ps, hnot =>
    absPendingProjShrOutputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjInputs_splitLoanMultiCtx_eq {γt : LLBC.ThreadId}
    {ctx : NestedResCtx GF} {loanKeys borKeys : List Loan} {γOf : Loan → GName} :
    ∀ {ps : List AbsProj} {hvs : List DataVal},
      (∀ p ∈ ps, p.isPendingProjLoans = Bool.true → ∀ k ∈ borKeys, p.containsLoan k = Bool.false) →
      absPendingProjInputs (GF := GF) γt (splitLoanMultiCtx ctx loanKeys borKeys γOf) ps hvs =
        absPendingProjInputs γt ctx ps hvs
  | [], [], _ | [], _ :: _, _ => rfl
  | .pendingProjLoans ℓ τ R :: ps, hvs, hnot => by
    have hℓ : ℓ ∉ borKeys := fun hm => by
      have hf := hnot (.pendingProjLoans ℓ τ R) (.head _) rfl ℓ hm
      simp [AbsProj.containsLoan] at hf
    have hres : ∀ v_new shr_new,
        (splitLoanMultiCtx ctx loanKeys borKeys γOf).resBor ℓ v_new shr_new = ctx.resBor ℓ v_new shr_new :=
      fun v_new shr_new => by simp [splitLoanMultiCtx, hℓ]
    dsimp only [absPendingProjInputs]
    cases giveBackDataTy? R τ with
    | none =>
      have hat : pendingProjLoanShrAtom (GF := GF) γt (splitLoanMultiCtx ctx loanKeys borKeys γOf) ℓ τ R =
          pendingProjLoanShrAtom γt ctx ℓ τ R := by
        dsimp only [pendingProjLoanShrAtom]; simp only [hres]
      dsimp only
      rw [hat, absPendingProjInputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)]
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons hv hvs' =>
        have hat : pendingProjLoanAtom (GF := GF) γt (splitLoanMultiCtx ctx loanKeys borKeys γOf) ℓ τ R hv =
            pendingProjLoanAtom γt ctx ℓ τ R hv := by
          dsimp only [pendingProjLoanAtom]; simp only [hres]
        dsimp only
        have hih := absPendingProjInputs_splitLoanMultiCtx_eq (γt := γt)
          (ctx := ctx) (loanKeys := loanKeys) (borKeys := borKeys) (γOf := γOf)
          (ps := ps) (hvs := hvs') fun p hp => hnot p (List.mem_cons_of_mem _ hp)
        change iprop(_ ∗ _) = iprop(_ ∗ _)
        rw [hat, hih]
  | .projLoans _ _ _ :: ps, hvs, hnot =>
    absPendingProjInputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)
  | .projBorrows _ _ _ :: ps, hvs, hnot =>
    absPendingProjInputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)
  | .pendingProjBorrows _ _ _ :: ps, hvs, hnot =>
    absPendingProjInputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrInputs_splitLoanMultiCtx_eq {γt : LLBC.ThreadId}
    {ctx : NestedResCtx GF} {loanKeys borKeys : List Loan} {γOf : Loan → GName} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, p.isPendingProjLoans = Bool.true → ∀ k ∈ borKeys, p.containsLoan k = Bool.false) →
      absPendingProjShrInputs (GF := GF) γt (splitLoanMultiCtx ctx loanKeys borKeys γOf) ps =
        absPendingProjShrInputs γt ctx ps
  | [], _ => rfl
  | .pendingProjLoans ℓ τ R :: ps, hnot => by
    have hℓ : ℓ ∉ borKeys := fun hm => by
      have hf := hnot (.pendingProjLoans ℓ τ R) (.head _) rfl ℓ hm
      simp [AbsProj.containsLoan] at hf
    have hat : pendingProjLoanShrAtom (GF := GF) γt (splitLoanMultiCtx ctx loanKeys borKeys γOf) ℓ τ R =
        pendingProjLoanShrAtom γt ctx ℓ τ R := by
      dsimp only [pendingProjLoanShrAtom]; simp [splitLoanMultiCtx, hℓ]
    dsimp only [absPendingProjShrInputs]
    rw [hat, absPendingProjShrInputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)]
  | .projLoans _ _ _ :: ps, hnot =>
    absPendingProjShrInputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)
  | .projBorrows _ _ _ :: ps, hnot =>
    absPendingProjShrInputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)
  | .pendingProjBorrows _ _ _ :: ps, hnot =>
    absPendingProjShrInputs_splitLoanMultiCtx_eq (ps := ps) fun p hp => hnot p (List.mem_cons_of_mem _ hp)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absMutBorrowOutputsNested_splitLoanMultiCtx_eq {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ctx : NestedResCtx GF} {loanKeys borKeys : List Loan} {γOf : Loan → GName} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, isNestedMutSlot p.2 = Bool.true → p.1 ∉ borKeys) →
      absMutBorrowOutputsNested (GF := GF) γt L (splitLoanMultiCtx ctx loanKeys borKeys γOf) slots hvs =
        absMutBorrowOutputsNested γt L ctx slots hvs
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, hnot => by
    dsimp only [absMutBorrowOutputsNested]
    by_cases hn : isNestedMutSlot τ = Bool.true
    · have hℓ : ℓ ∉ borKeys := hnot (ℓ, τ) (.head _) hn
      have hres : ∀ v_new shr_new,
          (splitLoanMultiCtx ctx loanKeys borKeys γOf).resBor ℓ v_new shr_new = ctx.resBor ℓ v_new shr_new :=
        fun _ _ => by simp [splitLoanMultiCtx, hℓ]
      simp only [hn, ↓reduceIte, hres]
      have hih := absMutBorrowOutputsNested_splitLoanMultiCtx_eq (γt := γt) (L := L)
        (ctx := ctx) (loanKeys := loanKeys) (borKeys := borKeys) (γOf := γOf)
        (slots := rest) (hvs := hvs) fun p hp => hnot p (.tail _ hp)
      change iprop(_ ∗ _) = iprop(_ ∗ _)
      rw [hih]
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hn
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      have hih := absMutBorrowOutputsNested_splitLoanMultiCtx_eq (γt := γt) (L := L)
        (ctx := ctx) (loanKeys := loanKeys) (borKeys := borKeys) (γOf := γOf)
        (slots := rest) (hvs := hvs) fun p hp => hnot p (.tail _ hp)
      change iprop(_ ∗ _) = iprop(_ ∗ _)
      rw [hih]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraInsEval_splitLoanMultiCtx_eq {ctx : NestedResCtx GF} {loanKeys borKeys : List Loan}
    {γOf : Loan → GName} {consId : AbsId} {extraIn : List (AbsId × (List DataVal → IProp GF))}
    {inTable : List ((SlotKey × DataTy) × DataVal)} :
    extraInsEval (GF := GF) (splitLoanMultiCtx ctx loanKeys borKeys γOf) consId extraIn inTable =
      extraInsEval ctx consId extraIn inTable :=
  extraInsEval_congr_ctx consId fun _ _ => rfl

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraOutsEval_splitLoanMultiCtx_eq {ctx : NestedResCtx GF} {loanKeys borKeys : List Loan}
    {γOf : Loan → GName} {prodId : AbsId} {extraOuts : List (AbsId × (List DataVal → IProp GF))}
    {cvs : List DataVal} :
    extraOutsEval (GF := GF) (splitLoanMultiCtx ctx loanKeys borKeys γOf) prodId extraOuts cvs =
      extraOutsEval ctx prodId extraOuts cvs := by
  induction extraOuts with
  | nil => rfl
  | cons hd tl ih =>
    dsimp only [extraOutsEval, List.foldr_cons] at ih ⊢
    rw [show edgeSliceOf (splitLoanMultiCtx ctx loanKeys borKeys γOf) prodId hd.1 cvs =
        edgeSliceOf ctx prodId hd.1 cvs from rfl, ih]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrInputs_splitLoanMultiCtx_eq {ctx : NestedResCtx GF}
    {loanKeys borKeys : List Loan} {γOf : Loan → GName} {consId : AbsId} :
    ∀ {ws : List AbsId},
      absChildOutShrInputs (GF := GF) (splitLoanMultiCtx ctx loanKeys borKeys γOf) consId ws =
        absChildOutShrInputs ctx consId ws
  | [] => rfl
  | w :: ws => by
    dsimp only [absChildOutShrInputs]
    have h1 : (splitLoanMultiCtx ctx loanKeys borKeys γOf).remAbsShr w consId = ctx.remAbsShr w consId := rfl
    rw [h1, absChildOutShrInputs_splitLoanMultiCtx_eq]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutShrOutputs_splitLoanMultiCtx_eq {ctx : NestedResCtx GF}
    {loanKeys borKeys : List Loan} {γOf : Loan → GName} {prodId : AbsId} :
    ∀ {cs : List AbsId},
      absChildOutShrOutputs (GF := GF) (splitLoanMultiCtx ctx loanKeys borKeys γOf) prodId cs =
        absChildOutShrOutputs ctx prodId cs
  | [] => rfl
  | c :: cs => by
    dsimp only [absChildOutShrOutputs]
    have h1 : (splitLoanMultiCtx ctx loanKeys borKeys γOf).remAbsShr prodId c = ctx.remAbsShr prodId c := rfl
    rw [h1, absChildOutShrOutputs_splitLoanMultiCtx_eq]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutInputs_splitLoanMultiCtx_eq {ctx : NestedResCtx GF}
    {loanKeys borKeys : List Loan} {γOf : Loan → GName} {consId : AbsId} :
    ∀ {ws : List AbsId} {hvs : List DataVal},
      absChildOutInputs (GF := GF) (splitLoanMultiCtx ctx loanKeys borKeys γOf) consId ws hvs =
        absChildOutInputs ctx consId ws hvs
  | [], [] | [], _ :: _ => rfl
  | w :: ws, hvs => by
    dsimp only [absChildOutInputs]
    have he : (splitLoanMultiCtx ctx loanKeys borKeys γOf).edgeChildTys w consId = ctx.edgeChildTys w consId := rfl
    have hr : ∀ xs, (splitLoanMultiCtx ctx loanKeys borKeys γOf).remAbs w consId xs = ctx.remAbs w consId xs := fun _ => rfl
    rw [he]; split
    · rw [hr, absChildOutInputs_splitLoanMultiCtx_eq]
    · rfl

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absChildOutOutputs_splitLoanMultiCtx_eq {ctx : NestedResCtx GF}
    {loanKeys borKeys : List Loan} {γOf : Loan → GName} {prodId : AbsId} :
    ∀ {cs : List AbsId} {cvs : List DataVal},
      absChildOutOutputs (GF := GF) (splitLoanMultiCtx ctx loanKeys borKeys γOf) prodId cs cvs =
        absChildOutOutputs ctx prodId cs cvs
  | [], [] | [], _ :: _ => rfl
  | c :: cs, cvs => by
    dsimp only [absChildOutOutputs]
    have he : (splitLoanMultiCtx ctx loanKeys borKeys γOf).edgeChildTys prodId c = ctx.edgeChildTys prodId c := rfl
    have hr : ∀ xs, (splitLoanMultiCtx ctx loanKeys borKeys γOf).remAbs prodId c xs = ctx.remAbs prodId c xs := fun _ => rfl
    rw [he]; split
    · rw [hr, absChildOutOutputs_splitLoanMultiCtx_eq]
    · rfl

theorem OwnAbsEntryNested.splitLoanMultiCtx_transfer {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {loanKeys borKeys : List Loan} {γOf : Loan → GName}
    {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hnl : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.true → p.1 ∉ loanKeys)
    (hnb : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.true → p.1 ∉ borKeys)
    (hnpl : ∀ p ∈ A.projs, p.isPendingProjLoans = Bool.true → ∀ k ∈ borKeys, p.containsLoan k = Bool.false)
    (hnpb : ∀ p ∈ A.projs, p.isPendingProjBorrows = Bool.true → ∀ k ∈ loanKeys, p.containsLoan k = Bool.false) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ (splitLoanMultiCtx ctx loanKeys borKeys γOf) q_req f_out A
        extraOuts extraIn extraShrOuts extraShrIn := by
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  have h1 : (splitLoanMultiCtx ctx loanKeys borKeys γOf).edgeChildTys = ctx.edgeChildTys := rfl
  have h2 : (splitLoanMultiCtx ctx loanKeys borKeys γOf).consumers = ctx.consumers := rfl
  have h3 : (splitLoanMultiCtx ctx loanKeys borKeys γOf).childTys = ctx.childTys := rfl
  by_cases hs : A.isStatic = Bool.true
  · simp only [hs, ↓reduceIte]; exact .rfl
  have hns : A.isStatic = Bool.false := Bool.eq_false_iff.mpr hs
  simp only [hns, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    %hp, Hraw, Hpsh, Hpmh, Hres, %hbr, Hboth⟩
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []; · ipureintro; exact hp
  iframe Hraw Hpsh Hpmh Hres
  isplitl []; · ipureintro; exact hbr
  isplit
  · iintro %hpm %ls_in %hls Hbag Hraw_in Hpsh_in Hpsi Hpp_sh Hch_sh Hex_sh
    icases BI.and_elim_l $$ Hboth with Hsh
    ihave Hres_m := Hsh $$ %hpm %ls_in %hls Hbag Hraw_in Hpsh_in Hpsi [Hpp_sh] [Hch_sh] Hex_sh
    · irevert Hpp_sh; rw [absPendingProjShrInputs_splitLoanMultiCtx_eq hnpl]; iintro H; iexact H
    · irevert Hch_sh; rw [absChildOutShrInputs_splitLoanMultiCtx_eq]; iintro H; iexact H
    imod Hres_m with ⟨%ls_out, %hls_out, Hbag_out, Hps_out, Hpp_out, Hch_so, HexShr_out⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    iframe Hbag_out Hps_out HexShr_out
    isplitl [Hpp_out]
    · rw [absPendingProjShrOutputs_splitLoanMultiCtx_eq hnpb]; iexact Hpp_out
    · rw [h2, absChildOutShrOutputs_splitLoanMultiCtx_eq]; iexact Hch_so
  · iintro %allIns %nestedIns %Φ_p %Ψ %ls_in %hp_in Hwp Hinputs Hpmut Hpp_in Hch_in Hch_sh
      Hpm Hres_in Hex_in Hex_sh Hbag Hraw_in Hpsh Hpsi
    icases BI.and_elim_r $$ Hboth with Hfn
    ihave Hres_m := Hfn $$ %allIns %nestedIns %Φ_p %Ψ %ls_in %(by rw [← h1]; exact hp_in) Hwp Hinputs Hpmut
      [Hpp_in] [Hch_in] [Hch_sh] Hpm Hres_in [Hex_in] Hex_sh Hbag Hraw_in Hpsh Hpsi
    · irevert Hpp_in; rw [absPendingProjInputs_splitLoanMultiCtx_eq hnpl]; iintro H; iexact H
    · irevert Hch_in; rw [absChildOutInputs_splitLoanMultiCtx_eq]; iintro H; iexact H
    · irevert Hch_sh; rw [absChildOutShrInputs_splitLoanMultiCtx_eq]; iintro H; iexact H
    · irevert Hex_in; rw [h1, extraInsEval_splitLoanMultiCtx_eq]; iintro H; iexact H
    imod Hres_m with ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, Hres_out, Hrem, Hch_so, Hbag_out, Hpso, HexOut, HexShr_out⟩
    imodintro; iexists allOuts, ls_out
    isplitl []; · ipureintro; rw [h3]; exact hout
    iframe HΨ Hpout Hbag_out Hpso HexShr_out
    isplitl [Hbm]
    · rw [absMutBorrowOutputsNested_splitLoanMultiCtx_eq hnb]; iexact Hbm
    isplitl [Hpend_out]
    · irevert Hpend_out; rw [← h1, absPendingProjOutputs_splitLoanMultiCtx_eq hnpb]; iintro H; iexact H
    isplitl [Hres_out]
    · rw [absNestedLoanResiduals_splitLoanMultiCtx_eq hnl]; iexact Hres_out
    isplitl [Hrem]
    · rw [h2, absChildOutOutputs_splitLoanMultiCtx_eq]; iexact Hrem
    isplitl [Hch_so]
    · rw [h2, absChildOutShrOutputs_splitLoanMultiCtx_eq]; iexact Hch_so
    · rw [extraOutsEval_splitLoanMultiCtx_eq]; iexact HexOut

theorem OwnAbsListNested.splitLoanMultiCtx_transfer {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {loanKeys borKeys : List Loan} {γOf : Loan → GName}
    {fracsReq fracsOut : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    {abs : List RegionAbs}
    (hnl : ∀ A ∈ abs, ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.true → p.1 ∉ loanKeys)
    (hnb : ∀ A ∈ abs, ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.true → p.1 ∉ borKeys)
    (hnpl : ∀ A ∈ abs, ∀ p ∈ A.projs, p.isPendingProjLoans = Bool.true → ∀ k ∈ borKeys, p.containsLoan k = Bool.false)
    (hnpb : ∀ A ∈ abs, ∀ p ∈ A.projs, p.isPendingProjBorrows = Bool.true → ∀ k ∈ loanKeys, p.containsLoan k = Bool.false) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut abs
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ (splitLoanMultiCtx ctx loanKeys borKeys γOf)
        fracsReq fracsOut abs extraOutsOf extraInOf extraShrOutsOf extraShrInOf :=
  BI.BigSepL.bigSepL_mono (l := abs) fun {_ B} hlk =>
    have hm : B ∈ abs := List.mem_of_getElem? hlk
    OwnAbsEntryNested.splitLoanMultiCtx_transfer (hnl B hm) (hnb B hm) (hnpl B hm) (hnpb B hm)

/-! ## Section 3: Outer Abstraction Update (`splitPendingOuterMulti`) -/

private theorem list_split_getElem {α : Type _} :
    ∀ {xs : List α} {idx : Nat} {x : α}, xs[idx]? = some x →
      xs = xs.take idx ++ [x] ++ xs.drop (idx + 1)
  | [], _, _, h => by cases h
  | y :: _, 0, _, h => by simp at h; subst h; rfl
  | y :: ys, idx + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa using congrArg (y :: ·) (list_split_getElem h)

private theorem list_set_split_getElem {α : Type _} :
    ∀ {xs : List α} {idx : Nat} {x y : α}, xs[idx]? = some x →
      xs.set idx y = xs.take idx ++ [y] ++ xs.drop (idx + 1)
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, _, h => by simp at h; rfl
  | z :: zs, idx + 1, _, y, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa using congrArg (z :: ·) (list_set_split_getElem h)

private theorem loansMutData_eq_map' (A : RegionAbs) :
    A.loansMutData = (regionAbsLoanMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction A.vals with
  | nil => rfl
  | cons v _ ih =>
    simp only [List.flatMap_cons, List.map_append, ih]; congr 1
    induction v <;> simp_all [Val.activeLoansMutData, activeLoanMutTys, List.map_append]

private theorem borrowsMutData_eq_map' (A : RegionAbs) :
    A.borrowsMutData = (regionAbsBorrowMutTys A).map (fun p => (p.1, eraseTyData p.2)) := by
  dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  induction A.vals with
  | nil => rfl
  | cons v _ ih =>
    simp only [List.flatMap_cons, List.map_append, ih]; congr 1
    induction v <;> simp_all [Val.activeBorrowsMutData, activeBorrowMutTys, List.map_append]

private theorem nestedAbsBorrowMutPayloadOK_no_loanMut_local :
    ∀ {v : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty},
      nestedAbsBorrowMutPayloadOK v = Bool.true → v.lookup vh ≠ some (.loanMut ℓ τ) := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro vh ℓ τ hok h
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · cases hok <;> simp [Val.lookup] at h
    · cases hok; all_goals (cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at h <;> cases h)
  | left w _ ih | right w _ ih | loanShr _ w ih =>
    intro vh ℓ τ hok h
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at h
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at h <;> try contradiction
      exact ih hok h
  | pair v₀ v₁ ih₀ ih₁ =>
    intro vh ℓ τ hok h
    simp only [nestedAbsBorrowMutPayloadOK, Bool.and_eq_true] at hok
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at h
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at h <;> try contradiction
      · exact ih₀ hok.1 h
      · exact ih₁ hok.2 h

private theorem activeBorrowMutTys_update_loanMut {v v' w : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hok : nestedAbsValNoNestedRef v = Bool.true)
    (hvl : v.lookup vh = some (.loanMut ℓ τ)) (hvu : v.update vh w = some v')
    (hbm : activeBorrowMutTys w = []) :
    activeBorrowMutTys v' = activeBorrowMutTys v := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | loanMut _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; simp [activeBorrowMutTys, hbm]
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | borrowMut _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      exact absurd hvl (nestedAbsBorrowMutPayloadOK_no_loanMut_local hok)
  | left w₀ _ ih | right w₀ _ ih | loanShr _ w₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; simpa [activeBorrowMutTys] using ih hok hvl ha
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · simp only [nestedAbsValNoNestedRef, Bool.and_eq_true] at hok
      cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : v₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; simp [activeBorrowMutTys, ih₀ hok.1 hvl ha]
      · cases hb : v₁.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; simp [activeBorrowMutTys, ih₁ hok.2 hvl hb]

private theorem val_containsTopBorrowShrRes_update_self_eq {u u₀ w u' : Val} {vh : ValHole}
    (hvl : u.lookup vh = some u₀) (hvu : u.update vh w = some u')
    (hu₀ : ∀ ℓ', u₀.containsTopBorrowShrRes ℓ' = Bool.false)
    (hw : ∀ ℓ', w.containsTopBorrowShrRes ℓ' = Bool.false) :
    ∀ ℓ', u'.containsTopBorrowShrRes ℓ' = u.containsTopBorrowShrRes ℓ' := by
  induction u generalizing vh u' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ'; simp [Val.containsTopBorrowShrRes, ih hvl ha ℓ']
  | loanShr _ a _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ'; rfl
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; intro ℓ'; rw [hw ℓ', hu₀ ℓ']
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : a.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; intro ℓ'; simp [Val.containsTopBorrowShrRes, iha hvl ha ℓ']
      · cases hb : b.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; intro ℓ'; simp [Val.containsTopBorrowShrRes, ihb hvl hb ℓ']

private theorem absMutLoanInputsNested_split_mid {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      L₁.length = hvs₁.length →
      absMutLoanInputsNested (GF := GF) γt L (L₁ ++ L₂) (hvs₁ ++ hvs₂) nestedIns ⊢
        ∃ nested₁ nested₂, ⌜nestedIns = nested₁ ++ nested₂ ∧
            nested₁.length = (L₁.filter (fun p => isNestedMutSlot p.2)).length⌝ ∗
          absMutLoanInputsNested γt L L₁ hvs₁ nested₁ ∗
          absMutLoanInputsNested γt L L₂ hvs₂ nested₂
  | [], _, [], _, nestedIns, _ => by
    dsimp only [List.nil_append, absMutLoanInputsNested]
    iintro H; iexists [], nestedIns
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl []; · dsimp only [absMutLoanInputsNested]; exact .rfl
    · iexact H
  | [], _, _ :: _, _, _, h => by cases h
  | _ :: _, _, [], _, _, h => by cases h
  | (ℓ₁, τ₁) :: L₁, L₂, hv₁ :: hvs₁, hvs₂, nestedIns, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    dsimp only [List.cons_append, absMutLoanInputsNested]
    by_cases hnest : isNestedMutSlot τ₁ = Bool.true
    · simp only [hnest, ↓reduceIte]
      cases nestedIns with
      | nil => exact BI.false_elim
      | cons nr nestedRest =>
        rcases nr with ⟨v_gb, shr_gb⟩
        iintro ⟨Hhead, Hrest⟩
        icases absMutLoanInputsNested_split_mid (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hlen $$ Hrest with
          ⟨%n₁, %n₂, ⟨%hn_eq, %hn_len⟩, H₁, H₂⟩
        iexists ((v_gb, shr_gb) :: n₁), n₂
        isplitl []; · ipureintro; exact ⟨congrArg ((v_gb, shr_gb) :: ·) hn_eq, by simp [hnest, hn_len]⟩
        isplitl [Hhead H₁]
        · isplitl [Hhead]
          · iexact Hhead
          · iexact H₁
        · iexact H₂
    · have hnf : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hnest
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhead, Hrest⟩
      icases absMutLoanInputsNested_split_mid (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hlen $$ Hrest with
        ⟨%n₁, %n₂, ⟨%hn_eq, %hn_len⟩, H₁, H₂⟩
      iexists n₁, n₂
      isplitl []; · ipureintro; exact ⟨hn_eq, by simp [hnf, hn_len]⟩
      isplitl [Hhead H₁]
      · isplitl [Hhead]
        · iexact Hhead
        · iexact H₁
      · iexact H₂

private theorem absMutLoanInputsNested_insert_nested {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {ℓ : Loan} {τ : Ty} {v_gb : LLBC.Val} {shr_gb : ShrList} {hv_v : DataVal}
    (hnest : isNestedMutSlot τ = Bool.true) :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List DataVal} {n₁ n₂ : List (LLBC.Val × ShrList)},
      (absMutLoanInputsNested (GF := GF) γt L L₁ hvs₁ n₁ ∗
       ((L ℓ ↦mut[γt] v_gb) ∗ symRawShrTokBag γt shr_gb ∗
         ⌜SymTyMatchesOwn τ v_gb hv_v ∧ SymShrTokMatch shr_gb (symShrLeaves τ v_gb hv_v)⌝) ∗
       absMutLoanInputsNested γt L L₂ hvs₂ n₂) ⊢
        absMutLoanInputsNested γt L (L₁ ++ [(ℓ, τ)] ++ L₂) (hvs₁ ++ [hv_v] ++ hvs₂) (n₁ ++ [(v_gb, shr_gb)] ++ n₂)
  | [], _, [], _, [], _ => by
    simp only [List.nil_append, List.singleton_append, absMutLoanInputsNested, hnest, ↓reduceIte]
    iintro ⟨_, Hmid, H₂⟩
    isplitl [Hmid]
    · iexact Hmid
    · iexact H₂
  | [], _, [], _, _ :: _, _ | [], _, _ :: _, _, _, _ | _ :: _, _, [], _, _, _ => by
    dsimp only [absMutLoanInputsNested]; iintro ⟨Hfalse, _⟩; iexfalso; iexact Hfalse
  | (ℓ₁, τ₁) :: L₁, L₂, hv₁ :: hvs₁, hvs₂, n₁, n₂ => by
    dsimp only [List.cons_append, List.append_assoc, absMutLoanInputsNested]
    by_cases hn₁ : isNestedMutSlot τ₁ = Bool.true
    · simp only [hn₁, ↓reduceIte]
      cases n₁ with
      | nil => iintro ⟨Hfalse, _⟩; iexfalso; iexact Hfalse
      | cons nr n₁' =>
        rcases nr with ⟨v_1, shr_1⟩
        dsimp only [List.cons_append]
        iintro ⟨⟨Hhead, H₁⟩, Hmid, H₂⟩
        isplitl [Hhead]; · iexact Hhead
        iapply (absMutLoanInputsNested_insert_nested (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hnest)
        iframe H₁ Hmid H₂
    · have hnf₁ : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hn₁
      simp only [hnf₁, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨⟨Hhead, H₁⟩, Hmid, H₂⟩
      isplitl [Hhead]; · iexact Hhead
      iapply (absMutLoanInputsNested_insert_nested (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hnest)
      iframe H₁ Hmid H₂

private theorem absNestedLoanResiduals_split_nested {ctx : NestedResCtx GF}
    {ℓ : Loan} {τ : Ty} {v_gb : LLBC.Val} {shr_gb : ShrList} {hv_v : DataVal}
    (hnest : isNestedMutSlot τ = Bool.true) :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List DataVal} {n₁ n₂ : List (LLBC.Val × ShrList)},
      L₁.length = hvs₁.length →
      n₁.length = (L₁.filter (fun p => isNestedMutSlot p.2)).length →
      absNestedLoanResiduals ctx (L₁ ++ [(ℓ, τ)] ++ L₂) (hvs₁ ++ [hv_v] ++ hvs₂) (n₁ ++ [(v_gb, shr_gb)] ++ n₂) ⊢
        absNestedLoanResiduals ctx L₁ hvs₁ n₁ ∗
        ctx.resLoan ℓ v_gb shr_gb hv_v ∗
        absNestedLoanResiduals ctx L₂ hvs₂ n₂
  | [], _, [], _, [], _, _, _ => by
    simp only [List.nil_append, List.singleton_append, absNestedLoanResiduals, hnest, ↓reduceIte]
    exact (BI.emp_sep (PROP := IProp GF)).mpr
  | [], _, [], _, _ :: _, _, _, hnl => by simp at hnl
  | [], _, _ :: _, _, _, _, hl, _ | _ :: _, _, [], _, _, _, hl, _ => by cases hl
  | (ℓ₁, τ₁) :: L₁, L₂, hv₁ :: hvs₁, hvs₂, n₁, n₂, hl, hnl => by
    simp only [List.length_cons, Nat.succ.injEq] at hl
    simp only [List.cons_append]
    dsimp only [absNestedLoanResiduals]
    by_cases hn₁ : isNestedMutSlot τ₁ = Bool.true
    · simp only [hn₁, ↓reduceIte]
      cases n₁ with
      | nil => simp [hn₁] at hnl
      | cons nr n₁' =>
        rcases nr with ⟨v_1, shr_1⟩
        simp only [List.filter_cons, hn₁, ↓reduceIte, List.length_cons, Nat.succ.injEq] at hnl
        simp only [List.cons_append]
        iintro ⟨Hhead, Hrest⟩
        icases absNestedLoanResiduals_split_nested hnest hl hnl $$ Hrest with ⟨H₁, Hmid, H₂⟩
        isplitl [Hhead H₁]
        · isplitl [Hhead]
          · iexact Hhead
          · iexact H₁
        · iframe Hmid H₂
    · have hnf₁ : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hn₁
      simp only [hnf₁, Bool.false_eq_true, ↓reduceIte]
      simp only [List.filter_cons, hnf₁, Bool.false_eq_true, ↓reduceIte] at hnl
      exact absNestedLoanResiduals_split_nested hnest hl hnl

private theorem absNestedLoanResiduals_append_eq {ctx : NestedResCtx GF} :
    ∀ {s₀ s₁ : List (Loan × Ty)} {h₀ h₁ : List DataVal} {n₀ n₁ : List (LLBC.Val × ShrList)},
      s₀.length = h₀.length →
      n₀.length = (s₀.filter (fun p => isNestedMutSlot p.2)).length →
      absNestedLoanResiduals (GF := GF) ctx (s₀ ++ s₁) (h₀ ++ h₁) (n₀ ++ n₁) ⊣⊢
        iprop(absNestedLoanResiduals ctx s₀ h₀ n₀ ∗ absNestedLoanResiduals ctx s₁ h₁ n₁)
  | [], _, [], _, [], _, _, _ => by
    simp only [List.nil_append, absNestedLoanResiduals]; exact BI.emp_sep.symm
  | [], _, [], _, _ :: _, _, _, hn => by simp at hn
  | [], _, _ :: _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, _, [], _, _, _, hlen, _ => by simp at hlen
  | (ℓ, τ) :: s₀, s₁, hv :: h₀, h₁, n₀, n₁, hlen, hn => by
    have hlen' : s₀.length = h₀.length := Nat.succ.inj hlen
    by_cases hnest : isNestedMutSlot τ = Bool.true
    · cases n₀ with
      | nil => simp [hnest] at hn
      | cons _ n₀' =>
        simp only [List.filter_cons, hnest, ↓reduceIte, List.length_cons, Nat.succ.injEq] at hn
        dsimp only [List.cons_append, absNestedLoanResiduals]
        simp only [hnest, ↓reduceIte]
        exact (BI.sep_congr_right (absNestedLoanResiduals_append_eq (s₀ := s₀) (s₁ := s₁)
          (h₀ := h₀) (h₁ := h₁) (n₀ := n₀') (n₁ := n₁) hlen' hn)).trans BI.sep_assoc.symm
    · have hnf : isNestedMutSlot τ = Bool.false := Bool.eq_false_iff.mpr hnest
      dsimp only [List.cons_append, absNestedLoanResiduals]
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      simp only [List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte] at hn
      exact absNestedLoanResiduals_append_eq hlen' hn

private theorem loanSlotLookupMatch_of_map_eq {remTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ls : List (Loan × Ty)} {hvs : List DataVal},
      (ls.map (fun p => (.loan p.1, eraseTyData p.2))).map (lookupSlotDataVal remTable) = hvs →
      LoanSlotLookupMatch remTable ls hvs
  | [], [], _ => trivial
  | _ :: ls, _ :: hvs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨h.1, loanSlotLookupMatch_of_map_eq h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem absPendingProjOutputs_congr_childOut {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {A₀ A₁ : RegionAbs} {vals₀ vals₁ : List DataVal}
    (hloanChild : ∀ ℓ₁ k, ctx.loanChildSlot? ℓ₁ = some k → ∃ pid cid i, k = .childOut pid cid i)
    (hnd₀ : (A₀.allInSlotData ctx.edgeChildTys).Nodup)
    (hnd₁ : (A₁.allInSlotData ctx.edgeChildTys).Nodup)
    (hlen₀ : vals₀.length = (A₀.allInSlotData ctx.edgeChildTys).length)
    (hlen₁ : vals₁.length = (A₁.allInSlotData ctx.edgeChildTys).length)
    (hwaits : A₁.waitsOn = A₀.waitsOn) (hid : A₁.absId = A₀.absId)
    (hchild_vals : vals₁.drop (A₁.numInSlots + A₁.pendingProjLoansData.length) =
        vals₀.drop (A₀.numInSlots + A₀.pendingProjLoansData.length))
    {ps : List AbsProj} {hvs : List DataVal} :
    absPendingProjOutputs (GF := GF) γt M ctx
        (appliedTable ++ (A₀.allInSlotData ctx.edgeChildTys).zip vals₀) ps hvs =
      absPendingProjOutputs γt M ctx
        (appliedTable ++ (A₁.allInSlotData ctx.edgeChildTys).zip vals₁) ps hvs := by
  refine absPendingProjOutputs_congr_inTable fun _ τ_p _ k _ hk => ?_
  obtain ⟨pid, cid, j, rfl⟩ := hloanChild _ _ hk
  have hdrop_eq : ∀ {A : RegionAbs} {vals : List DataVal},
      (A.allInSlotData ctx.edgeChildTys).Nodup → vals.length = (A.allInSlotData ctx.edgeChildTys).length →
      lookupSlotDataVal (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip vals) (.childOut pid cid j, eraseTyData τ_p) =
      lookupSlotDataVal (appliedTable ++ (A.childOutSlotData ctx.edgeChildTys).zip
        (vals.drop (A.numInSlots + A.pendingProjLoansData.length))) (.childOut pid cid j, eraseTyData τ_p) := by
    intro A vals _ hvlen
    dsimp only [lookupSlotDataVal]
    cases hfs : appliedTable.findSome? (fun x => if (x.1 == (SlotKey.childOut pid cid j, eraseTyData τ_p)) = true then some x.2 else none) with
    | some _ => rw [List.findSome?_append, List.findSome?_append, hfs]; rfl
    | none =>
      rw [List.findSome?_append, List.findSome?_append, hfs]
      have hlen_prefix : (A.inSlotData ++ A.pendingProjLoansData).length = A.numInSlots + A.pendingProjLoansData.length := by
        rw [List.length_append, RegionAbs.inSlotData_length]
        dsimp only [RegionAbs.projLoansData]
        rw [show A.numLoansMutI = A.numLoansMut from rfl, ← RegionAbs.numInSlots_eq A]
      have hlen_tk : (vals.take (A.numInSlots + A.pendingProjLoansData.length)).length =
          (A.inSlotData ++ A.pendingProjLoansData).length := by
        rw [List.length_take, hvlen, RegionAbs.allInSlotData, List.length_append, hlen_prefix]; omega
      have hzip : (A.allInSlotData ctx.edgeChildTys).zip vals =
          ((A.inSlotData ++ A.pendingProjLoansData).zip (vals.take (A.numInSlots + A.pendingProjLoansData.length))) ++
          ((A.childOutSlotData ctx.edgeChildTys).zip (vals.drop (A.numInSlots + A.pendingProjLoansData.length))) := by
        dsimp only [RegionAbs.allInSlotData]
        conv => lhs; rw [← List.take_append_drop (A.numInSlots + A.pendingProjLoansData.length) vals]
        exact List.zip_append hlen_tk.symm
      rw [hzip, List.findSome?_append]
      have hnone : (((A.inSlotData ++ A.pendingProjLoansData).zip (vals.take (A.numInSlots + A.pendingProjLoansData.length))).findSome?
          (fun x => if (x.1 == (SlotKey.childOut pid cid j, eraseTyData τ_p)) = true then some x.2 else none)) = none := by
        rw [List.findSome?_eq_none_iff]
        intro x hx; have hx1 := (List.of_mem_zip hx).1
        have hne : x.1.1 ≠ SlotKey.childOut pid cid j := by
          rcases List.mem_append.mp hx1 with h1 | h1
          · rcases mem_inSlotData_slotKey h1 with ⟨_, hEq⟩ | ⟨_, _, hEq⟩ <;> rw [hEq] <;> intro h <;> cases h
          · obtain ⟨_, _, hEq⟩ := mem_pendingProjLoansData_slotKey h1; rw [hEq]; intro h; cases h
        have hne_p : x.1 ≠ (SlotKey.childOut pid cid j, eraseTyData τ_p) := fun he => hne (congrArg Prod.fst he)
        simp [beq_false_of_ne hne_p]
      rw [hnone]; rfl
  rw [hdrop_eq hnd₀ hlen₀, hdrop_eq hnd₁ hlen₁, hchild_vals]
  simp [RegionAbs.childOutSlotData, hwaits, hid]

private theorem extraInsEval_congr_childOut {ctx : NestedResCtx GF}
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {A₀ A₁ : RegionAbs} {vals₀ vals₁ : List DataVal}
    {consId : AbsId} {extraIn : List (AbsId × (List DataVal → IProp GF))}
    (_hnd₀ : (A₀.allInSlotData ctx.edgeChildTys).Nodup)
    (_hnd₁ : (A₁.allInSlotData ctx.edgeChildTys).Nodup)
    (hlen₀ : vals₀.length = (A₀.allInSlotData ctx.edgeChildTys).length)
    (hlen₁ : vals₁.length = (A₁.allInSlotData ctx.edgeChildTys).length)
    (hwaits : A₁.waitsOn = A₀.waitsOn) (hid : A₁.absId = A₀.absId)
    (hchild_vals : vals₁.drop (A₁.numInSlots + A₁.pendingProjLoansData.length) =
        vals₀.drop (A₀.numInSlots + A₀.pendingProjLoansData.length)) :
    extraInsEval (GF := GF) ctx consId extraIn (appliedTable ++ (A₀.allInSlotData ctx.edgeChildTys).zip vals₀) =
      extraInsEval ctx consId extraIn (appliedTable ++ (A₁.allInSlotData ctx.edgeChildTys).zip vals₁) := by
  refine extraInsEval_congr_table ctx consId fun p _ => ?_
  dsimp only [extractChildVals]; apply List.map_congr_left; intro k hk
  obtain ⟨j, dty, rfl⟩ : ∃ j dty, k = (.childOut p.1 consId j, dty) := by
    obtain ⟨i, _, hi⟩ := List.mem_mapIdx.mp hk; exact ⟨i, _, hi.symm⟩
  dsimp only [lookupSlotDataVal]
  have hdrop_eq : ∀ {A : RegionAbs} {vals : List DataVal},
      vals.length = (A.allInSlotData ctx.edgeChildTys).length →
      (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip vals).findSome?
          (fun x => if (x.1 == (SlotKey.childOut p.1 consId j, dty)) = true then some x.2 else none) =
      (appliedTable ++ (A.childOutSlotData ctx.edgeChildTys).zip
          (vals.drop (A.numInSlots + A.pendingProjLoansData.length))).findSome?
          (fun x => if (x.1 == (SlotKey.childOut p.1 consId j, dty)) = true then some x.2 else none) := by
    intro A vals hvlen
    cases hfs : appliedTable.findSome? (fun x => if (x.1 == (SlotKey.childOut p.1 consId j, dty)) = true then some x.2 else none) with
    | some _ => rw [List.findSome?_append, List.findSome?_append, hfs]; rfl
    | none =>
      rw [List.findSome?_append, List.findSome?_append, hfs]
      have hlen_prefix : (A.inSlotData ++ A.pendingProjLoansData).length = A.numInSlots + A.pendingProjLoansData.length := by
        rw [List.length_append, RegionAbs.inSlotData_length]
        dsimp only [RegionAbs.projLoansData]
        rw [show A.numLoansMutI = A.numLoansMut from rfl, ← RegionAbs.numInSlots_eq A]
      have hlen_tk : (vals.take (A.numInSlots + A.pendingProjLoansData.length)).length =
          (A.inSlotData ++ A.pendingProjLoansData).length := by
        rw [List.length_take, hvlen, RegionAbs.allInSlotData, List.length_append, hlen_prefix]; omega
      have hzip : (A.allInSlotData ctx.edgeChildTys).zip vals =
          ((A.inSlotData ++ A.pendingProjLoansData).zip (vals.take (A.numInSlots + A.pendingProjLoansData.length))) ++
          ((A.childOutSlotData ctx.edgeChildTys).zip (vals.drop (A.numInSlots + A.pendingProjLoansData.length))) := by
        dsimp only [RegionAbs.allInSlotData]
        conv => lhs; rw [← List.take_append_drop (A.numInSlots + A.pendingProjLoansData.length) vals]
        exact List.zip_append hlen_tk.symm
      rw [hzip, List.findSome?_append]
      have hnone : (((A.inSlotData ++ A.pendingProjLoansData).zip (vals.take (A.numInSlots + A.pendingProjLoansData.length))).findSome?
          (fun x => if (x.1 == (SlotKey.childOut p.1 consId j, dty)) = true then some x.2 else none)) = none := by
        rw [List.findSome?_eq_none_iff]
        intro x hx; have hx1 := (List.of_mem_zip hx).1
        have hne : x.1.1 ≠ SlotKey.childOut p.1 consId j := by
          rcases List.mem_append.mp hx1 with h1 | h1
          · rcases mem_inSlotData_slotKey h1 with ⟨_, hEq⟩ | ⟨_, _, hEq⟩ <;> rw [hEq] <;> intro h <;> cases h
          · obtain ⟨_, _, hEq⟩ := mem_pendingProjLoansData_slotKey h1; rw [hEq]; intro h; cases h
        have hne_p : x.1 ≠ (SlotKey.childOut p.1 consId j, dty) := fun he => hne (congrArg Prod.fst he)
        simp [beq_false_of_ne hne_p]
      rw [hnone]; rfl
  rw [hdrop_eq hlen₀, hdrop_eq hlen₁, hchild_vals]
  simp [RegionAbs.childOutSlotData, hwaits, hid]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanIdsDag_length_eq_filter_nested {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty},
      SplitPendingArgOKDag R v τ = Bool.true →
      (outerNestedLoanIdsDag R v τ).length =
        ((activeLoanMutTys (splitPendingByTyDag R v τ).1).filter (fun p => isNestedMutSlot p.2)).length := by
  intro v; induction v with
  | lit l => intro τ h; cases l <;> cases τ <;> simp [SplitPendingArgOKDag] at h <;> simp [outerNestedLoanIdsDag, splitPendingByTyDag, activeLoanMutTys]
  | rawPtr _ _ _ => intro τ h; cases τ <;> simp [SplitPendingArgOKDag] at h; simp [outerNestedLoanIdsDag, splitPendingByTyDag, activeLoanMutTys]
  | sym _ _ => intro τ _; simp [outerNestedLoanIdsDag, splitPendingByTyDag, activeLoanMutTys]
  | symB _ _ => intro τ _; dsimp only [splitPendingByTyDag, outerNestedLoanIdsDag]; split <;> simp [activeLoanMutTys]
  | borrowShr _ _ =>
    intro τ h; cases τ with
    | ref _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at h
      simp only [outerNestedLoanIdsDag, splitPendingByTyDag, h.1.1.1.1, ↓reduceIte, activeLoanMutTys, List.filter_nil]
      rfl
    | _ => simp [SplitPendingArgOKDag] at h
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    intro τ h; cases τ <;> simp [SplitPendingArgOKDag] at h
  | loanMut ℓ_r τ_r =>
    intro τ hsplit
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, hb⟩
    have hfst : (splitPendingByTyDag R (.loanMut ℓ_r τ_r) τ_r).1 = .loanMut ℓ_r τ_r := by
      cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
      split <;> rfl
    rw [hfst]
    rcases loanSplitTyOKDag_of_bool hb with hb0 | ⟨ρ', τ', rfl, hmemR, hb_true, hnest_ok, _⟩
    · have hnf : isNestedMutSlot τ_r = Bool.false := by simp [isNestedMutSlot, hb0]
      have hni : outerNestedLoanIdsDag R (.loanMut ℓ_r τ_r) τ_r = [] := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanIdsDag]
      simp [hnf, hni, activeLoanMutTys]
    · have hnest : isNestedMutSlot (.refMut ρ' τ') = Bool.true := by
        simp only [isNestedMutSlot]; rw [hb_true, hnest_ok]
      have hmemR_in : ρ' ∈ R := List.contains_iff_mem.mp hmemR
      have hreg : (Ty.refMut ρ' τ').containsAnyRegion R = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ', hmemR_in, by simp [Ty.containsRegion]⟩
      simp [outerNestedLoanIdsDag, hmemR_in, hreg, activeLoanMutTys, hnest]
  | borrowMut _ w ih =>
    intro τ hsplit; cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [outerNestedLoanIdsDag, splitPendingByTyDag, hsplit.1.1.1, ↓reduceIte]
      exact ih hsplit.2
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | left w _ ih | right w _ ih =>
    intro τ hsplit; cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simpa [outerNestedLoanIdsDag, splitPendingByTyDag, activeLoanMutTys] using ih hsplit.2
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ hsplit; cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [outerNestedLoanIdsDag, splitPendingByTyDag, activeLoanMutTys,
        List.filter_append, List.length_append]
      rw [ih₀ hsplit.1, ih₁ hsplit.2]
    | _ => simp [SplitPendingArgOKDag] at hsplit

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem splitPendingOuter_alloc_pair_combine_dag
    {ctx : NestedResCtx GF} {loanKeys borKeys : List Loan} {γOf : Loan → GName}
    {s₀ s₁ : List (Loan × Ty)} {ids₀ ids₁ : List Loan}
    {vs₀ vs₁ : List (Loan × Ty × LLBC.Val)} {hvs : List DataVal}
    (hlen₀ : (hvs.take s₀.length).length = s₀.length)
    (hnl0 : (vs₀.map (fun q => (q.2.2, ([] : ShrList)))).length =
      (s₀.filter (fun p => isNestedMutSlot p.2)).length)
    (h0 : ([∗list] ℓ₁ ∈ ids₀,
        Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)) ==∗
      absNestedLoanResiduals (splitLoanMultiCtx ctx loanKeys borKeys γOf) s₀ (hvs.take s₀.length)
        (vs₀.map (fun q => (q.2.2, ([] : ShrList)))) ∗
      [∗list] q ∈ vs₀, splitLoanGhostElem (γOf q.1) q.2.2)
    (h1 : ([∗list] ℓ₁ ∈ ids₁,
        Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)) ==∗
      absNestedLoanResiduals (splitLoanMultiCtx ctx loanKeys borKeys γOf) s₁ (hvs.drop s₀.length)
        (vs₁.map (fun q => (q.2.2, ([] : ShrList)))) ∗
      [∗list] q ∈ vs₁, splitLoanGhostElem (γOf q.1) q.2.2) :
    ([∗list] ℓ₁ ∈ ids₀ ++ ids₁,
        Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)) ==∗
      absNestedLoanResiduals (splitLoanMultiCtx ctx loanKeys borKeys γOf) (s₀ ++ s₁) hvs
        ((vs₀ ++ vs₁).map (fun q => (q.2.2, ([] : ShrList)))) ∗
      [∗list] q ∈ vs₀ ++ vs₁, splitLoanGhostElem (γOf q.1) q.2.2 := by
  rw [List.map_append]
  have hgoal_eq := absNestedLoanResiduals_append_eq (ctx := splitLoanMultiCtx ctx loanKeys borKeys γOf)
    (s₀ := s₀) (s₁ := s₁) (h₀ := hvs.take s₀.length) (h₁ := hvs.drop s₀.length)
    (n₀ := vs₀.map (fun q => (q.2.2, ([] : ShrList))))
    (n₁ := vs₁.map (fun q => (q.2.2, ([] : ShrList))))
    hlen₀.symm hnl0
  rw [List.take_append_drop s₀.length hvs] at hgoal_eq
  iintro Hauths
  icases (BI.BigSepL.bigSepL_append (l₁ := ids₀) (l₂ := ids₁)).mp $$ Hauths with ⟨Ha0, Ha1⟩
  imod h0 $$ Ha0 with ⟨Hr0, Hf0⟩
  imod h1 $$ Ha1 with ⟨Hr1, Hf1⟩
  imodintro
  isplitl [Hr0 Hr1]
  · iapply hgoal_eq.mpr; iframe Hr0 Hr1
  · iapply (BI.BigSepL.bigSepL_append (l₁ := vs₀) (l₂ := vs₁)).mpr; iframe Hf0 Hf1

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem splitPendingOuter_alloc_residuals_dag {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {R : List RegionVar} {ctx : NestedResCtx GF} {loanKeys borKeys : List Loan} {γOf : Loan → GName} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList} {hvs : List DataVal},
      SplitPendingArgOKDag R v τ = Bool.true →
      OuterLoansMatchDag R L S_sym v τ v_tpl v_full shr_full →
      hvs.length = (activeLoanMutTys (splitPendingByTyDag R v τ).1).length →
      (∀ ℓ₁ ∈ outerNestedLoanIdsDag R v τ, ℓ₁ ∈ loanKeys) →
      ([∗list] ℓ₁ ∈ outerNestedLoanIdsDag R v τ,
        Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)) ==∗
        absNestedLoanResiduals (splitLoanMultiCtx ctx loanKeys borKeys γOf)
          (activeLoanMutTys (splitPendingByTyDag R v τ).1) hvs
          ((outerNestedLoanValsDag R v τ v_full).map (fun q => (q.2.2, []))) ∗
        [∗list] q ∈ outerNestedLoanValsDag R v τ v_full,
          splitLoanGhostElem (γOf q.1) q.2.2 := by
  intro v τ v_tpl v_full shr_full hvs hsplit ho hlen hsub
  induction ho generalizing hvs with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ =>
    cases hvs with
    | nil =>
      simp only [splitPendingByTyDag, activeLoanMutTys, outerNestedLoanIdsDag, outerNestedLoanValsDag,
        List.map_nil, absNestedLoanResiduals]
      iintro _; imodintro; isplitl []
      · ipureintro; trivial
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    | cons _ _ => simp [splitPendingByTyDag, activeLoanMutTys] at hlen
  | borrowShr _ _ _ _ _ _ _ hmem _ _ _ =>
    simp only [splitPendingByTyDag, hmem, ↓reduceIte, activeLoanMutTys] at hlen
    cases hvs with
    | nil =>
      simp only [splitPendingByTyDag, hmem, ↓reduceIte, activeLoanMutTys, outerNestedLoanIdsDag,
        outerNestedLoanValsDag, List.map_nil, absNestedLoanResiduals]
      iintro _; imodintro; isplitl []
      · ipureintro; trivial
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    | cons _ _ => cases hlen
  | symB σ τ_s _ _ _ =>
    dsimp only [splitPendingByTyDag] at hlen
    have hmt : activeLoanMutTys
        (if τ_s.containsAnyRegion R = Bool.true then (Val.ignored τ_s, ([] : List Val), [AbsProj.projBorrows σ τ_s R])
         else (Val.symB σ τ_s, ([] : List Val), [])).1 = [] := by
      split <;> rfl
    rw [hmt] at hlen; cases hvs with
    | nil =>
      simp only [splitPendingByTyDag, outerNestedLoanIdsDag, outerNestedLoanValsDag, List.map_nil]
      rw [show activeLoanMutTys
          (if τ_s.containsAnyRegion R = Bool.true then (Val.ignored τ_s, ([] : List Val), [AbsProj.projBorrows σ τ_s R])
           else (Val.symB σ τ_s, ([] : List Val), [])).1 = [] from by
        split <;> rfl]
      iintro _; imodintro; isplitl []
      · rw [absNestedLoanResiduals_eq_emp rfl (fun _ h => by cases h)]; ipureintro; trivial
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    | cons _ _ => cases hlen
  | borrowMut ℓ_b ρ' w τ' w_tpl w_full _ hmemR _ _ ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    simp only [splitPendingByTyDag, hmemR, ↓reduceIte] at hlen ⊢
    simp only [outerNestedLoanIdsDag, outerNestedLoanValsDag, hmemR, ↓reduceIte] at hsub ⊢
    exact ih hsplit.2 hlen hsub
  | loanMut ℓ_r τ_r _ v_f _ hok _ _ =>
    have hfst : (splitPendingByTyDag R (.loanMut ℓ_r τ_r) τ_r).1 = .loanMut ℓ_r τ_r := by
      cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
      split <;> rfl
    rw [hfst] at hlen ⊢
    rcases hvs with _ | ⟨hv, _ | _⟩ <;> simp [activeLoanMutTys] at hlen
    rcases hok with hb0 | ⟨ρ', τ', rfl, hmemR, hb_true, hnest_ok, _⟩
    · have hnf : isNestedMutSlot τ_r = Bool.false := by simp [isNestedMutSlot, hb0]
      have hnv : outerNestedLoanValsDag R (.loanMut ℓ_r τ_r) τ_r v_f = [] := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanValsDag]
      have hni : outerNestedLoanIdsDag R (.loanMut ℓ_r τ_r) τ_r = [] := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanIdsDag]
      rw [hnv, hni]
      simp only [activeLoanMutTys, absNestedLoanResiduals, hnf, Bool.false_eq_true, ↓reduceIte,
        List.map_nil]
      iintro _; imodintro; isplitl []
      · ipureintro; trivial
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    · have hnest : isNestedMutSlot (.refMut ρ' τ') = Bool.true := by
        simp only [isNestedMutSlot]; rw [hb_true, hnest_ok]
      have hmemR_in : ρ' ∈ R := List.contains_iff_mem.mp hmemR
      have hreg : (Ty.refMut ρ' τ').containsAnyRegion R = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ', hmemR_in, by simp [Ty.containsRegion]⟩
      have hmem_k : ℓ_r ∈ loanKeys := by
        apply hsub
        simp only [outerNestedLoanIdsDag, hreg, Bool.and_true, hmemR, ↓reduceIte]
        exact .head _
      simp only [outerNestedLoanIdsDag, outerNestedLoanValsDag, hreg, Bool.and_true, hmemR, ↓reduceIte,
        List.map_cons, List.map_nil, activeLoanMutTys, absNestedLoanResiduals, hnest]
      iintro Hauth
      icases BI.BigSepL.bigSepL_cons.mp $$ Hauth with ⟨Hauth, _⟩
      imod (Iris.ghost_map_insert_persist (H := LLBC.Iris.RtStateF) (LLBC.Iris.RtLoc.anon 0) v_f
        (Iris.Std.LawfulPartialMap.get?_empty (M := LLBC.Iris.RtStateF) (LLBC.Iris.RtLoc.anon 0))) $$ Hauth with ⟨_, #Hfrag⟩
      imodintro
      isplitl []
      · isplitl []
        · dsimp only [splitLoanMultiCtx]; simp only [hmem_k, ↓reduceIte]
          isplitl []; · ipureintro; trivial
          · dsimp only [splitLoanGhostElem]; iexact Hfrag
        · ipureintro; trivial
      · iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl []; · dsimp only [splitLoanGhostElem]; iexact Hfrag
        · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | left _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    exact ih hsplit.2 hlen hsub
  | pair v₀ v₁ τ₀ τ₁ _ _ v₀_f v₁_f _ _ ho0 ho1 ih0 ih1 =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    simp only [splitPendingByTyDag, activeLoanMutTys] at hlen
    let L₀ := activeLoanMutTys (splitPendingByTyDag R v₀ τ₀).1
    let L₁ := activeLoanMutTys (splitPendingByTyDag R v₁ τ₁).1
    have hlen_app : hvs.length = L₀.length + L₁.length := by simpa [List.length_append] using hlen
    have hlen₀ : (hvs.take L₀.length).length = L₀.length := List.length_take_of_le (by omega)
    have hlen₁ : (hvs.drop L₀.length).length = L₁.length := by rw [List.length_drop, hlen_app]; omega
    have hnl0 : ((outerNestedLoanValsDag R v₀ τ₀ v₀_f).map (fun q => (q.2.2, ([] : ShrList)))).length =
        (L₀.filter (fun p => isNestedMutSlot p.2)).length := by
      have hm := outerNestedLoanValsDag_map_fst ho0
      have := (congrArg List.length hm).symm
      rw [List.length_map] at this ⊢
      exact this.symm.trans (outerNestedLoanIdsDag_length_eq_filter_nested hsplit.1)
    exact splitPendingOuter_alloc_pair_combine_dag hlen₀ hnl0
      (ih0 hsplit.1 hlen₀ (fun x hx => hsub x (List.mem_append_left _ hx)))
      (ih1 hsplit.2 hlen₁ (fun x hx => hsub x (List.mem_append_right _ hx)))

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraShrEval_emp_targets (ts : List SplitPendingTarget) :
    (emp : IProp GF) ⊢ extraShrEval (ts.map (fun t => (t.pipeId, (iprop(emp) : IProp GF)))) := by
  induction ts with
  | nil => exact .rfl
  | cons _ ts ih =>
    simp only [List.map_cons, extraShrEval, List.foldr_cons]
    iintro Hemp
    isplitl [Hemp]; · iexact Hemp
    · have ih' : (emp : IProp GF) ⊢
          (ts.map (fun t => (t.pipeId, (iprop(emp) : IProp GF)))).foldr
            (fun p acc => iprop(p.2 ∗ acc)) iprop(emp) := ih
      iapply ih'; exact .rfl

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem extraOutsEval_handoff_targets {ctx : NestedResCtx GF}
    (hdup : ∀ ℓ v shr hv, ctx.resLoan ℓ v shr hv ⊢ ctx.resLoan ℓ v shr hv ∗ ctx.resLoan ℓ v shr hv)
    {prodId : AbsId} {allOuts : List DataVal} {ℓ : Loan} {v_full : LLBC.Val} {shr_full : ShrList}
    {R_p : IProp GF} {P : List DataVal → IProp GF}
    (hP : ∀ x, iprop((□ R_p) ∗ ∃ dv, ctx.resLoan ℓ v_full shr_full dv) ⊢ P x) :
    ∀ {ts : List SplitPendingTarget} {dv_loan : DataVal}, ts ≠ [] →
      iprop((□ R_p) ∗ ctx.resLoan ℓ v_full shr_full dv_loan) ⊢
        extraOutsEval ctx prodId (ts.map (fun t => (t.pipeId, P))) allOuts
  | [], _, h => absurd rfl h
  | [t], dv_loan, _ => by
    simp only [List.map_cons, List.map_nil, extraOutsEval, List.foldr_cons, List.foldr_nil]
    iintro ⟨#HR, Hres⟩
    isplitl [Hres]
    · iapply hP _
      isplitl []; · iexact HR
      · iexists dv_loan; iexact Hres
    · ipureintro; trivial
  | t₁ :: t₂ :: ts, dv_loan, _ => by
    simp only [List.map_cons, extraOutsEval, List.foldr_cons]
    iintro ⟨#HR, Hres⟩
    icases hdup ℓ v_full shr_full dv_loan $$ Hres with ⟨H₁, H₂⟩
    isplitl [H₁]
    · iapply hP _
      isplitl []; · iexact HR
      · iexists dv_loan; iexact H₁
    · have ih' := extraOutsEval_handoff_targets hdup (prodId := prodId) (allOuts := allOuts)
        hP (ts := t₂ :: ts) (dv_loan := dv_loan) (by simp)
      simp only [List.map_cons, extraOutsEval, List.foldr_cons] at ih'
      iapply ih'
      isplitl []; · iexact HR
      · iexact H₂

private theorem activeBorrowMutTys_eq_nil_of_containsBorrowMut_false :
    ∀ {u : Val}, (∀ ℓ, u.containsBorrowMut ℓ = Bool.false) → activeBorrowMutTys u = []
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .loanMut _ _, _ | .borrowShr _ _, _
  | .borrowRes _ _, _ | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => rfl
  | .borrowMut ℓ _, h => absurd (h ℓ) (by simp [Val.containsBorrowMut])
  | .left w _, h | .right w _, h | .loanShr _ w, h =>
    activeBorrowMutTys_eq_nil_of_containsBorrowMut_false (u := w) fun ℓ => by
      simpa [Val.containsBorrowMut] using h ℓ
  | .pair a b, h => by
    simp only [activeBorrowMutTys,
      activeBorrowMutTys_eq_nil_of_containsBorrowMut_false (u := a) fun ℓ => by
        have hℓ := h ℓ; simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hℓ; exact hℓ.1,
      activeBorrowMutTys_eq_nil_of_containsBorrowMut_false (u := b) fun ℓ => by
        have hℓ := h ℓ; simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hℓ; exact hℓ.2,
      List.append_nil]

theorem splitPendingOuterMulti {M : CoPset} {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff} {ctx₀ : NestedResCtx GF}
    {loanKeys borKeys : List Loan} {γOf : Loan → GName}
    {q_req f_out : FracMap} {A_outer : RegionAbs} {idx : Nat} {vh : ValHole}
    {v_rl v_rl' : Val} {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {v_tpl : LLBC.Val} {dv_v : DataVal} {shr_full : ShrList} {bs : List (RegionVar × Loan × PosFrac)}
    {targets : List SplitPendingTarget}
    {extraOuts_outer extraIn_outer : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts_outer extraShrIn_outer : List (AbsId × IProp GF)}
    (htargets_ne : targets ≠ [])
    (hsplit : SplitPendingArgOKDag R_reg v_gb τ_in = Bool.true)
    (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.nestedMutShapeOk = Bool.true)
    (hm : SplitPendingValMatchDag R_reg L S S_sym v_gb τ_in v_tpl dv_v shr_full bs)
    (hidx : A_outer.vals[idx]? = some v_rl)
    (hvl : v_rl.lookup vh = some (.loanMut ℓ τ_in))
    (hvu : v_rl.update vh (splitPendingByTyDag R_reg v_gb τ_in).1 = some v_rl')
    (hnest_ok : nestedAbsValNoNestedRef v_rl = Bool.true)
    (hnd_in : (A_outer.allInSlotData ctx₀.edgeChildTys).Nodup)
    (hnd_in' : (({ A_outer with vals := A_outer.vals.set idx v_rl' } : RegionAbs).allInSlotData ctx₀.edgeChildTys).Nodup)
    (hno_ℓ' : (SlotKey.loan ℓ, eraseTyData τ_in) ∉ ({ A_outer with vals := A_outer.vals.set idx v_rl' } : RegionAbs).allInSlotData ctx₀.edgeChildTys)
    (hctxWF : UniversalNestedCtxWF ctx₀)
    (hsub_keys : ∀ ℓ₁ ∈ outerNestedLoanIdsDag R_reg v_gb τ_in, ℓ₁ ∈ loanKeys)
    (hback' : ∃ oldBack, ρ.getBack A_outer.absId = some oldBack ∧
      ρ'.getBack A_outer.absId = some (fun remVals =>
        let A_outer' : RegionAbs := { A_outer with vals := A_outer.vals.set idx v_rl' }
        let remTable := (A_outer'.allInSlotData ctx₀.edgeChildTys).zip remVals
        let dv_loan := outerMergeLoansVal remTable (splitPendingByTyDag R_reg v_gb τ_in).1 dv_v
        let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
        oldBack ((A_outer.allInSlotData ctx₀.edgeChildTys).map (lookupSlotDataVal fullTable) ++
          remVals.drop (A_outer'.allInSlotData ctx₀.edgeChildTys).length))) :
    let ctx := splitLoanMultiCtx ctx₀ loanKeys borKeys γOf
    let A_outer' : RegionAbs := { A_outer with vals := A_outer.vals.set idx v_rl' }
    let P : List DataVal → IProp GF := fun _ =>
      iprop(∃ v_full,
        ⌜OuterLoansMatchDag R_reg L S_sym v_gb τ_in v_tpl v_full shr_full⌝ ∗
        ([∗list] q ∈ outerNestedLoanValsDag R_reg v_gb τ_in v_full,
          splitLoanGhostElem (γOf q.1) q.2.2) ∗
        ∃ dv_loan, ctx.resLoan ℓ v_full shr_full dv_loan)
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A_outer
        extraOuts_outer extraIn_outer extraShrOuts_outer extraShrIn_outer -∗
    (L ℓ ↦mut[γt] v_tpl) -∗
    symRawShrTokBag γt shr_full -∗
    ([∗list] ℓ₁ ∈ outerNestedLoanIdsDag R_reg v_gb τ_in,
      Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
        (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)) -∗
    OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out A_outer'
      (extraOuts_outer ++ targets.map (fun t => (t.pipeId, P))) extraIn_outer
      (extraShrOuts_outer ++ targets.map (fun t => (t.pipeId, (iprop(emp) : IProp GF)))) extraShrIn_outer := by
  intro ctx A_outer' P
  have hchild_eq : ctx.edgeChildTys = ctx₀.edgeChildTys := rfl
  let v_outer := (splitPendingByTyDag R_reg v_gb τ_in).1
  have houter_p := splitPendingByTyDag_outer_props hsplit
  have hbm_outer : activeBorrowMutTys v_outer = [] :=
    activeBorrowMutTys_eq_nil_of_containsBorrowMut_false (congrFun houter_p.1)
  have hprops := val_update_loanMut_preserves_props hnest_ok hvl hvu hbm_outer houter_p.2.1 houter_p.2.2.1
  obtain ⟨_, hls_eq, hbr_eq, _, ⟨xs₀, xs₁, hlo_v, hlo_v'⟩⟩ := hprops
  have hbm_v : activeBorrowMutTys v_rl' = activeBorrowMutTys v_rl :=
    activeBorrowMutTys_update_loanMut hnest_ok hvl hvu hbm_outer
  obtain ⟨oldBack, hv_back_old, hv_back_new⟩ := hback'
  have hsplit_vals := list_split_getElem hidx
  have hset_vals : A_outer'.vals = A_outer.vals.take idx ++ [v_rl'] ++ A_outer.vals.drop (idx + 1) :=
    list_set_split_getElem hidx
  have hls_A : ∀ ℓ', A_outer'.containsLoanShr ℓ' = A_outer.containsLoanShr ℓ' := fun ℓ' => by
    dsimp only [RegionAbs.containsLoanShr]
    change (A_outer'.vals.any (Val.containsLoanShr ℓ')) = (A_outer.vals.any (Val.containsLoanShr ℓ'))
    rw [hset_vals]; conv => rhs; rw [hsplit_vals]
    simp [List.any_append, hls_eq ℓ']
  have htop_eq : ∀ ℓ', v_rl'.containsTopBorrowShrRes ℓ' = v_rl.containsTopBorrowShrRes ℓ' :=
    val_containsTopBorrowShrRes_update_self_eq hvl hvu (fun _ => rfl) fun ℓ' =>
      Bool.eq_false_iff.mpr fun ht => by
        have hcb := Val.containsBorrowShrRes_of_containsTopBorrowShrRes ht
        rw [houter_p.2.2.1 ℓ'] at hcb; cases hcb
  have hbr_A : ∀ ℓ', A_outer'.containsTopBorrowShrRes ℓ' = A_outer.containsTopBorrowShrRes ℓ' := fun ℓ' => by
    dsimp only [RegionAbs.containsTopBorrowShrRes]
    change (A_outer'.vals.any (Val.containsTopBorrowShrRes ℓ')) = (A_outer.vals.any (Val.containsTopBorrowShrRes ℓ'))
    rw [hset_vals]; conv => rhs; rw [hsplit_vals]
    simp [List.any_append, htop_eq ℓ']
  have hbm_A : regionAbsBorrowMutTys A_outer' = regionAbsBorrowMutTys A_outer := by
    dsimp only [regionAbsBorrowMutTys]
    change (A_outer'.vals.flatMap activeBorrowMutTys) = (A_outer.vals.flatMap activeBorrowMutTys)
    rw [hset_vals]; conv => rhs; rw [hsplit_vals]
    simp [List.flatMap_append, hbm_v]
  have hnb_A : A_outer'.numBorrowsMut = A_outer.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length A_outer', ← regionAbsBorrowMutTys_length A_outer, hbm_A]
  have hnout_A : A_outer'.numOutSlots = A_outer.numOutSlots := by
    rw [RegionAbs.numOutSlots_eq, RegionAbs.numOutSlots_eq, hnb_A]
  have hallOut_A : A_outer'.allOutSlotData = A_outer.allOutSlotData := by
    simp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, borrowsMutData_eq_map',
      RegionAbs.projBorrowsData, RegionAbs.pendingProjBorrowsData, hbm_A, A_outer']
  let M₁ := (A_outer.vals.take idx).flatMap activeLoanMutTys ++ xs₀
  let M_out := activeLoanMutTys v_outer
  let M₂ := xs₁ ++ (A_outer.vals.drop (idx + 1)).flatMap activeLoanMutTys
  have hlm_A : regionAbsLoanMutTys A_outer = M₁ ++ [(ℓ, τ_in)] ++ M₂ := by
    dsimp only [regionAbsLoanMutTys, M₁, M₂]
    conv => lhs; rw [hsplit_vals]
    simp [List.flatMap_append, hlo_v, List.append_assoc]
  have hlm_A' : regionAbsLoanMutTys A_outer' = M₁ ++ M_out ++ M₂ := by
    dsimp only [regionAbsLoanMutTys, M₁, M_out, M₂, v_outer]
    change (A_outer'.vals.flatMap activeLoanMutTys) = _
    rw [hset_vals]; simp [List.flatMap_append, hlo_v', List.append_assoc]
  have hnest_ℓ : isNestedMutSlot τ_in = Bool.true := by
    simp [isNestedMutSlot, hborTy.1, hborTy.2]
  iintro HA Hpt_ℓ Hshr_ℓ Hauths
  irevert HA; dsimp only [OwnAbsEntryNested]
  have hisStatic_out : A_outer'.isStatic = A_outer.isStatic := rfl
  rw [hisStatic_out]
  by_cases hs_out : A_outer.isStatic = Bool.true
  · simp only [hs_out, ↓reduceIte]
    iintro ⟨_, %_, _, _, _, %hwf, _⟩
    exfalso
    have hv := ((RegionAbs.staticWFExt_iff A_outer).mp hwf).2.2.2.2 v_rl (List.mem_of_getElem? hidx)
    have hpay : ∀ {u : Val} {vh' : ValHole},
        u.lookup vh' = some (.loanMut ℓ τ_in) → u.isStaticShrPayload = Bool.true → False := by
      intro u; induction u with
      | pair a b iha ihb =>
        intro vh' h hp; simp only [LLBCSharp.Val.isStaticShrPayload, Bool.and_eq_true] at hp
        rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, vh'', rfl⟩
        · cases h
        · rw [Val.lookup_prepend] at h; cases δ <;> try contradiction
          · exact iha h hp.1
          · exact ihb h hp.2
      | left a _ ih | right a _ ih =>
        intro vh' h hp; rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, vh'', rfl⟩
        · cases h
        · rw [Val.lookup_prepend] at h; cases δ <;> try contradiction
          exact ih h hp
      | loanShr _ a ih =>
        intro vh' h hp; simp only [LLBCSharp.Val.isStaticShrPayload, Bool.and_eq_true] at hp
        rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, vh'', rfl⟩
        · cases h
        · rw [Val.lookup_prepend] at h; cases δ <;> try contradiction
          exact ih h hp.2
      | lit _ | rawPtr _ _ _ | sym _ _ =>
        intro vh' h _; rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ, _, rfl⟩
        · cases h
        · rw [Val.lookup_prepend] at h; cases δ <;> cases h
      | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
        intro _ _ hp; cases hp
    cases v_rl with
    | loanMut ℓ' U =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
      · simp only [Val.lookup, Option.some.injEq, Val.loanMut.injEq] at hvl
        rcases hvl with ⟨_, rfl⟩
        simp [Val.isStaticAbsVal, hborTy.1] at hv
      · rw [Val.lookup_prepend] at hvl; cases δ <;> cases hvl
    | loanShr _ v_s =>
      simp only [Val.isStaticAbsVal, Bool.and_eq_true] at hv
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hvl
      · rw [Val.lookup_prepend] at hvl; cases δ <;> try contradiction
        exact hpay hvl hv.2
    | _ => cases hv
  have hns_out : A_outer.isStatic = Bool.false := Bool.eq_false_iff.mpr hs_out
  simp only [hns_out, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hv_back, %hq_req, %happlied_no, %hexIn_mem⟩, Hraw, Hpsh_own, Hpmh_own, Hres_own, Hinterp⟩
  rw [hv_back_old] at hv_back; cases hv_back
  irevert Hinterp; dsimp only [InterpAbsNested]; iintro ⟨%hbr_old, Hinterp_both⟩
  isplitl []
  · have hmono : ∀ ℓ_s p ℓ', NestedShrTriple A_outer'.vals ℓ_s p ℓ' →
        NestedShrTriple A_outer.vals ℓ_s p ℓ' := fun ℓ_s p ℓ' ⟨z, hz, hzt⟩ => by
      change z ∈ A_outer'.vals at hz
      rw [hset_vals] at hz
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (hz | rfl) | hz
      · exact ⟨z, hsplit_vals ▸ by simp [hz], hzt⟩
      · exact ⟨v_rl, hsplit_vals ▸ by simp, valShrTriples_update_loanMut hnest_ok hvl hvu houter_p.2.1 hzt⟩
      · exact ⟨z, hsplit_vals ▸ by simp [hz], hzt⟩
    iapply (TriplesAddrAgree.mono hmono) $$ Hag
  iexists _, rawHeld, appliedTable, projShrHeld, projMutHeld,
    iprop(resHeld ∗ (L ℓ ↦mut[γt] v_tpl) ∗ symRawShrTokBag γt shr_full ∗
      ([∗list] ℓ₁ ∈ outerNestedLoanIdsDag R_reg v_gb τ_in,
        Iris.ghost_map_auth (K := LLBC.Iris.RtLoc) (V := LLBC.Val) (H := LLBC.Iris.RtStateF)
          (γOf ℓ₁) (DFrac.own 1) (∅ : LLBC.Iris.RtStateF LLBC.Val)))
  isplitl []
  · ipureintro; refine ⟨hv_back_new, fun ℓ' h => by rw [hls_A]; exact hq_req ℓ' h, happlied_no, hexIn_mem⟩
  iframe Hraw Hpsh_own Hpmh_own
  isplitl [Hres_own Hpt_ℓ Hshr_ℓ Hauths]; · iframe Hres_own Hpt_ℓ Hshr_ℓ Hauths
  dsimp only [InterpAbsNested]
  isplitl []
  · ipureintro; intro ℓ'; rw [hbr_A]; exact hbr_old ℓ'
  isplit
  · iintro %hp %ls_in %hls_in Hbag Hraw_in Hpsh_in Hpsi Hpp_sh Hch_sh HexShr_in
    icases BI.and_elim_l $$ Hinterp_both with Hsh
    ihave Hsh_res := Hsh $$ %hp %ls_in %hls_in Hbag Hraw_in Hpsh_in Hpsi Hpp_sh Hch_sh HexShr_in
    imod Hsh_res with ⟨%ls_out, %hls_out, Hbag_out, Hps_out, Hpp_out, Hch_so, HexShr_out⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hls_out
    iframe Hbag_out Hps_out Hpp_out Hch_so
    iapply (extraShrEval_append _ _).mpr
    isplitl [HexShr_out]; · iexact HexShr_out
    · iapply extraShrEval_emp_targets; ipureintro; trivial
  icases BI.and_elim_r $$ Hinterp_both with Hinterp_fn
  iintro %remVals %nestedIns %Φ_p %Ψ %ls_in ⟨%hrem_len, %hls_in⟩ Hwp_new Hinputs Hpmut Hpending_in Hchild_in
    Hch_sh Hpm ⟨Hres_in, Hpt_ℓ, Hshr_ℓ, Hauths⟩ HexIn_eval HexShr_in Hbag Hraw_in Hpsh Hpsi
  let remTable := (A_outer'.allInSlotData ctx.edgeChildTys).zip remVals
  let dv_loan := outerMergeLoansVal remTable v_outer dv_v
  let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
  let fullArgs := (A_outer.allInSlotData ctx.edgeChildTys).map (lookupSlotDataVal fullTable)
  have hlen_lm' : A_outer'.numLoansMut = M₁.length + M_out.length + M₂.length := by
    rw [← regionAbsLoanMutTys_length A_outer', hlm_A']; simp [Nat.add_assoc]
  have hlen_lm : A_outer.numLoansMut = M₁.length + 1 + M₂.length := by
    rw [← regionAbsLoanMutTys_length A_outer, hlm_A]; simp [Nat.add_assoc]; omega
  have hnumIn_eq' : (A_outer'.allInSlotData ctx.edgeChildTys).length =
      A_outer'.numLoansMut + (A_outer'.projLoansData.length + A_outer'.pendingProjLoansData.length +
        (A_outer'.childOutSlotData ctx.edgeChildTys).length) := by
    simp only [RegionAbs.allInSlotData, RegionAbs.inSlotData, List.length_append,
      loansMutData_eq_map', hlm_A', List.length_map]
    rw [← regionAbsLoanMutTys_length A_outer', hlm_A']; simp; omega
  have hle_lm' : A_outer'.numLoansMut ≤ remVals.length := by rw [hrem_len, hnumIn_eq']; omega
  let loanRem := remVals.take A_outer'.numLoansMut
  let tailRem := remVals.drop A_outer'.numLoansMut
  have hloanRem_len : loanRem.length = M₁.length + M_out.length + M₂.length :=
    (List.length_take_of_le hle_lm').trans hlen_lm'
  let hvs₁ := loanRem.take M₁.length
  let hvs_out := (loanRem.drop M₁.length).take M_out.length
  let hvs₂ := (loanRem.drop M₁.length).drop M_out.length
  have hlen_1 : hvs₁.length = M₁.length := by simp [hvs₁, hloanRem_len]; omega
  have hlen_out : hvs_out.length = M_out.length := by simp [hvs_out, hloanRem_len]; omega
  have hlen_2 : hvs₂.length = M₂.length := by simp [hvs₂, hloanRem_len]
  have hloan_split : loanRem = hvs₁ ++ (hvs_out ++ hvs₂) := by
    dsimp only [hvs₁, hvs_out, hvs₂]; rw [List.take_append_drop, List.take_append_drop]
  have hrem_split : remVals = hvs₁ ++ hvs_out ++ hvs₂ ++ tailRem := by
    have htd : remVals = loanRem ++ tailRem := (List.take_append_drop A_outer'.numLoansMut remVals).symm
    rw [htd, hloan_split]; simp [List.append_assoc]
  have hallIn_A' : A_outer'.allInSlotData ctx.edgeChildTys =
      M₁.map (fun p => (.loan p.1, eraseTyData p.2)) ++
      M_out.map (fun p => (.loan p.1, eraseTyData p.2)) ++
      M₂.map (fun p => (.loan p.1, eraseTyData p.2)) ++
      (A_outer.projLoansData ++ A_outer.pendingProjLoansData ++ A_outer.childOutSlotData ctx.edgeChildTys) := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
    rw [loansMutData_eq_map' A_outer', hlm_A']
    simp only [A_outer', List.map_map, Function.comp_def, List.map_append, List.append_assoc]; rfl
  have hallIn_A : A_outer.allInSlotData ctx.edgeChildTys =
      M₁.map (fun p => (.loan p.1, eraseTyData p.2)) ++
      [(SlotKey.loan ℓ, eraseTyData τ_in)] ++
      M₂.map (fun p => (.loan p.1, eraseTyData p.2)) ++
      (A_outer.projLoansData ++ A_outer.pendingProjLoansData ++ A_outer.childOutSlotData ctx.edgeChildTys) := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
    rw [loansMutData_eq_map' A_outer, hlm_A]
    simp only [List.map_map, Function.comp_def, List.map_append, List.append_assoc]; rfl
  have hnd_in_c : (A_outer.allInSlotData ctx.edgeChildTys).Nodup := hnd_in
  have hnd_in'_c : (A_outer'.allInSlotData ctx.edgeChildTys).Nodup := hnd_in'
  have hno_ℓ'_c : (SlotKey.loan ℓ, eraseTyData τ_in) ∉ A_outer'.allInSlotData ctx.edgeChildTys := hno_ℓ'
  have hmap_rem_eq : (A_outer'.allInSlotData ctx.edgeChildTys).map (lookupSlotDataVal remTable) = remVals := by
    apply List.ext_getElem (by simp [hrem_len])
    intro i hi₁ _
    rw [List.getElem_map]
    exact lookupSlotDataVal_zip_get hnd_in'_c hrem_len.symm i (by simpa using hi₁)
  have hmap_rem_parts :
      (M₁.map (fun p => (.loan p.1, eraseTyData p.2))).map (lookupSlotDataVal remTable) = hvs₁ ∧
      (M_out.map (fun p => (.loan p.1, eraseTyData p.2))).map (lookupSlotDataVal remTable) = hvs_out ∧
      (M₂.map (fun p => (.loan p.1, eraseTyData p.2))).map (lookupSlotDataVal remTable) = hvs₂ ∧
      (A_outer.projLoansData ++ A_outer.pendingProjLoansData ++ A_outer.childOutSlotData ctx.edgeChildTys).map
        (lookupSlotDataVal remTable) = tailRem := by
    have heq := hmap_rem_eq
    rw [hallIn_A', hrem_split] at heq
    simp only [List.map_append] at heq
    have h1 := List.append_inj heq (by simp [hlen_1, hlen_out, hlen_2])
    have h2 := List.append_inj h1.1 (by simp [hlen_1, hlen_out])
    have h3 := List.append_inj h2.1 (by simp [hlen_1])
    exact ⟨h3.1, h3.2, h2.2, by simpa only [List.map_append] using h1.2⟩
  have hfull_eq : fullArgs = hvs₁ ++ [dv_loan] ++ hvs₂ ++ tailRem := by
    dsimp only [fullArgs]
    rw [hallIn_A]
    have hcongr_not : ∀ s ∈ M₁.map (fun p => (.loan p.1, eraseTyData p.2)) ++
          M₂.map (fun p => (.loan p.1, eraseTyData p.2)) ++
          (A_outer.projLoansData ++ A_outer.pendingProjLoansData ++ A_outer.childOutSlotData ctx.edgeChildTys),
        lookupSlotDataVal fullTable s = lookupSlotDataVal remTable s := fun s hs => by
      have hne : (SlotKey.loan ℓ, eraseTyData τ_in) ≠ s := fun he => by
        subst he
        apply hno_ℓ'_c
        rw [hallIn_A']
        simp only [List.mem_append] at hs ⊢
        rcases hs with (hs | hs) | hs
        · exact .inl (.inl (.inl hs))
        · exact .inl (.inr hs)
        · exact .inr hs
      dsimp only [fullTable, lookupSlotDataVal, List.findSome?_cons]
      rw [beq_false_of_ne hne]; rfl
    rw [List.map_append, List.map_append, List.map_append,
        List.map_congr_left (fun s hs => hcongr_not s (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hs))))),
        List.map_singleton,
        show lookupSlotDataVal fullTable (SlotKey.loan ℓ, eraseTyData τ_in) = dv_loan from by
          dsimp only [fullTable, lookupSlotDataVal, List.findSome?_cons]; rw [beq_self_eq_true]; rfl,
        List.map_congr_left (fun s hs => hcongr_not s (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hs))))),
        List.map_congr_left (fun s hs => hcongr_not s (List.mem_append.mpr (.inr hs))),
        hmap_rem_parts.1, hmap_rem_parts.2.2.1, hmap_rem_parts.2.2.2]
  have hlook_match : LoanSlotLookupMatch remTable M_out hvs_out :=
    loanSlotLookupMatch_of_map_eq hmap_rem_parts.2.1
  ihave Hinputs' : absMutLoanInputsNested γt L (M₁ ++ (M_out ++ M₂)) (hvs₁ ++ (hvs_out ++ hvs₂)) nestedIns $$ [Hinputs]
  · rw [← List.append_assoc, ← hlm_A', ← hloan_split]; iexact Hinputs
  icases (absMutLoanInputsNested_split_mid (L₁ := M₁) (L₂ := M_out ++ M₂)
      (hvs₁ := hvs₁) (hvs₂ := hvs_out ++ hvs₂) hlen_1.symm) $$ Hinputs' with
    ⟨%n₁, %n_rest, ⟨%hn_eq, %hn_len⟩, Hinp1, Hinp_rest⟩
  icases (absMutLoanInputsNested_split_mid (L₁ := M_out) (L₂ := M₂)
      (hvs₁ := hvs_out) (hvs₂ := hvs₂) hlen_out.symm) $$ Hinp_rest with
    ⟨%n_out, %n₂, ⟨%hn_rest_eq, %hn_out_len⟩, Hinp_out, Hinp2⟩
  icases (mutLoanTok_plug_outerLoans_dag hsplit hm hlook_match) $$ Hpt_ℓ Hshr_ℓ Hinp_out with
    ⟨%v_full, ⟨_, %houter_m, %hm_own, %htok_own, %hn_out_eq⟩, Hpt_full, Hshr_full⟩
  subst hn_out_eq
  have hfullArgs_len : fullArgs.length = (A_outer.allInSlotData ctx.edgeChildTys).length := by simp [fullArgs]
  have hfull_drops :
      (fullArgs.take A_outer.numLoansMut = hvs₁ ++ [dv_loan] ++ hvs₂) ∧
      ((fullArgs.drop A_outer.numLoansMut).take A_outer.projLoansData.length =
        (remVals.drop A_outer'.numLoansMut).take A_outer'.projLoansData.length) ∧
      ((fullArgs.drop A_outer.numInSlots).take A_outer.pendingProjLoansData.length =
        (remVals.drop A_outer'.numInSlots).take A_outer'.pendingProjLoansData.length) ∧
      (fullArgs.drop (A_outer.numInSlots + A_outer.pendingProjLoansData.length) =
        remVals.drop (A_outer'.numInSlots + A_outer'.pendingProjLoansData.length)) := by
    have hlen12 : (hvs₁ ++ [dv_loan] ++ hvs₂).length = A_outer.numLoansMut := by
      rw [hlen_lm]; simp [hlen_1, hlen_2, Nat.add_assoc]; omega
    have hlen12' : (hvs₁ ++ hvs_out ++ hvs₂).length = A_outer'.numLoansMut := by
      rw [hlen_lm']; simp [hlen_1, hlen_out, hlen_2, Nat.add_assoc]
    have hns_A : A_outer.numInSlots = A_outer.numLoansMut + A_outer.projLoansData.length := by
      rw [show A_outer.numLoansMut = A_outer.numLoansMutI from rfl]; exact RegionAbs.numInSlots_eq A_outer
    have hns_A' : A_outer'.numInSlots = A_outer'.numLoansMut + A_outer'.projLoansData.length := by
      rw [show A_outer'.numLoansMut = A_outer'.numLoansMutI from rfl]; exact RegionAbs.numInSlots_eq A_outer'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfull_eq, ← hlen12, List.take_left]
    · rw [hfull_eq, ← hlen12, List.drop_left, hrem_split, ← hlen12', List.drop_left]; rfl
    · rw [hns_A, hns_A', hfull_eq,
          show A_outer.numLoansMut + A_outer.projLoansData.length = (hvs₁ ++ [dv_loan] ++ hvs₂).length + A_outer.projLoansData.length by rw [hlen12],
          ← List.drop_drop, List.drop_left, hrem_split,
          show A_outer'.numLoansMut + A_outer'.projLoansData.length = (hvs₁ ++ hvs_out ++ hvs₂).length + A_outer'.projLoansData.length by rw [hlen12'],
          ← List.drop_drop, List.drop_left]; rfl
    · have hl1 : A_outer.numLoansMut + A_outer.projLoansData.length + A_outer.pendingProjLoansData.length =
          (hvs₁ ++ [dv_loan] ++ hvs₂).length + (A_outer.projLoansData.length + A_outer.pendingProjLoansData.length) := by rw [hlen12]; omega
      have hl2 : A_outer'.numLoansMut + A_outer'.projLoansData.length + A_outer'.pendingProjLoansData.length =
          (hvs₁ ++ hvs_out ++ hvs₂).length + (A_outer'.projLoansData.length + A_outer'.pendingProjLoansData.length) := by rw [hlen12']; omega
      have h_lhs : fullArgs.drop (A_outer.numInSlots + A_outer.pendingProjLoansData.length) =
          tailRem.drop (A_outer.projLoansData.length + A_outer.pendingProjLoansData.length) := by
        rw [hns_A, hfull_eq, hl1, ← List.drop_drop, List.drop_left]
      have h_rhs : remVals.drop (A_outer'.numInSlots + A_outer'.pendingProjLoansData.length) =
          tailRem.drop (A_outer'.projLoansData.length + A_outer'.pendingProjLoansData.length) := by
        rw [hns_A', hrem_split, hl2, ← List.drop_drop, List.drop_left]
      rw [h_lhs, h_rhs]; rfl
  have hexIn_eq : extraInsEval ctx A_outer.absId extraIn_outer (appliedTable ++ (A_outer.allInSlotData ctx.edgeChildTys).zip fullArgs) =
      extraInsEval ctx A_outer.absId extraIn_outer (appliedTable ++ (A_outer'.allInSlotData ctx.edgeChildTys).zip remVals) :=
    extraInsEval_congr_childOut hnd_in hnd_in' hfullArgs_len hrem_len rfl rfl hfull_drops.2.2.2.symm
  have hpend_eq : ∀ ps hvs,
      absPendingProjOutputs (GF := GF) γt M ctx (appliedTable ++ (A_outer.allInSlotData ctx.edgeChildTys).zip fullArgs) ps hvs =
      absPendingProjOutputs γt M ctx (appliedTable ++ (A_outer'.allInSlotData ctx.edgeChildTys).zip remVals) ps hvs :=
    fun ps hvs => absPendingProjOutputs_congr_childOut (ctx := ctx)
      (universalNestedCtxWF_splitLoanMultiCtx hctxWF).loanChildSlot_isChildOut
      hnd_in_c hnd_in'_c hfullArgs_len hrem_len rfl rfl hfull_drops.2.2.2.symm
  ihave Hres_vs := Hinterp_fn $$ %fullArgs %(n₁ ++ [(v_full, shr_full)] ++ n₂) %Φ_p %Ψ %ls_in
    %(⟨hfullArgs_len, hls_in⟩) [Hwp_new] [Hinp1 Hpt_full Hshr_full Hinp2]
    [Hpmut] [Hpending_in] [Hchild_in] Hch_sh Hpm Hres_in [HexIn_eval] HexShr_in Hbag Hraw_in Hpsh Hpsi
  · irevert Hwp_new
    simp only [← hchild_eq]
    rw [List.drop_of_length_le (Nat.le_of_eq hrem_len), List.append_nil]
    iintro H; iexact H
  · rw [hlm_A, hfull_drops.1]
    iapply (absMutLoanInputsNested_insert_nested hnest_ℓ)
    isplitl [Hinp1]; · iexact Hinp1
    isplitl [Hpt_full Hshr_full]
    · iframe Hpt_full Hshr_full; ipureintro; exact ⟨hm_own, htok_own⟩
    · iexact Hinp2
  · rw [hfull_drops.2.1]; iexact Hpmut
  · rw [hfull_drops.2.2.1]; iexact Hpending_in
  · rw [hfull_drops.2.2.2]; iexact Hchild_in
  · rw [hexIn_eq]; iexact HexIn_eval
  imod Hres_vs with ⟨%allOuts, %ls_out, ⟨%hout_len, %hls_out⟩,
    HΨ, Hkp, Hpout, Hpend_out, Hres_out, Hrem_abs, Hch_so, Hbag_out, Hpso, HexOut_eval, HexShr_out⟩
  imod (splitPendingOuter_alloc_residuals_dag hsplit houter_m hlen_out hsub_keys) $$ Hauths with ⟨Hres_out_M, #Hfrags⟩
  imodintro; iexists allOuts, ls_out
  isplitl []; · ipureintro; exact ⟨hout_len.trans (by rw [hallOut_A]), hls_out⟩
  rw [hallOut_A, hbm_A, hnb_A, hnout_A]
  iframe HΨ Hkp Hpout Hrem_abs Hch_so Hbag_out Hpso
  isplitl [Hpend_out]; · rw [← hpend_eq]; iexact Hpend_out
  ihave Hres_out' : absNestedLoanResiduals ctx (M₁ ++ [(ℓ, τ_in)] ++ M₂) (hvs₁ ++ [dv_loan] ++ hvs₂)
      (n₁ ++ [(v_full, shr_full)] ++ n₂) $$ [Hres_out]
  · rw [← hlm_A, ← hfull_drops.1]; iexact Hres_out
  icases (absNestedLoanResiduals_split_nested hnest_ℓ hlen_1.symm hn_len) $$ Hres_out' with ⟨Hres1, Hres_mid, Hres2⟩
  isplitl [Hres1 Hres_out_M Hres2]
  · rw [hlm_A', show remVals.take A_outer'.numLoansMut = hvs₁ ++ (hvs_out ++ hvs₂) from by
        change loanRem = _; rw [hloan_split],
      hn_eq, hn_rest_eq, List.append_assoc M₁ M_out M₂]
    iapply (absNestedLoanResiduals_append_eq hlen_1.symm hn_len).mpr
    isplitl [Hres1]; · iexact Hres1
    iapply (absNestedLoanResiduals_append_eq hlen_out.symm hn_out_len).mpr
    iframe Hres_out_M Hres2
  isplitl [HexOut_eval Hres_mid]
  · iapply (extraOutsEval_append ctx A_outer.absId _ _ _).mpr
    isplitl [HexOut_eval]; · iexact HexOut_eval
    · have hP_ent : ∀ x, iprop((□ [∗list] q ∈ outerNestedLoanValsDag R_reg v_gb τ_in v_full,
            splitLoanGhostElem (γOf q.1) q.2.2) ∗ ∃ dv, ctx.resLoan ℓ v_full shr_full dv) ⊢ P x := fun _ => by
        iintro ⟨#Hfr, %dv, Hd⟩
        iexists v_full
        isplitl []; · ipureintro; exact houter_m
        isplitl []; · iexact Hfr
        · iexists dv; iexact Hd
      iapply (extraOutsEval_handoff_targets (universalNestedCtxWF_splitLoanMultiCtx hctxWF).hresLoan_dup
        hP_ent htargets_ne)
      isplitl []; · iexact Hfrags
      · iexact Hres_mid
  · iapply (extraShrEval_append _ _).mpr
    isplitl [HexShr_out]; · iexact HexShr_out
    · iapply extraShrEval_emp_targets; ipureintro; trivial

/-! ## Section 4: Pipe Abstraction Update (`splitPendingPipeMulti`) -/

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupSlotDataVal_append_left_of_not_mem
    {t₀ t₁ : List ((SlotKey × DataTy) × DataVal)} {sk : SlotKey × DataTy}
    (h : ∀ p ∈ t₀, p.1.1 ≠ sk.1) :
    lookupSlotDataVal (t₀ ++ t₁) sk = lookupSlotDataVal t₁ sk := by
  induction t₀ with
  | nil => rfl
  | cons x _ ih =>
    dsimp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
    have hne : x.1 ≠ sk := fun he => h x (.head _) (congrArg Prod.fst he)
    simp only [beq_false_of_ne hne]
    exact ih fun y hy => h y (.tail _ hy)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem lookupSlotDataVal_append_eq_left_of_not_mem_right
    {t₀ t₁ : List ((SlotKey × DataTy) × DataVal)} {sk : SlotKey × DataTy}
    (h : ∀ p ∈ t₁, p.1.1 ≠ sk.1) :
    lookupSlotDataVal (t₀ ++ t₁) sk = lookupSlotDataVal t₀ sk := by
  induction t₀ with
  | nil =>
    dsimp only [List.nil_append]
    induction t₁ with
    | nil => rfl
    | cons y _ ih =>
      dsimp only [lookupSlotDataVal, List.findSome?_cons]
      have hne : y.1 ≠ sk := fun he => h y (.head _) (congrArg Prod.fst he)
      simp only [beq_false_of_ne hne]
      exact ih fun z hz => h z (.tail _ hz)
  | cons x _ ih =>
    dsimp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
    by_cases hx : x.1 == sk
    · simp [hx]
    · simp only [hx]; exact ih

private theorem absProjShrInputs_append' {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ ps₀ ps₁ : List AbsProj,
      absProjShrInputs (GF := GF) γt S_sym (ps₀ ++ ps₁) ⊣⊢
        absProjShrInputs γt S_sym ps₀ ∗ absProjShrInputs γt S_sym ps₁
  | [], _ => BI.emp_sep.symm
  | .projLoans _ _ _ :: ps, ps₁ =>
    (BI.sep_congr_right (absProjShrInputs_append' ps ps₁)).trans BI.sep_assoc.symm
  | .projBorrows _ _ _ :: ps, ps₁ | .pendingProjLoans _ _ _ :: ps, ps₁
  | .pendingProjBorrows _ _ _ :: ps, ps₁ =>
    absProjShrInputs_append' ps ps₁

private theorem absPendingProjShrInputs_append' {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ ps₀ ps₁ : List AbsProj,
      absPendingProjShrInputs (GF := GF) γt ctx (ps₀ ++ ps₁) ⊣⊢
        absPendingProjShrInputs γt ctx ps₀ ∗ absPendingProjShrInputs γt ctx ps₁
  | [], _ => BI.emp_sep.symm
  | .pendingProjLoans _ _ _ :: ps, ps₁ =>
    (BI.sep_congr_right (absPendingProjShrInputs_append' ps ps₁)).trans BI.sep_assoc.symm
  | .projLoans _ _ _ :: ps, ps₁ | .projBorrows _ _ _ :: ps, ps₁
  | .pendingProjBorrows _ _ _ :: ps, ps₁ =>
    absPendingProjShrInputs_append' ps ps₁

private theorem absPendingProjShrOutputs_append' {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF} :
    ∀ ps₀ ps₁ : List AbsProj,
      absPendingProjShrOutputs (GF := GF) γt M ctx (ps₀ ++ ps₁) ⊣⊢
        absPendingProjShrOutputs γt M ctx ps₀ ∗ absPendingProjShrOutputs γt M ctx ps₁
  | [], _ => BI.emp_sep.symm
  | .pendingProjBorrows _ _ _ :: ps, ps₁ =>
    (BI.sep_congr_right (absPendingProjShrOutputs_append' ps ps₁)).trans BI.sep_assoc.symm
  | .projLoans _ _ _ :: ps, ps₁ | .projBorrows _ _ _ :: ps, ps₁
  | .pendingProjLoans _ _ _ :: ps, ps₁ =>
    absPendingProjShrOutputs_append' ps ps₁

private theorem absProjMutInputs_append' {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps₀ ps₁ : List AbsProj} {hvs₀ hvs₁ : List DataVal},
      hvs₀.length = (ps₀.filterMap AbsProj.projLoansSlotData?).length →
      absProjMutInputs (GF := GF) γt S_sym (ps₀ ++ ps₁) (hvs₀ ++ hvs₁) ⊣⊢
        absProjMutInputs γt S_sym ps₀ hvs₀ ∗ absProjMutInputs γt S_sym ps₁ hvs₁ := by
  intro ps₀; induction ps₀ with
  | nil =>
    intro _ hvs₀ _ hlen
    cases hvs₀ with
    | nil => exact BI.emp_sep.symm
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro ps₁ hvs₀ hvs₁ hlen
    cases p with
    | projLoans σ τ R =>
      dsimp only [List.cons_append, absProjMutInputs]
      cases hg : giveBackDataTy? R τ with
      | none =>
        simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hg, Option.map_none] at hlen
        exact ih hlen
      | some _ =>
        simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hg, Option.map_some] at hlen
        cases hvs₀ with
        | nil => cases hlen
        | cons _ _ => exact (BI.sep_congr_right (ih (by simpa using hlen))).trans BI.sep_assoc.symm
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [List.cons_append, absProjMutInputs]
      exact ih (by simpa [List.filterMap_cons, AbsProj.projLoansSlotData?] using hlen)

private theorem absPendingProjInputs_append' {γt : LLBC.ThreadId} {ctx : NestedResCtx GF} :
    ∀ {ps₀ ps₁ : List AbsProj} {hvs₀ hvs₁ : List DataVal},
      hvs₀.length = (ps₀.filterMap AbsProj.pendingProjLoansSlotData?).length →
      absPendingProjInputs (GF := GF) γt ctx (ps₀ ++ ps₁) (hvs₀ ++ hvs₁) ⊣⊢
        absPendingProjInputs γt ctx ps₀ hvs₀ ∗ absPendingProjInputs γt ctx ps₁ hvs₁ := by
  intro ps₀; induction ps₀ with
  | nil =>
    intro _ hvs₀ _ hlen
    cases hvs₀ with
    | nil => exact BI.emp_sep.symm
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro ps₁ hvs₀ hvs₁ hlen
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [List.cons_append, absPendingProjInputs]
      cases hg : giveBackDataTy? R τ with
      | none =>
        have hlen' : hvs₀.length = (ps.filterMap AbsProj.pendingProjLoansSlotData?).length := by
          simpa [AbsProj.pendingProjLoansSlotData?, hg] using hlen
        exact (BI.sep_congr_right (ih hlen')).trans BI.sep_assoc.symm
      | some _ =>
        have hlen' : hvs₀.length = (ps.filterMap AbsProj.pendingProjLoansSlotData?).length + 1 := by
          simpa [AbsProj.pendingProjLoansSlotData?, hg] using hlen
        cases hvs₀ with
        | nil => cases hlen'
        | cons _ _ => exact (BI.sep_congr_right (ih (by simpa using hlen'))).trans BI.sep_assoc.symm
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [List.cons_append, absPendingProjInputs]
      exact ih (by simpa [List.filterMap_cons, AbsProj.pendingProjLoansSlotData?] using hlen)

private theorem absPendingProjOutputs_append' {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    {inTable : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {ps₀ ps₁ : List AbsProj} {hvs₀ hvs₁ : List DataVal},
      hvs₀.length = (ps₀.filterMap AbsProj.pendingProjBorrowsSlotData?).length →
      absPendingProjOutputs (GF := GF) γt M ctx inTable (ps₀ ++ ps₁) (hvs₀ ++ hvs₁) ⊣⊢
        absPendingProjOutputs γt M ctx inTable ps₀ hvs₀ ∗
        absPendingProjOutputs γt M ctx inTable ps₁ hvs₁ := by
  intro ps₀; induction ps₀ with
  | nil =>
    intro _ hvs₀ _ hlen
    cases hvs₀ with
    | nil => exact BI.emp_sep.symm
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro ps₁ hvs₀ hvs₁ hlen
    cases p with
    | pendingProjBorrows ℓ τ R =>
      dsimp only [List.cons_append, absPendingProjOutputs]
      cases hg : giveBackDataTy? R τ with
      | none =>
        have hlen' : hvs₀.length = (ps.filterMap AbsProj.pendingProjBorrowsSlotData?).length := by
          simpa [AbsProj.pendingProjBorrowsSlotData?, hg] using hlen
        exact (BI.sep_congr_right (ih hlen')).trans BI.sep_assoc.symm
      | some _ =>
        have hlen' : hvs₀.length = (ps.filterMap AbsProj.pendingProjBorrowsSlotData?).length + 1 := by
          simpa [AbsProj.pendingProjBorrowsSlotData?, hg] using hlen
        cases hvs₀ with
        | nil => cases hlen'
        | cons _ _ => exact (BI.sep_congr_right (ih (by simpa using hlen'))).trans BI.sep_assoc.symm
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ =>
      dsimp only [List.cons_append, absPendingProjOutputs]
      exact ih (by simpa [List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?] using hlen)

private theorem mem_allOutSlotData_cases {A : RegionAbs} {sk : SlotKey} {dty : DataTy}
    (h : (sk, dty) ∈ A.allOutSlotData) :
    (∃ ℓ_b, sk = .loan ℓ_b ∧ (ℓ_b, dty) ∈ A.borrowsMutData) ∨
    (∃ σ R, sk = .symProj σ R ∧ (sk, dty) ∈ A.projBorrowsData) ∨
    (∃ ℓ R, sk = .pending ℓ R ∧ (sk, dty) ∈ A.pendingProjBorrowsData) := by
  dsimp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData] at h
  rcases List.mem_append.mp h with ho | hp
  · rcases List.mem_append.mp ho with hb | hpb
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hb; cases hpe; exact .inl ⟨p.1, rfl, hp⟩
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hpb
      cases p with
      | projBorrows σ τ R =>
        simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hp
        rcases hp with ⟨_, _, hEq⟩; cases hEq
        exact .inr (.inl ⟨σ, R, rfl, List.mem_filterMap.mpr ⟨.projBorrows σ τ R, ‹_›, by simp [AbsProj.projBorrowsSlotData?, ‹_›]⟩⟩)
      | _ => simp [AbsProj.projBorrowsSlotData?] at hp
  · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hp
    cases p with
    | pendingProjBorrows ℓ τ R =>
      simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hp
      rcases hp with ⟨_, _, hEq⟩; cases hEq
      exact .inr (.inr ⟨ℓ, R, rfl, List.mem_filterMap.mpr ⟨.pendingProjBorrows ℓ τ R, ‹_›, by simp [AbsProj.pendingProjBorrowsSlotData?, ‹_›]⟩⟩)
    | _ => simp [AbsProj.pendingProjBorrowsSlotData?] at hp

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem zip_eq_zip_take_right {α β : Type} :
    ∀ (l₁ : List α) (l₂ : List β), l₁.zip l₂ = l₁.zip (l₂.take l₁.length)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [zip_eq_zip_take_right xs ys]

private theorem countBorrowMut_pos_of_mem_borrowsMutData {vals : List Val} {ℓ_b : Loan} {dty : DataTy}
    (h : (ℓ_b, dty) ∈ vals.flatMap Val.activeBorrowsMutData) :
    1 ≤ (vals.map (Val.countBorrowMut ℓ_b)).sum := by
  have hval : ∀ u : Val, (ℓ_b, dty) ∈ u.activeBorrowsMutData → 1 ≤ u.countBorrowMut ℓ_b := by
    intro u hu; induction u with
    | borrowMut ℓ' _ _ =>
      simp only [Val.activeBorrowsMutData, List.mem_singleton, Prod.mk.injEq] at hu
      obtain ⟨rfl, _⟩ := hu; simp [Val.countBorrowMut]
    | pair a b iha ihb =>
      simp only [Val.activeBorrowsMutData, List.mem_append] at hu
      simp only [Val.countBorrowMut]
      rcases hu with ha | hb
      · have := iha ha; omega
      · have := ihb hb; omega
    | left w _ ih | right w _ ih | loanShr _ w ih =>
      simp only [Val.activeBorrowsMutData] at hu; exact ih hu
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
    | sym _ _ | symB _ _ | ignored _ => simp [Val.activeBorrowsMutData] at hu
  rw [List.mem_flatMap] at h; obtain ⟨w, hw, hwm⟩ := h
  have := hval w hwm
  have hle : w.countBorrowMut ℓ_b ≤ (vals.map (Val.countBorrowMut ℓ_b)).sum := by
    clear hwm this; induction vals with
    | nil => cases hw
    | cons x _ ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hw with rfl | hxs
      · omega
      · have := ih hxs; omega
  omega

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absPendingProjShrOutputs_pipeProjs_emp_dag {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} {R : List RegionVar} :
    ∀ {ps : List AbsProj},
      (∀ p ∈ ps, (∃ σ τ_s, p = .projBorrows σ τ_s R) ∨
        (∃ ℓ_r ρ' τ', p = .pendingProjBorrows ℓ_r (.refMut ρ' τ') R ∧ τ'.hasShrBorrows = Bool.false)) →
      iprop(emp) ⊢ absPendingProjShrOutputs (GF := GF) γt M ctx ps
  | [], _ => by dsimp only [absPendingProjShrOutputs]; exact .rfl
  | p :: _, hps => by
    have ih := absPendingProjShrOutputs_pipeProjs_emp_dag (γt := γt) (M := M) (ctx := ctx) (R := R)
      (fun q hq => hps q (.tail _ hq))
    rcases hps p (.head _) with ⟨σ, τ_s, rfl⟩ | ⟨ℓ_r, ρ', τ', rfl, hns⟩
    · exact ih
    · dsimp only [absPendingProjShrOutputs, pendingProjBorrowShrAtom]
      iintro _
      isplitl []
      · iintro %_ %_ %_ _; imodintro
        dsimp only [ProjResShr]
        rw [ProjResShrCore_refMut, LLBCSharp.Ty.hasRef_eq_false_of_hasShrBorrows_false hns]
        simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      · iapply ih; ipureintro; trivial

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjShrOutputs_pipeProjs_emp_of_noShrPipeSymB_dag
    {S : ShrCtx} {S_sym : SymCtx} {R_sub R_all : List RegionVar} {L : Loan → LLBC.Loan} :
    ∀ {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv_v : DataVal}
      {shr_full : ShrList} {bs : List (RegionVar × Loan × PosFrac)},
      SplitPendingArgOKDag R_all v τ = Bool.true →
      noShrPipeSymB R_sub v = Bool.true →
      SplitPendingValMatchDag R_all L S S_sym v τ v_tpl dv_v shr_full bs →
      (emp : IProp GF) ⊢ absProjShrOutputs γt S_sym (splitPendingByTyDag R_sub v τ).2.2 := by
  intro v τ v_tpl dv_v shr_full bs hsplit hno hm
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ =>
    simp only [splitPendingByTyDag, absProjShrOutputs]; exact .rfl
  | loanMut ℓ_r τ_r _ _ _ _ =>
    cases τ_r with
    | refMut _ _ =>
      dsimp only [splitPendingByTyDag]; split <;> simp [absProjShrOutputs]
    | _ => simp [splitPendingByTyDag, absProjShrOutputs]
  | borrowMut _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    dsimp only [splitPendingByTyDag]; split <;> exact ih hsplit.2 hno
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp [noShrPipeSymB] at hno
  | symB σ τ_s r dv hS _ hm_s htok =>
    dsimp only [splitPendingByTyDag]
    by_cases hc : τ_s.containsAnyRegion R_sub = Bool.true
    · simp only [hc, ↓reduceIte]
      have hok_sub : SplitPendingArgOK R_sub (.symB σ τ_s) τ_s = Bool.true := by
        simp [SplitPendingArgOK, hc]
      have hm_sub : SplitPendingValMatch R_sub L S S_sym (.symB σ τ_s) τ_s r.lv dv
          (if τ_s.containsAnyRegion R_sub then r.shrOrig else []) FracMap.empty :=
        .symB σ τ_s r dv hS (.inl hc) hm_s htok
      simpa [splitPendingByTy, hc] using
        absProjShrOutputs_pipeProjs_emp_of_noShrPipeSymB hok_sub hno hm_sub
    · simp [hc, absProjShrOutputs]
  | left _ _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    exact ih hsplit.2 hno
  | pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    simp only [noShrPipeSymB, Bool.and_eq_true] at hno
    dsimp only [splitPendingByTyDag]
    iintro Hemp
    iapply (absProjShrOutputs_append _ _).mpr
    isplitl [Hemp]
    · iapply (ih0 hsplit.1 hno.1); iexact Hemp
    · iapply (ih1 hsplit.2 hno.2); ipureintro; trivial

/-- Pipe projector residuals extracted from `outerNestedLoanValsDag R_all` for a target `R ⊆ R_all`. -/
def outerNestedLoanPipeOutputsDag (γt : LLBC.ThreadId) (R : List RegionVar)
    (table : List ((SlotKey × DataTy) × DataVal)) :
    List (Loan × Ty × LLBC.Val) → IProp GF
  | [] => iprop(emp)
  | (ℓ_r, τ_r, v_r) :: rest =>
      let head : IProp GF :=
        if τ_r.containsAnyRegion R then
          match giveBackDataTy? R τ_r with
          | some dty => ProjResMut γt R τ_r v_r (lookupSlotDataVal table (.pending ℓ_r R, dty))
          | none => iprop(emp)
        else iprop(emp)
      iprop(head ∗ outerNestedLoanPipeOutputsDag γt R table rest)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanPipeOutputsDag_append {γt : LLBC.ThreadId} {R : List RegionVar}
    {table : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {xs ys : List (Loan × Ty × LLBC.Val)},
      outerNestedLoanPipeOutputsDag (GF := GF) γt R table (xs ++ ys) ⊣⊢
        outerNestedLoanPipeOutputsDag γt R table xs ∗
        outerNestedLoanPipeOutputsDag γt R table ys
  | [], _ => BI.emp_sep.symm
  | (_, _, _) :: _, _ =>
    (BI.sep_congr_right (outerNestedLoanPipeOutputsDag_append (γt := γt) (R := R) (table := table))).trans
      BI.sep_assoc.symm

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanPipeOutputsDag_congr_table {γt : LLBC.ThreadId} {R : List RegionVar}
    {t₁ t₂ : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {xs : List (Loan × Ty × LLBC.Val)},
      (∀ q ∈ xs, q.2.1.containsAnyRegion R = Bool.true →
        ∀ dty, giveBackDataTy? R q.2.1 = some dty →
          lookupSlotDataVal t₁ (.pending q.1 R, dty) =
          lookupSlotDataVal t₂ (.pending q.1 R, dty)) →
      outerNestedLoanPipeOutputsDag (GF := GF) γt R t₁ xs ⊢
        outerNestedLoanPipeOutputsDag γt R t₂ xs
  | [], _ => .rfl
  | (ℓ_r, τ_r, v_r) :: xs, h => by
    have ih := outerNestedLoanPipeOutputsDag_congr_table (γt := γt) (R := R) (t₁ := t₁) (t₂ := t₂) (xs := xs)
      fun q hq hc dty hg => h q (.tail _ hq) hc dty hg
    dsimp only [outerNestedLoanPipeOutputsDag]
    by_cases hc : τ_r.containsAnyRegion R = Bool.true
    · simp only [hc, ↓reduceIte]
      cases hg : giveBackDataTy? R τ_r with
      | none => exact BI.sep_mono .rfl ih
      | some dty =>
        dsimp only
        rw [h (ℓ_r, τ_r, v_r) (.head _) hc dty hg]
        exact BI.sep_mono .rfl ih
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact BI.sep_mono .rfl ih

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absProjMutOutputs_eq_emp_of_filterMap_nil {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      ps.filterMap AbsProj.projBorrowsSlotData? = [] →
      (∀ p ∈ ps, (∃ σ τ_s R, p = .projBorrows σ τ_s R) ∨ (∃ ℓ_r τ_r R, p = .pendingProjBorrows ℓ_r τ_r R)) →
      absProjMutOutputs (GF := GF) γt S_sym ps [] = iprop(emp)
  | [], _, _ => rfl
  | p :: _, hfm, hps => by
    rcases hps p (.head _) with ⟨σ, τ_s, R, rfl⟩ | ⟨ℓ_r, τ_r, R, rfl⟩
    · simp only [List.filterMap_cons, AbsProj.projBorrowsSlotData?] at hfm
      cases hg : giveBackDataTy? R τ_s with
      | none =>
        simp only [hg, Option.map_none] at hfm
        simp only [absProjMutOutputs, hg]
        exact absProjMutOutputs_eq_emp_of_filterMap_nil hfm fun q hq => hps q (.tail _ hq)
      | some dty => simp [hg] at hfm
    · simp only [List.filterMap_cons] at hfm
      simp only [absProjMutOutputs]
      exact absProjMutOutputs_eq_emp_of_filterMap_nil hfm fun q hq => hps q (.tail _ hq)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem splitPending_none_outputs_emp_dag {R_sub R_all : List RegionVar} {L : Loan → LLBC.Loan}
    {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList},
      SplitPendingArgOKDag R_all v τ = Bool.true →
      OuterLoansMatchDag R_all L S_sym v τ v_tpl v_full shr_full →
      giveBackDataTy? R_sub τ = none →
      (splitPendingByTyDag R_sub v τ).2.1.flatMap activeBorrowMutTys = [] ∧
      (splitPendingByTyDag R_sub v τ).2.1.flatMap Val.activeBorrowsMutData = [] ∧
      ((splitPendingByTyDag R_sub v τ).2.2.filterMap AbsProj.projBorrowsSlotData?) = [] ∧
      (∀ q ∈ outerNestedLoanValsDag R_all v τ v_full, giveBackDataTy? R_sub q.2.1 = none) := by
  intro v τ v_tpl v_full shr_full hsplit ho hnone
  induction ho with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ =>
    simp [splitPendingByTyDag, outerNestedLoanValsDag]
  | borrowShr _ _ ρ' _ _ _ _ _ _ _ _ =>
    dsimp only [splitPendingByTyDag, outerNestedLoanValsDag]
    by_cases hmem : R_sub.contains ρ' = Bool.true
    · simp only [hmem, ↓reduceIte]
      simp [activeBorrowMutTys, Val.activeBorrowsMutData]
    · simp only [Bool.eq_false_iff.mpr hmem, Bool.false_eq_true, ↓reduceIte]
      simp
  | symB σ τ_s _ _ _ =>
    dsimp only [splitPendingByTyDag, outerNestedLoanValsDag]
    by_cases hc : τ_s.containsAnyRegion R_sub = Bool.true
    · simp [hc, AbsProj.projBorrowsSlotData?, hnone]
    · simp [hc]
  | loanMut ℓ_r τ_r _ v_f _ hok _ _ =>
    have hvals : (splitPendingByTyDag R_sub (.loanMut ℓ_r τ_r) τ_r).2.1 = [] := by
      cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
      split <;> rfl
    have hfm : ((splitPendingByTyDag R_sub (.loanMut ℓ_r τ_r) τ_r).2.2.filterMap
        AbsProj.projBorrowsSlotData?) = [] := by
      cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
      split <;> simp [AbsProj.projBorrowsSlotData?]
    refine ⟨by simp [hvals], by simp [hvals], hfm, fun q hq => ?_⟩
    cases τ_r with
    | refMut ρ' τ' =>
      dsimp only [outerNestedLoanValsDag] at hq
      split at hq
      · simp only [List.mem_singleton] at hq; subst hq; exact hnone
      · cases hq
    | _ => simp [outerNestedLoanValsDag] at hq
  | borrowMut ℓ_b ρ' w τ' _ w_full _ hmemAll _ _ ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    dsimp only [giveBackDataTy?] at hnone
    by_cases hmem : R_sub.contains ρ' = Bool.true
    · rw [hmem] at hnone; cases hnone
    · have hnf : R_sub.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hmem
      rw [hnf] at hnone
      obtain ⟨h1a, h1b, h2, h3⟩ := ih hsplit.2 hnone
      refine ⟨by dsimp only [splitPendingByTyDag]; rw [hnf]; exact h1a,
        by dsimp only [splitPendingByTyDag]; rw [hnf]; exact h1b,
        by dsimp only [splitPendingByTyDag]; rw [hnf]; exact h2, fun q hq => ?_⟩
      dsimp only [outerNestedLoanValsDag] at hq
      rw [hmemAll] at hq; simp only [↓reduceIte] at hq
      exact h3 q hq
  | left _ _ τ₀ τ₁ _ _ _ _ _ _ ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    dsimp only [giveBackDataTy?] at hnone
    cases hg0 : giveBackDataTy? R_sub τ₀ <;> cases hg1 : giveBackDataTy? R_sub τ₁ <;> simp [hg0, hg1] at hnone
    exact ih hsplit.2 hg0
  | right _ _ τ₀ τ₁ _ _ _ _ _ _ ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    dsimp only [giveBackDataTy?] at hnone
    cases hg0 : giveBackDataTy? R_sub τ₀ <;> cases hg1 : giveBackDataTy? R_sub τ₁ <;> simp [hg0, hg1] at hnone
    exact ih hsplit.2 hg1
  | pair _ _ τ₀ τ₁ _ _ _ _ _ _ _ _ ih0 ih1 =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    dsimp only [giveBackDataTy?] at hnone
    cases hg0 : giveBackDataTy? R_sub τ₀ <;> cases hg1 : giveBackDataTy? R_sub τ₁ <;>
      simp [combinePairBackTy, hg0, hg1] at hnone
    obtain ⟨ha1a, ha1b, ha2, ha3⟩ := ih0 hsplit.1 hg0
    obtain ⟨hb1a, hb1b, hb2, hb3⟩ := ih1 hsplit.2 hg1
    refine ⟨by simp [splitPendingByTyDag, List.flatMap_append, ha1a, hb1a],
      by simp [splitPendingByTyDag, List.flatMap_append, ha1b, hb1b],
      by simp [splitPendingByTyDag, List.filterMap_append, ha2, hb2], fun q hq => ?_⟩
    simp only [outerNestedLoanValsDag, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ha3 q hq
    · exact hb3 q hq

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanValsDag_containsAnyRegion_false {R_sub R_all : List RegionVar}
    {L : Loan → LLBC.Loan} {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList},
      OuterLoansMatchDag R_all L S_sym v τ v_tpl v_full shr_full →
      τ.containsAnyRegion R_sub = Bool.false →
      ∀ q ∈ outerNestedLoanValsDag R_all v τ v_full, q.2.1.containsAnyRegion R_sub = Bool.false := by
  intro v τ v_tpl v_full shr_full ho hc q hq
  induction ho with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | symB _ _ _ _ _
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ =>
    simp [outerNestedLoanValsDag] at hq
  | loanMut ℓ_r τ_r _ _ _ _ _ _ =>
    cases τ_r with
    | refMut ρ' τ' =>
      dsimp only [outerNestedLoanValsDag] at hq; split at hq
      · simp only [List.mem_singleton] at hq; subst hq; exact hc
      · cases hq
    | _ => simp [outerNestedLoanValsDag] at hq
  | borrowMut _ ρ' w τ' _ w_full _ hmemAll _ _ ih =>
    have hc' : τ'.containsAnyRegion R_sub = Bool.false := Bool.eq_false_iff.mpr fun h => by
      simp only [Ty.containsAnyRegion, List.any_eq_true] at h
      obtain ⟨ρ, hρ, hc_in⟩ := h
      have hc'' : (Ty.refMut ρ' τ').containsAnyRegion R_sub = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ, hρ, by simp [Ty.containsRegion, hc_in]⟩
      rw [hc''] at hc; cases hc
    dsimp only [outerNestedLoanValsDag] at hq
    rw [hmemAll] at hq; simp only [↓reduceIte] at hq
    exact ih hc' hq
  | left _ _ τ₀ τ₁ _ _ _ _ _ _ ih =>
    have hc' : τ₀.containsAnyRegion R_sub = Bool.false := Bool.eq_false_iff.mpr fun h => by
      simp only [Ty.containsAnyRegion, List.any_eq_true] at h
      obtain ⟨ρ, hρ, hc_in⟩ := h
      have hc'' : (Ty.sum τ₀ τ₁).containsAnyRegion R_sub = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ, hρ, by simp [Ty.containsRegion, hc_in]⟩
      rw [hc''] at hc; cases hc
    exact ih hc' hq
  | right _ _ τ₀ τ₁ _ _ _ _ _ _ ih =>
    have hc' : τ₁.containsAnyRegion R_sub = Bool.false := Bool.eq_false_iff.mpr fun h => by
      simp only [Ty.containsAnyRegion, List.any_eq_true] at h
      obtain ⟨ρ, hρ, hc_in⟩ := h
      have hc'' : (Ty.sum τ₀ τ₁).containsAnyRegion R_sub = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ, hρ, by simp [Ty.containsRegion, hc_in]⟩
      rw [hc''] at hc; cases hc
    exact ih hc' hq
  | pair _ _ τ₀ τ₁ _ _ _ _ _ _ _ _ ih0 ih1 =>
    have hc0 : τ₀.containsAnyRegion R_sub = Bool.false := Bool.eq_false_iff.mpr fun h => by
      simp only [Ty.containsAnyRegion, List.any_eq_true] at h
      obtain ⟨ρ, hρ, hc_in⟩ := h
      have hc'' : (Ty.pair τ₀ τ₁).containsAnyRegion R_sub = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ, hρ, by simp [Ty.containsRegion, hc_in]⟩
      rw [hc''] at hc; cases hc
    have hc1 : τ₁.containsAnyRegion R_sub = Bool.false := Bool.eq_false_iff.mpr fun h => by
      simp only [Ty.containsAnyRegion, List.any_eq_true] at h
      obtain ⟨ρ, hρ, hc_in⟩ := h
      have hc'' : (Ty.pair τ₀ τ₁).containsAnyRegion R_sub = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ, hρ, by simp [Ty.containsRegion, hc_in]⟩
      rw [hc''] at hc; cases hc
    simp only [outerNestedLoanValsDag, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ih0 hc0 hq
    · exact ih1 hc1 hq

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanPipeOutputsDag_none_emp {γt : LLBC.ThreadId} {R : List RegionVar}
    {table : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {xs : List (Loan × Ty × LLBC.Val)},
      (∀ q ∈ xs, q.2.1.containsAnyRegion R = Bool.false ∨ giveBackDataTy? R q.2.1 = none) →
      (emp : IProp GF) ⊢ outerNestedLoanPipeOutputsDag (GF := GF) γt R table xs
  | [], _ => by dsimp only [outerNestedLoanPipeOutputsDag]; exact .rfl
  | (ℓ_r, τ_r, v_r) :: xs, h => by
    have ih := outerNestedLoanPipeOutputsDag_none_emp (γt := γt) (R := R) (table := table)
      fun q hq => h q (.tail _ hq)
    dsimp only [outerNestedLoanPipeOutputsDag]
    iintro _
    isplitl []
    · rcases h (ℓ_r, τ_r, v_r) (.head _) with hc | hg
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
      · by_cases hct : τ_r.containsAnyRegion R = Bool.true
        · simp only [hct, ↓reduceIte, hg]; ipureintro; trivial
        · simp only [hct, Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
    · iapply ih; ipureintro; trivial

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pipeResolvedOutTableDag_keys_props {R_sub R_all : List RegionVar} {dv : DataVal}
    {v : Val} {τ : Ty} {q : (SlotKey × DataTy) × DataVal}
    (hsplit : SplitPendingArgOKDag R_all v τ = Bool.true)
    (hq : q ∈ pipeResolvedOutTableDag R_sub dv v τ) :
    (∃ ℓ_b τ', q.1 = (.loan ℓ_b, eraseTyData τ') ∧ 1 ≤ v.countBorrowMut ℓ_b) ∨
    (∃ σ τ_s dty, q.1 = (.symProj σ R_sub, dty) ∧ AbsProj.projBorrows σ τ_s R_sub ∈ (splitPendingByTyDag R_sub v τ).2.2) ∨
    (∃ ℓ_r ρ' τ' dty, q.1 = (.pending ℓ_r R_sub, dty) ∧
      AbsProj.pendingProjBorrows ℓ_r (.refMut ρ' τ') R_sub ∈ (splitPendingByTyDag R_sub v τ).2.2) := by
  induction v generalizing τ dv with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOKDag] at hsplit <;> simp [pipeResolvedOutTableDag] at hq
  | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOKDag] at hsplit; simp [pipeResolvedOutTableDag] at hq
  | borrowShr _ _ => cases τ <;> simp [pipeResolvedOutTableDag] at hq
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOKDag] at hsplit
  | sym _ _ => simp [pipeResolvedOutTableDag] at hq
  | symB σ τ_s =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    dsimp only [pipeResolvedOutTableDag, splitPendingByTyDag] at hq ⊢
    split at hq
    · rename_i hc
      cases hg : giveBackDataTyDag? R_sub τ_s <;> simp [hg] at hq
      subst hq
      exact .inr (.inl ⟨σ, τ_s, _, rfl, by simp [hc]⟩)
    · cases hq
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    cases τ_r with
    | refMut ρ' τ' =>
      dsimp only [pipeResolvedOutTableDag, splitPendingByTyDag] at hq ⊢
      split at hq
      · rename_i hc
        cases hg : giveBackDataTyDag? R_sub (.refMut ρ' τ') <;> simp [hg] at hq
        subst hq
        exact .inr (.inr ⟨ℓ_r, ρ', τ', _, rfl, by simp [hc]⟩)
      · cases hq
    | _ => simp [pipeResolvedOutTableDag] at hq
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      dsimp only [pipeResolvedOutTableDag, splitPendingByTyDag] at hq ⊢
      by_cases hmem : R_sub.contains ρ' = Bool.true
      · simp only [hmem, ↓reduceIte, List.mem_singleton] at hq
        subst hq
        exact .inl ⟨ℓ_b, τ', rfl, by simp [Val.countBorrowMut]⟩
      · have hnf : R_sub.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hmem
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hq ⊢
        rcases ih hsplit.2 hq with ⟨ℓ', τ'', hq1, hc⟩ | ⟨σ, τ_s, dty, hq1, hp⟩ | ⟨ℓ_r, ρ'', τ'', dty, hq1, hp⟩
        · exact .inl ⟨ℓ', τ'', hq1, by simp [Val.countBorrowMut]; omega⟩
        · exact .inr (.inl ⟨σ, τ_s, dty, hq1, hp⟩)
        · exact .inr (.inr ⟨ℓ_r, ρ'', τ'', dty, hq1, hp⟩)
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      dsimp only [pipeResolvedOutTableDag, splitPendingByTyDag] at hq ⊢
      split at hq
      · rcases ih hsplit.2 hq with ⟨ℓ_b, τ', hq1, hc⟩ | ⟨σ, τ_s, dty, hq1, hp⟩ | ⟨ℓ_r, ρ', τ', dty, hq1, hp⟩
        · exact .inl ⟨ℓ_b, τ', hq1, by simpa [Val.countBorrowMut] using hc⟩
        · exact .inr (.inl ⟨σ, τ_s, dty, hq1, hp⟩)
        · exact .inr (.inr ⟨ℓ_r, ρ', τ', dty, hq1, hp⟩)
      · cases hq
    | _ => simp [SplitPendingArgOKDag] at hsplit
  | pair v₀ v₁ ih0 ih1 =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      dsimp only [pipeResolvedOutTableDag, splitPendingByTyDag] at hq ⊢
      split at hq
      · rcases List.mem_append.mp hq with hq0 | hq1
        · rcases ih0 hsplit.1 hq0 with ⟨ℓ_b, τ', hq1, hc⟩ | ⟨σ, τ_s, dty, hq1, hp⟩ | ⟨ℓ_r, ρ', τ', dty, hq1, hp⟩
          · exact .inl ⟨ℓ_b, τ', hq1, by simp [Val.countBorrowMut]; omega⟩
          · exact .inr (.inl ⟨σ, τ_s, dty, hq1, List.mem_append_left _ hp⟩)
          · exact .inr (.inr ⟨ℓ_r, ρ', τ', dty, hq1, List.mem_append_left _ hp⟩)
        · rcases ih1 hsplit.2 hq1 with ⟨ℓ_b, τ', hq1, hc⟩ | ⟨σ, τ_s, dty, hq1, hp⟩ | ⟨ℓ_r, ρ', τ', dty, hq1, hp⟩
          · exact .inl ⟨ℓ_b, τ', hq1, by simp [Val.countBorrowMut]; omega⟩
          · exact .inr (.inl ⟨σ, τ_s, dty, hq1, List.mem_append_right _ hp⟩)
          · exact .inr (.inr ⟨ℓ_r, ρ', τ', dty, hq1, List.mem_append_right _ hp⟩)
      · rcases ih0 hsplit.1 hq with ⟨ℓ_b, τ', hq1, hc⟩ | ⟨σ, τ_s, dty, hq1, hp⟩ | ⟨ℓ_r, ρ', τ', dty, hq1, hp⟩
        · exact .inl ⟨ℓ_b, τ', hq1, by simp [Val.countBorrowMut]; omega⟩
        · exact .inr (.inl ⟨σ, τ_s, dty, hq1, List.mem_append_left _ hp⟩)
        · exact .inr (.inr ⟨ℓ_r, ρ', τ', dty, hq1, List.mem_append_left _ hp⟩)
      · rcases ih1 hsplit.2 hq with ⟨ℓ_b, τ', hq1, hc⟩ | ⟨σ, τ_s, dty, hq1, hp⟩ | ⟨ℓ_r, ρ', τ', dty, hq1, hp⟩
        · exact .inl ⟨ℓ_b, τ', hq1, by simp [Val.countBorrowMut]; omega⟩
        · exact .inr (.inl ⟨σ, τ_s, dty, hq1, List.mem_append_right _ hp⟩)
        · exact .inr (.inr ⟨ℓ_r, ρ', τ', dty, hq1, List.mem_append_right _ hp⟩)
      · cases hq
    | _ => simp [SplitPendingArgOKDag] at hsplit

theorem pipeVals_borrows_count_pos_dag {R_sub R_all : List RegionVar}
    (hsub : ∀ ρ ∈ R_sub, ρ ∈ R_all) :
    ∀ {v : Val} {τ : Ty} {w : Val},
      SplitPendingArgOKDag R_all v τ = Bool.true →
      SplitPendingTargetNoOverlap R_sub v τ = Bool.true →
      w ∈ (splitPendingByTyDag R_sub v τ).2.1 →
      ∀ ℓ_b dty, (ℓ_b, dty) ∈ w.activeBorrowsMutData → 1 ≤ v.countBorrowMut ℓ_b := by
  intro v τ w hsplit hnov hw ℓ_b dty hm
  rcases ((splitPendingByTyDag_sub_props hsub hsplit hnov).1 w hw).1 with ⟨ℓ₀, τ₀, rfl, _, _, hc_pos⟩ | ⟨_, _, rfl⟩
  · simp only [Val.activeBorrowsMutData, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, _⟩ := hm; exact hc_pos
  · simp [Val.activeBorrowsMutData] at hm

private theorem nestedCountSym_pos_of_mem_valAllSymBs :
    ∀ {v : Val} {σ : SymId}, σ ∈ valAllSymBs v → 1 ≤ nestedCountSym σ v
  | .symB σ' _, σ, h => by
    simp only [valAllSymBs, List.mem_singleton] at h; subst h; simp [nestedCountSym]
  | .left w _, σ, h | .right w _, σ, h | .borrowMut _ w, σ, h | .loanShr _ w, σ, h =>
    nestedCountSym_pos_of_mem_valAllSymBs (v := w) h
  | .pair a b, σ, h => by
    simp only [valAllSymBs, List.mem_append] at h; simp only [nestedCountSym]
    rcases h with h | h
    · have := nestedCountSym_pos_of_mem_valAllSymBs (v := a) h; omega
    · have := nestedCountSym_pos_of_mem_valAllSymBs (v := b) h; omega
  | .lit _, _, h | .rawPtr _ _ _, _, h | .bot _, _, h | .loanMut _ _, _, h
  | .borrowShr _ _, _, h | .borrowRes _ _, _, h | .sym _ _, _, h | .ignored _, _, h => by cases h

private theorem outerNestedLoanValsDag_loanMut_count_pos {R_all : List RegionVar}
    {L : Loan → LLBC.Loan} {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList} {q : Loan × Ty × LLBC.Val},
      OuterLoansMatchDag R_all L S_sym v τ v_tpl v_full shr_full →
      q ∈ outerNestedLoanValsDag R_all v τ v_full →
      1 ≤ v.countLoanMut q.1 := by
  intro v τ v_tpl v_full shr_full q ho hq
  induction ho with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | symB _ _ _ _ _
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ =>
    simp [outerNestedLoanValsDag] at hq
  | loanMut ℓ_r τ_r _ _ _ _ _ _ =>
    cases τ_r with
    | refMut _ _ =>
      dsimp only [outerNestedLoanValsDag] at hq; split at hq
      · simp only [List.mem_singleton] at hq; subst hq; simp [Val.countLoanMut]
      · cases hq
    | _ => simp [outerNestedLoanValsDag] at hq
  | borrowMut _ _ _ _ _ _ _ hmemAll _ _ ih =>
    dsimp only [outerNestedLoanValsDag] at hq
    rw [hmemAll] at hq; simp only [↓reduceIte] at hq
    exact ih hq
  | left _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ ih =>
    exact ih hq
  | pair _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 =>
    simp only [outerNestedLoanValsDag, List.mem_append] at hq; simp only [Val.countLoanMut]
    rcases hq with hq | hq
    · have := ih0 hq; omega
    · have := ih1 hq; omega

private theorem pair_pipeResolved_disjoint_dag {R_sub R_all : List RegionVar} {v₀ v₁ : Val} {τ₀ τ₁ : Ty}
    {o : DataVal} (hsub : ∀ ρ ∈ R_sub, ρ ∈ R_all)
    (hsplit₀ : SplitPendingArgOKDag R_all v₀ τ₀ = Bool.true)
    (hsplit₁ : SplitPendingArgOKDag R_all v₁ τ₁ = Bool.true)
    (hnov₀ : SplitPendingTargetNoOverlap R_sub v₀ τ₀ = Bool.true)
    (hnov₁ : SplitPendingTargetNoOverlap R_sub v₁ τ₁ = Bool.true)
    (hub : ∀ ℓ_b, v₀.countBorrowMut ℓ_b + v₁.countBorrowMut ℓ_b ≤ 1)
    (hus : ∀ σ, nestedCountSym σ v₀ + nestedCountSym σ v₁ ≤ 1)
    (hul : ∀ ℓ_r, v₀.countLoanMut ℓ_r + v₁.countLoanMut ℓ_r ≤ 1) :
    ∀ (q : (SlotKey × DataTy) × DataVal) (a : SlotKey × DataTy),
      q ∈ pipeResolvedOutTableDag R_sub o v₀ τ₀ →
      (a ∈ (((splitPendingByTyDag R_sub v₁ τ₁).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))) ∨
       a ∈ ((splitPendingByTyDag R_sub v₁ τ₁).2.2.filterMap AbsProj.projBorrowsSlotData?) ∨
       a ∈ ((splitPendingByTyDag R_sub v₁ τ₁).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?)) →
      q.1.1 ≠ a.1 := by
  intro q a hq ha he
  rcases ha with ha | ha | ha
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp ha
    rw [List.mem_flatMap] at hp; obtain ⟨w, hw, hwm⟩ := hp
    have hc1 := pipeVals_borrows_count_pos_dag hsub hsplit₁ hnov₁ hw p.1 p.2 hwm
    rcases pipeResolvedOutTableDag_keys_props hsplit₀ hq with
      ⟨ℓ', _, hq1, hc0⟩ | ⟨_, _, _, hq1, _⟩ | ⟨_, _, _, _, hq1, _⟩
    · have hSlot : SlotKey.loan ℓ' = SlotKey.loan p.1 :=
        (congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst hpe).symm)
      cases hSlot
      have := hub p.1; omega
    · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst hpe).symm))
    · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst hpe).symm))
  · rw [List.mem_filterMap] at ha; obtain ⟨r, hr, hrq⟩ := ha
    rcases (splitPendingByTyDag_sub_props hsub hsplit₁ hnov₁).2 r hr with
      ⟨σ, τ_s, rfl, _, hmemS1, _⟩ | ⟨_, _, rfl, _⟩
    · simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hrq
      obtain ⟨_, _, ha1⟩ := hrq
      have hc1 := nestedCountSym_pos_of_mem_valAllSymBs hmemS1
      rcases pipeResolvedOutTableDag_keys_props hsplit₀ hq with
        ⟨_, _, hq1, _⟩ | ⟨σ', _, _, hq1, hr0⟩ | ⟨_, _, _, _, hq1, _⟩
      · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm))
      · have hSlot : SlotKey.symProj σ' R_sub = SlotKey.symProj σ R_sub :=
          (congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm)
        cases hSlot
        rcases (splitPendingByTyDag_sub_props hsub hsplit₀ hnov₀).2 _ hr0 with
          ⟨_, _, heq0, _, hmemS0, _⟩ | ⟨_, _, heq0, _⟩
        · cases heq0
          have hc0 := nestedCountSym_pos_of_mem_valAllSymBs hmemS0
          have := hus σ; omega
        · cases heq0
      · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm))
    · simp [AbsProj.projBorrowsSlotData?] at hrq
  · rw [List.mem_filterMap] at ha; obtain ⟨r, hr, hrq⟩ := ha
    rcases (splitPendingByTyDag_sub_props hsub hsplit₁ hnov₁).2 r hr with
      ⟨_, _, rfl, _⟩ | ⟨ℓ_r, τ_r, rfl, _, _, _, _, hc1⟩
    · simp [AbsProj.pendingProjBorrowsSlotData?] at hrq
    · simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hrq
      obtain ⟨_, _, ha1⟩ := hrq
      rcases pipeResolvedOutTableDag_keys_props hsplit₀ hq with
        ⟨_, _, hq1, _⟩ | ⟨_, _, _, hq1, _⟩ | ⟨ℓ', _, _, _, hq1, hr0⟩
      · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm))
      · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm))
      · have hSlot : SlotKey.pending ℓ' R_sub = SlotKey.pending ℓ_r R_sub :=
          (congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm)
        cases hSlot
        rcases (splitPendingByTyDag_sub_props hsub hsplit₀ hnov₀).2 _ hr0 with
          ⟨_, _, heq0, _⟩ | ⟨_, _, heq0, _, _, _, _, hc0⟩
        · cases heq0
        · cases heq0; have := hul ℓ_r; omega

private theorem projResMut_pair_eq (γt : LLBC.ThreadId) (R : List RegionVar)
    (τ₀ τ₁ : Ty) (v₀ v₁ : LLBC.Val) (gb : DataVal) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair v₀ v₁) gb =
      match giveBackDataTy? R τ₀, giveBackDataTy? R τ₁ with
      | none, none => iprop(⌜gb = .lit .unit⌝)
      | some _, none => ProjResMut γt R τ₀ v₀ gb
      | none, some _ => ProjResMut γt R τ₁ v₁ gb
      | some _, some _ =>
        match gb with
        | .pair gb₀ gb₁ => iprop(ProjResMut γt R τ₀ v₀ gb₀ ∗ ProjResMut γt R τ₁ v₁ gb₁)
        | _ => iprop(False) := by
  conv => lhs; unfold ProjResMut
  dsimp only
  cases giveBackDataTy? R τ₀ <;> cases giveBackDataTy? R τ₁ <;> try rfl
  cases gb <;> rfl

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem noShrAdtIn_mono {R₁ R₂ : List RegionVar}
    (hsub : ∀ ρ ∈ R₁, ρ ∈ R₂) :
    ∀ {τ : Ty}, noShrAdtIn R₂ τ = Bool.true → noShrAdtIn R₁ τ = Bool.true := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ => intro _; rfl
  | ref _ _ ih | refMut _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro h
    simp only [noShrAdtIn, Bool.and_eq_true] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  | adt s =>
    intro h
    simp only [noShrAdtIn, List.all_eq_true] at h ⊢
    intro idx hidx
    have hi := h idx hidx
    cases ha : s.regionArgs[idx]? with
    | none => simp
    | some ρ =>
      cases hb : s.regionBackModels[idx]? with
      | none => simp
      | some m =>
        cases m with
        | some _ => simp
        | none =>
          simp only [ha, hb, Bool.not_eq_true'] at hi ⊢
          exact Bool.eq_false_iff.mpr fun hmem =>
            Bool.eq_false_iff.mp hi (List.contains_iff_mem.mpr (hsub ρ (List.contains_iff_mem.mp hmem)))

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem adtShrBackIdxs_empty_of_noShrAdtIn {R : List RegionVar} {s : LLBC.AdtSpec}
    (h : noShrAdtIn R (.adt s) = Bool.true) :
    (adtShrBackIdxs R s).isEmpty = Bool.true := by
  simp only [noShrAdtIn, List.all_eq_true] at h
  have hnil : adtShrBackIdxs R s = [] := by
    rw [adtShrBackIdxs, List.filter_eq_nil_iff]
    intro idx hidx
    have hi := h idx hidx
    cases ha : s.regionArgs[idx]? with
    | none => simp
    | some ρ =>
      cases hb : s.regionBackModels[idx]? with
      | none => simp
      | some m =>
        cases m with
        | some _ => simp
        | none =>
          simp only [ha, hb, Bool.not_eq_true'] at hi
          intro hmem; dsimp only at hmem; rw [hmem] at hi; cases hi
  simp only [hnil, List.isEmpty_nil]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ProjResShrCore_false_eq_true_of_noShrAdtIn
    {γt : LLBC.ThreadId} {R : List RegionVar} :
    ∀ (shr : ShrList) (τ : Ty) (v_llbc : LLBC.Val),
      noShrAdtIn R τ = Bool.true →
      ProjResShrCore (GF := GF) Bool.false γt R shr τ v_llbc =
        ProjResShrCore (GF := GF) Bool.true γt R shr τ v_llbc
  | shr, .bool, v_llbc, _ => by rw [ProjResShrCore_bool, ProjResShrCore_bool]
  | shr, .int, v_llbc, _ => by rw [ProjResShrCore_int, ProjResShrCore_int]
  | shr, .unit, v_llbc, _ => by rw [ProjResShrCore_unit, ProjResShrCore_unit]
  | shr, .rawPtr τ, v_llbc, _ => by rw [ProjResShrCore_rawPtr, ProjResShrCore_rawPtr]
  | shr, .unsafeCell τ, v_llbc, _ => by rw [ProjResShrCore_unsafeCell, ProjResShrCore_unsafeCell]
  | shr, .ref ρ τ', v_llbc, _ => by
      conv => lhs; unfold ProjResShrCore
      conv => rhs; unfold ProjResShrCore
  | shr, .refMut ρ τ', v_llbc, _ => by
      conv => lhs; unfold ProjResShrCore
      conv => rhs; unfold ProjResShrCore
  | shr, .adt s, v_llbc, h => by
      conv => lhs; unfold ProjResShrCore
      conv => rhs; unfold ProjResShrCore
      simp [adtShrBackIdxs_empty_of_noShrAdtIn h]
  | shr, .sum τ₀ τ₁, v_llbc, h => by
      simp only [noShrAdtIn, Bool.and_eq_true] at h
      cases v_llbc
      case left v₀ _ =>
        rw [ProjResShrCore_sum_left, ProjResShrCore_sum_left]
        exact ProjResShrCore_false_eq_true_of_noShrAdtIn shr τ₀ v₀ h.1
      case right v₁ _ =>
        rw [ProjResShrCore_sum_right, ProjResShrCore_sum_right]
        exact ProjResShrCore_false_eq_true_of_noShrAdtIn shr τ₁ v₁ h.2
      all_goals
        conv => lhs; unfold ProjResShrCore
        conv => rhs; unfold ProjResShrCore
  | shr, .pair τ₀ τ₁, v_llbc, h => by
      simp only [noShrAdtIn, Bool.and_eq_true] at h
      cases v_llbc
      case pair v₀ v₁ =>
        rw [ProjResShrCore_pair, ProjResShrCore_pair]
        cases hsp : splitShrFor τ₀ v₀ shr with
        | none => rfl
        | some p =>
          rcases p with ⟨shr₀, shr₁⟩
          dsimp only
          rw [ProjResShrCore_false_eq_true_of_noShrAdtIn shr₀ τ₀ v₀ h.1,
              ProjResShrCore_false_eq_true_of_noShrAdtIn shr₁ τ₁ v₁ h.2]
      all_goals
        conv => lhs; unfold ProjResShrCore
        conv => rhs; unfold ProjResShrCore
termination_by shr τ _ => (shr.length, sizeOf τ)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · have hsp' := splitShrListFor_eq_some_append _ hsp
    have hle₀ : shr₀.length ≤ shr.length := by rw [← hsp'.1]; simp
    rcases Nat.lt_or_eq_of_le hle₀ with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · have hsp' := splitShrListFor_eq_some_append _ hsp
    rcases Nat.lt_or_eq_of_le hsp'.2 with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (by simp [sizeOf]; omega)

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem symTyMatchesOwn_splitShrFor_of_hasRef_false_dag :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal} (xs : ShrList),
      SymTyMatchesOwn τ v hv → τ.hasRef = Bool.false →
      splitShrFor τ v xs = some ([], xs) := by
  intro τ v hv xs hm hno
  induction hm generalizing xs with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ _ _ _ => simp
  | ref _ => simp [LLBCSharp.Ty.hasRef] at hno
  | refMut =>
    simp only [LLBCSharp.Ty.hasRef] at hno
    exact splitShrListFor_refMut_of_false _ _ hno _ xs
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
    have h0 := ih₀ xs hno.1
    have h1 := ih₁ xs hno.2
    dsimp only [splitShrFor] at h0 h1 ⊢
    rw [splitShrListFor_pair, h0]; dsimp only; rw [h1]; rfl
  | left _ _ ih =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
    dsimp only [splitShrFor]; rw [splitShrListFor_sum_left]; exact ih xs hno.1
  | right _ _ ih =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
    dsimp only [splitShrFor]; rw [splitShrListFor_sum_right]; exact ih xs hno.2

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerLoansMatchDag_shr_splitShrFor
    {L : Loan → LLBC.Loan} {R : List RegionVar} {S : ShrCtx} {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {dv_v : DataVal}
      {shr : ShrList} {bs : List (RegionVar × Loan × PosFrac)},
      SplitPendingArgOKDag R v τ = Bool.true →
      SplitPendingValMatchDag R L S S_sym v τ v_tpl dv_v shr bs →
      OuterLoansMatchDag R L S_sym v τ v_tpl v_full shr →
      ∀ (shr₁ : ShrList),
        splitShrFor τ v_full (shr ++ shr₁) = some (shr, shr₁) := by
  intro v τ v_tpl v_full dv_v shr bs hsplit hm ho shr₁
  induction ho generalizing dv_v bs shr₁ with
  | bool _ | int _ | unit | rawPtr _ _ _ _ => simp [splitShrFor]
  | sym _ τ_s v_llbc _ hb hp =>
    simp only [List.nil_append]
    exact symTyMatchesOwn_splitShrFor_of_hasRef_false_dag shr₁ (.of_ownPlainValTy hp)
      (LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hb)
  | loanMut _ τ_r _ v_f dv_r hok _ hmatch =>
    simp only [List.nil_append]
    rcases hok with hb0 | ⟨ρ', τ', rfl, _, _, _, hns⟩
    · exact symTyMatchesOwn_splitShrFor_of_hasRef_false_dag shr₁ hmatch
        (LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hb0)
    · exact symTyMatchesOwn_splitShrFor_of_hasRef_false_dag shr₁ hmatch
        (LLBCSharp.Ty.hasRef_eq_false_of_hasShrBorrows_false hns)
  | borrowMut ℓ_b ρ' w τ' w_tpl w_full shr_w _ _ ho_w ih =>
    cases hm with
    | borrowMut _ _ _ _ _ _ _ _ _ _ hm_w =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      by_cases hhr : τ'.hasRef = Bool.true
      · dsimp only [splitShrFor]
        rw [splitShrListFor_refMut_borrowMut, hhr]
        simp only [↓reduceIte]
        exact ih hsplit.2 hm_w shr₁
      · have hhf : τ'.hasRef = Bool.false := Bool.eq_false_iff.mpr hhr
        have ⟨hnil, _⟩ := splitPendingValMatchDag_shr_bs_nil_of_hasRef_false hm_w hhf
        subst hnil
        simp only [List.nil_append]
        exact splitShrListFor_refMut_of_false _ ρ' hhf _ shr₁
  | borrowShr ℓ_s τ_v ρ' τ' q u_pl hv_s _ hhref _ _ =>
    dsimp only [splitShrFor]
    rw [List.cons_append, List.nil_append, splitShrListFor_ref_borrowShr_cons]
    simp [hhref]
  | symB σ τ_s r hS _ =>
    have ⟨r', hS', hm', htok⟩ : ∃ r', S_sym σ = some r' ∧
        SymTyMatchesOwn τ_s r'.lv dv_v ∧ SymShrTokMatch r'.shrOrig (symShrLeaves τ_s r'.lv dv_v) := by
      generalize r.lv = u at hm
      generalize (if τ_s.containsAnyRegion R = Bool.true then r.shrOrig else []) = shr' at hm
      cases hm with
      | symB _ _ r' _ hS' _ hm' htok => exact ⟨r', hS', hm', htok⟩
    rw [hS] at hS'; cases hS'
    by_cases hcon : τ_s.containsAnyRegion R = Bool.true
    · simp only [hcon, ↓reduceIte]
      exact splitShrListFor_append_right _ (SymShrTokMatch_splitShrFor_eq_some hm' htok)
    · simp only [SplitPendingArgOKDag, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hcon] at hsplit
      rcases hsplit.2 with hcf | hnb
      · simp at hcf
      · simp only [hcon, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        exact symTyMatchesOwn_splitShrFor_of_hasRef_false_dag shr₁ hm'
          (LLBCSharp.Ty.hasRef_eq_false_of_hasShrBorrows_false hnb)
  | left w τ₁_v τ₀ τ₁ w_tpl w_full _ shr_w _ ho0 ih =>
    cases hm with
    | left _ _ _ _ _ _ _ _ _ _ hm0 =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      dsimp only [splitShrFor]
      rw [splitShrListFor_sum_left]
      exact ih hsplit.2 hm0 shr₁
  | right w τ₀_v τ₀ τ₁ w_tpl w_full _ shr_w _ ho1 ih =>
    cases hm with
    | right _ _ _ _ _ _ _ _ _ _ hm1 =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      dsimp only [splitShrFor]
      rw [splitShrListFor_sum_right]
      exact ih hsplit.2 hm1 shr₁
  | pair v₀ v₁ τ₀ τ₁ v₀_tpl v₁_tpl v₀_full v₁_full shr₀ shr₁' ho0 ho1 ih0 ih1 =>
    generalize hshr_eq : shr₀ ++ shr₁' = shr_p at hm
    cases hm with
    | pair _ _ _ _ _ _ _ _ shr₀' shr₁'' _ _ hm0 hm1 =>
      have hlen_eq := outerLoansMatchDag_splitPendingValMatchDag_shr_length_eq hm0 ho0
      obtain ⟨h0e, h1e⟩ := List.append_inj hshr_eq hlen_eq.symm
      subst h0e h1e
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      have h0 := ih0 hsplit.1 hm0 (shr₁' ++ shr₁)
      have h1 := ih1 hsplit.2 hm1 shr₁
      dsimp only [splitShrFor] at h0 h1 ⊢
      rw [splitShrListFor_pair, List.append_assoc, h0]
      dsimp only
      rw [h1]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem emp_to_projResShrCore_false_of_hasRef_false_match
    {γt : LLBC.ThreadId} {R : List RegionVar} :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      SymTyMatchesOwn τ v hv → τ.hasRef = Bool.false →
      (emp : IProp GF) ⊢ ProjResShrCore Bool.false γt R [] τ v := by
  intro τ v hv hm hno
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ =>
    simp
  | adt _ _ _ _ =>
    rw [ProjResShrCore]; simp
  | ref _ => simp [LLBCSharp.Ty.hasRef] at hno
  | refMut =>
    simp only [LLBCSharp.Ty.hasRef] at hno
    rw [ProjResShrCore, hno]; simp
  | left _ _ ih =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
    rw [ProjResShrCore_sum_left]; exact ih hno.1
  | right _ _ ih =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
    rw [ProjResShrCore_sum_right]; exact ih hno.2
  | pair hm₀ hm₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
    have hsp := symTyMatchesOwn_splitShrFor_of_hasRef_false_dag [] hm₀ hno.1
    rw [ProjResShrCore_pair, hsp]
    iintro Hemp
    isplitl [Hemp]
    · iapply (ih₀ hno.1); iexact Hemp
    · iapply (ih₁ hno.2); ipureintro; trivial

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem emp_to_projResShrCore_false_of_hasRef_false_dag
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {R_sub R_all : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {dv_v : DataVal}
      {shr : ShrList} {bs : List (RegionVar × Loan × PosFrac)},
      SplitPendingArgOKDag R_all v τ = Bool.true →
      SplitPendingValMatchDag R_all L S S_sym v τ v_tpl dv_v shr bs →
      OuterLoansMatchDag R_all L S_sym v τ v_tpl v_full shr →
      τ.hasRef = Bool.false →
      (emp : IProp GF) ⊢ ProjResShrCore Bool.false γt R_sub [] τ v_full := by
  intro v τ v_tpl v_full dv_v shr bs hsplit hm ho hno
  induction ho generalizing dv_v bs with
  | bool _ | int _ | unit | rawPtr _ _ _ _ =>
    simp
  | sym _ τ_s v_llbc hv _ hp =>
    exact emp_to_projResShrCore_false_of_hasRef_false_match (.of_ownPlainValTy hp) hno
  | loanMut _ _ _ _ _ _ _ hmatch =>
    exact emp_to_projResShrCore_false_of_hasRef_false_match hmatch hno
  | borrowMut _ _ _ τ' _ _ _ _ _ _ _ =>
    simp only [LLBCSharp.Ty.hasRef] at hno
    rw [ProjResShrCore, hno]; simp
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ =>
    simp [LLBCSharp.Ty.hasRef] at hno
  | symB σ τ_s r hS _ =>
    have ⟨r', hS', hm_s⟩ : ∃ r', S_sym σ = some r' ∧ SymTyMatchesOwn τ_s r'.lv dv_v := by
      generalize r.lv = u at hm
      generalize (if τ_s.containsAnyRegion R_all = Bool.true then r.shrOrig else []) = shr' at hm
      cases hm with
      | symB _ _ r' _ hS' _ hm' _ => exact ⟨r', hS', hm'⟩
    have hreq : r = r' := Option.some.inj (hS.symm.trans hS')
    rw [← hreq] at hm_s
    exact emp_to_projResShrCore_false_of_hasRef_false_match hm_s hno
  | left _ _ _ _ _ _ _ _ _ _ ih =>
    cases hm with
    | left _ _ _ _ _ _ _ _ _ _ hm0 =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
      rw [ProjResShrCore_sum_left]; exact ih hsplit.2 hm0 hno.1
  | right _ _ _ _ _ _ _ _ _ _ ih =>
    cases hm with
    | right _ _ _ _ _ _ _ _ _ _ hm1 =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
      rw [ProjResShrCore_sum_right]; exact ih hsplit.2 hm1 hno.2
  | pair v₀ v₁ τ₀ τ₁ v₀_tpl v₁_tpl v₀_full v₁_full shr₀ shr₁ ho0 ho1 ih0 ih1 =>
    generalize hshr_eq : shr₀ ++ shr₁ = shr_p at hm
    cases hm with
    | pair _ _ _ _ _ _ _ _ shr₀' shr₁' _ _ hm0 hm1 =>
      have hlen_eq := outerLoansMatchDag_splitPendingValMatchDag_shr_length_eq hm0 ho0
      obtain ⟨h0e, h1e⟩ := List.append_inj hshr_eq hlen_eq.symm
      subst h0e h1e
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
      have ⟨hnil0, _⟩ := splitPendingValMatchDag_shr_bs_nil_of_hasRef_false hm0 hno.1
      subst hnil0
      have hsp := outerLoansMatchDag_shr_splitShrFor hsplit.1 hm0 ho0 []
      rw [List.append_nil] at hsp
      rw [ProjResShrCore_pair, hsp]
      iintro Hemp
      isplitl [Hemp]
      · iapply (ih0 hsplit.1 hm0 hno.1); iexact Hemp
      · iapply (ih1 hsplit.2 hm1 hno.2); ipureintro; trivial

private theorem projRes_to_pipeOutputs_dag {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {R_sub R_all : List RegionVar} {ctx₀ : NestedResCtx GF} {loanKeys borKeys : List Loan}
    {γOf : Loan → GName}
    (hsub : ∀ ρ ∈ R_sub, ρ ∈ R_all) :
    ∀ {allowAdt : Bool} {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {dv_v dv_pending : DataVal}
      {shr_full : ShrList} {bs : List (RegionVar × Loan × PosFrac)},
      SplitPendingArgOKDag R_all v τ = Bool.true →
      SplitPendingTargetNoOverlap R_sub v τ = Bool.true →
      SplitPendingValMatchDag R_all L S S_sym v τ v_tpl dv_v shr_full bs →
      OuterLoansMatchDag R_all L S_sym v τ v_tpl v_full shr_full →
      (allowAdt = Bool.true ∨ noShrAdtIn R_all τ = Bool.true) →
      (∀ ℓ_m ∈ nestedBorrowMutIds v τ, ℓ_m ∈ borKeys) →
      (∀ ℓ_b, v.countBorrowMut ℓ_b ≤ 1) →
      (∀ σ, nestedCountSym σ v ≤ 1) →
      (∀ ℓ_r, v.countLoanMut ℓ_r ≤ 1) →
      ProjResShrCore (GF := GF) allowAdt γt R_sub shr_full τ v_full -∗
      projResOpt (GF := GF) γt R_sub v_full τ dv_pending -∗
        absMutBorrowOutputsNested γt L (splitLoanMultiCtx ctx₀ loanKeys borKeys γOf)
          ((splitPendingByTyDag R_sub v τ).2.1.flatMap activeBorrowMutTys)
          ((((splitPendingByTyDag R_sub v τ).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
            (lookupSlotDataVal (pipeResolvedOutTableDag R_sub dv_pending v τ))) ∗
        absProjMutOutputs γt S_sym (splitPendingByTyDag R_sub v τ).2.2
          (((splitPendingByTyDag R_sub v τ).2.2.filterMap AbsProj.projBorrowsSlotData?).map
            (lookupSlotDataVal (pipeResolvedOutTableDag R_sub dv_pending v τ))) ∗
        absProjShrOutputs γt S_sym (splitPendingByTyDag R_sub v τ).2.2 ∗
        outerNestedLoanPipeOutputsDag γt R_sub (pipeResolvedOutTableDag R_sub dv_pending v τ)
          (outerNestedLoanValsDag R_all v τ v_full) ∗
        (∃ ls_bor, ⌜ls_bor.Nodup ∧ ∀ ℓ', (borLeavesFrac R_sub bs ℓ').isSome = Bool.true → ℓ' ∈ ls_bor⌝ ∗
          shrTokBag γt L S (borLeavesFrac R_sub bs) ls_bor) := by
  intro allowAdt v τ v_tpl v_full dv_v dv_pending shr_full bs hsplit hnov hm ho hallow hbor_sub huniq_b huniq_s huniq_l
  let ctx := splitLoanMultiCtx ctx₀ loanKeys borKeys γOf
  have hbag_empty : (emp : IProp GF) ⊢
      ∃ ls_bor, ⌜ls_bor.Nodup ∧ ∀ ℓ', (FracMap.empty ℓ').isSome = Bool.true → ℓ' ∈ ls_bor⌝ ∗
        shrTokBag γt L S FracMap.empty ls_bor := by
    iintro _; iexists []
    isplitl []; · ipureintro; exact ⟨.nil, fun ℓ' h => by simp [FracMap.empty] at h⟩
    · dsimp only [shrTokBag]; ipureintro; trivial
  induction ho generalizing allowAdt dv_v dv_pending bs with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ =>
    cases hm
    simp only [splitPendingByTyDag, outerNestedLoanValsDag, outerNestedLoanPipeOutputsDag,
      List.flatMap_nil, List.map_nil, List.filterMap_nil, absMutBorrowOutputsNested,
      absProjMutOutputs, absProjShrOutputs, borLeavesFrac_nil]
    iintro _ _
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    · iapply hbag_empty; ipureintro; trivial
  | loanMut ℓ_r τ_r _ v_f _ hok _ _ =>
    cases hm
    have hvals : (splitPendingByTyDag R_sub (.loanMut ℓ_r τ_r) τ_r).2.1 = [] := by
      cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
      split <;> rfl
    have hfm : ((splitPendingByTyDag R_sub (.loanMut ℓ_r τ_r) τ_r).2.2.filterMap
        AbsProj.projBorrowsSlotData?) = [] := by
      cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
      split <;> simp [AbsProj.projBorrowsSlotData?]
    have hps_emp : absProjShrOutputs (GF := GF) γt S_sym
        (splitPendingByTyDag R_sub (.loanMut ℓ_r τ_r) τ_r).2.2 = iprop(emp) := by
      cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
      split <;> simp [absProjShrOutputs]
    have hpm_emp : absProjMutOutputs (GF := GF) γt S_sym
        (splitPendingByTyDag R_sub (.loanMut ℓ_r τ_r) τ_r).2.2 [] = iprop(emp) := by
      apply absProjMutOutputs_eq_emp_of_filterMap_nil hfm
      intro p hp
      rcases (splitPendingByTyDag_sub_props hsub hsplit hnov).2 p hp with
        ⟨σ, τ_s, rfl, _⟩ | ⟨ℓ', τ', rfl, _⟩
      · exact .inl ⟨σ, τ_s, R_sub, rfl⟩
      · exact .inr ⟨ℓ', τ', R_sub, rfl⟩
    simp [hvals, hfm, hps_emp, hpm_emp, borLeavesFrac_nil]
    rcases hok with hb0 | ⟨ρ', τ', rfl, hmemAll, _, _, _⟩
    · have hnv : outerNestedLoanValsDag R_all (.loanMut ℓ_r τ_r) τ_r v_f = [] := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanValsDag]
      rw [hnv]; dsimp only [outerNestedLoanPipeOutputsDag, absMutBorrowOutputsNested]
      iintro _ _
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      · iexists []; isplitl []; · ipureintro; exact List.nodup_nil
        · dsimp only [shrTokBag]; ipureintro; trivial
    · have hmemAll' : ρ' ∈ R_all := List.contains_iff_mem.mp hmemAll
      have hregAll : (Ty.refMut ρ' τ').containsAnyRegion R_all = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ', hmemAll', by simp [Ty.containsRegion]⟩
      simp only [outerNestedLoanValsDag, hregAll, Bool.and_true, hmemAll, ↓reduceIte,
        outerNestedLoanPipeOutputsDag]
      by_cases hconSub : (Ty.refMut ρ' τ').containsAnyRegion R_sub = Bool.true
      · simp only [hconSub, ↓reduceIte]
        cases hg : giveBackDataTy? R_sub (.refMut ρ' τ') with
        | none =>
          dsimp only [absMutBorrowOutputsNested]
          iintro _ _
          isplitl []; · ipureintro; trivial
          isplitl []; · ipureintro; trivial
          isplitl []; · ipureintro; trivial
          isplitl []
          · isplitl []; · ipureintro; trivial
            · ipureintro; trivial
          · iexists []; isplitl []; · ipureintro; exact List.nodup_nil
            · dsimp only [shrTokBag]; ipureintro; trivial
        | some dty =>
          have htbl : pipeResolvedOutTableDag R_sub dv_pending (.loanMut ℓ_r (.refMut ρ' τ')) (.refMut ρ' τ') =
              [((.pending ℓ_r R_sub, dty), dv_pending)] := by
            dsimp only [pipeResolvedOutTableDag, giveBackDataTyDag?]
            rw [hconSub]; simp [hg]
          rw [htbl]
          simp only [lookupSlotDataVal, List.findSome?_cons, beq_self_eq_true, ↓reduceIte,
            projResOpt, hg, absMutBorrowOutputsNested]
          iintro _ Hmut
          isplitl []; · ipureintro; trivial
          isplitl []; · ipureintro; trivial
          isplitl []; · ipureintro; trivial
          isplitl [Hmut]
          · isplitl [Hmut]; · iexact Hmut
            · ipureintro; trivial
          · iexists []; isplitl []; · ipureintro; exact List.nodup_nil
            · dsimp only [shrTokBag]; ipureintro; trivial
      · simp only [hconSub, Bool.false_eq_true, ↓reduceIte]
        dsimp only [absMutBorrowOutputsNested]
        iintro _ _
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        · iexists []; isplitl []; · ipureintro; exact List.nodup_nil
          · dsimp only [shrTokBag]; ipureintro; trivial
  | borrowMut ℓ_b ρ' w τ' w_tpl w_full shr_w hmemAll hnest' ho_w ih =>
    cases hm with
    | borrowMut _ _ _ _ _ _ _ _ _ _ hm_w =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [SplitPendingTargetNoOverlap, Bool.and_eq_true] at hnov
      dsimp only [outerNestedLoanValsDag]
      rw [hmemAll]; simp only [↓reduceIte]
      by_cases hmemSub : R_sub.contains ρ' = Bool.true
      · have hcon_f : τ'.containsAnyRegion R_sub = Bool.false := by
          have := hnov.1; rw [hmemSub] at this; simp at this; exact this
        have hfb_emp : borLeavesFrac R_sub bs = FracMap.empty :=
          splitPendingValMatchDag_borLeaves_empty_of_containsAnyRegion_false hm_w hcon_f
        have hzero := splitPendingByTyDag_eq_of_containsAnyRegion_false (R := R_sub) (R_all := R_all)
          hsplit.2 hcon_f
        have h0a : (splitPendingByTyDag R_sub w τ').2.1 = [] := congrArg Prod.fst hzero
        have h0b : (splitPendingByTyDag R_sub w τ').2.2 = [] := congrArg Prod.snd hzero
        have hgb : giveBackDataTy? R_sub (.refMut ρ' τ') = some (eraseTyData τ') := by
          dsimp only [giveBackDataTy?]; rw [hmemSub]; rfl
        simp only [splitPendingByTyDag, hmemSub, ↓reduceIte, h0a, h0b, List.append_nil,
          pipeResolvedOutTableDag, projResOpt, hgb, List.flatMap_cons, List.flatMap_nil,
          List.filterMap_nil, activeBorrowMutTys, Val.activeBorrowsMutData, Val.ty, List.map_cons, List.map_nil,
          lookupSlotDataVal, List.findSome?_cons, beq_self_eq_true, ↓reduceIte,
          absMutBorrowOutputsNested, absProjMutOutputs, absProjShrOutputs, hfb_emp]
        unfold ProjResMut; rw [hmemSub]; dsimp only
        have hn_emp : (emp : IProp GF) ⊢ outerNestedLoanPipeOutputsDag γt R_sub
            [((SlotKey.loan ℓ_b, eraseTyData τ'), dv_pending)] (outerNestedLoanValsDag R_all w τ' w_full) :=
          outerNestedLoanPipeOutputsDag_none_emp fun q hq =>
            .inl (outerNestedLoanValsDag_containsAnyRegion_false ho_w hcon_f q hq)
        by_cases hbt : τ'.hasBorrows = Bool.true
        · have hnest_slot : isNestedMutSlot τ' = Bool.true := by simp [isNestedMutSlot, hbt, hnest']
          have hbor_mem : ℓ_b ∈ borKeys := hbor_sub ℓ_b (by simp [nestedBorrowMutIds, hbt])
          simp only [hbt, hnest_slot, ↓reduceIte]
          iintro _ ⟨%v_in_llbc, %shr_in, Hpt, Hshr, %hp⟩
          isplitl [Hpt Hshr]
          · isplitl [Hpt Hshr]
            · iexists v_in_llbc, shr_in
              iframe Hpt Hshr
              isplitl []
              · dsimp only [ctx, splitLoanMultiCtx]; simp only [hbor_mem, ↓reduceIte]; ipureintro; trivial
              · ipureintro; exact hp
            · ipureintro; trivial
          · isplitl []; · ipureintro; trivial
            isplitl []; · ipureintro; trivial
            isplitl []; · iapply hn_emp; ipureintro; trivial
            · iapply hbag_empty; ipureintro; trivial
        · have hbf : τ'.hasBorrows = Bool.false := Bool.eq_false_iff.mpr hbt
          have hnf_slot : isNestedMutSlot τ' = Bool.false := by simp [isNestedMutSlot, hbf]
          simp only [hbt, hnf_slot, Bool.false_eq_true, ↓reduceIte]
          iintro _ ⟨%v_in_llbc, ⟨_, %hp⟩, Hmut⟩
          isplitl [Hmut]
          · isplitl [Hmut]
            · iexists v_in_llbc; iframe Hmut; ipureintro; exact hp
            · ipureintro; trivial
          · isplitl []; · ipureintro; trivial
            isplitl []; · ipureintro; trivial
            isplitl []; · iapply hn_emp; ipureintro; trivial
            · iapply hbag_empty; ipureintro; trivial
      · have hnfSub : R_sub.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hmemSub
        have hgb : giveBackDataTy? R_sub (.refMut ρ' τ') = giveBackDataTy? R_sub τ' := by
          dsimp only [giveBackDataTy?]; rw [hnfSub]; rfl
        have hopt_eq : projResOpt (GF := GF) γt R_sub (.borrowMut (L ℓ_b) w_full) (.refMut ρ' τ') dv_pending =
            projResOpt γt R_sub w_full τ' dv_pending := by
          dsimp only [projResOpt]; rw [hgb]
          cases hg' : giveBackDataTy? R_sub τ' with
          | none => rfl
          | some _ => dsimp only [ProjResMut]; rw [hnfSub]; simp [hg']
        have hbor_w : ∀ ℓ_m ∈ nestedBorrowMutIds w τ', ℓ_m ∈ borKeys := fun ℓ_m hm_w =>
          hbor_sub ℓ_m (by simp [nestedBorrowMutIds, hm_w])
        have hub_w : ∀ ℓ', w.countBorrowMut ℓ' ≤ 1 := fun ℓ' => by
          have := huniq_b ℓ'; simp [Val.countBorrowMut] at this; omega
        have hus_w : ∀ σ, nestedCountSym σ w ≤ 1 := fun σ => by
          simpa [nestedCountSym] using huniq_s σ
        have hul_w : ∀ ℓ_r, w.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by
          simpa [Val.countLoanMut] using huniq_l ℓ_r
        simp only [splitPendingByTyDag, pipeResolvedOutTableDag, hnfSub, Bool.false_eq_true, ↓reduceIte, hopt_eq]
        by_cases hhr : τ'.hasRef = Bool.true
        · rw [ProjResShrCore, hhr]
          exact ih hsplit.2 hnov.2 hm_w (.inr hsplit.1.2) hbor_w hub_w hus_w hul_w
        · have hhf : τ'.hasRef = Bool.false := Bool.eq_false_iff.mpr hhr
          have ⟨hnil, _⟩ := splitPendingValMatchDag_shr_bs_nil_of_hasRef_false hm_w hhf
          subst hnil
          iintro _ Hopt
          iapply (wand2_to_sep (ih (allowAdt := Bool.false) hsplit.2 hnov.2 hm_w
            (.inr hsplit.1.2) hbor_w hub_w hus_w hul_w))
          isplitr [Hopt]
          · iapply (emp_to_projResShrCore_false_of_hasRef_false_dag hsplit.2 hm_w ho_w hhf); ipureintro; trivial
          · iexact Hopt
  | borrowShr ℓ_s τ_v ρ' τ' q u_pl hv_s _ hhref _ _ =>
    cases hm with
    | borrowShr _ _ _ _ _ _ _ _ _ hS _ _ =>
      by_cases hmemSub : R_sub.contains ρ' = Bool.true
      · have hnd_s : [ℓ_s].Nodup := List.nodup_cons.mpr ⟨by simp, .nil⟩
        simp only [ProjResShrCore_ref, hhref, Bool.false_eq_true, ↓reduceIte, hmemSub,
          splitPendingByTyDag, activeBorrowMutTys, Val.activeBorrowsMutData, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.map_nil, List.filterMap_nil,
          absMutBorrowOutputsNested, absProjMutOutputs, absProjShrOutputs,
          outerNestedLoanValsDag, outerNestedLoanPipeOutputsDag,
          borLeavesFrac, List.foldr_cons, List.foldr_nil, FracMap.add_empty]
        iintro ⟨_, Htok⟩ _
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        · iexists [ℓ_s]
          isplitl []
          · ipureintro
            refine ⟨hnd_s, fun ℓ' h => ?_⟩
            simp only [FracMap.single_apply] at h
            by_cases he : ℓ' = ℓ_s
            · subst he; exact List.mem_cons_self
            · simp [beq_false_of_ne he] at h
          · iapply (shrTokBag_single List.mem_cons_self hnd_s).mpr
            iapply (symRawShrTok_to_optShrTok γt L S ℓ_s (L ℓ_s) q u_pl dv_v rfl hS)
            iexact Htok
      · have hnfSub : R_sub.contains ρ' = Bool.false := Bool.eq_false_iff.mpr hmemSub
        simp only [splitPendingByTyDag, hnfSub, Bool.false_eq_true, ↓reduceIte,
          List.flatMap_nil, List.map_nil, List.filterMap_nil,
          absMutBorrowOutputsNested, absProjMutOutputs, absProjShrOutputs,
          outerNestedLoanValsDag, outerNestedLoanPipeOutputsDag,
          borLeavesFrac, List.foldr_cons, List.foldr_nil]
        iintro _ _
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        · iapply hbag_empty; ipureintro; trivial
  | symB σ τ_s r hS _ =>
    have hbs_nil : bs = [] := by
      generalize r.lv = u at hm
      generalize (if τ_s.containsAnyRegion R_all = Bool.true then r.shrOrig else []) = shr' at hm
      cases hm; rfl
    subst hbs_nil
    dsimp only [splitPendingByTyDag, pipeResolvedOutTableDag,
      outerNestedLoanValsDag, outerNestedLoanPipeOutputsDag, borLeavesFrac_nil]
    by_cases hcon : τ_s.containsAnyRegion R_sub = Bool.true
    · have hconAll : τ_s.containsAnyRegion R_all = Bool.true := containsAnyRegion_mono hsub hcon
      simp only [hconAll, ↓reduceIte]
      simp only [hcon, ↓reduceIte]
      have hshr_to :
          ProjResShrCore (GF := GF) allowAdt γt R_sub r.shrOrig τ_s r.lv ⊢
            projShrAtom (GF := GF) γt S_sym σ τ_s R_sub := by
        dsimp only [projShrAtom]; rw [hS]
        rcases hallow with rfl | hnoAdt
        · exact .rfl
        · cases allowAdt
          · rw [ProjResShrCore_false_eq_true_of_noShrAdtIn _ _ _ (noShrAdtIn_mono hsub hnoAdt)]
          · exact .rfl
      cases hg : giveBackDataTy? R_sub τ_s with
      | none =>
        simp only [giveBackDataTyDag?, hg, List.flatMap_nil, List.map_nil, absMutBorrowOutputsNested,
          List.filterMap_cons, AbsProj.projBorrowsSlotData?, Option.map_none, List.filterMap_nil,
          absProjMutOutputs, absProjShrOutputs]
        iintro Hshr _
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl [Hshr]
        · isplitl [Hshr]; · iapply hshr_to; iexact Hshr
          · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        · iapply hbag_empty; ipureintro; trivial
      | some dty =>
        simp only [giveBackDataTyDag?, hg, List.flatMap_nil, List.map_nil, absMutBorrowOutputsNested,
          List.filterMap_cons, AbsProj.projBorrowsSlotData?, Option.map_some, List.filterMap_nil,
          List.map_cons, lookupSlotDataVal, List.findSome?_cons, beq_self_eq_true, ↓reduceIte,
          absProjMutOutputs, projMutAtom, absProjShrOutputs, hS, projResOpt]
        iintro Hshr Hopt
        isplitl []; · ipureintro; trivial
        isplitl [Hopt]
        · isplitl [Hopt]; · iexact Hopt
          · ipureintro; trivial
        isplitl [Hshr]
        · isplitl [Hshr]; · iapply hshr_to; iexact Hshr
          · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        · iapply hbag_empty; ipureintro; trivial
    · simp only [hcon, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.map_nil,
        List.filterMap_nil, absMutBorrowOutputsNested, absProjMutOutputs, absProjShrOutputs]
      iintro _ _
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      · iapply hbag_empty; ipureintro; trivial
  | left w τ₁_v τ₀ τ₁ w_tpl w_full τ₁_llbc shr_w _ ho0 ih =>
    cases hm with
    | left _ _ _ _ _ _ _ _ _ _ hm0 =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [SplitPendingTargetNoOverlap] at hnov
      dsimp only [splitPendingByTyDag, pipeResolvedOutTableDag, outerNestedLoanValsDag]
      have hallow0 : allowAdt = Bool.true ∨ noShrAdtIn R_all τ₀ = Bool.true := by
        rcases hallow with rfl | hnoAdt
        · exact .inl rfl
        · simp only [noShrAdtIn, Bool.and_eq_true] at hnoAdt; exact .inr hnoAdt.1
      have hbor0 : ∀ ℓ_m ∈ nestedBorrowMutIds w τ₀, ℓ_m ∈ borKeys := fun ℓ_m hm_w =>
        hbor_sub ℓ_m (by simp [nestedBorrowMutIds, hm_w])
      have hub0 : ∀ ℓ_b, w.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b => by simpa [Val.countBorrowMut] using huniq_b ℓ_b
      have hus0 : ∀ σ, nestedCountSym σ w ≤ 1 := fun σ => by simpa [nestedCountSym] using huniq_s σ
      have hul0 : ∀ ℓ_r, w.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by simpa [Val.countLoanMut] using huniq_l ℓ_r
      rw [ProjResShrCore_sum_left]
      cases hg0 : giveBackDataTy? R_sub τ₀ with
      | none =>
        obtain ⟨hvals0a, hvals0b, hfm0, hnone0⟩ := splitPending_none_outputs_emp_dag (R_sub := R_sub) hsplit.2 ho0 hg0
        have hpm_emp : absProjMutOutputs (GF := GF) γt S_sym (splitPendingByTyDag R_sub w τ₀).2.2 [] = iprop(emp) :=
          absProjMutOutputs_eq_emp_of_filterMap_nil hfm0 fun p hp => by
            rcases (splitPendingByTyDag_sub_props hsub hsplit.2 hnov).2 p hp with
              ⟨σ, τ_s, rfl, _⟩ | ⟨ℓ_r, τ_r, rfl, _⟩
            · exact .inl ⟨σ, τ_s, R_sub, rfl⟩
            · exact .inr ⟨ℓ_r, τ_r, R_sub, rfl⟩
        simp only [splitRegGBsLeftDag, giveBackDataTyDag?, hg0, hvals0a, hvals0b, hfm0,
          List.map_nil, absMutBorrowOutputsNested, hpm_emp]
        have hn_emp : (emp : IProp GF) ⊢ outerNestedLoanPipeOutputsDag γt R_sub []
            (outerNestedLoanValsDag R_all w τ₀ w_full) :=
          outerNestedLoanPipeOutputsDag_none_emp fun q hq => .inr (hnone0 q hq)
        iintro Hshr _
        ihave Hout := (wand2_to_sep (ih hsplit.2 hnov hm0 hallow0 hbor0 hub0 hus0 hul0 (dv_pending := .lit .unit))) $$ [Hshr]
        · isplitl [Hshr]; · iexact Hshr
          · dsimp only [projResOpt]; rw [hg0]; ipureintro; trivial
        icases Hout with ⟨_, _, Hshr_out, _, Hbor_out⟩
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl [Hshr_out]; · iexact Hshr_out
        isplitl []; · iapply hn_emp; ipureintro; trivial
        · iexact Hbor_out
      | some dty0 =>
        have hgb : giveBackDataTy? R_sub (.sum τ₀ τ₁) = some (.sum dty0 ((giveBackDataTy? R_sub τ₁).getD .unit)) := by
          dsimp only [giveBackDataTy?]; simp [hg0]
        cases dv_pending with
        | inl dv₀ =>
          have hopt_eq : projResOpt (GF := GF) γt R_sub (.left w_full τ₁_llbc) (.sum τ₀ τ₁) (.inl dv₀) =
              projResOpt γt R_sub w_full τ₀ dv₀ := by
            dsimp only [projResOpt]; rw [hgb, hg0]; dsimp only [ProjResMut, giveBackDataTy?]; simp [hg0]
          simp only [splitRegGBsLeftDag, giveBackDataTyDag?, hg0, hopt_eq]
          exact ih hsplit.2 hnov hm0 hallow0 hbor0 hub0 hus0 hul0
        | _ =>
          dsimp only [projResOpt]; rw [hgb]; unfold ProjResMut; dsimp only; rw [hgb]; dsimp only
          iintro _ Hfalse; iexfalso; iexact Hfalse
  | right w τ₀_v τ₀ τ₁ w_tpl w_full τ₀_llbc shr_w _ ho1 ih =>
    cases hm with
    | right _ _ _ _ _ _ _ _ _ _ hm1 =>
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [SplitPendingTargetNoOverlap] at hnov
      dsimp only [splitPendingByTyDag, pipeResolvedOutTableDag, outerNestedLoanValsDag]
      have hallow1 : allowAdt = Bool.true ∨ noShrAdtIn R_all τ₁ = Bool.true := by
        rcases hallow with rfl | hnoAdt
        · exact .inl rfl
        · simp only [noShrAdtIn, Bool.and_eq_true] at hnoAdt; exact .inr hnoAdt.2
      have hbor1 : ∀ ℓ_m ∈ nestedBorrowMutIds w τ₁, ℓ_m ∈ borKeys := fun ℓ_m hm_w =>
        hbor_sub ℓ_m (by simp [nestedBorrowMutIds, hm_w])
      have hub1 : ∀ ℓ_b, w.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b => by simpa [Val.countBorrowMut] using huniq_b ℓ_b
      have hus1 : ∀ σ, nestedCountSym σ w ≤ 1 := fun σ => by simpa [nestedCountSym] using huniq_s σ
      have hul1 : ∀ ℓ_r, w.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by simpa [Val.countLoanMut] using huniq_l ℓ_r
      rw [ProjResShrCore_sum_right]
      cases hg1 : giveBackDataTy? R_sub τ₁ with
      | none =>
        obtain ⟨hvals1a, hvals1b, hfm1, hnone1⟩ := splitPending_none_outputs_emp_dag (R_sub := R_sub) hsplit.2 ho1 hg1
        have hpm_emp : absProjMutOutputs (GF := GF) γt S_sym (splitPendingByTyDag R_sub w τ₁).2.2 [] = iprop(emp) :=
          absProjMutOutputs_eq_emp_of_filterMap_nil hfm1 fun p hp => by
            rcases (splitPendingByTyDag_sub_props hsub hsplit.2 hnov).2 p hp with
              ⟨σ, τ_s, rfl, _⟩ | ⟨ℓ_r, τ_r, rfl, _⟩
            · exact .inl ⟨σ, τ_s, R_sub, rfl⟩
            · exact .inr ⟨ℓ_r, τ_r, R_sub, rfl⟩
        simp only [splitRegGBsRightDag, giveBackDataTyDag?, hg1, hvals1a, hvals1b, hfm1,
          List.map_nil, absMutBorrowOutputsNested, hpm_emp]
        have hn_emp : (emp : IProp GF) ⊢ outerNestedLoanPipeOutputsDag γt R_sub []
            (outerNestedLoanValsDag R_all w τ₁ w_full) :=
          outerNestedLoanPipeOutputsDag_none_emp fun q hq => .inr (hnone1 q hq)
        iintro Hshr _
        ihave Hout := (wand2_to_sep (ih hsplit.2 hnov hm1 hallow1 hbor1 hub1 hus1 hul1 (dv_pending := .lit .unit))) $$ [Hshr]
        · isplitl [Hshr]; · iexact Hshr
          · dsimp only [projResOpt]; rw [hg1]; ipureintro; trivial
        icases Hout with ⟨_, _, Hshr_out, _, Hbor_out⟩
        isplitl []; · ipureintro; trivial
        isplitl []; · ipureintro; trivial
        isplitl [Hshr_out]; · iexact Hshr_out
        isplitl []; · iapply hn_emp; ipureintro; trivial
        · iexact Hbor_out
      | some dty1 =>
        have hgb : giveBackDataTy? R_sub (.sum τ₀ τ₁) = some (.sum ((giveBackDataTy? R_sub τ₀).getD .unit) dty1) := by
          dsimp only [giveBackDataTy?]; cases giveBackDataTy? R_sub τ₀ <;> simp [hg1]
        cases dv_pending with
        | inr dv₁ =>
          have hopt_eq : projResOpt (GF := GF) γt R_sub (.right w_full τ₀_llbc) (.sum τ₀ τ₁) (.inr dv₁) =
              projResOpt γt R_sub w_full τ₁ dv₁ := by
            dsimp only [projResOpt]; rw [hgb, hg1]; dsimp only [ProjResMut, giveBackDataTy?]; cases giveBackDataTy? R_sub τ₀ <;> simp [hg1]
          simp only [splitRegGBsRightDag, giveBackDataTyDag?, hg1, hopt_eq]
          exact ih hsplit.2 hnov hm1 hallow1 hbor1 hub1 hus1 hul1
        | _ =>
          dsimp only [projResOpt]; rw [hgb]; unfold ProjResMut; dsimp only; rw [hgb]; dsimp only
          iintro _ Hfalse; iexfalso; iexact Hfalse
  | pair v₀ v₁ τ₀ τ₁ v₀_tpl v₁_tpl v₀_full v₁_full shr₀ shr₁ ho0 ho1 ih0 ih1 =>
    generalize hshr_eq : shr₀ ++ shr₁ = shr_p at hm
    cases hm with
    | pair _ _ _ _ _ _ _ _ shr₀' shr₁' bs₀ bs₁ hm0 hm1 =>
      have hlen_eq := outerLoansMatchDag_splitPendingValMatchDag_shr_length_eq hm0 ho0
      obtain ⟨h0e, h1e⟩ := List.append_inj hshr_eq hlen_eq.symm
      subst h0e h1e
      simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
      simp only [SplitPendingTargetNoOverlap, Bool.and_eq_true] at hnov
      have hsp : splitShrFor τ₀ v₀_full (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
        outerLoansMatchDag_shr_splitShrFor hsplit.1 hm0 ho0 shr₁
      have hallow0 : allowAdt = Bool.true ∨ noShrAdtIn R_all τ₀ = Bool.true := by
        rcases hallow with rfl | hnoAdt
        · exact .inl rfl
        · simp only [noShrAdtIn, Bool.and_eq_true] at hnoAdt; exact .inr hnoAdt.1
      have hallow1 : allowAdt = Bool.true ∨ noShrAdtIn R_all τ₁ = Bool.true := by
        rcases hallow with rfl | hnoAdt
        · exact .inl rfl
        · simp only [noShrAdtIn, Bool.and_eq_true] at hnoAdt; exact .inr hnoAdt.2
      have hbor0 : ∀ ℓ_m ∈ nestedBorrowMutIds v₀ τ₀, ℓ_m ∈ borKeys := fun ℓ_m hm_w =>
        hbor_sub ℓ_m (by simp [nestedBorrowMutIds, hm_w])
      have hbor1 : ∀ ℓ_m ∈ nestedBorrowMutIds v₁ τ₁, ℓ_m ∈ borKeys := fun ℓ_m hm_w =>
        hbor_sub ℓ_m (by simp [nestedBorrowMutIds, hm_w])
      have hub01 : ∀ ℓ_b, v₀.countBorrowMut ℓ_b + v₁.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b => by
        simpa [Val.countBorrowMut] using huniq_b ℓ_b
      have hus01 : ∀ σ, nestedCountSym σ v₀ + nestedCountSym σ v₁ ≤ 1 := fun σ => by
        simpa [nestedCountSym] using huniq_s σ
      have hul01 : ∀ ℓ_r, v₀.countLoanMut ℓ_r + v₁.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by
        simpa [Val.countLoanMut] using huniq_l ℓ_r
      have hub0 : ∀ ℓ_b, v₀.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b => by have := hub01 ℓ_b; omega
      have hub1 : ∀ ℓ_b, v₁.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b => by have := hub01 ℓ_b; omega
      have hus0 : ∀ σ, nestedCountSym σ v₀ ≤ 1 := fun σ => by have := hus01 σ; omega
      have hus1 : ∀ σ, nestedCountSym σ v₁ ≤ 1 := fun σ => by have := hus01 σ; omega
      have hul0 : ∀ ℓ_r, v₀.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by have := hul01 ℓ_r; omega
      have hul1 : ∀ ℓ_r, v₁.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by have := hul01 ℓ_r; omega
      rw [ProjResShrCore_pair, hsp]
      have hcombine : ∀ (d0 d1 : Option DataVal) (o0 o1 : DataVal),
          let t_all := match (d0, d1) with
            | (some x0, some x1) => pipeResolvedOutTableDag R_sub x0 v₀ τ₀ ++ pipeResolvedOutTableDag R_sub x1 v₁ τ₁
            | (some x0, none) => pipeResolvedOutTableDag R_sub x0 v₀ τ₀
            | (none, some x1) => pipeResolvedOutTableDag R_sub x1 v₁ τ₁
            | (none, none) => []
          (d0 = some o0 ∨ ((splitPendingByTyDag R_sub v₀ τ₀).2.1.flatMap activeBorrowMutTys = [] ∧
              (splitPendingByTyDag R_sub v₀ τ₀).2.1.flatMap Val.activeBorrowsMutData = [] ∧
              ((splitPendingByTyDag R_sub v₀ τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?) = [] ∧
              ∀ q ∈ outerNestedLoanValsDag R_all v₀ τ₀ v₀_full, giveBackDataTy? R_sub q.2.1 = none)) →
          (d1 = some o1 ∨ ((splitPendingByTyDag R_sub v₁ τ₁).2.1.flatMap activeBorrowMutTys = [] ∧
              (splitPendingByTyDag R_sub v₁ τ₁).2.1.flatMap Val.activeBorrowsMutData = [] ∧
              ((splitPendingByTyDag R_sub v₁ τ₁).2.2.filterMap AbsProj.projBorrowsSlotData?) = [] ∧
              ∀ q ∈ outerNestedLoanValsDag R_all v₁ τ₁ v₁_full, giveBackDataTy? R_sub q.2.1 = none)) →
          (ProjResShrCore (GF := GF) allowAdt γt R_sub shr₀ τ₀ v₀_full ∗
           projResOpt (GF := GF) γt R_sub v₀_full τ₀ o0) ∗
          (ProjResShrCore (GF := GF) allowAdt γt R_sub shr₁ τ₁ v₁_full ∗
           projResOpt (GF := GF) γt R_sub v₁_full τ₁ o1) ⊢
            absMutBorrowOutputsNested γt L ctx
              ((splitPendingByTyDag R_sub (.pair v₀ v₁) (.pair τ₀ τ₁)).2.1.flatMap activeBorrowMutTys)
              ((((splitPendingByTyDag R_sub (.pair v₀ v₁) (.pair τ₀ τ₁)).2.1.flatMap Val.activeBorrowsMutData).map
                (fun p => (.loan p.1, p.2))).map (lookupSlotDataVal t_all)) ∗
            absProjMutOutputs γt S_sym (splitPendingByTyDag R_sub (.pair v₀ v₁) (.pair τ₀ τ₁)).2.2
              (((splitPendingByTyDag R_sub (.pair v₀ v₁) (.pair τ₀ τ₁)).2.2.filterMap AbsProj.projBorrowsSlotData?).map
                (lookupSlotDataVal t_all)) ∗
            absProjShrOutputs γt S_sym (splitPendingByTyDag R_sub (.pair v₀ v₁) (.pair τ₀ τ₁)).2.2 ∗
            outerNestedLoanPipeOutputsDag γt R_sub t_all
              (outerNestedLoanValsDag R_all (.pair v₀ v₁) (.pair τ₀ τ₁) (.pair v₀_full v₁_full)) ∗
            (∃ ls_bor, ⌜ls_bor.Nodup ∧ ∀ ℓ', (borLeavesFrac R_sub (bs₀ ++ bs₁) ℓ').isSome = Bool.true → ℓ' ∈ ls_bor⌝ ∗
              shrTokBag γt L S (borLeavesFrac R_sub (bs₀ ++ bs₁)) ls_bor) := by
        intro d0 d1 o0 o1 t_all hd0 hd1
        iintro ⟨H0, H1⟩
        ihave Hres0 := (wand2_to_sep (ih0 hsplit.1 hnov.1 hm0 hallow0 hbor0 hub0 hus0 hul0 (dv_pending := o0))) $$ H0
        ihave Hres1 := (wand2_to_sep (ih1 hsplit.2 hnov.2 hm1 hallow1 hbor1 hub1 hus1 hul1 (dv_pending := o1))) $$ H1
        icases Hres0 with ⟨Hbm0, Hpm0, Hps0, Hnl0, ⟨%ls0, ⟨%hnd0, %hcov0⟩, Hbor0⟩⟩
        icases Hres1 with ⟨Hbm1, Hpm1, Hps1, Hnl1, ⟨%ls1, ⟨%hnd1, %hcov1⟩, Hbor1⟩⟩
        have hbm0_eq :
            ((((splitPendingByTyDag R_sub v₀ τ₀).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal t_all)) =
            ((((splitPendingByTyDag R_sub v₀ τ₀).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal (pipeResolvedOutTableDag R_sub o0 v₀ τ₀))) := by
          rcases hd0 with rfl | ⟨_, h0b, _, _⟩
          · apply List.map_congr_left; intro a ha
            cases d1 with
            | none => rfl
            | some x1 =>
              exact lookupSlotDataVal_append_eq_left_of_not_mem_right fun q hq =>
                pair_pipeResolved_disjoint_dag (o := x1) hsub hsplit.2 hsplit.1 hnov.2 hnov.1
                  (fun ℓ_b => by have := hub01 ℓ_b; omega) (fun σ => by have := hus01 σ; omega)
                  (fun ℓ_r => by have := hul01 ℓ_r; omega) q a hq (.inl ha)
          · simp [h0b]
        have hpm0_eq :
            (((splitPendingByTyDag R_sub v₀ τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal t_all)) =
            (((splitPendingByTyDag R_sub v₀ τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?).map
              (lookupSlotDataVal (pipeResolvedOutTableDag R_sub o0 v₀ τ₀))) := by
          rcases hd0 with rfl | ⟨_, _, h0c, _⟩
          · apply List.map_congr_left; intro a ha
            cases d1 with
            | none => rfl
            | some x1 =>
              exact lookupSlotDataVal_append_eq_left_of_not_mem_right fun q hq =>
                pair_pipeResolved_disjoint_dag (o := x1) hsub hsplit.2 hsplit.1 hnov.2 hnov.1
                  (fun ℓ_b => by have := hub01 ℓ_b; omega) (fun σ => by have := hus01 σ; omega)
                  (fun ℓ_r => by have := hul01 ℓ_r; omega) q a hq (.inr (.inl ha))
          · simp [h0c]
        have hbm1_eq :
            ((((splitPendingByTyDag R_sub v₁ τ₁).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal t_all)) =
            ((((splitPendingByTyDag R_sub v₁ τ₁).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal (pipeResolvedOutTableDag R_sub o1 v₁ τ₁))) := by
          rcases hd1 with rfl | ⟨_, h1b, _, _⟩
          · apply List.map_congr_left; intro a ha
            cases d0 with
            | none => rfl
            | some x0 =>
              exact lookupSlotDataVal_append_left_of_not_mem fun q hq =>
                pair_pipeResolved_disjoint_dag (o := x0) hsub hsplit.1 hsplit.2 hnov.1 hnov.2 hub01 hus01 hul01 q a hq (.inl ha)
          · simp [h1b]
        have hpm1_eq :
            (((splitPendingByTyDag R_sub v₁ τ₁).2.2.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal t_all)) =
            (((splitPendingByTyDag R_sub v₁ τ₁).2.2.filterMap AbsProj.projBorrowsSlotData?).map
              (lookupSlotDataVal (pipeResolvedOutTableDag R_sub o1 v₁ τ₁))) := by
          rcases hd1 with rfl | ⟨_, _, h1c, _⟩
          · apply List.map_congr_left; intro a ha
            cases d0 with
            | none => rfl
            | some x0 =>
              exact lookupSlotDataVal_append_left_of_not_mem fun q hq =>
                pair_pipeResolved_disjoint_dag (o := x0) hsub hsplit.1 hsplit.2 hnov.1 hnov.2 hub01 hus01 hul01 q a hq (.inr (.inl ha))
          · simp [h1c]
        have hnl0_eq' :
            outerNestedLoanPipeOutputsDag (GF := GF) γt R_sub (pipeResolvedOutTableDag R_sub o0 v₀ τ₀) (outerNestedLoanValsDag R_all v₀ τ₀ v₀_full) ⊢
            outerNestedLoanPipeOutputsDag γt R_sub t_all (outerNestedLoanValsDag R_all v₀ τ₀ v₀_full) := by
          apply outerNestedLoanPipeOutputsDag_congr_table
          intro q hq hc dty _
          rcases hd0 with rfl | ⟨_, _, _, h0d⟩
          · cases d1 with
            | none => rfl
            | some x1 =>
              exact (lookupSlotDataVal_append_eq_left_of_not_mem_right fun p hp => by
                rcases pipeResolvedOutTableDag_keys_props hsplit.2 hp with ⟨_, _, hp1, _⟩ | ⟨_, _, _, hp1, _⟩ | ⟨ℓ', _, _, _, hp1, _⟩
                · intro he; cases ((congrArg Prod.fst hp1).symm.trans he)
                · intro he; cases ((congrArg Prod.fst hp1).symm.trans he)
                · intro he
                  have hSlot : SlotKey.pending ℓ' R_sub = SlotKey.pending q.1 R_sub := (congrArg Prod.fst hp1).symm.trans he
                  cases hSlot
                  have hc0 := outerNestedLoanValsDag_loanMut_count_pos ho0 hq
                  rcases (splitPendingByTyDag_sub_props hsub hsplit.2 hnov.2).2 _ ‹_› with
                    ⟨_, _, heq, _⟩ | ⟨_, _, heq, _, _, _, _, hc1⟩
                  · cases heq
                  · cases heq; have := hul01 q.1; omega).symm
          · exact absurd (h0d q hq) (by cases hg : giveBackDataTy? R_sub q.2.1 <;> simp_all)
        have hnl1_eq' :
            outerNestedLoanPipeOutputsDag (GF := GF) γt R_sub (pipeResolvedOutTableDag R_sub o1 v₁ τ₁) (outerNestedLoanValsDag R_all v₁ τ₁ v₁_full) ⊢
            outerNestedLoanPipeOutputsDag γt R_sub t_all (outerNestedLoanValsDag R_all v₁ τ₁ v₁_full) := by
          apply outerNestedLoanPipeOutputsDag_congr_table
          intro q hq hc dty _
          rcases hd1 with rfl | ⟨_, _, _, h1d⟩
          · cases d0 with
            | none => rfl
            | some x0 =>
              exact (lookupSlotDataVal_append_left_of_not_mem fun p hp => by
                rcases pipeResolvedOutTableDag_keys_props hsplit.1 hp with ⟨_, _, hp1, _⟩ | ⟨_, _, _, hp1, _⟩ | ⟨ℓ', _, _, _, hp1, _⟩
                · intro he; cases ((congrArg Prod.fst hp1).symm.trans he)
                · intro he; cases ((congrArg Prod.fst hp1).symm.trans he)
                · intro he
                  have hSlot : SlotKey.pending ℓ' R_sub = SlotKey.pending q.1 R_sub := (congrArg Prod.fst hp1).symm.trans he
                  cases hSlot
                  have hc1 := outerNestedLoanValsDag_loanMut_count_pos ho1 hq
                  rcases (splitPendingByTyDag_sub_props hsub hsplit.1 hnov.1).2 _ ‹_› with
                    ⟨_, _, heq, _⟩ | ⟨_, _, heq, _, _, _, _, hc0⟩
                  · cases heq
                  · cases heq; have := hul01 q.1; omega).symm
          · exact absurd (h1d q hq) (by cases hg : giveBackDataTy? R_sub q.2.1 <;> simp_all)
        have hlen_bm0 : ((splitPendingByTyDag R_sub v₀ τ₀).2.1.flatMap activeBorrowMutTys).length =
            ((((splitPendingByTyDag R_sub v₀ τ₀).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal t_all)).length := by
          simp only [List.length_map, List.length_flatMap]
          congr 1; apply List.map_congr_left; intro w hw
          rcases ((splitPendingByTyDag_sub_props hsub hsplit.1 hnov.1).1 w hw).1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
        have hlen_pm0 :
            (((splitPendingByTyDag R_sub v₀ τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal t_all)).length =
            ((splitPendingByTyDag R_sub v₀ τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?).length := by simp
        dsimp only [splitPendingByTyDag, outerNestedLoanValsDag]
        simp only [List.flatMap_append, List.map_append, List.filterMap_append]
        isplitl [Hbm0 Hbm1]
        · iapply (absMutBorrowOutputsNested_append hlen_bm0).2
          rw [hbm0_eq, hbm1_eq]
          isplitl [Hbm0]; · iexact Hbm0
          · iexact Hbm1
        · isplitl [Hpm0 Hpm1]
          · iapply (absProjMutOutputs_append hlen_pm0).2
            rw [hpm0_eq, hpm1_eq]
            isplitl [Hpm0]; · iexact Hpm0
            · iexact Hpm1
          · isplitl [Hps0 Hps1]
            · iapply (absProjShrOutputs_append _ _).2
              isplitl [Hps0]; · iexact Hps0
              · iexact Hps1
            · isplitl [Hnl0 Hnl1]
              · iapply outerNestedLoanPipeOutputsDag_append.2
                isplitl [Hnl0]
                · iapply hnl0_eq'; iexact Hnl0
                · iapply hnl1_eq'; iexact Hnl1
              · rw [borLeavesFrac_append]
                iapply (shrTokBag_merge_splitPending hnd0 hnd1 hcov0 hcov1) $$ Hbor0 Hbor1
      dsimp only [pipeResolvedOutTableDag, projResOpt]
      cases hg0 : giveBackDataTy? R_sub τ₀ <;> cases hg1 : giveBackDataTy? R_sub τ₁
      · have hg_pair : giveBackDataTy? R_sub (.pair τ₀ τ₁) = none := by
          simp [giveBackDataTy?, combinePairBackTy, hg0, hg1]
        have hz0 := splitPending_none_outputs_emp_dag (R_sub := R_sub) hsplit.1 ho0 hg0
        have hz1 := splitPending_none_outputs_emp_dag (R_sub := R_sub) hsplit.2 ho1 hg1
        have hsp : splitRegGBsPairDag R_sub τ₀ τ₁ dv_pending = (none, none) := by
          simp [splitRegGBsPairDag, giveBackDataTyDag?, hg0, hg1]
        rw [hg_pair, hsp]; dsimp only
        iintro ⟨Hs0, Hs1⟩ _
        iapply (hcombine none none (.lit .unit) (.lit .unit) (.inr hz0) (.inr hz1))
        isplitl [Hs0]
        · isplitl [Hs0]; · iexact Hs0
          · dsimp only [projResOpt]; rw [hg0]; ipureintro; trivial
        · isplitl [Hs1]; · iexact Hs1
          · dsimp only [projResOpt]; rw [hg1]; ipureintro; trivial
      · next dty1 =>
        have hg_pair : giveBackDataTy? R_sub (.pair τ₀ τ₁) = some dty1 := by
          simp [giveBackDataTy?, combinePairBackTy, hg0, hg1]
        have hz0 := splitPending_none_outputs_emp_dag (R_sub := R_sub) hsplit.1 ho0 hg0
        have hsp : splitRegGBsPairDag R_sub τ₀ τ₁ dv_pending = (none, some dv_pending) := by
          simp [splitRegGBsPairDag, giveBackDataTyDag?, hg0, hg1]
        rw [hg_pair, hsp, projResMut_pair_eq, hg0, hg1]; dsimp only
        iintro ⟨Hs0, Hs1⟩ Hopt
        iapply (hcombine none (some dv_pending) (.lit .unit) dv_pending (.inr hz0) (.inl rfl))
        isplitl [Hs0]
        · isplitl [Hs0]; · iexact Hs0
          · dsimp only [projResOpt]; rw [hg0]; ipureintro; trivial
        · isplitl [Hs1]; · iexact Hs1
          · dsimp only [projResOpt]; rw [hg1]; dsimp only; iexact Hopt
      · next dty0 =>
        have hg_pair : giveBackDataTy? R_sub (.pair τ₀ τ₁) = some dty0 := by
          simp [giveBackDataTy?, combinePairBackTy, hg0, hg1]
        have hz1 := splitPending_none_outputs_emp_dag (R_sub := R_sub) hsplit.2 ho1 hg1
        have hsp : splitRegGBsPairDag R_sub τ₀ τ₁ dv_pending = (some dv_pending, none) := by
          simp [splitRegGBsPairDag, giveBackDataTyDag?, hg0, hg1]
        rw [hg_pair, hsp, projResMut_pair_eq, hg0, hg1]; dsimp only
        iintro ⟨Hs0, Hs1⟩ Hopt
        iapply (hcombine (some dv_pending) none dv_pending (.lit .unit) (.inl rfl) (.inr hz1))
        isplitl [Hs0 Hopt]
        · isplitl [Hs0]; · iexact Hs0
          · dsimp only [projResOpt]; rw [hg0]; dsimp only; iexact Hopt
        · isplitl [Hs1]; · iexact Hs1
          · dsimp only [projResOpt]; rw [hg1]; ipureintro; trivial
      · next dty0 dty1 =>
        have hg_pair : giveBackDataTy? R_sub (.pair τ₀ τ₁) = some (.pair dty0 dty1) := by
          simp [giveBackDataTy?, combinePairBackTy, hg0, hg1]
        rw [hg_pair, projResMut_pair_eq, hg0, hg1]; dsimp only
        cases dv_pending with
        | pair dv₀ dv₁ =>
          have hsp : splitRegGBsPairDag R_sub τ₀ τ₁ (.pair dv₀ dv₁) = (some dv₀, some dv₁) := by
            simp [splitRegGBsPairDag, giveBackDataTyDag?, hg0, hg1]
          rw [hsp]; dsimp only
          iintro ⟨Hs0, Hs1⟩ ⟨Hopt0, Hopt1⟩
          iapply (hcombine (some dv₀) (some dv₁) dv₀ dv₁ (.inl rfl) (.inl rfl))
          isplitl [Hs0 Hopt0]
          · isplitl [Hs0]; · iexact Hs0
            · dsimp only [projResOpt]; rw [hg0]; dsimp only; iexact Hopt0
          · isplitl [Hs1]; · iexact Hs1
            · dsimp only [projResOpt]; rw [hg1]; dsimp only; iexact Hopt1
        | lit _ | rawPtr _ _ | cellId _ | inl _ | inr _ | adt _ _ =>
          iintro _ Hfalse; iexfalso; iexact Hfalse

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerNestedLoanPipeOutputsDag_to_absPendingProjOutputs
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {R_sub R_all : List RegionVar} {ctx₀ : NestedResCtx GF} {loanKeys borKeys : List Loan}
    {γOf : Loan → GName} {inTable extraOut : List ((SlotKey × DataTy) × DataVal)}
    (_hsub : ∀ ρ ∈ R_sub, ρ ∈ R_all) :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList},
      SplitPendingArgOKDag R_all v τ = Bool.true →
      OuterLoansMatchDag R_all L S_sym v τ v_tpl v_full shr_full →
      (∀ ℓ₁ ∈ outerNestedLoanIdsDag R_all v τ, ℓ₁ ∈ loanKeys) →
      ([∗list] q ∈ outerNestedLoanValsDag R_all v τ v_full, splitLoanGhostElem (γOf q.1) q.2.2) -∗
      outerNestedLoanPipeOutputsDag (GF := GF) γt R_sub extraOut (outerNestedLoanValsDag R_all v τ v_full) -∗
        absPendingProjOutputs γt M (splitLoanMultiCtx ctx₀ loanKeys borKeys γOf) inTable
          (splitPendingByTyDag R_sub v τ).2.2
          (((splitPendingByTyDag R_sub v τ).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?).map
            (lookupSlotDataVal extraOut)) := by
  intro v τ v_tpl v_full shr_full hsplit ho hsub_k
  induction ho with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ =>
    simp only [splitPendingByTyDag, outerNestedLoanValsDag, outerNestedLoanPipeOutputsDag,
      List.filterMap_nil, List.map_nil, absPendingProjOutputs]
    iintro _ _; ipureintro; trivial
  | borrowShr _ _ ρ' _ _ _ _ _ _ _ _ =>
    dsimp only [splitPendingByTyDag, outerNestedLoanValsDag, outerNestedLoanPipeOutputsDag]
    by_cases hmem : R_sub.contains ρ' = Bool.true <;>
      simp only [hmem, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil, List.map_nil, absPendingProjOutputs] <;>
      (iintro _ _; ipureintro; trivial)
  | symB σ τ_s _ _ _ =>
    dsimp only [splitPendingByTyDag, outerNestedLoanValsDag, outerNestedLoanPipeOutputsDag]
    split
    · simp only [List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?, List.filterMap_nil,
        List.map_nil, absPendingProjOutputs]
      iintro _ _; ipureintro; trivial
    · simp only [List.filterMap_nil, List.map_nil, absPendingProjOutputs]
      iintro _ _; ipureintro; trivial
  | borrowMut _ _ w τ' _ _ _ hmemAll _ _ ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    simp only [outerNestedLoanValsDag, hmemAll, ↓reduceIte]
    have hsub' : ∀ ℓ₁ ∈ outerNestedLoanIdsDag R_all w τ', ℓ₁ ∈ loanKeys := fun ℓ₁ hℓ₁ => by
      apply hsub_k; dsimp only [outerNestedLoanIdsDag]; rw [hmemAll]; exact hℓ₁
    have ih' := ih hsplit.2 hsub'
    dsimp only [splitPendingByTyDag]; split <;> exact ih'
  | loanMut ℓ_r τ_r _ v_f _ hok _ _ =>
    rcases hok with hb0 | ⟨ρ', τ', rfl, hmemAll, _, _, hns⟩
    · have hnv : outerNestedLoanValsDag R_all (.loanMut ℓ_r τ_r) τ_r v_f = [] := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanValsDag]
      have hnp : (splitPendingByTyDag R_sub (.loanMut ℓ_r τ_r) τ_r).2.2 = [] := by
        cases τ_r <;> dsimp only [splitPendingByTyDag] <;> try rfl
        have hc := ty_containsAnyRegion_false_of_hasBorrows_false (R := R_sub) hb0
        simp [hc]
      rw [hnv, hnp]
      simp only [outerNestedLoanPipeOutputsDag, List.filterMap_nil, List.map_nil, absPendingProjOutputs]
      iintro _ _; ipureintro; trivial
    · have hmemAll' : ρ' ∈ R_all := List.contains_iff_mem.mp hmemAll
      have hregAll : (Ty.refMut ρ' τ').containsAnyRegion R_all = Bool.true := by
        simp only [Ty.containsAnyRegion, List.any_eq_true]
        exact ⟨ρ', hmemAll', by simp [Ty.containsRegion]⟩
      have hmem_k : ℓ_r ∈ loanKeys := by
        apply hsub_k
        simp only [outerNestedLoanIdsDag, hregAll, Bool.and_true, hmemAll, ↓reduceIte]
        exact .head _
      simp only [outerNestedLoanValsDag, hregAll, Bool.and_true, hmemAll, ↓reduceIte]
      have hnf : τ'.hasRef = Bool.false := LLBCSharp.Ty.hasRef_eq_false_of_hasShrBorrows_false hns
      by_cases hconSub : (Ty.refMut ρ' τ').containsAnyRegion R_sub = Bool.true
      · simp only [splitPendingByTyDag, hconSub, ↓reduceIte, outerNestedLoanPipeOutputsDag]
        cases hg : giveBackDataTy? R_sub (.refMut ρ' τ') with
        | none =>
          simp only [List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?, hg, Option.map_none,
            List.filterMap_nil, List.map_nil, absPendingProjOutputs]
          iintro _ _
          isplitl []
          · dsimp only [pendingProjBorrowShrAtom]
            iintro %_ %_ %_ _; imodintro
            dsimp only [ProjResShr]
            rw [ProjResShrCore_refMut, hnf]
            simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
          · ipureintro; trivial
        | some dty =>
          simp only [List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?, hg, Option.map_some,
            List.filterMap_nil, List.map_cons, List.map_nil, absPendingProjOutputs]
          iintro Hfrags Hpipe
          icases BI.BigSepL.bigSepL_cons.mp $$ Hfrags with ⟨#Hfrag_pipe, _⟩
          icases Hpipe with ⟨Hmut, _⟩
          isplitl [Hmut]
          · dsimp only [pendingProjBorrowAtom]
            iintro %v_gb %shr_gb HresLoan
            irevert HresLoan; dsimp only [splitLoanMultiCtx]; simp only [hmem_k, ↓reduceIte]
            iintro ⟨%_, Hfrag_new⟩
            ihave Hagree : splitLoanGhostElem (GF := GF) (γOf ℓ_r) v_gb ∗
                splitLoanGhostElem (GF := GF) (γOf ℓ_r) v_f $$ [Hfrag_new]
            · isplitl [Hfrag_new]
              · iexact Hfrag_new
              · iexact Hfrag_pipe
            irevert Hagree; dsimp only [splitLoanGhostElem]; iintro Hagree
            icases (Iris.ghost_map_elem_agree (H := LLBC.Iris.RtStateF) (γOf ℓ_r)
              (LLBC.Iris.RtLoc.anon 0) .discard .discard v_gb v_f) $$ Hagree with %hv_eq
            subst hv_eq
            imodintro
            isplitl []
            · dsimp only [ProjResShr]
              rw [ProjResShrCore_refMut, hnf]
              simp only [Bool.false_eq_true, ↓reduceIte]; ipureintro; trivial
            · iexact Hmut
          · ipureintro; trivial
      · simp only [splitPendingByTyDag, hconSub, Bool.false_eq_true, ↓reduceIte,
          List.filterMap_nil, List.map_nil, absPendingProjOutputs]
        iintro _ _; ipureintro; trivial
  | left _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    exact ih hsplit.2 hsub_k
  | pair v₀ v₁ τ₀ τ₁ _ _ v₀_f v₁_f _ _ ho0 ho1 ih0 ih1 =>
    simp only [SplitPendingArgOKDag, Bool.and_eq_true] at hsplit
    simp only [outerNestedLoanValsDag, splitPendingByTyDag, List.filterMap_append, List.map_append]
    let p₀ := (splitPendingByTyDag R_sub v₀ τ₀).2.2
    let p₁ := (splitPendingByTyDag R_sub v₁ τ₁).2.2
    let hvs₀ := (p₀.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal extraOut)
    let hvs₁ := (p₁.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal extraOut)
    have hlen₀ : hvs₀.length = (p₀.filterMap AbsProj.pendingProjBorrowsSlotData?).length := by simp [hvs₀]
    iintro Hfrags Hpipe
    icases (BI.BigSepL.bigSepL_append (l₁ := outerNestedLoanValsDag R_all v₀ τ₀ v₀_f)
      (l₂ := outerNestedLoanValsDag R_all v₁ τ₁ v₁_f)).mp $$ Hfrags with ⟨Hf0, Hf1⟩
    icases outerNestedLoanPipeOutputsDag_append.mp $$ Hpipe with ⟨Hp0, Hp1⟩
    iapply (absPendingProjOutputs_append' (ps₀ := p₀) (ps₁ := p₁) (hvs₀ := hvs₀) (hvs₁ := hvs₁) hlen₀).2
    isplitl [Hf0 Hp0]
    · iapply (ih0 hsplit.1 (fun x hx => hsub_k x (List.mem_append_left _ hx))) $$ Hf0 Hp0
    · iapply (ih1 hsplit.2 (fun x hx => hsub_k x (List.mem_append_right _ hx))) $$ Hf1 Hp1

theorem splitPendingPipeMulti {M : CoPset} {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {ρ ρ' : SemEnv Eff} {ctx₀ : NestedResCtx GF}
    {loanKeys borKeys : List Loan} {γOf : Loan → GName}
    {q_req f_out : FracMap} {A_pipe : RegionAbs} {pre_p suf_p : List AbsProj}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_sub R_all : List RegionVar}
    {v_tpl : LLBC.Val} {dv_v : DataVal} {shr_full : ShrList}
    {bs : List (RegionVar × Loan × PosFrac)} {absId : AbsId}
    {extraOuts_pipe extraIn_pipe : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts_pipe extraShrIn_pipe : List (AbsId × IProp GF)}
    (hsub : ∀ ρ ∈ R_sub, ρ ∈ R_all)
    (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_sub] ++ suf_p)
    (hsplit : SplitPendingArgOKDag R_all v_gb τ_in = Bool.true)
    (hnov : SplitPendingTargetNoOverlap R_sub v_gb τ_in = Bool.true)
    (hm : SplitPendingValMatchDag R_all L S S_sym v_gb τ_in v_tpl dv_v shr_full bs)
    (hctxWF : UniversalNestedCtxWF ctx₀)
    (hsub_keys : ∀ ℓ₁ ∈ outerNestedLoanIdsDag R_all v_gb τ_in, ℓ₁ ∈ loanKeys)
    (hbor_sub : ∀ ℓ_m ∈ nestedBorrowMutIds v_gb τ_in, ℓ_m ∈ borKeys)
    (hnoDupPipeProj : ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ (splitPendingByTyDag R_sub v_gb τ_in).2.2 →
      (SlotKey.symProj σ R) ∉ A_pipe.projBorrowsData.map Prod.fst)
    (hnoOtherPend_pipe : ∀ p ∈ pre_p ++ suf_p,
      ¬ (p.isPendingProjBorrows = Bool.true ∧
         ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTyDag R_sub v_gb τ_in).2.2 ∧
           p.containsLoan ℓ' = Bool.true))
    (huniq_b_gb : ∀ ℓ_b, v_gb.countBorrowMut ℓ_b ≤ 1)
    (huniq_s_gb : ∀ σ, nestedCountSym σ v_gb ≤ 1)
    (huniq_l_gb : ∀ ℓ_r, v_gb.countLoanMut ℓ_r ≤ 1)
    (hno_ℓ_gb : v_gb.countLoanMut ℓ = 0)
    (huniq_b_disj : ∀ ℓ_b, (A_pipe.vals.map (Val.countBorrowMut ℓ_b)).sum + v_gb.countBorrowMut ℓ_b ≤ 1)
    (_hnd_in : (A_pipe.allInSlotData ctx₀.edgeChildTys).Nodup)
    (hnd_out : A_pipe.allOutSlotData.Nodup)
    (_hnd_out' : ({ A_pipe with
      vals := A_pipe.vals ++ (splitPendingByTyDag R_sub v_gb τ_in).2.1,
      projs := pre_p ++ suf_p ++ (splitPendingByTyDag R_sub v_gb τ_in).2.2,
      noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_sub v_gb } : RegionAbs).allOutSlotData.Nodup)
    (hwaitsPipe : absId ∈ A_pipe.waitsOn)
    (hback' : ∃ oldBack, ρ.getBack A_pipe.absId = some oldBack ∧
      ρ'.getBack A_pipe.absId = some (fun pipeInVals =>
        let pipe_vals := (splitPendingByTyDag R_sub v_gb τ_in).2.1
        let pipe_projs := (splitPendingByTyDag R_sub v_gb τ_in).2.2
        let A_pipe' : RegionAbs := { A_pipe with
          vals := A_pipe.vals ++ pipe_vals,
          projs := pre_p ++ suf_p ++ pipe_projs,
          noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_sub v_gb }
        LeanDev.ITree.ITree.bind (oldBack pipeInVals) fun pipeOutVals =>
          let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
          let dv_pending := match giveBackDataTyDag? R_sub τ_in with
            | some dty => lookupSlotDataVal oldOutTable (.pending ℓ R_sub, dty)
            | none => .lit .unit
          let extraOut := pipeResolvedOutTableDag R_sub dv_pending v_gb τ_in
          .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
            pipeOutVals.drop A_pipe.allOutSlotData.length))) :
    let ctx := splitLoanMultiCtx ctx₀ loanKeys borKeys γOf
    let pipe_vals := (splitPendingByTyDag R_sub v_gb τ_in).2.1
    let pipe_projs := (splitPendingByTyDag R_sub v_gb τ_in).2.2
    let A_pipe' : RegionAbs := { A_pipe with
      vals := A_pipe.vals ++ pipe_vals,
      projs := pre_p ++ suf_p ++ pipe_projs,
      noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_sub v_gb }
    let P : List DataVal → IProp GF := fun _ =>
      iprop(∃ v_full,
        ⌜OuterLoansMatchDag R_all L S_sym v_gb τ_in v_tpl v_full shr_full⌝ ∗
        ([∗list] q ∈ outerNestedLoanValsDag R_all v_gb τ_in v_full,
          splitLoanGhostElem (γOf q.1) q.2.2) ∗
        ∃ dv_loan, ctx.resLoan ℓ v_full shr_full dv_loan)
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A_pipe
        extraOuts_pipe extraIn_pipe extraShrOuts_pipe extraShrIn_pipe -∗
    OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req (FracMap.add f_out (borLeavesFrac R_sub bs)) A_pipe'
      extraOuts_pipe (extraIn_pipe ++ [(absId, P)])
      extraShrOuts_pipe (extraShrIn_pipe ++ [(absId, (iprop(emp) : IProp GF))]) := by
  intro ctx pipe_vals pipe_projs A_pipe' P
  have hsub_props := splitPendingByTyDag_sub_props hsub hsplit hnov
  have hpipeV := hsub_props.1
  have hpipeP := hsub_props.2
  have hpipe_p_simple : ∀ p ∈ pipe_projs,
      (∃ σ τ_s, p = .projBorrows σ τ_s R_sub) ∨ (∃ ℓ_r τ_r, p = .pendingProjBorrows ℓ_r τ_r R_sub) :=
    fun q hq => by
      rcases hpipeP q hq with ⟨σ, τ_s, he, _⟩ | ⟨ℓ_r, τ_r, he, _⟩
      · exact .inl ⟨σ, τ_s, he⟩
      · exact .inr ⟨ℓ_r, τ_r, he⟩
  have hpipe_p_noShr : ∀ p ∈ pipe_projs,
      (∃ σ τ_s, p = .projBorrows σ τ_s R_sub) ∨
      (∃ ℓ_r ρ' τ', p = .pendingProjBorrows ℓ_r (.refMut ρ' τ') R_sub ∧ τ'.hasShrBorrows = Bool.false) :=
    fun q hq => by
      rcases hpipeP q hq with ⟨σ, τ_s, he, _⟩ | ⟨ℓ_r, τ_r, he, _, hlo, htb, _⟩
      · exact .inl ⟨σ, τ_s, he⟩
      · rcases hlo with h0 | ⟨ρ', τ', rfl, _, _, _, hns⟩
        · rw [h0] at htb; cases htb
        · exact .inr ⟨ℓ_r, ρ', τ', he, hns⟩
  obtain ⟨oldBack, hv_back_old, hv_back_new⟩ := hback'
  have hls_A : ∀ ℓ', A_pipe'.containsLoanShr ℓ' = A_pipe.containsLoanShr ℓ' := fun ℓ' => by
    have hnone : (pipe_vals.any (Val.containsLoanShr ℓ')) = Bool.false :=
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h
        obtain ⟨_, hls, _⟩ := hpipeV w hw
        rw [congrFun hls ℓ'] at hc; cases hc
    simp [RegionAbs.containsLoanShr, A_pipe', List.any_append, hnone]
  have hlm_nil_pipe : pipe_vals.flatMap activeLoanMutTys = [] := by
    rw [List.flatMap_eq_nil_iff]; intro w hw
    rcases (hpipeV w hw).1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hlm_A : regionAbsLoanMutTys A_pipe' = regionAbsLoanMutTys A_pipe := by
    simp [regionAbsLoanMutTys, A_pipe', List.flatMap_append, hlm_nil_pipe]
  have hnl_A : A_pipe'.numLoansMut = A_pipe.numLoansMut := by
    rw [← regionAbsLoanMutTys_length A_pipe', ← regionAbsLoanMutTys_length A_pipe, hlm_A]
  have hnone_l_pipe : pipe_projs.filterMap AbsProj.projLoansSlotData? = [] := by
    rw [List.filterMap_eq_nil_iff]; intro p hp
    rcases hpipe_p_simple p hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hnone_pl_pipe : pipe_projs.filterMap AbsProj.pendingProjLoansSlotData? = [] := by
    rw [List.filterMap_eq_nil_iff]; intro p hp
    rcases hpipe_p_simple p hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hpl_A : A_pipe'.projLoansData = A_pipe.projLoansData := by
    simp [RegionAbs.projLoansData, A_pipe', hpending, List.filterMap_append, List.filterMap_cons,
      hnone_l_pipe, AbsProj.projLoansSlotData?]
  have hppl_A : A_pipe'.pendingProjLoansData = A_pipe.pendingProjLoansData := by
    simp [RegionAbs.pendingProjLoansData, A_pipe', hpending, List.filterMap_append, List.filterMap_cons,
      hnone_pl_pipe, AbsProj.pendingProjLoansSlotData?]
  have hnin_A : A_pipe'.numInSlots = A_pipe.numInSlots := by
    rw [show A_pipe'.numInSlots = A_pipe'.numLoansMutI + A_pipe'.projLoansData.length from RegionAbs.numInSlots_eq A_pipe',
        show A_pipe.numInSlots = A_pipe.numLoansMutI + A_pipe.projLoansData.length from RegionAbs.numInSlots_eq A_pipe,
        show A_pipe'.numLoansMutI = A_pipe'.numLoansMut from rfl, show A_pipe.numLoansMutI = A_pipe.numLoansMut from rfl,
        hnl_A, hpl_A]
  have hallIn_A : A_pipe'.allInSlotData ctx.edgeChildTys = A_pipe.allInSlotData ctx.edgeChildTys := by
    dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
    rw [loansMutData_eq_map' A_pipe', loansMutData_eq_map' A_pipe, hlm_A, hpl_A, hppl_A]; rfl
  have hbm_A : regionAbsBorrowMutTys A_pipe' = regionAbsBorrowMutTys A_pipe ++ pipe_vals.flatMap activeBorrowMutTys := by
    simp [regionAbsBorrowMutTys, A_pipe', List.flatMap_append]
  have hbmData_A : A_pipe'.borrowsMutData = A_pipe.borrowsMutData ++ pipe_vals.flatMap Val.activeBorrowsMutData := by
    simp [RegionAbs.borrowsMutData, A_pipe', List.flatMap_append]
  have hpbData_A : A_pipe'.projBorrowsData = (pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData? ++
      pipe_projs.filterMap AbsProj.projBorrowsSlotData? := by
    simp [RegionAbs.projBorrowsData, A_pipe', List.filterMap_append]
  have hpbData_old : A_pipe.projBorrowsData = (pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData? := by
    simp [RegionAbs.projBorrowsData, hpending, List.filterMap_append, List.filterMap_cons, AbsProj.projBorrowsSlotData?]
  have hpshIn_eq : absProjShrInputs (GF := GF) γt S_sym A_pipe'.projs ⊣⊢ absProjShrInputs γt S_sym A_pipe.projs := by
    have hpipe_nil : absProjShrInputs (GF := GF) γt S_sym pipe_projs = iprop(emp) := by
      have : ∀ ps, (∀ p ∈ ps, (∃ σ τ_s, p = .projBorrows σ τ_s R_sub) ∨
          (∃ ℓ_r τ_r, p = .pendingProjBorrows ℓ_r τ_r R_sub)) →
          absProjShrInputs (GF := GF) γt S_sym ps = iprop(emp) := by
        intro ps hps; induction ps with
        | nil => rfl
        | cons p ps ih =>
          rcases hps p (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
            exact ih fun q hq => hps q (.tail _ hq)
      exact this pipe_projs hpipe_p_simple
    calc absProjShrInputs γt S_sym (pre_p ++ suf_p ++ pipe_projs)
        ⊣⊢ absProjShrInputs γt S_sym (pre_p ++ suf_p) ∗ absProjShrInputs γt S_sym pipe_projs :=
          absProjShrInputs_append' _ _
      _ ⊣⊢ absProjShrInputs γt S_sym (pre_p ++ suf_p) := by rw [hpipe_nil]; exact BI.sep_emp
      _ ⊣⊢ absProjShrInputs γt S_sym pre_p ∗ absProjShrInputs γt S_sym suf_p :=
          absProjShrInputs_append' _ _
      _ ⊣⊢ absProjShrInputs γt S_sym A_pipe.projs := by
          rw [hpending, List.append_assoc]
          exact ((BI.sep_congr_right .rfl).trans
            (absProjShrInputs_append' pre_p ([.pendingProjBorrows ℓ τ_in R_sub] ++ suf_p)).symm)
  have hppshIn_eq : absPendingProjShrInputs (GF := GF) γt ctx A_pipe'.projs ⊣⊢ absPendingProjShrInputs γt ctx A_pipe.projs := by
    have hpipe_nil : absPendingProjShrInputs (GF := GF) γt ctx pipe_projs = iprop(emp) := by
      have : ∀ ps, (∀ p ∈ ps, (∃ σ τ_s, p = .projBorrows σ τ_s R_sub) ∨
          (∃ ℓ_r τ_r, p = .pendingProjBorrows ℓ_r τ_r R_sub)) →
          absPendingProjShrInputs (GF := GF) γt ctx ps = iprop(emp) := by
        intro ps hps; induction ps with
        | nil => rfl
        | cons p ps ih =>
          rcases hps p (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
            exact ih fun q hq => hps q (.tail _ hq)
      exact this pipe_projs hpipe_p_simple
    calc absPendingProjShrInputs γt ctx (pre_p ++ suf_p ++ pipe_projs)
        ⊣⊢ absPendingProjShrInputs γt ctx (pre_p ++ suf_p) ∗ absPendingProjShrInputs γt ctx pipe_projs :=
          absPendingProjShrInputs_append' _ _
      _ ⊣⊢ absPendingProjShrInputs γt ctx (pre_p ++ suf_p) := by rw [hpipe_nil]; exact BI.sep_emp
      _ ⊣⊢ absPendingProjShrInputs γt ctx pre_p ∗ absPendingProjShrInputs γt ctx suf_p :=
          absPendingProjShrInputs_append' _ _
      _ ⊣⊢ absPendingProjShrInputs γt ctx A_pipe.projs := by
          rw [hpending, List.append_assoc]
          exact ((BI.sep_congr_right .rfl).trans
            (absPendingProjShrInputs_append' pre_p ([.pendingProjBorrows ℓ τ_in R_sub] ++ suf_p)).symm)
  have hpshOut_split : (absProjShrOutputs (GF := GF) γt S_sym A_pipe.projs ∗ absProjShrOutputs γt S_sym pipe_projs) ⊢
      absProjShrOutputs γt S_sym A_pipe'.projs := by
    have h1 : absProjShrOutputs (GF := GF) γt S_sym A_pipe.projs ⊢ absProjShrOutputs γt S_sym (pre_p ++ suf_p) := by
      rw [hpending, List.append_assoc]
      iintro H
      icases (absProjShrOutputs_append pre_p _).mp $$ H with ⟨H1, H2⟩
      icases (absProjShrOutputs_append [.pendingProjBorrows ℓ τ_in R_sub] suf_p).mp $$ H2 with ⟨_, H3⟩
      iapply (absProjShrOutputs_append pre_p suf_p).mpr; iframe H1 H3
    iintro ⟨Ha, Hp⟩
    iapply (absProjShrOutputs_append (pre_p ++ suf_p) pipe_projs).mpr
    isplitl [Ha]; · iapply h1; iexact Ha
    · iexact Hp
  have hppshOut_split : absPendingProjShrOutputs (GF := GF) γt M ctx A_pipe.projs ⊢
      absPendingProjShrOutputs γt M ctx A_pipe'.projs := by
    rw [hpending, List.append_assoc]
    iintro H
    icases (absPendingProjShrOutputs_append' pre_p _).mp $$ H with ⟨H1, H2⟩
    icases (absPendingProjShrOutputs_append' [.pendingProjBorrows ℓ τ_in R_sub] suf_p).mp $$ H2 with ⟨_, H3⟩
    iapply (absPendingProjShrOutputs_append' (pre_p ++ suf_p) pipe_projs).mpr
    isplitl [H1 H3]
    · iapply (absPendingProjShrOutputs_append' pre_p suf_p).mpr; iframe H1 H3
    · iapply (absPendingProjShrOutputs_pipeProjs_emp_dag hpipe_p_noShr); ipureintro; trivial
  iintro HA
  irevert HA; dsimp only [OwnAbsEntryNested]
  have hisStatic_pipe : A_pipe'.isStatic = A_pipe.isStatic := rfl
  rw [hisStatic_pipe]
  by_cases hs_pipe : A_pipe.isStatic = Bool.true
  · simp only [hs_pipe, ↓reduceIte]
    iintro ⟨_, %_, _, _, _, %hwf, _⟩
    have hp := ((RegionAbs.staticWFExt_iff A_pipe).mp hwf).1
    rw [hpending] at hp; simp at hp
  have hns_pipe : A_pipe.isStatic = Bool.false := Bool.eq_false_iff.mpr hs_pipe
  simp only [hns_pipe, Bool.false_eq_true, ↓reduceIte]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hv_back, %hq_req, %happlied_no, %hexIn_mem⟩, Hraw, Hpsh_own, Hpmh_own, Hres_own, Hinterp⟩
  rw [hv_back_old] at hv_back; cases hv_back
  irevert Hinterp; dsimp only [InterpAbsNested]; iintro ⟨%hbr_old, Hinterp_both⟩
  isplitl []
  · have hmono : ∀ ℓ_s p ℓ', NestedShrTriple A_pipe'.vals ℓ_s p ℓ' →
        NestedShrTriple A_pipe.vals ℓ_s p ℓ' := fun ℓ_s p ℓ' ⟨z, hz, hzt⟩ => by
      change z ∈ A_pipe'.vals at hz
      simp only [A_pipe', List.mem_append] at hz
      rcases hz with hz | hz
      · exact ⟨z, hz, hzt⟩
      · rcases (hpipeV z hz).1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> cases hzt
    iapply (TriplesAddrAgree.mono hmono) $$ Hag
  iexists _, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro
    refine ⟨hv_back_new, fun ℓ' h => by rw [hls_A]; exact hq_req ℓ' h, happlied_no, fun p hp => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hexIn_mem p hp
    · exact hwaitsPipe
  iframe Hraw Hpsh_own Hpmh_own Hres_own
  dsimp only [InterpAbsNested]
  isplitl []
  · ipureintro; intro ℓ'
    have h1 := hbr_old ℓ'
    have h2 := splitPendingValMatchDag_borLeaves_isSome (R_sub := R_sub) hm ℓ'
    dsimp only [RegionAbs.containsTopBorrowShrRes, A_pipe']
    rw [List.any_append]
    change (FracMap.add f_out (borLeavesFrac R_sub bs) ℓ').isSome =
      (A_pipe.containsTopBorrowShrRes ℓ' || (splitPendingByTyDag R_sub v_gb τ_in).2.1.any (Val.containsTopBorrowShrRes ℓ'))
    rw [← h1, ← h2, FracMap.add_apply]
    cases f_out ℓ' <;> cases borLeavesFrac R_sub bs ℓ' <;> simp [optQpAdd]
  isplit
  · iintro %hpure %ls_in %hls_in Hbag Hraw_in Hpsh_in Hpsi Hpp_sh Hch_sh HexShr_in
    have hpure_parts : (ITree.Iris.pureShrM GF Eff = Bool.true ∧ A_pipe.noPureShr = Bool.false) ∧
        noShrPipeSymB R_sub v_gb = Bool.true := by
      simp only [A_pipe', Bool.or_eq_false_iff, Bool.not_eq_false'] at hpure
      exact ⟨⟨hpure.1, hpure.2.1⟩, hpure.2.2⟩
    have hbs_nil : bs = [] := splitPendingValMatchDag_borLeaves_empty_of_noShrPipeSymB hm hpure_parts.2
    icases (extraShrEval_append extraShrIn_pipe [(absId, (iprop(emp) : IProp GF))]).mp $$ HexShr_in with ⟨HexShr_old, _⟩
    icases BI.and_elim_l $$ Hinterp_both with Hsh_fn
    ihave Hsh_res := Hsh_fn $$ %hpure_parts.1 %ls_in %hls_in Hbag Hraw_in Hpsh_in [Hpsi] [Hpp_sh] [Hch_sh] HexShr_old
    · iapply hpshIn_eq.1; iexact Hpsi
    · iapply hppshIn_eq.1; iexact Hpp_sh
    · iexact Hch_sh
    imod Hsh_res with ⟨%ls_out, %hls_out, Hbag_out, Hps_out, Hpp_out, Hch_so, HexShr_out⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; rw [hbs_nil, borLeavesFrac_nil, FracMap.add_empty]; exact hls_out
    rw [hbs_nil, borLeavesFrac_nil, FracMap.add_empty]
    iframe Hbag_out Hch_so HexShr_out
    isplitl [Hps_out]
    · iapply hpshOut_split
      isplitl [Hps_out]; · iexact Hps_out
      · iapply (absProjShrOutputs_pipeProjs_emp_of_noShrPipeSymB_dag hsplit hpure_parts.2 hm)
        ipureintro; trivial
    · iapply hppshOut_split; iexact Hpp_out
  · icases BI.and_elim_r $$ Hinterp_both with Hinterp_fn
    iintro %allIns %nestedIns %Φ_p %Ψ %ls_in ⟨%hallIn_len, %hls_in⟩ Hwp_new Hinputs Hpmut Hpending_in Hchild_in
      Hch_sh Hpm Hres_in HexIn_eval HexShr_in Hbag Hraw_in Hpsh Hpsi
    icases (extraInsEval_append ctx A_pipe.absId extraIn_pipe [(absId, P)] _).mp $$ HexIn_eval with ⟨HexIn_old, HP⟩
    icases (extraShrEval_append extraShrIn_pipe [(absId, (iprop(emp) : IProp GF))]).mp $$ HexShr_in with ⟨HexShr_old, _⟩
    irevert HP; dsimp only [extraInsEval, List.foldr_cons, List.foldr_nil, P]
    iintro ⟨⟨%v_full, %houter_m, #Hfrags, %dv_loan, HresLoan⟩, _⟩
    irevert Hwp_new
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
    iintro Hwp_new
    let Ψ_pipe : List DataVal → IProp GF := fun pipeOutVals =>
      LeanDev.ITree.Iris.wpMWithFail (E := Eff) M Φ_p
        (LeanDev.ITree.ITree.ret (E := LeanDev.ITree.BaseE ⊕ₑ Eff)
          (A_pipe'.allOutSlotData.map (lookupSlotDataVal
            (pipeResolvedOutTableDag R_sub
              (match giveBackDataTyDag? R_sub τ_in with
               | some dty => lookupSlotDataVal (A_pipe.allOutSlotData.zip pipeOutVals) (.pending ℓ R_sub, dty)
               | none => .lit .unit) v_gb τ_in ++ A_pipe.allOutSlotData.zip pipeOutVals)) ++
            pipeOutVals.drop A_pipe.allOutSlotData.length)) Ψ
    have hallIn_len' : allIns.length = (A_pipe.allInSlotData ctx.edgeChildTys).length := by rw [← hallIn_A]; exact hallIn_len
    have hpmut_eq : absProjMutInputs (GF := GF) γt S_sym A_pipe'.projs
          ((allIns.drop A_pipe'.numLoansMut).take A_pipe'.projLoansData.length) ⊣⊢
        absProjMutInputs γt S_sym A_pipe.projs
          ((allIns.drop A_pipe.numLoansMut).take A_pipe.projLoansData.length) := by
      rw [hnl_A, hpl_A]
      have hlen_l : ((allIns.drop A_pipe.numLoansMut).take A_pipe.projLoansData.length).length =
          (pre_p.filterMap AbsProj.projLoansSlotData?).length + (suf_p.filterMap AbsProj.projLoansSlotData?).length := by
        have h1 : A_pipe.projLoansData.length ≤ (allIns.drop A_pipe.numLoansMut).length := by
          rw [List.length_drop, hallIn_len', RegionAbs.allInSlotData, List.length_append, List.length_append,
            RegionAbs.inSlotData_length]
          rw [show A_pipe.numLoansMutI = A_pipe.numLoansMut from rfl]
          omega
        rw [List.length_take_of_le h1]
        simp [RegionAbs.projLoansData, hpending, List.filterMap_cons, List.filterMap_append, AbsProj.projLoansSlotData?]
      let vs := (allIns.drop A_pipe.numLoansMut).take A_pipe.projLoansData.length
      calc absProjMutInputs γt S_sym (pre_p ++ suf_p ++ pipe_projs) vs
          ⊣⊢ absProjMutInputs γt S_sym (pre_p ++ suf_p) vs ∗ absProjMutInputs γt S_sym pipe_projs [] := by
            conv => lhs; rw [← List.append_nil vs]
            exact absProjMutInputs_append' (ps₀ := pre_p ++ suf_p) (ps₁ := pipe_projs) (hvs₀ := vs) (hvs₁ := [])
              (by rw [hlen_l, List.filterMap_append, List.length_append])
        _ ⊣⊢ absProjMutInputs γt S_sym (pre_p ++ suf_p) vs := by
            have hpipe_e : absProjMutInputs (GF := GF) γt S_sym pipe_projs [] = iprop(emp) := by
              have hgo : ∀ ps, (∀ q ∈ ps, (∃ σ τ_s, q = .projBorrows σ τ_s R_sub) ∨
                  (∃ ℓ_r τ_r, q = .pendingProjBorrows ℓ_r τ_r R_sub)) →
                  absProjMutInputs (GF := GF) γt S_sym ps [] = iprop(emp) := by
                intro ps hps; induction ps with
                | nil => rfl
                | cons q qs ih =>
                  rcases hps q (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                    exact ih (fun r hr => hps r (.tail _ hr))
              exact hgo pipe_projs hpipe_p_simple
            rw [hpipe_e]; exact BI.sep_emp
        _ ⊣⊢ absProjMutInputs γt S_sym pre_p (vs.take (pre_p.filterMap AbsProj.projLoansSlotData?).length) ∗
            absProjMutInputs γt S_sym suf_p (vs.drop (pre_p.filterMap AbsProj.projLoansSlotData?).length) := by
            conv => lhs; rw [← List.take_append_drop (pre_p.filterMap AbsProj.projLoansSlotData?).length vs]
            refine absProjMutInputs_append' (ps₀ := pre_p) (ps₁ := suf_p) (List.length_take_of_le (by rw [hlen_l]; omega))
        _ ⊣⊢ absProjMutInputs γt S_sym A_pipe.projs vs := by
            rw [hpending, List.append_assoc]
            conv => rhs; rw [← List.take_append_drop (pre_p.filterMap AbsProj.projLoansSlotData?).length vs]
            exact ((BI.sep_congr_right .rfl).trans
              (absProjMutInputs_append' (ps₀ := pre_p) (ps₁ := .pendingProjBorrows ℓ τ_in R_sub :: suf_p)
                (List.length_take_of_le (by rw [hlen_l]; omega))).symm)
    have hppin_eq : absPendingProjInputs (GF := GF) γt ctx A_pipe'.projs
          ((allIns.drop A_pipe'.numInSlots).take A_pipe'.pendingProjLoansData.length) ⊣⊢
        absPendingProjInputs γt ctx A_pipe.projs
          ((allIns.drop A_pipe.numInSlots).take A_pipe.pendingProjLoansData.length) := by
      rw [hnin_A, hppl_A]
      have h1 : A_pipe.pendingProjLoansData.length ≤ (allIns.drop A_pipe.numInSlots).length := by
        rw [List.length_drop, hallIn_len', RegionAbs.allInSlotData, List.length_append, List.length_append,
          RegionAbs.inSlotData_length]
        have hns := RegionAbs.numInSlots_eq A_pipe
        dsimp only [RegionAbs.numLoansMut] at hns
        dsimp only [RegionAbs.projLoansData]
        omega
      let vs := (allIns.drop A_pipe.numInSlots).take A_pipe.pendingProjLoansData.length
      have hlen_p : vs.length = (pre_p.filterMap AbsProj.pendingProjLoansSlotData?).length +
          (suf_p.filterMap AbsProj.pendingProjLoansSlotData?).length := by
        rw [List.length_take_of_le h1]
        simp [RegionAbs.pendingProjLoansData, hpending, List.filterMap_cons, List.filterMap_append, AbsProj.pendingProjLoansSlotData?]
      calc absPendingProjInputs γt ctx (pre_p ++ suf_p ++ pipe_projs) vs
          ⊣⊢ absPendingProjInputs γt ctx (pre_p ++ suf_p) vs ∗ absPendingProjInputs γt ctx pipe_projs [] := by
            conv => lhs; rw [← List.append_nil vs]
            exact absPendingProjInputs_append' (ps₀ := pre_p ++ suf_p) (ps₁ := pipe_projs) (hvs₀ := vs) (hvs₁ := [])
              (by rw [hlen_p, List.filterMap_append, List.length_append])
        _ ⊣⊢ absPendingProjInputs γt ctx (pre_p ++ suf_p) vs := by
            have hpipe_e : absPendingProjInputs (GF := GF) γt ctx pipe_projs [] = iprop(emp) := by
              have hgo : ∀ ps, (∀ q ∈ ps, (∃ σ τ_s, q = .projBorrows σ τ_s R_sub) ∨
                  (∃ ℓ_r τ_r, q = .pendingProjBorrows ℓ_r τ_r R_sub)) →
                  absPendingProjInputs (GF := GF) γt ctx ps [] = iprop(emp) := by
                intro ps hps; induction ps with
                | nil => rfl
                | cons q qs ih =>
                  rcases hps q (.head _) with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
                    exact ih (fun r hr => hps r (.tail _ hr))
              exact hgo pipe_projs hpipe_p_simple
            rw [hpipe_e]; exact BI.sep_emp
        _ ⊣⊢ absPendingProjInputs γt ctx pre_p (vs.take (pre_p.filterMap AbsProj.pendingProjLoansSlotData?).length) ∗
            absPendingProjInputs γt ctx suf_p (vs.drop (pre_p.filterMap AbsProj.pendingProjLoansSlotData?).length) := by
            conv => lhs; rw [← List.take_append_drop (pre_p.filterMap AbsProj.pendingProjLoansSlotData?).length vs]
            refine absPendingProjInputs_append' (ps₀ := pre_p) (ps₁ := suf_p) (List.length_take_of_le (by rw [hlen_p]; omega))
        _ ⊣⊢ absPendingProjInputs γt ctx A_pipe.projs vs := by
            rw [hpending, List.append_assoc]
            conv => rhs; rw [← List.take_append_drop (pre_p.filterMap AbsProj.pendingProjLoansSlotData?).length vs]
            exact ((BI.sep_congr_right .rfl).trans
              (absPendingProjInputs_append' (ps₀ := pre_p) (ps₁ := .pendingProjBorrows ℓ τ_in R_sub :: suf_p)
                (List.length_take_of_le (by rw [hlen_p]; omega))).symm)
    ihave Hres_vs := Hinterp_fn $$ %allIns %nestedIns %Φ_p %Ψ_pipe %ls_in %(⟨hallIn_len', hls_in⟩)
      [Hwp_new] [Hinputs] [Hpmut] [Hpending_in] [Hchild_in] Hch_sh Hpm Hres_in [HexIn_old] HexShr_old Hbag Hraw_in Hpsh [Hpsi]
    · dsimp only [Ψ_pipe, LeanDev.ITree.Iris.wpMWithFail]; iexact Hwp_new
    · rw [← hlm_A, ← hnl_A]; iexact Hinputs
    · iapply hpmut_eq.1; iexact Hpmut
    · iapply hppin_eq.1; iexact Hpending_in
    · rw [← hnin_A, ← hppl_A]; iexact Hchild_in
    · rw [hallIn_A]; iexact HexIn_old
    · iapply hpshIn_eq.1; iexact Hpsi
    imod Hres_vs with ⟨%pipeOutVals, %ls_out, ⟨%hout_len, %hls_out⟩,
      HΨ_pipe, Hkp_old, Hpm_old, Hpp_old, Hres_old, Hrem_old, Hch_so, Hbag_out, Hps_old, HexOut_old, HexShr_out⟩
    irevert HΨ_pipe; dsimp only [Ψ_pipe, LeanDev.ITree.Iris.wpMWithFail]
    rw [LeanDev.ITree.Iris.wpWithFail_ret]; iintro HΨ_pipe
    have hle_allOut_old : A_pipe.allOutSlotData.length ≤ pipeOutVals.length := by rw [hout_len]; omega
    let pipeOutCore := pipeOutVals.take A_pipe.allOutSlotData.length
    have hout_len_pipe : pipeOutCore.length = A_pipe.allOutSlotData.length :=
      List.length_take_of_le hle_allOut_old
    let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
    have holdOut_eq : oldOutTable = A_pipe.allOutSlotData.zip pipeOutCore :=
      zip_eq_zip_take_right A_pipe.allOutSlotData pipeOutVals
    let dv_pending := match giveBackDataTyDag? R_sub τ_in with
      | some dty => lookupSlotDataVal oldOutTable (.pending ℓ R_sub, dty)
      | none => .lit .unit
    let extraOut := pipeResolvedOutTableDag R_sub dv_pending v_gb τ_in
    let newOutVals := A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
      pipeOutVals.drop A_pipe.allOutSlotData.length
    have hnout_A : A_pipe.numOutSlots = A_pipe.numBorrowsMut + A_pipe.projBorrowsData.length := by
      rw [show A_pipe.numBorrowsMut = A_pipe.numBorrowsMutI from rfl]; exact RegionAbs.numOutSlots_eq A_pipe
    have hallOut_old_len : A_pipe.allOutSlotData.length = A_pipe.numOutSlots + A_pipe.pendingProjBorrowsData.length := by
      rw [RegionAbs.allOutSlotData, List.length_append, RegionAbs.outSlotData_length,
        show A_pipe.numBorrowsMutI = A_pipe.numBorrowsMut from rfl, ← hnout_A]
    have hpp_len : (pipeOutCore.drop A_pipe.numOutSlots).length =
        (pre_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length +
        (if (giveBackDataTy? R_sub τ_in).isSome then 1 else 0) +
        (suf_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length := by
      rw [List.length_drop, hout_len_pipe, hallOut_old_len]
      simp only [RegionAbs.pendingProjBorrowsData, hpending, List.filterMap_append, List.filterMap_cons,
        AbsProj.pendingProjBorrowsSlotData?]
      cases giveBackDataTy? R_sub τ_in <;> simp <;> omega
    let ppVals := pipeOutCore.drop A_pipe.numOutSlots
    let preLen_pp := (pre_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length
    let pp_pre := ppVals.take preLen_pp
    let pp_rest := ppVals.drop preLen_pp
    have hpp_pre_len : pp_pre.length = preLen_pp := List.length_take_of_le (by rw [hpp_len]; omega)
    have hpp_eq_split : pipeOutCore.drop A_pipe.numOutSlots = pp_pre ++ pp_rest := by
      dsimp only [pp_pre, pp_rest, ppVals]; rw [List.take_append_drop]
    irevert Hpp_old
    rw [hpending, List.append_assoc, List.singleton_append, hpp_eq_split]
    iintro Hpp_old
    icases (absPendingProjOutputs_append' (ps₀ := pre_p) (ps₁ := .pendingProjBorrows ℓ τ_in R_sub :: suf_p)
      hpp_pre_len).mp $$ Hpp_old with ⟨Hpp_pre, Hpp_mid_suf⟩
    ihave Hpp_proj_upd : iprop(|={M}=>
        absPendingProjOutputs γt M ctx (appliedTable ++ (A_pipe.allInSlotData ctx.edgeChildTys).zip allIns) suf_p
          (match giveBackDataTy? R_sub τ_in with | some _ => pp_rest.drop 1 | none => pp_rest) ∗
        ProjResShr γt R_sub shr_full τ_in v_full ∗
        projResOpt γt R_sub v_full τ_in dv_pending) $$ [Hpp_mid_suf HresLoan]
    · cases hg : giveBackDataTy? R_sub τ_in with
      | none =>
        irevert Hpp_mid_suf
        dsimp only [absPendingProjOutputs]
        rw [hg]
        iintro ⟨Hatom_sh, Hpp_suf⟩
        irevert Hatom_sh; dsimp only [pendingProjBorrowShrAtom]; iintro Hatom_sh
        ihave Hsh_res_m := Hatom_sh $$ %v_full %shr_full %dv_loan HresLoan
        imod Hsh_res_m with Hsh_full
        imodintro
        isplitl [Hpp_suf]; · iexact Hpp_suf
        isplitl [Hsh_full]; · iexact Hsh_full
        · dsimp only [projResOpt, dv_pending, giveBackDataTyDag?]; rw [hg]; ipureintro; trivial
      | some dty =>
        have hpp_rest_nonempty : 0 < pp_rest.length := by
          dsimp only [pp_rest, preLen_pp]; rw [List.length_drop, hpp_len, hg]; simp; omega
        obtain ⟨dv_hd, pp_tl, hpp_rest_eq⟩ : ∃ hd tl, pp_rest = hd :: tl :=
          List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpp_rest_nonempty)
        have hdv_eq : dv_pending = dv_hd := by
          dsimp only [dv_pending, giveBackDataTyDag?]; rw [hg]; dsimp only
          have hidx_pp : A_pipe.numOutSlots + preLen_pp < A_pipe.allOutSlotData.length := by
            rw [hallOut_old_len]; simp [RegionAbs.pendingProjBorrowsData, hpending, List.filterMap_append,
              AbsProj.pendingProjBorrowsSlotData?, hg, preLen_pp]
          have hslot_pp : A_pipe.allOutSlotData[A_pipe.numOutSlots + preLen_pp] = (.pending ℓ R_sub, dty) := by
            have hpre_eq : (A_pipe.outSlotData ++ pre_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length =
                A_pipe.numOutSlots + preLen_pp := by
              rw [List.length_append, RegionAbs.outSlotData_length, hnout_A]
            have hdata : A_pipe.allOutSlotData =
                (A_pipe.outSlotData ++ pre_p.filterMap AbsProj.pendingProjBorrowsSlotData?) ++
                [(.pending ℓ R_sub, dty)] ++ suf_p.filterMap AbsProj.pendingProjBorrowsSlotData? := by
              simp [RegionAbs.allOutSlotData, RegionAbs.pendingProjBorrowsData, hpending, List.filterMap_append,
                AbsProj.pendingProjBorrowsSlotData?, hg, List.append_assoc]
            simp [← hpre_eq, hdata]
          have hlk := lookupSlotDataVal_zip_get hnd_out hout_len_pipe.symm (A_pipe.numOutSlots + preLen_pp) hidx_pp
          rw [hslot_pp] at hlk
          rw [holdOut_eq, hlk]
          have hget_pp : pp_rest[0] = pipeOutCore[A_pipe.numOutSlots + preLen_pp]'(hout_len_pipe.symm ▸ hidx_pp) := by
            simp [pp_rest, ppVals]
          simp only [hpp_rest_eq, List.getElem_cons_zero] at hget_pp; exact hget_pp.symm
        irevert Hpp_mid_suf
        rw [hpp_rest_eq]
        dsimp only [absPendingProjOutputs]
        rw [hg]
        iintro ⟨Hatom_mut, Hpp_suf⟩
        irevert Hatom_mut; dsimp only [pendingProjBorrowAtom]; iintro Hatom_mut
        ihave Hsh_res_m : iprop(|={M}=>
            ProjResShr γt R_sub shr_full τ_in v_full ∗
            ProjResMut γt R_sub τ_in v_full dv_hd) $$ [Hatom_mut HresLoan]
        · iapply Hatom_mut $$ %v_full %shr_full
          iapply ((universalNestedCtxWF_splitLoanMultiCtx hctxWF).hresLoan_indep ℓ v_full shr_full dv_loan); iexact HresLoan
        imod Hsh_res_m with ⟨Hsh_full, Hmut_full⟩
        imodintro
        rw [List.drop_succ_cons, List.drop_zero]
        isplitl [Hpp_suf]; · iexact Hpp_suf
        isplitl [Hsh_full]; · iexact Hsh_full
        · dsimp only [projResOpt]; rw [hg, hdv_eq]; iexact Hmut_full
    imod Hpp_proj_upd with ⟨Hpp_suf, Hsh_full, Hopt_full⟩
    ihave Hpipe_out := (wand2_to_sep (projRes_to_pipeOutputs_dag (ctx₀ := ctx₀) (loanKeys := loanKeys) (borKeys := borKeys)
        (γOf := γOf) hsub hsplit hnov hm houter_m (.inl rfl) hbor_sub huniq_b_gb huniq_s_gb huniq_l_gb (dv_pending := dv_pending))) $$ [Hsh_full Hopt_full]
    · isplitl [Hsh_full]; · iexact Hsh_full
      · iexact Hopt_full
    icases Hpipe_out with ⟨Hbm_pipe, Hpm_pipe, Hps_pipe, Hnl_pipe, ⟨%ls_bor, ⟨%hnd_bor, %hcov_bor⟩, Hbag_bor⟩⟩
    ihave Hpp_pipe : absPendingProjOutputs (GF := GF) γt M ctx
        (appliedTable ++ (A_pipe.allInSlotData ctx.edgeChildTys).zip allIns) pipe_projs
        ((pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal extraOut)) $$ [Hnl_pipe]
    · iapply (outerNestedLoanPipeOutputsDag_to_absPendingProjOutputs hsub hsplit houter_m hsub_keys) $$ Hfrags Hnl_pipe
    have hdisj_extra_old : ∀ q ∈ extraOut,
        ∀ a ∈ (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          A_pipe.projBorrowsData ++ (pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?),
        q.1.1 ≠ a.1 := by
      intro q hq a ha he
      have ha_cases : (∃ ℓ_b dty, a = (.loan ℓ_b, dty) ∧ (ℓ_b, dty) ∈ A_pipe.borrowsMutData) ∨
          (∃ σ R', a.1 = .symProj σ R' ∧ a ∈ A_pipe.projBorrowsData) ∨
          (∃ ℓ' τ' R', a.1 = .pending ℓ' R' ∧ AbsProj.pendingProjBorrows ℓ' τ' R' ∈ pre_p ++ suf_p) := by
        rcases List.mem_append.mp ha with ha1 | ha_pend
        · rcases List.mem_append.mp ha1 with ha_bm | ha_pb
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha_bm; exact .inl ⟨p.1, p.2, rfl, hp⟩
          · obtain ⟨p, _, hp_eq⟩ := List.mem_filterMap.mp ha_pb
            cases p with
            | projBorrows σ τ' R' =>
              simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hp_eq
              obtain ⟨_, _, rfl⟩ := hp_eq
              exact .inr (.inl ⟨σ, R', rfl, ha_pb⟩)
            | _ => simp [AbsProj.projBorrowsSlotData?] at hp_eq
        · obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_filterMap.mp ha_pend
          cases p with
          | pendingProjBorrows ℓ' τ' R' =>
            simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hp_eq
            obtain ⟨_, _, rfl⟩ := hp_eq
            exact .inr (.inr ⟨ℓ', τ', R', rfl, hp_mem⟩)
          | _ => simp [AbsProj.pendingProjBorrowsSlotData?] at hp_eq
      rcases pipeResolvedOutTableDag_keys_props hsplit hq with
          ⟨ℓ_b, _, hq1, hc_gb⟩ | ⟨σ, _, _, hq1, hp_mem⟩ | ⟨ℓ_r, ρ', τ', _, hq1, hp_mem⟩
      · have hℓ_b : q.1.1 = .loan ℓ_b := congrArg Prod.fst hq1
        rcases ha_cases with ⟨ℓ', _, rfl, hbm_a⟩ | ⟨σ', R', hka, _⟩ | ⟨ℓ', τ', R', hka, _⟩
        · cases (hℓ_b.symm.trans he)
          have h1 := countBorrowMut_pos_of_mem_borrowsMutData hbm_a
          have := huniq_b_disj ℓ_b; omega
        · cases (hℓ_b.symm.trans (he.trans hka))
        · cases (hℓ_b.symm.trans (he.trans hka))
      · have hσ : q.1.1 = .symProj σ R_sub := congrArg Prod.fst hq1
        rcases ha_cases with ⟨ℓ', _, rfl, _⟩ | ⟨σ', R', hka, hpb_a⟩ | ⟨ℓ', τ', R', hka, _⟩
        · cases (hσ.symm.trans he)
        · have heq : SlotKey.symProj σ R_sub = SlotKey.symProj σ' R' := hσ.symm.trans (he.trans hka)
          cases heq
          exact hnoDupPipeProj σ _ R_sub hp_mem (List.mem_map.mpr ⟨a, hpb_a, hka⟩)
        · cases (hσ.symm.trans (he.trans hka))
      · have hℓ_r : q.1.1 = .pending ℓ_r R_sub := congrArg Prod.fst hq1
        rcases ha_cases with ⟨ℓ', _, rfl, _⟩ | ⟨σ', R', hka, _⟩ | ⟨ℓ', τ_a, R_a, hka, hmem_p⟩
        · cases (hℓ_r.symm.trans he)
        · cases (hℓ_r.symm.trans (he.trans hka))
        · have heq : SlotKey.pending ℓ_r R_sub = SlotKey.pending ℓ' R_a := hℓ_r.symm.trans (he.trans hka)
          cases heq
          rcases hpipeP _ hp_mem with ⟨_, _, heq0, _⟩ | ⟨_, _, heq0, _, _, _, _, _⟩
          · cases heq0
          · cases heq0
            exact hnoOtherPend_pipe (.pendingProjBorrows ℓ_r τ_a R_sub) hmem_p
              ⟨rfl, ℓ_r, .refMut ρ' τ', R_sub, hp_mem, by simp [AbsProj.containsLoan]⟩
    have hdisj_old_new : ∀ q ∈ oldOutTable,
        ∀ a ∈ ((pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          (pipe_projs.filterMap AbsProj.projBorrowsSlotData? ++
           pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?)),
        q.1.1 ≠ a.1 := by
      intro q hq a ha he
      have hqa : q.1 ∈ A_pipe.allOutSlotData := (List.of_mem_zip hq).1
      rcases List.mem_append.mp ha with ha1 | ha_proj
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha1
        rw [List.mem_flatMap] at hp; obtain ⟨w, hw, hwm⟩ := hp
        have hc_gb := pipeVals_borrows_count_pos_dag hsub hsplit hnov hw p.1 p.2 hwm
        rcases mem_allOutSlotData_cases hqa with ⟨ℓ', hka, hbm_a⟩ | ⟨σ', R', hka, _⟩ | ⟨ℓ', R', hka, _⟩
        · cases (he.symm.trans hka)
          have h1 := countBorrowMut_pos_of_mem_borrowsMutData hbm_a
          have := huniq_b_disj p.1; omega
        · cases (he.symm.trans hka)
        · cases (he.symm.trans hka)
      · rcases List.mem_append.mp ha_proj with ha2 | ha3
        · rw [List.mem_filterMap] at ha2; obtain ⟨r, hr, hrq⟩ := ha2
          rcases hpipe_p_simple r hr with ⟨σ, τ_s, rfl⟩ | ⟨ℓ_r, τ_r, rfl⟩
          · simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hrq
            obtain ⟨_, _, rfl⟩ := hrq
            rcases mem_allOutSlotData_cases hqa with ⟨ℓ', hka, _⟩ | ⟨σ', R', hka, hpb_a⟩ | ⟨ℓ', R', hka, _⟩
            · cases (he.symm.trans hka)
            · cases (he.symm.trans hka)
              exact hnoDupPipeProj σ τ_s R_sub hr (List.mem_map.mpr ⟨q.1, hpb_a, hka⟩)
            · cases (he.symm.trans hka)
          · simp [AbsProj.projBorrowsSlotData?] at hrq
        · rw [List.mem_filterMap] at ha3; obtain ⟨r, hr, hrq⟩ := ha3
          rcases hpipeP r hr with ⟨σ, τ_s, rfl, _⟩ | ⟨ℓ_r, τ_r, rfl, _, _, _, _, hcnt_r⟩
          · simp [AbsProj.pendingProjBorrowsSlotData?] at hrq
          · simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hrq
            obtain ⟨_, _, rfl⟩ := hrq
            rcases mem_allOutSlotData_cases hqa with ⟨ℓ', hka, _⟩ | ⟨σ', R', hka, _⟩ | ⟨ℓ', R', hka, hpend_a⟩
            · cases (he.symm.trans hka)
            · cases (he.symm.trans hka)
            · cases (he.symm.trans hka)
              dsimp only [RegionAbs.pendingProjBorrowsData] at hpend_a
              obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_filterMap.mp hpend_a
              cases p with
              | pendingProjBorrows ℓ_a τ_a R_a =>
                simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hp_eq
                obtain ⟨_, _, hEq_k⟩ := hp_eq
                have hInj := SlotKey.pending.inj ((Prod.mk.inj hEq_k).1.trans he)
                have hℓa : ℓ_a = ℓ_r := hInj.1
                have hRa : R_a = R_sub := hInj.2
                rw [hℓa, hRa, hpending] at hp_mem
                simp only [List.mem_append, List.mem_singleton] at hp_mem
                rcases hp_mem with (hp_pre | heq_p) | hp_suf
                · exact hnoOtherPend_pipe (.pendingProjBorrows ℓ_r τ_a R_sub) (List.mem_append_left _ hp_pre)
                    ⟨rfl, ℓ_r, τ_r, R_sub, hr, by simp [AbsProj.containsLoan]⟩
                · obtain ⟨rfl, _, _⟩ := AbsProj.pendingProjBorrows.inj heq_p; omega
                · exact hnoOtherPend_pipe (.pendingProjBorrows ℓ_r τ_a R_sub) (List.mem_append_right _ hp_suf)
                    ⟨rfl, ℓ_r, τ_r, R_sub, hr, by simp [AbsProj.containsLoan]⟩
              | _ => simp [AbsProj.pendingProjBorrowsSlotData?] at hp_eq
    have hlookup_old : ∀ {slots : List (SlotKey × DataTy)},
        (∀ a ∈ slots, a ∈ (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          A_pipe.projBorrowsData ++ (pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?)) →
        slots.map (lookupSlotDataVal (extraOut ++ oldOutTable)) = slots.map (lookupSlotDataVal oldOutTable) := by
      intro slots hs; apply List.map_congr_left; intro a ha
      exact lookupSlotDataVal_append_left_of_not_mem fun q hq => hdisj_extra_old q hq a (hs a ha)
    have hlookup_new : ∀ {slots : List (SlotKey × DataTy)},
        (∀ a ∈ slots, a ∈ ((pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          (pipe_projs.filterMap AbsProj.projBorrowsSlotData? ++
           pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?))) →
        slots.map (lookupSlotDataVal (extraOut ++ oldOutTable)) = slots.map (lookupSlotDataVal extraOut) := by
      intro slots hs; apply List.map_congr_left; intro a ha
      exact lookupSlotDataVal_append_eq_left_of_not_mem_right fun q hq => hdisj_old_new q hq a (hs a ha)
    have hmap_old_eq : A_pipe.allOutSlotData.map (lookupSlotDataVal oldOutTable) = pipeOutCore := by
      rw [holdOut_eq]
      apply List.ext_getElem (by simp [hout_len_pipe])
      intro i hi₁ _
      rw [List.getElem_map, lookupSlotDataVal_zip_get hnd_out hout_len_pipe.symm i (by simpa using hi₁)]
    have hbm_old_vals : (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map
        (lookupSlotDataVal oldOutTable) = pipeOutCore.take A_pipe.numBorrowsMut := by
      have hsub_s : A_pipe.allOutSlotData = A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          (A_pipe.projBorrowsData ++ A_pipe.pendingProjBorrowsData) := by
        simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData, List.append_assoc]
      have hlen_bm : (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).length = A_pipe.numBorrowsMut := by
        simp [RegionAbs.borrowsMutData, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI,
          List.length_map, List.length_flatMap]
      have := hmap_old_eq; rw [hsub_s, List.map_append] at this
      have hle_bm : A_pipe.numBorrowsMut ≤ pipeOutCore.length := by
        rw [hout_len_pipe, hallOut_old_len, hnout_A]; omega
      rw [← List.take_append_drop A_pipe.numBorrowsMut pipeOutCore] at this
      exact (List.append_inj this (by rw [List.length_map, hlen_bm, List.length_take_of_le hle_bm])).1
    have hbm_pipe_take : pipeOutVals.take A_pipe.numBorrowsMut = pipeOutCore.take A_pipe.numBorrowsMut := by
      dsimp only [pipeOutCore]
      rw [List.take_take, Nat.min_eq_left (by rw [hallOut_old_len, hnout_A]; omega)]
    have hpb_old_vals : ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal oldOutTable) =
        (pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length := by
      have hsub_s : A_pipe.allOutSlotData = A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          A_pipe.projBorrowsData ++ A_pipe.pendingProjBorrowsData := by
        simp [RegionAbs.allOutSlotData, RegionAbs.outSlotData]
      have hlen_bm : (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).length = A_pipe.numBorrowsMut := by
        simp [RegionAbs.borrowsMutData, RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI,
          List.length_map, List.length_flatMap]
      have h1 := hmap_old_eq; rw [hsub_s, List.map_append, List.map_append] at h1
      rw [← hpbData_old]
      have hle_bm : A_pipe.numBorrowsMut ≤ pipeOutCore.length := by
        rw [hout_len_pipe, hallOut_old_len, hnout_A]; omega
      have hle_pb : A_pipe.projBorrowsData.length ≤ (pipeOutCore.drop A_pipe.numBorrowsMut).length := by
        rw [List.length_drop, hout_len_pipe, hallOut_old_len, hnout_A]; omega
      have h1_assoc : (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal oldOutTable) ++
          (A_pipe.projBorrowsData.map (lookupSlotDataVal oldOutTable) ++
            A_pipe.pendingProjBorrowsData.map (lookupSlotDataVal oldOutTable)) =
          pipeOutCore.take A_pipe.numBorrowsMut ++ pipeOutCore.drop A_pipe.numBorrowsMut := by
        simpa [List.append_assoc] using h1.trans (List.take_append_drop A_pipe.numBorrowsMut pipeOutCore).symm
      have ha1 := (List.append_inj h1_assoc (by rw [List.length_map, hlen_bm, List.length_take_of_le hle_bm])).2
      rw [← List.take_append_drop A_pipe.projBorrowsData.length (pipeOutCore.drop A_pipe.numBorrowsMut)] at ha1
      exact (List.append_inj ha1 (by rw [List.length_map, List.length_take_of_le hle_pb])).1
    have hpend_old_vals : ((pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal oldOutTable) =
        pp_pre ++ (match giveBackDataTy? R_sub τ_in with | some _ => pp_rest.drop 1 | none => pp_rest) := by
      have hsub_s : A_pipe.allOutSlotData = A_pipe.outSlotData ++
          (pre_p.filterMap AbsProj.pendingProjBorrowsSlotData? ++
            ([.pendingProjBorrows ℓ τ_in R_sub].filterMap AbsProj.pendingProjBorrowsSlotData? ++
              suf_p.filterMap AbsProj.pendingProjBorrowsSlotData?)) := by
        simp [RegionAbs.allOutSlotData, RegionAbs.pendingProjBorrowsData, hpending, List.filterMap_cons,
          List.filterMap_append, List.append_assoc, AbsProj.pendingProjBorrowsSlotData?]
        cases Option.map (fun dty => (SlotKey.pending ℓ R_sub, dty)) (giveBackDataTy? R_sub τ_in) <;> rfl
      have h1 := hmap_old_eq; rw [hsub_s] at h1
      have hlen_out : A_pipe.outSlotData.length = A_pipe.numOutSlots := by
        rw [RegionAbs.outSlotData_length]; exact hnout_A.symm
      have hle_out : A_pipe.numOutSlots ≤ pipeOutCore.length := by rw [hout_len_pipe, hallOut_old_len]; omega
      have hdrop_pp : pipeOutCore.drop A_pipe.numOutSlots = ppVals := rfl
      rw [← List.take_append_drop A_pipe.numOutSlots pipeOutCore, hdrop_pp, List.map_append] at h1
      have ha1 := (List.append_inj h1 (by rw [List.length_map, hlen_out, List.length_take_of_le hle_out])).2
      rw [← List.take_append_drop preLen_pp ppVals, List.map_append, List.map_append] at ha1
      have ha2 := List.append_inj ha1 (by
        rw [List.length_map, List.length_take_of_le (by dsimp only [preLen_pp]; rw [hpp_len]; omega)])
      rw [List.filterMap_append, List.map_append, ha2.1]
      congr 1
      cases hg : giveBackDataTy? R_sub τ_in with
      | none => simp [AbsProj.pendingProjBorrowsSlotData?, hg] at ha2 ⊢; exact ha2.2
      | some dty =>
        have hhd : ∃ dv_hd pp_tl, pp_rest = dv_hd :: pp_tl := by
          have hlen_pos : 0 < pp_rest.length := by
            dsimp only [pp_rest, preLen_pp]; rw [List.length_drop, hpp_len, hg]; simp; omega
          exact List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hlen_pos)
        obtain ⟨dv_hd, pp_tl, hpp_eq⟩ := hhd
        simp [AbsProj.pendingProjBorrowsSlotData?, hg] at ha2 ⊢
        have ha2r : lookupSlotDataVal oldOutTable (.pending ℓ R_sub, dty) ::
            (suf_p.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal oldOutTable) = dv_hd :: pp_tl :=
          ha2.2.trans hpp_eq
        exact (List.cons.inj ha2r).2.trans (by simp [hpp_eq])
    have hnb_A' : A_pipe'.numBorrowsMut = A_pipe.numBorrowsMut + (pipe_vals.flatMap activeBorrowMutTys).length := by
      rw [← regionAbsBorrowMutTys_length A_pipe', ← regionAbsBorrowMutTys_length A_pipe, hbm_A, List.length_append]
    have hnout_A' : A_pipe'.numOutSlots = A_pipe'.numBorrowsMut + A_pipe'.projBorrowsData.length := by
      rw [show A_pipe'.numBorrowsMut = A_pipe'.numBorrowsMutI from rfl]; exact RegionAbs.numOutSlots_eq A_pipe'
    have hallOut_A'_eq : A_pipe'.allOutSlotData =
        (A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2)) ++
          (pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))) ++
        ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData? ++ pipe_projs.filterMap AbsProj.projBorrowsSlotData?) ++
        ((pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData? ++
          pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?) := by
      dsimp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData]
      rw [hbmData_A, List.map_append, hpbData_A]
      simp [RegionAbs.pendingProjBorrowsData, A_pipe', List.filterMap_append]
    have hnewOut_len : newOutVals.length = A_pipe'.allOutSlotData.length + (ctx.childTys A_pipe'.absId).length := by
      rw [List.length_append, List.length_map, List.length_drop, hout_len]; dsimp only [A_pipe']; omega
    have hnewOut_split :
        (newOutVals.take A_pipe'.allOutSlotData.length).take A_pipe'.numBorrowsMut =
          pipeOutCore.take A_pipe.numBorrowsMut ++
          ((pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal extraOut) ∧
        ((newOutVals.take A_pipe'.allOutSlotData.length).take A_pipe'.numOutSlots).drop A_pipe'.numBorrowsMut =
          (pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length ++
          (pipe_projs.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal extraOut) ∧
        (newOutVals.take A_pipe'.allOutSlotData.length).drop A_pipe'.numOutSlots =
          (pp_pre ++ (match giveBackDataTy? R_sub τ_in with | some _ => pp_rest.drop 1 | none => pp_rest)) ++
          (pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal extraOut) := by
      have hlen_take_all : newOutVals.take A_pipe'.allOutSlotData.length =
          A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) :=
        List.take_left' (by simp)
      have hbm_new_len : (pipe_vals.flatMap Val.activeBorrowsMutData).length = (pipe_vals.flatMap activeBorrowMutTys).length := by
        simp only [List.length_flatMap]; congr 1; apply List.map_congr_left; intro w hw
        rcases (hpipeV w hw).1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> rfl
      have hnew_expand : A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) =
          (((A_pipe.borrowsMutData.map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal oldOutTable)) ++
            ((pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal extraOut)) ++
          ((((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal oldOutTable)) ++
            (pipe_projs.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal extraOut)) ++
          ((((pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal oldOutTable)) ++
            (pipe_projs.filterMap AbsProj.pendingProjBorrowsSlotData?).map (lookupSlotDataVal extraOut)) := by
        rw [hallOut_A'_eq, List.map_append, List.map_append, List.map_append, List.map_append, List.map_append]
        congr 1
        · congr 1
          · congr 1
            · exact hlookup_old fun a ha => by simp [ha]
            · exact hlookup_new fun a ha => by simp [ha]
          · congr 1
            · exact hlookup_old fun a ha => by
                simp only [List.mem_append, hpbData_old]; exact .inl (.inr ha)
            · exact hlookup_new fun a ha => by simp [ha]
        · congr 1
          · exact hlookup_old fun a ha => List.mem_append_right _ ha
          · exact hlookup_new fun a ha => by simp [ha]
      rw [hlen_take_all, hnew_expand, hbm_old_vals, hpb_old_vals, hpend_old_vals]
      have hlen1 : (pipeOutCore.take A_pipe.numBorrowsMut ++
          ((pipe_vals.flatMap Val.activeBorrowsMutData).map (fun (p : Loan × DataTy) => (SlotKey.loan p.1, p.2))).map (lookupSlotDataVal extraOut)).length =
          A_pipe'.numBorrowsMut := by
        rw [List.length_append, List.length_take_of_le (by rw [hout_len_pipe, hallOut_old_len, hnout_A]; omega),
          List.length_map, List.length_map, hbm_new_len, hnb_A']
      have hlen2_le : ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).length ≤
          (pipeOutCore.drop A_pipe.numBorrowsMut).length := by
        rw [List.length_drop, hout_len_pipe, hallOut_old_len, hnout_A, ← hpbData_old]; omega
      have hlen2 : ((pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length ++
          (pipe_projs.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal extraOut)).length =
          A_pipe'.projBorrowsData.length := by
        rw [hpbData_A, List.length_append, List.length_append, List.length_map, hpbData_old,
          List.length_take_of_le (hpbData_old ▸ hlen2_le)]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.append_assoc, ← hlen1, List.take_left]
      · rw [hnout_A', ← hlen1, ← hlen2, ← List.length_append, List.take_left, List.drop_left]
      · rw [hnout_A', ← hlen1, ← hlen2, ← List.length_append, List.drop_left]
    have hpend_out_congr : ∀ ps hvs,
        absPendingProjOutputs (GF := GF) γt M ctx (appliedTable ++ (A_pipe'.allInSlotData ctx.edgeChildTys).zip allIns) ps hvs =
        absPendingProjOutputs γt M ctx (appliedTable ++ (A_pipe.allInSlotData ctx.edgeChildTys).zip allIns) ps hvs := by
      intro ps hvs; rw [hallIn_A]
    imod HΨ_pipe
    icases (shrTokBag_merge_splitPending hls_out.1 hnd_bor hls_out.2 hcov_bor) $$ Hbag_out Hbag_bor with
      ⟨%ls_fin, ⟨%hnd_fin, %hcov_fin⟩, Hbag_fin⟩
    imodintro; iexists newOutVals, ls_fin
    isplitl []; · ipureintro; exact ⟨hnewOut_len, hnd_fin, hcov_fin⟩
    iframe HΨ_pipe Hch_so Hbag_fin HexShr_out
    isplitl [Hkp_old Hbm_pipe]
    · rw [hbm_A, hnewOut_split.1, ← hbm_pipe_take]
      have hnb_le : A_pipe.numBorrowsMut ≤ pipeOutVals.length := by
        rw [hout_len, hallOut_old_len, hnout_A]; omega
      have hlen_bm_old : (regionAbsBorrowMutTys A_pipe).length = (pipeOutVals.take A_pipe.numBorrowsMut).length := by
        rw [List.length_take_of_le hnb_le, regionAbsBorrowMutTys_length A_pipe]
      iapply (absMutBorrowOutputsNested_append hlen_bm_old).2
      isplitl [Hkp_old]
      · iexact Hkp_old
      · iexact Hbm_pipe
    isplitl [Hpm_old Hpm_pipe]
    · rw [hnewOut_split.2.1]
      have hlen_pm_le : A_pipe.projBorrowsData.length ≤ pipeOutCore.length - A_pipe.numBorrowsMut := by
        rw [hout_len_pipe, hallOut_old_len, hnout_A]; omega
      have hlen_pm_old : ((pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length).length =
          ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).length := by
        rw [← hpbData_old, List.length_take_of_le (by rw [List.length_drop]; exact hlen_pm_le)]
      have hdrop_take_pm : (pipeOutCore.take A_pipe.numOutSlots).drop A_pipe.numBorrowsMut =
          (pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length := by
        rw [hnout_A, ← List.take_drop]
      have hpm_old' : absProjMutOutputs (GF := GF) γt S_sym (pre_p ++ .pendingProjBorrows ℓ τ_in R_sub :: suf_p)
            ((pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length) ⊢
          absProjMutOutputs γt S_sym (pre_p ++ suf_p)
            ((pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length) := by
        let vs := (pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length
        let n_pre := (pre_p.filterMap AbsProj.projBorrowsSlotData?).length
        have htake_le : n_pre ≤ vs.length := by rw [hlen_pm_old, List.filterMap_append, List.length_append]; exact Nat.le_add_right _ _
        change absProjMutOutputs γt S_sym (pre_p ++ .pendingProjBorrows ℓ τ_in R_sub :: suf_p) vs ⊢
          absProjMutOutputs γt S_sym (pre_p ++ suf_p) vs
        rw [← List.take_append_drop n_pre vs]
        iintro H
        icases (absProjMutOutputs_append (List.length_take_of_le htake_le)).mp $$ H with ⟨H1, H2⟩
        irevert H2; dsimp only [absProjMutOutputs]; iintro H2
        iapply (absProjMutOutputs_append (List.length_take_of_le htake_le)).mpr
        iframe H1 H2
      have hlen_pm_pre : ((pipeOutCore.drop A_pipe.numBorrowsMut).take A_pipe.projBorrowsData.length).length =
          ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).length := hlen_pm_old
      iapply (absProjMutOutputs_append hlen_pm_pre).2
      isplitl [Hpm_old]
      · irevert Hpm_old; rw [hdrop_take_pm]; iintro Hpm_old
        iapply hpm_old'; iexact Hpm_old
      · iexact Hpm_pipe
    isplitl [Hpp_pre Hpp_suf Hpp_pipe]
    · rw [hpend_out_congr, hnewOut_split.2.2]
      dsimp only [A_pipe']
      have hlen_pp_out : (pp_pre ++ (match giveBackDataTy? R_sub τ_in with | some _ => pp_rest.drop 1 | none => pp_rest)).length =
          ((pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?).length := by
        have hppVals_len : ppVals.length = (pre_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length +
            (if (giveBackDataTy? R_sub τ_in).isSome then 1 else 0) +
            (suf_p.filterMap AbsProj.pendingProjBorrowsSlotData?).length := hpp_len
        rw [List.length_append, hpp_pre_len, List.filterMap_append, List.length_append]
        dsimp only [pp_rest, preLen_pp]
        cases hg : giveBackDataTy? R_sub τ_in <;> simp [hg, List.length_drop, hppVals_len] <;> omega
      iapply (absPendingProjOutputs_append' hlen_pp_out).2
      isplitl [Hpp_pre Hpp_suf]
      · iapply (absPendingProjOutputs_append' hpp_pre_len).2
        isplitl [Hpp_pre]; · iexact Hpp_pre
        · iexact Hpp_suf
      · iexact Hpp_pipe
    isplitl [Hres_old]
    · rw [← hlm_A, ← hnl_A]; iexact Hres_old
    isplitl [Hrem_old]
    · have hdrop_new : newOutVals.drop A_pipe'.allOutSlotData.length = pipeOutVals.drop A_pipe.allOutSlotData.length :=
        List.drop_left' (by simp)
      rw [hdrop_new]; iexact Hrem_old
    isplitl [Hps_old Hps_pipe]
    · iapply hpshOut_split
      isplitl [Hps_old]
      · irevert Hps_old; rw [← List.singleton_append, ← List.append_assoc, ← hpending]; iintro Hps_old; iexact Hps_old
      · iexact Hps_pipe
    · have hdrop_new : newOutVals.drop A_pipe'.allOutSlotData.length = pipeOutVals.drop A_pipe.allOutSlotData.length :=
        List.drop_left' (by simp)
      rw [hdrop_new]; iexact HexOut_old

end SplitPendingMultiSoundness

end LeanDev.LLBCSharp.IrisWP
