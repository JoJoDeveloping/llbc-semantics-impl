import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift

/-!
# Pure WF Bridge for Stage 1b Nested Reorganization (`ReorgNestedWFBridge`)

Companion module to `ReorgSoundNestedLift` (with zero dependency on `ReorgSoundNested`,
avoiding import-diamond collisions) proving pure `PartialStateWF`, `StateProjWF`, and
`NestedReorgBaseWF` preservation across `ReorgCoreI.endAbstractionNested` and
`ReorgCoreI.splitPendingMutBorrow`.

Also documents the audit of `NestedReorgWF` (`ReorgSoundNested.lean:82`) vs
`NestedReorgBaseWF` (`ReorgSoundNestedLift.lean:883`):
- `absNoNestedRef`, `pendingInSlotNodup`, `pendingOutSlotNodup` do NOT follow from
  `NestedReorgBaseWF` / `PendingProjWF` alone;
- `endAbstractionNested_preserves_stateProjWF` additionally reveals two Batch 2
  `PendingProjWF` / `ReleaseAbsValsNestedI` side conditions:
  1. `hpendIn_nd : ∀ B ∈ Ω.abs, B.pendingProjLoansData.Nodup` (needed for post-state `inSlotNodup`),
  2. `hnestedNoRefInRef : ∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs → tyNoRefInRef τ = Bool.true`,
  3. `hpendRegionsNodup : ∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs → ...Nodup`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

/-! ## Section 0: Shared Small Helpers -/

section Helpers

private theorem abs_eq_of_nodup_id {As : List RegionAbs} (hnodup : (As.map RegionAbs.absId).Nodup)
    {A₁ A₂ : RegionAbs} (h₁ : A₁ ∈ As) (h₂ : A₂ ∈ As) (hid : A₁.absId = A₂.absId) :
    A₁ = A₂ := by
  induction As with
  | nil => cases h₁
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exact False.elim (hnodup.1 ⟨A₂, h₂', hid.symm⟩)
    · exact False.elim (hnodup.1 ⟨A₁, h₁', hid⟩)
    · exact ih hnodup.2 h₁' h₂'

private theorem list_sum_zero_of_all {xs : List Nat} (h : ∀ x ∈ xs, x = 0) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (.head _), ih fun y hy => h y (.tail _ hy)]

private theorem PartialStateWF.of_removeWaitsOnAll {Ω : State} (h : PartialStateWF Ω) (aid : AbsId) :
    PartialStateWF (Ω.removeWaitsOnAll aid) := by
  have hall : (Ω.removeWaitsOnAll aid).AllUniqueAbs := by
    have := h.allUniqueAbs; unfold State.AllUniqueAbs at this ⊢
    simpa [State.removeWaitsOnAll, List.map_map, Function.comp_def] using this
  have hnoM : (Ω.removeWaitsOnAll aid).NoMixedLoans := fun ℓ hshr => by
    have hshr₀ : Ω.containsLoanShr ℓ := by
      rcases hshr with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hg, hc⟩
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact .inr ⟨B₀, hB₀, hc⟩
    obtain ⟨hlm, hbm⟩ := h.noMixedLoans ℓ hshr₀
    refine ⟨fun hc => hlm ?_, fun hc => hbm ?_⟩
    · rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact .inr ⟨B₀, hB₀, hv⟩
    · rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, hv⟩
      · exact .inl ⟨id, v, hg, hv⟩
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact .inr ⟨B₀, hB₀, hv⟩
  have hamo : ∀ (cnt : Val → Nat), AtMostOneOf cnt Ω → AtMostOneOf cnt (Ω.removeWaitsOnAll aid) := by
    intro cnt ⟨h1, h2, h3, h4⟩
    have ha : absSumCnt cnt (Ω.removeWaitsOnAll aid).abs = absSumCnt cnt Ω.abs := by
      simp [State.removeWaitsOnAll, absSumCnt, List.map_map, Function.comp_def]
    exact ⟨h1, h2, by simpa [ha] using h3, fun ⟨a, b⟩ => h4 ⟨a, by simpa [ha] using b⟩⟩
  refine ⟨hall, hnoM,
    fun σ => (atMostOneSym_iff).mpr (hamo _ ((atMostOneSym_iff).mp (h.uniqueSym σ))),
    fun ℓ => (atMostOneLoanMut_iff).mpr (hamo _ ((atMostOneLoanMut_iff).mp (h.uniqueLoanMut ℓ))),
    fun ℓ => (atMostOneBorrowMut_iff).mpr (hamo _ ((atMostOneBorrowMut_iff).mp (h.uniqueBorrowMut ℓ))),
    ⟨h.noStackedLoanShr.1, fun B hB => by
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact h.noStackedLoanShr.2 B₀ hB₀⟩,
    h.envIsEnvVal,
    fun ℓ => by
      obtain ⟨τ_ref, hl, hb⟩ := h.sharedLoansTyped ℓ
      have hiz : ∀ (cnt : Val → Nat), IsZeroOf cnt Ω → IsZeroOf cnt (Ω.removeWaitsOnAll aid) :=
        fun cnt hz => ⟨hz.1, by simp [State.removeWaitsOnAll, absSumCnt, List.map_map, Function.comp_def]; exact hz.2⟩
      exact ⟨τ_ref, hiz _ hl, hiz _ hb⟩⟩

private theorem StateProjWF.of_removeWaitsOnAll {Ω : State} (h : StateProjWF Ω) (aid : AbsId) :
    StateProjWF (Ω.removeWaitsOnAll aid) := by
  have hm : ∀ {B' : RegionAbs}, B' ∈ (Ω.removeWaitsOnAll aid).abs →
      ∃ B ∈ Ω.abs, B' = B.removeWaitsOn aid := fun {B'} hB' => by
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'; exact ⟨B, hB, rfl⟩
  have hsb : ∀ s, s ∈ stateValSymBs (Ω.removeWaitsOnAll aid) → s ∈ stateValSymBs Ω := fun s hs => by
    rcases mem_stateValSymBs_iff.mp hs with ⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩
    · exact mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hg, hc⟩)
    · obtain ⟨B, hB, rfl⟩ := hm hB'
      exact mem_stateValSymBs_iff.mpr (.inr ⟨B, hB, v, hv, hc⟩)
  have hany : ∀ s t, stateContainsAnySymWithTy (Ω.removeWaitsOnAll aid) s t →
      stateContainsAnySymWithTy Ω s t := fun s t hc => by
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩
    · exact .inl ⟨id, v, hg, hv⟩
    · obtain ⟨B, hB, rfl⟩ := hm hB'; exact .inr ⟨B, hB, v, hv, hcv⟩
  have hst : ∀ s t, StateSymBType (Ω.removeWaitsOnAll aid) s t → StateSymBType Ω s t := by
    intro s t hc
    rcases hc with (⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hcv⟩) | ⟨B', hB', ℓ, hkp⟩
    · exact .inl (.inl ⟨id, v, hg, hv⟩)
    · obtain ⟨B, hB, rfl⟩ := hm hB'; exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
    · obtain ⟨B, hB, rfl⟩ := hm hB'; exact .inr ⟨B, hB, ℓ, hkp⟩
  refine {
    inSlotNodup := fun B' hB' => by obtain ⟨B, hB, rfl⟩ := hm hB'; exact h.inSlotNodup B hB
    outSlotNodup := fun B' hB' => by obtain ⟨B, hB, rfl⟩ := hm hB'; exact h.outSlotNodup B hB
    noKeyPresInValSymBs := fun B' hB' ℓ s t hkp hs => by
      obtain ⟨B, hB, rfl⟩ := hm hB'
      exact h.noKeyPresInValSymBs B hB ℓ s t hkp (hsb s hs)
    noKeyPresInValSyms := fun B' hB' ℓ s t hkp ⟨t', hc⟩ => by
      obtain ⟨B, hB, rfl⟩ := hm hB'
      exact h.noKeyPresInValSyms B hB ℓ s t hkp ⟨t', hany s t' hc⟩
    keyPresUnique := fun A₁ hA₁ ℓ₁ s t₁ hkp₁ B₁ hB₁ ℓ₂ t₂ hkp₂ => by
      obtain ⟨A₀, hA₀, rfl⟩ := hm hA₁; obtain ⟨B₀, hB₀, rfl⟩ := hm hB₁
      exact h.keyPresUnique A₀ hA₀ ℓ₁ s t₁ hkp₁ B₀ hB₀ ℓ₂ t₂ hkp₂
    keyPresUniqueAbs := fun A₁ hA₁ ℓ₁ s t₁ hkp₁ B₁ hB₁ ℓ₂ t₂ hkp₂ => by
      obtain ⟨A₀, hA₀, rfl⟩ := hm hA₁; obtain ⟨B₀, hB₀, rfl⟩ := hm hB₁
      exact h.keyPresUniqueAbs A₀ hA₀ ℓ₁ s t₁ hkp₁ B₀ hB₀ ℓ₂ t₂ hkp₂
    keyPresUniqueLoan := fun A₁ hA₁ ℓ₁ s t₁ hkp₁ ℓ₂ t₂ hkp₂ => by
      obtain ⟨A₀, hA₀, rfl⟩ := hm hA₁
      exact h.keyPresUniqueLoan A₀ hA₀ ℓ₁ s t₁ hkp₁ ℓ₂ t₂ hkp₂
    keyPresHasMoreProjLoans := fun B' hB' ℓ s t hkp => by
      obtain ⟨B, hB, rfl⟩ := hm hB'
      simpa [State.removeWaitsOnAll, List.map_map, Function.comp_def] using
        h.keyPresHasMoreProjLoans B hB ℓ s t hkp
    noProjBorrowsInValSymBs := fun B' hB' s t R hpb hs => by
      obtain ⟨B, hB, rfl⟩ := hm hB'
      exact h.noProjBorrowsInValSymBs B hB s t R hpb (hsb s hs)
    projLoansEqUpToRegions := fun B' hB' s t hsym t' R hpl => by
      obtain ⟨B, hB, rfl⟩ := hm hB'
      exact h.projLoansEqUpToRegions B hB s t (hst s t hsym) t' R hpl
    projLoansRefRegionMatch := fun B' hB' s t hsym t' R hpl => by
      obtain ⟨B, hB, rfl⟩ := hm hB'
      exact h.projLoansRefRegionMatch B hB s t (hst s t hsym) t' R hpl
    noRefInRef := fun s t hsym => h.noRefInRef s t (hst s t hsym)
    projLoanRegionsNodup := fun s => by
      simpa [State.removeWaitsOnAll, List.flatMap_map, Function.comp_def] using
        h.projLoanRegionsNodup s
  }

end Helpers

/-! ## Section 1: `endAbstractionNested` Preserves `PartialStateWF` -/

section EndAbsNestedPartialWF

private theorem releaseAbsValsNested_abs_map_absId {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs) :
    Ω'.abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
  induction hrel with
  | nil => rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih
  | mutBorrowPending _ _ _ _ _ _ _ ih =>
    simpa [State.resolvePendingLoanProjs, List.map_map, Function.comp_def] using ih

private theorem releaseAbsValsNested_not_containsLoanShr {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {ℓ : Loan} (hno : ¬ Ω₀.containsLoanShr ℓ) : ¬ Ω'.containsLoanShr ℓ := by
  induction hrel with
  | nil => exact hno
  | plain _ _ ih => exact ih hno
  | @sharedBorrow Ω _ _ _ _ u _ _ _ _ _ _ ih =>
    apply ih; rintro (⟨id, v, hg, hv⟩ | ⟨B, hB, hc⟩)
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg; cases hv
      · rw [State.set_ne _ _ he] at hg; exact hno (.inl ⟨id, v, hg, hv⟩)
    · exact hno (.inr ⟨B, hB, hc⟩)
  | @mutBorrow Ω _ _ _ _ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih
  | @mutBorrowKeyPres Ω _ _ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih; rintro (⟨id, v, hg, hv⟩ | ⟨B, hB, hc⟩)
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg; cases hv
      · rw [State.set_ne _ _ he] at hg; exact hno (.inl ⟨id, v, hg, hv⟩)
    · exact hno (.inr ⟨B, hB, hc⟩)
  | @mutBorrowPending Ω _ _ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih; rintro (⟨id, v, hg, hv⟩ | ⟨B', hB', hc⟩)
    · change (Ω.set (.unnamed u) _).get? id = some v at hg
      by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg; cases hv
      · rw [State.set_ne _ _ he] at hg; exact hno (.inl ⟨id, v, hg, hv⟩)
    · simp only [State.resolvePendingLoanProjs, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'; exact hno (.inr ⟨B, hB, hc⟩)

private theorem releaseAbsValsNested_not_containsLoanMut {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {ℓ : Loan} (hno : ¬ Ω₀.containsLoanMut ℓ) : ¬ Ω'.containsLoanMut ℓ := by
  induction hrel with
  | nil => exact hno
  | plain _ _ ih => exact ih hno
  | @sharedBorrow Ω _ _ _ _ u _ _ _ _ _ _ ih =>
    apply ih; rintro (⟨id, v, hg, hv⟩ | ⟨B, hB, hc⟩)
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg; cases hv
      · rw [State.set_ne _ _ he] at hg; exact hno (.inl ⟨id, v, hg, hv⟩)
    · exact hno (.inr ⟨B, hB, hc⟩)
  | @mutBorrow Ω _ _ _ _ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih
  | @mutBorrowKeyPres Ω _ _ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih; rintro (⟨id, v, hg, hv⟩ | ⟨B, hB, hc⟩)
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg; cases hv
      · rw [State.set_ne _ _ he] at hg; exact hno (.inl ⟨id, v, hg, hv⟩)
    · exact hno (.inr ⟨B, hB, hc⟩)
  | @mutBorrowPending Ω _ _ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih; rintro (⟨id, v, hg, hv⟩ | ⟨B', hB', hc⟩)
    · change (Ω.set (.unnamed u) _).get? id = some v at hg
      by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg; cases hv
      · rw [State.set_ne _ _ he] at hg; exact hno (.inl ⟨id, v, hg, hv⟩)
    · simp only [State.resolvePendingLoanProjs, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'; exact hno (.inr ⟨B, hB, hc⟩)

private theorem releaseAbsValsNested_not_containsBorrowMut {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {ℓ : Loan} (hno : ¬ Ω₀.containsBorrowMut ℓ)
    (hvals : ∀ w ∈ vs, w.containsBorrowMut ℓ = Bool.false) : ¬ Ω'.containsBorrowMut ℓ := by
  induction hrel with
  | nil => exact hno
  | plain _ _ ih => exact ih hno fun w hw => hvals w (.tail _ hw)
  | @sharedBorrow Ω _ _ _ _ u _ _ _ _ _ _ ih =>
    apply ih _ fun w hw => hvals w (.tail _ hw)
    rintro (⟨id, v, hg, hv⟩ | ⟨B, hB, hc⟩)
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg; cases hv
      · rw [State.set_ne _ _ he] at hg; exact hno (.inl ⟨id, v, hg, hv⟩)
    · exact hno (.inr ⟨B, hB, hc⟩)
  | @mutBorrow Ω _ ℓ₀ _ _ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hne : (ℓ == ℓ₀) = Bool.false := by
      have h0 := hvals _ (.head _)
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at h0
      exact h0.1
    apply ih _ fun w hw => hvals w (.tail _ hw)
    rintro (⟨id, v, hg, hv⟩ | ⟨B, hB, hc⟩)
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg
        simp only [Val.containsBorrowMut, hne] at hv; cases hv
      · rw [State.set_ne _ _ he] at hg; exact hno (.inl ⟨id, v, hg, hv⟩)
    · exact hno (.inr ⟨B, hB, hc⟩)
  | @mutBorrowKeyPres Ω _ ℓ₀ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hne : (ℓ == ℓ₀) = Bool.false := by
      have h0 := hvals _ (.head _)
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at h0
      exact h0.1
    apply ih _ fun w hw => hvals w (.tail _ hw)
    rintro (⟨id, v, hg, hv⟩ | ⟨B, hB, hc⟩)
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg
        simp only [Val.containsBorrowMut, hne] at hv; cases hv
      · rw [State.set_ne _ _ he] at hg; exact hno (.inl ⟨id, v, hg, hv⟩)
    · exact hno (.inr ⟨B, hB, hc⟩)
  | @mutBorrowPending Ω _ ℓ₀ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hne : (ℓ == ℓ₀) = Bool.false := by
      have h0 := hvals _ (.head _)
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at h0
      exact h0.1
    apply ih _ fun w hw => hvals w (.tail _ hw)
    rintro (⟨id, v, hg, hv⟩ | ⟨B', hB', hc⟩)
    · change (Ω.set (.unnamed u) _).get? id = some v at hg
      by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hg; cases hg
        simp only [Val.containsBorrowMut, hne] at hv; cases hv
      · rw [State.set_ne _ _ he] at hg; exact hno (.inl ⟨id, v, hg, hv⟩)
    · simp only [State.resolvePendingLoanProjs, List.mem_map] at hB'
      obtain ⟨B, hB, rfl⟩ := hB'; exact hno (.inr ⟨B, hB, hc⟩)

private theorem AtMostOneOf.of_resolvePendingLoanProjs' {cnt : Val → Nat} {Ω : State}
    {ℓ : Loan} {σ_new : SymId} (hamo : AtMostOneOf cnt Ω) :
    AtMostOneOf cnt (Ω.resolvePendingLoanProjs ℓ σ_new) := by
  have habs : absSumCnt cnt (Ω.resolvePendingLoanProjs ℓ σ_new).abs = absSumCnt cnt Ω.abs := by
    simp [State.resolvePendingLoanProjs, absSumCnt, List.map_map, Function.comp_def]
  exact ⟨hamo.1, hamo.2.1, by simpa [habs] using hamo.2.2.1,
    fun ⟨a, b⟩ => hamo.2.2.2 ⟨a, by simpa [habs] using b⟩⟩

private theorem isZeroOf_countSym_of_freshSym' {Ω : State} {σ : SymId} (hfs : Ω.FreshSym σ) :
    IsZeroOf (Val.countSym σ) Ω := by
  refine ⟨fun id v hg => ?_, ?_⟩
  · cases hc : Val.countSym σ v with
    | zero => rfl
    | succ _ => exfalso; exact hfs (.inl ⟨id, v, hg, Val.containsSym_iff_countSym_pos.mpr (by omega)⟩)
  · dsimp only [absSumCnt]
    refine list_sum_zero_of_all fun n hn => ?_
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hn
    dsimp only [listSumCnt]
    refine list_sum_zero_of_all fun m hm => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    cases hc : Val.countSym σ w with
    | zero => rfl
    | succ _ =>
      exfalso; apply hfs; refine .inr ⟨B, hB, ?_⟩
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨w, hw, Val.containsSym_iff_countSym_pos.mpr (by omega)⟩

private theorem releaseAbsValsNested_preserves_uniqueSym {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    (hu : Ω₀.UniqueSym) : Ω'.UniqueSym := by
  intro σ; rw [atMostOneSym_iff]
  have hgo : ∀ {Ω₁ Ω₂ : State} {vs₁ : List Val} {p₁ n₁ s₁ k₁},
      ReleaseAbsValsNestedI projs Ω₁ vs₁ Ω₂ p₁ n₁ s₁ k₁ →
      AtMostOneOf (Val.countSym σ) Ω₁ → AtMostOneOf (Val.countSym σ) Ω₂ := by
    intro Ω₁ Ω₂ vs₁ p₁ n₁ s₁ k₁ hr hamo
    induction hr with
    | nil => exact hamo
    | plain _ _ ih => exact ih hamo
    | sharedBorrow _ _ ih =>
      exact ih (hamo.of_set_zero_general (.unnamed _) (by simp [Val.countSym]))
    | @mutBorrow _ _ _ _ _ _ σ₀ _ _ _ _ _ _ hfs _ _ _ _ _ _ ih
    | @mutBorrowKeyPres _ _ _ _ _ σ₀ _ _ _ _ _ _ _ _ hfs _ _ _ ih =>
      by_cases he : σ = σ₀
      · subst he; exact ih (AtMostOneOf.of_zero_set (isZeroOf_countSym_of_freshSym' hfs) (.unnamed _) (by simp [Val.countSym]))
      · exact ih (hamo.of_set_zero_general (.unnamed _) (by simp [Val.countSym, he]))
    | @mutBorrowPending _ _ _ _ σ₀ _ _ _ _ _ _ _ _ _ hfs _ _ _ ih =>
      apply ih; apply AtMostOneOf.of_resolvePendingLoanProjs'
      by_cases he : σ = σ₀
      · subst he; exact AtMostOneOf.of_zero_set (isZeroOf_countSym_of_freshSym' hfs) (.unnamed _) (by simp [Val.countSym])
      · exact hamo.of_set_zero_general (.unnamed _) (by simp [Val.countSym, he])
  exact hgo hrel ((atMostOneSym_iff).mp (hu σ))

private theorem releaseAbsValsNested_preserves_uniqueLoanMut {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    (hu : Ω₀.UniqueLoanMut) : Ω'.UniqueLoanMut := by
  intro ℓ; rw [atMostOneLoanMut_iff]
  have hgo : ∀ {Ω₁ Ω₂ : State} {vs₁ : List Val} {p₁ n₁ s₁ k₁},
      ReleaseAbsValsNestedI projs Ω₁ vs₁ Ω₂ p₁ n₁ s₁ k₁ →
      AtMostOneOf (Val.countLoanMut ℓ) Ω₁ → AtMostOneOf (Val.countLoanMut ℓ) Ω₂ := by
    intro Ω₁ Ω₂ vs₁ p₁ n₁ s₁ k₁ hr hamo
    induction hr with
    | nil => exact hamo
    | plain _ _ ih => exact ih hamo
    | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih | mutBorrowKeyPres _ _ _ _ _ _ ih =>
      exact ih (hamo.of_set_zero_general (.unnamed _) (by simp [Val.countLoanMut]))
    | mutBorrowPending _ _ _ _ _ _ _ ih =>
      exact ih (AtMostOneOf.of_resolvePendingLoanProjs' (hamo.of_set_zero_general (.unnamed _) (by simp [Val.countLoanMut])))
  exact hgo hrel ((atMostOneLoanMut_iff).mp (hu ℓ))

private theorem releaseAbsValsNested_preserves_uniqueBorrowMut {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {ℓ' : Loan} (hup : AtMostOneOf (Val.countBorrowMut ℓ') Ω₀)
    (hle : listSumCnt (Val.countBorrowMut ℓ') vs ≤ 1)
    (hsum : 1 ≤ listSumCnt (Val.countBorrowMut ℓ') vs → IsZeroOf (Val.countBorrowMut ℓ') Ω₀) :
    AtMostOneOf (Val.countBorrowMut ℓ') Ω' := by
  induction hrel with
  | nil => exact hup
  | plain hpl _ ih =>
    have h0 : ∀ v : Val, v.hasNoLoansOrBorrows = Bool.true → Val.countBorrowMut ℓ' v = 0 := fun v hv => by
      induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.countBorrowMut]
    simp only [listSumCnt, List.map_cons, List.sum_cons, h0 _ hpl, Nat.zero_add] at hle hsum
    exact ih hup hle hsum
  | sharedBorrow _ _ ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons, Val.countBorrowMut, Nat.zero_add] at hle hsum
    exact ih (hup.of_set_zero_general (.unnamed _) (by simp [Val.countBorrowMut])) hle fun hp =>
      (hsum hp).of_set_zero_general (.unnamed _) (by simp [Val.countBorrowMut])
  | @mutBorrow _ _ ℓ₀ v' vs₀ u₀ σ₀ τ₀ _ _ _ _ _ _ _ _ _ hv' _ _ ih =>
    have hv'z : v'.countBorrowMut ℓ' = 0 := by
      have hp : ∀ u : Val, u.isPlainVal = Bool.true → u.countBorrowMut ℓ' = 0 := fun u hu => by
        induction u <;> simp_all [Val.isPlainVal, Val.countBorrowMut]
      cases v' with | ignored _ => rfl | _ => exact hp _ hv'
    by_cases he : ℓ' = ℓ₀
    · subst he
      have hhd_eq : listSumCnt (Val.countBorrowMut ℓ') (.borrowMut ℓ' v' :: vs₀) =
          1 + listSumCnt (Val.countBorrowMut ℓ') vs₀ := by
        simp [listSumCnt, Val.countBorrowMut, hv'z]
      rw [hhd_eq] at hle hsum
      exact ih (AtMostOneOf.of_zero_set (hsum (by omega)) (.unnamed _) (by simp [Val.countBorrowMut])) (by omega)
        (fun hp => by omega)
    · have hhd : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ (.sym σ₀ τ₀)) = 0 := by simp [Val.countBorrowMut, beq_iff_eq, he]
      have hhd' : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ v') = 0 := by simp [Val.countBorrowMut, hv'z, beq_iff_eq, he]
      rw [listSumCnt, List.map_cons, List.sum_cons, hhd', Nat.zero_add] at hle hsum
      exact ih (hup.of_set_zero_general (.unnamed _) (by simp [hhd])) hle fun hp =>
        (hsum hp).of_set_zero_general (.unnamed _) (by simp [hhd])
  | @mutBorrowKeyPres _ _ ℓ₀ u₀ _ σ_new τ₀ vs₀ _ _ _ _ _ _ _ _ _ _ ih =>
    by_cases he : ℓ' = ℓ₀
    · subst he
      have hhd_eq : listSumCnt (Val.countBorrowMut ℓ') (.borrowMut ℓ' (.ignored τ₀) :: vs₀) =
          1 + listSumCnt (Val.countBorrowMut ℓ') vs₀ := by
        simp [listSumCnt, Val.countBorrowMut]
      rw [hhd_eq] at hle hsum
      exact ih (AtMostOneOf.of_zero_set (hsum (by omega)) (.unnamed _) (by simp [Val.countBorrowMut])) (by omega)
        (fun hp => by omega)
    · have hhd : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ (.symB σ_new τ₀)) = 0 := by simp [Val.countBorrowMut, beq_iff_eq, he]
      have hhd' : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ (.ignored τ₀)) = 0 := by simp [Val.countBorrowMut, beq_iff_eq, he]
      rw [listSumCnt, List.map_cons, List.sum_cons, hhd', Nat.zero_add] at hle hsum
      exact ih (hup.of_set_zero_general (.unnamed _) (by simp [hhd])) hle fun hp =>
        (hsum hp).of_set_zero_general (.unnamed _) (by simp [hhd])
  | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ_in vs₀ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hrz : ∀ Ω : State, IsZeroOf (Val.countBorrowMut ℓ') Ω →
        IsZeroOf (Val.countBorrowMut ℓ') (Ω.resolvePendingLoanProjs ℓ₀ σ_new) := fun Ω hz =>
      ⟨hz.1, by simp [State.resolvePendingLoanProjs, absSumCnt, List.map_map, Function.comp_def]; exact hz.2⟩
    by_cases he : ℓ' = ℓ₀
    · subst he
      have hhd_eq : listSumCnt (Val.countBorrowMut ℓ') (.borrowMut ℓ' (.ignored τ_in) :: vs₀) =
          1 + listSumCnt (Val.countBorrowMut ℓ') vs₀ := by
        simp [listSumCnt, Val.countBorrowMut]
      rw [hhd_eq] at hle hsum
      exact ih (AtMostOneOf.of_resolvePendingLoanProjs'
        (AtMostOneOf.of_zero_set (hsum (by omega)) (.unnamed _) (by simp [Val.countBorrowMut]))) (by omega)
        (fun hp => by omega)
    · have hhd : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ (.symB σ_new τ_in)) = 0 := by simp [Val.countBorrowMut, beq_iff_eq, he]
      have hhd' : Val.countBorrowMut ℓ' (.borrowMut ℓ₀ (.ignored τ_in)) = 0 := by simp [Val.countBorrowMut, beq_iff_eq, he]
      rw [listSumCnt, List.map_cons, List.sum_cons, hhd', Nat.zero_add] at hle hsum
      exact ih (AtMostOneOf.of_resolvePendingLoanProjs'
        (hup.of_set_zero_general (.unnamed _) (by simp [hhd]))) hle fun hp =>
        hrz _ ((hsum hp).of_set_zero_general (.unnamed _) (by simp [hhd]))

private theorem releaseAbsValsNested_preserves_noStackedLoanShr {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    (h : Ω₀.NoStackedLoanShr) : Ω'.NoStackedLoanShr := by
  induction hrel with
  | nil => exact h
  | plain _ _ ih => exact ih h
  | sharedBorrow _ _ ih => exact ih (h.set (.unnamed _) (by simp [Val.noStackedLoanShr]))
  | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih (h.set (.unnamed _) (by simp [Val.noStackedLoanShr]))
  | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih (h.set (.unnamed _) (by simp [Val.noStackedLoanShr]))
  | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have h₁ := h.set (.unnamed u₀) (v := .borrowMut ℓ₀ (.symB σ_new τ_in)) rfl
    exact ih ⟨h₁.1, fun B' hB' => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'; exact h₁.2 B hB⟩

private theorem releaseAbsValsNested_preserves_envIsEnvVal {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    (h : Ω₀.EnvIsEnvVal) : Ω'.EnvIsEnvVal := by
  induction hrel with
  | nil => exact h
  | plain _ _ ih => exact ih h
  | sharedBorrow _ _ ih => exact ih (h.set (.unnamed _) (by simp [Val.isEnvVal]))
  | mutBorrow _ _ _ _ _ _ _ _ ih => exact ih (h.set (.unnamed _) (by simp [Val.isEnvVal]))
  | mutBorrowKeyPres _ _ _ _ _ _ ih => exact ih (h.set (.unnamed _) (by simp [Val.isEnvVal]))
  | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have h₁ := h.set (.unnamed u₀) (v := .borrowMut ℓ₀ (.symB σ_new τ_in)) rfl
    exact ih fun id v hg => h₁ id v hg

private theorem releaseAbsValsNested_preserves_sharedLoansTyped {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    (h : ∀ ℓ : Loan, ∃ τ_ref : Ty,
      IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω₀ ∧
      IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω₀ ∧
      listSumCnt (Val.badBorrowShrResTy ℓ τ_ref) vs = 0) :
    Ω'.SharedLoansTyped := by
  induction hrel with
  | nil => intro ℓ; obtain ⟨τ_ref, hl, hb, _⟩ := h ℓ; exact ⟨τ_ref, hl, hb⟩
  | plain _ _ ih =>
    apply ih; intro ℓ; obtain ⟨τ_ref, hl, hb, hvs⟩ := h ℓ
    simp only [listSumCnt_cons] at hvs; exact ⟨τ_ref, hl, hb, by omega⟩
  | sharedBorrow _ _ ih =>
    apply ih; intro ℓ; obtain ⟨τ_ref, hl, hb, hvs⟩ := h ℓ
    simp only [listSumCnt_cons] at hvs
    exact ⟨τ_ref, hl.of_set_zero_general _ (by simp [Val.badLoanShrTy]),
      hb.of_set_zero_general _ (by omega), by omega⟩
  | mutBorrow _ _ _ _ _ _ _ _ ih | mutBorrowKeyPres _ _ _ _ _ _ ih =>
    apply ih; intro ℓ; obtain ⟨τ_ref, hl, hb, hvs⟩ := h ℓ
    simp only [listSumCnt_cons] at hvs
    exact ⟨τ_ref, hl.of_set_zero_general _ (by simp [Val.badLoanShrTy]),
      hb.of_set_zero_general _ (by simp [Val.badBorrowShrResTy]), by omega⟩
  | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih; intro ℓ; obtain ⟨τ_ref, hl, hb, hvs⟩ := h ℓ
    simp only [listSumCnt_cons] at hvs
    have hl₁ := hl.of_set_zero_general (.unnamed u₀) (v := .borrowMut ℓ₀ (.symB σ_new τ_in)) rfl
    have hb₁ := hb.of_set_zero_general (.unnamed u₀) (v := .borrowMut ℓ₀ (.symB σ_new τ_in)) rfl
    have hrz : ∀ {cnt : Val → Nat} {Ω : State}, IsZeroOf cnt Ω →
        IsZeroOf cnt (Ω.resolvePendingLoanProjs ℓ₀ σ_new) := fun {cnt Ω} hz =>
      ⟨hz.1, by simp [State.resolvePendingLoanProjs, absSumCnt, List.map_map, Function.comp_def]; exact hz.2⟩
    exact ⟨τ_ref, hrz hl₁, hrz hb₁, by omega⟩

/-- Pure `PartialStateWF` preservation for `ReorgCoreI.endAbstractionNested`. -/
theorem endAbstractionNested_preserves_partialStateWF
    {Ω Ω_mid Ω_p : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    {links : List ProjReleaseLink}
    (hΩ : PartialStateWF Ω)
    (hA : Ω.findAbs? A.absId = some A)
    (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs kpPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs kpPairs Ω_p links)
    (_huniq : Ω.UniqueAbsAt A.absId) :
    PartialStateWF (Ω_p.removeWaitsOnAll A.absId) := by
  have h_all_mid : Ω_mid.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [releaseAbsValsNested_abs_map_absId hrel]
    exact hΩ.allUniqueAbs.removeAbs A.absId
  have h_noMixed_mid : Ω_mid.NoMixedLoans := fun ℓ hshr => by
    have hshr_rem : (Ω.removeAbs A.absId).containsLoanShr ℓ :=
      Classical.byContradiction fun h => releaseAbsValsNested_not_containsLoanShr hrel h hshr
    have hshr_Ω : Ω.containsLoanShr ℓ := by
      rcases hshr_rem with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hg, hc⟩
      · exact .inr ⟨B, (List.mem_filter.mp hB).1, hc⟩
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr_Ω
    refine ⟨fun hlm' => hlm ?_, fun hbm' => ?_⟩
    · have hlm_rem : (Ω.removeAbs A.absId).containsLoanMut ℓ :=
        Classical.byContradiction fun h => releaseAbsValsNested_not_containsLoanMut hrel h hlm'
      rcases hlm_rem with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact .inl ⟨id, v, hg, hc⟩
      · exact .inr ⟨B, (List.mem_filter.mp hB).1, hc⟩
    · have hno_rem : ¬ (Ω.removeAbs A.absId).containsBorrowMut ℓ := fun h => by
        rcases h with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
        · exact hbm (.inl ⟨id, v, hg, hc⟩)
        · exact hbm (.inr ⟨B, (List.mem_filter.mp hB).1, hc⟩)
      have hno_vals : ∀ w ∈ A.vals, w.containsBorrowMut ℓ = Bool.false := fun w hw => by
        cases hc : w.containsBorrowMut ℓ
        · rfl
        · exfalso; exact hbm (.inr ⟨A, List.mem_of_find?_eq_some hA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩)
      exact releaseAbsValsNested_not_containsBorrowMut hrel hno_rem hno_vals hbm'
  have h_bm_mid : Ω_mid.UniqueBorrowMut := fun ℓ' => by
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ') with ⟨hc, hp, ha, hcr⟩
    have hfind := absSumCnt_removeAbs_add_of_find (Val.countBorrowMut ℓ') (As := Ω.abs) hA
    have hamo_rem : AtMostOneOf (Val.countBorrowMut ℓ') (Ω.removeAbs A.absId) :=
      ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_removeAbs A.absId
    exact releaseAbsValsNested_preserves_uniqueBorrowMut hrel hamo_rem (by omega) fun hpos => by
      refine ⟨fun id v hg => ?_, by
        change absSumCnt (Val.countBorrowMut ℓ') (Ω.abs.filter (fun B => B.absId != A.absId)) = 0; omega⟩
      cases hcv : Val.countBorrowMut ℓ' v with
      | zero => rfl
      | succ _ => exfalso; exact hcr ⟨⟨id, v, hg, by omega⟩, by omega⟩
  have hΩ_mid : PartialStateWF Ω_mid := ⟨
    h_all_mid,
    h_noMixed_mid,
    releaseAbsValsNested_preserves_uniqueSym hrel (fun σ => (atMostOneSym_iff).mpr (((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_removeAbs A.absId)),
    releaseAbsValsNested_preserves_uniqueLoanMut hrel (fun ℓ => (atMostOneLoanMut_iff).mpr (((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ)).of_removeAbs A.absId)),
    h_bm_mid,
    releaseAbsValsNested_preserves_noStackedLoanShr hrel (hΩ.noStackedLoanShr.removeAbs A.absId),
    releaseAbsValsNested_preserves_envIsEnvVal hrel (hΩ.envIsEnvVal.removeAbs A.absId),
    releaseAbsValsNested_preserves_sharedLoansTyped hrel fun ℓ' => by
      obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      have hfind := absSumCnt_removeAbs_add_of_find (Val.badBorrowShrResTy ℓ' τ_ref) (As := Ω.abs) hA
      have := hzb.2
      exact ⟨τ_ref, hzl.of_removeAbs A.absId, hzb.of_removeAbs A.absId, by omega⟩⟩
  have hΩ_p : PartialStateWF Ω_p := ⟨
    hrelProjs.preserves_allUniqueAbs hΩ_mid.allUniqueAbs,
    hrelProjs.preserves_noMixedLoans hΩ_mid.noMixedLoans,
    hrelProjs.preserves_uniqueSym hΩ_mid.uniqueSym,
    hrelProjs.preserves_uniqueLoanMut hΩ_mid.uniqueLoanMut,
    hrelProjs.preserves_uniqueBorrowMut hΩ_mid.uniqueBorrowMut,
    hrelProjs.preserves_noStackedLoanShr hΩ_mid.noStackedLoanShr,
    hrelProjs.preserves_envIsEnvVal hΩ_mid.envIsEnvVal,
    hrelProjs.preserves_sharedLoansTyped hΩ_mid.sharedLoansTyped⟩
  exact hΩ_p.of_removeWaitsOnAll A.absId

end EndAbsNestedPartialWF

/-! ## Section 2: `endAbstractionNested` Preserves `StateProjWF` & `NestedReorgBaseWF` -/

section EndAbsNestedProjWF

private theorem tyRefRegionsMatch_refl (R : List RegionVar) (τ : Ty) : tyRefRegionsMatch R τ τ := by
  induction τ with
  | pair _ _ ih0 ih1 => exact ⟨ih0, ih1⟩
  | sum _ _ ih0 ih1 => exact ⟨ih0, ih1⟩
  | ref _ _ ih => exact ⟨Iff.rfl, ih⟩
  | refMut _ _ ih | unsafeCell _ ih => exact ih
  | bool | int | unit | rawPtr _ | adt _ => trivial

private theorem nodup_filterMap_tail' {α β : Type _} {f : α → Option β} {x : α} {xs : List α}
    (h : ((x :: xs).filterMap f).Nodup) : (xs.filterMap f).Nodup := by
  cases hfx : f x with
  | none => rw [List.filterMap_cons, hfx] at h; exact h
  | some _ => rw [List.filterMap_cons, hfx] at h; exact (List.nodup_cons.mp h).2

private theorem nodup_map_inj' {α β : Type _} (g : α → β) (l : List α)
    (hl : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) : (l.map g).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hl.1 ?_, ih hl.2 (fun x hx y hy => hinj x (.tail _ hx) y (.tail _ hy))⟩
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
    exact (hinj b (.tail _ hb) a (.head _) hba) ▸ hb

private theorem absProj_resolvePendingLoan_containsSym_mono' {ℓ₀ : Loan} {σ_new σ : SymId}
    {q : AbsProj} (hc : q.containsSym σ = Bool.true) :
    (q.resolvePendingLoan ℓ₀ σ_new).containsSym σ = Bool.true := by
  cases q with
  | pendingProjLoans ℓ' _ _ =>
    dsimp [AbsProj.resolvePendingLoan]; split
    · simp [AbsProj.containsSym] at hc
    · exact hc
  | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact hc

private theorem resolvePendingLoan_filterMap_projBorrows' (ℓ₀ : Loan) (σ_new : SymId) (ps : List AbsProj) :
    (ps.map (AbsProj.resolvePendingLoan ℓ₀ σ_new)).filterMap AbsProj.projBorrowsSlotData? =
      ps.filterMap AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
    cases q with
    | pendingProjLoans ℓ' _ _ =>
      dsimp only [AbsProj.resolvePendingLoan]
      by_cases hℓ : (ℓ' == ℓ₀) = Bool.true <;> simp [hℓ, AbsProj.projBorrowsSlotData?, ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [AbsProj.resolvePendingLoan]; rw [ih]

private theorem resolvePendingLoan_filterMap_pendingProjLoans' (ℓ₀ : Loan) (σ_new : SymId) (ps : List AbsProj) :
    ((ps.map (AbsProj.resolvePendingLoan ℓ₀ σ_new)).filterMap AbsProj.pendingProjLoansSlotData?).Sublist
      (ps.filterMap AbsProj.pendingProjLoansSlotData?) := by
  induction ps with
  | nil => exact .slnil
  | cons q qs ih =>
    rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
    cases q with
    | pendingProjLoans ℓ' τ' R' =>
      dsimp only [AbsProj.resolvePendingLoan]
      by_cases hℓ : (ℓ' == ℓ₀) = Bool.true
      · simp only [hℓ, ↓reduceIte, AbsProj.pendingProjLoansSlotData?]
        cases hg : giveBackDataTy? R' τ' with
        | none => simpa using ih
        | some d => exact ih.trans (List.sublist_cons_self _ _)
      · simp only [hℓ, Bool.false_eq_true, ↓reduceIte]
        cases hg : giveBackDataTy? R' τ' with
        | none => simp only [AbsProj.pendingProjLoansSlotData?, hg]; exact ih
        | some d =>
          simp only [AbsProj.pendingProjLoansSlotData?, hg, Option.map_some]
          exact .cons_cons _ ih
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [AbsProj.resolvePendingLoan]
      simp only [AbsProj.pendingProjLoansSlotData?]
      exact ih

private theorem resolvePendingLoan_inSlotData_nodup' {B : RegionAbs} {ℓ : Loan} {σ_new : SymId}
    (hfresh : ∀ p ∈ B.projs, p.containsSym σ_new = Bool.false)
    (hnd_in : B.inSlotData.Nodup) (hnd_ppl : B.pendingProjLoansData.Nodup) :
    ({ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new) } : RegionAbs).inSlotData.Nodup := by
  have hnd_pl : B.projLoansData.Nodup := (List.nodup_append.mp hnd_in).2.1
  have hnd_lm : (B.loansMutData.map fun p => (SlotKey.loan p.1, p.2)).Nodup :=
    (List.nodup_append.mp hnd_in).1
  have hsub : ∀ ps : List AbsProj, (∀ p ∈ ps, p.containsSym σ_new = Bool.false) →
      (ps.filterMap AbsProj.projLoansSlotData?).Nodup →
      (ps.filterMap AbsProj.pendingProjLoansSlotData?).Nodup →
      ((ps.map (AbsProj.resolvePendingLoan ℓ σ_new)).filterMap AbsProj.projLoansSlotData?).Nodup := by
    intro ps hfr hp1 hp2
    induction ps with
    | nil => exact .nil
    | cons p ps ih =>
      have ih_res := ih (fun q hq => hfr q (.tail _ hq))
        (nodup_filterMap_tail' hp1) (nodup_filterMap_tail' hp2)
      rw [List.map_cons, List.filterMap_cons]
      cases p with
      | projLoans σ' τ' R' =>
        rw [List.filterMap_cons] at hp1
        cases hg : giveBackDataTy? R' τ' with
        | none => simpa [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?, hg] using ih_res
        | some dty =>
          simp only [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?, hg, Option.map_some, List.nodup_cons] at hp1 ⊢
          refine ⟨fun hm => ?_, ih_res⟩
          obtain ⟨x, hx, hxq⟩ := List.mem_filterMap.mp hm
          obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
          cases x₀ with
          | projLoans σ'' τ'' R'' =>
            simp only [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hxq
            obtain ⟨dty'', hg'', hEq⟩ := hxq
            rcases Prod.mk.inj hEq with ⟨hSk, rfl⟩
            cases hSk
            exact hp1.1 (List.mem_filterMap.mpr ⟨.projLoans σ' τ'' R', hx₀, by simp [AbsProj.projLoansSlotData?, hg'']⟩)
          | pendingProjLoans ℓ'' τ'' R'' =>
            dsimp only [AbsProj.resolvePendingLoan] at hxq
            split at hxq
            · simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hxq
              obtain ⟨_, _, hEq⟩ := hxq
              have hσ : σ_new = σ' := by injection (Prod.mk.inj hEq).1
              have h0 := hfr (.projLoans σ' τ' R') (.head _)
              simp [AbsProj.containsSym, hσ] at h0
            · simp [AbsProj.projLoansSlotData?] at hxq
          | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
            simp [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?] at hxq
      | pendingProjLoans ℓ' τ' R' =>
        rw [List.filterMap_cons] at hp2
        dsimp only [AbsProj.resolvePendingLoan]
        by_cases he : ℓ' = ℓ
        · subst he; simp only [beq_self_eq_true, ↓reduceIte]
          cases hg : giveBackDataTy? R' τ' with
          | none => simpa [AbsProj.projLoansSlotData?, hg] using ih_res
          | some dty =>
            simp only [AbsProj.projLoansSlotData?, AbsProj.pendingProjLoansSlotData?, hg, Option.map_some, List.nodup_cons] at hp2 ⊢
            refine ⟨fun hm => ?_, ih_res⟩
            obtain ⟨x, hx, hxq⟩ := List.mem_filterMap.mp hm
            obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
            cases x₀ with
            | projLoans σ'' τ'' R'' =>
              simp only [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hxq
              obtain ⟨_, _, hEq⟩ := hxq
              have hσ : σ'' = σ_new := by injection (Prod.mk.inj hEq).1
              have h0 := hfr (.projLoans σ'' τ'' R'') (.tail _ hx₀)
              simp [AbsProj.containsSym, hσ] at h0
            | pendingProjLoans ℓ'' τ'' R'' =>
              dsimp only [AbsProj.resolvePendingLoan] at hxq
              by_cases hℓ'' : (ℓ'' == ℓ') = Bool.true
              · simp only [hℓ'', ↓reduceIte, AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hxq
                obtain ⟨dty'', hg'', hEq⟩ := hxq
                rcases Prod.mk.inj hEq with ⟨hSk, rfl⟩
                have hR : R'' = R' := by injection hSk
                subst hR; have heℓ : ℓ'' = ℓ' := beq_iff_eq.mp hℓ''; subst heℓ
                exact hp2.1 (List.mem_filterMap.mpr ⟨.pendingProjLoans ℓ'' τ'' R'', hx₀, by
                  simp [AbsProj.pendingProjLoansSlotData?, hg'']⟩)
              · simp [hℓ'', AbsProj.projLoansSlotData?] at hxq
            | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
              simp [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?] at hxq
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, AbsProj.projLoansSlotData?]
          exact ih_res
      | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        simpa [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?] using ih_res
  dsimp only [RegionAbs.inSlotData, RegionAbs.loansMutData]
  rw [List.nodup_append]
  refine ⟨hnd_lm, hsub B.projs hfresh hnd_pl hnd_ppl, fun a ha b hb heq => ?_⟩
  subst heq
  obtain ⟨_, _, hp⟩ := List.mem_map.mp ha
  change a ∈ ((B.projs.map (AbsProj.resolvePendingLoan ℓ σ_new)).filterMap AbsProj.projLoansSlotData?) at hb
  obtain ⟨q, hqm, hq⟩ := List.mem_filterMap.mp hb
  obtain ⟨q₀, _, rfl⟩ := List.mem_map.mp hqm
  cases q₀ with
  | projLoans _ _ _ =>
    simp only [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hq
    obtain ⟨_, _, h1, _⟩ := hq; cases hp
  | pendingProjLoans ℓ' _ _ =>
    dsimp only [AbsProj.resolvePendingLoan] at hq
    split at hq
    · simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hq
      obtain ⟨_, _, h1, _⟩ := hq; cases hp
    · simp [AbsProj.projLoansSlotData?] at hq
  | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
    simp [AbsProj.resolvePendingLoan, AbsProj.projLoansSlotData?] at hq

private theorem releaseAbsValsNested_keyPres_props {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs) :
    (∀ p ∈ kpPairs, ∃ ℓ u τ, AbsProj.keyPres ℓ p.1 τ ∈ projs ∧ (u, p.2, τ) ∈ pairs ∧ Ω₀.FreshSym p.2) ∧
    (kpPairs.map Prod.snd).Nodup ∧
    (∀ p ∈ nestedPairs, Val.borrowMut p.2.1 (.ignored p.2.2.2) ∈ vs ∧
      p.2.2.2.hasBorrows = Bool.true ∧ p.2.2.2.flatMut = Bool.true ∧ Ω₀.FreshSym p.2.2.1) ∧
    (nestedPairs.map (fun q => q.2.2.1)).Nodup ∧
    (∀ σ, σ ∈ kpPairs.map Prod.snd → σ ∉ nestedPairs.map (fun q => q.2.2.1)) := by
  have hfs_mono : ∀ {Ω : State} {u : Unnamed} {w : Val} {s : SymId},
      Ω (.unnamed u) = none → (Ω.set (.unnamed u) w).FreshSym s → Ω.FreshSym s := by
    intro Ω u w s hnone hfs hc; apply hfs
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [hnone] at hg; cases hg
      · exact .inl ⟨id, v, by rw [State.set_ne _ _ he]; exact hg, hcv⟩
    · exact .inr ⟨B, hB, hcs⟩
  have hfs_rp : ∀ {Ω : State} {ℓ₀ : Loan} {σ_new s : SymId},
      (Ω.resolvePendingLoanProjs ℓ₀ σ_new).FreshSym s → Ω.FreshSym s := by
    intro Ω ℓ₀ σ_new s hfs hc; apply hfs
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
    · exact .inl ⟨id, v, hg, hcv⟩
    · refine .inr ⟨{ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new) },
        List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
        Bool.or_eq_true, List.any_eq_true] at hcs ⊢
      rcases hcs with ⟨v, hv, hcv⟩ | ⟨q, hq, hcq⟩
      · exact .inl ⟨v, hv, hcv⟩
      · exact .inr ⟨q.resolvePendingLoan ℓ₀ σ_new, List.mem_map.mpr ⟨q, hq, rfl⟩,
          absProj_resolvePendingLoan_containsSym_mono' hcq⟩
  induction hrel with
  | nil => refine ⟨fun _ h => ?_, List.nodup_nil, fun _ h => ?_, List.nodup_nil, fun _ h => ?_⟩ <;> simp at h
  | plain hpl hrest ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun p hp => let ⟨hb, h⟩ := h3 p hp; ⟨.tail _ hb, h⟩, h4, h5⟩
  | sharedBorrow hfresh hrest ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun p hp => let ⟨ℓ, u, τ, hm, hp', hfs⟩ := h1 p hp
      ⟨ℓ, u, τ, hm, hp', hfs_mono hfresh hfs⟩, h2,
      fun p hp => let ⟨hb, hb1, hf, hfs⟩ := h3 p hp
        ⟨.tail _ hb, hb1, hf, hfs_mono hfresh hfs⟩, h4, h5⟩
  | mutBorrow hfresh hfs hrest hsize hty hv' hnoKp _ ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨fun p hp => let ⟨ℓ, u, τ, hm, hp', hfs'⟩ := h1 p hp
      ⟨ℓ, u, τ, hm, .tail _ hp', hfs_mono hfresh hfs'⟩, h2,
      fun p hp => let ⟨hb, hb1, hf, hfs'⟩ := h3 p hp
        ⟨.tail _ hb, hb1, hf, hfs_mono hfresh hfs'⟩, h4, h5⟩
  | mutBorrowKeyPres hkp hfresh hfs hrest hnotIn _hnoPend ih =>
    rename_i Ω_s _ ℓ₀_s u₀_s σ_old_s σ_new_s τ₀_s _ _ nestedPairs_s _ kpPairs_s
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    have hnot_kp : σ_new_s ∉ kpPairs_s.map Prod.snd := fun hm => by
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      obtain ⟨_, _, _, _, _, hfs_p⟩ := h1 p hp
      exact hfs_p (.inl ⟨.unnamed u₀_s, .borrowMut ℓ₀_s (.symB σ_new_s τ₀_s),
        by rw [State.set_self], by simp [Val.containsSym, hpe]⟩)
    have hnot_np : σ_new_s ∉ nestedPairs_s.map (fun q => q.2.2.1) := fun hm => by
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      exact (h3 p hp).2.2.2 (.inl ⟨.unnamed u₀_s, .borrowMut ℓ₀_s (.symB σ_new_s τ₀_s),
        by rw [State.set_self], by simp [Val.containsSym, hpe]⟩)
    refine ⟨fun p hp => ?_, ?_, fun p hp => ?_, h4, fun σ hσ => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨ℓ₀_s, u₀_s, τ₀_s, AbsProj.findKeyPres?_mem hkp, .head _, hfs⟩
      · obtain ⟨ℓ, u, τ, hm, hp'', hfs'⟩ := h1 p hp'
        exact ⟨ℓ, u, τ, hm, .tail _ hp'', hfs_mono hfresh hfs'⟩
    · simp only [List.map_cons, List.nodup_cons]; exact ⟨hnot_kp, h2⟩
    · obtain ⟨hb, hb1, hf, hfs'⟩ := h3 p hp
      exact ⟨.tail _ hb, hb1, hf, hfs_mono hfresh hfs'⟩
    · simp only [List.map_cons, List.mem_cons] at hσ
      rcases hσ with rfl | hm
      · exact hnot_np
      · exact h5 σ hm
  | mutBorrowPending hbor hflat hfresh hfs hrest _hnotIn _hnoRef ih =>
    rename_i Ω_s _ ℓ₀_s u₀_s σ_new_s τ_in_s _ _ nestedPairs_s _ kpPairs_s
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    have hnot_kp : σ_new_s ∉ kpPairs_s.map Prod.snd := fun hm => by
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      obtain ⟨_, _, _, _, _, hfs_p⟩ := h1 p hp
      exact hfs_p (.inl ⟨.unnamed u₀_s, .borrowMut ℓ₀_s (.symB σ_new_s τ_in_s),
        by change (Ω_s.set (.unnamed u₀_s) _).get? (.unnamed u₀_s) = some _; rw [State.set_self],
        by simp [Val.containsSym, hpe]⟩)
    have hnot_np : σ_new_s ∉ nestedPairs_s.map (fun q => q.2.2.1) := fun hm => by
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      exact (h3 p hp).2.2.2 (.inl ⟨.unnamed u₀_s, .borrowMut ℓ₀_s (.symB σ_new_s τ_in_s),
        by change (Ω_s.set (.unnamed u₀_s) _).get? (.unnamed u₀_s) = some _; rw [State.set_self],
        by simp [Val.containsSym, hpe]⟩)
    refine ⟨fun p hp => ?_, h2, fun p hp => ?_, ?_, fun σ hσ hm => ?_⟩
    · obtain ⟨ℓ, u, τ, hm, hp', hfs'⟩ := h1 p hp
      exact ⟨ℓ, u, τ, hm, .tail _ hp', hfs_mono hfresh (hfs_rp hfs')⟩
    · rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨.head _, hbor, hflat, hfs⟩
      · obtain ⟨hb, hb1, hf, hfs'⟩ := h3 p hp'
        exact ⟨.tail _ hb, hb1, hf, hfs_mono hfresh (hfs_rp hfs')⟩
    · simp only [List.map_cons, List.nodup_cons]; exact ⟨hnot_np, h4⟩
    · simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with he | hm'
      · exact hnot_kp (he ▸ hσ)
      · exact h5 σ hσ hm'

private theorem releaseAbsValsNested_abs_orig {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {B : RegionAbs} (hB : B ∈ Ω'.abs) :
    ∃ B₀ ∈ Ω₀.abs, B₀.absId = B.absId ∧ B₀.vals = B.vals ∧
      (∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs ↔ AbsProj.keyPres ℓ s t ∈ B₀.projs) ∧
      (∀ s t R, AbsProj.projBorrows s t R ∈ B.projs ↔ AbsProj.projBorrows s t R ∈ B₀.projs) ∧
      (∀ s, B.projs.countP (fun q => q.isProjBorrows && (q.symId == s)) =
        B₀.projs.countP (fun q => q.isProjBorrows && (q.symId == s))) ∧
      (∀ s, B₀.projs.countP (fun q => q.isProjLoans && (q.symId == s)) ≤
        B.projs.countP (fun q => q.isProjLoans && (q.symId == s))) ∧
      (∀ s t R, AbsProj.projLoans s t R ∈ B.projs →
        AbsProj.projLoans s t R ∈ B₀.projs ∨
        ∃ u ℓ t₀, (u, ℓ, s, t₀) ∈ nestedPairs ∧ AbsProj.pendingProjLoans ℓ t R ∈ B₀.projs) := by
  induction hrel generalizing B with
  | nil =>
    exact ⟨B, hB, rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
      fun _ => rfl, fun _ => Nat.le_refl _, fun _ _ _ h => .inl h⟩
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih | mutBorrowKeyPres _ _ _ _ _ _ ih =>
    obtain ⟨B₀, hB₀, r⟩ := ih hB
    exact ⟨B₀, hB₀, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1,
      fun s t R h => (r.2.2.2.2.2.2 s t R h).imp id fun ⟨u, ℓ, t₀, hm, hp⟩ => ⟨u, ℓ, t₀, hm, hp⟩⟩
  | @mutBorrowPending _ _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨B₁, hB₁, hid, hv, hkp, hpb, hcb, hcl, hpl⟩ := ih hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB₁
    refine ⟨B₀, hB₀, hid, hv, fun ℓ s t => ?_, fun s t R => ?_, fun s => ?_, fun s => ?_, fun s t R h => ?_⟩
    · rw [hkp ℓ s t]; constructor
      · intro hm; obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
        cases q with
        | pendingProjLoans _ _ _ => dsimp [AbsProj.resolvePendingLoan] at hqe; split at hqe <;> cases hqe
        | keyPres _ _ _ => cases hqe; exact hq
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => cases hqe
      · intro hm; exact List.mem_map.mpr ⟨.keyPres ℓ s t, hm, rfl⟩
    · rw [hpb s t R]; constructor
      · intro hm; obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
        cases q with
        | pendingProjLoans _ _ _ => dsimp [AbsProj.resolvePendingLoan] at hqe; split at hqe <;> cases hqe
        | projBorrows _ _ _ => cases hqe; exact hq
        | projLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hqe
      · intro hm; exact List.mem_map.mpr ⟨.projBorrows s t R, hm, rfl⟩
    · rw [hcb s]; clear hid hv hkp hpb hcl hpl hB₁ hB₀ hB
      induction B₀.projs with
      | nil => rfl
      | cons q qs ihq =>
        rw [List.map_cons, List.countP_cons, List.countP_cons, ihq]
        cases q with
        | pendingProjLoans _ _ _ =>
          dsimp [AbsProj.resolvePendingLoan]; split <;> simp [AbsProj.isProjBorrows]
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
          dsimp [AbsProj.resolvePendingLoan]; rfl
    · refine Nat.le_trans ?_ (hcl s); clear hid hv hkp hpb hcb hpl hB₁ hB₀ hB
      induction B₀.projs with
      | nil => exact Nat.le_refl 0
      | cons q qs ihq =>
        rw [List.map_cons, List.countP_cons, List.countP_cons]
        cases q with
        | pendingProjLoans ℓq _ _ =>
          dsimp [AbsProj.resolvePendingLoan]
          by_cases hq : (ℓq == ℓ₀) = Bool.true
          · simp only [hq, ↓reduceIte, AbsProj.isProjLoans]
            exact Nat.le_trans ihq (Nat.le_add_right _ _)
          · simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact Nat.add_le_add_right ihq _
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
          dsimp [AbsProj.resolvePendingLoan]; exact Nat.add_le_add_right ihq _
    · rcases hpl s t R h with hm | ⟨u, ℓ, t₀, hm, hp⟩
      · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
        cases q with
        | projLoans _ _ _ => cases hqe; exact .inl hq
        | pendingProjLoans ℓq τq Rq =>
          dsimp [AbsProj.resolvePendingLoan] at hqe
          by_cases hℓ : (ℓq == ℓ₀) = Bool.true
          · simp only [hℓ, ↓reduceIte, AbsProj.projLoans.injEq] at hqe
            rcases hqe with ⟨rfl, rfl, rfl⟩
            exact .inr ⟨u₀, ℓ₀, τ_in, .head _, beq_iff_eq.mp hℓ ▸ hq⟩
          · simp [hℓ] at hqe
        | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hqe
      · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        cases q with
        | pendingProjLoans ℓq τq Rq =>
          dsimp [AbsProj.resolvePendingLoan] at hqe
          split at hqe <;> cases hqe
          exact .inr ⟨u, ℓ, t₀, .tail _ hm, hq⟩
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hqe

private theorem releaseAbsValsNested_not_freshSym_no_projLoans {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {s : SymId} (hnf : ¬ Ω₀.FreshSym s)
    (hno : ∀ B ∈ Ω₀.abs, ∀ τ' R', AbsProj.projLoans s τ' R' ∉ B.projs) :
    ∀ B ∈ Ω'.abs, ∀ τ' R', AbsProj.projLoans s τ' R' ∉ B.projs := by
  have hnf_set : ∀ (Ω : State) (u : Unnamed) (w : Val),
      Ω (.unnamed u) = none → ¬ Ω.FreshSym s → ¬ (Ω.set (.unnamed u) w).FreshSym s := by
    intro Ω u w hnone hnf' hfs; apply hnf'; intro hc; apply hfs
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [hnone] at hg; cases hg
      · exact .inl ⟨id, v, by rw [State.set_ne _ _ he]; exact hg, hcv⟩
    · exact .inr ⟨B, hB, hcs⟩
  induction hrel with
  | nil => exact hno
  | plain _ _ ih => exact ih hnf hno
  | @sharedBorrow Ω _ _ _ _ u₀ _ _ _ _ hfresh _ ih => exact ih (hnf_set Ω u₀ _ hfresh hnf) hno
  | @mutBorrow Ω _ _ _ _ u₀ _ _ _ _ _ _ hfresh _ _ _ _ _ _ _ ih => exact ih (hnf_set Ω u₀ _ hfresh hnf) hno
  | @mutBorrowKeyPres Ω _ _ u₀ _ _ _ _ _ _ _ _ _ hfresh _ _ _ _ ih => exact ih (hnf_set Ω u₀ _ hfresh hnf) hno
  | @mutBorrowPending Ω _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _ _ _ hfresh hfs _ _ _ ih =>
    have hne : s ≠ σ_new := fun he => by subst he; exact hnf hfs
    refine ih (fun hfs' => (hnf_set Ω u₀ (.borrowMut ℓ₀ (.symB σ_new τ_in)) hfresh hnf) ?_) ?_
    · intro hc; apply hfs'
      rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
      · exact .inl ⟨id, v, hg, hcv⟩
      · exact .inr ⟨{ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new) },
          List.mem_map.mpr ⟨B, hB, rfl⟩, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
            Bool.or_eq_true, List.any_eq_true] at hcs ⊢
          rcases hcs with ⟨v, hv, hcv⟩ | ⟨q, hq, hcq⟩
          · exact .inl ⟨v, hv, hcv⟩
          · exact .inr ⟨q.resolvePendingLoan ℓ₀ σ_new, List.mem_map.mpr ⟨q, hq, rfl⟩,
              absProj_resolvePendingLoan_containsSym_mono' hcq⟩⟩
    · intro B hB τ' R' hpl
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hpl
      cases q with
      | pendingProjLoans _ _ _ =>
        dsimp [AbsProj.resolvePendingLoan] at hqe; split at hqe <;> cases hqe
        exact absurd rfl hne
      | projLoans _ _ _ => cases hqe; exact hno B₀ hB₀ τ' R' hq
      | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hqe

private theorem releaseAbsValsNested_keyPres_no_projLoans {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs) :
    ∀ p ∈ kpPairs, ∀ B ∈ Ω'.abs, ∀ τ' R', AbsProj.projLoans p.2 τ' R' ∉ B.projs := by
  induction hrel with
  | nil => intro _ h; cases h
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ _ ih
  | mutBorrowPending _ _ _ _ _ _ _ ih => exact ih
  | @mutBorrowKeyPres Ω _ ℓ₀ u₀ σ_old σ_new τ₀ _ _ _ _ _ _ hfresh hfs hrest _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine releaseAbsValsNested_not_freshSym_no_projLoans hrest (fun hfs' => hfs' ?_) (fun B hB τ' R' hpl => ?_)
      · exact .inl ⟨.unnamed u₀, .borrowMut ℓ₀ (.symB σ_new τ₀), by rw [State.set_self], by simp [Val.containsSym]⟩
      · apply hfs; refine .inr ⟨B, hB, ?_⟩
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hpl, by simp [AbsProj.containsSym]⟩
    · exact ih p hp'

private theorem releaseAbsValsNested_valSym_char {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs) :
    (∀ s, s ∈ stateValSymBs Ω' →
      s ∈ stateValSymBs Ω₀ ∨
      (∃ σ_old ℓ t, (σ_old, s) ∈ kpPairs ∧ AbsProj.keyPres ℓ σ_old t ∈ projs) ∨
      (∃ u ℓ t, (u, ℓ, s, t) ∈ nestedPairs)) ∧
    (∀ s t, stateContainsAnySymWithTy Ω' s t →
      stateContainsAnySymWithTy Ω₀ s t ∨ Ω₀.FreshSym s) ∧
    (∀ s t, stateContainsSymBWithTy Ω' s t →
      stateContainsSymBWithTy Ω₀ s t ∨
      (∃ σ_old ℓ, (σ_old, s) ∈ kpPairs ∧ AbsProj.keyPres ℓ σ_old t ∈ projs) ∨
      (∃ u ℓ, (u, ℓ, s, t) ∈ nestedPairs)) := by
  have hfs_set : ∀ {Ω : State} {u : Unnamed} {w : Val} {s : SymId},
      Ω (.unnamed u) = none → (Ω.set (.unnamed u) w).FreshSym s → Ω.FreshSym s := by
    intro Ω u w s hnone hfs hc; apply hfs
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
    · by_cases he : id = .unnamed u
      · subst he; rw [hnone] at hg; cases hg
      · exact .inl ⟨id, v, by rw [State.set_ne _ _ he]; exact hg, hcv⟩
    · exact .inr ⟨B, hB, hcs⟩
  induction hrel with
  | nil => exact ⟨fun _ h => .inl h, fun _ _ h => .inl h, fun _ _ h => .inl h⟩
  | plain hpl hrest ih => exact ih
  | sharedBorrow hfresh hrest ih =>
    rename_i Ω_s _ ℓ₀_s τ₀_s _ u₀_s _ _ _ _
    refine ⟨fun s hm => ?_, fun s t hc => ?_, fun s t hc => ?_⟩
    · rcases ih.1 s hm with h₀ | hkp | hnp
      · rcases mem_stateValSymBs_iff.mp h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases he : id = .unnamed u₀_s
          · subst he; rw [State.set_self] at hg; cases hg; simp [valContainsSymB] at hcv
          · rw [State.set_ne _ _ he] at hg; exact .inl (mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hg, hcv⟩))
        · exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨B, hB, v, hv, hcv⟩))
      · exact .inr (.inl hkp)
      · exact .inr (.inr hnp)
    · rcases ih.2.1 s t hc with h₀ | hf
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases he : id = .unnamed u₀_s
          · subst he; rw [State.set_self] at hg; cases hg; simp [valContainsAnySymWithTy] at hcv
          · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
      · exact .inr (hfs_set hfresh hf)
    · rcases ih.2.2 s t hc with h₀ | hkp | hnp
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases he : id = .unnamed u₀_s
          · subst he; rw [State.set_self] at hg; cases hg; simp [valContainsSymBWithTy] at hcv
          · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
      · exact .inr (.inl hkp)
      · exact .inr (.inr hnp)
  | @mutBorrow Ω_s _ ℓ₀_s _ _ u₀_s σ₀_s τ₀_s _ _ _ _ hfresh hfs hrest hsize hty hv' hnoKp _ ih =>
    refine ⟨fun s hm => ?_, fun s t hc => ?_, fun s t hc => ?_⟩
    · rcases ih.1 s hm with h₀ | hkp | hnp
      · rcases mem_stateValSymBs_iff.mp h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases he : id = .unnamed u₀_s
          · subst he; rw [State.set_self] at hg; cases hg; simp [valContainsSymB] at hcv
          · rw [State.set_ne _ _ he] at hg; exact .inl (mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hg, hcv⟩))
        · exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨B, hB, v, hv, hcv⟩))
      · exact .inr (.inl hkp)
      · exact .inr (.inr hnp)
    · rcases ih.2.1 s t hc with h₀ | hf
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases he : id = .unnamed u₀_s
          · subst he; rw [State.set_self] at hg; cases hg
            simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
            rcases hcv with ⟨rfl, rfl⟩; exact .inr hfs
          · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
      · exact .inr (hfs_set hfresh hf)
    · rcases ih.2.2 s t hc with h₀ | hkp | hnp
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases he : id = .unnamed u₀_s
          · subst he; rw [State.set_self] at hg; cases hg; simp [valContainsSymBWithTy] at hcv
          · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
      · exact .inr (.inl hkp)
      · exact .inr (.inr hnp)
  | mutBorrowKeyPres hkp hfresh hfs hrest hnotIn _hnoPend ih =>
    rename_i Ω_s _ ℓ₀_s u₀_s σ_old_s σ_new_s τ₀_s _ _ _ _ _
    refine ⟨fun s hm => ?_, fun s t hc => ?_, fun s t hc => ?_⟩
    · rcases ih.1 s hm with h₀ | ⟨so, ℓ, t, hkm, hm_p⟩ | hnp
      · rcases mem_stateValSymBs_iff.mp h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases he : id = .unnamed u₀_s
          · subst he; rw [State.set_self] at hg; cases hg
            simp only [valContainsSymB, beq_iff_eq] at hcv; subst hcv
            exact .inr (.inl ⟨σ_old_s, ℓ₀_s, τ₀_s, .head _, AbsProj.findKeyPres?_mem hkp⟩)
          · rw [State.set_ne _ _ he] at hg; exact .inl (mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hg, hcv⟩))
        · exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨B, hB, v, hv, hcv⟩))
      · exact .inr (.inl ⟨so, ℓ, t, .tail _ hkm, hm_p⟩)
      · exact .inr (.inr hnp)
    · rcases ih.2.1 s t hc with h₀ | hf
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases he : id = .unnamed u₀_s
          · subst he; rw [State.set_self] at hg; cases hg
            simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
            rcases hcv with ⟨rfl, rfl⟩; exact .inr hfs
          · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
      · exact .inr (hfs_set hfresh hf)
    · rcases ih.2.2 s t hc with h₀ | ⟨so, ℓ, hkm, hm_p⟩ | hnp
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · by_cases he : id = .unnamed u₀_s
          · subst he; rw [State.set_self] at hg; cases hg
            simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
            rcases hcv with ⟨rfl, rfl⟩; exact .inr (.inl ⟨σ_old_s, ℓ₀_s, .head _, AbsProj.findKeyPres?_mem hkp⟩)
          · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
      · exact .inr (.inl ⟨so, ℓ, .tail _ hkm, hm_p⟩)
      · exact .inr (.inr hnp)
  | mutBorrowPending hbor hflat hfresh hfs hrest _hnotIn _hnoRef ih =>
    rename_i Ω _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _
    have hfs_rp : ∀ {s : SymId},
        ((Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ₀ σ_new).FreshSym s →
        Ω.FreshSym s := fun {s} hfs' => hfs_set hfresh fun hc => hfs' <| by
      rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, hcs⟩
      · exact .inl ⟨id, v, hg, hcv⟩
      · refine .inr ⟨{ B with projs := B.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new) },
          List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
          Bool.or_eq_true, List.any_eq_true] at hcs ⊢
        rcases hcs with ⟨v, hv, hcv⟩ | ⟨q, hq, hcq⟩
        · exact .inl ⟨v, hv, hcv⟩
        · exact .inr ⟨q.resolvePendingLoan ℓ₀ σ_new, List.mem_map.mpr ⟨q, hq, rfl⟩,
            absProj_resolvePendingLoan_containsSym_mono' hcq⟩
    refine ⟨fun s hm => ?_, fun s t hc => ?_, fun s t hc => ?_⟩
    · rcases ih.1 s hm with h₀ | hkp | ⟨u, ℓ, t, hnp⟩
      · rcases mem_stateValSymBs_iff.mp h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · change (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ_in))).get? id = some v at hg
          by_cases he : id = .unnamed u₀
          · subst he; rw [State.set_self] at hg; cases hg
            simp only [valContainsSymB, beq_iff_eq] at hcv; subst hcv
            exact .inr (.inr ⟨u₀, ℓ₀, τ_in, .head _⟩)
          · rw [State.set_ne _ _ he] at hg; exact .inl (mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hg, hcv⟩))
        · simp only [State.resolvePendingLoanProjs, List.mem_map] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := hB
          exact .inl (mem_stateValSymBs_iff.mpr (.inr ⟨B₀, hB₀, v, hv, hcv⟩))
      · exact .inr (.inl hkp)
      · exact .inr (.inr ⟨u, ℓ, t, .tail _ hnp⟩)
    · rcases ih.2.1 s t hc with h₀ | hf
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · change (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ_in))).get? id = some v at hg
          by_cases he : id = .unnamed u₀
          · subst he; rw [State.set_self] at hg; cases hg
            simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
            rcases hcv with ⟨rfl, rfl⟩; exact .inr hfs
          · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · simp only [State.resolvePendingLoanProjs, List.mem_map] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := hB; exact .inl (.inr ⟨B₀, hB₀, v, hv, hcv⟩)
      · exact .inr (hfs_rp hf)
    · rcases ih.2.2 s t hc with h₀ | hkp | ⟨u, ℓ, hnp⟩
      · rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · change (Ω.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ_in))).get? id = some v at hg
          by_cases he : id = .unnamed u₀
          · subst he; rw [State.set_self] at hg; cases hg
            simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
            rcases hcv with ⟨rfl, rfl⟩; exact .inr (.inr ⟨u₀, ℓ₀, .head _⟩)
          · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hcv⟩)
        · simp only [State.resolvePendingLoanProjs, List.mem_map] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := hB; exact .inl (.inr ⟨B₀, hB₀, v, hv, hcv⟩)
      · exact .inr (.inl hkp)
      · exact .inr (.inr ⟨u, ℓ, .tail _ hnp⟩)

private structure BridgeProjsStepWF (Ω_mid : State)
    (kpPairs : List (SymId × SymId)) (symTy : SymId → Ty → Prop)
    (Ω_step : State) (ps : List AbsProj) : Prop where
  allUnique : Ω_step.AllUniqueAbs
  inNodup : ∀ B ∈ Ω_step.abs, B.inSlotData.Nodup
  outNodup : ∀ B ∈ Ω_step.abs, B.outSlotData.Nodup
  absMeta : ∀ B ∈ Ω_step.abs, ∃ B₀ ∈ Ω_mid.abs,
    B.absId = B₀.absId ∧ B.vals = B₀.vals ∧
    (∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs ↔ AbsProj.keyPres ℓ s t ∈ B₀.projs) ∧
    (∀ s t R, AbsProj.projBorrows s t R ∈ B.projs ↔ AbsProj.projBorrows s t R ∈ B₀.projs)
  kpHasMore : ∀ B ∈ Ω_step.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs →
    (Ω_step.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum +
      ps.countP (fun p => p.isProjBorrows && (p.symId == s)) <
    (Ω_step.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum
  kpState : ∀ p ∈ kpPairs,
    (∀ B ∈ Ω_step.abs, ∀ τ' R', AbsProj.projLoans p.2 τ' R' ∉ B.projs) ∨
    (∀ B ∈ Ω_step.abs, ∀ τ' R', AbsProj.projLoans p.1 τ' R' ∉ B.projs)
  loansMatch : ∀ B ∈ Ω_step.abs, ∀ s τ' R', AbsProj.projLoans s τ' R' ∈ B.projs →
    ∀ t, symTy s t → EqUpToRegions τ' t ∧ tyRefRegionsMatch R' τ' t
  regNodup : ∀ s : SymId,
    (Ω_step.abs.flatMap fun B =>
      (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Nodup

private theorem bridgeProjsStepWF_of_updateAbsProjs {Ω_mid Ω₀ : State}
    {kpPairs : List (SymId × SymId)} {symTy : SymId → Ty → Prop}
    {ps_tail : List AbsProj} {ancId : AbsId} {A_anc : RegionAbs} {newProjs : List AbsProj}
    (hall : Ω₀.AllUniqueAbs) (hanc : Ω₀.findAbs? ancId = some A_anc)
    (habsMeta0 : ∀ B ∈ Ω₀.abs, ∃ B₀ ∈ Ω_mid.abs, B.absId = B₀.absId ∧ B.vals = B₀.vals ∧
      (∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs ↔ AbsProj.keyPres ℓ s t ∈ B₀.projs) ∧
      (∀ s t R, AbsProj.projBorrows s t R ∈ B.projs ↔ AbsProj.projBorrows s t R ∈ B₀.projs))
    (hin1 : ({ A_anc with projs := newProjs } : RegionAbs).inSlotData.Nodup)
    (hout1 : ({ A_anc with projs := newProjs } : RegionAbs).outSlotData.Nodup)
    (hin0 : ∀ B ∈ Ω₀.abs, B.inSlotData.Nodup) (hout0 : ∀ B ∈ Ω₀.abs, B.outSlotData.Nodup)
    (hkp_iff : ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ newProjs ↔ AbsProj.keyPres ℓ s t ∈ A_anc.projs)
    (hpb_iff : ∀ s t R, AbsProj.projBorrows s t R ∈ newProjs ↔ AbsProj.projBorrows s t R ∈ A_anc.projs)
    (hkpMore1 : ∀ B ∈ (Ω₀.updateAbsProjs ancId newProjs).abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B.projs →
      ((Ω₀.updateAbsProjs ancId newProjs).abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == s)).sum +
        ps_tail.countP (fun p => p.isProjBorrows && (p.symId == s)) <
      ((Ω₀.updateAbsProjs ancId newProjs).abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum)
    (hkpState1 : ∀ p ∈ kpPairs,
      (∀ B ∈ (Ω₀.updateAbsProjs ancId newProjs).abs, ∀ τ' R', AbsProj.projLoans p.2 τ' R' ∉ B.projs) ∨
      (∀ B ∈ (Ω₀.updateAbsProjs ancId newProjs).abs, ∀ τ' R', AbsProj.projLoans p.1 τ' R' ∉ B.projs))
    (hloans1 : ∀ B ∈ (Ω₀.updateAbsProjs ancId newProjs).abs, ∀ s τ' R', AbsProj.projLoans s τ' R' ∈ B.projs →
      ∀ t, symTy s t → EqUpToRegions τ' t ∧ tyRefRegionsMatch R' τ' t)
    (hreg1 : ∀ s : SymId,
      ((Ω₀.updateAbsProjs ancId newProjs).abs.flatMap fun B =>
        (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Nodup) :
    BridgeProjsStepWF Ω_mid kpPairs symTy (Ω₀.updateAbsProjs ancId newProjs) ps_tail := by
  have hmem_anc := List.mem_of_find?_eq_some hanc
  have hid_anc : A_anc.absId = ancId := eq_of_beq (List.find?_some (p := fun A : RegionAbs => A.absId == ancId) hanc)
  refine ⟨?_, ?_, ?_, ?_, hkpMore1, hkpState1, hloans1, hreg1⟩
  · unfold State.AllUniqueAbs at hall ⊢
    have : ((Ω₀.updateAbsProjs ancId newProjs).abs.map RegionAbs.absId) = Ω₀.abs.map RegionAbs.absId := by
      simp only [State.updateAbsProjs, List.map_map, Function.comp_def]
      exact List.map_congr_left fun B _ => by split <;> rfl
    rwa [this]
  · intro B hB; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBeq : (B₀.absId == ancId) = Bool.true
    · have hBA := abs_eq_of_nodup_id hall hB₀ hmem_anc ((beq_iff_eq.mp hBeq).trans hid_anc.symm)
      subst B₀; simpa [hBeq] using hin1
    · simp only [Bool.eq_false_iff.mpr hBeq, Bool.false_eq_true, ↓reduceIte]; exact hin0 B₀ hB₀
  · intro B hB; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBeq : (B₀.absId == ancId) = Bool.true
    · have hBA := abs_eq_of_nodup_id hall hB₀ hmem_anc ((beq_iff_eq.mp hBeq).trans hid_anc.symm)
      subst B₀; simpa [hBeq] using hout1
    · simp only [Bool.eq_false_iff.mpr hBeq, Bool.false_eq_true, ↓reduceIte]; exact hout0 B₀ hB₀
  · intro B hB; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    obtain ⟨B_orig, hBo, hid, hval, hkp_o, hpb_o⟩ := habsMeta0 B₀ hB₀
    by_cases hBeq : (B₀.absId == ancId) = Bool.true
    · have hBA := abs_eq_of_nodup_id hall hB₀ hmem_anc ((beq_iff_eq.mp hBeq).trans hid_anc.symm)
      subst B₀
      refine ⟨B_orig, hBo, by simpa [hBeq] using hid, by simpa [hBeq] using hval, ?_, ?_⟩
      · intro ℓ s t; rw [← hkp_o ℓ s t]; simp only [hBeq, ↓reduceIte]; exact hkp_iff ℓ s t
      · intro s t R; rw [← hpb_o s t R]; simp only [hBeq, ↓reduceIte]; exact hpb_iff s t R
    · simp only [Bool.eq_false_iff.mpr hBeq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨B_orig, hBo, hid, hval, hkp_o, hpb_o⟩

private theorem sublist_flatMap_right' {α β : Type _} {l₁ l₂ : List α} (f : α → List β)
    (h : l₁.Sublist l₂) : (l₁.flatMap f).Sublist (l₂.flatMap f) := by
  induction h with
  | slnil => exact .slnil
  | cons a h ih => simp only [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a h ih => simp only [List.flatMap_cons]; exact List.Sublist.append (.refl _) ih

private theorem bridgeProjsStepWF_preserves_releaseAbsProjsI
    {Ω_mid : State} {kpPairs : List (SymId × SymId)} {symTy : SymId → Ty → Prop}
    {Ω_step Ω' : State} {ps : List AbsProj} {links : List ProjReleaseLink}
    (hkp_nodup : (kpPairs.map Prod.snd).Nodup)
    (hkp_no_chain : ∀ p₁ ∈ kpPairs, ∀ p₂ ∈ kpPairs, p₁.2 ≠ p₂.1)
    (hkp_symTy : ∀ σ_old σ_new t, (σ_old, σ_new) ∈ kpPairs → symTy σ_new t → symTy σ_old t)
    (hno_kp_mid : ∀ B₀ ∈ Ω_mid.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B₀.projs →
      ∀ p ∈ kpPairs, s ≠ p.1 ∧ s ≠ p.2)
    (hwf : BridgeProjsStepWF Ω_mid kpPairs symTy Ω_step ps)
    (hrel : ReleaseAbsProjsI Ω_step ps kpPairs Ω' links) :
    BridgeProjsStepWF Ω_mid kpPairs symTy Ω' [] := by
  induction hrel with
  | nil _ _ => exact hwf
  | @keyPres Ω₀ _ ℓ_kp σ_old σ_new τ_kp ps_tail kpPairs ancId A_anc _ hkp hanc huniq hhas huniqLender _ _ hrest ih =>
    let renameF : AbsProj → AbsProj := fun
      | .projLoans σ' τ' R' => if σ' == σ_old then .projLoans σ_new τ' R' else .projLoans σ' τ' R'
      | p => p
    have hmem_anc := List.mem_of_find?_eq_some hanc
    have hid_anc : A_anc.absId = ancId := eq_of_beq (List.find?_some (p := fun A : RegionAbs => A.absId == ancId) hanc)
    have hσ_new_noLoans : ∀ B ∈ Ω₀.abs, ∀ τ' R', AbsProj.projLoans σ_new τ' R' ∉ B.projs := by
      rcases hwf.kpState (σ_old, σ_new) hkp with hl | hr
      · exact hl
      · exfalso; obtain ⟨p, hp, hcomp⟩ := List.any_eq_true.mp hhas
        simp only [Bool.and_eq_true, beq_iff_eq] at hcomp
        cases p with
        | projLoans s τ' R' => dsimp [AbsProj.symId] at hcomp; exact hr A_anc hmem_anc τ' R' (hcomp.2 ▸ hp)
        | _ => simp [AbsProj.isProjLoans] at hcomp
    have hkp_iff : ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ A_anc.projs.map renameF ↔ AbsProj.keyPres ℓ s t ∈ A_anc.projs := by
      intro ℓ s t; constructor
      · intro hm; obtain ⟨q, hq, hqm⟩ := List.mem_map.mp hm
        cases q with
        | keyPres _ _ _ => cases hqm; exact hq
        | projLoans _ _ _ => dsimp [renameF] at hqm; split at hqm <;> cases hqm
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hqm
      · intro hm; exact List.mem_map.mpr ⟨.keyPres ℓ s t, hm, rfl⟩
    have hpb_iff : ∀ s t R, AbsProj.projBorrows s t R ∈ A_anc.projs.map renameF ↔ AbsProj.projBorrows s t R ∈ A_anc.projs := by
      intro s t R; constructor
      · intro hm; obtain ⟨q, hq, hqm⟩ := List.mem_map.mp hm
        cases q with
        | projBorrows _ _ _ => cases hqm; exact hq
        | projLoans _ _ _ => dsimp [renameF] at hqm; split at hqm <;> cases hqm
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hqm
      · intro hm; exact List.mem_map.mpr ⟨.projBorrows s t R, hm, rfl⟩
    have hin1 : ({ A_anc with projs := A_anc.projs.map renameF } : RegionAbs).inSlotData.Nodup := by
      let f : SlotKey × DataTy → SlotKey × DataTy := fun (k, d) =>
        (match k with | .symProj s R => .symProj (if s == σ_old then σ_new else s) R | k' => k', d)
      have heq : ({ A_anc with projs := A_anc.projs.map renameF } : RegionAbs).inSlotData = A_anc.inSlotData.map f := by
        simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData, List.map_append, List.map_map, Function.comp_def]
        congr 1; induction A_anc.projs with
        | nil => rfl
        | cons p ps ihp =>
          cases p with
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
            simp only [List.map_cons, List.filterMap_cons, renameF, AbsProj.projLoansSlotData?]; exact ihp
          | projLoans s τ' R' =>
            rw [List.map_cons]
            have hhd : renameF (.projLoans s τ' R') =
                if (s == σ_old) = Bool.true then .projLoans σ_new τ' R' else .projLoans s τ' R' := rfl
            rw [hhd, List.filterMap_cons, List.filterMap_cons]
            by_cases hs : s = σ_old
            · subst s
              cases hgb : giveBackDataTy? R' τ'
              · simp [AbsProj.projLoansSlotData?, hgb, ihp]
              · simp only [beq_self_eq_true, ↓reduceIte, AbsProj.projLoansSlotData?, hgb, Option.map_some,
                  List.map_cons]
                rw [ihp]; exact congrArg (· :: _) (by simp [f])
            · cases hgb : giveBackDataTy? R' τ'
              · simp [AbsProj.projLoansSlotData?, beq_false_of_ne hs, hgb, ihp]
              · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte, AbsProj.projLoansSlotData?, hgb,
                  Option.map_some, List.map_cons]
                rw [ihp]; exact congrArg (· :: _) (by simp only [f, beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte])
      rw [heq]; refine nodup_map_inj' f A_anc.inSlotData (hwf.inNodup A_anc hmem_anc) fun ⟨x, dx⟩ hx ⟨y, dy⟩ hy hxy => ?_
      cases x with
      | loan lx => cases y with | loan ly => simp only [f, Prod.mk.injEq, SlotKey.loan.injEq] at hxy; rw [hxy.1, hxy.2] | _ => simp [f] at hxy
      | pending lx rx => cases y with | pending ly ry => simp only [f, Prod.mk.injEq, SlotKey.pending.injEq] at hxy; rw [hxy.1.1, hxy.1.2, hxy.2] | _ => simp [f] at hxy
      | childOut lx rx => cases y with | childOut ly ry => simp only [f, Prod.mk.injEq, SlotKey.childOut.injEq] at hxy; rw [hxy.1.1, hxy.1.2, hxy.2] | _ => simp [f] at hxy
      | symProj sx rx => cases y with
        | symProj sy ry =>
          simp only [f, Prod.mk.injEq, SlotKey.symProj.injEq] at hxy
          rcases hxy with ⟨⟨hs, hreq⟩, hdeq⟩; subst hreq; subst hdeq
          have hmem : ∀ s r d, (SlotKey.symProj s r, d) ∈ A_anc.inSlotData → ∃ τ, AbsProj.projLoans s τ r ∈ A_anc.projs := by
            intro s r d hm; rcases List.mem_append.mp hm with h1 | h2
            · obtain ⟨_, _, h⟩ := List.mem_map.mp h1; cases h
            · obtain ⟨p, hp, hq⟩ := List.mem_filterMap.mp h2
              cases p with
              | projLoans s' τ' r' =>
                simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hq
                obtain ⟨_, _, heq⟩ := hq
                rcases Prod.mk.inj heq with ⟨hk, _⟩; injection hk with hs' hr'; exact ⟨τ', hs' ▸ hr' ▸ hp⟩
              | _ => simp [AbsProj.projLoansSlotData?] at hq
          by_cases h1 : sx = σ_old <;> by_cases h2 : sy = σ_old
          · subst h1; subst h2; rfl
          · simp only [h1, beq_self_eq_true, ↓reduceIte, beq_false_of_ne h2, Bool.false_eq_true] at hs
            obtain ⟨τy, hy'⟩ := hmem sy rx dx hy; exact absurd (hs.symm ▸ hy') (hσ_new_noLoans A_anc hmem_anc τy rx)
          · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true] at hs
            obtain ⟨τx, hx'⟩ := hmem sx rx dx hx; exact absurd (hs ▸ hx') (hσ_new_noLoans A_anc hmem_anc τx rx)
          · simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte] at hs; rw [hs]
        | _ => simp [f] at hxy
    have hout1 : ({ A_anc with projs := A_anc.projs.map renameF } : RegionAbs).outSlotData.Nodup := by
      have heq : ({ A_anc with projs := A_anc.projs.map renameF } : RegionAbs).outSlotData = A_anc.outSlotData := by
        dsimp only [RegionAbs.outSlotData, RegionAbs.projBorrowsData]; congr 1
        induction A_anc.projs with
        | nil => rfl
        | cons p ps_t ihp => cases p with
          | projLoans σ' τ' R' =>
            rw [List.map_cons]
            have hhd : renameF (.projLoans σ' τ' R') =
                if (σ' == σ_old) = Bool.true then .projLoans σ_new τ' R' else .projLoans σ' τ' R' := rfl
            rw [hhd]
            by_cases hs : (σ' == σ_old) = Bool.true
            · simp only [hs, ↓reduceIte, List.filterMap_cons]; exact ihp
            · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]; exact ihp
          | projBorrows σ' τ' R' =>
            rw [List.map_cons]
            have hhd : renameF (.projBorrows σ' τ' R') = .projBorrows σ' τ' R' := rfl
            rw [hhd, List.filterMap_cons, List.filterMap_cons]
            cases AbsProj.projBorrowsSlotData? (.projBorrows σ' τ' R')
            · exact ihp
            · exact congrArg (_ :: ·) ihp
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
            rw [List.map_cons]
            simp only [renameF, List.filterMap_cons, AbsProj.projBorrowsSlotData?]
            exact ihp
      rw [heq]; exact hwf.outNodup A_anc hmem_anc
    have hstep1 := bridgeProjsStepWF_of_updateAbsProjs (symTy := symTy) hwf.allUnique hanc hwf.absMeta hin1 hout1
      hwf.inNodup hwf.outNodup hkp_iff hpb_iff
      (fun B hB ℓ s t hkpB => by
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        have hkp_anc : ∃ B_old ∈ Ω₀.abs, AbsProj.keyPres ℓ s t ∈ B_old.projs := by
          by_cases hBeq : (B₀.absId == ancId) = Bool.true
          · have hBA := abs_eq_of_nodup_id hwf.allUnique hB₀ hmem_anc ((beq_iff_eq.mp hBeq).trans hid_anc.symm)
            subst B₀; simp only [hBeq, ↓reduceIte] at hkpB; exact ⟨A_anc, hB₀, (hkp_iff ℓ s t).mp hkpB⟩
          · simp only [Bool.eq_false_iff.mpr hBeq, Bool.false_eq_true, ↓reduceIte] at hkpB; exact ⟨B₀, hB₀, hkpB⟩
        obtain ⟨B_old, hBo, hkpBo⟩ := hkp_anc
        obtain ⟨B_mid, hBm, _, _, hkp_o, _⟩ := hwf.absMeta B_old hBo
        obtain ⟨hs1, hs2⟩ := hno_kp_mid B_mid hBm ℓ s t ((hkp_o ℓ s t).mp hkpBo) (σ_old, σ_new) hkp
        have hmore₀ := hwf.kpHasMore B_old hBo ℓ s t hkpBo
        simp only [List.countP_cons, AbsProj.isProjBorrows, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hmore₀
        have hpb_eq : ((Ω₀.updateAbsProjs ancId (A_anc.projs.map renameF)).abs.map fun C =>
            C.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
            (Ω₀.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == s)) := by
          simp only [State.updateAbsProjs, List.map_map, Function.comp_def]
          refine List.map_congr_left fun C hC => ?_
          by_cases hCe : (C.absId == ancId) = Bool.true
          · have hCA := abs_eq_of_nodup_id hwf.allUnique hC hmem_anc ((beq_iff_eq.mp hCe).trans hid_anc.symm)
            subst C; simp only [hCe, ↓reduceIte, List.countP_map]; congr 1; funext q
            cases q with | projLoans _ _ _ => dsimp [renameF, Function.comp_def]; split <;> rfl | _ => rfl
          · simp [Bool.eq_false_iff.mpr hCe]
        have hpl_eq : ((Ω₀.updateAbsProjs ancId (A_anc.projs.map renameF)).abs.map fun C =>
            C.projs.countP fun p => p.isProjLoans && (p.symId == s)) =
            (Ω₀.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)) := by
          simp only [State.updateAbsProjs, List.map_map, Function.comp_def]
          refine List.map_congr_left fun C hC => ?_
          by_cases hCe : (C.absId == ancId) = Bool.true
          · have hCA := abs_eq_of_nodup_id hwf.allUnique hC hmem_anc ((beq_iff_eq.mp hCe).trans hid_anc.symm)
            subst C; simp only [hCe, ↓reduceIte, List.countP_map]; congr 1; funext q
            cases q with
            | projLoans σ' _ _ =>
              dsimp [Function.comp_def, renameF]; by_cases hso : σ' = σ_old
              · subst hso; simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hs1.symm, beq_false_of_ne hs2.symm]
              · simp [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hso]
            | _ => rfl
          · simp [Bool.eq_false_iff.mpr hCe]
        rw [hpb_eq, hpl_eq]; exact hmore₀)
      (fun p hp => by
        by_cases hp1 : p.1 = σ_old
        · refine .inr fun B hB τ' R' hpl => ?_
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBe : (B₀.absId == ancId) = Bool.true
          · simp only [hBe, ↓reduceIte] at hpl
            obtain ⟨q, _, hqm⟩ := List.mem_map.mp hpl
            cases q with
            | projLoans σ' _ _ =>
              dsimp [renameF] at hqm; split at hqm <;> simp only [AbsProj.projLoans.injEq] at hqm
              · exact hkp_no_chain (σ_old, σ_new) hkp p hp hqm.1
              · exact ‹¬ (σ' == σ_old) = Bool.true› (beq_iff_eq.mpr (hqm.1.trans hp1))
            | _ => cases hqm
          · simp only [Bool.eq_false_iff.mpr hBe, Bool.false_eq_true, ↓reduceIte] at hpl
            exact huniqLender B₀ hB₀ (fun h => hBe (beq_iff_eq.mpr h)) (.projLoans p.1 τ' R') hpl ⟨rfl, hp1⟩
        · have mono : ∀ s, s ≠ σ_new → (∀ B ∈ Ω₀.abs, ∀ τ' R', AbsProj.projLoans s τ' R' ∉ B.projs) →
              ∀ B ∈ (Ω₀.updateAbsProjs ancId (A_anc.projs.map renameF)).abs, ∀ τ' R', AbsProj.projLoans s τ' R' ∉ B.projs := by
            intro s hs hno B hB τ' R' hpl; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
            by_cases hBe : (B₀.absId == ancId) = Bool.true
            · have hBA := abs_eq_of_nodup_id hwf.allUnique hB₀ hmem_anc ((beq_iff_eq.mp hBe).trans hid_anc.symm)
              subst B₀; simp only [hBe, ↓reduceIte] at hpl
              obtain ⟨q, hq, hqm⟩ := List.mem_map.mp hpl
              cases q with
              | projLoans σ' τ' R' =>
                dsimp [renameF] at hqm; split at hqm <;> simp only [AbsProj.projLoans.injEq] at hqm
                · exact hs hqm.1.symm
                · rcases hqm with ⟨rfl, rfl, rfl⟩; exact hno A_anc hmem_anc _ _ hq
              | _ => cases hqm
            · simp only [Bool.eq_false_iff.mpr hBe, Bool.false_eq_true, ↓reduceIte] at hpl
              exact hno B₀ hB₀ τ' R' hpl
          by_cases hp2 : p.2 = σ_new
          · refine .inr fun B hB τ' R' hpl => ?_
            have hp1_eq : p.1 = σ_old := by
              clear mono hp1 hwf
              have : ∀ ks : List (SymId × SymId), (ks.map Prod.snd).Nodup →
                  ∀ x y, (x, σ_new) ∈ ks → (y, σ_new) ∈ ks → x = y := fun ks hnd => by
                induction ks with
                | nil => intro _ _ ha; cases ha
                | cons k ks ihk =>
                  rw [List.map_cons, List.nodup_cons] at hnd
                  intro x y ha hb
                  rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
                  · exact (Prod.mk.inj (ha'.trans hb'.symm)).1
                  · exfalso; rw [← ha'] at hnd; exact hnd.1 (List.mem_map.mpr ⟨(y, σ_new), hb', rfl⟩)
                  · exfalso; rw [← hb'] at hnd; exact hnd.1 (List.mem_map.mpr ⟨(x, σ_new), ha', rfl⟩)
                  · exact ihk hnd.2 x y ha' hb'
              exact this kpPairs hkp_nodup p.1 σ_old (by rw [← hp2]; exact hp) hkp
            rw [hp1_eq] at hpl
            obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
            by_cases hBe : (B₀.absId == ancId) = Bool.true
            · have hBA := abs_eq_of_nodup_id hwf.allUnique hB₀ hmem_anc ((beq_iff_eq.mp hBe).trans hid_anc.symm)
              subst B₀; simp only [hBe, ↓reduceIte] at hpl
              obtain ⟨q, hq, hqm⟩ := List.mem_map.mp hpl
              cases q with
              | projLoans σ' _ _ =>
                dsimp [renameF] at hqm; split at hqm <;> simp only [AbsProj.projLoans.injEq] at hqm
                · exact hkp_no_chain _ hkp _ hkp hqm.1
                · next hne' => exact hne' (beq_iff_eq.mpr hqm.1)
              | _ => cases hqm
            · simp only [Bool.eq_false_iff.mpr hBe, Bool.false_eq_true, ↓reduceIte] at hpl
              exact huniqLender B₀ hB₀ (fun he => hBe (beq_iff_eq.mpr he)) (.projLoans σ_old τ' R') hpl ⟨rfl, rfl⟩
          · exact (hwf.kpState p hp).imp (mono p.2 hp2) (mono p.1 fun he => by
              exact hkp_no_chain _ hkp _ hp he.symm))
      (fun B hB s τ' R' hpl t hst => by
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBe : (B₀.absId == ancId) = Bool.true
        · have hBA := abs_eq_of_nodup_id hwf.allUnique hB₀ hmem_anc ((beq_iff_eq.mp hBe).trans hid_anc.symm)
          subst B₀; simp only [hBe, ↓reduceIte] at hpl
          obtain ⟨q, hq, hqm⟩ := List.mem_map.mp hpl
          cases q with
          | projLoans σ' τ₀' R₀' =>
            dsimp [renameF] at hqm
            by_cases hcond : (σ' == σ_old) = Bool.true
            · simp only [hcond, ↓reduceIte, AbsProj.projLoans.injEq] at hqm
              rcases hqm with ⟨hse, hτe, hRe⟩; subst hse; subst hτe; subst hRe
              exact hwf.loansMatch A_anc hmem_anc σ_old τ₀' R₀' (beq_iff_eq.mp hcond ▸ hq) t (hkp_symTy σ_old σ_new t hkp hst)
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte, AbsProj.projLoans.injEq] at hqm
              rcases hqm with ⟨hσe, hτe, hRe⟩; subst hσe; subst hτe; subst hRe
              exact hwf.loansMatch A_anc hmem_anc σ' τ₀' R₀' hq t hst
          | _ => cases hqm
        · simp only [Bool.eq_false_iff.mpr hBe, Bool.false_eq_true, ↓reduceIte] at hpl
          exact hwf.loansMatch B₀ hB₀ s τ' R' hpl t hst)
      (fun s => by
        by_cases hs_new : s = σ_new
        · have hsub : ((Ω₀.updateAbsProjs ancId (A_anc.projs.map renameF)).abs.flatMap fun B =>
              (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
              (Ω₀.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_old)).flatMap AbsProj.regions) := by
            rw [hs_new]
            have hall_orig := hwf.allUnique
            clear hwf hin1 hout1 hkp_iff hpb_iff
            have aux : ∀ As : List RegionAbs, (As.map RegionAbs.absId).Nodup →
                As.find? (fun A => A.absId == ancId) = some A_anc →
                (∀ B ∈ As, B.absId ≠ ancId → (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_new)).flatMap AbsProj.regions = []) →
                (∀ τ' R', AbsProj.projLoans σ_new τ' R' ∉ A_anc.projs) →
                ((As.map fun A => if A.absId == ancId then { A with projs := A_anc.projs.map renameF } else A).flatMap
                  fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_new)).flatMap AbsProj.regions).Sublist
                  (As.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_old)).flatMap AbsProj.regions) := by
              intro As hall_s hanc_s hne_s hnoA
              induction As with
              | nil => simp
              | cons B Bs ihB =>
                simp only [List.map_cons, List.flatMap_cons]
                by_cases hBe : (B.absId == ancId) = Bool.true
                · have hBA : B = A_anc := by rw [List.find?_cons, hBe] at hanc_s; exact Option.some.inj hanc_s
                  subst B; simp only [hBe, ↓reduceIte]
                  have hnil : ((Bs.map fun A => if A.absId == ancId then { A with projs := A_anc.projs.map renameF } else A).flatMap
                      fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_new)).flatMap AbsProj.regions) = [] := by
                    rw [List.eq_nil_iff_forall_not_mem]; intro r hr
                    obtain ⟨C, hC, hr⟩ := List.mem_flatMap.mp hr; obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
                    have hCne : C₀.absId ≠ ancId := fun he => by
                      rw [List.map_cons, List.nodup_cons] at hall_s
                      exact hall_s.1 (by rw [beq_iff_eq.mp hBe, ← he]; exact List.mem_map_of_mem hC₀)
                    simp only [beq_false_of_ne hCne, Bool.false_eq_true, ↓reduceIte] at hr
                    rw [hne_s C₀ (.tail _ hC₀) hCne] at hr; cases hr
                  rw [hnil, List.append_nil]
                  have hsubA : ∀ ps : List AbsProj, (∀ τ' R', AbsProj.projLoans σ_new τ' R' ∉ ps) →
                      (((ps.map renameF).filter fun p => p.isProjLoans && (p.symId == σ_new)).flatMap AbsProj.regions).Sublist
                        ((ps.filter fun p => p.isProjLoans && (p.symId == σ_old)).flatMap AbsProj.regions) := by
                    intro ps hps; induction ps with
                    | nil => simp
                    | cons p ps ihp =>
                      have ihp' := ihp fun τ' R' h => hps τ' R' (.tail _ h)
                      rw [List.map_cons]
                      cases p with
                      | projLoans σ' τ' R' =>
                        have hhd : renameF (.projLoans σ' τ' R') =
                            if (σ' == σ_old) = Bool.true then .projLoans σ_new τ' R' else .projLoans σ' τ' R' := rfl
                        rw [hhd]
                        by_cases hso : σ' = σ_old
                        · subst σ'; simp only [beq_self_eq_true, ↓reduceIte, List.filter_cons,
                            AbsProj.isProjLoans, AbsProj.symId, Bool.true_and, List.flatMap_cons, AbsProj.regions]
                          exact List.Sublist.append (.refl _) ihp'
                        · have hsn : (σ' == σ_new) = Bool.false := beq_false_of_ne fun he => hps τ' R' (he ▸ .head _)
                          simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
                          have hc1 : ((AbsProj.projLoans σ' τ' R').isProjLoans && ((AbsProj.projLoans σ' τ' R').symId == σ_new)) = false := by
                            simp only [AbsProj.isProjLoans, AbsProj.symId, hsn, Bool.true_and]
                          have hc2 : ((AbsProj.projLoans σ' τ' R').isProjLoans && ((AbsProj.projLoans σ' τ' R').symId == σ_old)) = false := by
                            simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hso, Bool.true_and]
                          rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihp'
                      | projBorrows σ' τ' R' =>
                        have hhd : renameF (.projBorrows σ' τ' R') = .projBorrows σ' τ' R' := rfl
                        rw [hhd, List.filter_cons, List.filter_cons]
                        have hc1 : ((AbsProj.projBorrows σ' τ' R').isProjLoans && ((AbsProj.projBorrows σ' τ' R').symId == σ_new)) = false := rfl
                        have hc2 : ((AbsProj.projBorrows σ' τ' R').isProjLoans && ((AbsProj.projBorrows σ' τ' R').symId == σ_old)) = false := rfl
                        rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihp'
                      | pendingProjLoans ℓ' τ' R' =>
                        have hhd : renameF (.pendingProjLoans ℓ' τ' R') = .pendingProjLoans ℓ' τ' R' := rfl
                        rw [hhd, List.filter_cons, List.filter_cons]
                        have hc1 : ((AbsProj.pendingProjLoans ℓ' τ' R').isProjLoans && ((AbsProj.pendingProjLoans ℓ' τ' R').symId == σ_new)) = false := rfl
                        have hc2 : ((AbsProj.pendingProjLoans ℓ' τ' R').isProjLoans && ((AbsProj.pendingProjLoans ℓ' τ' R').symId == σ_old)) = false := rfl
                        rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihp'
                      | pendingProjBorrows ℓ' τ' R' =>
                        have hhd : renameF (.pendingProjBorrows ℓ' τ' R') = .pendingProjBorrows ℓ' τ' R' := rfl
                        rw [hhd, List.filter_cons, List.filter_cons]
                        have hc1 : ((AbsProj.pendingProjBorrows ℓ' τ' R').isProjLoans && ((AbsProj.pendingProjBorrows ℓ' τ' R').symId == σ_new)) = false := rfl
                        have hc2 : ((AbsProj.pendingProjBorrows ℓ' τ' R').isProjLoans && ((AbsProj.pendingProjBorrows ℓ' τ' R').symId == σ_old)) = false := rfl
                        rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihp'
                      | keyPres ℓ' σ' τ' =>
                        have hhd : renameF (.keyPres ℓ' σ' τ') = .keyPres ℓ' σ' τ' := rfl
                        rw [hhd, List.filter_cons, List.filter_cons]
                        have hc1 : ((AbsProj.keyPres ℓ' σ' τ').isProjLoans && ((AbsProj.keyPres ℓ' σ' τ').symId == σ_new)) = false := rfl
                        have hc2 : ((AbsProj.keyPres ℓ' σ' τ').isProjLoans && ((AbsProj.keyPres ℓ' σ' τ').symId == σ_old)) = false := rfl
                        rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihp'
                  exact (hsubA A_anc.projs hnoA).trans (List.sublist_append_left _ _)
                · have hBf := Bool.eq_false_iff.mpr hBe
                  simp only [hBf, Bool.false_eq_true, ↓reduceIte]
                  rw [hne_s B (.head _) (fun he => by simp [he] at hBf), List.nil_append]
                  rw [List.map_cons, List.nodup_cons] at hall_s; rw [List.find?_cons, hBf] at hanc_s
                  exact (ihB hall_s.2 hanc_s fun C hC => hne_s C (.tail _ hC)).trans (List.sublist_append_right _ _)
            exact aux Ω₀.abs hall_orig hanc (fun B hB _ => by
              rw [List.eq_nil_iff_forall_not_mem]; intro r hr; obtain ⟨p, hp, _⟩ := List.mem_flatMap.mp hr
              obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp2
              cases p with | projLoans σ' τ' R' => dsimp [AbsProj.symId] at hp2; exact hσ_new_noLoans B hB τ' R' (hp2.2 ▸ hp1) | _ => simp [AbsProj.isProjLoans] at hp2)
              (hσ_new_noLoans A_anc hmem_anc)
          exact hsub.nodup (hwf.regNodup σ_old)
        · by_cases hs_old : s = σ_old
          · have hsub : ((Ω₀.updateAbsProjs ancId (A_anc.projs.map renameF)).abs.flatMap fun B =>
                (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
                (Ω₀.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
              rw [hs_old]
              simp only [State.updateAbsProjs]
              have aux : ∀ As : List RegionAbs, (∀ B ∈ As, B.absId = ancId → B = A_anc) →
                  ((As.map fun A => if A.absId == ancId then { A with projs := A_anc.projs.map renameF } else A).flatMap
                    fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_old)).flatMap AbsProj.regions).Sublist
                    (As.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ_old)).flatMap AbsProj.regions) := by
                intro As hAs; induction As with
                | nil => simp
                | cons B Bs ihB =>
                  simp only [List.map_cons, List.flatMap_cons]
                  refine List.Sublist.append ?_ (ihB fun C hC => hAs C (.tail _ hC))
                  by_cases hBe : (B.absId == ancId) = Bool.true
                  · rw [hAs B (.head _) (beq_iff_eq.mp hBe)]; simp only [hid_anc, beq_self_eq_true, ↓reduceIte]
                    induction A_anc.projs with
                    | nil => simp
                    | cons q qs ihq =>
                      rw [List.map_cons]
                      cases q with
                      | projLoans σ' τ' R' =>
                        have hhd : renameF (.projLoans σ' τ' R') =
                            if (σ' == σ_old) = Bool.true then .projLoans σ_new τ' R' else .projLoans σ' τ' R' := rfl
                        rw [hhd]
                        by_cases hso : σ' = σ_old
                        · rw [hso]
                          simp only [beq_self_eq_true, ↓reduceIte, List.filter_cons]
                          have hne_no : σ_new ≠ σ_old := fun he => hs_new (hs_old ▸ he.symm)
                          have hc1 : ((AbsProj.projLoans σ_new τ' R').isProjLoans && ((AbsProj.projLoans σ_new τ' R').symId == σ_old)) = false := by
                            simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne_no, Bool.true_and]
                          have hc2 : ((AbsProj.projLoans σ_old τ' R').isProjLoans && ((AbsProj.projLoans σ_old τ' R').symId == σ_old)) = true := by
                            simp only [AbsProj.isProjLoans, AbsProj.symId, beq_self_eq_true, Bool.true_and]
                          rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
                          exact ihq.trans (List.sublist_append_right _ _)
                        · simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
                          have hc : ((AbsProj.projLoans σ' τ' R').isProjLoans && ((AbsProj.projLoans σ' τ' R').symId == σ_old)) = false := by
                            simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hso, Bool.true_and]
                          rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq
                      | projBorrows σ' τ' R' =>
                        have hhd : renameF (.projBorrows σ' τ' R') = .projBorrows σ' τ' R' := rfl
                        rw [hhd, List.filter_cons, List.filter_cons]
                        have hc : ((AbsProj.projBorrows σ' τ' R').isProjLoans && ((AbsProj.projBorrows σ' τ' R').symId == σ_old)) = false := rfl
                        rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq
                      | pendingProjLoans ℓ' τ' R' =>
                        have hhd : renameF (.pendingProjLoans ℓ' τ' R') = .pendingProjLoans ℓ' τ' R' := rfl
                        rw [hhd, List.filter_cons, List.filter_cons]
                        have hc : ((AbsProj.pendingProjLoans ℓ' τ' R').isProjLoans && ((AbsProj.pendingProjLoans ℓ' τ' R').symId == σ_old)) = false := rfl
                        rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq
                      | pendingProjBorrows ℓ' τ' R' =>
                        have hhd : renameF (.pendingProjBorrows ℓ' τ' R') = .pendingProjBorrows ℓ' τ' R' := rfl
                        rw [hhd, List.filter_cons, List.filter_cons]
                        have hc : ((AbsProj.pendingProjBorrows ℓ' τ' R').isProjLoans && ((AbsProj.pendingProjBorrows ℓ' τ' R').symId == σ_old)) = false := rfl
                        rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq
                      | keyPres ℓ' σ' τ' =>
                        have hhd : renameF (.keyPres ℓ' σ' τ') = .keyPres ℓ' σ' τ' := rfl
                        rw [hhd, List.filter_cons, List.filter_cons]
                        have hc : ((AbsProj.keyPres ℓ' σ' τ').isProjLoans && ((AbsProj.keyPres ℓ' σ' τ').symId == σ_old)) = false := rfl
                        rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq
                  · simp [Bool.eq_false_iff.mpr hBe]
              exact aux Ω₀.abs fun B hB hBid => abs_eq_of_nodup_id hwf.allUnique hB hmem_anc (hBid.trans hid_anc.symm)
            exact hsub.nodup (hwf.regNodup s)
          · have heq : ((Ω₀.updateAbsProjs ancId (A_anc.projs.map renameF)).abs.flatMap fun B =>
                (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) =
                (Ω₀.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
              simp only [State.updateAbsProjs, List.flatMap_def]; congr 1; rw [List.map_map]
              refine List.map_congr_left fun B hB => ?_; dsimp [Function.comp_def]
              by_cases hBe : (B.absId == ancId) = Bool.true
              · rw [abs_eq_of_nodup_id hwf.allUnique hB hmem_anc ((beq_iff_eq.mp hBe).trans hid_anc.symm)]
                simp only [hid_anc, beq_self_eq_true, ↓reduceIte]; induction A_anc.projs with
                | nil => rfl
                | cons p tail_p ihp =>
                  rw [List.map_cons]
                  cases p with
                  | projLoans σ' τ' R' =>
                    have hhd : renameF (.projLoans σ' τ' R') =
                        if (σ' == σ_old) = Bool.true then .projLoans σ_new τ' R' else .projLoans σ' τ' R' := rfl
                    rw [hhd]
                    by_cases hso : σ' = σ_old
                    · rw [hso]
                      simp only [beq_self_eq_true, ↓reduceIte, List.filter_cons]
                      have hc1 : ((AbsProj.projLoans σ_new τ' R').isProjLoans && ((AbsProj.projLoans σ_new τ' R').symId == s)) = false := by
                        simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne (Ne.symm hs_new), Bool.true_and]
                      have hc2 : ((AbsProj.projLoans σ_old τ' R').isProjLoans && ((AbsProj.projLoans σ_old τ' R').symId == s)) = false := by
                        simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne (Ne.symm hs_old), Bool.true_and]
                      rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihp
                    · simp only [beq_false_of_ne hso, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
                      split
                      · simp only [List.map_cons, List.flatten_cons]; exact congrArg (_ ++ ·) ihp
                      · exact ihp
                  | projBorrows σ' τ' R' =>
                    have hhd : renameF (.projBorrows σ' τ' R') = .projBorrows σ' τ' R' := rfl
                    rw [hhd, List.filter_cons, List.filter_cons]
                    have hc : ((AbsProj.projBorrows σ' τ' R').isProjLoans && ((AbsProj.projBorrows σ' τ' R').symId == s)) = false := rfl
                    rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihp
                  | pendingProjLoans ℓ' τ' R' =>
                    have hhd : renameF (.pendingProjLoans ℓ' τ' R') = .pendingProjLoans ℓ' τ' R' := rfl
                    rw [hhd, List.filter_cons, List.filter_cons]
                    have hc : ((AbsProj.pendingProjLoans ℓ' τ' R').isProjLoans && ((AbsProj.pendingProjLoans ℓ' τ' R').symId == s)) = false := rfl
                    rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihp
                  | pendingProjBorrows ℓ' τ' R' =>
                    have hhd : renameF (.pendingProjBorrows ℓ' τ' R') = .pendingProjBorrows ℓ' τ' R' := rfl
                    rw [hhd, List.filter_cons, List.filter_cons]
                    have hc : ((AbsProj.pendingProjBorrows ℓ' τ' R').isProjLoans && ((AbsProj.pendingProjBorrows ℓ' τ' R').symId == s)) = false := rfl
                    rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihp
                  | keyPres ℓ' σ' τ' =>
                    have hhd : renameF (.keyPres ℓ' σ' τ') = .keyPres ℓ' σ' τ' := rfl
                    rw [hhd, List.filter_cons, List.filter_cons]
                    have hc : ((AbsProj.keyPres ℓ' σ' τ').isProjLoans && ((AbsProj.keyPres ℓ' σ' τ').symId == s)) = false := rfl
                    rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihp
              · simp [Bool.eq_false_iff.mpr hBe]
            rw [heq]; exact hwf.regNodup s)
    exact ih hkp_nodup hkp_no_chain hkp_symTy hno_kp_mid hstep1
  | @projBorrows Ω₀ _ σ τ_c τ' R_c R' ps_tail _ ancId A_anc pre suf _ _ hanc _ hprojs _ _ _ _ _ _ hrest ih
  | @projBorrowsEmpty Ω₀ _ σ τ_c τ' R_c R' ps_tail _ ancId A_anc pre suf _ hanc _ hprojs _ _ _ _ _ _ hrest ih =>
    have hmem_anc := List.mem_of_find?_eq_some hanc
    have hid_anc : A_anc.absId = ancId := eq_of_beq (List.find?_some (p := fun A : RegionAbs => A.absId == ancId) hanc)
    have hsub_anc : (pre ++ suf).Sublist A_anc.projs := by
      rw [hprojs, List.append_assoc, List.singleton_append]; exact List.Sublist.append (.refl _) (List.sublist_cons_self _ _)
    have hin1 : ({ A_anc with projs := pre ++ suf } : RegionAbs).inSlotData.Nodup := by
      have hnd := hwf.inNodup A_anc hmem_anc
      simp only [RegionAbs.inSlotData, RegionAbs.projLoansData, List.nodup_append] at hnd ⊢
      exact ⟨hnd.1, (List.Sublist.filterMap _ hsub_anc).nodup hnd.2.1, fun a ha b hb =>
        hnd.2.2 a ha b ((List.Sublist.filterMap _ hsub_anc).mem hb)⟩
    have hout1 : ({ A_anc with projs := pre ++ suf } : RegionAbs).outSlotData.Nodup := by
      have hnd := hwf.outNodup A_anc hmem_anc
      simp only [RegionAbs.outSlotData, RegionAbs.projBorrowsData] at hnd ⊢
      exact (List.Sublist.append (.refl _) (List.Sublist.filterMap _ hsub_anc)).nodup hnd
    have hkp_iff : ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ pre ++ suf ↔ AbsProj.keyPres ℓ s t ∈ A_anc.projs := fun ℓ s t =>
      ⟨fun h => hsub_anc.mem h, fun h => by rw [hprojs] at h; simp only [List.mem_append, List.mem_singleton] at h; rcases h with (h1 | hmid) | h2; exact List.mem_append_left _ h1; cases hmid; exact List.mem_append_right _ h2⟩
    have hpb_iff : ∀ s t R, AbsProj.projBorrows s t R ∈ pre ++ suf ↔ AbsProj.projBorrows s t R ∈ A_anc.projs := fun s t R =>
      ⟨fun h => hsub_anc.mem h, fun h => by rw [hprojs] at h; simp only [List.mem_append, List.mem_singleton] at h; rcases h with (h1 | hmid) | h2; exact List.mem_append_left _ h1; cases hmid; exact List.mem_append_right _ h2⟩
    have hstep1 := bridgeProjsStepWF_of_updateAbsProjs (symTy := symTy) (ps_tail := ps_tail)
      hwf.allUnique hanc hwf.absMeta hin1 hout1
      hwf.inNodup hwf.outNodup hkp_iff hpb_iff
      (fun B hB ℓ s t hkpB => by
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        have hBo : ∃ B_old ∈ Ω₀.abs, AbsProj.keyPres ℓ s t ∈ B_old.projs := by
          by_cases hBe : (B₀.absId == ancId) = Bool.true
          · have hBA := abs_eq_of_nodup_id hwf.allUnique hB₀ hmem_anc ((beq_iff_eq.mp hBe).trans hid_anc.symm)
            subst B₀; simp only [hBe, ↓reduceIte] at hkpB; exact ⟨A_anc, hB₀, hsub_anc.mem hkpB⟩
          · simp only [Bool.eq_false_iff.mpr hBe, Bool.false_eq_true, ↓reduceIte] at hkpB; exact ⟨B₀, hB₀, hkpB⟩
        obtain ⟨B_old, hB_old, hkp_old⟩ := hBo
        have hmore₀ := hwf.kpHasMore B_old hB_old ℓ s t hkp_old
        rw [List.countP_cons] at hmore₀
        have hpb_eq : ((Ω₀.updateAbsProjs ancId (pre ++ suf)).abs.map fun C =>
            C.projs.countP fun p => p.isProjBorrows && (p.symId == s)) =
            (Ω₀.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == s)) := by
          simp only [State.updateAbsProjs, List.map_map, Function.comp_def]
          refine List.map_congr_left fun C hC => ?_
          by_cases hCe : (C.absId == ancId) = Bool.true
          · rw [abs_eq_of_nodup_id hwf.allUnique hC hmem_anc ((beq_iff_eq.mp hCe).trans hid_anc.symm)]
            simp [hid_anc, hprojs, List.countP_append, AbsProj.isProjBorrows]
          · simp [Bool.eq_false_iff.mpr hCe]
        have hpl_step : ∀ As : List RegionAbs, (As.map RegionAbs.absId).Nodup →
            As.find? (fun A => A.absId == ancId) = some A_anc →
            (As.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum =
            ((As.map fun B => if (B.absId == ancId) = Bool.true then { B with projs := pre ++ suf } else B).map
              fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum + (if (σ == s) = true then 1 else 0) := by
          intro As hall_s hanc_s; induction As with
          | nil => cases hanc_s
          | cons C Cs ihC =>
            simp only [List.map_cons, List.sum_cons]
            by_cases hCe : (C.absId == ancId) = Bool.true
            · have hCA : C = A_anc := by rw [List.find?_cons, hCe] at hanc_s; exact Option.some.inj hanc_s
              subst C; simp only [hCe, ↓reduceIte]
              have hmap_id : (Cs.map fun B => if (B.absId == ancId) = Bool.true then { B with projs := pre ++ suf } else B) = Cs := by
                refine Eq.trans ?_ (List.map_id Cs)
                refine List.map_congr_left fun D hD => ?_
                have hne : (D.absId == ancId) = Bool.false := beq_false_of_ne fun he => by
                  rw [List.map_cons, List.nodup_cons] at hall_s
                  exact hall_s.1 (by rw [beq_iff_eq.mp hCe, ← he]; exact List.mem_map_of_mem hD)
                simp [hne]
              rw [hmap_id, hprojs, List.append_assoc, List.singleton_append,
                List.countP_append, List.countP_append, List.countP_cons]
              simp only [AbsProj.isProjLoans, AbsProj.symId, Bool.true_and]
              split <;> omega
            · have hCf := Bool.eq_false_iff.mpr hCe
              simp only [hCf, Bool.false_eq_true, ↓reduceIte]
              rw [List.map_cons, List.nodup_cons] at hall_s; rw [List.find?_cons, hCf] at hanc_s
              have := ihC hall_s.2 hanc_s; omega
        have hstep := hpl_step Ω₀.abs hwf.allUnique hanc
        have hstep_sum : (Ω₀.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum =
            ((Ω₀.updateAbsProjs ancId (pre ++ suf)).abs.map fun C =>
              C.projs.countP fun p => p.isProjLoans && (p.symId == s)).sum + (if (σ == s) = true then 1 else 0) :=
          hstep
        have hpb_sum := congrArg List.sum hpb_eq
        have hpb_hd : ((AbsProj.projBorrows σ τ_c R_c).isProjBorrows &&
            ((AbsProj.projBorrows σ τ_c R_c).symId == s)) = (σ == s) := rfl
        rw [hpb_hd] at hmore₀; rw [hstep_sum] at hmore₀; rw [hpb_sum]; omega)
      (fun p hp => by
        have mono : ∀ s, (∀ B ∈ Ω₀.abs, ∀ τ'' R'', AbsProj.projLoans s τ'' R'' ∉ B.projs) →
            ∀ B ∈ (Ω₀.updateAbsProjs ancId (pre ++ suf)).abs, ∀ τ'' R'', AbsProj.projLoans s τ'' R'' ∉ B.projs := by
          intro s hs B hB τ'' R'' hpl; obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          by_cases hBe : (B₀.absId == ancId) = Bool.true
          · have hBA := abs_eq_of_nodup_id hwf.allUnique hB₀ hmem_anc ((beq_iff_eq.mp hBe).trans hid_anc.symm)
            subst B₀; simp only [hBe, ↓reduceIte] at hpl; exact hs A_anc hmem_anc τ'' R'' (hsub_anc.mem hpl)
          · simp only [Bool.eq_false_iff.mpr hBe, Bool.false_eq_true, ↓reduceIte] at hpl
            exact hs B₀ hB₀ τ'' R'' hpl
        exact (hwf.kpState p hp).imp (mono p.2) (mono p.1))
      (fun B hB s τ'' R'' hpl t hst => by
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBe : (B₀.absId == ancId) = Bool.true
        · have hBA := abs_eq_of_nodup_id hwf.allUnique hB₀ hmem_anc ((beq_iff_eq.mp hBe).trans hid_anc.symm)
          subst B₀; simp only [hBe, ↓reduceIte] at hpl
          exact hwf.loansMatch A_anc hmem_anc s τ'' R'' (hsub_anc.mem hpl) t hst
        · simp only [Bool.eq_false_iff.mpr hBe, Bool.false_eq_true, ↓reduceIte] at hpl
          exact hwf.loansMatch B₀ hB₀ s τ'' R'' hpl t hst)
      (fun s => by
        have hsub : ((Ω₀.updateAbsProjs ancId (pre ++ suf)).abs.flatMap fun B =>
            (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
            (Ω₀.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
          simp only [State.updateAbsProjs]
          have aux : ∀ As : List RegionAbs, (∀ B ∈ As, B.absId = ancId → B = A_anc) →
              ((As.map fun B => if (B.absId == ancId) = Bool.true then { B with projs := pre ++ suf } else B).flatMap
                fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
                (As.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) := by
            intro As hAs; induction As with
            | nil => simp
            | cons B Bs ihB =>
              simp only [List.map_cons, List.flatMap_cons]
              refine List.Sublist.append ?_ (ihB fun C hC => hAs C (.tail _ hC))
              by_cases hBe : (B.absId == ancId) = Bool.true
              · rw [hAs B (.head _) (beq_iff_eq.mp hBe)]; simp only [hid_anc, beq_self_eq_true, ↓reduceIte]
                exact sublist_flatMap_right' _ (List.Sublist.filter _ hsub_anc)
              · simp [Bool.eq_false_iff.mpr hBe]
          exact aux Ω₀.abs fun B hB hBid => abs_eq_of_nodup_id hwf.allUnique hB hmem_anc (hBid.trans hid_anc.symm)
        exact hsub.nodup (hwf.regNodup s))
    exact ih hkp_nodup hkp_no_chain hkp_symTy hno_kp_mid hstep1

private theorem releaseAbsValsNested_preserves_inSlotNodup {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    (hin : ∀ B ∈ Ω₀.abs, B.inSlotData.Nodup)
    (hpin : ∀ B ∈ Ω₀.abs, B.pendingProjLoansData.Nodup) :
    ∀ B ∈ Ω'.abs, B.inSlotData.Nodup := by
  induction hrel with
  | nil => exact hin
  | plain hpl hrest ih | sharedBorrow hfresh hrest ih
  | mutBorrow hfresh hfs hrest hsize hty hv' hnoKp _ ih
  | mutBorrowKeyPres hkp hfresh hfs hrest hnotIn _hnoPend ih =>
    exact ih hin hpin
  | mutBorrowPending hbor hflat hfresh hfs hrest _hnotIn _hnoRef ih =>
    rename_i Ω_s _ ℓ₀_s u₀_s σ_new_s τ_in_s _ _ _ _ _
    refine ih (fun B' hB' => ?_) (fun B' hB' => ?_)
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      refine resolvePendingLoan_inSlotData_nodup' (fun p hp => ?_) (hin B hB) (hpin B hB)
      cases hc : p.containsSym σ_new_s
      · rfl
      · exfalso; apply hfs; refine .inr ⟨B, hB, ?_⟩
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨p, hp, hc⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      exact (resolvePendingLoan_filterMap_pendingProjLoans' ℓ₀_s σ_new_s B.projs).nodup (hpin B hB)

private theorem releaseAbsValsNested_preserves_outSlotNodup {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    (hout : ∀ B ∈ Ω₀.abs, B.outSlotData.Nodup) :
    ∀ B ∈ Ω'.abs, B.outSlotData.Nodup := by
  induction hrel with
  | nil => exact hout
  | plain hpl hrest ih | sharedBorrow hfresh hrest ih
  | mutBorrow hfresh hfs hrest hsize hty hv' hnoKp _ ih
  | mutBorrowKeyPres hkp hfresh hfs hrest hnotIn _hnoPend ih =>
    exact ih hout
  | mutBorrowPending hbor hflat hfresh hfs hrest _hnotIn _hnoRef ih =>
    rename_i Ω_s _ ℓ₀_s u₀_s σ_new_s τ_in_s _ _ _ _ _
    refine ih fun B' hB' => ?_
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    have hnd := hout B hB
    simpa [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
      resolvePendingLoan_filterMap_projBorrows' ℓ₀_s σ_new_s B.projs] using hnd

private theorem releaseAbsValsNested_projLoanRegions_sublist {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs) (s : SymId) :
    (s ∉ nestedPairs.map (fun q => q.2.2.1) →
      (Ω'.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) =
      (Ω₀.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions)) ∧
    (∀ u ℓ t, (u, ℓ, s, t) ∈ nestedPairs →
      ((Ω'.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
        (Ω₀.abs.flatMap fun B => (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions)) ∨
      ¬ Ω₀.FreshSym s) := by
  induction hrel with
  | nil => exact ⟨fun _ => rfl, fun _ _ _ h => nomatch h⟩
  | plain hpl hrest ih => exact ih
  | sharedBorrow hfresh hrest ih =>
    exact ⟨ih.1, fun u ℓ t hm => (ih.2 u ℓ t hm).imp id fun hnf =>
      False.elim (hnf ((releaseAbsValsNested_keyPres_props hrest).2.2.1 (u, ℓ, s, t) hm).2.2.2)⟩
  | mutBorrow hfresh hfs hrest hsize hty hv' hnoKp _ ih =>
    exact ⟨ih.1, fun u ℓ t hm => (ih.2 u ℓ t hm).imp id fun hnf =>
      False.elim (hnf ((releaseAbsValsNested_keyPres_props hrest).2.2.1 (u, ℓ, s, t) hm).2.2.2)⟩
  | mutBorrowKeyPres hkp hfresh hfs hrest hnotIn _hnoPend ih =>
    exact ⟨ih.1, fun u ℓ t hm => (ih.2 u ℓ t hm).imp id fun hnf =>
      False.elim (hnf ((releaseAbsValsNested_keyPres_props hrest).2.2.1 (u, ℓ, s, t) hm).2.2.2)⟩
  | mutBorrowPending hbor hflat hfresh hfs hrest _hnotIn _hnoRef ih =>
    rename_i Ω_s _ ℓ₀_s u₀_s σ_new_s τ_in_s _ _ nestedPairs_s _ _
    have hpend_sub : ∀ (ℓ : Loan) (ps : List AbsProj),
        ((ps.map (AbsProj.resolvePendingLoan ℓ₀_s σ_new_s)).filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).Sublist
          (ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ) := fun ℓ ps => by
      induction ps with
      | nil => simp
      | cons q qs ihq =>
        cases q with
        | pendingProjLoans ℓq _ _ =>
          simp only [List.map_cons, AbsProj.resolvePendingLoan]
          by_cases hq : (ℓq == ℓ₀_s) = Bool.true
          · simp only [hq, ↓reduceIte, List.filter_cons, AbsProj.isPendingProjLoans, Bool.false_and, Bool.false_eq_true]
            split
            · exact ihq.trans (List.sublist_cons_self _ _)
            · exact ihq
          · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
            split; exact .cons_cons _ ihq; exact ihq
        | _ =>
          simp only [List.map_cons, AbsProj.resolvePendingLoan, List.filter_cons]
          split; exact .cons_cons _ ihq; exact ihq
    have hpend_state_sub : ∀ (ℓ : Loan),
        ((Ω_s.resolvePendingLoanProjs ℓ₀_s σ_new_s).abs.flatMap fun B =>
          (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions).Sublist
        (Ω_s.abs.flatMap fun B => (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) := fun ℓ => by
      simp only [State.resolvePendingLoanProjs, List.flatMap_map]
      induction Ω_s.abs with
      | nil => simp
      | cons B Bs ihB =>
        simp only [List.flatMap_cons]
        exact List.Sublist.append (sublist_flatMap_right' AbsProj.regions (hpend_sub ℓ B.projs)) ihB
    refine ⟨fun hnot => ?_, fun u ℓ t hm => ?_⟩
    · have hne : σ_new_s ≠ s := fun he => hnot (he ▸ .head _)
      rw [ih.1 (fun hm => hnot (.tail _ hm))]
      simp only [State.resolvePendingLoanProjs, State.set]
      induction Ω_s.abs with
      | nil => rfl
      | cons B Bs ihB =>
        simp only [List.map_cons, List.flatMap_cons]
        rw [ihB]; congr 1
        clear ih ihB; induction B.projs with
        | nil => rfl
        | cons q tail_q ihq =>
          rw [List.map_cons]
          cases q with
          | pendingProjLoans ℓq τq Rq =>
            have hhd : AbsProj.resolvePendingLoan ℓ₀_s σ_new_s (.pendingProjLoans ℓq τq Rq) =
                if (ℓq == ℓ₀_s) = Bool.true then .projLoans σ_new_s τq Rq else .pendingProjLoans ℓq τq Rq := rfl
            rw [hhd]
            by_cases hq : (ℓq == ℓ₀_s) = Bool.true
            · simp only [hq, ↓reduceIte, List.filter_cons]
              have hc1 : ((AbsProj.projLoans σ_new_s τq Rq).isProjLoans && ((AbsProj.projLoans σ_new_s τq Rq).symId == s)) = false := by
                simp only [AbsProj.isProjLoans, AbsProj.symId, beq_false_of_ne hne, Bool.true_and]
              have hc2 : ((AbsProj.pendingProjLoans ℓq τq Rq).isProjLoans && ((AbsProj.pendingProjLoans ℓq τq Rq).symId == s)) = false := rfl
              rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq
            · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
              have hc2 : ((AbsProj.pendingProjLoans ℓq τq Rq).isProjLoans && ((AbsProj.pendingProjLoans ℓq τq Rq).symId == s)) = false := rfl
              rw [hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq
          | projLoans σq τq Rq =>
            have hhd : AbsProj.resolvePendingLoan ℓ₀_s σ_new_s (.projLoans σq τq Rq) = .projLoans σq τq Rq := rfl
            rw [hhd, List.filter_cons, List.filter_cons]
            split
            · simp only [List.flatMap_cons]; exact congrArg (_ ++ ·) ihq
            · exact ihq
          | projBorrows σq τq Rq =>
            have hhd : AbsProj.resolvePendingLoan ℓ₀_s σ_new_s (.projBorrows σq τq Rq) = .projBorrows σq τq Rq := rfl
            rw [hhd, List.filter_cons, List.filter_cons]
            have hc : ((AbsProj.projBorrows σq τq Rq).isProjLoans && ((AbsProj.projBorrows σq τq Rq).symId == s)) = false := rfl
            rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq
          | keyPres ℓq σq τq =>
            have hhd : AbsProj.resolvePendingLoan ℓ₀_s σ_new_s (.keyPres ℓq σq τq) = .keyPres ℓq σq τq := rfl
            rw [hhd, List.filter_cons, List.filter_cons]
            have hc : ((AbsProj.keyPres ℓq σq τq).isProjLoans && ((AbsProj.keyPres ℓq σq τq).symId == s)) = false := rfl
            rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq
          | pendingProjBorrows ℓq τq Rq =>
            have hhd : AbsProj.resolvePendingLoan ℓ₀_s σ_new_s (.pendingProjBorrows ℓq τq Rq) = .pendingProjBorrows ℓq τq Rq := rfl
            rw [hhd, List.filter_cons, List.filter_cons]
            have hc : ((AbsProj.pendingProjBorrows ℓq τq Rq).isProjLoans && ((AbsProj.pendingProjBorrows ℓq τq Rq).symId == s)) = false := rfl
            rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq
    · rcases List.mem_cons.mp hm with he | hm'
      · cases he
        have hnot_rest : s ∉ nestedPairs_s.map (fun q => q.2.2.1) := fun hm_r => by
          obtain ⟨q, hq, hqs⟩ := List.mem_map.mp hm_r
          have hfs_r := ((releaseAbsValsNested_keyPres_props hrest).2.2.1 q hq).2.2.2
          rw [hqs] at hfs_r
          exact hfs_r (.inl ⟨.unnamed u₀_s, .borrowMut ℓ₀_s (.symB s τ_in_s),
            by change (Ω_s.set (.unnamed u₀_s) _).get? (.unnamed u₀_s) = some _; rw [State.set_self],
            by simp [Val.containsSym]⟩)
        rw [ih.1 hnot_rest]; refine .inl ?_
        simp only [State.resolvePendingLoanProjs, State.set, List.flatMap_map]
        have hsubB : ∀ B ∈ Ω_s.abs,
            (((B.projs.map (AbsProj.resolvePendingLoan ℓ₀_s s)).filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) =
            ((B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ₀_s).flatMap AbsProj.regions) := by
          intro B hB
          have hnoS : ∀ p ∈ B.projs, p.containsSym s = Bool.false := fun p hp => by
            cases hc : p.containsSym s; rfl; exfalso; apply hfs
            refine .inr ⟨B, hB, ?_⟩
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨p, hp, hc⟩
          have auxB : ∀ ps : List AbsProj, (∀ p ∈ ps, p.containsSym s = Bool.false) →
              (((ps.map (AbsProj.resolvePendingLoan ℓ₀_s s)).filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) =
              ((ps.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ₀_s).flatMap AbsProj.regions) := by
            intro ps hno; induction ps with
            | nil => rfl
            | cons q qs ihq =>
              have ihq' := ihq fun r hr => hno r (.tail _ hr)
              rw [List.map_cons]
              cases q with
              | pendingProjLoans ℓq τq Rq =>
                have hhd : AbsProj.resolvePendingLoan ℓ₀_s s (.pendingProjLoans ℓq τq Rq) =
                    if (ℓq == ℓ₀_s) = Bool.true then .projLoans s τq Rq else .pendingProjLoans ℓq τq Rq := rfl
                rw [hhd]
                by_cases hq : ℓq = ℓ₀_s
                · rw [hq]; simp only [beq_self_eq_true, ↓reduceIte, List.filter_cons]
                  have hc1 : ((AbsProj.projLoans s τq Rq).isProjLoans && ((AbsProj.projLoans s τq Rq).symId == s)) = true := by
                    simp only [AbsProj.isProjLoans, AbsProj.symId, beq_self_eq_true, Bool.true_and]
                  have hc2 : ((AbsProj.pendingProjLoans ℓ₀_s τq Rq).isPendingProjLoans &&
                      (AbsProj.pendingProjLoans ℓ₀_s τq Rq).containsLoan ℓ₀_s) = true := by
                    simp only [AbsProj.isPendingProjLoans, AbsProj.containsLoan, beq_self_eq_true, Bool.true_and]
                  rw [hc1, hc2]; simp only [↓reduceIte, List.flatMap_cons]
                  exact congrArg (_ ++ ·) ihq'
                · simp only [beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
                  have hc1 : ((AbsProj.pendingProjLoans ℓq τq Rq).isProjLoans && ((AbsProj.pendingProjLoans ℓq τq Rq).symId == s)) = false := rfl
                  have hc2 : ((AbsProj.pendingProjLoans ℓq τq Rq).isPendingProjLoans &&
                      (AbsProj.pendingProjLoans ℓq τq Rq).containsLoan ℓ₀_s) = false := by
                    simp only [AbsProj.isPendingProjLoans, AbsProj.containsLoan, beq_false_of_ne (Ne.symm hq), Bool.true_and]
                  rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq'
              | projLoans σ' τ' R' =>
                have hhd : AbsProj.resolvePendingLoan ℓ₀_s s (.projLoans σ' τ' R') = .projLoans σ' τ' R' := rfl
                have hne : (σ' == s) = Bool.false := beq_false_of_ne fun he => by
                  have := hno (.projLoans σ' τ' R') (.head _); simp [AbsProj.containsSym, he] at this
                rw [hhd, List.filter_cons, List.filter_cons]
                have hc1 : ((AbsProj.projLoans σ' τ' R').isProjLoans && ((AbsProj.projLoans σ' τ' R').symId == s)) = false := by
                  simp only [AbsProj.isProjLoans, AbsProj.symId, hne, Bool.true_and]
                have hc2 : ((AbsProj.projLoans σ' τ' R').isPendingProjLoans && (AbsProj.projLoans σ' τ' R').containsLoan ℓ₀_s) = false := rfl
                rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq'
              | projBorrows σ' τ' R' =>
                have hhd : AbsProj.resolvePendingLoan ℓ₀_s s (.projBorrows σ' τ' R') = .projBorrows σ' τ' R' := rfl
                rw [hhd, List.filter_cons, List.filter_cons]
                have hc1 : ((AbsProj.projBorrows σ' τ' R').isProjLoans && ((AbsProj.projBorrows σ' τ' R').symId == s)) = false := rfl
                have hc2 : ((AbsProj.projBorrows σ' τ' R').isPendingProjLoans && (AbsProj.projBorrows σ' τ' R').containsLoan ℓ₀_s) = false := rfl
                rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq'
              | keyPres ℓ' σ' τ' =>
                have hhd : AbsProj.resolvePendingLoan ℓ₀_s s (.keyPres ℓ' σ' τ') = .keyPres ℓ' σ' τ' := rfl
                rw [hhd, List.filter_cons, List.filter_cons]
                have hc1 : ((AbsProj.keyPres ℓ' σ' τ').isProjLoans && ((AbsProj.keyPres ℓ' σ' τ').symId == s)) = false := rfl
                have hc2 : ((AbsProj.keyPres ℓ' σ' τ').isPendingProjLoans && (AbsProj.keyPres ℓ' σ' τ').containsLoan ℓ₀_s) = false := rfl
                rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq'
              | pendingProjBorrows ℓ' τ' R' =>
                have hhd : AbsProj.resolvePendingLoan ℓ₀_s s (.pendingProjBorrows ℓ' τ' R') = .pendingProjBorrows ℓ' τ' R' := rfl
                rw [hhd, List.filter_cons, List.filter_cons]
                have hc1 : ((AbsProj.pendingProjBorrows ℓ' τ' R').isProjLoans && ((AbsProj.pendingProjBorrows ℓ' τ' R').symId == s)) = false := rfl
                have hc2 : ((AbsProj.pendingProjBorrows ℓ' τ' R').isPendingProjLoans && (AbsProj.pendingProjBorrows ℓ' τ' R').containsLoan ℓ₀_s) = false := rfl
                rw [hc1, hc2]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq'
          exact auxB B.projs hnoS
        have heq : (Ω_s.abs.flatMap fun B =>
            ((B.projs.map (AbsProj.resolvePendingLoan ℓ₀_s s)).filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) =
            (Ω_s.abs.flatMap fun B => (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ₀_s).flatMap AbsProj.regions) := by
          rw [List.flatMap_def, List.flatMap_def]
          exact congrArg List.flatten (List.map_congr_left hsubB)
        rw [heq]; exact .refl _
      · rcases ih.2 u ℓ t hm' with hsub | hnf
        · exact .inl (hsub.trans (hpend_state_sub ℓ))
        · exfalso; exact hnf ((releaseAbsValsNested_keyPres_props hrest).2.2.1 (u, ℓ, s, t) hm').2.2.2

/-- Pure `StateProjWF` preservation for `ReorgCoreI.endAbstractionNested`.
    Explicitly tracks the 3 Batch 2 preconditions not yet in `NestedReorgBaseWF` / `PendingProjWF`:
    1. `hpendIn_nd`: `∀ B ∈ Ω.abs, B.pendingProjLoansData.Nodup`,
    2. `hnestedNoRefInRef`: `∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs → tyNoRefInRef τ = Bool.true`,
    3. `hpendRegionsNodup`: `∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs → (Ω.abs.flatMap ...).Nodup`. -/
theorem endAbstractionNested_preserves_stateProjWF
    {Ω Ω_mid Ω_p : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    {links : List ProjReleaseLink}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (huniqBor : Ω.UniqueBorrowMut) (hpend : Ω.PendingProjWF)
    (hA : Ω.findAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs kpPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs kpPairs Ω_p links)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hslot : Ω.PendingProjSlotWF)
    (hnestedNoRefInRef : ∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs → tyNoRefInRef τ = Bool.true) :
    StateProjWF (Ω_p.removeWaitsOnAll A.absId) := by
  have hmem_A := List.mem_of_find?_eq_some hA
  have hrem_mem : ∀ {B : RegionAbs}, B ∈ (Ω.removeAbs A.absId).abs ↔ B ∈ Ω.abs ∧ B.absId ≠ A.absId := fun {B} => by
    simp [State.removeAbs, List.mem_filter]
  have hA_noLoans : ∀ p ∈ A.projs, p.isProjLoans = Bool.false := fun p hp => by
    have h := hnoLoans
    simp only [RegionAbs.hasNoActiveLoans, RegionAbs.hasNoLoans, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    have := h.2 p hp; cases p <;> simp_all [AbsProj.isActiveProj, AbsProj.isProjLoans]
  obtain ⟨hkp_props, hkp_nodup, hnp_props, hnp_nodup, hkp_np_disj⟩ := releaseAbsValsNested_keyPres_props hrel
  have hkp_in_rem : ∀ p ∈ kpPairs, ∃ B ∈ (Ω.removeAbs A.absId).abs,
      (B.projs.any fun q => q.isProjLoans && (q.symId == p.1)) = Bool.true := fun ⟨σ_old, σ_new⟩ hkp => by
    obtain ⟨ℓ, u, τ, hmem_kp, _, _⟩ := hkp_props _ hkp
    have hmore := hproj.keyPresHasMoreProjLoans A hmem_A ℓ σ_old τ hmem_kp
    have hpos : 0 < (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old)).sum := by omega
    have hex : ∃ B ∈ Ω.abs, 0 < B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old) :=
      Classical.byContradiction fun hf => by
        have hz : (Ω.abs.map fun B => B.projs.countP fun p => p.isProjLoans && (p.symId == σ_old)).sum = 0 :=
          list_sum_zero_of_all fun n hn => by
            obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hn
            exact Nat.eq_zero_of_not_pos fun hc => hf ⟨B, hB, hc⟩
        omega
    obtain ⟨B, hB, hc⟩ := hex
    have hBne : B.absId ≠ A.absId := fun he => by
      have hBA := abs_eq_of_nodup_id hall hB hmem_A he; subst B
      have hz : A.projs.countP (fun p => p.isProjLoans && (p.symId == σ_old)) = 0 := by
        rw [List.countP_eq_zero]; intro p hp; simp [hA_noLoans p hp]
      omega
    refine ⟨B, hrem_mem.mpr ⟨hB, hBne⟩, List.any_eq_true.mpr (Classical.byContradiction fun hf => ?_)⟩
    have hz : B.projs.countP (fun p => p.isProjLoans && (p.symId == σ_old)) = 0 := by
      rw [List.countP_eq_zero]; intro p hp hpt; exact hf ⟨p, hp, hpt⟩
    omega
  have hkp_no_chain : ∀ p₁ ∈ kpPairs, ∀ p₂ ∈ kpPairs, p₁.2 ≠ p₂.1 := fun p₁ hp₁ p₂ hp₂ heq => by
    obtain ⟨B, hB, hany⟩ := hkp_in_rem p₂ hp₂
    obtain ⟨_, _, _, _, _, hfs₁⟩ := hkp_props p₁ hp₁
    apply hfs₁; refine .inr ⟨B, hB, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
    obtain ⟨q, hq, hqm⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hqm
    refine .inr ⟨q, hq, ?_⟩
    cases q <;> simp_all [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym]
  let symTy : SymId → Ty → Prop := fun s t =>
    (∃ σ_old ℓ, (σ_old, s) ∈ kpPairs ∧ AbsProj.keyPres ℓ σ_old t ∈ A.projs) ∨
    (∃ u ℓ, (u, ℓ, s, t) ∈ nestedPairs) ∨
    (s ∉ kpPairs.map Prod.snd ∧ s ∉ nestedPairs.map (fun q => q.2.2.1) ∧ StateSymBType Ω s t)
  have hkp_symTy : ∀ σ_old σ_new t, (σ_old, σ_new) ∈ kpPairs → symTy σ_new t → symTy σ_old t := by
    intro σ_old σ_new t hkp hst
    rcases hst with ⟨σ_old', ℓ', hkp', hmem'⟩ | ⟨u, ℓ, hm⟩ | ⟨hnot, _, _⟩
    · have hs_eq : σ_old' = σ_old := by
        have hdup : ∀ ks : List (SymId × SymId), (ks.map Prod.snd).Nodup →
            ∀ a b, (a, σ_new) ∈ ks → (b, σ_new) ∈ ks → a = b := fun ks hnd => by
          induction ks with
          | nil => intro _ _ ha; cases ha
          | cons x xs ihk =>
            rw [List.map_cons, List.nodup_cons] at hnd; intro a b ha hb
            rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
            · exact (Prod.mk.inj (ha'.trans hb'.symm)).1
            · exfalso; rw [← ha'] at hnd; exact hnd.1 (List.mem_map.mpr ⟨(b, σ_new), hb', rfl⟩)
            · exfalso; rw [← hb'] at hnd; exact hnd.1 (List.mem_map.mpr ⟨(a, σ_new), ha', rfl⟩)
            · exact ihk hnd.2 a b ha' hb'
        exact hdup kpPairs hkp_nodup σ_old' σ_old hkp' hkp
      subst σ_old'
      refine .inr (.inr ⟨fun hm => ?_, fun hm => ?_, .inr ⟨A, hmem_A, ℓ', hmem'⟩⟩)
      · obtain ⟨p₁, hp₁, hp₁eq⟩ := List.mem_map.mp hm; exact hkp_no_chain p₁ hp₁ (σ_old, σ_new) hkp hp₁eq
      · obtain ⟨p₁, hp₁, hp₁eq⟩ := List.mem_map.mp hm
        obtain ⟨B, hB, hany⟩ := hkp_in_rem (σ_old, σ_new) hkp
        apply (hnp_props p₁ hp₁).2.2.2; refine .inr ⟨B, hB, ?_⟩
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        obtain ⟨q, hq, hqm⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hqm
        exact .inr ⟨q, hq, by cases q <;> simp_all [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym]⟩
    · exfalso; exact hkp_np_disj σ_new (List.mem_map.mpr ⟨(σ_old, σ_new), hkp, rfl⟩)
        (List.mem_map.mpr ⟨(u, ℓ, σ_new, t), hm, rfl⟩)
    · exact False.elim (hnot (List.mem_map.mpr ⟨(σ_old, σ_new), hkp, rfl⟩))
  have hno_kp_mid : ∀ B₀ ∈ Ω_mid.abs, ∀ ℓ s t, AbsProj.keyPres ℓ s t ∈ B₀.projs →
      ∀ p ∈ kpPairs, s ≠ p.1 ∧ s ≠ p.2 := by
    intro B₀ hB₀ ℓ s t hkpB p hp
    obtain ⟨B_rem, hB_rem, _, _, hkp_r, _⟩ := releaseAbsValsNested_abs_orig hrel hB₀
    have hkpB_rem := (hkp_r ℓ s t).mp hkpB
    obtain ⟨hB_mem, hB_ne⟩ := hrem_mem.mp hB_rem
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · subst hs; obtain ⟨ℓ', u, τ', hm', _⟩ := hkp_props p hp
      exact hB_ne (hproj.keyPresUniqueAbs B_rem hB_mem ℓ p.1 t hkpB_rem A hmem_A ℓ' τ' hm')
    · subst hs; obtain ⟨_, _, _, _, _, hfs_p⟩ := hkp_props p hp
      exact hfs_p (.inr ⟨B_rem, hB_rem, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hkpB_rem, by simp [AbsProj.containsSym]⟩⟩)
  have hrem_part : ∀ (f : AbsProj → Bool),
      (Ω.abs.map fun C => C.projs.countP f).sum =
      ((Ω.removeAbs A.absId).abs.map fun C => C.projs.countP f).sum + A.projs.countP f := fun f => by
    dsimp only [State.removeAbs]; have hall' := hall; unfold State.AllUniqueAbs at hall'
    generalize hAs : Ω.abs = As at hall' hmem_A ⊢; clear hAs
    induction As with
    | nil => cases hmem_A
    | cons C Cs ihc =>
      rw [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hC : C.absId = A.absId
      · have hCA := abs_eq_of_nodup_id hall' (.head _) hmem_A hC; subst C
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hf : Cs.filter (fun B => B.absId != A.absId) = Cs := List.filter_eq_self.mpr fun D hD => by
          rw [List.map_cons, List.nodup_cons] at hall'
          exact bne_iff_ne.mpr fun he => hall'.1 (by rw [← he]; exact List.mem_map_of_mem hD)
        rw [hf]; omega
      · simp only [bne_iff_ne.mpr hC, ↓reduceIte, List.map_cons, List.sum_cons]
        have := ihc (List.nodup_cons.mp hall').2 ((List.mem_cons.mp hmem_A).resolve_left fun he => hC (he ▸ rfl))
        omega
  have hpb_mid_eq : ∀ s, (Ω_mid.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum =
      ((Ω.removeAbs A.absId).abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum := fun s => by
    clear hkp_in_rem hkp_no_chain hno_kp_mid hrem_part
    have aux : ∀ {Ω₁ Ω₂ : State} {vs : List Val} {ps ns sp kp},
        ReleaseAbsValsNestedI A.projs Ω₁ vs Ω₂ ps ns sp kp →
        (Ω₂.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum =
        (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum := fun h => by
      induction h with
      | nil => rfl
      | plain hpl hrest ih | sharedBorrow hfresh hrest ih
      | mutBorrow hfresh hfs hrest hsize hty hv' hnoKp _ ih
      | mutBorrowKeyPres hkp hfresh hfs hrest hnotIn _hnoPend ih => exact ih
      | mutBorrowPending hbor hflat hfresh hfs hrest _hnotIn _hnoRef ih =>
        rename_i Ω_s _ ℓ₀_s _ σ_new_s _ _ _ _ _ _
        rw [ih]; simp only [State.resolvePendingLoanProjs, State.set, List.map_map, Function.comp_def]
        congr 1; refine List.map_congr_left fun C _ => ?_
        induction C.projs with
        | nil => rfl
        | cons q _ ihq => cases q with
          | pendingProjLoans _ _ _ =>
            simp only [List.map_cons]; dsimp only [AbsProj.resolvePendingLoan]
            split
            · simp only [List.countP_cons, AbsProj.isProjBorrows, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ihq
            · simp only [List.countP_cons, AbsProj.isProjBorrows, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact ihq
          | _ =>
            simp only [List.map_cons]; dsimp only [AbsProj.resolvePendingLoan]
            simp only [List.countP_cons]; exact congrArg (· + _) ihq
    exact aux hrel
  have hpl_mid_le : ∀ s, ((Ω.removeAbs A.absId).abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum ≤
      (Ω_mid.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum := fun s => by
    clear hkp_in_rem hkp_no_chain hno_kp_mid hrem_part hpb_mid_eq
    have aux : ∀ {Ω₁ Ω₂ : State} {vs : List Val} {ps ns sp kp},
        ReleaseAbsValsNestedI A.projs Ω₁ vs Ω₂ ps ns sp kp →
        (Ω₁.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum ≤
        (Ω₂.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum := fun h => by
      induction h with
      | nil => exact Nat.le_refl _
      | plain hpl hrest ih | sharedBorrow hfresh hrest ih
      | mutBorrow hfresh hfs hrest hsize hty hv' hnoKp _ ih
      | mutBorrowKeyPres hkp hfresh hfs hrest hnotIn _hnoPend ih => exact ih
      | mutBorrowPending hbor hflat hfresh hfs hrest _hnotIn _hnoRef ih =>
        rename_i Ω_st _ ℓ₀ _ σ_new _ _ _ _ _ _
        refine Nat.le_trans ?_ ih
        simp only [State.resolvePendingLoanProjs, State.set, List.map_map, Function.comp_def]
        induction Ω_st.abs with
        | nil => exact Nat.le_refl 0
        | cons C _ ihc =>
          simp only [List.map_cons, List.sum_cons]
          have hleC : C.projs.countP (fun q => q.isProjLoans && (q.symId == s)) ≤
              (C.projs.map (AbsProj.resolvePendingLoan ℓ₀ σ_new)).countP (fun q => q.isProjLoans && (q.symId == s)) := by
            induction C.projs with
            | nil => exact Nat.le_refl 0
            | cons q _ ihq =>
              rw [List.map_cons, List.countP_cons, List.countP_cons]; cases q with
              | pendingProjLoans ℓq _ _ =>
                dsimp [AbsProj.resolvePendingLoan]; by_cases hq : (ℓq == ℓ₀) = Bool.true
                · simp only [hq, ↓reduceIte, AbsProj.isProjLoans]
                  exact Nat.le_trans ihq (Nat.le_add_right _ _)
                · simp only [hq, Bool.false_eq_true, ↓reduceIte]; exact Nat.add_le_add_right ihq _
              | _ => dsimp [AbsProj.resolvePendingLoan]; exact Nat.add_le_add_right ihq _
          omega
    exact aux hrel
  have hbor_ignored_eq : ∀ {ℓ τ₁ τ₂}, Val.borrowMut ℓ (.ignored τ₁) ∈ A.vals →
      (∃ B_w ∈ Ω.abs, Val.borrowMut ℓ (.ignored τ₂) ∈ B_w.vals) → τ₁ = τ₂ := by
    intro ℓ τ₁ τ₂ hm₁ ⟨B_w, hBw, hm₂⟩
    have listSum_ge_one : ∀ {α : Type _} (f : α → Nat) {xs : List α} {x : α},
        x ∈ xs → 1 ≤ f x → 1 ≤ (xs.map f).sum := by
      intro α f xs x hx hfx; induction xs with
      | nil => cases hx
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hx with rfl | hy
        · omega
        · have := ihy hy; omega
    have hpos : ∀ {vs : List Val} {τ : Ty}, Val.borrowMut ℓ (.ignored τ) ∈ vs →
        1 ≤ listSumCnt (Val.countBorrowMut ℓ) vs := fun {vs} {τ} hm =>
      listSum_ge_one (Val.countBorrowMut ℓ) hm (by simp [Val.countBorrowMut])
    have hsum := (huniqBor ℓ).2.2.1
    have hBA : B_w = A := by
      by_cases hBA : B_w = A
      · exact hBA
      · exfalso
        have hne : B_w ≠ A := hBA
        have h2 : 2 ≤ Ω.absCountBorrowMut ℓ := by
          have aux : ∀ As : List RegionAbs, A ∈ As → B_w ∈ As → A.absId ≠ B_w.absId →
              1 ≤ A.countBorrowMut ℓ → 1 ≤ B_w.countBorrowMut ℓ →
              2 ≤ (As.map (RegionAbs.countBorrowMut ℓ)).sum := by
            intro As hA' hB' hne' ha hb; induction As with
            | nil => cases hA'
            | cons X Xs ihX =>
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hA' with rfl | ha' <;> rcases List.mem_cons.mp hB' with rfl | hb'
              · exact absurd rfl hne'
              · have := listSum_ge_one (RegionAbs.countBorrowMut ℓ) hb' hb; omega
              · have := listSum_ge_one (RegionAbs.countBorrowMut ℓ) ha' ha; omega
              · have := ihX ha' hb'; omega
          exact aux Ω.abs hmem_A hBw (fun he => hne (abs_eq_of_nodup_id hall hmem_A hBw he).symm)
            (hpos hm₁) (hpos hm₂)
        omega
    subst B_w
    have hA_le : A.countBorrowMut ℓ ≤ 1 := by
      have aux : ∀ As : List RegionAbs, A ∈ As → A.countBorrowMut ℓ ≤ (As.map (RegionAbs.countBorrowMut ℓ)).sum := by
        intro As h; induction As with
        | nil => cases h
        | cons X Xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp h with rfl | hx
          · omega
          · have := ih hx; omega
      exact Nat.le_trans (aux Ω.abs hmem_A) hsum
    clear hsum
    have aux_vals : ∀ vs : List Val, listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1 →
        Val.borrowMut ℓ (.ignored τ₁) ∈ vs → Val.borrowMut ℓ (.ignored τ₂) ∈ vs → τ₁ = τ₂ := by
      intro vs hle h1 h2; induction vs with
      | nil => cases h1
      | cons x xs ihx =>
        simp only [listSumCnt, List.map_cons, List.sum_cons] at hle ihx
        rcases List.mem_cons.mp h1 with h1eq | h1' <;> rcases List.mem_cons.mp h2 with h2eq | h2'
        · exact (Val.ignored.inj (Val.borrowMut.inj (h1eq.trans h2eq.symm)).2)
        · exfalso
          have hp : 1 ≤ listSumCnt (Val.countBorrowMut ℓ) xs := hpos h2'
          rw [← h1eq] at hle; simp [Val.countBorrowMut, listSumCnt] at hle hp; omega
        · exfalso
          have hp : 1 ≤ listSumCnt (Val.countBorrowMut ℓ) xs := hpos h1'
          rw [← h2eq] at hle; simp [Val.countBorrowMut, listSumCnt] at hle hp; omega
        · exact ihx (by omega) h1' h2'
    exact aux_vals A.vals hA_le hm₁ hm₂
  have hstep₀ : BridgeProjsStepWF Ω_mid kpPairs symTy Ω_mid A.projs := {
    allUnique := by unfold State.AllUniqueAbs; rw [releaseAbsValsNested_abs_map_absId hrel]; exact hall.removeAbs A.absId
    inNodup := releaseAbsValsNested_preserves_inSlotNodup hrel
      (fun B hB => hproj.inSlotNodup B (hrem_mem.mp hB).1)
      (fun B hB => hslot.inSlotNodup B (hrem_mem.mp hB).1)
    outNodup := releaseAbsValsNested_preserves_outSlotNodup hrel (fun B hB => hproj.outSlotNodup B (hrem_mem.mp hB).1)
    absMeta := fun B hB => ⟨B, hB, rfl, rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    kpHasMore := fun B hB ℓ s t hkpB => by
      obtain ⟨B_rem, hB_rem, _, _, hkp_r, _⟩ := releaseAbsValsNested_abs_orig hrel hB
      have hmore := hproj.keyPresHasMoreProjLoans B_rem (hrem_mem.mp hB_rem).1 ℓ s t ((hkp_r ℓ s t).mp hkpB)
      have h1 := hrem_part (fun q => q.isProjBorrows && (q.symId == s))
      have h2 := hrem_part (fun q => q.isProjLoans && (q.symId == s))
      have hz : A.projs.countP (fun q => q.isProjLoans && (q.symId == s)) = 0 := by
        rw [List.countP_eq_zero]; intro p hp; simp [hA_noLoans p hp]
      have hpb := hpb_mid_eq s; have hpl := hpl_mid_le s; omega
    kpState := fun p hp => .inl (releaseAbsValsNested_keyPres_no_projLoans hrel p hp)
    loansMatch := fun B hB s τ' R' hpl t hst => by
      obtain ⟨B_rem, hB_rem, _, _, _, _, _, _, hpl_r⟩ := releaseAbsValsNested_abs_orig hrel hB
      rcases hst with ⟨σ_old, ℓ, hkp, _⟩ | ⟨u, ℓ, hm⟩ | ⟨_, hnot_np, hst₀⟩
      · exact False.elim (releaseAbsValsNested_keyPres_no_projLoans hrel (σ_old, s) hkp B hB τ' R' hpl)
      · rcases hpl_r s τ' R' hpl with h_orig | ⟨u', ℓ', t₀', hm', hp_pend⟩
        · exfalso; exact (hnp_props (u, ℓ, s, t) hm).2.2.2 (.inr ⟨B_rem, hB_rem, by
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨_, h_orig, by simp [AbsProj.containsSym]⟩⟩)
        · have heq_pair : (u', ℓ', s, t₀') = (u, ℓ, s, t) := by
            have hdup : ∀ xs : List (Unnamed × Loan × SymId × Ty), (xs.map (fun q => q.2.2.1)).Nodup →
                ∀ x y, x ∈ xs → y ∈ xs → x.2.2.1 = y.2.2.1 → x = y := fun xs hnd => by
              induction xs with
              | nil => intro _ _ hx; cases hx
              | cons z zs ihz =>
                rw [List.map_cons, List.nodup_cons] at hnd; intro x y hx hy hxy
                rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
                · rfl
                · exfalso; exact hnd.1 (List.mem_map.mpr ⟨y, hy', hxy.symm⟩)
                · exfalso; exact hnd.1 (List.mem_map.mpr ⟨x, hx', hxy⟩)
                · exact ihz hnd.2 x y hx' hy' hxy
            exact hdup nestedPairs hnp_nodup _ _ hm' hm rfl
          have hℓ : ℓ' = ℓ := by injection heq_pair with _ h1; injection h1 with hℓ _
          subst hℓ
          obtain ⟨B_w, hBw, hbm_w, _⟩ := hpend.loan_borrow B_rem (hrem_mem.mp hB_rem).1 ℓ' τ' R' hp_pend
          have hτ : t = τ' := hbor_ignored_eq (hnp_props _ hm).1 ⟨B_w, hBw, hbm_w⟩
          subst hτ; exact ⟨.refl _, tyRefRegionsMatch_refl R' t⟩
      · rcases hpl_r s τ' R' hpl with h_orig | ⟨u', ℓ', t₀', hm', _⟩
        · exact ⟨hproj.projLoansEqUpToRegions B_rem (hrem_mem.mp hB_rem).1 s t hst₀ τ' R' h_orig,
            hproj.projLoansRefRegionMatch B_rem (hrem_mem.mp hB_rem).1 s t hst₀ τ' R' h_orig⟩
        · exact False.elim (hnot_np (List.mem_map.mpr ⟨(u', ℓ', s, t₀'), hm', rfl⟩))
    regNodup := fun s => by
      have hres := releaseAbsValsNested_projLoanRegions_sublist hrel s
      by_cases hs : s ∈ nestedPairs.map (fun q => q.2.2.1)
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
        rcases hres.2 q.1 q.2.1 q.2.2.2 hq with hsub | hnf
        · have hsub_orig : ((Ω.removeAbs A.absId).abs.flatMap fun B =>
              (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan q.2.1).flatMap AbsProj.regions).Sublist
              (Ω.abs.flatMap fun B => (B.projs.filter fun p => p.isPendingProjLoans && p.containsLoan q.2.1).flatMap AbsProj.regions) :=
            sublist_flatMap_right' _ List.filter_sublist
          exact (hsub.trans hsub_orig).nodup (hslot.pendRegionsNodup q.2.1)
        · exact False.elim (hnf (hnp_props q hq).2.2.2)
      · rw [hres.1 hs]
        have hsub_orig : ((Ω.removeAbs A.absId).abs.flatMap fun B =>
            (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions).Sublist
            (Ω.abs.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) :=
          sublist_flatMap_right' _ List.filter_sublist
        exact hsub_orig.nodup (hproj.projLoanRegionsNodup s)
  }
  have hfin := bridgeProjsStepWF_preserves_releaseAbsProjsI hkp_nodup hkp_no_chain hkp_symTy hno_kp_mid hstep₀ hrelProjs
  have hval_char := releaseAbsValsNested_valSym_char hrel
  have henv_eq := ReleaseAbsProjsI.env_eq hrelProjs
  have hvalSymBs_sub : ∀ s, s ∈ stateValSymBs Ω_p →
      s ∈ stateValSymBs (Ω.removeAbs A.absId) ∨
      (∃ σ_old ℓ t, (σ_old, s) ∈ kpPairs ∧ AbsProj.keyPres ℓ σ_old t ∈ A.projs) ∨
      (∃ u ℓ t, (u, ℓ, s, t) ∈ nestedPairs) := fun s hm => by
    apply hval_char.1 s
    rcases mem_stateValSymBs_iff.mp hm with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
    · exact mem_stateValSymBs_iff.mpr (.inl ⟨id, v, (henv_eq id).symm ▸ hg, hcv⟩)
    · obtain ⟨B₀, hB₀, _, hval, _, _⟩ := hfin.absMeta B hB
      exact mem_stateValSymBs_iff.mpr (.inr ⟨B₀, hB₀, v, hval ▸ hv, hcv⟩)
  have hany_sub : ∀ s t, stateContainsAnySymWithTy Ω_p s t →
      stateContainsAnySymWithTy (Ω.removeAbs A.absId) s t ∨ (Ω.removeAbs A.absId).FreshSym s := fun s t hc => by
    apply hval_char.2.1 s t
    rcases hc with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
    · exact .inl ⟨id, v, (henv_eq id).symm ▸ hg, hcv⟩
    · obtain ⟨B₀, hB₀, _, hval, _, _⟩ := hfin.absMeta B hB
      exact .inr ⟨B₀, hB₀, v, hval ▸ hv, hcv⟩
  have hst_imp : ∀ s t, StateSymBType Ω_p s t → symTy s t := fun s t hst => by
    rcases hst with hsb | ⟨B, hB, ℓ, hkp⟩
    · have hsb_mid : stateContainsSymBWithTy Ω_mid s t := by
        rcases hsb with ⟨id, v, hg, hcv⟩ | ⟨B, hB, v, hv, hcv⟩
        · exact .inl ⟨id, v, (henv_eq id).symm ▸ hg, hcv⟩
        · obtain ⟨B₀, hB₀, _, hval, _, _⟩ := hfin.absMeta B hB
          exact .inr ⟨B₀, hB₀, v, hval ▸ hv, hcv⟩
      rcases hval_char.2.2 s t hsb_mid with h₀ | ⟨σ_old, ℓ, hkp, hm_kp⟩ | ⟨u, ℓ, hm_np⟩
      · have hnot1 : s ∉ kpPairs.map Prod.snd := fun hm => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          obtain ⟨_, _, _, _, _, hfs_p⟩ := hkp_props p hp
          exact hfs_p (stateContainsSym_of_stateContainsAnySymWithTy (stateContainsAnySymWithTy_of_stateContainsSymBWithTy h₀))
        have hnot2 : s ∉ nestedPairs.map (fun q => q.2.2.1) := fun hm => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          exact (hnp_props p hp).2.2.2 (stateContainsSym_of_stateContainsAnySymWithTy (stateContainsAnySymWithTy_of_stateContainsSymBWithTy h₀))
        have h₀_orig : stateContainsSymBWithTy Ω s t := by
          rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨B₀, hB₀, v, hv, hcv⟩
          · exact .inl ⟨id, v, hg, hcv⟩
          · exact .inr ⟨B₀, (hrem_mem.mp hB₀).1, v, hv, hcv⟩
        exact .inr (.inr ⟨hnot1, hnot2, .inl h₀_orig⟩)
      · exact .inl ⟨σ_old, ℓ, hkp, hm_kp⟩
      · exact .inr (.inl ⟨u, ℓ, hm_np⟩)
    · obtain ⟨B₀, hB₀, _, _, hkp_o, _⟩ := hfin.absMeta B hB
      have hkp₀ := (hkp_o ℓ s t).mp hkp
      obtain ⟨B_rem, hB_rem, _, _, hkp_r, _⟩ := releaseAbsValsNested_abs_orig hrel hB₀
      have hkp_rem := (hkp_r ℓ s t).mp hkp₀
      have hnot1 : s ∉ kpPairs.map Prod.snd := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
        obtain ⟨_, _, _, _, _, hfs_p⟩ := hkp_props p hp
        exact hfs_p (.inr ⟨B_rem, hB_rem, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hkp_rem, by simp [AbsProj.containsSym]⟩⟩)
      have hnot2 : s ∉ nestedPairs.map (fun q => q.2.2.1) := fun hm => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
        exact (hnp_props p hp).2.2.2 (.inr ⟨B_rem, hB_rem, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hkp_rem, by simp [AbsProj.containsSym]⟩⟩)
      exact .inr (.inr ⟨hnot1, hnot2, .inr ⟨B_rem, (hrem_mem.mp hB_rem).1, ℓ, hkp_rem⟩⟩)
  have hproj_p : StateProjWF Ω_p := by
    refine ⟨hfin.inNodup, hfin.outNodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfin.regNodup⟩
    · intro B hB ℓ s t hkp hm
      obtain ⟨B₀, hB₀, _, _, hkp_o, _⟩ := hfin.absMeta B hB
      obtain ⟨B_rem, hB_rem, _, _, hkp_r, _⟩ := releaseAbsValsNested_abs_orig hrel hB₀
      have hkp₀ := (hkp_r ℓ s t).mp ((hkp_o ℓ s t).mp hkp)
      rcases hvalSymBs_sub s hm with h₀ | ⟨_, _, _, hkp_m, _⟩ | ⟨u, ℓ', t', hnp_m⟩
      · have h₀_orig : s ∈ stateValSymBs Ω := by
          rcases List.mem_append.mp h₀ with he | ha
          · exact List.mem_append.mpr (.inl he)
          · obtain ⟨C, hC, hmC⟩ := List.mem_flatMap.mp ha
            exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨C, (hrem_mem.mp hC).1, hmC⟩))
        exact hproj.noKeyPresInValSymBs B_rem (hrem_mem.mp hB_rem).1 ℓ s t hkp₀ h₀_orig
      · obtain ⟨_, _, _, _, _, hfs_p⟩ := hkp_props _ hkp_m
        exact hfs_p (.inr ⟨B_rem, hB_rem, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym]⟩⟩)
      · exact (hnp_props _ hnp_m).2.2.2 (.inr ⟨B_rem, hB_rem, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym]⟩⟩)
    · intro B hB ℓ s t hkp ⟨t', hc⟩
      obtain ⟨B₀, hB₀, _, _, hkp_o, _⟩ := hfin.absMeta B hB
      obtain ⟨B_rem, hB_rem, _, _, hkp_r, _⟩ := releaseAbsValsNested_abs_orig hrel hB₀
      have hkp₀ := (hkp_r ℓ s t).mp ((hkp_o ℓ s t).mp hkp)
      rcases hany_sub s t' hc with h₀ | hf
      · have h₀_orig : stateContainsAnySymWithTy Ω s t' := by
          rcases h₀ with ⟨id, v, hg, hcv⟩ | ⟨C, hC, v, hv, hcv⟩
          · exact .inl ⟨id, v, hg, hcv⟩
          · exact .inr ⟨C, (hrem_mem.mp hC).1, v, hv, hcv⟩
        exact hproj.noKeyPresInValSyms B_rem (hrem_mem.mp hB_rem).1 ℓ s t hkp₀ ⟨t', h₀_orig⟩
      · exact hf (.inr ⟨B_rem, hB_rem, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hkp₀, by simp [AbsProj.containsSym]⟩⟩)
    · intro B₁ hB₁ ℓ₁ s t₁ hkp₁ B₂ hB₂ ℓ₂ t₂ hkp₂
      obtain ⟨B₁₀, hB₁₀, _, _, hkp_o₁, _⟩ := hfin.absMeta B₁ hB₁
      obtain ⟨B₂₀, hB₂₀, _, _, hkp_o₂, _⟩ := hfin.absMeta B₂ hB₂
      obtain ⟨B₁r, hB₁r, _, _, hkp_r₁, _⟩ := releaseAbsValsNested_abs_orig hrel hB₁₀
      obtain ⟨B₂r, hB₂r, _, _, hkp_r₂, _⟩ := releaseAbsValsNested_abs_orig hrel hB₂₀
      exact hproj.keyPresUnique B₁r (hrem_mem.mp hB₁r).1 ℓ₁ s t₁ ((hkp_r₁ ℓ₁ s t₁).mp ((hkp_o₁ ℓ₁ s t₁).mp hkp₁))
        B₂r (hrem_mem.mp hB₂r).1 ℓ₂ t₂ ((hkp_r₂ ℓ₂ s t₂).mp ((hkp_o₂ ℓ₂ s t₂).mp hkp₂))
    · intro B₁ hB₁ ℓ₁ s t₁ hkp₁ B₂ hB₂ ℓ₂ t₂ hkp₂
      obtain ⟨B₁₀, hB₁₀, hid₁, _, hkp_o₁, _⟩ := hfin.absMeta B₁ hB₁
      obtain ⟨B₂₀, hB₂₀, hid₂, _, hkp_o₂, _⟩ := hfin.absMeta B₂ hB₂
      obtain ⟨B₁r, hB₁r, hid₁', _, hkp_r₁, _⟩ := releaseAbsValsNested_abs_orig hrel hB₁₀
      obtain ⟨B₂r, hB₂r, hid₂', _, hkp_r₂, _⟩ := releaseAbsValsNested_abs_orig hrel hB₂₀
      rw [hid₁, ← hid₁', hid₂, ← hid₂']
      exact hproj.keyPresUniqueAbs B₁r (hrem_mem.mp hB₁r).1 ℓ₁ s t₁ ((hkp_r₁ ℓ₁ s t₁).mp ((hkp_o₁ ℓ₁ s t₁).mp hkp₁))
        B₂r (hrem_mem.mp hB₂r).1 ℓ₂ t₂ ((hkp_r₂ ℓ₂ s t₂).mp ((hkp_o₂ ℓ₂ s t₂).mp hkp₂))
    · intro B hB ℓ' s t hkp ℓ'' t' hkp'
      obtain ⟨B₀, hB₀, _, _, hkp_o, _⟩ := hfin.absMeta B hB
      obtain ⟨B_rem, hB_rem, _, _, hkp_r, _⟩ := releaseAbsValsNested_abs_orig hrel hB₀
      exact hproj.keyPresUniqueLoan B_rem (hrem_mem.mp hB_rem).1 ℓ' s t
        ((hkp_r ℓ' s t).mp ((hkp_o ℓ' s t).mp hkp)) ℓ'' t' ((hkp_r ℓ'' s t').mp ((hkp_o ℓ'' s t').mp hkp'))
    · intro B hB ℓ s t hkp
      simpa using hfin.kpHasMore B hB ℓ s t hkp
    · intro B hB s t R hpb hm
      obtain ⟨B₀, hB₀, _, _, _, hpb_o⟩ := hfin.absMeta B hB
      obtain ⟨B_rem, hB_rem, _, _, _, hpb_r, _⟩ := releaseAbsValsNested_abs_orig hrel hB₀
      have hpb₀ := (hpb_r s t R).mp ((hpb_o s t R).mp hpb)
      rcases hvalSymBs_sub s hm with h₀ | ⟨_, _, _, hkp_m, _⟩ | ⟨u, ℓ', t', hnp_m⟩
      · have h₀_orig : s ∈ stateValSymBs Ω := by
          rcases List.mem_append.mp h₀ with he | ha
          · exact List.mem_append.mpr (.inl he)
          · obtain ⟨C, hC, hmC⟩ := List.mem_flatMap.mp ha
            exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨C, (hrem_mem.mp hC).1, hmC⟩))
        exact hproj.noProjBorrowsInValSymBs B_rem (hrem_mem.mp hB_rem).1 s t R hpb₀ h₀_orig
      · obtain ⟨_, _, _, _, _, hfs_p⟩ := hkp_props _ hkp_m
        exact hfs_p (.inr ⟨B_rem, hB_rem, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hpb₀, by simp [AbsProj.containsSym]⟩⟩)
      · exact (hnp_props _ hnp_m).2.2.2 (.inr ⟨B_rem, hB_rem, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hpb₀, by simp [AbsProj.containsSym]⟩⟩)
    · intro B hB s t hst t' R hpl
      exact (hfin.loansMatch B hB s t' R hpl t (hst_imp s t hst)).1
    · intro B hB s t hst t' R hpl
      exact (hfin.loansMatch B hB s t' R hpl t (hst_imp s t hst)).2
    · intro s t hst
      rcases hst_imp s t hst with ⟨σ_old, ℓ, _, hm_kp⟩ | ⟨u, ℓ, hm_np⟩ | ⟨_, _, hst₀⟩
      · exact hproj.noRefInRef σ_old t (.inr ⟨A, hmem_A, ℓ, hm_kp⟩)
      · exact hnestedNoRefInRef u ℓ s t hm_np
      · exact hproj.noRefInRef s t hst₀
  exact hproj_p.of_removeWaitsOnAll A.absId

private theorem releaseAbsValsNested_symWithTy_imp {projs : List AbsProj} {Ω₀ Ω' : State}
    {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    (hrel : ReleaseAbsValsNestedI projs Ω₀ vs Ω' pairs nestedPairs shrPairs kpPairs)
    {σ : SymId} {τ : Ty} (hc : stateContainsSymWithTy Ω' σ τ) :
    stateContainsSymWithTy Ω₀ σ τ ∨ (∃ u, (u, σ, τ) ∈ pairs) := by
  induction hrel with
  | nil => exact .inl hc
  | plain hpl hrest ih => exact ih hc
  | sharedBorrow hfresh hrest ih =>
    rename_i Ω_s _ ℓ₀_s τ₀_s _ u₀_s _ _ _ _
    rcases ih hc with (⟨id, v, hg, hv⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · by_cases he : id = .unnamed u₀_s
      · subst he; rw [State.set_self] at hg; cases hg; simp [valContainsSymWithTy] at hv
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hv⟩)
    · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
    · exact .inr ⟨u, hm⟩
  | @mutBorrow Ω_s _ ℓ₀_s _ _ u₀_s σ₀_s τ₀_s _ _ _ _ hfresh hfs hrest hsize hty hv' hnoKp _ ih =>
    rcases ih hc with (⟨id, v, hg, hv⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · by_cases he : id = .unnamed u₀_s
      · subst he; rw [State.set_self] at hg; cases hg
        simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hv
        exact .inr ⟨u₀_s, by simp [hv.1, hv.2]⟩
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hv⟩)
    · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
    · exact .inr ⟨u, .tail _ hm⟩
  | mutBorrowKeyPres hkp hfresh hfs hrest hnotIn _hnoPend ih =>
    rename_i Ω_s _ ℓ₀_s u₀_s σ_old_s σ_new_s τ₀_s _ _ _ _ _
    rcases ih hc with (⟨id, v, hg, hv⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · by_cases he : id = .unnamed u₀_s
      · subst he; rw [State.set_self] at hg; cases hg
        simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hv
        exact .inr ⟨u₀_s, by simp [hv.1, hv.2]⟩
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hv⟩)
    · exact .inl (.inr ⟨B, hB, v, hv, hcv⟩)
    · exact .inr ⟨u, .tail _ hm⟩
  | mutBorrowPending hbor hflat hfresh hfs hrest _hnotIn _hnoRef ih =>
    rename_i Ω_st _ ℓ₀ u₀ σ_new τ_in _ _ _ _ _
    rcases ih hc with (⟨id, v, hg, hv⟩ | ⟨B, hB, v, hv, hcv⟩) | ⟨u, hm⟩
    · change (Ω_st.set (.unnamed u₀) (.borrowMut ℓ₀ (.symB σ_new τ_in))).get? id = some v at hg
      by_cases he : id = .unnamed u₀
      · subst he; rw [State.set_self] at hg; cases hg
        simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hv
        exact .inr ⟨u₀, by simp [hv.1, hv.2]⟩
      · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id, v, hg, hv⟩)
    · simp only [State.resolvePendingLoanProjs, List.mem_map] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB; exact .inl (.inr ⟨B₀, hB₀, v, hv, hcv⟩)
    · exact .inr ⟨u, .tail _ hm⟩

/-- Combined `NestedReorgBaseWF` preservation for `ReorgITreeM.endAbstractionNested`. -/
theorem endAbstractionNested_preserves_nestedReorgBaseWF
    {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω_mid Ω_p : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)}
    {shrPairs : List (Unnamed × Loan × Ty)} {kpPairs : List (SymId × SymId)}
    {links : List ProjReleaseLink} {R : Type} {k k_shr : ContITree Eff R}
    {ρ ρ_out : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hm : m = .llbcPlus ∨ m = .llbcSharp)
    (hA : Ω.findAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = Bool.true)
    (hwaits : A.waitsOn = [])
    (hrel : ReleaseAbsValsNestedI A.projs (Ω.removeAbs A.absId) A.vals Ω_mid
      pairs nestedPairs shrPairs kpPairs)
    (hrelProjs : ReleaseAbsProjsI Ω_mid A.projs kpPairs Ω_p links)
    (hshr : BindShrReleasesITree (Ω.removeAbs A.absId) shrPairs k k_shr)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hresolved : ∀ ℓ τ R, (∃ C ∈ (Ω.removeAbs A.absId).abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      Val.borrowMut ℓ (.ignored τ) ∈ A.vals → ∃ u σ_new τ', (u, ℓ, σ_new, τ') ∈ nestedPairs)
    (hsym_pairs : ∀ p ∈ pairs, ∃ hv, ρ_out.getVar (.sym p.2.1) = some hv ∧
      DataValHasTy hv (eraseTyData p.2.2))
    (hρ_sym : ∀ σ, ¬ (Ω.removeAbs A.absId).FreshSym σ →
      ρ_out.getVar (.sym σ) = ρ.getVar (.sym σ))
    (hslot : Ω.PendingProjSlotWF)
    (hnestedNoRefInRef : ∀ u ℓ σ τ, (u, ℓ, σ, τ) ∈ nestedPairs → tyNoRefInRef τ = Bool.true) :
    NestedReorgBaseWF (Ω_p.removeWaitsOnAll A.absId) ρ_out := by
  have hreorg : ReorgITreeM (E := Eff) (R := R) m Ω (Ω_p.removeWaitsOnAll A.absId) k
      (applyReorgEndAbsNestedITree A (Ω.removeAbs A.absId).abs Ω_p links pairs nestedPairs k_shr) :=
    .endAbstractionNested hm hA hnoLoans hwaits hrel hrelProjs hshr huniq
  obtain ⟨_, hu', hclean'⟩ := hreorg.preserves_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨hebl', hshr'⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  have hrem_mem : ∀ {B : RegionAbs}, B ∈ (Ω.removeAbs A.absId).abs ↔ B ∈ Ω.abs ∧ B.absId ≠ A.absId := fun {B} => by
    simp [State.removeAbs, List.mem_filter]
  have hsym' : StateSymWT (Ω_p.removeWaitsOnAll A.absId) ρ_out := fun σ' τ' hc => by
    have hc_mid : stateContainsSymWithTy Ω_mid σ' τ' := by
      rcases hc with ⟨id, w, hg, hw⟩ | ⟨B, hB, v, hv, hcv⟩
      · exact .inl ⟨id, w, (ReleaseAbsProjsI.env_eq hrelProjs id) ▸ hg, hw⟩
      · obtain ⟨Bp, hBp, rfl⟩ := List.mem_map.mp hB
        obtain ⟨Bm, hBm, _, _, hvals⟩ := (ReleaseAbsProjsI.abs_vals_mem hrelProjs).1 Bp hBp
        exact .inr ⟨Bm, hBm, v, hvals ▸ hv, hcv⟩
    rcases releaseAbsValsNested_symWithTy_imp hrel hc_mid with hold | ⟨u, hmem⟩
    · rcases hold with ⟨id, w, hrem, hw⟩ | ⟨B, hB, v, hv, hcs⟩
      · have hnf : ¬ (Ω.removeAbs A.absId).FreshSym σ' := fun hf =>
          hf (.inl ⟨id, w, hrem, containsSym_of_valContainsSymWithTy hw⟩)
        obtain ⟨hv, hρ, hty⟩ := hwf.symWT σ' τ' (.inl ⟨id, w, hrem, hw⟩)
        exact ⟨hv, (hρ_sym σ' hnf).trans hρ, hty⟩
      · have hnf : ¬ (Ω.removeAbs A.absId).FreshSym σ' := fun hf => hf (.inr ⟨B, hB, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inl ⟨v, hv, containsSym_of_valContainsSymWithTy hcs⟩⟩)
        obtain ⟨hv, hρ, hty⟩ := hwf.symWT σ' τ' (.inr ⟨B, (hrem_mem.mp hB).1, v, hv, hcs⟩)
        exact ⟨hv, (hρ_sym σ' hnf).trans hρ, hty⟩
    · exact hsym_pairs (u, σ', τ') hmem
  exact {
    wf := endAbstractionNested_preserves_partialStateWF hwf.wf hA hrel hrelProjs huniq
    uniqueLoanShr := hu'
    loanShrClean := hclean'
    envBorrowsHaveLoan := hebl'
    sharedLoansBorrowsHaveLoan := hshr'
    symWT := hsym'
    projWF := endAbstractionNested_preserves_stateProjWF hwf.wf.allUniqueAbs hwf.projWF
      hwf.wf.uniqueBorrowMut hwf.pendingProjWF hA hnoLoans hrel hrelProjs huniq
      hslot hnestedNoRefInRef
    waitsOnWF := ReorgITreeM.endAbstractionNested_preserves_waitsOnWF hrel hrelProjs hshr hwf.waitsOnWF
    pendingProjWF := ReorgITreeM.endAbstractionNested_preserves_pendingProjWF hA hnoLoans
      hrel hrelProjs hshr huniq hresolved hwf.pendingProjWF
    pendingProjSlotWF := hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF
    absNoNestedRef := fun B hB w hw => by
      simp only [State.removeWaitsOnAll, List.mem_map] at hB
      obtain ⟨Bp, hBp, rfl⟩ := hB
      obtain ⟨Bm, hBm, _, _, hvals_m⟩ := (ReleaseAbsProjsI.abs_vals_mem hrelProjs).1 Bp hBp
      obtain ⟨Br, hBr, _, hvals_r, _⟩ := releaseAbsValsNested_abs_orig hrel hBm
      exact hwf.absNoNestedRef Br (hrem_mem.mp hBr).1 w (hvals_r ▸ hvals_m ▸ hw)
  }

end EndAbsNestedProjWF

/-! ## Section 3: Pure WF Bridge for `ReorgCoreI.splitPendingMutBorrow` -/

section SplitPendingMutBorrowWF

/-- Type-consistency check on `v_gb : τ_in` for `splitPendingByTy`: every `.symB σ τ_s`
    in `v_gb` carries the exact inner type `τ'` from `τ_in`. -/
def SplitPendingSymBMatchesTy : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ => SplitPendingSymBMatchesTy v₀ τ₀ && SplitPendingSymBMatchesTy v₁ τ₁
  | .left v₀ _, .sum τ₀ _ => SplitPendingSymBMatchesTy v₀ τ₀
  | .right v₁ _, .sum _ τ₁ => SplitPendingSymBMatchesTy v₁ τ₁
  | .borrowMut _ w, .refMut _ τ' => SplitPendingSymBMatchesTy w τ'
  | .symB _ τ_s, τ' => τ_s == τ'
  | _, _ => Bool.true

private theorem val_canSplitPendingMut_treeSum_zero {v : Val}
    (hvalid : v.canSplitPendingMut = Bool.true) :
    (∀ ℓ', v.treeSum (fLoanShr ℓ') = 0) ∧
    (∀ ℓ' τ_ref, v.badLoanShrTy ℓ' τ_ref = 0) ∧
    v.noStackedLoanShr = Bool.true ∧
    v.outerLoanShr?.isNone = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.canSplitPendingMut] at hvalid
  | left w _ ih | right w _ ih =>
    simp only [Val.canSplitPendingMut] at hvalid
    obtain ⟨h1, h2, h3, h4⟩ := ih hvalid
    exact ⟨fun ℓ' => by simpa [Val.treeSum] using h1 ℓ',
      fun ℓ' τ_ref => by simpa [Val.badLoanShrTy] using h2 ℓ' τ_ref,
      by simpa [Val.noStackedLoanShr] using h3, rfl⟩
  | borrowMut _ w ih =>
    simp only [Val.canSplitPendingMut] at hvalid
    obtain ⟨h1, h2, h3, h4⟩ := ih hvalid
    exact ⟨fun ℓ' => by simpa [Val.treeSum, fLoanShr] using h1 ℓ',
      fun ℓ' τ_ref => by simpa [Val.badLoanShrTy] using h2 ℓ' τ_ref,
      by simpa [Val.noStackedLoanShr] using h3, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canSplitPendingMut, Bool.and_eq_true] at hvalid
    obtain ⟨h10, h20, h30, _⟩ := ih₀ hvalid.1
    obtain ⟨h11, h21, h31, _⟩ := ih₁ hvalid.2
    exact ⟨fun ℓ' => by simp [Val.treeSum, h10 ℓ', h11 ℓ'],
      fun ℓ' τ_ref => by simp [Val.badLoanShrTy, h20 ℓ' τ_ref, h21 ℓ' τ_ref],
      by simp [Val.noStackedLoanShr, h30, h31], rfl⟩

private theorem splitPendingByTy_counts_le (R : List RegionVar) (v : Val) (τ : Ty)
    (hvalid : v.canSplitPendingMut = Bool.true) :
    (∀ ℓ', (splitPendingByTy R v τ).1.treeSum (fLoanMut ℓ') ≤ v.treeSum (fLoanMut ℓ') ∧
      ∀ w ∈ (splitPendingByTy R v τ).2.1, w.treeSum (fLoanMut ℓ') = 0) ∧
    (∀ ℓ', (splitPendingByTy R v τ).1.treeSum (fBorMut ℓ') +
      ((splitPendingByTy R v τ).2.1.map (Val.treeSum (fBorMut ℓ'))).sum ≤ v.treeSum (fBorMut ℓ')) ∧
    (∀ σ, (splitPendingByTy R v τ).1.countSym σ ≤ v.countSym σ ∧
      ∀ w ∈ (splitPendingByTy R v τ).2.1, w.countSym σ = 0) ∧
    (∀ ℓ', (splitPendingByTy R v τ).1.countLoanMut ℓ' ≤ v.countLoanMut ℓ' ∧
      ∀ w ∈ (splitPendingByTy R v τ).2.1, w.countLoanMut ℓ' = 0) ∧
    (∀ ℓ', (splitPendingByTy R v τ).1.countBorrowMut ℓ' +
      listSumCnt (Val.countBorrowMut ℓ') (splitPendingByTy R v τ).2.1 ≤ v.countBorrowMut ℓ') ∧
    (∀ ℓ' τ_ref, (splitPendingByTy R v τ).1.badBorrowShrResTy ℓ' τ_ref ≤ v.badBorrowShrResTy ℓ' τ_ref ∧
      ∀ w ∈ (splitPendingByTy R v τ).2.1, w.badBorrowShrResTy ℓ' τ_ref = 0) ∧
    (∀ w ∈ (splitPendingByTy R v τ).2.1,
      w.noStackedLoanShr = Bool.true ∧ w.outerLoanShr?.isNone = Bool.true ∧
      (∀ ℓ', w.treeSum (fLoanShr ℓ') = 0) ∧ (∀ ℓ' τ_ref, w.badLoanShrTy ℓ' τ_ref = 0)) := by
  induction v generalizing τ with
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.canSplitPendingMut] at hvalid
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ =>
    cases τ <;> simp [splitPendingByTy, listSumCnt]
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ =>
      dsimp only [splitPendingByTy]; split <;>
        simp [Val.treeSum, fLoanMut, fBorMut, Val.countSym, Val.countLoanMut,
          Val.countBorrowMut, Val.badBorrowShrResTy, listSumCnt]
    | _ => simp [splitPendingByTy, listSumCnt]
  | symB σ _ =>
    dsimp only [splitPendingByTy]; split
    · simp [Val.treeSum, fLoanMut, fBorMut, Val.countSym, Val.countLoanMut,
        Val.countBorrowMut, Val.badBorrowShrResTy, listSumCnt]
    · simp [Val.treeSum, fLoanMut, fBorMut, Val.countSym, Val.countLoanMut,
        Val.countBorrowMut, Val.badBorrowShrResTy, listSumCnt]
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      simp only [Val.canSplitPendingMut] at hvalid
      obtain ⟨hlm, hbm, hsym, hclm, hcbm, hbs, hws⟩ := ih τ₀ hvalid
      simp only [splitPendingByTy, Val.treeSum, Val.countSym,
        Val.countLoanMut, Val.countBorrowMut, Val.badBorrowShrResTy]
      exact ⟨hlm, hbm, hsym, hclm, hcbm, hbs, hws⟩
    | _ => simp [splitPendingByTy, listSumCnt]
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      simp only [Val.canSplitPendingMut] at hvalid
      obtain ⟨hlm, hbm, hsym, hclm, hcbm, hbs, hws⟩ := ih τ₁ hvalid
      simp only [splitPendingByTy, Val.treeSum, Val.countSym,
        Val.countLoanMut, Val.countBorrowMut, Val.badBorrowShrResTy]
      exact ⟨hlm, hbm, hsym, hclm, hcbm, hbs, hws⟩
    | _ => simp [splitPendingByTy, listSumCnt]
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [Val.canSplitPendingMut] at hvalid
      have ih' := ih τ' hvalid
      rcases hres : splitPendingByTy R w τ' with ⟨w', ls, ps⟩
      rw [hres] at ih'; dsimp only at ih'
      obtain ⟨hlm, hbm, hsym, hclm, hcbm, hbs, hws⟩ := ih'
      dsimp only [splitPendingByTy]; rw [hres]; dsimp only; split
      · refine ⟨fun ℓ' => ⟨Nat.le_trans (hlm ℓ').1 (by simp [Val.treeSum, fLoanMut]),
            fun u hu => by simp at hu; subst hu; simp [Val.treeSum, fLoanMut]⟩,
          fun ℓ' => by
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.add_zero, Val.treeSum, fBorMut]
            have := hbm ℓ'; omega,
          fun σ => ⟨Nat.le_trans (hsym σ).1 (by simp [Val.countSym]),
            fun u hu => by simp at hu; subst hu; simp [Val.countSym]⟩,
          fun ℓ' => ⟨Nat.le_trans (hclm ℓ').1 (by simp [Val.countLoanMut]),
            fun u hu => by simp at hu; subst hu; simp [Val.countLoanMut]⟩,
          fun ℓ' => by
            simp only [listSumCnt, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, Nat.add_zero, Val.countBorrowMut]
            have := hcbm ℓ'; omega,
          fun ℓ' τ_ref => ⟨Nat.le_trans (hbs ℓ' τ_ref).1 (by simp [Val.badBorrowShrResTy]),
            fun u hu => by simp at hu; subst hu; simp [Val.badBorrowShrResTy]⟩,
          fun u hu => by
            simp at hu; subst hu
            exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
      · refine ⟨fun ℓ' => ⟨by simpa [Val.treeSum, fLoanMut] using (hlm ℓ').1, (hlm ℓ').2⟩,
          fun ℓ' => by
            simp only [Val.treeSum, fBorMut]
            have := hbm ℓ'; omega,
          fun σ => ⟨by simpa [Val.countSym] using (hsym σ).1, (hsym σ).2⟩,
          fun ℓ' => ⟨by simpa [Val.countLoanMut] using (hclm ℓ').1, (hclm ℓ').2⟩,
          fun ℓ' => by
            simp only [Val.countBorrowMut]
            have := hcbm ℓ'; omega,
          fun ℓ' τ_ref => ⟨by simpa [Val.badBorrowShrResTy] using (hbs ℓ' τ_ref).1, (hbs ℓ' τ_ref).2⟩,
          hws⟩
    | _ => simp [splitPendingByTy, listSumCnt]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [Val.canSplitPendingMut, Bool.and_eq_true] at hvalid
      have ih₀' := ih₀ τ₀ hvalid.1
      have ih₁' := ih₁ τ₁ hvalid.2
      rcases hres₀ : splitPendingByTy R v₀ τ₀ with ⟨w₀, ls₀, ps₀⟩
      rcases hres₁ : splitPendingByTy R v₁ τ₁ with ⟨w₁, ls₁, ps₁⟩
      rw [hres₀] at ih₀'; rw [hres₁] at ih₁'; dsimp only at ih₀' ih₁'
      obtain ⟨hlm0, hbm0, hsym0, hclm0, hcbm0, hbs0, hws0⟩ := ih₀'
      obtain ⟨hlm1, hbm1, hsym1, hclm1, hcbm1, hbs1, hws1⟩ := ih₁'
      simp only [splitPendingByTy, hres₀, hres₁]
      refine ⟨fun ℓ' => ⟨by simp only [Val.treeSum]; exact Nat.add_le_add (hlm0 ℓ').1 (hlm1 ℓ').1,
          fun w hw => by rcases List.mem_append.mp hw with h | h; exact (hlm0 ℓ').2 w h; exact (hlm1 ℓ').2 w h⟩,
        fun ℓ' => by
          simp only [List.map_append, List.sum_append, Val.treeSum]
          have := hbm0 ℓ'; have := hbm1 ℓ'; omega,
        fun σ => ⟨by simp only [Val.countSym]; exact Nat.add_le_add (hsym0 σ).1 (hsym1 σ).1,
          fun w hw => by rcases List.mem_append.mp hw with h | h; exact (hsym0 σ).2 w h; exact (hsym1 σ).2 w h⟩,
        fun ℓ' => ⟨by simp only [Val.countLoanMut]; exact Nat.add_le_add (hclm0 ℓ').1 (hclm1 ℓ').1,
          fun w hw => by rcases List.mem_append.mp hw with h | h; exact (hclm0 ℓ').2 w h; exact (hclm1 ℓ').2 w h⟩,
        fun ℓ' => by
          simp only [listSumCnt, List.map_append, List.sum_append, Val.countBorrowMut]
          have h0 := hcbm0 ℓ'; have h1 := hcbm1 ℓ'
          simp only [listSumCnt] at h0 h1; omega,
        fun ℓ' τ_ref => ⟨by simp only [Val.badBorrowShrResTy]; exact Nat.add_le_add (hbs0 ℓ' τ_ref).1 (hbs1 ℓ' τ_ref).1,
          fun w hw => by rcases List.mem_append.mp hw with h | h; exact (hbs0 ℓ' τ_ref).2 w h; exact (hbs1 ℓ' τ_ref).2 w h⟩,
        fun w hw => by rcases List.mem_append.mp hw with h | h; exact hws0 w h; exact hws1 w h⟩
    | _ => simp [splitPendingByTy, listSumCnt]

private theorem splitPendingByTy_fst_no_loanShr_treeSum {R : List RegionVar} {v : Val} {τ : Ty}
    (hvalid : v.canSplitPendingMut = Bool.true) :
    (∀ ℓ', (splitPendingByTy R v τ).1.treeSum (fLoanShr ℓ') = 0) ∧
    (∀ ℓ' τ_ref, (splitPendingByTy R v τ).1.badLoanShrTy ℓ' τ_ref = 0) ∧
    (splitPendingByTy R v τ).1.noStackedLoanShr = Bool.true ∧
    (splitPendingByTy R v τ).1.outerLoanShr?.isNone = Bool.true := by
  induction v generalizing τ with
  | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.canSplitPendingMut] at hvalid
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | sym _ _ =>
    cases τ <;> exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ => dsimp only [splitPendingByTy]; split <;> exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
    | _ => exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | symB σ _ =>
    dsimp only [splitPendingByTy]; split <;> exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | left w _ ih | right w _ ih =>
    simp only [Val.canSplitPendingMut] at hvalid
    have h0 := val_canSplitPendingMut_treeSum_zero hvalid
    cases τ with
    | sum τ₀ τ₁ =>
      obtain ⟨h1, h2, h3, _⟩ := ih (τ := _) hvalid
      first
      | exact ⟨fun ℓ' => by simpa [splitPendingByTy, Val.treeSum] using h1 ℓ',
          fun ℓ' τ_ref => by simpa [splitPendingByTy, Val.badLoanShrTy] using h2 ℓ' τ_ref,
          by simpa [splitPendingByTy, Val.noStackedLoanShr] using h3, rfl⟩
    | _ =>
      exact ⟨fun ℓ' => by simpa [splitPendingByTy, Val.treeSum] using h0.1 ℓ',
        fun ℓ' τ_ref => by simpa [splitPendingByTy, Val.badLoanShrTy] using h0.2.1 ℓ' τ_ref,
        by simpa [splitPendingByTy, Val.noStackedLoanShr] using h0.2.2.1, rfl⟩
  | borrowMut _ w ih =>
    simp only [Val.canSplitPendingMut] at hvalid
    have h0 := val_canSplitPendingMut_treeSum_zero hvalid
    cases τ with
    | refMut _ τ' =>
      obtain ⟨h1, h2, h3, h4⟩ := ih (τ := τ') hvalid
      dsimp only [splitPendingByTy]; split
      · exact ⟨fun ℓ' => by simpa [Val.treeSum, fLoanShr] using h1 ℓ',
          fun ℓ' τ_ref => by simpa [Val.badLoanShrTy] using h2 ℓ' τ_ref,
          by simpa [Val.noStackedLoanShr] using h3, h4⟩
      · exact ⟨fun ℓ' => by simpa [Val.treeSum, fLoanShr] using h1 ℓ',
          fun ℓ' τ_ref => by simpa [Val.badLoanShrTy] using h2 ℓ' τ_ref,
          by simpa [Val.noStackedLoanShr] using h3, rfl⟩
    | _ =>
      exact ⟨fun ℓ' => by simpa [splitPendingByTy, Val.treeSum, fLoanShr] using h0.1 ℓ',
        fun ℓ' τ_ref => by simpa [splitPendingByTy, Val.badLoanShrTy] using h0.2.1 ℓ' τ_ref,
        by simpa [splitPendingByTy, Val.noStackedLoanShr] using h0.2.2.1, rfl⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canSplitPendingMut, Bool.and_eq_true] at hvalid
    have h0 := val_canSplitPendingMut_treeSum_zero hvalid.1
    have h1 := val_canSplitPendingMut_treeSum_zero hvalid.2
    cases τ with
    | pair τ₀ τ₁ =>
      obtain ⟨a1, a2, a3, _⟩ := ih₀ (τ := τ₀) hvalid.1
      obtain ⟨b1, b2, b3, _⟩ := ih₁ (τ := τ₁) hvalid.2
      exact ⟨fun ℓ' => by simp [splitPendingByTy, Val.treeSum, a1 ℓ', b1 ℓ'],
        fun ℓ' τ_ref => by simp [splitPendingByTy, Val.badLoanShrTy, a2 ℓ' τ_ref, b2 ℓ' τ_ref],
        by simp [splitPendingByTy, Val.noStackedLoanShr, a3, b3], rfl⟩
    | _ =>
      exact ⟨fun ℓ' => by simp [splitPendingByTy, Val.treeSum, h0.1 ℓ', h1.1 ℓ'],
        fun ℓ' τ_ref => by simp [splitPendingByTy, Val.badLoanShrTy, h0.2.1 ℓ' τ_ref, h1.2.1 ℓ' τ_ref],
        by simp [splitPendingByTy, Val.noStackedLoanShr, h0.2.2.1, h1.2.2.1], rfl⟩

private theorem valContainsSymB_le_countSym {σ : SymId} {u : Val}
    (h : valContainsSymB σ u = Bool.true) : 1 ≤ u.countSym σ := by
  induction u with
  | symB _ _ => simp [valContainsSymB] at h; simp [Val.countSym, h]
  | pair a b iha ihb =>
    simp only [valContainsSymB, Bool.or_eq_true] at h; simp only [Val.countSym]
    rcases h with ha | hb; have := iha ha; omega; have := ihb hb; omega
  | left a _ iha | right a _ iha | borrowMut _ a iha | loanShr _ a iha =>
    exact iha h
  | _ => cases h

private theorem splitPendingByTy_pipeProjs_props (R : List RegionVar) (v : Val) (τ : Ty) :
    (∀ p ∈ (splitPendingByTy R v τ).2.2,
      (∃ σ τ_s, p = .projBorrows σ τ_s R ∧ valContainsSymB σ v = Bool.true ∧
        (v.countSym σ ≤ 1 → (splitPendingByTy R v τ).1.countSym σ = 0)) ∨
      (∃ ℓ' τ', p = .pendingProjBorrows ℓ' τ' R)) ∧
    ((∀ σ, v.countSym σ ≤ 1) →
      (((splitPendingByTy R v τ).2.2.filter AbsProj.isProjBorrows).map AbsProj.symId).Nodup) := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | sym _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTy]
  | loanMut ℓ_m τ_m =>
    cases τ with
    | refMut ρ' _ =>
      dsimp only [splitPendingByTy]; split
      · refine ⟨fun p hp => ?_, fun _ => by simp [AbsProj.isProjBorrows]⟩
        simp only [List.mem_singleton] at hp; subst hp
        exact .inr ⟨ℓ_m, τ_m, rfl⟩
      · simp
    | _ => simp [splitPendingByTy]
  | symB σ _ =>
    dsimp only [splitPendingByTy]; split
    · refine ⟨fun p hp => ?_, fun _ => by simp [List.filter_cons, AbsProj.isProjBorrows]⟩
      simp only [List.mem_singleton] at hp; subst hp
      exact .inl ⟨σ, τ, rfl, by simp [valContainsSymB], fun _ => by simp [Val.countSym]⟩
    · simp
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ => simpa [splitPendingByTy, valContainsSymB, Val.countSym] using ih τ₀
    | _ => simp [splitPendingByTy]
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ => simpa [splitPendingByTy, valContainsSymB, Val.countSym] using ih τ₁
    | _ => simp [splitPendingByTy]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTy]; split
      · simp
      · obtain ⟨h1, h2⟩ := ih τ'
        refine ⟨fun p hp => ?_, fun hc => h2 fun σ => by simpa [Val.countSym] using hc σ⟩
        rcases h1 p hp with ⟨σ, τ_s, rfl, hcb, hfz⟩ | ⟨ℓ', τ', rfl⟩
        · exact .inl ⟨σ, τ_s, rfl, by simpa [valContainsSymB] using hcb, fun hc => by
            simpa [Val.countSym] using hfz (by simpa [Val.countSym] using hc)⟩
        · exact .inr ⟨ℓ', τ', rfl⟩
    | _ => simp [splitPendingByTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      obtain ⟨h10, h20⟩ := ih₀ τ₀
      obtain ⟨h11, h21⟩ := ih₁ τ₁
      simp only [splitPendingByTy]
      refine ⟨fun p hp => ?_, fun hc => ?_⟩
      · rcases List.mem_append.mp hp with hp₀ | hp₁
        · rcases h10 p hp₀ with ⟨σ, τ_s, rfl, hcb, hfz⟩ | ⟨ℓ', τ', rfl⟩
          · exact .inl ⟨σ, τ_s, rfl, by simp [valContainsSymB, hcb], fun hcv => by
              simp only [Val.countSym] at hcv ⊢
              have hp0 := valContainsSymB_le_countSym hcb
              have hz₁ : v₁.countSym σ = 0 := by omega
              have hle₁ := Val.countSym_le_of_splitPendingByTy_fst R v₁ τ₁ σ
              omega⟩
          · exact .inr ⟨ℓ', τ', rfl⟩
        · rcases h11 p hp₁ with ⟨σ, τ_s, rfl, hcb, hfz⟩ | ⟨ℓ', τ', rfl⟩
          · exact .inl ⟨σ, τ_s, rfl, by simp [valContainsSymB, hcb], fun hcv => by
              simp only [Val.countSym] at hcv ⊢
              have hp1 := valContainsSymB_le_countSym hcb
              have hz₀ : v₀.countSym σ = 0 := by omega
              have hle₀ := Val.countSym_le_of_splitPendingByTy_fst R v₀ τ₀ σ
              omega⟩
          · exact .inr ⟨ℓ', τ', rfl⟩
      · have nd0 := h20 fun σ => by have := hc σ; simp only [Val.countSym] at this; omega
        have nd1 := h21 fun σ => by have := hc σ; simp only [Val.countSym] at this; omega
        rw [List.filter_append, List.map_append, List.nodup_append]
        refine ⟨nd0, nd1, fun σ h0 y h1 heq => ?_⟩
        rw [← heq] at h1
        obtain ⟨p₀, hp₀f, hpeq₀⟩ := List.mem_map.mp h0
        obtain ⟨p₁, hp₁f, hpeq₁⟩ := List.mem_map.mp h1
        have hp₀ := (List.mem_filter.mp hp₀f).1
        have hp₁ := (List.mem_filter.mp hp₁f).1
        rcases h10 p₀ hp₀ with ⟨σ₀, τ₀', rfl, hcb₀, _⟩ | ⟨_, _, rfl⟩
        · rcases h11 p₁ hp₁ with ⟨σ₁, τ₁', rfl, hcb₁, _⟩ | ⟨_, _, rfl⟩
          · have hσ₀ : σ₀ = σ := hpeq₀
            have hσ₁ : σ₁ = σ := hpeq₁
            rw [hσ₀] at hcb₀; rw [hσ₁] at hcb₁
            have := hc σ; simp only [Val.countSym] at this
            have hpos₀ := valContainsSymB_le_countSym hcb₀
            have hpos₁ := valContainsSymB_le_countSym hcb₁
            omega
          · simp [AbsProj.isProjBorrows] at hp₁f
        · simp [AbsProj.isProjBorrows] at hp₀f
    | _ => simp [splitPendingByTy]
where
  Val.countSym_le_of_splitPendingByTy_fst (R : List RegionVar) (u : Val) (τu : Ty) (σ : SymId) :
      (splitPendingByTy R u τu).1.countSym σ ≤ u.countSym σ := by
    induction u generalizing τu with
    | symB _ _ => dsimp [splitPendingByTy]; split <;> simp [Val.countSym]
    | pair a b iha ihb =>
      cases τu with
      | pair τ₀ τ₁ => exact Nat.add_le_add (iha τ₀) (ihb τ₁)
      | _ => simp [splitPendingByTy]
    | left a _ ih =>
      cases τu with
      | sum τ₀ _ => exact ih τ₀
      | _ => simp [splitPendingByTy]
    | right a _ ih =>
      cases τu with
      | sum _ τ₁ => exact ih τ₁
      | _ => simp [splitPendingByTy]
    | borrowMut _ a ih =>
      cases τu with
      | refMut ρ' τ' =>
        dsimp only [splitPendingByTy]; split
        · exact Nat.le_trans (ih _) (by simp [Val.countSym])
        · simpa [Val.countSym] using ih _
      | _ => simp [splitPendingByTy]
    | loanMut _ _ =>
      cases τu with
      | refMut _ _ => dsimp [splitPendingByTy]; split <;> simp [Val.countSym]
      | _ => simp [splitPendingByTy]
    | _ => cases τu <;> simp [splitPendingByTy]

private theorem splitPendingByTy_symWithTy_of_matches {R : List RegionVar} {v : Val} {τ : Ty}
    (hm : SplitPendingSymBMatchesTy v τ = Bool.true) :
    (∀ σ τ_s, valContainsAnySymWithTy (splitPendingByTy R v τ).1 σ τ_s = Bool.true →
      valContainsAnySymWithTy v σ τ_s = Bool.true) ∧
    (∀ σ τ_s, valContainsSymBWithTy (splitPendingByTy R v τ).1 σ τ_s = Bool.true →
      valContainsSymBWithTy v σ τ_s = Bool.true) ∧
    (∀ σ τ_s, valContainsSymWithTy (splitPendingByTy R v τ).1 σ τ_s = Bool.true →
      valContainsSymWithTy v σ τ_s = Bool.true) ∧
    (∀ σ, valContainsSymB σ (splitPendingByTy R v τ).1 = Bool.true →
      valContainsSymB σ v = Bool.true) := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | sym _ _ | ignored _ =>
    cases τ <;> simp [splitPendingByTy]
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ =>
      dsimp [splitPendingByTy]; split <;>
        simp [valContainsAnySymWithTy, valContainsSymBWithTy, valContainsSymWithTy, valContainsSymB]
    | _ => simp [splitPendingByTy]
  | symB σ' τ_old =>
    simp only [SplitPendingSymBMatchesTy, beq_iff_eq] at hm; subst hm
    dsimp only [splitPendingByTy]; split
    · simp [valContainsAnySymWithTy, valContainsSymBWithTy, valContainsSymWithTy, valContainsSymB]
    · simp
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      simp only [SplitPendingSymBMatchesTy] at hm
      obtain ⟨h1, h2, h3, h4⟩ := ih hm
      simp only [splitPendingByTy, valContainsAnySymWithTy, valContainsSymBWithTy,
        valContainsSymWithTy, valContainsSymB]
      exact ⟨h1, h2, h3, h4⟩
    | _ => simp [splitPendingByTy]
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      simp only [SplitPendingSymBMatchesTy] at hm
      obtain ⟨h1, h2, h3, h4⟩ := ih hm
      simp only [splitPendingByTy, valContainsAnySymWithTy, valContainsSymBWithTy,
        valContainsSymWithTy, valContainsSymB]
      exact ⟨h1, h2, h3, h4⟩
    | _ => simp [splitPendingByTy]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingSymBMatchesTy] at hm
      obtain ⟨h1, h2, h3, h4⟩ := ih hm
      dsimp only [splitPendingByTy]; split
      · refine ⟨fun σ τ_s hc => by simpa [valContainsAnySymWithTy] using h1 σ τ_s hc,
          fun σ τ_s hc => by simpa [valContainsSymBWithTy] using h2 σ τ_s hc,
          fun σ τ_s hc => by simpa [valContainsSymWithTy] using h3 σ τ_s hc,
          fun σ hc => by simpa [valContainsSymB] using h4 σ hc⟩
      · exact ⟨fun σ τ_s hc => by simpa [valContainsAnySymWithTy] using h1 σ τ_s hc,
          fun σ τ_s hc => by simpa [valContainsSymBWithTy] using h2 σ τ_s hc,
          fun σ τ_s hc => by simpa [valContainsSymWithTy] using h3 σ τ_s hc,
          fun σ hc => by simpa [valContainsSymB] using h4 σ hc⟩
    | _ => simp [splitPendingByTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingSymBMatchesTy, Bool.and_eq_true] at hm
      obtain ⟨h10, h20, h30, h40⟩ := ih₀ hm.1
      obtain ⟨h11, h21, h31, h41⟩ := ih₁ hm.2
      simp only [splitPendingByTy, valContainsAnySymWithTy, valContainsSymBWithTy,
        valContainsSymWithTy, valContainsSymB, Bool.or_eq_true]
      exact ⟨fun σ τ_s h => h.elim (fun ha => .inl (h10 σ τ_s ha)) (fun hb => .inr (h11 σ τ_s hb)),
        fun σ τ_s h => h.elim (fun ha => .inl (h20 σ τ_s ha)) (fun hb => .inr (h21 σ τ_s hb)),
        fun σ τ_s h => h.elim (fun ha => .inl (h30 σ τ_s ha)) (fun hb => .inr (h31 σ τ_s hb)),
        fun σ h => h.elim (fun ha => .inl (h40 σ ha)) (fun hb => .inr (h41 σ hb))⟩
    | _ => simp [splitPendingByTy]

private theorem state_update_step_exists {Ω Ω' : State} {h : Hole} {δ : ValStep} {w : Val}
    (hupd : Ω.update (.step h δ) w = some Ω') : ∃ w', Ω.update h w' = some Ω' := by
  cases δ <;> simp only [State.update] at hupd <;>
    (split at hupd
     · exact ⟨_, hupd⟩
     · contradiction)

private theorem state_abs_map_absId_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  induction h generalizing Ω Ω' w with
  | id _ => simp [State.update] at hupd; subst hupd; rfl
  | abs aid idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? aid with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd
      · cases hupd; simp only [State.updateAbsVals, List.map_map, Function.comp_def]
        exact List.map_congr_left fun B _ => by split <;> rfl
      · cases hupd
  | step h δ ih =>
    obtain ⟨w', hsub⟩ := state_update_step_exists hupd
    exact ih hsub

private theorem state_abs_map_id_projs_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) := by
  induction h generalizing Ω Ω' w with
  | id _ => simp [State.update] at hupd; subst hupd; rfl
  | abs aid idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? aid with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd
      · cases hupd; simp only [State.updateAbsVals, List.map_map, Function.comp_def]
        exact List.map_congr_left fun B _ => by split <;> rfl
      · cases hupd
  | step h δ ih =>
    obtain ⟨w', hsub⟩ := state_update_step_exists hupd
    exact ih hsub

private theorem state_env_eq_of_update_insideAbs_true {Ω Ω' : State} {h : Hole} {w : Val}
    (hia : h.insideAbs = Bool.true) (hupd : Ω.update h w = some Ω') (id : Ident) :
    Ω' id = Ω id := by
  induction h generalizing Ω Ω' w with
  | id _ => simp [Hole.insideAbs] at hia
  | abs aid idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? aid with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd; split at hupd
      · cases hupd; rfl
      · cases hupd
  | step h δ ih =>
    obtain ⟨w', hsub⟩ := state_update_step_exists hupd
    exact ih hia hsub

private theorem isZeroOf_of_step_update_le {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω) (hle : cnt w ≤ cnt u) :
    IsZeroOf cnt Ω' := by
  obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle_u, heq⟩ := hfalse hin
    have hz₀ : cnt v₀ = 0 := hz.1 id v₀ hv₀
    refine ⟨fun id' v' hg => ?_, by simpa using hz.2⟩
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hg; cases hg; omega
    · rw [State.set_ne _ _ he] at hg; exact hz.1 id' v' hg
  | true =>
    obtain ⟨henv, hle_u, heq⟩ := htrue hin
    have habs_z : absSumCnt cnt Ω.abs = 0 := hz.2
    refine ⟨fun id' v' hg => hz.1 id' v' ?_, by omega⟩
    have : Ω' id' = Ω id' := by simp [State.get?, henv]
    rwa [← this]

private theorem absSumCnt_updateAbs {cnt : Val → Nat} {Ω : State} {aid : AbsId} {A : RegionAbs}
    {vals' : List Val} {projs' : List AbsProj}
    (hpipe : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    absSumCnt cnt (Ω.updateAbs aid vals' projs').abs + listSumCnt cnt A.vals =
      absSumCnt cnt Ω.abs + listSumCnt cnt vals' := by
  have aux : ∀ As : List RegionAbs, As.find? (fun B => B.absId == aid) = some A →
      (As.countP (fun B => B.absId == aid) ≤ 1) →
      absSumCnt cnt (As.map fun B => if B.absId == aid then
          { B with vals := vals', projs := projs' } else B) + listSumCnt cnt A.vals =
        absSumCnt cnt As + listSumCnt cnt vals' := by
    intro As hfind hcnt; induction As with
    | nil => cases hfind
    | cons B Bs ih =>
      by_cases he : (B.absId == aid) = Bool.true
      · have hBA : B = A := by rw [List.find?_cons, he] at hfind; exact Option.some.inj hfind
        subst B; simp only [List.countP_cons, he, ↓reduceIte] at hcnt
        have hzero : ∀ C ∈ Bs, (C.absId == aid) = Bool.false := fun C hC => by
          by_cases hc : (C.absId == aid) = Bool.true
          · exfalso
            have hp : 1 ≤ Bs.countP (fun D => D.absId == aid) := by
              clear hcnt ih hfind; induction Bs with
              | nil => cases hC
              | cons X Xs ihX =>
                rw [List.countP_cons]; rcases List.mem_cons.mp hC with rfl | hx
                · simp [hc]
                · have := ihX hx; split <;> omega
            omega
          · exact Bool.eq_false_iff.mpr hc
        have hmap_id : (Bs.map fun B => if (B.absId == aid) = Bool.true then
            { B with vals := vals', projs := projs' } else B) = Bs := by
          refine Eq.trans ?_ (List.map_id Bs)
          refine List.map_congr_left fun C hC => by simp [hzero C hC]
        simp only [absSumCnt, List.map_cons, he, ↓reduceIte, hmap_id, List.sum_cons]
        omega
      · have hf := Bool.eq_false_iff.mpr he
        rw [List.find?_cons, hf] at hfind
        rw [List.countP_cons, hf] at hcnt
        have ih' := ih hfind (by simpa using hcnt)
        simp only [absSumCnt, List.map_cons, hf, Bool.false_eq_true, ↓reduceIte, List.sum_cons] at ih' ⊢
        omega
  exact aux Ω.abs hpipe huniq

private theorem atMostOneOf_splitPending_bridge {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId : AbsId} {A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb w_rem : Val} {ls_pipe : List Val} {ps_pipe : List AbsProj}
    (hΩ : AtMostOneOf cnt Ω)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan w_rem = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hbot_z : ∀ τ, cnt (.bot τ) = 0)
    (hbor_ge : cnt v_gb ≤ cnt (.borrowMut ℓ v_gb))
    (hsum_le : cnt w_rem + listSumCnt cnt ls_pipe ≤ cnt v_gb + cnt (.loanMut ℓ τ_in))
    (hcases : cnt v_gb = 0 → cnt w_rem ≤ cnt (.loanMut ℓ τ_in) ∧ listSumCnt cnt ls_pipe = 0) :
    AtMostOneOf cnt (Ω₂.updateAbs pipeId (A_pipe.vals ++ ls_pipe) ps_pipe) := by
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
  by_cases hvgb : cnt v_gb = 0
  · obtain ⟨hw_le, hls_z⟩ := hcases hvgb
    have h₁ : AtMostOneOf cnt Ω₁ :=
      hΩ.of_update_le hadd hbor hupd₁ huniq_bor (by rw [hbot_z]; exact Nat.zero_le _)
    have h₂ : AtMostOneOf cnt Ω₂ := h₁.of_update_le hadd hlook₁ hupd₂ huniq₁ hw_le
    have habs_eq : absSumCnt cnt (Ω₂.updateAbs pipeId (A_pipe.vals ++ ls_pipe) ps_pipe).abs =
        absSumCnt cnt Ω₂.abs := by
      have hb := absSumCnt_updateAbs (cnt := cnt) (vals' := A_pipe.vals ++ ls_pipe) (projs' := ps_pipe) hpipe huniqPipe
      rw [listSumCnt_append, hls_z, Nat.add_zero] at hb
      omega
    refine ⟨fun id v hg => h₂.1 id v (by simpa [State.get?, State.updateAbs] using hg),
      fun id₁ id₂ v₁ v₂ hne h1 h2 hp => h₂.2.1 id₁ id₂ v₁ v₂ hne
        (by simpa [State.get?, State.updateAbs] using h1)
        (by simpa [State.get?, State.updateAbs] using h2) hp,
      by rw [habs_eq]; exact h₂.2.2.1,
      fun ⟨⟨id, v, hg, hp⟩, ha⟩ =>
        h₂.2.2.2 ⟨⟨id, v, by simpa [State.get?, State.updateAbs] using hg, hp⟩, by rwa [← habs_eq]⟩⟩
  · have hgb_pos : 1 ≤ cnt v_gb := Nat.pos_of_ne_zero hvgb
    obtain ⟨hf₁, _⟩ := state_update_cnt_balance hadd hbor hupd₁ huniq_bor
    obtain ⟨id₀, v₀, v₀', hv₀, hΩ₁_set, hle₀, heq₀⟩ := hf₁ hnotInAbs
    have hv₀_pos : 1 ≤ cnt v₀ := by omega
    have hv₀_le : cnt v₀ ≤ 1 := hΩ.1 id₀ v₀ hv₀
    have hv₀'_z : cnt v₀' = 0 := by rw [hbot_z] at heq₀; omega
    have henv₁_z : ∀ id' v', Ω₁ id' = some v' → cnt v' = 0 := fun id' v' hg => by
      rw [hΩ₁_set] at hg
      by_cases he : id' = id₀
      · subst he; rw [State.set_self] at hg; cases hg; exact hv₀'_z
      · rw [State.set_ne _ _ he] at hg; exact hΩ.2.1 id₀ id' v₀ v' (Ne.symm he) hv₀ hg hv₀_pos
    have habs_z : absSumCnt cnt Ω.abs = 0 := by
      cases h0 : absSumCnt cnt Ω.abs with
      | zero => rfl
      | succ _ => exfalso; exact hΩ.2.2.2 ⟨⟨id₀, v₀, hv₀, hv₀_pos⟩, by omega⟩
    have habs₁_z : absSumCnt cnt Ω₁.abs = 0 := by rw [hΩ₁_set]; exact habs_z
    obtain ⟨_, ht₂⟩ := state_update_cnt_balance hadd hlook₁ hupd₂ huniq₁
    obtain ⟨henv₂, _, heq₂⟩ := ht₂ hloanAbs
    have hb_out := absSumCnt_updateAbs (cnt := cnt) (vals' := A_pipe.vals ++ ls_pipe) (projs' := ps_pipe) hpipe huniqPipe
    rw [listSumCnt_append] at hb_out
    have habs_out_le : absSumCnt cnt (Ω₂.updateAbs pipeId (A_pipe.vals ++ ls_pipe) ps_pipe).abs ≤ 1 := by
      omega
    have henv_out_z : ∀ id' v', (Ω₂.updateAbs pipeId (A_pipe.vals ++ ls_pipe) ps_pipe) id' = some v' →
        cnt v' = 0 := fun id' v' hg => by
      have hg₁ : Ω₁ id' = some v' := by simpa [State.get?, State.updateAbs, henv₂] using hg
      exact henv₁_z id' v' hg₁
    refine ⟨fun id v hg => by have := henv_out_z id v hg; omega,
      fun _ id₂ _ v₂ _ _ h2 hp => by have := henv_out_z id₂ v₂ h2; omega,
      habs_out_le,
      fun ⟨⟨id, v, hg, hp⟩, _⟩ => by have := henv_out_z id v hg; omega⟩

private theorem isZeroOf_splitPending_bridge {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId : AbsId} {A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb w_rem : Val} {ls_pipe : List Val} {ps_pipe : List AbsProj}
    (hz : IsZeroOf cnt Ω)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan w_rem = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hbot_z : ∀ τ, cnt (.bot τ) = 0)
    (hbor_ge : cnt v_gb ≤ cnt (.borrowMut ℓ v_gb))
    (hw_le : cnt v_gb = 0 → cnt w_rem ≤ cnt (.loanMut ℓ τ_in))
    (hls_z : cnt v_gb = 0 → listSumCnt cnt ls_pipe = 0) :
    IsZeroOf cnt (Ω₂.updateAbs pipeId (A_pipe.vals ++ ls_pipe) ps_pipe) := by
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
  obtain ⟨hf₁, _⟩ := state_update_cnt_balance hadd hbor hupd₁ huniq_bor
  obtain ⟨id₀, v₀, _, hv₀, _, hle₀, _⟩ := hf₁ hnotInAbs
  have hv₀_z : cnt v₀ = 0 := hz.1 id₀ v₀ hv₀
  have hvgb_z : cnt v_gb = 0 := by omega
  have hz₁ : IsZeroOf cnt Ω₁ :=
    isZeroOf_of_step_update_le hadd hz hbor hupd₁ huniq_bor (by rw [hbot_z]; exact Nat.zero_le _)
  have hz₂ : IsZeroOf cnt Ω₂ :=
    isZeroOf_of_step_update_le hadd hz₁ hlook₁ hupd₂ huniq₁ (hw_le hvgb_z)
  have hb_out := absSumCnt_updateAbs (cnt := cnt) (vals' := A_pipe.vals ++ ls_pipe) (projs' := ps_pipe) hpipe huniqPipe
  rw [listSumCnt_append, hls_z hvgb_z, Nat.add_zero] at hb_out
  have habs₂_z : absSumCnt cnt Ω₂.abs = 0 := hz₂.2
  refine ⟨fun id' v' hg => hz₂.1 id' v' (by simpa [State.get?, State.updateAbs] using hg), by omega⟩

private theorem isZeroOf_badBorrowShrResTy_splitPending {ℓ_ref : Loan} {τ_ref : Ty}
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId : AbsId} {A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar} {ps_pipe : List AbsProj}
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hz : IsZeroOf (Val.badBorrowShrResTy ℓ_ref τ_ref) Ω)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId) :
    IsZeroOf (Val.badBorrowShrResTy ℓ_ref τ_ref)
      (Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1) ps_pipe) := by
  have hadd := valHoleAdditive_badBorrowShrResTy ℓ_ref τ_ref
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
  obtain ⟨hf₁, _⟩ := state_update_hole_balance hadd hbor hupd₁ huniq_bor
  obtain ⟨id₀, v₀, _, hv₀, _, hle₀, _⟩ := hf₁ hnotInAbs
  have hv₀_z := hz.1 id₀ v₀ hv₀
  have hvgb_z : v_gb.badBorrowShrResTy ℓ_ref τ_ref = 0 := by
    have : (Val.borrowMut ℓ v_gb).badBorrowShrResTy ℓ_ref τ_ref = v_gb.badBorrowShrResTy ℓ_ref τ_ref := rfl
    omega
  have hcnt := splitPendingByTy_counts_le R_reg v_gb τ_in hvalid
  have hw_z : (splitPendingByTy R_reg v_gb τ_in).1.badBorrowShrResTy ℓ_ref τ_ref = 0 := by
    have := (hcnt.2.2.2.2.2.1 ℓ_ref τ_ref).1; omega
  have hls_z : listSumCnt (Val.badBorrowShrResTy ℓ_ref τ_ref) (splitPendingByTy R_reg v_gb τ_in).2.1 = 0 := by
    simp only [listSumCnt]; rw [list_sum_eq_zero_iff]; intro n hn
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
    exact (hcnt.2.2.2.2.2.1 ℓ_ref τ_ref).2 w hw
  have hz₁ := hz.of_hole_update_le hadd hbor hupd₁ huniq_bor (by simp [Val.badBorrowShrResTy])
  have hz₂ := hz₁.of_hole_update_le hadd hlook₁ hupd₂ huniq₁ (by rw [hw_z]; exact Nat.zero_le _)
  have hb_out := absSumCnt_updateAbs (cnt := Val.badBorrowShrResTy ℓ_ref τ_ref)
    (vals' := A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1) (projs' := ps_pipe) hpipe huniqPipe
  rw [listSumCnt_append, hls_z, Nat.add_zero] at hb_out
  have habs₂_z := hz₂.2
  refine ⟨fun id' v' hg => hz₂.1 id' v' (by simpa [State.get?, State.updateAbs] using hg), by omega⟩

/-- Pure `PartialStateWF` preservation for `ReorgCoreI.splitPendingMutBorrow`.
    Requires `hloanNotInShr : h_loan.insideSharedValue = Bool.false` for `SharedLoansTyped`,
    which holds automatically whenever `Ω.LoanShrClean`. -/
theorem splitPendingMutBorrow_preserves_partialStateWF
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId : AbsId} {A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {pre_p suf_p : List AbsProj}
    (hΩ : PartialStateWF Ω)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hloanNotInShr : h_loan.insideSharedValue = Bool.false) :
    PartialStateWF (Ω₂.updateAbs pipeId
      (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)) := by
  let w_rem := (splitPendingByTy R_reg v_gb τ_in).1
  let ls_pipe := (splitPendingByTy R_reg v_gb τ_in).2.1
  let ps_pipe := pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2
  let Ω_out := Ω₂.updateAbs pipeId (A_pipe.vals ++ ls_pipe) ps_pipe
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
  have ⟨hlm_c, hbm_c, hsym_c, hclm_c, hcbm_c, hbs_c, hws_c⟩ :=
    splitPendingByTy_counts_le R_reg v_gb τ_in hvalid
  have ⟨hfst_ls, hfst_bls, hfst_ns, hfst_out⟩ :=
    splitPendingByTy_fst_no_loanShr_treeSum (R := R_reg) (v := v_gb) (τ := τ_in) hvalid
  have h_all : Ω_out.AllUniqueAbs := by
    unfold State.AllUniqueAbs
    rw [show Ω_out.abs.map RegionAbs.absId = Ω₂.abs.map RegionAbs.absId from
      state_abs_map_absId_updateAbs, state_abs_map_absId_update hupd₂, state_abs_map_absId_update hupd₁]
    exact hΩ.allUniqueAbs
  have h_noMixed : Ω_out.NoMixedLoans := fun ℓ' hshr => by
    have hshr_Ω : Ω.containsLoanShr ℓ' := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      have hany₂ : Ω₂.AnyValTree (fLoanShr ℓ') := by
        rcases hshr with hE | ⟨B, hB, u, hu, hpos⟩
        · exact .inl hE
        · simp only [Ω_out, State.updateAbs, List.mem_map] at hB
          obtain ⟨B₀, hB₀, rfl⟩ := hB
          by_cases hBe : (B₀.absId == pipeId) = Bool.true
          · simp only [hBe, ↓reduceIte] at hu
            rcases List.mem_append.mp hu with hu₀ | hu_ls
            · exact .inr ⟨A_pipe, List.mem_of_find?_eq_some hpipe, u, hu₀, hpos⟩
            · have hz_u := (hws_c u hu_ls).2.2.1 ℓ'; omega
          · simp only [hBe, Bool.false_eq_true, ↓reduceIte] at hu
            exact .inr ⟨B₀, hB₀, u, hu, hpos⟩
      rcases State.AnyValTree.of_update hupd₂ hany₂ with hany₁ | hw_pos
      · rcases State.AnyValTree.of_update hupd₁ hany₁ with hany₀ | hb_pos
        · exact hany₀
        · simp [Val.treeSum, fLoanShr] at hb_pos
      · have hz_w := hfst_ls ℓ'; omega
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
    refine ⟨fun hlm' => hlm ?_, fun hbm' => hbm ?_⟩
    · have hz_lm := isZeroOf_splitPending_bridge (ps_pipe := ps_pipe) (valStepAdditive_countLoanMut ℓ')
        (isZeroOf_countLoanMut_iff.mpr hlm) hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂ hpipe
        huniqLoan huniqPipe (fun _ => rfl) (by simp [Val.countLoanMut])
        (fun hv => by have := (hclm_c ℓ').1; rw [hv] at this; exact Nat.le_trans this (Nat.zero_le _))
        (fun _ => by
          simp only [listSumCnt]; rw [list_sum_eq_zero_iff]; intro x hx
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact (hclm_c ℓ').2 w hw)
      exact Classical.byContradiction fun _ => isZeroOf_countLoanMut_iff.mp hz_lm hlm'
    · have hz_bm := isZeroOf_splitPending_bridge (ps_pipe := ps_pipe) (valStepAdditive_countBorrowMut ℓ')
        (isZeroOf_countBorrowMut_iff.mpr hbm) hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂ hpipe
        huniqLoan huniqPipe (fun _ => rfl) (by simp only [Val.countBorrowMut]; split <;> omega)
        (fun hv => by
          have h := hcbm_c ℓ'
          have : w_rem.countBorrowMut ℓ' = 0 := by
            change (splitPendingByTy R_reg v_gb τ_in).1.countBorrowMut ℓ' = 0; omega
          rw [this]; exact Nat.zero_le _)
        (fun hv => by
          have h := hcbm_c ℓ'
          change listSumCnt (Val.countBorrowMut ℓ') (splitPendingByTy R_reg v_gb τ_in).2.1 = 0
          omega)
      exact Classical.byContradiction fun _ => isZeroOf_countBorrowMut_iff.mp hz_bm hbm'
  have h_sym : Ω_out.UniqueSym := fun σ => (atMostOneSym_iff).mpr <|
    atMostOneOf_splitPending_bridge (valStepAdditive_countSym σ)
      ((atMostOneSym_iff).mp (hΩ.uniqueSym σ))
      hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂ hpipe huniqLoan huniqPipe
      (fun _ => rfl) (by simp [Val.countSym])
      (by
        have h1 := (hsym_c σ).1
        have h2 : listSumCnt (Val.countSym σ) ls_pipe = 0 := by
          simp only [listSumCnt]; rw [list_sum_eq_zero_iff]; intro x hx
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact (hsym_c σ).2 w hw
        change (splitPendingByTy R_reg v_gb τ_in).1.countSym σ + listSumCnt (Val.countSym σ) ls_pipe ≤
          v_gb.countSym σ + (Val.loanMut ℓ τ_in).countSym σ
        omega)
      (fun hv => by
        refine ⟨Nat.le_trans (by rw [← hv]; exact (hsym_c σ).1) (Nat.zero_le _), ?_⟩
        simp only [listSumCnt]; rw [list_sum_eq_zero_iff]; intro x hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact (hsym_c σ).2 w hw)
  have h_lm : Ω_out.UniqueLoanMut := fun ℓ' => (atMostOneLoanMut_iff).mpr <|
    atMostOneOf_splitPending_bridge (valStepAdditive_countLoanMut ℓ')
      ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ'))
      hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂ hpipe huniqLoan huniqPipe
      (fun _ => rfl) (by simp [Val.countLoanMut])
      (by
        have h1 := (hclm_c ℓ').1
        have h2 : listSumCnt (Val.countLoanMut ℓ') ls_pipe = 0 := by
          simp only [listSumCnt]; rw [list_sum_eq_zero_iff]; intro x hx
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact (hclm_c ℓ').2 w hw
        change (splitPendingByTy R_reg v_gb τ_in).1.countLoanMut ℓ' + listSumCnt (Val.countLoanMut ℓ') ls_pipe ≤
          v_gb.countLoanMut ℓ' + (Val.loanMut ℓ τ_in).countLoanMut ℓ'
        omega)
      (fun hv => by
        refine ⟨Nat.le_trans (by rw [← hv]; exact (hclm_c ℓ').1) (Nat.zero_le _), ?_⟩
        simp only [listSumCnt]; rw [list_sum_eq_zero_iff]; intro x hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact (hclm_c ℓ').2 w hw)
  have h_bm : Ω_out.UniqueBorrowMut := fun ℓ' => (atMostOneBorrowMut_iff).mpr <|
    atMostOneOf_splitPending_bridge (valStepAdditive_countBorrowMut ℓ')
      ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ'))
      hloan hloanAbs hbor hnotInAbs hupd₁ hupd₂ hpipe huniqLoan huniqPipe
      (fun _ => rfl) (by simp only [Val.countBorrowMut]; split <;> omega)
      (by
        have := hcbm_c ℓ'
        change (splitPendingByTy R_reg v_gb τ_in).1.countBorrowMut ℓ' +
            listSumCnt (Val.countBorrowMut ℓ') (splitPendingByTy R_reg v_gb τ_in).2.1 ≤
          v_gb.countBorrowMut ℓ' + (Val.loanMut ℓ τ_in).countBorrowMut ℓ'
        omega)
      (fun hv => by
        have := hcbm_c ℓ'
        change (splitPendingByTy R_reg v_gb τ_in).1.countBorrowMut ℓ' ≤ (Val.loanMut ℓ τ_in).countBorrowMut ℓ' ∧
          listSumCnt (Val.countBorrowMut ℓ') (splitPendingByTy R_reg v_gb τ_in).2.1 = 0
        exact ⟨by omega, by omega⟩)
  have h_ns : Ω_out.NoStackedLoanShr := by
    have hns₁ : Ω₁.NoStackedLoanShr := hΩ.noStackedLoanShr.of_update hupd₁ rfl (Or.inl rfl)
    have hns₂ : Ω₂.NoStackedLoanShr := hns₁.of_update hupd₂ hfst_ns (Or.inl hfst_out)
    refine ⟨fun id v hg => hns₂.1 id v (by simpa [Ω_out, State.get?, State.updateAbs] using hg), fun B hB v hv => ?_⟩
    simp only [Ω_out, State.updateAbs, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    by_cases hBe : (B₀.absId == pipeId) = Bool.true
    · simp only [hBe, ↓reduceIte] at hv
      rcases List.mem_append.mp hv with hv₀ | hv_ls
      · exact hns₂.2 A_pipe (List.mem_of_find?_eq_some hpipe) v hv₀
      · exact (hws_c v hv_ls).1
    · simp only [hBe, Bool.false_eq_true, ↓reduceIte] at hv
      exact hns₂.2 B₀ hB₀ v hv
  have h_env : Ω_out.EnvIsEnvVal := by
    have he₁ : Ω₁.EnvIsEnvVal := hΩ.envIsEnvVal.of_update hupd₁ (fun _ => rfl)
    have he₂ : Ω₂.EnvIsEnvVal := he₁.of_update hupd₂ (fun hfa => by rw [hloanAbs] at hfa; cases hfa)
    intro id v hg; exact he₂ id v (by simpa [Ω_out, State.get?, State.updateAbs] using hg)
  have h_slt : Ω_out.SharedLoansTyped := fun ℓ' => by
    obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
    have hns_bor := insideSharedValue_of_insideBorrowedValue_false hnotInBor
    have hzl₁ := isZeroOf_badLoanShrTy_of_update_le hzl hbor hupd₁ huniq_bor
      (Or.inl hns_bor) (by simp [Val.badLoanShrTy])
    have hzl₂ := isZeroOf_badLoanShrTy_of_update_le hzl₁ hlook₁ hupd₂ huniq₁
      (Or.inl hloanNotInShr) (by rw [hfst_bls ℓ' τ_ref]; exact Nat.zero_le _)
    have hzl_out : IsZeroOf (Val.badLoanShrTy ℓ' τ_ref) Ω_out := by
      have hb_out := absSumCnt_updateAbs (cnt := Val.badLoanShrTy ℓ' τ_ref)
        (vals' := A_pipe.vals ++ ls_pipe) (projs' := ps_pipe) hpipe huniqPipe
      have hls_z : listSumCnt (Val.badLoanShrTy ℓ' τ_ref) ls_pipe = 0 := by
        simp only [listSumCnt]; rw [list_sum_eq_zero_iff]; intro x hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact (hws_c w hw).2.2.2 ℓ' τ_ref
      rw [listSumCnt_append, hls_z, Nat.add_zero] at hb_out
      have h2 := hzl₂.2
      dsimp only [Ω_out]
      exact ⟨fun id' v' hg => hzl₂.1 id' v' (by simpa [State.get?, State.updateAbs] using hg), by omega⟩
    exact ⟨τ_ref, hzl_out, isZeroOf_badBorrowShrResTy_splitPending hvalid hzb hloan hloanAbs hbor hnotInAbs
      hupd₁ hupd₂ hpipe huniqLoan huniqPipe⟩
  exact ⟨h_all, h_noMixed, h_sym, h_lm, h_bm, h_ns, h_env, h_slt⟩
where
  state_abs_map_absId_updateAbs {Ω : State} {aid : AbsId} {vs : List Val} {ps : List AbsProj} :
      (Ω.updateAbs aid vs ps).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
    simp only [State.updateAbs, List.map_map, Function.comp_def]
    exact List.map_congr_left fun B _ => by split <;> rfl
  isZeroOf_countLoanMut_iff {Ω : State} {ℓ : Loan} :
      IsZeroOf (Val.countLoanMut ℓ) Ω ↔ ¬ Ω.containsLoanMut ℓ :=
    isZeroOf_iff_not_exists (fun _ => Val.containsLoanMut_iff_countLoanMut_pos)

private theorem mem_le_listSumCnt {cnt : Val → Nat} {w : Val} {vs : List Val}
    (hw : w ∈ vs) : cnt w ≤ listSumCnt cnt vs := by
  induction vs with
  | nil => cases hw
  | cons z zs ih =>
    simp only [listSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hw with rfl | hmem
    · omega
    · have := ih hmem; dsimp only [listSumCnt] at this; omega

private theorem mem_le_absSumCnt {cnt : Val → Nat} {A : RegionAbs} {As : List RegionAbs}
    (hA : A ∈ As) : listSumCnt cnt A.vals ≤ absSumCnt cnt As := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [absSumCnt, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hA with rfl | hmem
    · omega
    · have := ih hmem; dsimp only [absSumCnt] at this; omega

private theorem val_activeLoansMutData_nodup_of_unique {v : Val}
    (huniq : ∀ ℓ', v.countLoanMut ℓ' ≤ 1) :
    (v.activeLoansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup ∧
      ∀ p ∈ v.activeLoansMutData, 1 ≤ v.countLoanMut p.1 := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    exact ⟨.nil, fun _ h => by cases h⟩
  | loanMut ℓ τ =>
    exact ⟨by simp [Val.activeLoansMutData], fun p hp => by
      simp only [Val.activeLoansMutData, List.mem_singleton] at hp; subst hp; simp [Val.countLoanMut]⟩
  | left w _ ih | right w _ ih | borrowMut _ w ih | loanShr _ w ih =>
    exact ih huniq
  | pair v₀ v₁ ih₀ ih₁ =>
    have hu0 : ∀ ℓ', v₀.countLoanMut ℓ' ≤ 1 := fun ℓ' => by have := huniq ℓ'; simp [Val.countLoanMut] at this; omega
    have hu1 : ∀ ℓ', v₁.countLoanMut ℓ' ≤ 1 := fun ℓ' => by have := huniq ℓ'; simp [Val.countLoanMut] at this; omega
    obtain ⟨nd0, hm0⟩ := ih₀ hu0
    obtain ⟨nd1, hm1⟩ := ih₁ hu1
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [Val.activeLoansMutData, List.map_append, List.nodup_append]
      refine ⟨nd0, nd1, fun k hk0 y hk1 heq => ?_⟩
      rw [← heq] at hk1
      obtain ⟨⟨ℓ₀, τ₀⟩, h0, rfl⟩ := List.mem_map.mp hk0
      obtain ⟨⟨ℓ₁, τ₁⟩, h1, hkeq⟩ := List.mem_map.mp hk1
      injection hkeq with hkey _; injection hkey with hℓ; subst hℓ
      have := huniq ℓ₁; have := hm0 _ h0; have := hm1 _ h1
      simp only [Val.countLoanMut] at *; omega
    · rcases List.mem_append.mp hp with h | h
      · have := hm0 p h; simp only [Val.countLoanMut]; omega
      · have := hm1 p h; simp only [Val.countLoanMut]; omega

private theorem loansMutData_slot_nodup_of_unique {vs : List Val}
    (huniq : ∀ ℓ', listSumCnt (Val.countLoanMut ℓ') vs ≤ 1) :
    ((vs.flatMap Val.activeLoansMutData).map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup := by
  induction vs with
  | nil => exact .nil
  | cons v vs' ih =>
    have hu_v : ∀ ℓ', v.countLoanMut ℓ' ≤ 1 := fun ℓ' => by
      have := huniq ℓ'; simp only [listSumCnt, List.map_cons, List.sum_cons] at this; omega
    have hu_vs : ∀ ℓ', listSumCnt (Val.countLoanMut ℓ') vs' ≤ 1 := fun ℓ' => by
      have := huniq ℓ'; simp only [listSumCnt, List.map_cons, List.sum_cons] at this
      dsimp only [listSumCnt]; omega
    obtain ⟨nd_v, hm_v⟩ := val_activeLoansMutData_nodup_of_unique hu_v
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨nd_v, ih hu_vs, fun k hk0 y hk1 heq => ?_⟩
    rw [← heq] at hk1
    obtain ⟨⟨ℓ₀, τ₀⟩, h0, rfl⟩ := List.mem_map.mp hk0
    obtain ⟨⟨ℓ₁, τ₁⟩, h1, hkeq⟩ := List.mem_map.mp hk1
    injection hkeq with hkey _; injection hkey with hℓ; subst hℓ
    obtain ⟨w, hw, hw1⟩ := List.mem_flatMap.mp h1
    have hu_w : ∀ ℓ', w.countLoanMut ℓ' ≤ 1 := fun ℓ' =>
      Nat.le_trans (mem_le_listSumCnt hw) (hu_vs ℓ')
    have hm1 := (val_activeLoansMutData_nodup_of_unique hu_w).2 _ hw1
    have hsum_w : 1 ≤ listSumCnt (Val.countLoanMut ℓ₁) vs' := Nat.le_trans hm1 (mem_le_listSumCnt hw)
    have hsum_full := huniq ℓ₁
    simp only [listSumCnt, List.map_cons, List.sum_cons] at hsum_full
    have hmv := hm_v _ h0; dsimp only at hmv hm1
    have hsw' : listSumCnt (Val.countLoanMut ℓ₁) vs' = (List.map (Val.countLoanMut ℓ₁) vs').sum := rfl
    omega

private theorem val_activeBorrowsMutData_nodup_of_unique {v : Val}
    (huniq : ∀ ℓ', v.countBorrowMut ℓ' ≤ 1) :
    (v.activeBorrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup ∧
      ∀ p ∈ v.activeBorrowsMutData, 1 ≤ v.countBorrowMut p.1 := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    exact ⟨.nil, fun _ h => by cases h⟩
  | left w _ ih | right w _ ih | loanShr _ w ih =>
    exact ih huniq
  | borrowMut ℓ w _ =>
    exact ⟨by simp [Val.activeBorrowsMutData], fun p hp => by
      simp only [Val.activeBorrowsMutData, List.mem_singleton] at hp; subst hp
      simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte]; omega⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    have hu0 : ∀ ℓ', v₀.countBorrowMut ℓ' ≤ 1 := fun ℓ' => by have := huniq ℓ'; simp [Val.countBorrowMut] at this; omega
    have hu1 : ∀ ℓ', v₁.countBorrowMut ℓ' ≤ 1 := fun ℓ' => by have := huniq ℓ'; simp [Val.countBorrowMut] at this; omega
    obtain ⟨nd0, hm0⟩ := ih₀ hu0
    obtain ⟨nd1, hm1⟩ := ih₁ hu1
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [Val.activeBorrowsMutData, List.map_append, List.nodup_append]
      refine ⟨nd0, nd1, fun k hk0 y hk1 heq => ?_⟩
      rw [← heq] at hk1
      obtain ⟨⟨ℓ₀, τ₀⟩, h0, rfl⟩ := List.mem_map.mp hk0
      obtain ⟨⟨ℓ₁, τ₁⟩, h1, hkeq⟩ := List.mem_map.mp hk1
      injection hkeq with hkey _; injection hkey with hℓ; subst hℓ
      have := huniq ℓ₁; have := hm0 _ h0; have := hm1 _ h1
      simp only [Val.countBorrowMut] at *; omega
    · rcases List.mem_append.mp hp with h | h
      · have := hm0 p h; simp only [Val.countBorrowMut]; omega
      · have := hm1 p h; simp only [Val.countBorrowMut]; omega

private theorem borrowsMutData_slot_nodup_of_unique {vs : List Val}
    (huniq : ∀ ℓ', listSumCnt (Val.countBorrowMut ℓ') vs ≤ 1) :
    ((vs.flatMap Val.activeBorrowsMutData).map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup := by
  induction vs with
  | nil => exact .nil
  | cons v vs' ih =>
    have hu_v : ∀ ℓ', v.countBorrowMut ℓ' ≤ 1 := fun ℓ' => by
      have := huniq ℓ'; simp only [listSumCnt, List.map_cons, List.sum_cons] at this; omega
    have hu_vs : ∀ ℓ', listSumCnt (Val.countBorrowMut ℓ') vs' ≤ 1 := fun ℓ' => by
      have := huniq ℓ'; simp only [listSumCnt, List.map_cons, List.sum_cons] at this
      dsimp only [listSumCnt]; omega
    obtain ⟨nd_v, hm_v⟩ := val_activeBorrowsMutData_nodup_of_unique hu_v
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨nd_v, ih hu_vs, fun k hk0 y hk1 heq => ?_⟩
    rw [← heq] at hk1
    obtain ⟨⟨ℓ₀, τ₀⟩, h0, rfl⟩ := List.mem_map.mp hk0
    obtain ⟨⟨ℓ₁, τ₁⟩, h1, hkeq⟩ := List.mem_map.mp hk1
    injection hkeq with hkey _; injection hkey with hℓ; subst hℓ
    obtain ⟨w, hw, hw1⟩ := List.mem_flatMap.mp h1
    have hu_w : ∀ ℓ', w.countBorrowMut ℓ' ≤ 1 := fun ℓ' =>
      Nat.le_trans (mem_le_listSumCnt hw) (hu_vs ℓ')
    have hm1 := (val_activeBorrowsMutData_nodup_of_unique hu_w).2 _ hw1
    have hsum_w : 1 ≤ listSumCnt (Val.countBorrowMut ℓ₁) vs' := Nat.le_trans hm1 (mem_le_listSumCnt hw)
    have hsum_full := huniq ℓ₁
    simp only [listSumCnt, List.map_cons, List.sum_cons] at hsum_full
    have hmv := hm_v _ h0; dsimp only at hmv hm1
    have hsw' : listSumCnt (Val.countBorrowMut ℓ₁) vs' = (List.map (Val.countBorrowMut ℓ₁) vs').sum := rfl
    omega

private theorem splitPending_stateContainsPred {P : Val → Bool}
    (hpair : ∀ a b, P (.pair a b) = (P a || P b))
    (hleft : ∀ a τ, P (.left a τ) = P a)
    (hright : ∀ a τ, P (.right a τ) = P a)
    (hborM : ∀ ℓ a, P (.borrowMut ℓ a) = P a)
    (hshr : ∀ ℓ a, P (.loanShr ℓ a) = P a)
    (hbot : ∀ τ, P (.bot τ) = Bool.false)
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId : AbsId} {A_pipe : RegionAbs}
    {ℓ : Loan} {v_gb w_rem : Val} {ls_pipe : List Val} {ps_pipe : List AbsProj}
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan w_rem = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (hw_rem : P w_rem = Bool.true → P v_gb = Bool.true)
    (hls : ∀ w ∈ ls_pipe, P w = Bool.false) :
    ((∃ id v, (Ω₂.updateAbs pipeId (A_pipe.vals ++ ls_pipe) ps_pipe) id = some v ∧ P v = Bool.true) ∨
     (∃ B ∈ (Ω₂.updateAbs pipeId (A_pipe.vals ++ ls_pipe) ps_pipe).abs, ∃ v ∈ B.vals, P v = Bool.true)) →
    ((∃ id v, Ω id = some v ∧ P v = Bool.true) ∨
     (∃ B ∈ Ω.abs, ∃ v ∈ B.vals, P v = Bool.true)) := by
  have hlook_imp : ∀ {Ω₀ : State} {h : Hole} {u : Val},
      Ω₀.lookup h = some u → P u = Bool.true →
      (∃ id v, Ω₀ id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ Ω₀.abs, ∃ v ∈ B.vals, P v = Bool.true) := by
    intro Ω₀ h; induction h with
    | id i => intro u hl hp; exact .inl ⟨i, u, hl, hp⟩
    | abs aid idx =>
      intro u hl hp; simp only [State.lookup] at hl
      cases hf : Ω₀.findAbs? aid with
      | none => simp [hf] at hl
      | some A =>
        simp only [hf] at hl
        exact .inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hl, hp⟩
    | step h δ ih =>
      intro u hl hp
      cases δ with
      | fst =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hpair, hp])
      | snd =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hpair, hp])
      | left =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hleft, hp])
      | right =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hright, hp])
      | borrowMut =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hborM, hp])
      | loanShr =>
        simp only [State.lookup] at hl
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hl
        | some z => cases z <;> simp [hm] at hl; subst hl; exact ih hm (by simp [hshr, hp])
  have hupd_imp : ∀ {Ω₀ Ω' : State} {h : Hole} {w : Val},
      Ω₀.update h w = some Ω' →
      ((∃ id v, Ω' id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ Ω'.abs, ∃ v ∈ B.vals, P v = Bool.true)) →
      ((∃ id v, Ω₀ id = some v ∧ P v = Bool.true) ∨ (∃ B ∈ Ω₀.abs, ∃ v ∈ B.vals, P v = Bool.true)) ∨
        P w = Bool.true := by
    intro Ω₀ Ω' h; induction h generalizing Ω' with
    | id i =>
      intro w hu hst; simp only [State.update, Option.some.injEq] at hu; subst hu
      rcases hst with ⟨id', v, hg, hp⟩ | habs
      · by_cases he : id' = i
        · subst he; rw [State.set_self] at hg; cases hg; exact .inr hp
        · rw [State.set_ne _ _ he] at hg; exact .inl (.inl ⟨id', v, hg, hp⟩)
      · exact .inl (.inr habs)
    | abs aid idx =>
      intro w hu hst; simp only [State.update] at hu
      cases hf : Ω₀.findAbs? aid with
      | none => simp [hf] at hu
      | some A₀ =>
        simp only [hf] at hu; split at hu <;> try contradiction
        cases hu
        rcases hst with henv | ⟨B', hB', v, hv, hp⟩
        · exact .inl (.inl henv)
        · simp only [State.updateAbsVals, List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          by_cases hBe : (B.absId == aid) = Bool.true
          · simp only [hBe, ↓reduceIte] at hv
            rcases List.mem_or_eq_of_mem_set hv with hm₀ | rfl
            · exact .inl (.inr ⟨A₀, List.mem_of_find?_eq_some hf, v, hm₀, hp⟩)
            · exact .inr hp
          · simp only [hBe, Bool.false_eq_true, ↓reduceIte] at hv
            exact .inl (.inr ⟨B, hB, v, hv, hp⟩)
    | step h δ ih =>
      intro w hu hst
      cases δ with
      | fst =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · rw [hpair, Bool.or_eq_true] at hp
            rcases hp with hpw | hpb
            · exact .inr hpw
            · exact .inl (hlook_imp hm (by simp [hpair, hpb]))
      | snd =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · rw [hpair, Bool.or_eq_true] at hp
            rcases hp with hpa | hpw
            · exact .inl (hlook_imp hm (by simp [hpair, hpa]))
            · exact .inr hpw
      | left =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · exact .inr (by rwa [hleft] at hp)
      | right =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · exact .inr (by rwa [hright] at hp)
      | borrowMut =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · exact .inr (by rwa [hborM] at hp)
      | loanShr =>
        simp only [State.update] at hu
        cases hm : Ω₀.lookup h with
        | none => simp [hm] at hu
        | some z =>
          cases z <;> simp [hm] at hu
          rcases ih hu hst with h₀ | hp
          · exact .inl h₀
          · exact .inr (by rwa [hshr] at hp)
  intro hst
  have h2 : (∃ id v, Ω₂ id = some v ∧ P v = Bool.true) ∨
      (∃ B ∈ Ω₂.abs, ∃ v ∈ B.vals, P v = Bool.true) := by
    rcases hst with ⟨id, v, hg, hp⟩ | ⟨B, hB, v, hv, hp⟩
    · exact .inl ⟨id, v, by simpa [State.get?, State.updateAbs] using hg, hp⟩
    · simp only [State.updateAbs, List.mem_map] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      by_cases hBe : (B₀.absId == pipeId) = Bool.true
      · simp only [hBe, ↓reduceIte] at hv
        rcases List.mem_append.mp hv with hv₀ | hv_ls
        · exact .inr ⟨A_pipe, List.mem_of_find?_eq_some hpipe, v, hv₀, hp⟩
        · exact absurd hp (by rw [hls v hv_ls]; decide)
      · simp only [hBe, Bool.false_eq_true, ↓reduceIte] at hv
        exact .inr ⟨B₀, hB₀, v, hv, hp⟩
  rcases hupd_imp hupd₂ h2 with h1 | hw
  · rcases hupd_imp hupd₁ h1 with h0 | hbot_t
    · exact h0
    · rw [hbot] at hbot_t; cases hbot_t
  · exact hlook_imp hbor (by rw [hborM]; exact hw_rem hw)

private theorem stateContainsSymB_of_lookup_aux {Ω : State} {h : Hole} {u : Val} {σ : SymId}
    (hlook : Ω.lookup h = some u) (hc : valContainsSymB σ u = Bool.true) :
    (∃ id v, Ω id = some v ∧ valContainsSymB σ v = Bool.true) ∨
    (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, valContainsSymB σ v = Bool.true) := by
  induction h generalizing u with
  | id i => exact .inl ⟨i, u, hlook, hc⟩
  | abs aid idx =>
    simp only [State.lookup] at hlook
    cases hf : Ω.findAbs? aid with
    | none => simp [hf] at hlook
    | some A =>
      simp only [hf] at hlook
      exact .inr ⟨A, List.mem_of_find?_eq_some hf, u, List.mem_of_getElem? hlook, hc⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      rename_i hm; cases hlook
      exact ih hm (by simp [valContainsSymB, hc])

private theorem projBorrows_filterMap_nodup {ps : List AbsProj}
    (hnd : (ps.map AbsProj.symId).Nodup)
    (honly : ∀ p ∈ ps, ∃ σ τ_s R, p = .projBorrows σ τ_s R) :
    (ps.filterMap AbsProj.projBorrowsSlotData?).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.filterMap_cons]
    have hrest := ih hnd.2 (fun q hq => honly q (.tail _ hq))
    cases hp : p.projBorrowsSlotData? with
    | none => exact hrest
    | some k =>
      rw [List.nodup_cons]; refine ⟨fun hk => hnd.1 ?_, hrest⟩
      obtain ⟨q, hq, hqk⟩ := List.mem_filterMap.mp hk
      obtain ⟨σ_p, τ_p, R_p, rfl⟩ := honly p (.head _)
      obtain ⟨σ_q, τ_q, R_q, rfl⟩ := honly q (.tail _ hq)
      simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hp hqk
      obtain ⟨_, _, rfl⟩ := hp; obtain ⟨_, _, heq⟩ := hqk
      injection heq with hkey _; injection hkey with hσ _
      exact List.mem_map.mpr ⟨.projBorrows σ_q τ_q R_q, hq, hσ⟩

/-- `StateProjWF` preservation for `ReorgCoreI.splitPendingMutBorrow`.
    Requires `hsplitTy : SplitPendingSymBMatchesTy v_gb τ_in = Bool.true` so that
    `splitPendingByTy` preserves type consistency of retained `.symB σ τ` leaves. -/
theorem splitPendingMutBorrow_preserves_stateProjWF
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId : AbsId} {A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {pre_p suf_p : List AbsProj}
    (hall : Ω.AllUniqueAbs) (husym : Ω.UniqueSym)
    (hproj : StateProjWF Ω)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hulm_out : (Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).UniqueLoanMut)
    (hubm_out : (Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).UniqueBorrowMut)
    (hsplitTy : SplitPendingSymBMatchesTy v_gb τ_in = Bool.true) :
    StateProjWF (Ω₂.updateAbs pipeId
      (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)) := by
  let res := splitPendingByTy R_reg v_gb τ_in
  let w_rem := res.1
  let ls_pipe := res.2.1
  let ps_pipe := res.2.2
  let newProjs := pre_p ++ suf_p ++ ps_pipe
  let Ω_out := Ω₂.updateAbs pipeId (A_pipe.vals ++ ls_pipe) newProjs
  have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
  have hcnt := splitPendingByTy_counts_le R_reg v_gb τ_in hvalid
  have hpp := splitPendingByTy_pipeProjs_props R_reg v_gb τ_in
  have hsw := splitPendingByTy_symWithTy_of_matches (R := R_reg) hsplitTy
  have hpipe_id : A_pipe.absId = pipeId :=
    eq_of_beq (List.find?_some (p := fun B : RegionAbs => B.absId == pipeId) hpipe)
  have hmap_id_projs : Ω₂.abs.map (fun B => (B.absId, B.projs)) =
      Ω.abs.map (fun B => (B.absId, B.projs)) := by
    rw [state_abs_map_id_projs_update hupd₂, state_abs_map_id_projs_update hupd₁]
  have hpre_Ω : ∀ B₀ ∈ Ω₂.abs, ∃ B_org ∈ Ω.abs, B_org.absId = B₀.absId ∧ B_org.projs = B₀.projs := by
    intro B₀ hB₀
    have hmem : (B₀.absId, B₀.projs) ∈ Ω.abs.map (fun B => (B.absId, B.projs)) := by
      rw [← hmap_id_projs]; exact List.mem_map_of_mem hB₀
    obtain ⟨B_org, hB_org, hpair⟩ := List.mem_map.mp hmem
    injection hpair with h1 h2
    exact ⟨B_org, hB_org, h1, h2⟩
  obtain ⟨A_pipe₀, hA_pipe₀, hA₀_id, hA₀_projs⟩ := hpre_Ω A_pipe (List.mem_of_find?_eq_some hpipe)
  have hpre_out : ∀ B ∈ Ω_out.abs, ∃ B_org ∈ Ω.abs,
      B_org.absId = B.absId ∧
      (B.projs = B_org.projs ∨ (B.absId = pipeId ∧ B.projs = newProjs ∧ B_org = A_pipe₀)) := by
    intro B hB
    simp only [Ω_out, State.updateAbs, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    by_cases hBe : (B₀.absId == pipeId) = Bool.true
    · have hB₀_eq := eq_of_find?_of_countP_le_one hpipe huniqPipe hB₀ hBe
      subst hB₀_eq
      exact ⟨A_pipe₀, hA_pipe₀, by simp [hpipe_id, hA₀_id],
        Or.inr ⟨by simp [hpipe_id], by simp [hBe], rfl⟩⟩
    · obtain ⟨B_org, hB_org, hid, hpr⟩ := hpre_Ω B₀ hB₀
      exact ⟨B_org, hB_org, by simp [hBe, hid], Or.inl (by simp [hBe, hpr])⟩
  have hls_not_sym : ∀ σ {w}, w ∈ ls_pipe → w.countSym σ = 0 := fun σ w hw => (hcnt.2.2.1 σ).2 w hw
  have hsymB_sub : ∀ {σ}, σ ∈ stateValSymBs Ω_out → σ ∈ stateValSymBs Ω := fun {σ} hm => by
    rw [mem_stateValSymBs_iff] at hm ⊢
    dsimp only [Ω_out] at hm
    exact splitPending_stateContainsPred (P := valContainsSymB σ)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) hbor hupd₁ hupd₂ hpipe (hsw.2.2.2 σ)
      (fun w hw => by
        cases hc : valContainsSymB σ w with
        | false => rfl
        | true => have := valContainsSymB_le_countSym hc; have := hls_not_sym σ hw; omega)
      hm
  have hanySym_sub : ∀ {σ τ}, stateContainsAnySymWithTy Ω_out σ τ → stateContainsAnySymWithTy Ω σ τ :=
    fun {σ τ} hm => by
      dsimp only [Ω_out, stateContainsAnySymWithTy] at hm
      exact splitPending_stateContainsPred (P := fun v => valContainsAnySymWithTy v σ τ)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) hbor hupd₁ hupd₂ hpipe (hsw.1 σ τ)
        (fun w hw => by
          cases hc : valContainsAnySymWithTy w σ τ with
          | false => rfl
          | true =>
            have hpos := valCountSym_pos_of_valContainsAnySymWithTy hc
            have := hls_not_sym σ hw; omega)
        hm
  have hsymBWithTy_sub : ∀ {σ τ}, stateContainsSymBWithTy Ω_out σ τ → stateContainsSymBWithTy Ω σ τ :=
    fun {σ τ} hm => by
      dsimp only [Ω_out, stateContainsSymBWithTy] at hm
      exact splitPending_stateContainsPred (P := fun v => valContainsSymBWithTy v σ τ)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) hbor hupd₁ hupd₂ hpipe (hsw.2.1 σ τ)
        (fun w hw => by
          cases hc : valContainsSymBWithTy w σ τ with
          | false => rfl
          | true =>
            have := valContainsSymB_le_countSym (valContainsSymB_of_valContainsSymBWithTy hc)
            have := hls_not_sym σ hw; omega)
        hm
  have hps_no_pl : ps_pipe.filterMap AbsProj.projLoansSlotData? = [] := by
    rw [List.filterMap_eq_nil_iff]; intro p hp
    rcases hpp.1 p hp with ⟨σ, τ_s, rfl, _, _⟩ | ⟨_, _, rfl⟩ <;> rfl
  have hps_no_kp : ∀ ℓ σ τ, AbsProj.keyPres ℓ σ τ ∉ ps_pipe := fun ℓ σ τ hp => by
    rcases hpp.1 _ hp with ⟨σ', τ', heq, _, _⟩ | ⟨_, _, heq⟩ <;> cases heq
  have hkp_sub : ∀ {B}, B ∈ Ω_out.abs → ∀ {ℓ σ τ}, AbsProj.keyPres ℓ σ τ ∈ B.projs →
      ∃ B_org ∈ Ω.abs, B_org.absId = B.absId ∧ AbsProj.keyPres ℓ σ τ ∈ B_org.projs := by
    intro B hB ℓ σ τ hkp
    obtain ⟨B_org, hB_org, hid, hpr⟩ := hpre_out B hB
    refine ⟨B_org, hB_org, hid, ?_⟩
    rcases hpr with hpr | ⟨_, hpr, hb_eq⟩
    · rwa [← hpr]
    · rw [hpr, List.mem_append] at hkp
      rcases hkp with hpre | hps
      · rw [hb_eq, hA₀_projs, hpending]; simp only [List.mem_append] at hpre ⊢
        rcases hpre with h1 | h2; exact .inl (.inl h1); exact .inr h2
      · exact absurd hps (hps_no_kp ℓ σ τ)
  have hsymType_sub : ∀ {σ τ}, StateSymBType Ω_out σ τ → StateSymBType Ω σ τ := by
    rintro σ τ (h1 | ⟨B, hB, ℓ, hkp⟩)
    · exact .inl (hsymBWithTy_sub h1)
    · obtain ⟨B_org, hB_org, _, hkp₀⟩ := hkp_sub hB hkp; exact .inr ⟨B_org, hB_org, ℓ, hkp₀⟩
  have hvgb_count_le_one : ∀ σ, v_gb.countSym σ ≤ 1 := fun σ => by
    obtain ⟨hf₁, _⟩ := state_update_cnt_balance (valStepAdditive_countSym σ) hbor hupd₁ huniq_bor
    obtain ⟨id₀, v₀, _, hv₀, _, hle₀, _⟩ := hf₁ hnotInAbs
    have := ((atMostOneSym_iff).mp (husym σ)).1 id₀ v₀ hv₀
    have : v_gb.countSym σ = (Val.borrowMut ℓ v_gb).countSym σ := rfl
    omega
  have hnd_ps : ((ps_pipe.filter AbsProj.isProjBorrows).map AbsProj.symId).Nodup := hpp.2 hvgb_count_le_one
  have hvgb_symB_in_Ω : ∀ {σ}, valContainsSymB σ v_gb = Bool.true → σ ∈ stateValSymBs Ω := fun {σ} hcb =>
    mem_stateValSymBs_iff.mpr (stateContainsSymB_of_lookup_aux hbor hcb)
  have hprojs_sub_pl : ∀ B ∈ Ω_out.abs, ∃ B_org ∈ Ω.abs, B.projLoansData.Sublist B_org.projLoansData := by
    intro B hB
    obtain ⟨B_org, hB_org, _, hpr⟩ := hpre_out B hB
    refine ⟨B_org, hB_org, ?_⟩
    rcases hpr with hpr | ⟨_, hpr, hb_eq⟩
    · simp [RegionAbs.projLoansData, hpr]
    · simp only [RegionAbs.projLoansData]
      rw [hpr, hb_eq, hA₀_projs, hpending]
      dsimp only [newProjs]
      rw [List.filterMap_append, hps_no_pl, List.append_nil,
        List.filterMap_append, List.filterMap_append, List.filterMap_append]
      have hnil : ([AbsProj.pendingProjBorrows ℓ τ_in R_reg].filterMap AbsProj.projLoansSlotData?) = [] := rfl
      rw [hnil, List.append_nil]
      exact .refl _
  have hkey_disj_loan_symProj : ∀ (l₁ : List (Loan × DataTy)) (l₂ : List (SlotKey × DataTy)),
      (∀ k ∈ l₂, ∃ σ R, k.1 = .symProj σ R) →
      ∀ a ∈ l₁.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)), ∀ b ∈ l₂, a ≠ b := by
    intro l₁ l₂ hl₂ a ha b hb heq
    obtain ⟨⟨ℓa, τa⟩, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨σ, R, hkey⟩ := hl₂ b hb
    rw [← heq] at hkey; cases hkey
  have hpl_is_symProj : ∀ (ps : List AbsProj), ∀ k ∈ ps.filterMap AbsProj.projLoansSlotData?,
      ∃ σ R, k.1 = .symProj σ R := by
    intro ps k hk
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hk
    cases p <;> simp [AbsProj.projLoansSlotData?] at hp
    obtain ⟨dty, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hpb_is_symProj : ∀ (ps : List AbsProj), ∀ k ∈ ps.filterMap AbsProj.projBorrowsSlotData?,
      ∃ σ R, k.1 = .symProj σ R := by
    intro ps k hk
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hk
    cases p <;> simp [AbsProj.projBorrowsSlotData?] at hp
    obtain ⟨dty, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  refine {
    inSlotNodup := fun B hB => by
      simp only [RegionAbs.inSlotData, List.nodup_append]
      have hnd_lm : (B.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup :=
        loansMutData_slot_nodup_of_unique fun ℓ' =>
          Nat.le_trans (mem_le_absSumCnt hB) ((atMostOneLoanMut_iff).mp (hulm_out ℓ')).2.2.1
      obtain ⟨B_org, hB_org, hsub⟩ := hprojs_sub_pl B hB
      have hnd_pl : B.projLoansData.Nodup :=
        hsub.nodup (List.nodup_append.mp (hproj.inSlotNodup B_org hB_org)).2.1
      exact ⟨hnd_lm, hnd_pl, hkey_disj_loan_symProj _ _ (hpl_is_symProj B.projs)⟩
    outSlotNodup := fun B hB => by
      simp only [RegionAbs.outSlotData, List.nodup_append]
      have hnd_bm : (B.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup :=
        borrowsMutData_slot_nodup_of_unique fun ℓ' =>
          Nat.le_trans (mem_le_absSumCnt hB) ((atMostOneBorrowMut_iff).mp (hubm_out ℓ')).2.2.1
      have hnd_pb : B.projBorrowsData.Nodup := by
        obtain ⟨B_org, hB_org, _, hpr⟩ := hpre_out B hB
        rcases hpr with hpr | ⟨_, hpr, hb_eq⟩
        · have := (List.nodup_append.mp (hproj.outSlotNodup B_org hB_org)).2.1
          simpa [RegionAbs.projBorrowsData, hpr] using this
        · simp only [RegionAbs.projBorrowsData]
          rw [hpr]; dsimp only [newProjs]; rw [List.filterMap_append, List.nodup_append]
          have hsub_pre : ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).Sublist A_pipe₀.projBorrowsData := by
            simp only [RegionAbs.projBorrowsData]
            rw [hA₀_projs, hpending, List.filterMap_append, List.filterMap_append, List.filterMap_append]
            have hnil : ([AbsProj.pendingProjBorrows ℓ τ_in R_reg].filterMap AbsProj.projBorrowsSlotData?) = [] := rfl
            rw [hnil, List.append_nil]
            exact .refl _
          have hnd_pre : ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).Nodup :=
            hsub_pre.nodup (List.nodup_append.mp (hproj.outSlotNodup A_pipe₀ hA_pipe₀)).2.1
          have hps_filt_eq : ps_pipe.filterMap AbsProj.projBorrowsSlotData? =
              (ps_pipe.filter AbsProj.isProjBorrows).filterMap AbsProj.projBorrowsSlotData? := by
            clear hnd_ps
            induction ps_pipe with
            | nil => rfl
            | cons q qs ihq =>
              cases q with
              | projBorrows _ _ _ =>
                simp only [List.filter_cons, AbsProj.isProjBorrows, ↓reduceIte, List.filterMap_cons, ihq]
              | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
                simp only [List.filter_cons, AbsProj.isProjBorrows, Bool.false_eq_true, ↓reduceIte,
                  List.filterMap_cons, AbsProj.projBorrowsSlotData?, ihq]
          have hnd_ps_slots : (ps_pipe.filterMap AbsProj.projBorrowsSlotData?).Nodup := by
            rw [hps_filt_eq]
            exact projBorrows_filterMap_nodup hnd_ps fun p hp => by
              have hmem := List.mem_filter.mp hp
              rcases hpp.1 p hmem.1 with ⟨σ, τ_s, rfl, _, _⟩ | ⟨_, _, rfl⟩
              · exact ⟨σ, τ_s, R_reg, rfl⟩
              · simp [AbsProj.isProjBorrows] at hmem
          refine ⟨hnd_pre, hnd_ps_slots, fun k hk0 y hk1 heq => ?_⟩
          rw [← heq] at hk1
          obtain ⟨p₀, hp₀, hkp₀⟩ := List.mem_filterMap.mp hk0
          obtain ⟨p₁, hp₁, hkp₁⟩ := List.mem_filterMap.mp hk1
          rcases hpp.1 p₁ hp₁ with ⟨σ₁, τ₁, rfl, hcb₁, _⟩ | ⟨_, _, rfl⟩
          · cases p₀ with
            | projBorrows σ₀ τ₀ R₀ =>
              simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hkp₀ hkp₁
              obtain ⟨_, _, rfl⟩ := hkp₀; obtain ⟨_, _, hkeq⟩ := hkp₁
              injection hkeq with hkey _; injection hkey with hσ _
              subst hσ
              have hp₀_A : AbsProj.projBorrows σ₁ τ₀ R₀ ∈ A_pipe₀.projs := by
                rw [hA₀_projs, hpending]; simp only [List.mem_append] at hp₀ ⊢
                rcases hp₀ with h1 | h2; exact .inl (.inl h1); exact .inr h2
              exact hproj.noProjBorrowsInValSymBs A_pipe₀ hA_pipe₀ σ₁ τ₀ R₀ hp₀_A (hvgb_symB_in_Ω hcb₁)
            | _ => simp [AbsProj.projBorrowsSlotData?] at hkp₀
          · simp [AbsProj.projBorrowsSlotData?] at hkp₁
      exact ⟨hnd_bm, hnd_pb, hkey_disj_loan_symProj _ _ (hpb_is_symProj B.projs)⟩
    noKeyPresInValSymBs := fun B hB ℓ' σ τ hkp hm => by
      obtain ⟨B_org, hB_org, _, hkp₀⟩ := hkp_sub hB hkp
      exact hproj.noKeyPresInValSymBs B_org hB_org ℓ' σ τ hkp₀ (hsymB_sub hm)
    noKeyPresInValSyms := fun B hB ℓ' σ τ hkp ⟨τ', hτ'⟩ => by
      obtain ⟨B_org, hB_org, _, hkp₀⟩ := hkp_sub hB hkp
      exact hproj.noKeyPresInValSyms B_org hB_org ℓ' σ τ hkp₀ ⟨τ', hanySym_sub hτ'⟩
    keyPresUnique := fun B₁ hB₁ ℓ₁ σ τ₁ h1 B₂ hB₂ ℓ₂ τ₂ h2 => by
      obtain ⟨Bo1, hBo1, _, hk1⟩ := hkp_sub hB₁ h1
      obtain ⟨Bo2, hBo2, _, hk2⟩ := hkp_sub hB₂ h2
      exact hproj.keyPresUnique Bo1 hBo1 ℓ₁ σ τ₁ hk1 Bo2 hBo2 ℓ₂ τ₂ hk2
    keyPresUniqueAbs := fun B₁ hB₁ ℓ₁ σ τ₁ h1 B₂ hB₂ ℓ₂ τ₂ h2 => by
      obtain ⟨Bo1, hBo1, hi1, hk1⟩ := hkp_sub hB₁ h1
      obtain ⟨Bo2, hBo2, hi2, hk2⟩ := hkp_sub hB₂ h2
      rw [← hi1, ← hi2]
      exact hproj.keyPresUniqueAbs Bo1 hBo1 ℓ₁ σ τ₁ hk1 Bo2 hBo2 ℓ₂ τ₂ hk2
    keyPresUniqueLoan := fun B hB ℓ' σ τ hkp ℓ'' τ'' hkp' => by
      obtain ⟨Bo, hBo, hi1, hk1⟩ := hkp_sub hB hkp
      obtain ⟨Bo', hBo', hi2, hk2⟩ := hkp_sub hB hkp'
      have hBo_eq : Bo' = Bo := abs_eq_of_nodup_id hall hBo' hBo (hi2.trans hi1.symm)
      exact hproj.keyPresUniqueLoan Bo hBo ℓ' σ τ hk1 ℓ'' τ'' (hBo_eq ▸ hk2)
    keyPresHasMoreProjLoans := fun B hB ℓ' σ τ hkp => by
      obtain ⟨B_org, hB_org, _, hkp₀⟩ := hkp_sub hB hkp
      have hnot_vgb : ∀ p ∈ ps_pipe, (p.isProjBorrows && (p.symId == σ)) = Bool.false := fun p hp => by
        rcases hpp.1 p hp with ⟨σ_p, τ_p, rfl, hcb, _⟩ | ⟨_, _, rfl⟩
        · simp only [AbsProj.isProjBorrows, AbsProj.symId, Bool.true_and]
          exact beq_false_of_ne fun he => by
            subst he; exact hproj.noKeyPresInValSymBs B_org hB_org ℓ' σ_p τ hkp₀ (hvgb_symB_in_Ω hcb)
        · rfl
      have hps_zero : ps_pipe.countP (fun p => p.isProjBorrows && (p.symId == σ)) = 0 :=
        List.countP_eq_zero.mpr fun p hp => by simp [hnot_vgb p hp]
      have hpb_eq : (Ω_out.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == σ)).sum =
          (Ω.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == σ)).sum := by
        have h1 : (Ω_out.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == σ)) =
            (Ω₂.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == σ)) := by
          simp only [Ω_out, State.updateAbs, List.map_map, Function.comp_def]
          refine List.map_congr_left fun C hC => ?_
          by_cases hCe : (C.absId == pipeId) = Bool.true
          · rw [eq_of_find?_of_countP_le_one hpipe huniqPipe hC hCe]
            simp only [hpipe_id, beq_self_eq_true, ↓reduceIte]
            dsimp only [newProjs]
            rw [hpending, List.countP_append, List.countP_append, List.countP_append, List.countP_append, hps_zero]
            have hmid : ([AbsProj.pendingProjBorrows ℓ τ_in R_reg].countP fun p => p.isProjBorrows && (p.symId == σ)) = 0 := rfl
            rw [hmid]; omega
          · simp [Bool.eq_false_iff.mpr hCe]
        have h2 : (Ω₂.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == σ)) =
            (Ω.abs.map fun C => C.projs.countP fun p => p.isProjBorrows && (p.symId == σ)) := by
          have := congrArg (List.map fun pr : AbsId × List AbsProj =>
            pr.2.countP fun p => p.isProjBorrows && (p.symId == σ)) hmap_id_projs
          simpa [List.map_map, Function.comp_def] using this
        rw [h1, h2]
      have hpl_eq : (Ω_out.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == σ)).sum =
          (Ω.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == σ)).sum := by
        have hps_pl_z : ps_pipe.countP (fun p => p.isProjLoans && (p.symId == σ)) = 0 :=
          List.countP_eq_zero.mpr fun p hp => by
            rcases hpp.1 p hp with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl⟩ <;> simp [AbsProj.isProjLoans]
        have h1 : (Ω_out.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == σ)) =
            (Ω₂.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == σ)) := by
          simp only [Ω_out, State.updateAbs, List.map_map, Function.comp_def]
          refine List.map_congr_left fun C hC => ?_
          by_cases hCe : (C.absId == pipeId) = Bool.true
          · rw [eq_of_find?_of_countP_le_one hpipe huniqPipe hC hCe]
            simp only [hpipe_id, beq_self_eq_true, ↓reduceIte]
            dsimp only [newProjs]
            rw [hpending, List.countP_append, List.countP_append, List.countP_append, List.countP_append, hps_pl_z]
            have hmid : ([AbsProj.pendingProjBorrows ℓ τ_in R_reg].countP fun p => p.isProjLoans && (p.symId == σ)) = 0 := rfl
            rw [hmid]; omega
          · simp [Bool.eq_false_iff.mpr hCe]
        have h2 : (Ω₂.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == σ)) =
            (Ω.abs.map fun C => C.projs.countP fun p => p.isProjLoans && (p.symId == σ)) := by
          have := congrArg (List.map fun pr : AbsId × List AbsProj =>
            pr.2.countP fun p => p.isProjLoans && (p.symId == σ)) hmap_id_projs
          simpa [List.map_map, Function.comp_def] using this
        rw [h1, h2]
      rw [hpb_eq, hpl_eq]
      exact hproj.keyPresHasMoreProjLoans B_org hB_org ℓ' σ τ hkp₀
    noProjBorrowsInValSymBs := fun B hB σ τ R hpb hm => by
      obtain ⟨B_org, hB_org, _, hpr⟩ := hpre_out B hB
      have hold_case : AbsProj.projBorrows σ τ R ∈ B_org.projs → False := fun hpb₀ =>
        hproj.noProjBorrowsInValSymBs B_org hB_org σ τ R hpb₀ (hsymB_sub hm)
      rcases hpr with hpr | ⟨_, hpr, rfl⟩
      · exact hold_case (hpr ▸ hpb)
      · rw [hpr, List.mem_append] at hpb
        rcases hpb with hpre | hps
        · refine hold_case ?_
          rw [hA₀_projs, hpending]; simp only [List.mem_append] at hpre ⊢
          rcases hpre with h1 | h2; exact .inl (.inl h1); exact .inr h2
        · obtain ⟨σ', τ', heq, hcb, hfz⟩ := (hpp.1 _ hps).resolve_right fun ⟨_, _, heq⟩ => by cases heq
          injection heq with hσ; subst hσ
          have hw_z : w_rem.countSym σ = 0 := hfz (hvgb_count_le_one σ)
          have hdisj_hb : h_loan.Disjoint h_borrow := by
            rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
            · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
            · exact hd
          have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
            rw [State.lookup_of_update_disjoint hdisj_hb.symm hupd₁, hloan]
          have huniq₁ : h_loan.UniqueAbsIn Ω₁ := huniqLoan.of_update hupd₁
          have hadd := valStepAdditive_countSym σ
          obtain ⟨hf₁, _⟩ := state_update_cnt_balance hadd hbor hupd₁ huniq_bor
          obtain ⟨id₀, v₀, v₀', hv₀, hΩ₁_set, hle₀, heq₀⟩ := hf₁ hnotInAbs
          have hpos_gb : 1 ≤ v_gb.countSym σ := valContainsSymB_le_countSym hcb
          have hpos_v₀ : 1 ≤ v₀.countSym σ := by
            have : (Val.borrowMut ℓ v_gb).countSym σ = v_gb.countSym σ := rfl; omega
          have hamo := (atMostOneSym_iff).mp (husym σ)
          have hv₀_le : v₀.countSym σ ≤ 1 := hamo.1 id₀ v₀ hv₀
          have hv₀'_z : v₀'.countSym σ = 0 := by simp [Val.countSym] at heq₀; omega
          have henv₁_z : ∀ id' v', Ω₁ id' = some v' → v'.countSym σ = 0 := fun id' v' hg => by
            rw [hΩ₁_set] at hg
            by_cases he : id' = id₀
            · subst he; rw [State.set_self] at hg; cases hg; exact hv₀'_z
            · rw [State.set_ne _ _ he] at hg; exact hamo.2.1 id₀ id' v₀ v' (Ne.symm he) hv₀ hg hpos_v₀
          have habs_z : absSumCnt (Val.countSym σ) Ω.abs = 0 := by
            cases h0 : absSumCnt (Val.countSym σ) Ω.abs with
            | zero => rfl
            | succ _ => exfalso; exact hamo.2.2.2 ⟨⟨id₀, v₀, hv₀, hpos_v₀⟩, by omega⟩
          have habs₁_z : absSumCnt (Val.countSym σ) Ω₁.abs = 0 := by rw [hΩ₁_set]; exact habs_z
          obtain ⟨_, ht₂⟩ := state_update_cnt_balance hadd hlook₁ hupd₂ huniq₁
          obtain ⟨henv₂, _, heq₂⟩ := ht₂ hloanAbs
          have habs₂_z : absSumCnt (Val.countSym σ) Ω₂.abs = 0 := by
            simp [Val.countSym] at heq₂; rw [hw_z, habs₁_z] at heq₂; exact heq₂
          have hb_out := absSumCnt_updateAbs (cnt := Val.countSym σ)
            (vals' := A_pipe.vals ++ ls_pipe) (projs' := newProjs) hpipe huniqPipe
          have hls_z : listSumCnt (Val.countSym σ) ls_pipe = 0 := by
            simp only [listSumCnt]; rw [list_sum_eq_zero_iff]; intro x hx
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact hls_not_sym σ hw
          rw [listSumCnt_append, hls_z, Nat.add_zero] at hb_out
          have habs_out_z : absSumCnt (Val.countSym σ) (Ω₂.updateAbs pipeId (A_pipe.vals ++ ls_pipe) newProjs).abs = 0 := by
            omega
          dsimp only [ls_pipe, newProjs, ps_pipe, w_rem, res] at habs_out_z
          have hz_out : IsZeroOf (Val.countSym σ) Ω_out :=
            ⟨fun id' v' hg => henv₁_z id' v' (by simpa [Ω_out, State.get?, State.updateAbs, henv₂] using hg),
             habs_out_z⟩
          rw [mem_stateValSymBs_iff] at hm
          rcases hm with ⟨id', v', hg, hcb'⟩ | ⟨C, hC, v', hv', hcb'⟩
          · have := hz_out.1 id' v' hg; have := valContainsSymB_le_countSym hcb'; omega
          · have := Nat.le_trans (valContainsSymB_le_countSym hcb')
              (Nat.le_trans (mem_le_listSumCnt hv') (mem_le_absSumCnt hC))
            have hz2 := hz_out.2; omega
    projLoansEqUpToRegions := fun B hB σ τ hst τ' R hpl => by
      obtain ⟨B_org, hB_org, _, hpr⟩ := hpre_out B hB
      have hpl₀ : AbsProj.projLoans σ τ' R ∈ B_org.projs := by
        rcases hpr with h | ⟨_, h, hb_eq⟩; rwa [← h]
        rw [h, List.mem_append] at hpl
        rcases hpl with hpre | hps
        · rw [hb_eq, hA₀_projs, hpending]; simp only [List.mem_append] at hpre ⊢
          rcases hpre with h1 | h2; exact .inl (.inl h1); exact .inr h2
        · rcases hpp.1 _ hps with ⟨_, _, heq, _, _⟩ | ⟨_, _, heq⟩ <;> cases heq
      exact hproj.projLoansEqUpToRegions B_org hB_org σ τ (hsymType_sub hst) τ' R hpl₀
    projLoansRefRegionMatch := fun B hB σ τ hst τ' R hpl => by
      obtain ⟨B_org, hB_org, _, hpr⟩ := hpre_out B hB
      have hpl₀ : AbsProj.projLoans σ τ' R ∈ B_org.projs := by
        rcases hpr with h | ⟨_, h, hb_eq⟩; rwa [← h]
        rw [h, List.mem_append] at hpl
        rcases hpl with hpre | hps
        · rw [hb_eq, hA₀_projs, hpending]; simp only [List.mem_append] at hpre ⊢
          rcases hpre with h1 | h2; exact .inl (.inl h1); exact .inr h2
        · rcases hpp.1 _ hps with ⟨_, _, heq, _, _⟩ | ⟨_, _, heq⟩ <;> cases heq
      exact hproj.projLoansRefRegionMatch B_org hB_org σ τ (hsymType_sub hst) τ' R hpl₀
    noRefInRef := fun σ τ hst => hproj.noRefInRef σ τ (hsymType_sub hst)
    projLoanRegionsNodup := fun σ => by
      have hps_filt : (ps_pipe.filter fun p => p.isProjLoans && (p.symId == σ)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp => by
          rcases hpp.1 p hp with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl⟩ <;> simp [AbsProj.isProjLoans]
      have h1 : (Ω_out.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
          (Ω₂.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
        simp only [Ω_out, State.updateAbs, List.flatMap_map]
        refine congrArg List.flatten (List.map_congr_left fun C hC => ?_)
        by_cases hCe : (C.absId == pipeId) = Bool.true
        · rw [eq_of_find?_of_countP_le_one hpipe huniqPipe hC hCe]
          simp only [hpipe_id, beq_self_eq_true, ↓reduceIte]
          dsimp only [newProjs]
          rw [hpending, List.filter_append, List.filter_append, List.filter_append, List.filter_append,
            hps_filt, List.append_nil]
          have hmid : ([AbsProj.pendingProjBorrows ℓ τ_in R_reg].filter fun p => p.isProjLoans && (p.symId == σ)) = [] := rfl
          rw [hmid, List.append_nil]
        · simp [Bool.eq_false_iff.mpr hCe]
      have h2 : (Ω₂.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
          (Ω.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
        have := congrArg (fun l : List (AbsId × List AbsProj) => l.flatMap fun pr =>
          (pr.2.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) hmap_id_projs
        simpa [List.flatMap_map] using this
      rw [h1, h2]
      exact hproj.projLoanRegionsNodup σ
  }

private theorem splitPendingByTy_absValNoNestedRef (R : List RegionVar) {v : Val} {τ : Ty}
    (h : SplitPendingArgOK R v τ = Bool.true) :
    absValNoNestedRef (splitPendingByTy R v τ).1 = Bool.true ∧
    ∀ w ∈ (splitPendingByTy R v τ).2.1, absValNoNestedRef w = Bool.true := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases τ <;> simp_all [SplitPendingArgOK, splitPendingByTy, absValNoNestedRef]
  | loanMut _ _ =>
    cases τ with
    | refMut _ _ => dsimp only [splitPendingByTy]; split <;> simp [absValNoNestedRef]
    | _ => simp [splitPendingByTy, absValNoNestedRef]
  | symB _ _ =>
    dsimp only [splitPendingByTy]; split <;> simp [absValNoNestedRef]
  | loanShr _ _ => simp [SplitPendingArgOK] at h
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih h.2
      simp only [splitPendingByTy, absValNoNestedRef]
      exact ⟨h1, h2⟩
    | _ => simp [SplitPendingArgOK] at h
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih h.2
      simp only [splitPendingByTy, absValNoNestedRef]
      exact ⟨h1, h2⟩
    | _ => simp [SplitPendingArgOK] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      obtain ⟨h10, h20⟩ := ih₀ h.1
      obtain ⟨h11, h21⟩ := ih₁ h.2
      simp only [splitPendingByTy, absValNoNestedRef, Bool.and_eq_true, List.mem_append]
      exact ⟨⟨h10, h11⟩, fun w hw => hw.elim (h20 w) (h21 w)⟩
    | _ => simp [SplitPendingArgOK] at h
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      obtain ⟨h1, _⟩ := ih h.2
      simp only [splitPendingByTy, h.1.1.1, ↓reduceIte, List.mem_singleton]
      exact ⟨h1, fun w' hw' => by subst hw'; rfl⟩
    | _ => simp [SplitPendingArgOK] at h

/-- Combined `NestedReorgBaseWF` preservation for `ReorgITreeM.splitPendingMutBorrow`.
    Requires `hsplitTy : SplitPendingSymBMatchesTy v_gb τ_in = Bool.true` so that
    retained `.symB σ τ` leaves remain type-consistent with `τ_in`. -/
theorem splitPendingMutBorrow_preserves_nestedReorgBaseWF
    {Eff : LeanDev.ITree.Effect} {m : SymMode}
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId : AbsId} {A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {pre_p suf_p : List AbsProj} {R : Type}
    {k : ContITree Eff R} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω ρ)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true)
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hsplitOK : SplitPendingArgOK R_reg v_gb τ_in = Bool.true)
    (hnoOtherPend : ∀ B ∈ Ω₂.abs, ∀ p ∈ (if B.absId == pipeId then pre_p ++ suf_p else B.projs),
      ¬ (p.isPendingProjBorrows = Bool.true ∧
        (p.containsLoan ℓ = Bool.true ∨
          ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧
            p.containsLoan ℓ' = Bool.true)))
    (hnoShrPipe : noShrPipeSymB R_reg v_gb = Bool.true)
    (hnoKP_pipe : A_pipe.projs.all (fun p => match p with
      | .keyPres ℓ_b _ _ => v_gb.countBorrowMut ℓ_b == 0
      | _ => Bool.true) = Bool.true)
    (hwaitsPipe : (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true)
    (hsplitTy : SplitPendingSymBMatchesTy v_gb τ_in = Bool.true) :
    NestedReorgBaseWF (Ω₂.updateAbs pipeId
      (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)) ρ := by
  have hreorg : ReorgITreeM (E := Eff) (R := R) m Ω
      (Ω₂.updateAbs pipeId (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
        (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2))
      k (applyReorgSplitPendingMutITree Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p k) :=
    .splitPendingMutBorrow hloan hloanAbs hbor hnotInBor hnotInAbs hborTy hvalid
      hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hnoShrPipe hnoKP_pipe hwaitsPipe
  obtain ⟨_, hu', hclean'⟩ := hreorg.preserves_loanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  obtain ⟨hebl', hshr'⟩ := hreorg.preserves_borrowsHaveLoan hwf.uniqueLoanShr
    hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
  have hloanNotInShr : h_loan.insideSharedValue = Bool.false :=
    insideSharedValue_false_of_lookup_badInShared_pos hwf.loanShrClean hloan huniqLoan (by simp [Val.badInShared])
  have hwf' := splitPendingMutBorrow_preserves_partialStateWF (pre_p := pre_p) (suf_p := suf_p)
    hwf.wf hloan hloanAbs hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hpipe huniqLoan huniqPipe hloanNotInShr
  have hcnt := splitPendingByTy_counts_le R_reg v_gb τ_in hvalid
  have hsw := splitPendingByTy_symWithTy_of_matches (R := R_reg) hsplitTy
  have hsym' : StateSymWT (Ω₂.updateAbs pipeId
      (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)) ρ := fun σ' τ' hc => by
    have hc₀ : stateContainsSymWithTy Ω σ' τ' :=
      splitPending_stateContainsPred (P := fun v => valContainsSymWithTy v σ' τ')
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl) hbor hupd₁ hupd₂ hpipe (hsw.2.2.1 σ' τ')
        (fun w hw => by
          cases hc_w : valContainsSymWithTy w σ' τ' with
          | false => rfl
          | true =>
            have hpos : 1 ≤ w.countSym σ' := (Val.containsSym_iff_countSym_pos).mp
              (containsSym_of_valContainsSymWithTy hc_w)
            have := (hcnt.2.2.1 σ').2 w hw; omega)
        hc
    exact hwf.symWT σ' τ' hc₀
  have han_out : ∀ B ∈ (Ω₂.updateAbs pipeId
      (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).abs,
      ∀ w ∈ B.vals, absValNoNestedRef w = Bool.true := by
    have hdisj : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
      · rw [Hole.insideAbs_append, hnotInAbs] at hloanAbs; cases hloanAbs
      · exact hd
    have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have hall₁ : Ω₁.AllUniqueAbs := by
      unfold State.AllUniqueAbs; rw [state_abs_map_absId_update hupd₁]; exact hwf.wf.allUniqueAbs
    have han₁ := absNoNestedRef_of_update hwf.wf.allUniqueAbs hupd₁ hwf.absNoNestedRef
      (fun hia => by rw [hnotInAbs] at hia; cases hia)
    have ⟨hfst_anr, hvs_anr⟩ := splitPendingByTy_absValNoNestedRef R_reg hsplitOK
    have han₂ := absNoNestedRef_of_update hall₁ hupd₂ han₁ fun _ =>
      ⟨hfst_anr, fun u hu hbu => by rw [hlook₁] at hu; cases hu; cases hbu⟩
    intro B hB w hw
    simp only [State.updateAbs, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    by_cases hBe : (B₀.absId == pipeId) = Bool.true
    · have hB₀eq : B₀ = A_pipe := eq_of_find?_of_countP_le_one hpipe huniqPipe hB₀ hBe
      subst hB₀eq; simp only [hBe, ↓reduceIte, List.mem_append] at hw
      rcases hw with hw₀ | hw₁
      · exact han₂ B₀ hB₀ w hw₀
      · exact hvs_anr w hw₁
    · simp only [hBe, Bool.false_eq_true, ↓reduceIte] at hw
      exact han₂ B₀ hB₀ w hw
  exact {
    wf := hwf'
    uniqueLoanShr := hu'
    loanShrClean := hclean'
    envBorrowsHaveLoan := hebl'
    sharedLoansBorrowsHaveLoan := hshr'
    symWT := hsym'
    projWF := splitPendingMutBorrow_preserves_stateProjWF hwf.wf.allUniqueAbs hwf.wf.uniqueSym
      hwf.projWF hloan hloanAbs hbor hnotInAbs hvalid hupd₁ hupd₂ hpipe hpending
      huniqLoan huniqPipe hwf'.uniqueLoanMut hwf'.uniqueBorrowMut hsplitTy
    waitsOnWF := hreorg.preserves_waitsOnWF hwf.waitsOnWF
    pendingProjWF := ReorgITreeM.splitPendingMutBorrow_preserves_pendingProjWF (E := Eff) (R := R) (_k := k)
      hloan hloanAbs hbor hnotInAbs hvalid hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hwf.pendingProjWF
    pendingProjSlotWF := hreorg.preserves_pendingProjSlotWF hwf.wf.uniqueLoanMut hwf.pendingProjSlotWF
    absNoNestedRef := han_out
  }

end SplitPendingMutBorrowWF

end LeanDev.LLBCSharp.IrisWP
