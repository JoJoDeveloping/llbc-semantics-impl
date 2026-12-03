import LeanDev.LLBCSharp.IrisWP.ReorgSound

/-!
# Stage 1a Symbolic Projector Helpers for `StateRelSound` (`StateRelSoundProj`)

Companion module to `StateRelSound.lean` containing:
1. `StateProjWF.preserves_*` across `StateRelITree` constructors (`clearAbs`, `updateAbsVals`,
   non-abs updates, `substLoan`, `toAbs`, `mergeAbs`, `toSymbolicWithBorrows`, `substSymB`),
   plus `ReorgWF.preserves_toSymbolicWithBorrows` and `ReorgWF.preserves_substSymB`.
2. `stateRel_substSymB_sound`: soundness of `StateRelITree.substSymB`.
3. `MergeAbs` projector-cancellation & `ToAbs.symB` helpers, and `stateRel_toSymbolicWithBorrows_sound`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: `StateProjWF` & `ReorgWF` Preservation Across `StateRelITree` -/

section StateRelProjWFPreservation

theorem valContainsSymBWithTy_eq_false_of_isPlainVal {v : Val} (hp : v.isPlainVal = Bool.true)
    (σ : SymId) (τ : Ty) : valContainsSymBWithTy v σ τ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, valContainsSymBWithTy]

theorem valContainsSymBWithTy_eq_false_of_hasNoBorrows {v : Val} (hn : v.hasNoBorrows = Bool.true)
    (σ : SymId) (τ : Ty) : valContainsSymBWithTy v σ τ = Bool.false := by
  induction v <;> simp_all [Val.hasNoBorrows, valContainsSymBWithTy]

theorem valContainsSymBWithTy_eq_false_of_isAnonClearable {v : Val} (hc : v.isAnonClearable = Bool.true)
    (σ : SymId) (τ : Ty) : valContainsSymBWithTy v σ τ = Bool.false := by
  induction v <;> simp_all [Val.isAnonClearable, valContainsSymBWithTy]

theorem valContainsAnySymWithTy_eq_false_of_isAnonClearable {v : Val} (hc : v.isAnonClearable = Bool.true)
    (σ : SymId) (τ : Ty) : valContainsAnySymWithTy v σ τ = Bool.false := by
  induction v <;> simp_all [Val.isAnonClearable, valContainsAnySymWithTy]

theorem valAllSymBs_eq_nil_of_hasNoBorrows {v : Val} (hn : v.hasNoBorrows = Bool.true) :
    valAllSymBs v = [] := by
  induction v <;> simp_all [Val.hasNoBorrows, valAllSymBs]

theorem valAllSymBs_eq_nil_of_isAnonClearable {v : Val} (hc : v.isAnonClearable = Bool.true) :
    valAllSymBs v = [] := by
  induction v <;> simp_all [Val.isAnonClearable, valAllSymBs]

private theorem hasNoBorrows_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.hasNoBorrows = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [Val.hasNoBorrows, ih₀ h.1, ih₁ h.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
    cases h

private theorem activeLoansMutData_nil_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.activeLoansMutData = [] := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [Val.activeLoansMutData, ih₀ h.1, ih₁ h.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
    cases h

private theorem activeBorrowsMutData_nil_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.activeBorrowsMutData = [] := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [Val.activeBorrowsMutData, ih₀ h.1, ih₁ h.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
    cases h

private theorem list_perm_flatMap {α β : Type} (f : α → List β) {xs ys : List α}
    (h : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact ih.append_left (f x)
  | swap x y l =>
    simpa [List.flatMap_cons, List.append_assoc] using
      (List.perm_append_comm (l₁ := f y) (l₂ := f x)).append_right (l.flatMap f)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem StateProjWF.preserves_clearAbs {Ω : State} {A : RegionAbs}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A) (hempty : A.vals = [] ∧ A.projs = []) :
    StateProjWF (Ω.removeAbs A.absId) := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hmem_rem : ∀ {B : RegionAbs}, B ∈ (Ω.removeAbs A.absId).abs → B ∈ Ω.abs :=
    fun hB => (List.mem_filter.mp hB).1
  have hrem_mem_iff : ∀ {B : RegionAbs}, B ∈ (Ω.removeAbs A.absId).abs ↔ B ∈ Ω.abs ∧ B.absId ≠ A.absId := by
    intro B; simp [State.removeAbs, List.mem_filter]
  have hsb_sub : ∀ σ, σ ∈ stateValSymBs (Ω.removeAbs A.absId) → σ ∈ stateValSymBs Ω := by
    intro σ hm
    rw [mem_stateValSymBs_iff] at hm ⊢
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨B, hB, v, hv, hc⟩
    · exact .inl ⟨id, v, hg, hc⟩
    · exact .inr ⟨B, hmem_rem hB, v, hv, hc⟩
  have hany_sub : ∀ σ τ, stateContainsAnySymWithTy (Ω.removeAbs A.absId) σ τ →
      stateContainsAnySymWithTy Ω σ τ := by
    rintro σ τ (⟨id, v, hg, hc⟩ | ⟨B, hB, v, hv, hc⟩)
    · exact .inl ⟨id, v, hg, hc⟩
    · exact .inr ⟨B, hmem_rem hB, v, hv, hc⟩
  have hsymB_iff : ∀ σ τ, stateContainsSymBWithTy (Ω.removeAbs A.absId) σ τ ↔
      stateContainsSymBWithTy Ω σ τ := by
    intro σ τ; constructor
    · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · exact .inr ⟨B, hmem_rem hB, v, hv, hc⟩
    · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · by_cases hBid : B.absId = A.absId
        · have hBA : B = A := abs_eq_of_nodup_absId hall hB hmemA hBid
          subst hBA; rw [hempty.1] at hv; cases hv
        · exact .inr ⟨B, hrem_mem_iff.mpr ⟨hB, hBid⟩, v, hv, hc⟩
  have hsb_type_iff : ∀ σ τ, StateSymBType (Ω.removeAbs A.absId) σ τ ↔ StateSymBType Ω σ τ := by
    intro σ τ; constructor
    · rintro (hv | ⟨B, hB, ℓ, hkp⟩)
      · exact .inl ((hsymB_iff σ τ).mp hv)
      · exact .inr ⟨B, hmem_rem hB, ℓ, hkp⟩
    · rintro (hv | ⟨B, hB, ℓ, hkp⟩)
      · exact .inl ((hsymB_iff σ τ).mpr hv)
      · by_cases hBid : B.absId = A.absId
        · have hBA : B = A := abs_eq_of_nodup_absId hall hB hmemA hBid
          subst hBA; rw [hempty.2] at hkp; cases hkp
        · exact .inr ⟨B, hrem_mem_iff.mpr ⟨hB, hBid⟩, ℓ, hkp⟩
  have hcnt_eq : ∀ (P : AbsProj → Bool),
      ((Ω.removeAbs A.absId).abs.map (fun B => B.projs.countP P)).sum =
        (Ω.abs.map (fun B => B.projs.countP P)).sum := by
    intro P
    have hsplit : ∀ {abs : List RegionAbs}, A ∈ abs → (∀ B ∈ abs, B.absId = A.absId → B = A) →
        ((abs.filter (fun B => B.absId != A.absId)).map (fun B => B.projs.countP P)).sum =
          (abs.map (fun B => B.projs.countP P)).sum := by
      intro abs hm huniq
      induction abs with
      | nil => cases hm
      | cons B Bs ih =>
        rcases List.mem_cons.mp hm with rfl | hBs
        · by_cases hA_in : A ∈ Bs
          · have ih' := ih hA_in (fun X hX => huniq X (List.mem_cons_of_mem _ hX))
            simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons, hempty.2, List.countP_nil, Nat.zero_add]
            exact ih'
          · have hflt : Bs.filter (fun X => X.absId != A.absId) = Bs :=
              List.filter_eq_self.mpr fun X hX => bne_iff_ne.mpr fun hEq =>
                hA_in (huniq X (List.mem_cons_of_mem _ hX) hEq ▸ hX)
            simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              hflt, List.map_cons, List.sum_cons, hempty.2, List.countP_nil, Nat.zero_add]
        · have hne : B.absId ≠ A.absId → (B.absId != A.absId) = Bool.true := bne_iff_ne.mpr
          by_cases hBid : B.absId = A.absId
          · have hBA := huniq B List.mem_cons_self hBid; subst hBA
            simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              List.map_cons, List.sum_cons, hempty.2, List.countP_nil, Nat.zero_add]
            exact ih hBs (fun X hX => huniq X (List.mem_cons_of_mem _ hX))
          · simp only [List.filter_cons, hne hBid, ↓reduceIte, List.map_cons, List.sum_cons]
            rw [ih hBs (fun X hX => huniq X (List.mem_cons_of_mem _ hX))]
    exact hsplit hmemA (fun B hB hBid => abs_eq_of_nodup_absId hall hB hmemA hBid)
  refine ⟨fun B hB => hproj.inSlotNodup B (hmem_rem hB),
    fun B hB => hproj.outSlotNodup B (hmem_rem hB), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB ℓ σ τ hkp hm; exact hproj.noKeyPresInValSymBs B (hmem_rem hB) ℓ σ τ hkp (hsb_sub σ hm)
  · intro B hB ℓ σ τ hkp ⟨τ', hca⟩; exact hproj.noKeyPresInValSyms B (hmem_rem hB) ℓ σ τ hkp ⟨τ', hany_sub σ τ' hca⟩
  · intro B₁ hB₁ ℓ₁ σ τ₁ hkp₁ B₂ hB₂ ℓ₂ τ₂ hkp₂
    exact hproj.keyPresUnique B₁ (hmem_rem hB₁) ℓ₁ σ τ₁ hkp₁ B₂ (hmem_rem hB₂) ℓ₂ τ₂ hkp₂
  · intro B₁ hB₁ ℓ₁ σ τ₁ hkp₁ B₂ hB₂ ℓ₂ τ₂ hkp₂
    exact hproj.keyPresUniqueAbs B₁ (hmem_rem hB₁) ℓ₁ σ τ₁ hkp₁ B₂ (hmem_rem hB₂) ℓ₂ τ₂ hkp₂
  · intro B hB ℓ σ τ hkp ℓ' τ' hkp'
    exact hproj.keyPresUniqueLoan B (hmem_rem hB) ℓ σ τ hkp ℓ' τ' hkp'
  · intro B hB ℓ σ τ hkp
    rw [hcnt_eq, hcnt_eq]
    exact hproj.keyPresHasMoreProjLoans B (hmem_rem hB) ℓ σ τ hkp
  · intro B hB σ τ R hpb hm
    exact hproj.noProjBorrowsInValSymBs B (hmem_rem hB) σ τ R hpb (hsb_sub σ hm)
  · intro B hB σ τ hst τ' R hpl
    exact hproj.projLoansEqUpToRegions B (hmem_rem hB) σ τ ((hsb_type_iff σ τ).mp hst) τ' R hpl
  · intro B hB σ τ hst τ' R hpl
    exact hproj.projLoansRefRegionMatch B (hmem_rem hB) σ τ ((hsb_type_iff σ τ).mp hst) τ' R hpl
  · intro σ τ hst
    exact hproj.noRefInRef σ τ ((hsb_type_iff σ τ).mp hst)
  · intro σ
    have hsub : ((Ω.removeAbs A.absId).abs.flatMap fun B =>
        (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Sublist
        (Ω.abs.flatMap fun B =>
        (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
      dsimp only [State.removeAbs]
      induction Ω.abs with
      | nil => exact List.Sublist.refl _
      | cons B Bs ih =>
        simp only [List.filter_cons, List.flatMap_cons]
        split
        · exact List.Sublist.append (List.Sublist.refl _) ih
        · exact ih.trans (List.sublist_append_right _ _)
    exact hsub.nodup (hproj.projLoanRegionsNodup σ)

private theorem state_updateAbsVals_map_id_projs (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').abs.map (fun A => (A.absId, A.projs)) =
      Ω.abs.map (fun A => (A.absId, A.projs)) := by
  dsimp only [State.updateAbsVals]; rw [List.map_map]
  refine List.map_congr_left fun B _ => ?_
  by_cases h : B.absId = absId <;> simp [h]

private theorem state_updateAbsVals_mem_cases {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hall : Ω.AllUniqueAbs) (hA : Ω.findAbs? A.absId = some A)
    {B' : RegionAbs} (hB' : B' ∈ (Ω.updateAbsVals A.absId vals').abs) :
    (B' = { A with vals := vals' }) ∨ (B' ∈ Ω.abs ∧ B'.absId ≠ A.absId) := by
  have hmemA := List.mem_of_find?_eq_some hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
  by_cases hBid : B.absId = A.absId
  · have hBA := abs_eq_of_nodup_absId hall hB hmemA hBid
    subst hBA; simp
  · simp [hBid, hB]

theorem StateProjWF.preserves_updateAbsVals {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A)
    (hin : ({ A with vals := vals' } : RegionAbs).inSlotData.Nodup)
    (hout : ({ A with vals := vals' } : RegionAbs).outSlotData.Nodup)
    (hsb_sub : ∀ σ ∈ vals'.flatMap valAllSymBs, σ ∈ A.vals.flatMap valAllSymBs)
    (hany_sub : ∀ σ τ, (∃ v ∈ vals', valContainsAnySymWithTy v σ τ = Bool.true) →
      ∃ v ∈ A.vals, valContainsAnySymWithTy v σ τ = Bool.true)
    (hsymB_iff : ∀ σ τ, (∃ v ∈ vals', valContainsSymBWithTy v σ τ = Bool.true) ↔
      (∃ v ∈ A.vals, valContainsSymBWithTy v σ τ = Bool.true)) :
    StateProjWF (Ω.updateAbsVals A.absId vals') := by
  have hmemA := List.mem_of_find?_eq_some hA
  refine hproj.of_projs_preserved (state_updateAbsVals_map_id_projs Ω A.absId vals') ?_ ?_ ?_ ?_ ?_
  · intro B' hB'
    rcases state_updateAbsVals_mem_cases hall hA hB' with rfl | ⟨hB, _⟩
    · exact hin
    · exact hproj.inSlotNodup B' hB
  · intro B' hB'
    rcases state_updateAbsVals_mem_cases hall hA hB' with rfl | ⟨hB, _⟩
    · exact hout
    · exact hproj.outSlotNodup B' hB
  · intro σ hm
    rw [mem_stateValSymBs_iff] at hm ⊢
    rcases hm with ⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩
    · exact .inl ⟨id, v, hg, hc⟩
    · rcases state_updateAbsVals_mem_cases hall hA hB' with rfl | ⟨hB, _⟩
      · have hmem : σ ∈ vals'.flatMap valAllSymBs :=
          List.mem_flatMap.mpr ⟨v, hv, mem_valAllSymBs_iff.mpr hc⟩
        obtain ⟨u, hu, hcu⟩ := List.mem_flatMap.mp (hsb_sub σ hmem)
        exact .inr ⟨A, hmemA, u, hu, mem_valAllSymBs_iff.mp hcu⟩
      · exact .inr ⟨B', hB, v, hv, hc⟩
  · rintro σ τ (⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩)
    · exact .inl (.inl ⟨id, v, hg, hc⟩)
    · rcases state_updateAbsVals_mem_cases hall hA hB' with rfl | ⟨hB, _⟩
      · obtain ⟨u, hu, hcu⟩ := hany_sub σ τ ⟨v, hv, hc⟩
        exact .inl (.inr ⟨A, hmemA, u, hu, hcu⟩)
      · exact .inl (.inr ⟨B', hB, v, hv, hc⟩)
  · intro σ τ; constructor
    · rintro (⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · rcases state_updateAbsVals_mem_cases hall hA hB' with rfl | ⟨hB, _⟩
        · obtain ⟨u, hu, hcu⟩ := (hsymB_iff σ τ).mp ⟨v, hv, hc⟩
          exact .inr ⟨A, hmemA, u, hu, hcu⟩
        · exact .inr ⟨B', hB, v, hv, hc⟩
    · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · by_cases hBid : B.absId = A.absId
        · have hBA := abs_eq_of_nodup_absId hall hB hmemA hBid
          subst hBA
          obtain ⟨u, hu, hcu⟩ := (hsymB_iff σ τ).mpr ⟨v, hv, hc⟩
          exact .inr ⟨{ B with vals := vals' },
            List.mem_map.mpr ⟨B, hmemA, by simp⟩, u, hu, hcu⟩
        · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, v, hv, hc⟩

theorem StateProjWF.preserves_absClearValue {Ω : State} {A : RegionAbs} {v : Val}
    {pre suf : List Val} (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A) (hno : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A.vals = pre ++ [v] ++ suf) :
    StateProjWF (Ω.updateAbsVals A.absId (pre ++ suf)) := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hno_bor : v.hasNoBorrows = Bool.true := hasNoBorrows_of_hasNoLoansOrBorrows hno
  have hno_lm : v.activeLoansMutData = [] := activeLoansMutData_nil_of_hasNoLoansOrBorrows hno
  have hno_bm : v.activeBorrowsMutData = [] := activeBorrowsMutData_nil_of_hasNoLoansOrBorrows hno
  have hpl_eq : ({ A with vals := pre ++ suf } : RegionAbs).projLoansData = A.projLoansData := rfl
  have hpb_eq : ({ A with vals := pre ++ suf } : RegionAbs).projBorrowsData = A.projBorrowsData := rfl
  have hin : ({ A with vals := pre ++ suf } : RegionAbs).inSlotData.Nodup := by
    have hnd := hproj.inSlotNodup A hmemA
    simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, hpl_eq] at hnd ⊢
    simpa [hvals, hno_lm] using hnd
  have hout : ({ A with vals := pre ++ suf } : RegionAbs).outSlotData.Nodup := by
    have hnd := hproj.outSlotNodup A hmemA
    simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, hpb_eq] at hnd ⊢
    simpa [hvals, hno_bm] using hnd
  have hsub : ∀ u ∈ pre ++ suf, u ∈ A.vals := fun u hu => by
    rw [hvals]
    rcases List.mem_append.mp hu with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  refine hproj.preserves_updateAbsVals hall hA hin hout
    (fun σ hm => by
      obtain ⟨u, hu, hcu⟩ := List.mem_flatMap.mp hm
      exact List.mem_flatMap.mpr ⟨u, hsub u hu, hcu⟩)
    (fun σ τ ⟨u, hu, hcu⟩ => ⟨u, hsub u hu, hcu⟩)
    (fun σ τ => ⟨fun ⟨u, hu, hcu⟩ => ⟨u, hsub u hu, hcu⟩, fun ⟨u, hu, hcu⟩ => by
      rw [hvals] at hu
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with (hp | rfl) | hs
      · exact ⟨u, List.mem_append_left _ hp, hcu⟩
      · rw [valContainsSymBWithTy_eq_false_of_hasNoBorrows hno_bor] at hcu; cases hcu
      · exact ⟨u, List.mem_append_right _ hs, hcu⟩⟩)

theorem StateProjWF.preserves_absEndDupSharedBorrow {Ω : State} {A : RegionAbs}
    {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf) :
    StateProjWF (Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hpl_eq : ({ A with vals := pre ++ [.borrowShr ℓ τ₁] ++ suf } : RegionAbs).projLoansData = A.projLoansData := rfl
  have hpb_eq : ({ A with vals := pre ++ [.borrowShr ℓ τ₁] ++ suf } : RegionAbs).projBorrowsData = A.projBorrowsData := rfl
  have hin : ({ A with vals := pre ++ [.borrowShr ℓ τ₁] ++ suf } : RegionAbs).inSlotData.Nodup := by
    have hnd := hproj.inSlotNodup A hmemA
    simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, hpl_eq] at hnd ⊢
    simpa [hvals, Val.activeLoansMutData] using hnd
  have hout : ({ A with vals := pre ++ [.borrowShr ℓ τ₁] ++ suf } : RegionAbs).outSlotData.Nodup := by
    have hnd := hproj.outSlotNodup A hmemA
    simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, hpb_eq] at hnd ⊢
    simpa [hvals, Val.activeBorrowsMutData] using hnd
  have hsub : ∀ u ∈ pre ++ [.borrowShr ℓ τ₁] ++ suf, u ∈ A.vals := fun u hu => by
    rw [hvals]
    simp only [List.mem_append, List.mem_singleton] at hu ⊢
    rcases hu with (hp | rfl) | hs
    · exact .inl (.inl hp)
    · exact .inl (.inr (List.mem_cons_self))
    · exact .inr hs
  refine hproj.preserves_updateAbsVals hall hA hin hout
    (fun σ hm => by
      obtain ⟨u, hu, hcu⟩ := List.mem_flatMap.mp hm
      exact List.mem_flatMap.mpr ⟨u, hsub u hu, hcu⟩)
    (fun σ τ ⟨u, hu, hcu⟩ => ⟨u, hsub u hu, hcu⟩)
    (fun σ τ => ⟨fun ⟨u, hu, hcu⟩ => ⟨u, hsub u hu, hcu⟩, fun ⟨u, hu, hcu⟩ => by
      rw [hvals] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hu
      rcases hu with (hp | h1 | h2 | hF) | hs
      · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp), hcu⟩
      · subst h1; exact ⟨_, by simp, hcu⟩
      · subst h2; cases hcu
      · cases hF
      · exact ⟨u, List.mem_append_right _ hs, hcu⟩⟩)

theorem StateProjWF.preserves_absDeconstructPair {Ω : State} {A : RegionAbs}
    {v₀ v₁ : Val} {pre suf : List Val} (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf) :
    StateProjWF (Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hpl_eq : ({ A with vals := pre ++ [v₀, v₁] ++ suf } : RegionAbs).projLoansData = A.projLoansData := rfl
  have hpb_eq : ({ A with vals := pre ++ [v₀, v₁] ++ suf } : RegionAbs).projBorrowsData = A.projBorrowsData := rfl
  have hin : ({ A with vals := pre ++ [v₀, v₁] ++ suf } : RegionAbs).inSlotData.Nodup := by
    have hnd := hproj.inSlotNodup A hmemA
    simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, hpl_eq] at hnd ⊢
    simpa [hvals, Val.activeLoansMutData, List.append_assoc] using hnd
  have hout : ({ A with vals := pre ++ [v₀, v₁] ++ suf } : RegionAbs).outSlotData.Nodup := by
    have hnd := hproj.outSlotNodup A hmemA
    simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, hpb_eq] at hnd ⊢
    simpa [hvals, Val.activeBorrowsMutData, List.append_assoc] using hnd
  have hsb_eq : (pre ++ [v₀, v₁] ++ suf).flatMap valAllSymBs = A.vals.flatMap valAllSymBs := by
    simp [hvals, valAllSymBs, List.append_assoc]
  have hpair_mem : Val.pair v₀ v₁ ∈ A.vals := by rw [hvals]; simp
  refine hproj.preserves_updateAbsVals hall hA hin hout (fun σ hm => hsb_eq ▸ hm)
    (fun σ τ ⟨u, hu, hcu⟩ => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hu
      rcases hu with (hp | h0 | h1 | hF) | hs
      · exact ⟨u, by rw [hvals]; simp [hp], hcu⟩
      · subst h0; exact ⟨.pair u v₁, hpair_mem, by simp [valContainsAnySymWithTy, hcu]⟩
      · subst h1; exact ⟨.pair v₀ u, hpair_mem, by simp [valContainsAnySymWithTy, hcu]⟩
      · cases hF
      · exact ⟨u, by rw [hvals]; simp [hs], hcu⟩)
    (fun σ τ => by
      constructor
      · rintro ⟨u, hu, hcu⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hu
        rcases hu with (hp | h0 | h1 | hF) | hs
        · exact ⟨u, by rw [hvals]; simp [hp], hcu⟩
        · subst h0; exact ⟨.pair u v₁, hpair_mem, by simp [valContainsSymBWithTy, hcu]⟩
        · subst h1; exact ⟨.pair v₀ u, hpair_mem, by simp [valContainsSymBWithTy, hcu]⟩
        · cases hF
        · exact ⟨u, by rw [hvals]; simp [hs], hcu⟩
      · rintro ⟨u, hu, hcu⟩
        rw [hvals] at hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with (hp | rfl) | hs
        · exact ⟨u, by simp [hp], hcu⟩
        · simp only [valContainsSymBWithTy, Bool.or_eq_true] at hcu
          rcases hcu with h₀ | h₁
          · exact ⟨v₀, by simp, h₀⟩
          · exact ⟨v₁, by simp, h₁⟩
        · exact ⟨u, by simp [hs], hcu⟩)

theorem StateProjWF.preserves_absDeconstructSum {Ω : State} {A : RegionAbs}
    {w v : Val} {τ : Ty} {pre suf : List Val} (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A) (hw : w = .left v τ ∨ w = .right v τ)
    (hvals : A.vals = pre ++ [w] ++ suf) :
    StateProjWF (Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)) := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hlm : w.activeLoansMutData = v.activeLoansMutData := by rcases hw with rfl | rfl <;> rfl
  have hbm : w.activeBorrowsMutData = v.activeBorrowsMutData := by rcases hw with rfl | rfl <;> rfl
  have hsb : valAllSymBs w = valAllSymBs v := by rcases hw with rfl | rfl <;> rfl
  have hpl_eq : ({ A with vals := pre ++ [v] ++ suf } : RegionAbs).projLoansData = A.projLoansData := rfl
  have hpb_eq : ({ A with vals := pre ++ [v] ++ suf } : RegionAbs).projBorrowsData = A.projBorrowsData := rfl
  have hin : ({ A with vals := pre ++ [v] ++ suf } : RegionAbs).inSlotData.Nodup := by
    have hnd := hproj.inSlotNodup A hmemA
    simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, hpl_eq] at hnd ⊢
    simpa [hvals, hlm] using hnd
  have hout : ({ A with vals := pre ++ [v] ++ suf } : RegionAbs).outSlotData.Nodup := by
    have hnd := hproj.outSlotNodup A hmemA
    simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, hpb_eq] at hnd ⊢
    simpa [hvals, hbm] using hnd
  have hsb_eq : (pre ++ [v] ++ suf).flatMap valAllSymBs = A.vals.flatMap valAllSymBs := by
    simp [hvals, hsb]
  have hw_mem : w ∈ A.vals := by rw [hvals]; simp
  refine hproj.preserves_updateAbsVals hall hA hin hout (fun σ hm => hsb_eq ▸ hm)
    (fun σ τ' ⟨u, hu, hcu⟩ => by
      simp only [List.mem_append, List.mem_singleton] at hu
      rcases hu with (hp | rfl) | hs
      · exact ⟨u, by rw [hvals]; simp [hp], hcu⟩
      · exact ⟨w, hw_mem, by rcases hw with rfl | rfl <;> simpa [valContainsAnySymWithTy] using hcu⟩
      · exact ⟨u, by rw [hvals]; simp [hs], hcu⟩)
    (fun σ τ' => by
      constructor
      · rintro ⟨u, hu, hcu⟩
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with (hp | rfl) | hs
        · exact ⟨u, by rw [hvals]; simp [hp], hcu⟩
        · exact ⟨w, hw_mem, by rcases hw with rfl | rfl <;> simpa [valContainsSymBWithTy] using hcu⟩
        · exact ⟨u, by rw [hvals]; simp [hs], hcu⟩
      · rintro ⟨u, hu, hcu⟩
        rw [hvals] at hu
        simp only [List.mem_append, List.mem_singleton] at hu
        rcases hu with (hp | rfl) | hs
        · exact ⟨u, by simp [hp], hcu⟩
        · exact ⟨v, by simp, by rcases hw with rfl | rfl <;> simpa [valContainsSymBWithTy] using hcu⟩
        · exact ⟨u, by simp [hs], hcu⟩)

theorem StateProjWF.preserves_absPerm {Ω : State} {A : RegionAbs} {vals' : List Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.vals.Perm vals') :
    StateProjWF (Ω.updateAbsVals A.absId vals') := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hperm_lm : (vals'.flatMap Val.activeLoansMutData).Perm (A.vals.flatMap Val.activeLoansMutData) :=
    list_perm_flatMap Val.activeLoansMutData hperm.symm
  have hperm_bm : (vals'.flatMap Val.activeBorrowsMutData).Perm (A.vals.flatMap Val.activeBorrowsMutData) :=
    list_perm_flatMap Val.activeBorrowsMutData hperm.symm
  have hpl_eq : ({ A with vals := vals' } : RegionAbs).projLoansData = A.projLoansData := rfl
  have hpb_eq : ({ A with vals := vals' } : RegionAbs).projBorrowsData = A.projBorrowsData := rfl
  have hin : ({ A with vals := vals' } : RegionAbs).inSlotData.Nodup := by
    have hnd := hproj.inSlotNodup A hmemA
    simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, hpl_eq] at hnd ⊢
    exact ((hperm_lm.map _).append_right _).nodup_iff.mpr hnd
  have hout : ({ A with vals := vals' } : RegionAbs).outSlotData.Nodup := by
    have hnd := hproj.outSlotNodup A hmemA
    simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, hpb_eq] at hnd ⊢
    exact ((hperm_bm.map _).append_right _).nodup_iff.mpr hnd
  refine hproj.preserves_updateAbsVals hall hA hin hout
    (fun σ hm => by
      obtain ⟨u, hu, hcu⟩ := List.mem_flatMap.mp hm
      exact List.mem_flatMap.mpr ⟨u, hperm.mem_iff.mpr hu, hcu⟩)
    (fun σ τ ⟨u, hu, hcu⟩ => ⟨u, hperm.mem_iff.mpr hu, hcu⟩)
    (fun σ τ => ⟨fun ⟨u, hu, hcu⟩ => ⟨u, hperm.mem_iff.mpr hu, hcu⟩,
      fun ⟨u, hu, hcu⟩ => ⟨u, hperm.mem_iff.mp hu, hcu⟩⟩)

theorem StateProjWF.preserves_anonValue {Ω : State} {u : Unnamed} {v : Val}
    (hproj : StateProjWF Ω) (hfresh : Ω (.unnamed u) = none)
    (hclear : v.isAnonClearable = Bool.true) :
    StateProjWF (Ω.set (.unnamed u) v) := by
  refine hproj.of_projs_preserved rfl hproj.inSlotNodup hproj.outSlotNodup ?_ ?_ ?_
  · intro σ hm
    rw [mem_stateValSymBs_iff] at hm ⊢
    rcases hm with ⟨id, w, hg, hc⟩ | hA
    · simp only [State.set_apply] at hg; split at hg
      · cases hg
        rw [← mem_valAllSymBs_iff, valAllSymBs_eq_nil_of_isAnonClearable hclear] at hc
        cases hc
      · exact .inl ⟨id, w, hg, hc⟩
    · exact .inr hA
  · rintro σ τ (⟨id, w, hg, hc⟩ | hA)
    · simp only [State.set_apply] at hg; split at hg
      · cases hg; rw [valContainsAnySymWithTy_eq_false_of_isAnonClearable hclear] at hc; cases hc
      · exact .inl (.inl ⟨id, w, hg, hc⟩)
    · exact .inl (.inr hA)
  · intro σ τ; constructor
    · rintro (⟨id, w, hg, hc⟩ | hA)
      · simp only [State.set_apply] at hg; split at hg
        · cases hg; rw [valContainsSymBWithTy_eq_false_of_isAnonClearable hclear] at hc; cases hc
        · exact .inl ⟨id, w, hg, hc⟩
      · exact .inr hA
    · rintro (⟨id, w, hg, hc⟩ | hA)
      · by_cases hid : id = .unnamed u
        · subst hid; rw [hfresh] at hg; cases hg
        · exact .inl ⟨id, w, by simp [State.set_apply, hid, hg], hc⟩
      · exact .inr hA

private theorem state_abs_map_id_projs_of_update {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map (fun A => (A.absId, A.projs)) = Ω.abs.map (fun A => (A.absId, A.projs)) := by
  induction h generalizing w Ω' with
  | id _ => simp only [State.update, Option.some.injEq] at hupd; subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    simp only [State.updateAbsVals, List.map_map, Function.comp_def]
    exact List.map_congr_left fun B _ => by split <;> rfl
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd

private theorem valContainsSymBWithTy_eq_of_update_same {v u w v' : Val} {vh : ValHole}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (heq : ∀ σ τ, valContainsSymBWithTy w σ τ = valContainsSymBWithTy u σ τ) :
    ∀ σ τ, valContainsSymBWithTy v' σ τ = valContainsSymBWithTy v σ τ := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hvl hvu <;>
        try contradiction
      · obtain ⟨v₀', hvu₀, rfl⟩ := hvu; intro σ τ; simp only [valContainsSymBWithTy, ih₀ hvl hvu₀ σ τ]
      · obtain ⟨v₁', hvu₁, rfl⟩ := hvu; intro σ τ; simp only [valContainsSymBWithTy, ih₁ hvl hvu₁ σ τ]
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hvl hvu <;>
        try contradiction
      obtain ⟨v₀', hvu₀, rfl⟩ := hvu; intro σ τ; exact ih hvl hvu₀ σ τ
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Val.update, Option.some.injEq] at hvl hvu; subst hvl; subst hvu; exact heq
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl

private theorem stateContainsSymBWithTy_iff_of_update_eq {Ω Ω' : State} {h : Hole} {u w : Val}
    (hall : Ω.AllUniqueAbs) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (heq : ∀ σ τ, valContainsSymBWithTy w σ τ = valContainsSymBWithTy u σ τ)
    {σ : SymId} {τ : Ty} :
    stateContainsSymBWithTy Ω' σ τ ↔ stateContainsSymBWithTy Ω σ τ := by
  constructor
  · intro hc
    rcases stateContainsSymBWithTy_of_update hall hupd hc with h₀ | hw
    · exact h₀
    · rw [heq] at hw; exact stateContainsSymBWithTy_of_lookup hlook hw
  · intro hc
    rcases State.update_eq_root_cases hupd with
      ⟨id, rfl, _, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
    · rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
      · by_cases hid : id' = id
        · subst hid; change Ω.get? id' = some u at hlook; rw [hlook] at hg; cases hg; rw [← heq] at hcu
          exact .inl ⟨id', w, State.set_self .., hcu⟩
        · exact .inl ⟨id', u', by rw [State.set_ne _ _ hid]; exact hg, hcu⟩
      · exact .inr ⟨A', hA', u', hu', hcu⟩
    · cases hr : h.root with
      | id id =>
        simp only [Hole.ofRoot, hr, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
        subst hrupd
        have hvl : v_r.lookup (holeToValHole h) = some u := by
          have hl := hlook
          rw [← ofRoot_append_holeToValHole h,
            State.lookup_append (by simpa [Hole.ofRoot, hr, State.lookup] using hlook_r)] at hl
          exact hl
        rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
        · by_cases hid : id' = id
          · subst hid; rw [hlook_r] at hg; cases hg
            exact .inl ⟨id', v_r', State.set_self ..,
              by rw [valContainsSymBWithTy_eq_of_update_same hvl hv_upd heq σ τ]; exact hcu⟩
          · exact .inl ⟨id', u', by rw [State.set_ne _ _ hid]; exact hg, hcu⟩
        · exact .inr ⟨A', hA', u', hu', hcu⟩
      | abs absId idx =>
        simp only [Hole.ofRoot, hr, State.lookup] at hlook_r
        simp only [Hole.ofRoot, hr, State.update] at hrupd
        cases hfind : Ω.findAbs? absId with
        | none => rw [hfind] at hlook_r; cases hlook_r
        | some A =>
          rw [hfind] at hlook_r hrupd
          by_cases hlt : idx < A.vals.length
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
            have hlook_root : Ω.lookup (Hole.ofRoot h.root) = some v_r := by
              simp [Hole.ofRoot, hr, State.lookup, hfind, hlook_r]
            have hvl : v_r.lookup (holeToValHole h) = some u := by
              have hl := hlook
              rw [← ofRoot_append_holeToValHole h, State.lookup_append hlook_root] at hl
              exact hl
            rcases hc with ⟨id', u', hg, hcu⟩ | ⟨A', hA', u', hu', hcu⟩
            · exact .inl ⟨id', u', hg, hcu⟩
            · refine .inr ⟨if A'.absId == absId then { A' with vals := A.vals.set idx v_r' } else A',
                List.mem_map.mpr ⟨A', hA', rfl⟩, ?_⟩
              by_cases hBeq : A'.absId == absId
              · have hmemA := List.mem_of_find?_eq_some hfind
                have hAid : A.absId = absId := by simpa using List.find?_some hfind
                have hBA := abs_eq_of_nodup_absId hall hA' hmemA ((beq_iff_eq.mp hBeq).trans hAid.symm)
                subst hBA; simp only [hBeq, ↓reduceIte]; dsimp only at hlook_r
                obtain ⟨k, hk_eq⟩ := List.mem_iff_getElem?.mp hu'
                by_cases hki : k = idx
                · subst hki; rw [hlook_r] at hk_eq; cases hk_eq
                  exact ⟨v_r', List.mem_of_getElem? (List.getElem?_set_self hlt),
                    by rw [valContainsSymBWithTy_eq_of_update_same hvl hv_upd heq σ τ]; exact hcu⟩
                · exact ⟨u', List.mem_of_getElem? (i := k) (by rw [List.getElem?_set_ne (Ne.symm hki)]; exact hk_eq), hcu⟩
              · simp only [hBeq, Bool.false_eq_true, ↓reduceIte]; exact ⟨u', hu', hcu⟩
          · simp [hlt] at hrupd

theorem StateProjWF.preserves_botCongr {Ω Ω' : State} {h : Hole} {τ₁ τ₂ : Ty}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some (.bot τ₁)) (hupd : Ω.update h (.bot τ₂) = some Ω')
    (hty : EqUpToRegions τ₁ τ₂) :
    StateProjWF Ω' := by
  refine hproj.of_projs_preserved (state_abs_map_id_projs_of_update hupd)
    (RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd
      (by simp [Val.activeLoansMutData, List.Sublist.refl]) hproj.inSlotNodup)
    (RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd
      (eraseTyData_eq_of_eqUpToRegions hty).symm
      (by simp [Val.activeBorrowsMutData, List.Sublist.refl]) hproj.outSlotNodup)
    (fun σ hm => by
      rcases mem_stateValSymBs_of_update hall hupd hm with h₀ | hbot
      · exact h₀
      · simp [valAllSymBs] at hbot)
    (fun σ τ hc => by
      rcases stateContainsAnySymWithTy_of_update hall hupd hc with h₀ | hbot
      · exact .inl h₀
      · simp [valContainsAnySymWithTy] at hbot)
    (fun σ τ => stateContainsSymBWithTy_iff_of_update_eq hall hlook hupd (fun _ _ => rfl))

theorem StateProjWF.preserves_borrowCongr {Ω Ω' : State} {h : Hole} {ℓ : Loan}
    {τ₁ τ₂ : Ty} {v₁ v₂ : Val}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
      (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
    (hlook : Ω.lookup h = some v₁) (hupd : Ω.update h v₂ = some Ω')
    (hty : EqUpToRegions τ₁ τ₂) :
    StateProjWF Ω' := by
  have hlm : v₂.activeLoansMutData.Sublist v₁.activeLoansMutData := by
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.activeLoansMutData, List.Sublist.refl]
  have hbm : v₂.activeBorrowsMutData.Sublist v₁.activeBorrowsMutData := by
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.activeBorrowsMutData, List.Sublist.refl]
  have hty_eq : eraseTyData v₂.ty = eraseTyData v₁.ty := by
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [Val.ty, eraseTyData_eq_of_eqUpToRegions hty]
    · simp [Val.ty, eraseTyData_eq_of_eqUpToRegions hty]
  have hsb : ∀ σ τ, valContainsSymBWithTy v₂ σ τ = valContainsSymBWithTy v₁ σ τ := by
    intro _ _; rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  refine hproj.of_projs_preserved (state_abs_map_id_projs_of_update hupd)
    (RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd hlm hproj.inSlotNodup)
    (RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd hty_eq hbm hproj.outSlotNodup)
    (fun σ hm => by
      rcases mem_stateValSymBs_of_update hall hupd hm with h₀ | hv₂
      · exact h₀
      · rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [valAllSymBs] at hv₂)
    (fun σ τ hc => by
      rcases stateContainsAnySymWithTy_of_update hall hupd hc with h₀ | hv₂
      · exact .inl h₀
      · rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [valContainsAnySymWithTy] at hv₂)
    (fun σ τ => stateContainsSymBWithTy_iff_of_update_eq hall hlook hupd hsb)

private theorem valContainsSymBWithTy_imp_update {v u w v' : Val} {vh : ValHole}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    {σ : SymId} {τ : Ty} (hc : valContainsSymBWithTy v σ τ = Bool.true) :
    valContainsSymBWithTy v' σ τ = Bool.true ∨ valContainsSymBWithTy u σ τ = Bool.true := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hvl hvu <;>
        try contradiction
      · obtain ⟨v₀', hvu₀, rfl⟩ := hvu
        simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact (ih₀ hvl hvu₀ h0).imp_left Or.inl
        · exact .inl (.inr h1)
      · obtain ⟨v₁', hvu₁, rfl⟩ := hvu
        simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h0 | h1
        · exact .inl (.inl h0)
        · exact (ih₁ hvl hvu₁ h1).imp_left Or.inr
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.bind_none, Option.map_eq_some_iff] at hvl hvu <;>
        try contradiction
      obtain ⟨v₀', hvu₀, rfl⟩ := hvu
      exact ih (vh := vh') (v' := v₀') hvl hvu₀ hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact .inr hc
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl

private theorem stateContainsSymBWithTy_imp_update_env {Ω Ω₁ : State} {h : Hole} {u w : Val}
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω₁)
    {σ : SymId} {τ : Ty} (hc : stateContainsSymBWithTy Ω σ τ) :
    stateContainsSymBWithTy Ω₁ σ τ ∨ valContainsSymBWithTy u σ τ = Bool.true := by
  obtain ⟨id_r, vh, v_r, v_r', _, hget, hvl, hvu, rfl⟩ := stateUpdate_hole_env hnotInAbs hlook hupd
  rcases hc with ⟨id, x, hg, hcx⟩ | ⟨A, hA, x, hx, hcx⟩
  · by_cases hid : id = id_r
    · subst hid; rw [hget] at hg; cases hg
      rcases valContainsSymBWithTy_imp_update hvl hvu hcx with hv' | hu
      · exact .inl (.inl ⟨id, v_r', State.set_self .., hv'⟩)
      · exact .inr hu
    · exact .inl (.inl ⟨id, x, by simp [State.set_apply, hid, hg], hcx⟩)
  · exact .inl (.inr ⟨A, hA, x, hx, hcx⟩)

theorem StateProjWF.preserves_moveValue {Ω Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some v) (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none) :
    StateProjWF (Ω₁.set (.unnamed u) v) := by
  have habs₁ : Ω₁.abs = Ω.abs := State.abs_of_update_insideAbs_false hupd hnotInAbs
  have hprojs_map : (Ω₁.set (.unnamed u) v).abs.map (fun A => (A.absId, A.projs)) =
      Ω.abs.map (fun A => (A.absId, A.projs)) := by simp [habs₁]
  refine hproj.of_projs_preserved hprojs_map
    (fun A hA => hproj.inSlotNodup A (habs₁ ▸ hA))
    (fun A hA => hproj.outSlotNodup A (habs₁ ▸ hA))
    (fun σ hm => by
      rw [mem_stateValSymBs_iff] at hm ⊢
      rcases hm with ⟨id, w, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
      · simp only [State.set_apply] at hg; split at hg
        · cases hg; exact mem_stateValSymBs_iff.mp (mem_stateValSymBs_of_lookup hlook hc)
        · rcases mem_stateValSymBs_of_update hall hupd
            (mem_stateValSymBs_iff.mpr (.inl ⟨id, w, hg, hc⟩)) with h₀ | hbot
          · exact mem_stateValSymBs_iff.mp h₀
          · simp [valAllSymBs] at hbot
      · rcases mem_stateValSymBs_of_update hall hupd
          (mem_stateValSymBs_iff.mpr (.inr ⟨A, hA, w, hw, hc⟩)) with h₀ | hbot
        · exact mem_stateValSymBs_iff.mp h₀
        · simp [valAllSymBs] at hbot)
    (fun σ τ' hc => by
      rcases hc with ⟨id, w, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
      · simp only [State.set_apply] at hg; split at hg
        · cases hg; exact .inl (stateContainsAnySymWithTy_of_lookup hlook hc)
        · rcases stateContainsAnySymWithTy_of_update hall hupd (.inl ⟨id, w, hg, hc⟩) with h₀ | hbot
          · exact .inl h₀
          · simp [valContainsAnySymWithTy] at hbot
      · rcases stateContainsAnySymWithTy_of_update hall hupd (.inr ⟨A, hA, w, hw, hc⟩) with h₀ | hbot
        · exact .inl h₀
        · simp [valContainsAnySymWithTy] at hbot)
    (fun σ τ' => by
      constructor
      · rintro (⟨id, w, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩)
        · simp only [State.set_apply] at hg; split at hg
          · cases hg; exact stateContainsSymBWithTy_of_lookup hlook hc
          · rcases stateContainsSymBWithTy_of_update hall hupd (.inl ⟨id, w, hg, hc⟩) with h₀ | hbot
            · exact h₀
            · simp [valContainsSymBWithTy] at hbot
        · rcases stateContainsSymBWithTy_of_update hall hupd (.inr ⟨A, hA, w, hw, hc⟩) with h₀ | hbot
          · exact h₀
          · simp [valContainsSymBWithTy] at hbot
      · intro hc
        rcases stateContainsSymBWithTy_imp_update_env hnotInAbs hlook hupd hc with h₁ | hv
        · rcases h₁ with ⟨id, w, hg, hcw⟩ | ⟨A, hA, w, hw, hcw⟩
          · have hne : id ≠ .unnamed u := fun heq => by subst heq; rw [hfresh] at hg; cases hg
            exact .inl ⟨id, w, by simp [State.set_apply, hne, hg], hcw⟩
          · exact .inr ⟨A, hA, w, hw, hcw⟩
        · exact .inl ⟨.unnamed u, v, State.set_self .., hv⟩)

theorem StateProjWF.preserves_toSymbolic {Ω Ω' : State} {h : Hole} {v : Val} {σ₀ : SymId} {τ : Ty}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω.FreshSym σ₀) (hupd : Ω.update h (.sym σ₀ τ) = some Ω') (hty : v.ty = τ) :
    StateProjWF Ω' := by
  have hlm : (Val.sym σ₀ τ).activeLoansMutData.Sublist v.activeLoansMutData := by
    simp [Val.activeLoansMutData]
  have hbm : (Val.sym σ₀ τ).activeBorrowsMutData.Sublist v.activeBorrowsMutData := by
    simp [Val.activeBorrowsMutData]
  have hty_eq : eraseTyData (Val.sym σ₀ τ).ty = eraseTyData v.ty := by
    simp [Val.ty, hty]
  have hsb : ∀ σ τ', valContainsSymBWithTy (.sym σ₀ τ) σ τ' = valContainsSymBWithTy v σ τ' := by
    intro σ τ'; rw [valContainsSymBWithTy_eq_false_of_isPlainVal hplain]; rfl
  refine hproj.of_projs_preserved (state_abs_map_id_projs_of_update hupd)
    (RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd hlm hproj.inSlotNodup)
    (RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd hty_eq hbm hproj.outSlotNodup)
    (fun σ hm => by
      rcases mem_stateValSymBs_of_update hall hupd hm with h₀ | hsym
      · exact h₀
      · simp [valAllSymBs] at hsym)
    (fun σ τ' hc => by
      rcases stateContainsAnySymWithTy_of_update hall hupd hc with h₀ | hsym
      · exact .inl h₀
      · simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at hsym
        rcases hsym with ⟨rfl, rfl⟩
        exact .inr fun A hA ℓ τ₀ hkp => hfresh (.inr ⟨A, hA, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true,
            List.any_eq_true]
          exact .inr ⟨_, hkp, by simp [AbsProj.containsSym]⟩⟩))
    (fun σ τ' => stateContainsSymBWithTy_iff_of_update_eq hall hlook hupd hsb)

theorem StateProjWF.preserves_freshMutLoan {Ω Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan}
    {τ : Ty} {u : Unnamed}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some v) (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h (.loanMut ℓ τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none) :
    StateProjWF (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) := by
  have habs₁ : Ω₁.abs = Ω.abs := State.abs_of_update_insideAbs_false hupd hnotInAbs
  have hprojs_map : (Ω₁.set (.unnamed u) (.borrowMut ℓ v)).abs.map (fun A => (A.absId, A.projs)) =
      Ω.abs.map (fun A => (A.absId, A.projs)) := by simp [habs₁]
  refine hproj.of_projs_preserved hprojs_map
    (fun A hA => hproj.inSlotNodup A (habs₁ ▸ hA))
    (fun A hA => hproj.outSlotNodup A (habs₁ ▸ hA))
    (fun σ hm => by
      rw [mem_stateValSymBs_iff] at hm ⊢
      rcases hm with ⟨id, w, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
      · simp only [State.set_apply] at hg; split at hg
        · cases hg; exact mem_stateValSymBs_iff.mp (mem_stateValSymBs_of_lookup hlook hc)
        · rcases mem_stateValSymBs_of_update hall hupd
            (mem_stateValSymBs_iff.mpr (.inl ⟨id, w, hg, hc⟩)) with h₀ | hlm
          · exact mem_stateValSymBs_iff.mp h₀
          · simp [valAllSymBs] at hlm
      · rcases mem_stateValSymBs_of_update hall hupd
          (mem_stateValSymBs_iff.mpr (.inr ⟨A, hA, w, hw, hc⟩)) with h₀ | hlm
        · exact mem_stateValSymBs_iff.mp h₀
        · simp [valAllSymBs] at hlm)
    (fun σ τ' hc => by
      rcases hc with ⟨id, w, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
      · simp only [State.set_apply] at hg; split at hg
        · cases hg; exact .inl (stateContainsAnySymWithTy_of_lookup hlook hc)
        · rcases stateContainsAnySymWithTy_of_update hall hupd (.inl ⟨id, w, hg, hc⟩) with h₀ | hlm
          · exact .inl h₀
          · simp [valContainsAnySymWithTy] at hlm
      · rcases stateContainsAnySymWithTy_of_update hall hupd (.inr ⟨A, hA, w, hw, hc⟩) with h₀ | hlm
        · exact .inl h₀
        · simp [valContainsAnySymWithTy] at hlm)
    (fun σ τ' => by
      constructor
      · rintro (⟨id, w, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩)
        · simp only [State.set_apply] at hg; split at hg
          · cases hg; exact stateContainsSymBWithTy_of_lookup hlook hc
          · rcases stateContainsSymBWithTy_of_update hall hupd (.inl ⟨id, w, hg, hc⟩) with h₀ | hlm
            · exact h₀
            · simp [valContainsSymBWithTy] at hlm
        · rcases stateContainsSymBWithTy_of_update hall hupd (.inr ⟨A, hA, w, hw, hc⟩) with h₀ | hlm
          · exact h₀
          · simp [valContainsSymBWithTy] at hlm
      · intro hc
        rcases stateContainsSymBWithTy_imp_update_env hnotInAbs hlook hupd hc with h₁ | hv
        · rcases h₁ with ⟨id, w, hg, hcw⟩ | ⟨A, hA, w, hw, hcw⟩
          · have hne : id ≠ .unnamed u := fun heq => by subst heq; rw [hfresh] at hg; cases hg
            exact .inl ⟨id, w, by simp [State.set_apply, hne, hg], hcw⟩
          · exact .inr ⟨A, hA, w, hw, hcw⟩
        · exact .inl ⟨.unnamed u, .borrowMut ℓ v, State.set_self .., hv⟩)

theorem StateProjWF.preserves_freshSharedLoan {Ω Ω' : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h (.loanShr ℓ v) = some Ω') :
    StateProjWF Ω' := by
  have hlm : (Val.loanShr ℓ v).activeLoansMutData.Sublist v.activeLoansMutData := by
    simp [Val.activeLoansMutData, List.Sublist.refl]
  have hbm : (Val.loanShr ℓ v).activeBorrowsMutData.Sublist v.activeBorrowsMutData := by
    simp [Val.activeBorrowsMutData, List.Sublist.refl]
  refine hproj.of_projs_preserved (state_abs_map_id_projs_of_update hupd)
    (RegionAbs.inSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd hlm hproj.inSlotNodup)
    (RegionAbs.outSlotData_nodup_of_updateAbsVals_sublist hall hlook hupd rfl hbm hproj.outSlotNodup)
    (fun σ hm => by
      rcases mem_stateValSymBs_of_update hall hupd hm with h₀ | hls
      · exact h₀
      · exact mem_stateValSymBs_of_lookup hlook (by simpa [valContainsSymB] using mem_valAllSymBs_iff.mp hls))
    (fun σ τ hc => by
      rcases stateContainsAnySymWithTy_of_update hall hupd hc with h₀ | hls
      · exact .inl h₀
      · exact .inl (stateContainsAnySymWithTy_of_lookup hlook hls))
    (fun σ τ => stateContainsSymBWithTy_iff_of_update_eq hall hlook hupd (fun _ _ => rfl))

theorem StateProjWF.preserves_reborrowMutBorrow {Ω Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some (.borrowMut ℓ₀ v)) (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none) :
    StateProjWF (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
  have habs₁ : Ω₁.abs = Ω.abs := State.abs_of_update_insideAbs_false hupd hnotInAbs
  have hprojs_map : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).abs.map (fun A => (A.absId, A.projs)) =
      Ω.abs.map (fun A => (A.absId, A.projs)) := by simp [habs₁]
  refine hproj.of_projs_preserved hprojs_map
    (fun A hA => hproj.inSlotNodup A (habs₁ ▸ hA))
    (fun A hA => hproj.outSlotNodup A (habs₁ ▸ hA))
    (fun σ hm => by
      rw [mem_stateValSymBs_iff] at hm ⊢
      rcases hm with ⟨id, w, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
      · simp only [State.set_apply] at hg; split at hg
        · cases hg; cases hc
        · rcases mem_stateValSymBs_of_update hall hupd
            (mem_stateValSymBs_iff.mpr (.inl ⟨id, w, hg, hc⟩)) with h₀ | hbm
          · exact mem_stateValSymBs_iff.mp h₀
          · exact mem_stateValSymBs_iff.mp (mem_stateValSymBs_of_lookup hlook (by
              simpa [valContainsSymB] using mem_valAllSymBs_iff.mp hbm))
      · rcases mem_stateValSymBs_of_update hall hupd
          (mem_stateValSymBs_iff.mpr (.inr ⟨A, hA, w, hw, hc⟩)) with h₀ | hbm
        · exact mem_stateValSymBs_iff.mp h₀
        · exact mem_stateValSymBs_iff.mp (mem_stateValSymBs_of_lookup hlook (by
            simpa [valContainsSymB] using mem_valAllSymBs_iff.mp hbm)))
    (fun σ τ' hc => by
      rcases hc with ⟨id, w, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
      · simp only [State.set_apply] at hg; split at hg
        · cases hg; simp [valContainsAnySymWithTy] at hc
        · rcases stateContainsAnySymWithTy_of_update hall hupd (.inl ⟨id, w, hg, hc⟩) with h₀ | hbm
          · exact .inl h₀
          · exact .inl (stateContainsAnySymWithTy_of_lookup hlook hbm)
      · rcases stateContainsAnySymWithTy_of_update hall hupd (.inr ⟨A, hA, w, hw, hc⟩) with h₀ | hbm
        · exact .inl h₀
        · exact .inl (stateContainsAnySymWithTy_of_lookup hlook hbm))
    (fun σ τ' => by
      constructor
      · rintro (⟨id, w, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩)
        · simp only [State.set_apply] at hg; split at hg
          · cases hg; simp [valContainsSymBWithTy] at hc
          · rcases stateContainsSymBWithTy_of_update hall hupd (.inl ⟨id, w, hg, hc⟩) with h₀ | hbm
            · exact h₀
            · exact stateContainsSymBWithTy_of_lookup hlook hbm
        · rcases stateContainsSymBWithTy_of_update hall hupd (.inr ⟨A, hA, w, hw, hc⟩) with h₀ | hbm
          · exact h₀
          · exact stateContainsSymBWithTy_of_lookup hlook hbm
      · intro hc
        have hc₁ : stateContainsSymBWithTy Ω₁ σ τ' :=
          (stateContainsSymBWithTy_iff_of_update_eq hall hlook hupd (fun _ _ => rfl)).mpr hc
        rcases hc₁ with ⟨id, w, hg, hcw⟩ | ⟨A, hA, w, hw, hcw⟩
        · have hne : id ≠ .unnamed u := fun heq => by subst heq; rw [hfresh] at hg; cases hg
          exact .inl ⟨id, w, by simp [State.set_apply, hne, hg], hcw⟩
        · exact .inr ⟨A, hA, w, hw, hcw⟩)

theorem StateProjWF.preserves_freshSharedBorrow {Ω : State} {u : Unnamed} {ℓ : Loan} {τ : Ty}
    (hproj : StateProjWF Ω) (hfresh : Ω (.unnamed u) = none) :
    StateProjWF (Ω.set (.unnamed u) (.borrowShr ℓ τ)) := by
  refine hproj.of_projs_preserved rfl hproj.inSlotNodup hproj.outSlotNodup ?_ ?_ ?_
  · intro σ hm
    rw [mem_stateValSymBs_iff] at hm ⊢
    rcases hm with ⟨id, w, hg, hc⟩ | hA
    · simp only [State.set_apply] at hg; split at hg
      · cases hg; simp [valContainsSymB] at hc
      · exact .inl ⟨id, w, hg, hc⟩
    · exact .inr hA
  · rintro σ τ' (⟨id, w, hg, hc⟩ | hA)
    · simp only [State.set_apply] at hg; split at hg
      · cases hg; simp [valContainsAnySymWithTy] at hc
      · exact .inl (.inl ⟨id, w, hg, hc⟩)
    · exact .inl (.inr hA)
  · intro σ τ'; constructor
    · rintro (⟨id, w, hg, hc⟩ | hA)
      · simp only [State.set_apply] at hg; split at hg
        · cases hg; simp [valContainsSymBWithTy] at hc
        · exact .inl ⟨id, w, hg, hc⟩
      · exact .inr hA
    · rintro (⟨id, w, hg, hc⟩ | hA)
      · have hne : id ≠ .unnamed u := fun heq => by subst heq; rw [hfresh] at hg; cases hg
        exact .inl ⟨id, w, by simp [State.set_apply, hne, hg], hc⟩
      · exact .inr hA

private theorem valContainsLoan_of_mem_activeLoansMutData : ∀ {v : Val} {ℓ d},
    (ℓ, d) ∈ v.activeLoansMutData → v.containsLoan ℓ = Bool.true := by
  intro v ℓ d h
  induction v with
  | left _ _ ih => exact ih h
  | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.activeLoansMutData, List.mem_append] at h
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact h.elim (fun h₀ => .inl (ih₀ h₀)) (fun h₁ => .inr (ih₁ h₁))
  | loanMut _ _ =>
    simp only [Val.activeLoansMutData, List.mem_singleton, Prod.mk.injEq] at h
    simp [Val.containsLoan, h.1]
  | loanShr _ _ ih =>
    simp only [Val.activeLoansMutData] at h
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact .inr (ih h)
  | borrowMut _ _ ih =>
    simp only [Val.activeLoansMutData] at h
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact .inr (ih h)
  | _ => simp [Val.activeLoansMutData] at h

private theorem valContainsLoan_of_mem_activeBorrowsMutData : ∀ {v : Val} {ℓ d},
    (ℓ, d) ∈ v.activeBorrowsMutData → v.containsLoan ℓ = Bool.true := by
  intro v ℓ d h
  induction v with
  | left _ _ ih => exact ih h
  | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.activeBorrowsMutData, List.mem_append] at h
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact h.elim (fun h₀ => .inl (ih₀ h₀)) (fun h₁ => .inr (ih₁ h₁))
  | loanShr _ _ ih =>
    simp only [Val.activeBorrowsMutData] at h
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact .inr (ih h)
  | borrowMut _ _ ih =>
    simp only [Val.activeBorrowsMutData, List.mem_singleton, Prod.mk.injEq] at h
    simp [Val.containsLoan, h.1]
  | _ => simp [Val.activeBorrowsMutData] at h

theorem StateProjWF.preserves_substLoan {Ω : State} {ℓ_new ℓ_old : Loan}
    (hproj : StateProjWF Ω) (hfresh : Ω.FreshLoan ℓ_new) :
    StateProjWF (Ω.substLoan ℓ_new ℓ_old) := by
  let subL : Loan → Loan := fun ℓ => if ℓ == ℓ_old then ℓ_new else ℓ
  have hinj_on : ∀ {A : RegionAbs}, A ∈ Ω.abs →
      ∀ ℓ₁ ℓ₂ : Loan, A.containsLoan ℓ₁ = Bool.true → A.containsLoan ℓ₂ = Bool.true →
        subL ℓ₁ = subL ℓ₂ → ℓ₁ = ℓ₂ := by
    intro A hA ℓ₁ ℓ₂ hc₁ hc₂ heq
    have hne₁ : ℓ₁ ≠ ℓ_new := fun h => hfresh (.inr ⟨A, hA, h ▸ hc₁⟩)
    have hne₂ : ℓ₂ ≠ ℓ_new := fun h => hfresh (.inr ⟨A, hA, h ▸ hc₂⟩)
    dsimp only [subL] at heq
    by_cases h1 : ℓ₁ = ℓ_old <;> by_cases h2 : ℓ₂ = ℓ_old
    · exact h1.trans h2.symm
    · simp [h1, h2] at heq; exact absurd heq.symm hne₂
    · simp [h1, h2] at heq; exact absurd heq hne₁
    · simp [h1, h2] at heq; exact heq
  have hlm_subst : ∀ v : Val, (v.substLoan ℓ_new ℓ_old).activeLoansMutData =
      v.activeLoansMutData.map (fun x => (subL x.1, x.2)) := by
    intro v; induction v <;> simp [Val.substLoan, Val.activeLoansMutData, subL, *]
  have hbm_subst : ∀ v : Val, (v.substLoan ℓ_new ℓ_old).activeBorrowsMutData =
      v.activeBorrowsMutData.map (fun x => (subL x.1, x.2)) := by
    intro v; induction v with
    | borrowMut _ _ ih => simp [Val.substLoan, Val.activeBorrowsMutData, Val.ty_substLoan, subL]
    | _ => simp [Val.substLoan, Val.activeBorrowsMutData, *]
  have hpl_subst : ∀ ps : List AbsProj,
      (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filterMap AbsProj.projLoansSlotData? =
        ps.filterMap AbsProj.projLoansSlotData? := by
    intro ps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, AbsProj.substLoan, List.filterMap_cons]
      cases p <;> simp only [AbsProj.projLoansSlotData?] <;> first | exact ih | (cases giveBackDataTy? _ _ <;> simp [ih])
  have hpb_subst : ∀ ps : List AbsProj,
      (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).filterMap AbsProj.projBorrowsSlotData? =
        ps.filterMap AbsProj.projBorrowsSlotData? := by
    intro ps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, AbsProj.substLoan, List.filterMap_cons]
      cases p <;> simp only [AbsProj.projBorrowsSlotData?] <;> first | exact ih | (cases giveBackDataTy? _ _ <;> simp [ih])
  let subSlot : SlotKey × DataTy → SlotKey × DataTy := fun (k, d) =>
    (match k with
     | .loan ℓ => SlotKey.loan (subL ℓ)
     | .symProj σ R => .symProj σ R
     | .pending ℓ R => .pending ℓ R
     | .childOut c i => .childOut c i, d)
  have hnodup_map_on : ∀ {α β : Type} {f : α → β} {xs : List α},
      xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup := by
    intro α β f xs hnd hinj
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
      refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
      rintro ⟨y, hy, hxy⟩
      exact hnd.1 (hinj y (.tail _ hy) x (.head _) hxy ▸ hy)
  have hmap_slot_nodup : ∀ {A : RegionAbs}, A ∈ Ω.abs →
      ∀ {xs : List (SlotKey × DataTy)}, xs.Nodup →
      (∀ ℓ d, (.loan ℓ, d) ∈ xs → A.containsLoan ℓ = Bool.true) →
      (xs.map subSlot).Nodup := by
    intro A hA xs hnd hc
    refine hnodup_map_on hnd ?_
    rintro ⟨k₁, d₁⟩ h₁ ⟨k₂, d₂⟩ h₂ heq
    simp only [subSlot, Prod.mk.injEq] at heq
    rcases heq with ⟨hk, rfl⟩
    cases k₁ with
    | loan ℓ₁ =>
      cases k₂ with
      | loan ℓ₂ =>
        exact congrArg (·, d₁) (congrArg SlotKey.loan (hinj_on hA _ _ (hc _ _ h₁) (hc _ _ h₂) (SlotKey.loan.inj hk)))
      | symProj _ _ | pending _ _ | childOut _ _ => cases hk
    | symProj σ₁ R₁ =>
      cases k₂ with
      | symProj σ₂ R₂ => simp only [SlotKey.symProj.injEq] at hk; simp [hk]
      | loan _ | pending _ _ | childOut _ _ => cases hk
    | pending ℓ₁ R₁ =>
      cases k₂ with
      | pending ℓ₂ R₂ => simp only [SlotKey.pending.injEq] at hk; simp [hk]
      | loan _ | symProj _ _ | childOut _ _ => cases hk
    | childOut c₁ i₁ =>
      cases k₂ with
      | childOut c₂ i₂ => simp only [SlotKey.childOut.injEq] at hk; simp [hk]
      | loan _ | symProj _ _ | pending _ _ => cases hk
  have hpl_symProj : ∀ (ps : List AbsProj) (k : SlotKey) (d : DataTy),
      (k, d) ∈ ps.filterMap AbsProj.projLoansSlotData? → ∃ σ R, k = .symProj σ R := by
    intro ps k d hm
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hm
    cases p with
    | projLoans σ τ R =>
      simp only [AbsProj.projLoansSlotData?] at hp
      cases hgb : giveBackDataTy? R τ with
      | none => rw [hgb] at hp; cases hp
      | some dty => rw [hgb] at hp; cases hp; exact ⟨σ, R, rfl⟩
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
  have hpb_symProj : ∀ (ps : List AbsProj) (k : SlotKey) (d : DataTy),
      (k, d) ∈ ps.filterMap AbsProj.projBorrowsSlotData? → ∃ σ R, k = .symProj σ R := by
    intro ps k d hm
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hm
    cases p with
    | projBorrows σ τ R =>
      simp only [AbsProj.projBorrowsSlotData?] at hp
      cases hgb : giveBackDataTy? R τ with
      | none => rw [hgb] at hp; cases hp
      | some dty => rw [hgb] at hp; cases hp; exact ⟨σ, R, rfl⟩
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
  have hval_sb : ∀ v : Val, valAllSymBs (v.substLoan ℓ_new ℓ_old) = valAllSymBs v := by
    intro v; induction v <;> simp [Val.substLoan, valAllSymBs, *]
  have hval_any : ∀ v σ τ, valContainsAnySymWithTy (v.substLoan ℓ_new ℓ_old) σ τ =
      valContainsAnySymWithTy v σ τ := by
    intro v σ τ; induction v <;> simp [Val.substLoan, valContainsAnySymWithTy, *]
  have hval_symB : ∀ v σ τ, valContainsSymBWithTy (v.substLoan ℓ_new ℓ_old) σ τ =
      valContainsSymBWithTy v σ τ := by
    intro v σ τ; induction v <;> simp [Val.substLoan, valContainsSymBWithTy, *]
  have hsymB_iff : ∀ σ τ, stateContainsSymBWithTy (Ω.substLoan ℓ_new ℓ_old) σ τ ↔
      stateContainsSymBWithTy Ω σ τ := by
    intro σ τ; constructor
    · rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, w, hw, hc⟩)
      · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg
        obtain ⟨v, hv, rfl⟩ := hg; rw [hval_symB] at hc; exact .inl ⟨id, v, hv, hc⟩
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        rw [hval_symB] at hc; exact .inr ⟨A, hA, v, hv, hc⟩
    · rintro (⟨id, v, hv, hc⟩ | ⟨A, hA, v, hv, hc⟩)
      · exact .inl ⟨id, v.substLoan ℓ_new ℓ_old, by simp [State.substLoan_apply, hv],
          by rw [hval_symB]; exact hc⟩
      · exact .inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨A, hA, rfl⟩,
          v.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨v, hv, rfl⟩, by rw [hval_symB]; exact hc⟩
  have hsb_type_iff : ∀ σ τ, StateSymBType (Ω.substLoan ℓ_new ℓ_old) σ τ ↔ StateSymBType Ω σ τ := by
    intro σ τ; constructor
    · rintro (hv | ⟨B, hB, ℓ, hkp⟩)
      · exact .inl ((hsymB_iff σ τ).mp hv)
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hkp
        cases p with
        | keyPres ℓ₀ σ₀ τ₀ =>
          simp only [AbsProj.substLoan, AbsProj.keyPres.injEq] at hpeq
          rcases hpeq with ⟨_, rfl, rfl⟩
          exact .inr ⟨A, hA, ℓ₀, hp⟩
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
    · rintro (hv | ⟨A, hA, ℓ, hkp⟩)
      · exact .inl ((hsymB_iff σ τ).mpr hv)
      · exact .inr ⟨A.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨A, hA, rfl⟩, subL ℓ,
          List.mem_map.mpr ⟨.keyPres ℓ σ τ, hkp, rfl⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    have hin_eq : (A.substLoan ℓ_new ℓ_old).inSlotData = A.inSlotData.map subSlot := by
      simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
        RegionAbs.substLoan, List.map_append]
      congr 1
      · rw [List.flatMap_map, List.map_flatMap, List.map_map, List.map_flatMap]
        congr 1; funext v; rw [hlm_subst, List.map_map]; rfl
      · rw [hpl_subst]
        exact (List.map_congr_left fun x hx => by
          obtain ⟨σ, R, hk⟩ := hpl_symProj A.projs x.1 x.2 hx
          rcases x with ⟨k, d⟩; dsimp only at hk; subst hk; rfl).trans (List.map_id _) |>.symm
    rw [hin_eq]
    refine hmap_slot_nodup hA (hproj.inSlotNodup A hA) fun ℓ d hm => ?_
    simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
      List.mem_append, List.mem_map] at hm
    rcases hm with ⟨⟨ℓ', d'⟩, hm', heq⟩ | hm'
    · cases heq
      obtain ⟨v, hv, hvm⟩ := List.mem_flatMap.mp hm'
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨v, hv, valContainsLoan_of_mem_activeLoansMutData hvm⟩
    · obtain ⟨σ, R, hk⟩ := hpl_symProj A.projs (.loan ℓ) d hm'
      cases hk
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    have hout_eq : (A.substLoan ℓ_new ℓ_old).outSlotData = A.outSlotData.map subSlot := by
      simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
        RegionAbs.substLoan, List.map_append]
      congr 1
      · rw [List.flatMap_map, List.map_flatMap, List.map_map, List.map_flatMap]
        congr 1; funext v; rw [hbm_subst, List.map_map]; rfl
      · rw [hpb_subst]
        exact (List.map_congr_left fun x hx => by
          obtain ⟨σ, R, hk⟩ := hpb_symProj A.projs x.1 x.2 hx
          rcases x with ⟨k, d⟩; dsimp only at hk; subst hk; rfl).trans (List.map_id _) |>.symm
    rw [hout_eq]
    refine hmap_slot_nodup hA (hproj.outSlotNodup A hA) fun ℓ d hm => ?_
    simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
      List.mem_append, List.mem_map] at hm
    rcases hm with ⟨⟨ℓ', d'⟩, hm', heq⟩ | hm'
    · cases heq
      obtain ⟨v, hv, hbm_v⟩ := List.mem_flatMap.mp hm'
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨v, hv, valContainsLoan_of_mem_activeBorrowsMutData hbm_v⟩
    · obtain ⟨σ, R, hk⟩ := hpb_symProj A.projs (.loan ℓ) d hm'
      cases hk
  · intro B hB ℓ σ τ hkp hm
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hkp
    cases p with
    | keyPres ℓ₀ σ₀ τ₀ =>
      simp only [AbsProj.substLoan, AbsProj.keyPres.injEq] at hpeq
      rcases hpeq with ⟨_, hσ, hτ⟩; rw [hσ, hτ] at hp
      rw [mem_stateValSymBs_iff] at hm
      rcases hm with ⟨id, w, hg, hcw⟩ | ⟨B', hB', w, hw, hcw⟩
      · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg
        obtain ⟨v, hv, rfl⟩ := hg
        have hcw' : valContainsSymB σ v = Bool.true := by
          simpa [← mem_valAllSymBs_iff, hval_sb] using mem_valAllSymBs_iff.mpr hcw
        exact hproj.noKeyPresInValSymBs A hA ℓ₀ σ τ hp (mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hv, hcw'⟩))
      · obtain ⟨A', hA', rfl⟩ := List.mem_map.mp hB'
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        have hcw' : valContainsSymB σ v = Bool.true := by
          simpa [← mem_valAllSymBs_iff, hval_sb] using mem_valAllSymBs_iff.mpr hcw
        exact hproj.noKeyPresInValSymBs A hA ℓ₀ σ τ hp (mem_stateValSymBs_iff.mpr (.inr ⟨A', hA', v, hv, hcw'⟩))
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
  · intro B hB ℓ σ τ hkp ⟨τ', hca⟩
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hkp
    cases p with
    | keyPres ℓ₀ σ₀ τ₀ =>
      simp only [AbsProj.substLoan, AbsProj.keyPres.injEq] at hpeq
      rcases hpeq with ⟨_, hσ, hτ⟩; rw [hσ, hτ] at hp
      rcases hca with ⟨id, w, hg, hcw⟩ | ⟨B', hB', w, hw, hcw⟩
      · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg
        obtain ⟨v, hv, rfl⟩ := hg; rw [hval_any] at hcw
        exact hproj.noKeyPresInValSyms A hA ℓ₀ σ τ hp ⟨τ', .inl ⟨id, v, hv, hcw⟩⟩
      · obtain ⟨A', hA', rfl⟩ := List.mem_map.mp hB'
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        rw [hval_any] at hcw
        exact hproj.noKeyPresInValSyms A hA ℓ₀ σ τ hp ⟨τ', .inr ⟨A', hA', v, hv, hcw⟩⟩
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
  · intro B₁ hB₁ ℓ₁ σ τ₁ hkp₁ B₂ hB₂ ℓ₂ τ₂ hkp₂
    obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := List.mem_map.mp hB₂
    obtain ⟨p₁, hp₁, hpeq₁⟩ := List.mem_map.mp hkp₁
    obtain ⟨p₂, hp₂, hpeq₂⟩ := List.mem_map.mp hkp₂
    cases p₁ with
    | keyPres ℓ₁' σ₁' τ₁' =>
      cases p₂ with
      | keyPres ℓ₂' σ₂' τ₂' =>
        simp only [AbsProj.substLoan, AbsProj.keyPres.injEq] at hpeq₁ hpeq₂
        rcases hpeq₁ with ⟨_, hσ₁, hτ₁⟩; rcases hpeq₂ with ⟨_, hσ₂, hτ₂⟩
        rw [hσ₁, hτ₁] at hp₁; rw [hσ₂, hτ₂] at hp₂
        exact hproj.keyPresUnique A₁ hA₁ ℓ₁' σ τ₁ hp₁ A₂ hA₂ ℓ₂' τ₂ hp₂
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq₂
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq₁
  · intro B₁ hB₁ ℓ₁ σ τ₁ hkp₁ B₂ hB₂ ℓ₂ τ₂ hkp₂
    obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := List.mem_map.mp hB₂
    obtain ⟨p₁, hp₁, hpeq₁⟩ := List.mem_map.mp hkp₁
    obtain ⟨p₂, hp₂, hpeq₂⟩ := List.mem_map.mp hkp₂
    cases p₁ with
    | keyPres ℓ₁' σ₁' τ₁' =>
      cases p₂ with
      | keyPres ℓ₂' σ₂' τ₂' =>
        simp only [AbsProj.substLoan, AbsProj.keyPres.injEq] at hpeq₁ hpeq₂
        rcases hpeq₁ with ⟨_, hσ₁, hτ₁⟩; rcases hpeq₂ with ⟨_, hσ₂, hτ₂⟩
        rw [hσ₁, hτ₁] at hp₁; rw [hσ₂, hτ₂] at hp₂
        exact hproj.keyPresUniqueAbs A₁ hA₁ ℓ₁' σ τ₁ hp₁ A₂ hA₂ ℓ₂' τ₂ hp₂
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq₂
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq₁
  · intro B hB ℓ σ τ hkp ℓ' τ' hkp'
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hkp
    obtain ⟨p', hp', hpeq'⟩ := List.mem_map.mp hkp'
    cases p with
    | keyPres ℓ₀ σ₀ τ₀ =>
      cases p' with
      | keyPres ℓ₀' σ₀' τ₀' =>
        simp only [AbsProj.substLoan, AbsProj.keyPres.injEq] at hpeq hpeq'
        rcases hpeq with ⟨hℓ, hσ, hτ⟩; rcases hpeq' with ⟨hℓ', hσ', hτ'⟩
        rw [hσ, hτ] at hp; rw [hσ', hτ'] at hp'
        have heqℓ := hproj.keyPresUniqueLoan A hA ℓ₀ σ τ hp ℓ₀' τ' hp'
        subst heqℓ; exact (hℓ.symm.trans hℓ').symm
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq'
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
  · intro B hB ℓ σ τ hkp
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hkp
    cases p with
    | keyPres ℓ₀ σ₀ τ₀ =>
      simp only [AbsProj.substLoan, AbsProj.keyPres.injEq] at hpeq
      rcases hpeq with ⟨_, hσ, hτ⟩; rw [hσ, hτ] at hp
      have hcnt_pb : ∀ ps : List AbsProj,
          (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).countP (fun q => q.isProjBorrows && (q.symId == σ)) =
            ps.countP (fun q => q.isProjBorrows && (q.symId == σ)) := fun ps => by
        rw [List.countP_map]; congr 1; funext q; cases q <;> rfl
      have hcnt_pl : ∀ ps : List AbsProj,
          (ps.map (AbsProj.substLoan ℓ_new ℓ_old)).countP (fun q => q.isProjLoans && (q.symId == σ)) =
            ps.countP (fun q => q.isProjLoans && (q.symId == σ)) := fun ps => by
        rw [List.countP_map]; congr 1; funext q; cases q <;> rfl
      have h1 : ((Ω.substLoan ℓ_new ℓ_old).abs.map fun C =>
          C.projs.countP fun q => q.isProjBorrows && (q.symId == σ)).sum =
          (Ω.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == σ)).sum := by
        dsimp only [State.substLoan]; rw [List.map_map]
        congr 1; exact List.map_congr_left fun C _ => hcnt_pb C.projs
      have h2 : ((Ω.substLoan ℓ_new ℓ_old).abs.map fun C =>
          C.projs.countP fun q => q.isProjLoans && (q.symId == σ)).sum =
          (Ω.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == σ)).sum := by
        dsimp only [State.substLoan]; rw [List.map_map]
        congr 1; exact List.map_congr_left fun C _ => hcnt_pl C.projs
      rw [h1, h2]
      exact hproj.keyPresHasMoreProjLoans A hA ℓ₀ σ τ hp
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
  · intro B hB σ τ R hpb hm
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hpb
    cases p with
    | projBorrows σ₀ τ₀ R₀ =>
      simp only [AbsProj.substLoan, AbsProj.projBorrows.injEq] at hpeq
      rcases hpeq with ⟨hσ, hτ, hR⟩; rw [hσ, hτ, hR] at hp
      rw [mem_stateValSymBs_iff] at hm
      rcases hm with ⟨id, w, hg, hcw⟩ | ⟨B', hB', w, hw, hcw⟩
      · rw [State.substLoan_apply, Option.map_eq_some_iff] at hg
        obtain ⟨v, hv, rfl⟩ := hg
        have hcw' : valContainsSymB σ v = Bool.true := by
          simpa [← mem_valAllSymBs_iff, hval_sb] using mem_valAllSymBs_iff.mpr hcw
        exact hproj.noProjBorrowsInValSymBs A hA σ τ R hp (mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hv, hcw'⟩))
      · obtain ⟨A', hA', rfl⟩ := List.mem_map.mp hB'
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        have hcw' : valContainsSymB σ v = Bool.true := by
          simpa [← mem_valAllSymBs_iff, hval_sb] using mem_valAllSymBs_iff.mpr hcw
        exact hproj.noProjBorrowsInValSymBs A hA σ τ R hp (mem_stateValSymBs_iff.mpr (.inr ⟨A', hA', v, hv, hcw'⟩))
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hpeq
  · intro B hB σ τ hst τ' R hpl
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hpl
    cases p with
    | projLoans σ₀ τ₀ R₀ =>
      simp only [AbsProj.substLoan, AbsProj.projLoans.injEq] at hpeq
      rcases hpeq with ⟨hσ, hτ, hR⟩; rw [hσ, hτ, hR] at hp
      exact hproj.projLoansEqUpToRegions A hA σ τ ((hsb_type_iff σ τ).mp hst) τ' R hp
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hpeq
  · intro B hB σ τ hst τ' R hpl
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hpl
    cases p with
    | projLoans σ₀ τ₀ R₀ =>
      simp only [AbsProj.substLoan, AbsProj.projLoans.injEq] at hpeq
      rcases hpeq with ⟨hσ, hτ, hR⟩; rw [hσ, hτ, hR] at hp
      exact hproj.projLoansRefRegionMatch A hA σ τ ((hsb_type_iff σ τ).mp hst) τ' R hp
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hpeq
  · intro σ τ hst; exact hproj.noRefInRef σ τ ((hsb_type_iff σ τ).mp hst)
  · intro σ
    have heq : ((Ω.substLoan ℓ_new ℓ_old).abs.flatMap fun B =>
        (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
        (Ω.abs.flatMap fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
      dsimp only [State.substLoan]
      rw [List.flatMap_map]
      congr 1; funext A; dsimp only [Function.comp_def, RegionAbs.substLoan]
      induction A.projs with
      | nil => rfl
      | cons p ps ih =>
        rw [List.map_cons, List.filter_cons, List.filter_cons]
        have hp_f : ((AbsProj.substLoan ℓ_new ℓ_old p).isProjLoans &&
            ((AbsProj.substLoan ℓ_new ℓ_old p).symId == σ)) =
            (p.isProjLoans && (p.symId == σ)) := by cases p <;> rfl
        have hp_r : (AbsProj.substLoan ℓ_new ℓ_old p).regions = p.regions := by
          cases p <;> rfl
        rw [hp_f]
        cases p.isProjLoans && (p.symId == σ)
        · simp [ih]
        · simp [List.flatMap_cons, hp_r, ih]
    rw [heq]; exact hproj.projLoanRegionsNodup σ

/-! ### 1b. `StateProjWF` & `ReorgWF` Preservation for `toAbs`, `mergeAbs`, `toSymbolicWithBorrows`, `substSymB` -/

private theorem dedupRegionsAux_spec
    (f : List RegionVar → List RegionVar → List RegionVar)
    (hf0 : ∀ seen, f seen [] = [])
    (hf1 : ∀ seen ρ rs, f seen (ρ :: rs) = if seen.contains ρ then f seen rs else ρ :: f (ρ :: seen) rs) :
    ∀ (rs seen : List RegionVar), (∀ r ∈ f seen rs, r ∉ seen) ∧ (f seen rs).Nodup := by
  intro rs
  induction rs with
  | nil => intro seen; simp [hf0]
  | cons ρ rs ih =>
    intro seen
    rw [hf1]
    by_cases hc : seen.contains ρ = true
    · simp only [hc, ↓reduceIte]; exact ih seen
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hmem, hnd⟩ := ih (ρ :: seen)
      refine ⟨fun r hr => ?_, List.nodup_cons.mpr ⟨fun hr => hmem ρ hr (.head _), hnd⟩⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact fun hs => hc (List.contains_iff_mem.mpr hs)
      · exact fun hs => hmem r hr' (.tail _ hs)

theorem Ty.distinctRegions_nodup (τ : Ty) : τ.distinctRegions.Nodup := by
  unfold Ty.distinctRegions
  exact (dedupRegionsAux_spec _ (fun _ => rfl) (fun _ _ _ => rfl) τ.allRegions []).2

private theorem dedupRegionsAux_mem
    (f : List RegionVar → List RegionVar → List RegionVar)
    (hf0 : ∀ seen, f seen [] = [])
    (hf1 : ∀ seen ρ rs, f seen (ρ :: rs) = if seen.contains ρ then f seen rs else ρ :: f (ρ :: seen) rs) :
    ∀ (rs seen : List RegionVar) (r : RegionVar), r ∈ f seen rs ↔ r ∈ rs ∧ r ∉ seen := by
  intro rs
  induction rs with
  | nil => intro seen r; simp [hf0]
  | cons ρ rs ih =>
    intro seen r
    rw [hf1]
    by_cases hc : seen.contains ρ = true
    · simp only [hc, ↓reduceIte, ih, List.mem_cons]
      have hρ : ρ ∈ seen := List.contains_iff_mem.mp hc
      constructor
      · rintro ⟨hr, hn⟩; exact ⟨Or.inr hr, hn⟩
      · rintro ⟨rfl | hr, hn⟩
        · exact False.elim (hn hρ)
        · exact ⟨hr, hn⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      have hρ : ρ ∉ seen := fun hs => hc (List.contains_iff_mem.mpr hs)
      constructor
      · rintro (rfl | ⟨hr, hn⟩)
        · exact ⟨Or.inl rfl, hρ⟩
        · exact ⟨Or.inr hr, fun hs => hn (Or.inr hs)⟩
      · rintro ⟨rfl | hr, hn⟩
        · exact Or.inl rfl
        · by_cases he : r = ρ
          · exact Or.inl he
          · refine Or.inr ⟨hr, fun hs => ?_⟩
            rcases hs with rfl | hs'
            · exact he rfl
            · exact hn hs'

theorem Ty.mem_distinctRegions (τ : Ty) (r : RegionVar) :
    r ∈ τ.distinctRegions ↔ r ∈ τ.allRegions := by
  unfold Ty.distinctRegions
  simpa using dedupRegionsAux_mem _ (fun _ => rfl) (fun _ _ _ => rfl) τ.allRegions [] r

theorem Val.count_activeLoansMutData_eq (v : Val) (ℓ : Loan) :
    (v.activeLoansMutData.map Prod.fst).count ℓ = v.countLoanMut ℓ := by
  induction v with
  | loanMut ℓ' _ =>
    simp only [Val.activeLoansMutData, List.map_cons, List.map_nil, List.count_cons,
      List.count_nil, Val.countLoanMut]
    by_cases h : ℓ = ℓ'
    · subst h; simp
    · simp [h, beq_iff_eq, Ne.symm h]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih => exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.activeLoansMutData, List.map_append, List.count_append, Val.countLoanMut, ih₀, ih₁]
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.activeLoansMutData, Val.countLoanMut]

theorem Val.count_activeBorrowsMutData_le (v : Val) (ℓ : Loan) :
    (v.activeBorrowsMutData.map Prod.fst).count ℓ ≤ v.countBorrowMut ℓ := by
  induction v with
  | borrowMut ℓ' v ih =>
    simp only [Val.activeBorrowsMutData, List.map_cons, List.map_nil, List.count_cons,
      List.count_nil, Val.countBorrowMut]
    by_cases h : ℓ = ℓ'
    · subst h; simp
    · simp [h, beq_iff_eq, Ne.symm h]
  | left v _ ih | right v _ ih | loanShr _ v ih => exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.activeBorrowsMutData, List.map_append, List.count_append, Val.countBorrowMut]
    omega
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.activeBorrowsMutData, Val.countBorrowMut]

private theorem nodup_of_count_le_one {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} (hle : ∀ a, xs.count a ≤ 1) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.nodup_cons]
    refine ⟨fun hm => ?_, ih fun a => by
      have h1 := hle a
      rw [List.count_cons] at h1
      split at h1 <;> omega⟩
    have h1 := hle x
    rw [List.count_cons_self] at h1
    have hpos : 1 ≤ xs.count x := List.count_pos_iff.mpr hm
    omega

private theorem nodup_of_count_fst_le_one {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} (hle : ∀ a, (xs.map Prod.fst).count a ≤ 1) : xs.Nodup :=
  (nodup_of_count_le_one hle).of_map Prod.fst (fun _ _ h he => h (congrArg Prod.fst he))

private theorem nodup_map_on {α β : Type} {f : α → β} {xs : List α}
    (hnd : xs.Nodup) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
    refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
    rintro ⟨y, hy, hxy⟩
    exact hnd.1 (hinj y (.tail _ hy) x (.head _) hxy ▸ hy)

private theorem valCountLoanMut_le_of_lookup {v u : Val} {vh : ValHole} (ℓ : Loan)
    (hl : v.lookup vh = some u) : u.countLoanMut ℓ ≤ v.countLoanMut ℓ := by
  induction v generalizing vh with
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · exact Nat.le_trans (iha hl) (by simp only [Val.countLoanMut]; omega)
      · exact Nat.le_trans (ihb hl) (by simp only [Val.countLoanMut]; omega)
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact Nat.le_trans (ih hl) (by simp only [Val.countLoanMut]; omega)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem valCountBorrowMut_le_of_lookup {v u : Val} {vh : ValHole} (ℓ : Loan)
    (hl : v.lookup vh = some u) : u.countBorrowMut ℓ ≤ v.countBorrowMut ℓ := by
  induction v generalizing vh with
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · exact Nat.le_trans (iha hl) (by simp only [Val.countBorrowMut]; omega)
      · exact Nat.le_trans (ihb hl) (by simp only [Val.countBorrowMut]; omega)
  | left a _ ih | right a _ ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact ih hl
  | borrowMut _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact Nat.le_trans (ih hl) (by simp only [Val.countBorrowMut]; omega)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem valCountSym_le_of_lookup {v u : Val} {vh : ValHole} (σ : SymId)
    (hl : v.lookup vh = some u) : u.countSym σ ≤ v.countSym σ := by
  induction v generalizing vh with
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · exact Nat.le_trans (iha hl) (by simp only [Val.countSym]; omega)
      · exact Nat.le_trans (ihb hl) (by simp only [Val.countSym]; omega)
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact ih hl
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem valCountSym_le_of_lookup_eq_head {v u : Val} {vh : ValHole} (σ : SymId)
    (hl : v.lookup vh = some u) : u.countSym σ ≤ v.countSym σ :=
  valCountSym_le_of_lookup σ hl

private theorem valContainsSym_false_of_update_lookup {v_r v w v_r' : Val} {vh : ValHole}
    {σ : SymId} (hl : v_r.lookup vh = some v) (hu : v_r.update vh w = some v_r')
    (hle : v_r.countSym σ ≤ 1) (hv : v.containsSym σ = Bool.true)
    (hw : w.containsSym σ = Bool.false) : v_r'.containsSym σ = Bool.false := by
  induction v_r generalizing vh v_r' with
  | pair a b iha ihb =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu; exact hw
    · rw [Val.lookup_prepend] at hl
      rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.map_eq_some_iff] at hl hu <;>
        try (cases hl; done)
      · obtain ⟨a', ha', rfl⟩ := hu
        simp only [Val.countSym] at hle
        have hpos : 1 ≤ a.countSym σ := by
          have := valCountSym_le_of_lookup σ hl
          have := Val.containsSym_iff_countSym_pos.mp hv
          omega
        have hb0 : b.containsSym σ = Bool.false := by
          cases hbc : b.containsSym σ
          · rfl
          · have := Val.containsSym_iff_countSym_pos.mp hbc; omega
        simp [Val.containsSym, hb0, iha hl ha' (by omega)]
      · obtain ⟨b', hb', rfl⟩ := hu
        simp only [Val.countSym] at hle
        have hpos : 1 ≤ b.countSym σ := by
          have := valCountSym_le_of_lookup σ hl
          have := Val.containsSym_iff_countSym_pos.mp hv
          omega
        have ha0 : a.containsSym σ = Bool.false := by
          cases hac : a.containsSym σ
          · rfl
          · have := Val.containsSym_iff_countSym_pos.mp hac; omega
        simp [Val.containsSym, ha0, ihb hl hb' (by omega)]
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu; exact hw
    · rw [Val.lookup_prepend] at hl
      rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.bind_some, Option.map_eq_some_iff] at hl hu <;>
        try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      simp only [Val.containsSym]
      exact ih hl ha' hle
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu; exact hw
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem toAbs_no_projLoans_and_no_keyPres {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) :
    ∀ A ∈ As, ∀ p ∈ A.projs, ¬ p.isProjLoans ∧ ¬ p.isKeyPres := by
  induction h with
  | empty _ => intro A hA; cases hA
  | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    intro A hA p hp
    rcases List.mem_singleton.mp hA with rfl
    cases hp
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA
    rcases List.mem_append.mp hA with hl | hr
    · exact ihl A hl
    · exact ihr A hr
  | mutBorrow _ _ _ _ _ _ _ ih =>
    intro A hA p hp
    simp only [List.mem_singleton] at hA; subst hA
    obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp
    exact ih B hB p hpB
  | symB _ _ _ _ _ _ =>
    intro A hA p hp
    simp only [List.mem_singleton] at hA; subst hA
    obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨by simp [AbsProj.isProjLoans], by simp [AbsProj.isKeyPres]⟩

private theorem toAbs_noPendingProjs {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) :
    ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false := by
  induction h with
  | empty _ => intro A hA; cases hA
  | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    intro A hA p hp; rcases List.mem_singleton.mp hA with rfl; cases hp
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA; rcases List.mem_append.mp hA with hl | hr
    · exact ihl A hl
    · exact ihr A hr
  | mutBorrow _ _ _ _ _ _ _ ih =>
    intro A hA p hp; simp only [List.mem_singleton] at hA; subst hA
    obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp; exact ih B hB p hpB
  | symB _ _ _ _ _ _ =>
    intro A hA p hp; simp only [List.mem_singleton] at hA; subst hA
    obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp hp; rfl

private theorem toAbs_projs_nil_of_hasNoBorrowsOrBot {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (hnb : v.hasNoBorrowsOrBot = Bool.true) :
    ∀ A ∈ As, A.projs = [] := by
  induction h with
  | empty _ => intro A hA; cases hA
  | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    intro A hA; simp only [List.mem_singleton] at hA; subst hA; rfl
  | sumLeft _ ih | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    intro A hA
    rcases List.mem_append.mp hA with hl | hr
    · exact ihl hnb.1 A hl
    · exact ihr hnb.2 A hr
  | mutBorrow _ _ _ _ _ _ _ _ | symB _ _ _ _ _ _ => cases hnb

private theorem toAbs_vals_activeLoansMut_sum_le {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (ℓ : Loan) :
    (As.map (fun A => (A.vals.flatMap Val.activeLoansMutData |>.map Prod.fst).count ℓ)).sum ≤
      v.countLoanMut ℓ := by
  induction h with
  | empty _ => simp
  | plain _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp [Val.count_activeLoansMutData_eq]
  | sharedBorrow _ _ _ _ | symB _ _ _ _ _ _ =>
    simp [Val.activeLoansMutData, Val.countLoanMut]
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    simp only [List.map_append, List.sum_append, Val.countLoanMut]
    omega
  | mutBorrow _ _ hnb hinner _ _ _ ih =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.flatMap_cons, List.map_append, List.count_append, Val.activeLoansMutData,
      List.map_nil, List.count_nil, Nat.zero_add, Val.countLoanMut]
    have hflat_count : ∀ Bs : List RegionAbs,
        ((Bs.flatMap RegionAbs.vals |>.flatMap Val.activeLoansMutData).map Prod.fst).count ℓ =
        (Bs.map (fun B => (B.vals.flatMap Val.activeLoansMutData |>.map Prod.fst).count ℓ)).sum := by
      intro Bs; induction Bs with
      | nil => simp
      | cons B Bs ihB => simp [List.flatMap_cons, List.flatMap_append, List.map_append, List.count_append, ihB]
    rw [hflat_count]
    exact ih

private theorem hasNoBorrowsOrBot_containsBorrowMut_false :
    ∀ {v : Val} {ℓ : Loan}, v.hasNoBorrowsOrBot = Bool.true → v.containsBorrowMut ℓ = Bool.false := by
  intro v ℓ h; induction v <;> simp_all [Val.hasNoBorrowsOrBot, Val.containsBorrowMut]

private theorem toAbs_vals_activeBorrowsMut_sum_le {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (ℓ : Loan) :
    (As.map (fun A => (A.vals.flatMap Val.activeBorrowsMutData |>.map Prod.fst).count ℓ)).sum ≤
      v.countBorrowMut ℓ := by
  induction h with
  | empty _ => simp
  | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simpa using Val.count_activeBorrowsMutData_le _ ℓ
  | symB _ _ _ _ _ _ =>
    simp [Val.countBorrowMut]
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    simp only [List.map_append, List.sum_append, Val.countBorrowMut]
    omega
  | @mutBorrow ℓ₀ v₀ As₀ _ _ τ₀ hnb hinner _ _ _ ih =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      List.flatMap_cons, List.map_append, List.count_append, Val.activeBorrowsMutData, Val.ty,
      List.map_cons, List.map_nil, List.count_cons, List.count_nil, Val.countBorrowMut]
    have hflat_zero : ((As₀.flatMap RegionAbs.vals |>.flatMap Val.activeBorrowsMutData).map Prod.fst).count ℓ = 0 := by
      have hno0 : v₀.countBorrowMut ℓ = 0 :=
        Val.countBorrowMut_eq_zero_of_containsBorrowMut_false (hasNoBorrowsOrBot_containsBorrowMut_false hnb)
      have hflat_count : ∀ Bs : List RegionAbs,
          ((Bs.flatMap RegionAbs.vals |>.flatMap Val.activeBorrowsMutData).map Prod.fst).count ℓ =
          (Bs.map (fun B => (B.vals.flatMap Val.activeBorrowsMutData |>.map Prod.fst).count ℓ)).sum := by
        intro Bs; induction Bs with
        | nil => simp
        | cons B Bs ihB => simp [List.flatMap_cons, List.flatMap_append, List.map_append, List.count_append, ihB]
      rw [hflat_count]; omega
    rw [hflat_zero, Nat.add_zero]
    by_cases he : ℓ = ℓ₀
    · subst he; simp
    · simp [he, beq_iff_eq, Ne.symm he]

private theorem toAbs_sym_props {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    (∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ, σ ∈ valAllSymBs w → σ ∈ valAllSymBs v) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ τ, valContainsAnySymWithTy w σ τ = Bool.true →
      valContainsAnySymWithTy v σ τ = Bool.true) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ τ, valContainsSymBWithTy w σ τ = Bool.true →
      valContainsSymBWithTy v σ τ = Bool.true) ∧
    (∀ A ∈ As, ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ A.projs →
      v.containsSym σ = Bool.true ∧ σ ∈ valAllSymBs v) ∧
    (∀ A ∈ As, ∀ p ∈ A.projs, ∃ σ τ R, p = .projBorrows σ τ R) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ, w.containsSym σ = Bool.true → v.containsSym σ = Bool.true) := by
  induction h with
  | empty _ =>
    exact ⟨fun _ hA => (nomatch hA), fun _ hA => (nomatch hA), fun _ hA => (nomatch hA),
      fun _ hA => (nomatch hA), fun _ hA => (nomatch hA), fun _ hA => (nomatch hA)⟩
  | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA w hw σ hs; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hw with rfl; exact hs
    · intro A hA w hw σ τ hc; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hw with rfl; exact hc
    · intro A hA w hw σ τ hc; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hw with rfl; exact hc
    · intro A hA σ τ R hp; rcases List.mem_singleton.mp hA with rfl; cases hp
    · intro A hA p hp; rcases List.mem_singleton.mp hA with rfl; cases hp
    · intro A hA w hw σ hc; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hw with rfl; exact hc
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := ih
    refine ⟨a₁, fun A hA w hw σ τ hc => by simp [valContainsAnySymWithTy, a₂ A hA w hw σ τ hc],
      fun A hA w hw σ τ hc => by simp [valContainsSymBWithTy, a₃ A hA w hw σ τ hc],
      fun A hA σ τ R hp => by have := a₄ A hA σ τ R hp; simp [Val.containsSym, valAllSymBs, this],
      a₅, fun A hA w hw σ hc => by simp [Val.containsSym, a₆ A hA w hw σ hc]⟩
  | pair _ _ _ ihl ihr =>
    obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := ihl
    obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := ihr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA w hw σ hs
      simp only [valAllSymBs, List.mem_append]
      rcases List.mem_append.mp hA with hl | hr
      · exact .inl (l₁ A hl w hw σ hs)
      · exact .inr (r₁ A hr w hw σ hs)
    · intro A hA w hw σ τ hc
      simp only [valContainsAnySymWithTy, Bool.or_eq_true]
      rcases List.mem_append.mp hA with hl | hr
      · exact .inl (l₂ A hl w hw σ τ hc)
      · exact .inr (r₂ A hr w hw σ τ hc)
    · intro A hA w hw σ τ hc
      simp only [valContainsSymBWithTy, Bool.or_eq_true]
      rcases List.mem_append.mp hA with hl | hr
      · exact .inl (l₃ A hl w hw σ τ hc)
      · exact .inr (r₃ A hr w hw σ τ hc)
    · intro A hA σ τ R hp
      rcases List.mem_append.mp hA with hl | hr
      · have := l₄ A hl σ τ R hp; simp [Val.containsSym, valAllSymBs, this]
      · have := r₄ A hr σ τ R hp; simp [Val.containsSym, valAllSymBs, this]
    · intro A hA p hp
      rcases List.mem_append.mp hA with hl | hr
      · exact l₅ A hl p hp
      · exact r₅ A hr p hp
    · intro A hA w hw σ hc
      simp only [Val.containsSym, Bool.or_eq_true]
      rcases List.mem_append.mp hA with hl | hr
      · exact .inl (l₆ A hl w hw σ hc)
      · exact .inr (r₆ A hr w hw σ hc)
  | @mutBorrow ℓ₀ v₀ As₀ absId₀ reg₀ τ₀ hnb hinner _ _ _ ih =>
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := ih
    have hprojs_nil := toAbs_projs_nil_of_hasNoBorrowsOrBot hinner hnb
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA w hw σ hs
      simp only [List.mem_singleton] at hA; subst hA
      rcases List.mem_cons.mp hw with rfl | hmem
      · simp [valAllSymBs] at hs
      · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hmem
        exact a₁ B hB w hwB σ hs
    · intro A hA w hw σ τ hc
      simp only [List.mem_singleton] at hA; subst hA
      rcases List.mem_cons.mp hw with rfl | hmem
      · simp [valContainsAnySymWithTy] at hc
      · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hmem
        exact a₂ B hB w hwB σ τ hc
    · intro A hA w hw σ τ hc
      simp only [List.mem_singleton] at hA; subst hA
      rcases List.mem_cons.mp hw with rfl | hmem
      · simp [valContainsSymBWithTy] at hc
      · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hmem
        exact a₃ B hB w hwB σ τ hc
    · intro A hA σ τ R hp
      simp only [List.mem_singleton] at hA; subst hA
      obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp
      rw [hprojs_nil B hB] at hpB; cases hpB
    · intro A hA p hp
      simp only [List.mem_singleton] at hA; subst hA
      obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp
      rw [hprojs_nil B hB] at hpB; cases hpB
    · intro A hA w hw σ hc
      simp only [List.mem_singleton] at hA; subst hA
      rcases List.mem_cons.mp hw with rfl | hmem
      · simp [Val.containsSym] at hc
      · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hmem
        exact a₆ B hB w hwB σ hc
  | symB absId reg σ₀ τ₀ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA w hw; simp only [List.mem_singleton] at hA; subst hA; cases hw
    · intro A hA w hw; simp only [List.mem_singleton] at hA; subst hA; cases hw
    · intro A hA w hw; simp only [List.mem_singleton] at hA; subst hA; cases hw
    · intro A hA σ τ R hp
      simp only [List.mem_singleton] at hA; subst hA
      obtain ⟨ρ, _, heq⟩ := List.mem_map.mp hp; cases heq
      simp [Val.containsSym, valAllSymBs]
    · intro A hA p hp
      simp only [List.mem_singleton] at hA; subst hA
      obtain ⟨ρ, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨σ₀, τ₀, [ρ], rfl⟩
    · intro A hA w hw; simp only [List.mem_singleton] at hA; subst hA; cases hw

private theorem toAbs_projBorrows_nodup_and_disj {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (hc : ∀ σ, v.countSym σ ≤ 1) :
    (∀ A ∈ As, A.projBorrowsData.Nodup) ∧
    (∀ A ∈ As, ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ A.projs →
      (∀ w ∈ A.vals, valContainsSymB σ w = Bool.false) ∧
      (∀ B ∈ As, B ≠ A → ∀ w ∈ B.vals, valContainsSymB σ w = Bool.false)) := by
  induction h with
  | empty _ => exact ⟨fun _ hA => (nomatch hA), fun _ hA => (nomatch hA)⟩
  | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    refine ⟨fun A hA => ?_, fun A hA _ _ _ hp => ?_⟩
    · simp only [List.mem_singleton] at hA; subst hA; simp [RegionAbs.projBorrowsData]
    · simp only [List.mem_singleton] at hA; subst hA; cases hp
  | sumLeft _ ih | sumRight _ ih => exact ih hc
  | pair hl hr hdisj ihl ihr =>
    rename_i v_l v_r As_l As_r
    have hcl : ∀ σ, v_l.countSym σ ≤ 1 := fun σ => by have := hc σ; simp [Val.countSym] at this; omega
    have hcr : ∀ σ, v_r.countSym σ ≤ 1 := fun σ => by have := hc σ; simp [Val.countSym] at this; omega
    obtain ⟨ndl, disjl⟩ := ihl hcl
    obtain ⟨ndr, disjr⟩ := ihr hcr
    have hsym_l := (toAbs_sym_props hl).2.2.2.1
    have hsym_r := (toAbs_sym_props hr).2.2.2.1
    have hval_l := (toAbs_sym_props hl).2.2.2.2.2
    have hval_r := (toAbs_sym_props hr).2.2.2.2.2
    refine ⟨fun A hA => ?_, fun A hA σ τ R hp => ?_⟩
    · rcases List.mem_append.mp hA with hAl | hAr
      · exact ndl A hAl
      · exact ndr A hAr
    · rcases List.mem_append.mp hA with hAl | hAr
      · have ⟨hl_self, hl_other⟩ := disjl A hAl σ τ R hp
        have hpos_l : 1 ≤ v_l.countSym σ :=
          Val.containsSym_iff_countSym_pos.mp (hsym_l A hAl σ τ R hp).1
        have hzero_r : v_r.containsSym σ = Bool.false := by
          cases hr_t : v_r.containsSym σ
          · rfl
          · have hpos_r := Val.containsSym_iff_countSym_pos.mp hr_t
            have htot := hc σ; dsimp only [Val.countSym] at htot; omega
        refine ⟨hl_self, fun B hB hBA w hw => ?_⟩
        rcases List.mem_append.mp hB with hBl | hBr
        · exact hl_other B hBl hBA w hw
        · cases hsb : valContainsSymB σ w
          · rfl
          · have := hval_r B hBr w hw σ (valContainsSym_of_valContainsSymB hsb)
            rw [this] at hzero_r; cases hzero_r
      · have ⟨hr_self, hr_other⟩ := disjr A hAr σ τ R hp
        have hpos_r : 1 ≤ v_r.countSym σ :=
          Val.containsSym_iff_countSym_pos.mp (hsym_r A hAr σ τ R hp).1
        have hzero_l : v_l.containsSym σ = Bool.false := by
          cases hl_t : v_l.containsSym σ
          · rfl
          · have hpos_l := Val.containsSym_iff_countSym_pos.mp hl_t
            have htot := hc σ; dsimp only [Val.countSym] at htot; omega
        refine ⟨hr_self, fun B hB hBA w hw => ?_⟩
        rcases List.mem_append.mp hB with hBl | hBr
        · cases hsb : valContainsSymB σ w
          · rfl
          · have := hval_l B hBl w hw σ (valContainsSym_of_valContainsSymB hsb)
            rw [this] at hzero_l; cases hzero_l
        · exact hr_other B hBr hBA w hw
  | @mutBorrow ℓ₀ v₀ As₀ absId reg τ₀ hnb hinner _ _ _ _ =>
    have hnil := toAbs_projs_nil_of_hasNoBorrowsOrBot hinner hnb
    have hflat_projs_nil : ∀ Xs : List RegionAbs, (∀ X ∈ Xs, X.projs = []) → Xs.flatMap RegionAbs.projs = [] := by
      intro Xs hXs; induction Xs with
      | nil => rfl
      | cons B Bs ihB => rw [List.flatMap_cons, hXs B (.head _), List.nil_append]; exact ihB (fun C hC => hXs C (.tail _ hC))
    have hp_nil := hflat_projs_nil As₀ hnil
    refine ⟨fun A hA => ?_, fun A hA σ τ R hp => ?_⟩
    · rcases List.mem_singleton.mp hA with rfl
      simp [RegionAbs.projBorrowsData, hp_nil]
    · rcases List.mem_singleton.mp hA with rfl
      simp [hp_nil] at hp
  | symB absId reg σ₀ τ₀ _ _ =>
    refine ⟨fun A hA => ?_, fun A hA σ τ R hp => ?_⟩
    · rcases List.mem_singleton.mp hA with rfl
      dsimp only [RegionAbs.projBorrowsData]
      rw [List.filterMap_map]
      suffices h : ∀ rs : List RegionVar, rs.Nodup →
          (rs.filterMap (AbsProj.projBorrowsSlotData? ∘ fun ρ => AbsProj.projBorrows σ₀ τ₀ [ρ])).Nodup from
        h _ (Ty.distinctRegions_nodup τ₀)
      intro rs hnd
      induction rs with
      | nil => exact List.nodup_nil
      | cons r rs ih =>
        simp only [List.nodup_cons] at hnd
        dsimp only [List.filterMap, Function.comp_def, AbsProj.projBorrowsSlotData?]
        cases hgb : giveBackDataTy? [r] τ₀ with
        | none => dsimp only [Option.map]; exact ih hnd.2
        | some dty =>
          dsimp only [Option.map]
          simp only [List.nodup_cons, List.mem_filterMap]
          refine ⟨?_, ih hnd.2⟩
          rintro ⟨r', hr', heq⟩
          cases hgb' : giveBackDataTy? [r'] τ₀ with
          | none => rw [hgb'] at heq; cases heq
          | some dty' =>
            rw [hgb'] at heq; cases heq
            exact hnd.1 hr'
    · rcases List.mem_singleton.mp hA with rfl
      refine ⟨fun w hw => (nomatch hw), fun B hB hBA => ?_⟩
      rcases List.mem_singleton.mp hB with rfl; exact absurd rfl hBA

theorem StateProjWF.preserves_toAbs {Ω : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    (huniqLoan : Ω.UniqueLoanMut) (huniqBor : Ω.UniqueBorrowMut) (huniqSym : Ω.UniqueSym)
    (hproj : StateProjWF Ω)
    (hlook : Ω (.unnamed u) = some v) (hto : ToAbs v As)
    (_hfresh : ∀ A ∈ As, Ω.FreshAbsId A.absId) :
    StateProjWF ((Ω.erase (.unnamed u)).pushAbsList As) := by
  let Ω' := (Ω.erase (.unnamed u)).pushAbsList As
  have hsym_p := toAbs_sym_props hto
  have hno_pl_kp := toAbs_no_projLoans_and_no_keyPres hto
  have hpb_nd := toAbs_projBorrows_nodup_and_disj hto (fun σ => (huniqSym σ).1 (.unnamed u) v hlook)
  have hmem_env_old : ∀ id w, Ω' id = some w → id ≠ .unnamed u ∧ Ω id = some w := by
    intro id w hg
    change Iris.Std.get? (Iris.Std.delete Ω.env (.unnamed u)) id = some w at hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hg
    split at hg
    · cases hg
    · exact ⟨Ne.symm ‹_›, hg⟩
  have hvalSymBs_sub : ∀ σ, σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω := by
    intro σ hm
    rw [mem_stateValSymBs_iff] at hm ⊢
    rcases hm with ⟨id, w, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · obtain ⟨_, hg₀⟩ := hmem_env_old id w hg
      exact .inl ⟨id, w, hg₀, hc⟩
    · rcases List.mem_append.mp hA with hA₀ | hAn
      · exact .inr ⟨A, hA₀, w, hw, hc⟩
      · have hm_v := hsym_p.1 A hAn w hw σ (mem_valAllSymBs_iff.mpr hc)
        exact .inl ⟨.unnamed u, v, hlook, mem_valAllSymBs_iff.mp hm_v⟩
  have hany_sub : ∀ σ τ, stateContainsAnySymWithTy Ω' σ τ → stateContainsAnySymWithTy Ω σ τ := by
    intro σ τ hc
    rcases hc with ⟨id, w, hg, hcw⟩ | ⟨A, hA, w, hw, hcw⟩
    · obtain ⟨_, hg₀⟩ := hmem_env_old id w hg
      exact .inl ⟨id, w, hg₀, hcw⟩
    · rcases List.mem_append.mp hA with hA₀ | hAn
      · exact .inr ⟨A, hA₀, w, hw, hcw⟩
      · exact .inl ⟨.unnamed u, v, hlook, hsym_p.2.1 A hAn w hw σ τ hcw⟩
  have hsymB_sub : ∀ σ τ, stateContainsSymBWithTy Ω' σ τ → stateContainsSymBWithTy Ω σ τ := by
    intro σ τ hc
    rcases hc with ⟨id, w, hg, hcw⟩ | ⟨A, hA, w, hw, hcw⟩
    · obtain ⟨_, hg₀⟩ := hmem_env_old id w hg
      exact .inl ⟨id, w, hg₀, hcw⟩
    · rcases List.mem_append.mp hA with hA₀ | hAn
      · exact .inr ⟨A, hA₀, w, hw, hcw⟩
      · exact .inl ⟨.unnamed u, v, hlook, hsym_p.2.2.1 A hAn w hw σ τ hcw⟩
  have hsbType_sub : ∀ σ τ, StateSymBType Ω' σ τ → StateSymBType Ω σ τ := by
    intro σ τ hc
    rcases hc with hv | ⟨B, hB, ℓ, hkp⟩
    · exact .inl (hsymB_sub σ τ hv)
    · rcases List.mem_append.mp hB with hB₀ | hBn
      · exact .inr ⟨B, hB₀, ℓ, hkp⟩
      · exact False.elim ((hno_pl_kp B hBn (.keyPres ℓ σ τ) hkp).2 rfl)
  have hsum_le_abs : ∀ {α : Type} (f : α → Nat) {x : α} {xs : List α}, x ∈ xs → f x ≤ (xs.map f).sum := by
    intro α f x xs hx; induction xs with
    | nil => cases hx
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := ih hx'; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases List.mem_append.mp hA with hA₀ | hAn
    · exact hproj.inSlotNodup A hA₀
    · have hpl_nil : A.projLoansData = [] := by
        simp only [RegionAbs.projLoansData]
        have haux : ∀ ps : List AbsProj, (∀ p ∈ ps, ¬ p.isProjLoans = true) →
            ps.filterMap AbsProj.projLoansSlotData? = [] := by
          intro ps hps; induction ps with
          | nil => rfl
          | cons p ps ih =>
            cases p with
            | projLoans _ _ _ => exact False.elim (hps _ (.head _) rfl)
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
              simp only [List.filterMap_cons, AbsProj.projLoansSlotData?]
              exact ih (fun q hq => hps q (.tail _ hq))
        exact haux A.projs (fun p hp => (hno_pl_kp A hAn p hp).1)
      simp only [RegionAbs.inSlotData, hpl_nil, List.append_nil, RegionAbs.loansMutData]
      refine nodup_map_on (nodup_of_count_fst_le_one fun ℓ => ?_) (fun a _ b _ heq => by
        rcases a with ⟨ℓ₁, d₁⟩; rcases b with ⟨ℓ₂, d₂⟩; cases heq; rfl)
      have h1 := hsum_le_abs (fun B => (B.loansMutData.map Prod.fst).count ℓ) hAn
      have h2 := toAbs_vals_activeLoansMut_sum_le hto ℓ
      have h3 := (huniqLoan ℓ).1 (.unnamed u) v hlook
      dsimp only [RegionAbs.loansMutData] at h1
      omega
  · intro A hA
    rcases List.mem_append.mp hA with hA₀ | hAn
    · exact hproj.outSlotNodup A hA₀
    · simp only [RegionAbs.outSlotData]
      refine List.nodup_append.mpr ⟨?_, hpb_nd.1 A hAn, ?_⟩
      · dsimp only [RegionAbs.borrowsMutData]
        refine nodup_map_on (nodup_of_count_fst_le_one fun ℓ => ?_) (fun a _ b _ heq => by
          rcases a with ⟨ℓ₁, d₁⟩; rcases b with ⟨ℓ₂, d₂⟩; cases heq; rfl)
        have h1 := hsum_le_abs (fun B => (B.borrowsMutData.map Prod.fst).count ℓ) hAn
        have h2 := toAbs_vals_activeBorrowsMut_sum_le hto ℓ
        have h3 := (huniqBor ℓ).1 (.unnamed u) v hlook
        dsimp only [RegionAbs.borrowsMutData] at h1
        omega
      · rintro ⟨k₁, d₁⟩ hm₁ ⟨k₂, d₂⟩ hm₂ heq
        simp only [RegionAbs.borrowsMutData, List.mem_map] at hm₁
        obtain ⟨⟨ℓ₁, d₁'⟩, _, heq1⟩ := hm₁
        cases heq1; cases heq
        obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hm₂
        cases p with
        | projBorrows σ τ R =>
          simp only [AbsProj.projBorrowsSlotData?] at hp
          cases hgb : giveBackDataTy? R τ with
          | none => rw [hgb] at hp; cases hp
          | some _ => rw [hgb] at hp; cases hp
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
  · intro A hA ℓ σ τ hkp hm
    rcases List.mem_append.mp hA with hA₀ | hAn
    · exact hproj.noKeyPresInValSymBs A hA₀ ℓ σ τ hkp (hvalSymBs_sub σ hm)
    · exact False.elim ((hno_pl_kp A hAn (.keyPres ℓ σ τ) hkp).2 rfl)
  · intro A hA ℓ σ τ hkp ⟨τ', hca⟩
    rcases List.mem_append.mp hA with hA₀ | hAn
    · exact hproj.noKeyPresInValSyms A hA₀ ℓ σ τ hkp ⟨τ', hany_sub σ τ' hca⟩
    · exact False.elim ((hno_pl_kp A hAn (.keyPres ℓ σ τ) hkp).2 rfl)
  · intro A₁ hA₁ ℓ₁ σ τ₁ hkp₁ A₂ hA₂ ℓ₂ τ₂ hkp₂
    rcases List.mem_append.mp hA₁ with hA₁₀ | hA₁n
    · rcases List.mem_append.mp hA₂ with hA₂₀ | hA₂n
      · exact hproj.keyPresUnique A₁ hA₁₀ ℓ₁ σ τ₁ hkp₁ A₂ hA₂₀ ℓ₂ τ₂ hkp₂
      · exact False.elim ((hno_pl_kp A₂ hA₂n (.keyPres ℓ₂ σ τ₂) hkp₂).2 rfl)
    · exact False.elim ((hno_pl_kp A₁ hA₁n (.keyPres ℓ₁ σ τ₁) hkp₁).2 rfl)
  · intro A₁ hA₁ ℓ₁ σ τ₁ hkp₁ A₂ hA₂ ℓ₂ τ₂ hkp₂
    rcases List.mem_append.mp hA₁ with hA₁₀ | hA₁n
    · rcases List.mem_append.mp hA₂ with hA₂₀ | hA₂n
      · exact hproj.keyPresUniqueAbs A₁ hA₁₀ ℓ₁ σ τ₁ hkp₁ A₂ hA₂₀ ℓ₂ τ₂ hkp₂
      · exact False.elim ((hno_pl_kp A₂ hA₂n (.keyPres ℓ₂ σ τ₂) hkp₂).2 rfl)
    · exact False.elim ((hno_pl_kp A₁ hA₁n (.keyPres ℓ₁ σ τ₁) hkp₁).2 rfl)
  · intro A hA ℓ σ τ hkp ℓ' τ' hkp'
    rcases List.mem_append.mp hA with hA₀ | hAn
    · exact hproj.keyPresUniqueLoan A hA₀ ℓ σ τ hkp ℓ' τ' hkp'
    · exact False.elim ((hno_pl_kp A hAn (.keyPres ℓ σ τ) hkp).2 rfl)
  · intro A hA ℓ σ τ hkp
    rcases List.mem_append.mp hA with hA₀ | hAn
    · have hpl_nil : ∀ B ∈ As, B.projs.countP (fun q => q.isProjLoans && (q.symId == σ)) = 0 := by
        intro B hB
        rw [List.countP_eq_zero]
        intro q hq
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro hql _
        exact (hno_pl_kp B hB q hq).1 hql
      have hpb_nil : ∀ B ∈ As, B.projs.countP (fun q => q.isProjBorrows && (q.symId == σ)) = 0 := by
        intro B hB
        rw [List.countP_eq_zero]
        intro q hq
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro _ hqσ
        obtain ⟨σ', τ', R', rfl⟩ := hsym_p.2.2.2.2.1 B hB q hq
        dsimp only [AbsProj.symId] at hqσ
        have hmem_v : σ ∈ valAllSymBs v := hqσ ▸ (hsym_p.2.2.2.1 B hB σ' τ' R' hq).2
        have hmem_st : σ ∈ stateValSymBs Ω := mem_stateValSymBs_iff.mpr (.inl ⟨.unnamed u, v, hlook, mem_valAllSymBs_iff.mp hmem_v⟩)
        exact hproj.noKeyPresInValSymBs A hA₀ ℓ σ τ hkp hmem_st
      have hmap_sum_zero : ∀ (f : RegionAbs → Nat) (Bs : List RegionAbs),
          (∀ B ∈ Bs, f B = 0) → (Bs.map f).sum = 0 := by
        intro f Bs hfz; induction Bs with
        | nil => rfl
        | cons B Bs ihB => simp [hfz B (.head _), ihB (fun C hC => hfz C (.tail _ hC))]
      have hsum_zero_pb := hmap_sum_zero (fun B => B.projs.countP fun q => q.isProjBorrows && (q.symId == σ)) As hpb_nil
      have hsum_zero_pl := hmap_sum_zero (fun B => B.projs.countP fun q => q.isProjLoans && (q.symId == σ)) As hpl_nil
      dsimp only [Ω', State.pushAbsList, State.erase]
      rw [List.map_append, List.sum_append, List.map_append, List.sum_append, hsum_zero_pb, hsum_zero_pl, Nat.add_zero, Nat.add_zero]
      exact hproj.keyPresHasMoreProjLoans A hA₀ ℓ σ τ hkp
    · exact False.elim ((hno_pl_kp A hAn (.keyPres ℓ σ τ) hkp).2 rfl)
  · intro A hA σ τ R hpb hm
    rcases List.mem_append.mp hA with hA₀ | hAn
    · exact hproj.noProjBorrowsInValSymBs A hA₀ σ τ R hpb (hvalSymBs_sub σ hm)
    · have hcon := hsym_p.2.2.2.1 A hAn σ τ R hpb
      have hdisj := hpb_nd.2 A hAn σ τ R hpb
      rw [mem_stateValSymBs_iff] at hm
      rcases hm with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
      · obtain ⟨hne_u, hg₀⟩ := hmem_env_old id w hg
        have hne_s := (huniqSym σ).2.1 (.unnamed u) id v w (Ne.symm hne_u) hlook hg₀ hcon.1
        rw [valContainsSym_of_valContainsSymB hcw] at hne_s; cases hne_s
      · rcases List.mem_append.mp hB with hB₀ | hBn
        · have hno_abs := (huniqSym σ).2.2.2
          have hpos_w : 1 ≤ w.countSym σ := Val.containsSym_iff_countSym_pos.mp (valContainsSym_of_valContainsSymB hcw)
          have hpos_B : 1 ≤ B.countSym σ := by
            have := hsum_le_abs (Val.countSym σ) hw
            dsimp only [RegionAbs.countSym]; omega
          have hpos_abs : 1 ≤ Ω.absCountSym σ := by
            have hB_eq : B ∈ Ω.abs := hB₀
            have := hsum_le_abs (RegionAbs.countSym σ) hB_eq
            dsimp only [State.absCountSym]; omega
          exact hno_abs ⟨⟨.unnamed u, v, hlook, hcon.1⟩, hpos_abs⟩
        · by_cases hBA : B = A
          · subst hBA; rw [hdisj.1 w hw] at hcw; cases hcw
          · rw [hdisj.2 B hBn hBA w hw] at hcw; cases hcw
  · intro A hA σ τ hst τ' R hpl
    rcases List.mem_append.mp hA with hA₀ | hAn
    · exact hproj.projLoansEqUpToRegions A hA₀ σ τ (hsbType_sub σ τ hst) τ' R hpl
    · exact False.elim ((hno_pl_kp A hAn (.projLoans σ τ' R) hpl).1 rfl)
  · intro A hA σ τ hst τ' R hpl
    rcases List.mem_append.mp hA with hA₀ | hAn
    · exact hproj.projLoansRefRegionMatch A hA₀ σ τ (hsbType_sub σ τ hst) τ' R hpl
    · exact False.elim ((hno_pl_kp A hAn (.projLoans σ τ' R) hpl).1 rfl)
  · intro σ τ hst; exact hproj.noRefInRef σ τ (hsbType_sub σ τ hst)
  · intro σ
    have heq_as : (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro A hA
      rw [List.flatMap_eq_nil_iff]
      intro p hp
      rw [List.mem_filter] at hp
      exact False.elim ((hno_pl_kp A hA p hp.1).1 (by simpa using (Bool.and_eq_true _ _ |>.mp hp.2).1))
    dsimp only [Ω', State.pushAbsList, State.erase]
    rw [List.flatMap_append, heq_as, List.append_nil]
    exact hproj.projLoanRegionsNodup σ

private theorem list_perm_middle_swap {α : Type} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left a ?_
  rw [← List.append_assoc b c d, ← List.append_assoc c b d]
  exact List.Perm.append_right d List.perm_append_comm

private theorem perm_map_sum {α : Type} (f : α → Nat) {xs ys : List α} (h : xs.Perm ys) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap _ _ _ => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem perm_flatMap {α β : Type} (f : α → List β) {xs ys : List α} (h : xs.Perm ys) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons _ _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem countP_append_mid {α : Type} (P : α → Bool) (pre suf : List α) (x : α) :
    (pre ++ [x] ++ suf).countP P = (pre ++ suf).countP P + if P x then 1 else 0 := by
  simp only [List.countP_append, List.countP_cons, List.countP_nil]
  split <;> omega

private theorem sublist_erase_mid {α : Type} (pre suf : List α) (x : α) :
    (pre ++ suf).Sublist (pre ++ [x] ++ suf) := by
  rw [List.append_assoc]
  exact (List.Sublist.refl pre).append (List.sublist_cons_self x suf)

private theorem flatMap_sublist_of_sublist {α β : Type} (f : α → List β) {xs ys : List α}
    (h : xs.Sublist ys) : (xs.flatMap f).Sublist (ys.flatMap f) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => exact (List.Sublist.refl (f a)).append ih

private theorem filter_sublist_of_sublist {α : Type} (p : α → Bool) {xs ys : List α}
    (h : xs.Sublist ys) : (xs.filter p).Sublist (ys.filter p) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih =>
    simp only [List.filter_cons]
    split
    · exact ih.trans (List.sublist_cons_self _ _)
    · exact ih
  | cons_cons a _ ih =>
    simp only [List.filter_cons]
    split
    · exact .cons_cons _ ih
    · exact ih

private theorem filterMap_sublist_of_sublist {α β : Type} (f : α → Option β) {xs ys : List α}
    (h : xs.Sublist ys) : (xs.filterMap f).Sublist (ys.filterMap f) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih =>
    simp only [List.filterMap_cons]
    cases f a with
    | none => exact ih
    | some b => exact ih.trans (List.sublist_cons_self _ _)
  | cons_cons a _ ih =>
    simp only [List.filterMap_cons]
    cases f a with
    | none => exact ih
    | some b => exact .cons_cons b ih

private theorem valContainsLoanMut_of_mem_activeLoansMutData : ∀ {v : Val} {ℓ d},
    (ℓ, d) ∈ v.activeLoansMutData → v.containsLoanMut ℓ = Bool.true := by
  intro v ℓ d h
  induction v with
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.activeLoansMutData, List.mem_append] at h
    simp only [Val.containsLoanMut, Bool.or_eq_true]
    exact h.elim (fun h₀ => .inl (ih₀ h₀)) (fun h₁ => .inr (ih₁ h₁))
  | loanMut _ _ =>
    simp only [Val.activeLoansMutData, List.mem_singleton, Prod.mk.injEq] at h
    simp [Val.containsLoanMut, h.1]
  | loanShr _ _ ih | borrowMut _ _ ih => exact ih h
  | _ => simp [Val.activeLoansMutData] at h

private theorem valContainsBorrowMut_of_mem_activeBorrowsMutData : ∀ {v : Val} {ℓ d},
    (ℓ, d) ∈ v.activeBorrowsMutData → v.containsBorrowMut ℓ = Bool.true := by
  intro v ℓ d h
  induction v with
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.activeBorrowsMutData, List.mem_append] at h
    simp only [Val.containsBorrowMut, Bool.or_eq_true]
    exact h.elim (fun h₀ => .inl (ih₀ h₀)) (fun h₁ => .inr (ih₁ h₁))
  | loanShr _ _ ih => exact ih h
  | borrowMut _ _ ih =>
    simp only [Val.activeBorrowsMutData, List.mem_singleton, Prod.mk.injEq] at h
    simp [Val.containsBorrowMut, h.1]
  | _ => simp [Val.activeBorrowsMutData] at h

private theorem mergeAbs_proj_decomp {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    (∀ w ∈ A.vals, w ∈ A₀.vals ∨ w ∈ A₁.vals) ∧
    (∀ p ∈ A.projs, p ∈ A₀.projs ∨ p ∈ A₁.projs) ∧
    (∃ sub, A.inSlotData.Perm sub ∧
      sub.Sublist ((A₀.loansMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d)) ++
        A₁.loansMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) ++
        (A₀.projLoansData ++ A₁.projLoansData))) ∧
    (∃ sub, A.outSlotData.Perm sub ∧
      sub.Sublist ((A₀.borrowsMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d)) ++
        A₁.borrowsMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) ++
        (A₀.projBorrowsData ++ A₁.projBorrowsData))) ∧
    (∀ σ : SymId, ∃ k : Nat,
      A.projs.countP (fun p => p.isProjBorrows && (p.symId == σ)) + k =
        A₀.projs.countP (fun p => p.isProjBorrows && (p.symId == σ)) +
        A₁.projs.countP (fun p => p.isProjBorrows && (p.symId == σ)) ∧
      A.projs.countP (fun p => p.isProjLoans && (p.symId == σ)) + k =
        A₀.projs.countP (fun p => p.isProjLoans && (p.symId == σ)) +
        A₁.projs.countP (fun p => p.isProjLoans && (p.symId == σ))) ∧
    (∀ σ : SymId,
      ∃ sub,
        ((A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Perm sub ∧
        sub.Sublist
          ((A₀.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions ++
           (A₁.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions)) := by
  induction hm with
  | union B₀ B₁ _ =>
    refine ⟨fun w hw => List.mem_append.mp hw, fun p hp => List.mem_append.mp hp, ?_, ?_,
      fun σ => ⟨0, by simp [List.countP_append]⟩, fun σ => ?_⟩
    · refine ⟨_, .rfl, ?_⟩
      simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
        List.flatMap_append, List.map_append, List.filterMap_append]
      exact .refl _
    · refine ⟨_, .rfl, ?_⟩
      simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
        List.flatMap_append, List.map_append, List.filterMap_append]
      exact .refl _
    · simp only [List.filter_append, List.flatMap_append]
      exact ⟨_, .rfl, .refl _⟩
  | @mutCancel B₀ B₁ B ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ hmerge ih =>
    obtain ⟨hv, hp, ⟨si_sub, hsi_p, hsi_s⟩, ⟨so_sub, hso_p, hso_s⟩, hcnt, hreg⟩ := ih
    have hsub₀ : (pre₀ ++ suf₀).Sublist B₀.vals := by rw [hvals₀]; exact sublist_erase_mid _ _ _
    have hsub₁ : (pre₁ ++ suf₁).Sublist B₁.vals := by rw [hvals₁]; exact sublist_erase_mid _ _ _
    have hlm₀ : ({ B₀ with vals := pre₀ ++ suf₀ } : RegionAbs).loansMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d)) |>.Sublist
        (B₀.loansMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) :=
      List.Sublist.map _ (flatMap_sublist_of_sublist Val.activeLoansMutData hsub₀)
    have hlm₁ : ({ B₁ with vals := pre₁ ++ suf₁ } : RegionAbs).loansMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d)) |>.Sublist
        (B₁.loansMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) :=
      List.Sublist.map _ (flatMap_sublist_of_sublist Val.activeLoansMutData hsub₁)
    have hbm₀ : ({ B₀ with vals := pre₀ ++ suf₀ } : RegionAbs).borrowsMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d)) |>.Sublist
        (B₀.borrowsMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) :=
      List.Sublist.map _ (flatMap_sublist_of_sublist Val.activeBorrowsMutData hsub₀)
    have hbm₁ : ({ B₁ with vals := pre₁ ++ suf₁ } : RegionAbs).borrowsMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d)) |>.Sublist
        (B₁.borrowsMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) :=
      List.Sublist.map _ (flatMap_sublist_of_sublist Val.activeBorrowsMutData hsub₁)
    refine ⟨fun w hw => (hv w hw).elim (fun h0 => .inl (hsub₀.mem h0)) (fun h1 => .inr (hsub₁.mem h1)),
      hp, ⟨si_sub, hsi_p, hsi_s.trans ((hlm₀.append hlm₁).append (.refl _))⟩,
      ⟨so_sub, hso_p, hso_s.trans ((hbm₀.append hbm₁).append (.refl _))⟩, hcnt, hreg⟩
  | @sharedCancel B₀ B₁ B ℓ τ v pre₁ suf₁ hloan hvals₁ hmerge ih =>
    obtain ⟨hv, hp, ⟨si_sub, hsi_p, hsi_s⟩, ⟨so_sub, hso_p, hso_s⟩, hcnt, hreg⟩ := ih
    have hsub₁ : (pre₁ ++ suf₁).Sublist B₁.vals := by rw [hvals₁]; exact sublist_erase_mid _ _ _
    have hlm₁ : ({ B₁ with vals := pre₁ ++ suf₁ } : RegionAbs).loansMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d)) |>.Sublist
        (B₁.loansMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) :=
      List.Sublist.map _ (flatMap_sublist_of_sublist Val.activeLoansMutData hsub₁)
    have hbm₁ : ({ B₁ with vals := pre₁ ++ suf₁ } : RegionAbs).borrowsMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d)) |>.Sublist
        (B₁.borrowsMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) :=
      List.Sublist.map _ (flatMap_sublist_of_sublist Val.activeBorrowsMutData hsub₁)
    refine ⟨fun w hw => (hv w hw).elim .inl (fun h1 => .inr (hsub₁.mem h1)), hp,
      ⟨si_sub, hsi_p, hsi_s.trans (((List.Sublist.refl _).append hlm₁).append (.refl _))⟩,
      ⟨so_sub, hso_p, hso_s.trans (((List.Sublist.refl _).append hbm₁).append (.refl _))⟩, hcnt, hreg⟩
  | @projCancel B₀ B₁ B σ₀ τ₀ τ₁ R₀ R₁ pre₀ suf₀ pre₁ suf₁ hprojs₀ hprojs₁ _ _ hmerge ih =>
    obtain ⟨hv, hp, ⟨si_sub, hsi_p, hsi_s⟩, ⟨so_sub, hso_p, hso_s⟩, hcnt, hreg⟩ := ih
    have hpsub₀ : (pre₀ ++ suf₀).Sublist B₀.projs := by rw [hprojs₀]; exact sublist_erase_mid _ _ _
    have hpsub₁ : (pre₁ ++ suf₁).Sublist B₁.projs := by rw [hprojs₁]; exact sublist_erase_mid _ _ _
    have hpl₀ : ({ B₀ with projs := pre₀ ++ suf₀ } : RegionAbs).projLoansData.Sublist B₀.projLoansData :=
      filterMap_sublist_of_sublist AbsProj.projLoansSlotData? hpsub₀
    have hpl₁ : ({ B₁ with projs := pre₁ ++ suf₁ } : RegionAbs).projLoansData.Sublist B₁.projLoansData :=
      filterMap_sublist_of_sublist AbsProj.projLoansSlotData? hpsub₁
    have hpb₀ : ({ B₀ with projs := pre₀ ++ suf₀ } : RegionAbs).projBorrowsData.Sublist B₀.projBorrowsData :=
      filterMap_sublist_of_sublist AbsProj.projBorrowsSlotData? hpsub₀
    have hpb₁ : ({ B₁ with projs := pre₁ ++ suf₁ } : RegionAbs).projBorrowsData.Sublist B₁.projBorrowsData :=
      filterMap_sublist_of_sublist AbsProj.projBorrowsSlotData? hpsub₁
    refine ⟨hv, fun p hpm => (hp p hpm).elim (fun h0 => .inl (hpsub₀.mem h0)) (fun h1 => .inr (hpsub₁.mem h1)),
      ⟨si_sub, hsi_p, hsi_s.trans ((List.Sublist.refl _).append (hpl₀.append hpl₁))⟩,
      ⟨so_sub, hso_p, hso_s.trans ((List.Sublist.refl _).append (hpb₀.append hpb₁))⟩, fun σ => ?_, fun σ => ?_⟩
    · obtain ⟨k, hk_pb, hk_pl⟩ := hcnt σ
      dsimp only at hk_pb hk_pl
      have hpb₀_eq : (pre₀ ++ suf₀).countP (fun p => p.isProjBorrows && (p.symId == σ)) =
          B₀.projs.countP (fun p => p.isProjBorrows && (p.symId == σ)) := by
        rw [hprojs₀, countP_append_mid]; simp [AbsProj.isProjBorrows]
      have hpl₁_eq : (pre₁ ++ suf₁).countP (fun p => p.isProjLoans && (p.symId == σ)) =
          B₁.projs.countP (fun p => p.isProjLoans && (p.symId == σ)) := by
        rw [hprojs₁, countP_append_mid]; simp [AbsProj.isProjLoans]
      have hpl₀_eq := countP_append_mid (fun p : AbsProj => p.isProjLoans && (p.symId == σ)) pre₀ suf₀ (.projLoans σ₀ τ₀ R₀)
      have hpb₁_eq := countP_append_mid (fun p : AbsProj => p.isProjBorrows && (p.symId == σ)) pre₁ suf₁ (.projBorrows σ₀ τ₁ R₁)
      rw [← hprojs₀] at hpl₀_eq; rw [← hprojs₁] at hpb₁_eq
      simp only [List.countP_append] at hk_pb hk_pl hpb₀_eq hpl₁_eq hpl₀_eq hpb₁_eq
      by_cases hs : σ₀ = σ
      · subst hs
        have h1_pb : ((AbsProj.projBorrows σ₀ τ₁ R₁).isProjBorrows && ((AbsProj.projBorrows σ₀ τ₁ R₁).symId == σ₀)) = true := by
          simp [AbsProj.isProjBorrows, AbsProj.symId]
        have h1_pl : ((AbsProj.projLoans σ₀ τ₀ R₀).isProjLoans && ((AbsProj.projLoans σ₀ τ₀ R₀).symId == σ₀)) = true := by
          simp [AbsProj.isProjLoans, AbsProj.symId]
        rw [h1_pb] at hpb₁_eq; rw [h1_pl] at hpl₀_eq
        simp only [↓reduceIte] at hpb₁_eq hpl₀_eq
        refine ⟨k + 1, ?_, ?_⟩ <;> omega
      · have h0_pb : ((AbsProj.projBorrows σ₀ τ₁ R₁).isProjBorrows && ((AbsProj.projBorrows σ₀ τ₁ R₁).symId == σ)) = false := by
          simp [AbsProj.isProjBorrows, AbsProj.symId, hs]
        have h0_pl : ((AbsProj.projLoans σ₀ τ₀ R₀).isProjLoans && ((AbsProj.projLoans σ₀ τ₀ R₀).symId == σ)) = false := by
          simp [AbsProj.isProjLoans, AbsProj.symId, hs]
        rw [h0_pb] at hpb₁_eq; rw [h0_pl] at hpl₀_eq
        simp only [Bool.false_eq_true, ↓reduceIte] at hpb₁_eq hpl₀_eq
        refine ⟨k, ?_, ?_⟩ <;> omega
    · obtain ⟨sub, hsub_p, hsub_s⟩ := hreg σ
      dsimp only at hsub_s
      have hr₀ : ((pre₀ ++ suf₀).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions |>.Sublist
          ((B₀.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) :=
        flatMap_sublist_of_sublist AbsProj.regions (filter_sublist_of_sublist _ hpsub₀)
      have hr₁ : ((pre₁ ++ suf₁).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions |>.Sublist
          ((B₁.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) :=
        flatMap_sublist_of_sublist AbsProj.regions (filter_sublist_of_sublist _ hpsub₁)
      exact ⟨sub, hsub_p, hsub_s.trans (hr₀.append hr₁)⟩

theorem StateProjWF.preserves_mergeAbs {Ω : State} {A₀ A₁ A : RegionAbs}
    (hall : Ω.AllUniqueAbs) (huniqLoan : Ω.UniqueLoanMut) (huniqBor : Ω.UniqueBorrowMut)
    (hproj : StateProjWF Ω)
    (hA₀ : Ω.findAbs? A₀.absId = some A₀) (hA₁ : Ω.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : MergeAbs A₀ A₁ A)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1) :
    StateProjWF (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) := by
  let Ω' := ((Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A
  have hm₀ := List.mem_of_find?_eq_some hA₀
  have hm₁ := List.mem_of_find?_eq_some hA₁
  obtain ⟨hvals_mem, hprojs_mem, ⟨in_sub, hin_p, hin_s⟩,
    ⟨out_sub, hout_p, hout_s⟩, hcnt, hreg⟩ := mergeAbs_proj_decomp hm
  have hmem_old_of_mem : ∀ {B : RegionAbs}, B ∈ ((Ω.removeAbs A₀.absId).removeAbs A₁.absId).abs →
      B ∈ Ω.abs ∧ B.absId ≠ A₀.absId ∧ B.absId ≠ A₁.absId := by
    intro B hB
    simp only [State.removeAbs, List.mem_filter, bne_iff_ne, ne_eq] at hB
    exact ⟨hB.1.1, hB.1.2, hB.2⟩
  have hvalSymBs_sub : ∀ σ, σ ∈ stateValSymBs Ω' → σ ∈ stateValSymBs Ω := by
    intro σ hmem
    rw [mem_stateValSymBs_iff] at hmem ⊢
    rcases hmem with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
    · exact .inl ⟨id, w, hg, hcw⟩
    · simp only [Ω', State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact .inr ⟨B, (hmem_old_of_mem hB).1, w, hw, hcw⟩
      · rcases hvals_mem w hw with hw₀ | hw₁
        · exact .inr ⟨A₀, hm₀, w, hw₀, hcw⟩
        · exact .inr ⟨A₁, hm₁, w, hw₁, hcw⟩
  have hany_sub : ∀ σ τ, stateContainsAnySymWithTy Ω' σ τ → stateContainsAnySymWithTy Ω σ τ := by
    intro σ τ hc
    rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
    · exact .inl ⟨id, w, hg, hcw⟩
    · simp only [Ω', State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact .inr ⟨B, (hmem_old_of_mem hB).1, w, hw, hcw⟩
      · rcases hvals_mem w hw with hw₀ | hw₁
        · exact .inr ⟨A₀, hm₀, w, hw₀, hcw⟩
        · exact .inr ⟨A₁, hm₁, w, hw₁, hcw⟩
  have hsbType_sub : ∀ σ τ, StateSymBType Ω' σ τ → StateSymBType Ω σ τ := by
    intro σ τ hc
    rcases hc with (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩) | ⟨B, hB, ℓ, hkp⟩
    · exact .inl (.inl ⟨id, w, hg, hcw⟩)
    · simp only [Ω', State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact .inl (.inr ⟨B, (hmem_old_of_mem hB).1, w, hw, hcw⟩)
      · rcases hvals_mem w hw with hw₀ | hw₁
        · exact .inl (.inr ⟨A₀, hm₀, w, hw₀, hcw⟩)
        · exact .inl (.inr ⟨A₁, hm₁, w, hw₁, hcw⟩)
    · simp only [Ω', State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact .inr ⟨B, (hmem_old_of_mem hB).1, ℓ, hkp⟩
      · rcases hprojs_mem _ hkp with hp₀ | hp₁
        · exact .inr ⟨A₀, hm₀, ℓ, hp₀⟩
        · exact .inr ⟨A₁, hm₁, ℓ, hp₁⟩
  have hperm_abs : Ω.abs.Perm (A₀ :: A₁ :: ((Ω.removeAbs A₀.absId).removeAbs A₁.absId).abs) := by
    have hstep : ∀ {As : List RegionAbs} {B : RegionAbs}, (As.map RegionAbs.absId).Nodup → B ∈ As →
        As.Perm (B :: As.filter (fun C => C.absId != B.absId)) := by
      intro As B hnd hB
      induction As with
      | nil => cases hB
      | cons C Cs ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
        simp only [List.filter_cons]
        rcases List.mem_cons.mp hB with rfl | hB'
        · have hfil : Cs.filter (fun D => D.absId != B.absId) = Cs :=
            List.filter_eq_self.mpr fun D hD => by
              simp only [bne_iff_ne, ne_eq]
              exact fun heq => hnd.1 ⟨D, hD, heq⟩
          simp [hfil]
        · have hneBC : (C.absId != B.absId) = Bool.true := by
            simp only [bne_iff_ne, ne_eq]
            exact fun heq => hnd.1 ⟨B, hB', heq.symm⟩
          simp only [hneBC, ↓reduceIte]
          exact List.Perm.cons C (ih hnd.2 hB') |>.trans (.swap B C _)
    have hp0 := hstep hall hm₀
    have hnd1 : (((Ω.removeAbs A₀.absId).abs).map RegionAbs.absId).Nodup := by
      have h := (hp0.map RegionAbs.absId).nodup_iff.mp hall
      simp only [List.map_cons, List.nodup_cons] at h
      exact h.2
    have h1_in : A₁ ∈ (Ω.removeAbs A₀.absId).abs := by
      simp only [State.removeAbs, List.mem_filter, bne_iff_ne, ne_eq]
      exact ⟨hm₁, hne.symm⟩
    exact hp0.trans (.cons A₀ (hstep hnd1 h1_in))
  have hdisj_in : (A₀.inSlotData ++ A₁.inSlotData).Nodup := by
    refine List.nodup_append.mpr ⟨hproj.inSlotNodup A₀ hm₀, hproj.inSlotNodup A₁ hm₁, ?_⟩
    intro x hx₀ y hx₁ heq; subst heq
    simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
      List.mem_append, List.mem_map] at hx₀ hx₁
    rcases hx₀ with ⟨⟨ℓ, d₀⟩, hlm₀, rfl⟩ | hpl₀ <;> rcases hx₁ with ⟨⟨ℓ', d₁⟩, hlm₁, heq'⟩ | hpl₁
    · cases heq'
      obtain ⟨v₀, hv₀, hvm₀⟩ := List.mem_flatMap.mp hlm₀
      obtain ⟨v₁, hv₁, hvm₁⟩ := List.mem_flatMap.mp hlm₁
      have hc₀ : 1 ≤ A₀.countLoanMut ℓ := RegionAbs.containsLoanMut_iff_countLoanMut_pos.mp
        (List.any_eq_true.mpr ⟨v₀, hv₀, valContainsLoanMut_of_mem_activeLoansMutData hvm₀⟩)
      have hc₁ : 1 ≤ A₁.countLoanMut ℓ := RegionAbs.containsLoanMut_iff_countLoanMut_pos.mp
        (List.any_eq_true.mpr ⟨v₁, hv₁, valContainsLoanMut_of_mem_activeLoansMutData hvm₁⟩)
      have htot := (huniqLoan ℓ).2.2.1
      have hsum := perm_map_sum (RegionAbs.countLoanMut ℓ) hperm_abs
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons] at hsum
      dsimp only [State.absCountLoanMut] at htot
      omega
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hpl₁
      cases p with
      | projLoans σ τ R =>
        simp only [AbsProj.projLoansSlotData?] at hp
        cases hgb : giveBackDataTy? R τ with
        | none => rw [hgb] at hp; cases hp
        | some _ => rw [hgb] at hp; cases hp
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hpl₀
      cases p with
      | projLoans σ τ R =>
        simp only [AbsProj.projLoansSlotData?] at hp
        cases hgb : giveBackDataTy? R τ with
        | none => rw [hgb] at hp; cases hp
        | some _ => rw [hgb] at hp; cases hp; cases heq'
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
    · obtain ⟨p₀, hp₀, hfp₀⟩ := List.mem_filterMap.mp hpl₀
      obtain ⟨p₁, hp₁, hfp₁⟩ := List.mem_filterMap.mp hpl₁
      cases p₀ with
      | projLoans σ₀ τ₀ R₀ =>
        cases p₁ with
        | projLoans σ₁ τ₁ R₁ =>
          simp only [AbsProj.projLoansSlotData?] at hfp₀ hfp₁
          cases hgb₀ : giveBackDataTy? R₀ τ₀ with
          | none => rw [hgb₀] at hfp₀; cases hfp₀
          | some d₀ =>
            rw [hgb₀] at hfp₀; cases hfp₀
            cases hgb₁ : giveBackDataTy? R₁ τ₁ with
            | none => rw [hgb₁] at hfp₁; cases hfp₁
            | some d₁ =>
              rw [hgb₁] at hfp₁; cases hfp₁
              have hne_nil : R₀ ≠ [] := fun he => by subst he; rw [giveBackDataTy?_nil] at hgb₀; cases hgb₀
              obtain ⟨ρ, hρ⟩ := List.exists_mem_of_ne_nil R₀ hne_nil
              have hreg := hproj.projLoanRegionsNodup σ₀
              have hnd_perm := (perm_flatMap (fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ₀)).flatMap AbsProj.regions) hperm_abs).nodup_iff.mp hreg
              simp only [List.flatMap_cons, List.nodup_append] at hnd_perm
              have hmem₀ : ρ ∈ (A₀.projs.filter fun p => p.isProjLoans && (p.symId == σ₀)).flatMap AbsProj.regions :=
                List.mem_flatMap.mpr ⟨.projLoans σ₀ τ₀ R₀, List.mem_filter.mpr ⟨hp₀, by simp [AbsProj.isProjLoans, AbsProj.symId]⟩, hρ⟩
              have hmem₁ : ρ ∈ (A₁.projs.filter fun p => p.isProjLoans && (p.symId == σ₀)).flatMap AbsProj.regions :=
                List.mem_flatMap.mpr ⟨.projLoans σ₀ τ₁ R₀, List.mem_filter.mpr ⟨hp₁, by simp [AbsProj.isProjLoans, AbsProj.symId]⟩, hρ⟩
              exact hnd_perm.2.2 ρ hmem₀ ρ (List.mem_append_left _ hmem₁) rfl
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hfp₁
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hfp₀
  have hdisj_out : (A₀.outSlotData ++ A₁.outSlotData).Nodup := by
    refine List.nodup_append.mpr ⟨hproj.outSlotNodup A₀ hm₀, hproj.outSlotNodup A₁ hm₁, ?_⟩
    intro x hx₀ y hx₁ heq; subst heq
    simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
      List.mem_append, List.mem_map] at hx₀ hx₁
    rcases hx₀ with ⟨⟨ℓ, d₀⟩, hbm₀, rfl⟩ | hpb₀ <;> rcases hx₁ with ⟨⟨ℓ', d₁⟩, hbm₁, heq'⟩ | hpb₁
    · cases heq'
      obtain ⟨v₀, hv₀, hvm₀⟩ := List.mem_flatMap.mp hbm₀
      obtain ⟨v₁, hv₁, hvm₁⟩ := List.mem_flatMap.mp hbm₁
      have hc₀ : 1 ≤ A₀.countBorrowMut ℓ := RegionAbs.containsBorrowMut_iff_countBorrowMut_pos.mp
        (List.any_eq_true.mpr ⟨v₀, hv₀, valContainsBorrowMut_of_mem_activeBorrowsMutData hvm₀⟩)
      have hc₁ : 1 ≤ A₁.countBorrowMut ℓ := RegionAbs.containsBorrowMut_iff_countBorrowMut_pos.mp
        (List.any_eq_true.mpr ⟨v₁, hv₁, valContainsBorrowMut_of_mem_activeBorrowsMutData hvm₁⟩)
      have htot := (huniqBor ℓ).2.2.1
      have hsum := perm_map_sum (RegionAbs.countBorrowMut ℓ) hperm_abs
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons] at hsum
      dsimp only [State.absCountBorrowMut] at htot
      omega
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hpb₁
      cases p with
      | projBorrows σ τ R =>
        simp only [AbsProj.projBorrowsSlotData?] at hp
        cases hgb : giveBackDataTy? R τ with
        | none => rw [hgb] at hp; cases hp
        | some _ => rw [hgb] at hp; cases hp
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hpb₀
      cases p with
      | projBorrows σ τ R =>
        simp only [AbsProj.projBorrowsSlotData?] at hp
        cases hgb : giveBackDataTy? R τ with
        | none => rw [hgb] at hp; cases hp
        | some _ => rw [hgb] at hp; cases hp; cases heq'
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
    · exact hdisjProjBorrows x hpb₀ x hpb₁ rfl
  have hsum_abs_remove : ∀ {f : RegionAbs → Nat},
      (Ω.abs.map f).sum = f A₀ + f A₁ + (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).abs.map f).sum := by
    intro f
    have h := perm_map_sum f hperm_abs
    simpa [List.map_cons, List.sum_cons, Nat.add_assoc] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hproj.inSlotNodup B (hmem_old_of_mem hB).1
    · have hnd_swap := ((list_perm_middle_swap
          (A₀.loansMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) A₀.projLoansData
          (A₁.loansMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) A₁.projLoansData).nodup_iff.mp hdisj_in)
      exact hin_p.nodup_iff.mpr (hin_s.nodup hnd_swap)
  · intro B hB
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hproj.outSlotNodup B (hmem_old_of_mem hB).1
    · have hnd_swap := ((list_perm_middle_swap
          (A₀.borrowsMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) A₀.projBorrowsData
          (A₁.borrowsMutData.map (fun (ℓ, d) => (SlotKey.loan ℓ, d))) A₁.projBorrowsData).nodup_iff.mp hdisj_out)
      exact hout_p.nodup_iff.mpr (hout_s.nodup hnd_swap)
  · intro B hB ℓ σ τ hkp hm
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hproj.noKeyPresInValSymBs B (hmem_old_of_mem hB).1 ℓ σ τ hkp (hvalSymBs_sub σ hm)
    · rcases hprojs_mem _ hkp with hp₀ | hp₁
      · exact hproj.noKeyPresInValSymBs A₀ hm₀ ℓ σ τ hp₀ (hvalSymBs_sub σ hm)
      · exact hproj.noKeyPresInValSymBs A₁ hm₁ ℓ σ τ hp₁ (hvalSymBs_sub σ hm)
  · intro B hB ℓ σ τ hkp ⟨τ', hca⟩
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hproj.noKeyPresInValSyms B (hmem_old_of_mem hB).1 ℓ σ τ hkp ⟨τ', hany_sub σ τ' hca⟩
    · rcases hprojs_mem _ hkp with hp₀ | hp₁
      · exact hproj.noKeyPresInValSyms A₀ hm₀ ℓ σ τ hp₀ ⟨τ', hany_sub σ τ' hca⟩
      · exact hproj.noKeyPresInValSyms A₁ hm₁ ℓ σ τ hp₁ ⟨τ', hany_sub σ τ' hca⟩
  · intro B₁ hB₁ ℓ₁ σ τ₁ hkp₁ B₂ hB₂ ℓ₂ τ₂ hkp₂
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB₁ hB₂
    rcases hB₁ with hB₁ | rfl <;> rcases hB₂ with hB₂ | rfl
    · exact hproj.keyPresUnique B₁ (hmem_old_of_mem hB₁).1 ℓ₁ σ τ₁ hkp₁ B₂ (hmem_old_of_mem hB₂).1 ℓ₂ τ₂ hkp₂
    · rcases hprojs_mem _ hkp₂ with hp₀ | hp₁
      · exact hproj.keyPresUnique B₁ (hmem_old_of_mem hB₁).1 ℓ₁ σ τ₁ hkp₁ A₀ hm₀ ℓ₂ τ₂ hp₀
      · exact hproj.keyPresUnique B₁ (hmem_old_of_mem hB₁).1 ℓ₁ σ τ₁ hkp₁ A₁ hm₁ ℓ₂ τ₂ hp₁
    · rcases hprojs_mem _ hkp₁ with hp₀ | hp₁
      · exact hproj.keyPresUnique A₀ hm₀ ℓ₁ σ τ₁ hp₀ B₂ (hmem_old_of_mem hB₂).1 ℓ₂ τ₂ hkp₂
      · exact hproj.keyPresUnique A₁ hm₁ ℓ₁ σ τ₁ hp₁ B₂ (hmem_old_of_mem hB₂).1 ℓ₂ τ₂ hkp₂
    · rcases hprojs_mem _ hkp₁ with hp₁₀ | hp₁₁ <;> rcases hprojs_mem _ hkp₂ with hp₂₀ | hp₂₁
      · exact hproj.keyPresUnique A₀ hm₀ ℓ₁ σ τ₁ hp₁₀ A₀ hm₀ ℓ₂ τ₂ hp₂₀
      · exact hproj.keyPresUnique A₀ hm₀ ℓ₁ σ τ₁ hp₁₀ A₁ hm₁ ℓ₂ τ₂ hp₂₁
      · exact hproj.keyPresUnique A₁ hm₁ ℓ₁ σ τ₁ hp₁₁ A₀ hm₀ ℓ₂ τ₂ hp₂₀
      · exact hproj.keyPresUnique A₁ hm₁ ℓ₁ σ τ₁ hp₁₁ A₁ hm₁ ℓ₂ τ₂ hp₂₁
  · intro B₁ hB₁ ℓ₁ σ τ₁ hkp₁ B₂ hB₂ ℓ₂ τ₂ hkp₂
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB₁ hB₂
    rcases hB₁ with hB₁ | rfl <;> rcases hB₂ with hB₂ | rfl
    · exact hproj.keyPresUniqueAbs B₁ (hmem_old_of_mem hB₁).1 ℓ₁ σ τ₁ hkp₁ B₂ (hmem_old_of_mem hB₂).1 ℓ₂ τ₂ hkp₂
    · obtain ⟨hB₁m, hne₀, hne₁⟩ := hmem_old_of_mem hB₁
      rcases hprojs_mem _ hkp₂ with hp₀ | hp₁
      · exact absurd (hproj.keyPresUniqueAbs B₁ hB₁m ℓ₁ σ τ₁ hkp₁ A₀ hm₀ ℓ₂ τ₂ hp₀) hne₀
      · exact absurd (hproj.keyPresUniqueAbs B₁ hB₁m ℓ₁ σ τ₁ hkp₁ A₁ hm₁ ℓ₂ τ₂ hp₁) hne₁
    · obtain ⟨hB₂m, hne₀, hne₁⟩ := hmem_old_of_mem hB₂
      rcases hprojs_mem _ hkp₁ with hp₀ | hp₁
      · exact absurd (hproj.keyPresUniqueAbs A₀ hm₀ ℓ₁ σ τ₁ hp₀ B₂ hB₂m ℓ₂ τ₂ hkp₂) hne₀.symm
      · exact absurd (hproj.keyPresUniqueAbs A₁ hm₁ ℓ₁ σ τ₁ hp₁ B₂ hB₂m ℓ₂ τ₂ hkp₂) hne₁.symm
    · rfl
  · intro B hB ℓ σ τ hkp ℓ' τ' hkp'
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hproj.keyPresUniqueLoan B (hmem_old_of_mem hB).1 ℓ σ τ hkp ℓ' τ' hkp'
    · rcases hprojs_mem _ hkp with hp₀ | hp₁ <;> rcases hprojs_mem _ hkp' with hp₀' | hp₁'
      · exact hproj.keyPresUniqueLoan A₀ hm₀ ℓ σ τ hp₀ ℓ' τ' hp₀'
      · exact absurd (hproj.keyPresUniqueAbs A₀ hm₀ ℓ σ τ hp₀ A₁ hm₁ ℓ' τ' hp₁') hne
      · exact absurd (hproj.keyPresUniqueAbs A₁ hm₁ ℓ σ τ hp₁ A₀ hm₀ ℓ' τ' hp₀') hne.symm
      · exact hproj.keyPresUniqueLoan A₁ hm₁ ℓ σ τ hp₁ ℓ' τ' hp₁'
  · intro B hB ℓ σ τ hkp
    have hlt_orig :
        (Ω.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == σ)).sum <
          (Ω.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == σ)).sum := by
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hproj.keyPresHasMoreProjLoans B (hmem_old_of_mem hB).1 ℓ σ τ hkp
      · rcases hprojs_mem _ hkp with hp₀ | hp₁
        · exact hproj.keyPresHasMoreProjLoans A₀ hm₀ ℓ σ τ hp₀
        · exact hproj.keyPresHasMoreProjLoans A₁ hm₁ ℓ σ τ hp₁
    obtain ⟨k, hk_pb, hk_pl⟩ := hcnt σ
    have hpb_orig := hsum_abs_remove (f := fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == σ))
    have hpl_orig := hsum_abs_remove (f := fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == σ))
    dsimp only [Ω', State.pushAbs]
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    omega
  · intro B hB σ τ R hpb hm'
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hproj.noProjBorrowsInValSymBs B (hmem_old_of_mem hB).1 σ τ R hpb (hvalSymBs_sub σ hm')
    · rcases hprojs_mem _ hpb with hp₀ | hp₁
      · exact hproj.noProjBorrowsInValSymBs A₀ hm₀ σ τ R hp₀ (hvalSymBs_sub σ hm')
      · exact hproj.noProjBorrowsInValSymBs A₁ hm₁ σ τ R hp₁ (hvalSymBs_sub σ hm')
  · intro B hB σ τ hst τ' R hpl
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hproj.projLoansEqUpToRegions B (hmem_old_of_mem hB).1 σ τ (hsbType_sub σ τ hst) τ' R hpl
    · rcases hprojs_mem _ hpl with hp₀ | hp₁
      · exact hproj.projLoansEqUpToRegions A₀ hm₀ σ τ (hsbType_sub σ τ hst) τ' R hp₀
      · exact hproj.projLoansEqUpToRegions A₁ hm₁ σ τ (hsbType_sub σ τ hst) τ' R hp₁
  · intro B hB σ τ hst τ' R hpl
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hproj.projLoansRefRegionMatch B (hmem_old_of_mem hB).1 σ τ (hsbType_sub σ τ hst) τ' R hpl
    · rcases hprojs_mem _ hpl with hp₀ | hp₁
      · exact hproj.projLoansRefRegionMatch A₀ hm₀ σ τ (hsbType_sub σ τ hst) τ' R hp₀
      · exact hproj.projLoansRefRegionMatch A₁ hm₁ σ τ (hsbType_sub σ τ hst) τ' R hp₁
  · intro σ τ hst; exact hproj.noRefInRef σ τ (hsbType_sub σ τ hst)
  · intro σ
    let g : RegionAbs → List RegionVar := fun C =>
      (C.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions
    have hnd_orig : (g A₀ ++ g A₁ ++ (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).abs.flatMap g)).Nodup := by
      have hp := perm_flatMap g hperm_abs
      simp only [List.flatMap_cons, ← List.append_assoc] at hp
      exact hp.nodup_iff.mp (hproj.projLoanRegionsNodup σ)
    obtain ⟨sub, hsub_p, hsub_s⟩ := hreg σ
    have hnd_mid : (sub ++ (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).abs.flatMap g)).Nodup :=
      (List.Sublist.append hsub_s (.refl _)).nodup hnd_orig
    have hp_new : (Ω'.abs.flatMap g).Perm (sub ++ (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).abs.flatMap g)) := by
      dsimp only [Ω', State.pushAbs]
      rw [List.flatMap_append, List.flatMap_singleton]
      exact List.perm_append_comm.trans (.append_right _ hsub_p)
    exact hp_new.nodup_iff.mpr hnd_mid

private theorem tyRefRegionsMatch_refl (R : List RegionVar) (τ : Ty) :
    tyRefRegionsMatch R τ τ := by
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  | sum τ₀ τ₁ ih₀ ih₁ => exact ⟨ih₀, ih₁⟩
  | ref _ _ ih => exact ⟨Iff.rfl, ih⟩
  | refMut _ _ ih | unsafeCell _ ih => exact ih
  | bool | int | unit | rawPtr _ | adt _ => trivial

private theorem state_update_nonAbs_spec {Ω Ω_mid : State} {h : Hole} {v w : Val}
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω_mid) :
    ∃ id_r v_r v_r', h.root = .id id_r ∧ Ω id_r = some v_r ∧
      v_r.lookup (holeToValHole h) = some v ∧ v_r.update (holeToValHole h) w = some v_r' ∧
      Ω_mid = Ω.set id_r v_r' := by
  have hroot_id : ∀ h' : Hole, h'.insideAbs = Bool.false → ∃ id_r, h'.root = .id id_r := by
    intro h' hn
    induction h' with
    | id id_r => exact ⟨id_r, rfl⟩
    | abs _ _ => simp [Hole.insideAbs] at hn
    | step h'' _ ih => exact ih hn
  obtain ⟨id_r, hr_eq⟩ := hroot_id h hnotInAbs
  rcases State.update_eq_root_cases hupd with ⟨id, hid, hv_eq, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · subst hid; cases hr_eq
    refine ⟨id_r, v, w, rfl, hlook, by simp [holeToValHole, Val.lookup], by simp [holeToValHole, Val.update], rfl⟩
  · simp only [Hole.ofRoot, hr_eq, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
    have hvl : v_r.lookup (holeToValHole h) = some v := by
      have hl := hlook
      rw [← ofRoot_append_holeToValHole h,
        State.lookup_append (by simpa [Hole.ofRoot, hr_eq, State.lookup] using hlook_r)] at hl
      exact hl
    exact ⟨id_r, v_r, v_r', hr_eq, hlook_r, hvl, hv_upd, hrupd.symm⟩

theorem StateProjWF.preserves_toSymbolicWithBorrows {Ω Ω_mid : State} {h : Hole} {v : Val}
    {σ : SymId} {τ : Ty} {absId : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    (_hall : Ω.AllUniqueAbs) (huniqLoan : Ω.UniqueLoanMut) (huniqBor : Ω.UniqueBorrowMut)
    (huniqSym : Ω.UniqueSym) (hproj : StateProjWF Ω)
    (hlook : Ω.lookup h = some v) (hnotInAbs : h.insideAbs = Bool.false)
    (hfreshSym : Ω.FreshSym σ) (_hfreshAbs : Ω.FreshAbsId absId)
    (hupd : Ω.update h (.symB σ τ) = some Ω_mid)
    (hto : ToAbs v As) (hnoRefInRef : τ.noRefInRef = Bool.true) :
    StateProjWF (Ω_mid.pushAbs
      { absId := absId
        regions := regions
        vals := As.flatMap RegionAbs.vals
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }) := by
  let A_new : RegionAbs :=
    { absId := absId
      regions := regions
      vals := As.flatMap RegionAbs.vals
      projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }
  let Ω' := Ω_mid.pushAbs A_new
  obtain ⟨id_r, v_r, v_r', hr_eq, hget_r, hvl_r, hup_r, heq_mid⟩ :=
    state_update_nonAbs_spec hnotInAbs hlook hupd
  have hmid_env : ∀ id w, Ω_mid id = some w →
      (id = id_r ∧ w = v_r') ∨ (id ≠ id_r ∧ Ω id = some w) := by
    intro id w hg
    rw [heq_mid, State.set_apply] at hg
    simp only [beq_iff_eq] at hg
    split at hg
    · cases hg; exact .inl ⟨‹_›, rfl⟩
    · exact .inr ⟨‹_›, hg⟩
  have hmid_abs : Ω_mid.abs = Ω.abs := by rw [heq_mid]; rfl
  have hsym_p := toAbs_sym_props hto
  have hno_pl_kp := toAbs_no_projLoans_and_no_keyPres hto
  have hpb_nd := toAbs_projBorrows_nodup_and_disj hto (fun σ' => by
    have h1 := valCountSym_le_of_lookup σ' hvl_r
    have h2 := (huniqSym σ').1 id_r v_r hget_r
    omega)
  have hv_fresh_σ : v.containsSym σ = Bool.false := by
    cases hc : v.containsSym σ
    · rfl
    · exfalso; exact hfreshSym (.inl ⟨id_r, v_r, hget_r, by
        have := valCountSym_le_of_lookup σ hvl_r
        have := Val.containsSym_iff_countSym_pos.mp hc
        exact Val.containsSym_iff_countSym_pos.mpr (by omega)⟩)
  have hvr_σ : v_r.containsSym σ = Bool.false := by
    cases hc : v_r.containsSym σ
    · rfl
    · exfalso; exact hfreshSym (.inl ⟨id_r, v_r, hget_r, hc⟩)
  have hvr'_sym_ne : ∀ σ' ≠ σ, ∀ τ', valContainsAnySymWithTy v_r' σ' τ' = Bool.true →
      valContainsAnySymWithTy v_r σ' τ' = Bool.true := by
    intro σ' hne τ' hc
    rcases valContainsAnySymWithTy_of_update hup_r hc with h0 | h1
    · exact h0
    · simp only [valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at h1
      exact absurd h1.1.symm hne
  have hvr'_symB_ne : ∀ σ' ≠ σ, ∀ τ', valContainsSymBWithTy v_r' σ' τ' = Bool.true →
      valContainsSymBWithTy v_r σ' τ' = Bool.true := by
    intro σ' hne τ' hc
    rcases valContainsSymBWithTy_of_update hup_r hc with h0 | h1
    · exact h0
    · simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at h1
      exact absurd h1.1.symm hne
  have hval_sym_of_sbTy : ∀ {v : Val} {s : SymId} {τ : Ty},
      valContainsSymBWithTy v s τ = Bool.true → v.containsSym s = Bool.true := by
    intro v s τ hc
    induction v <;> simp_all [valContainsSymBWithTy, Val.containsSym]
    exact hc.imp ‹_› ‹_›
  have hvr'_allSymBs : ∀ σ', σ' ∈ valAllSymBs v_r' → σ' = σ ∨ σ' ∈ valAllSymBs v_r := by
    intro σ' hm
    have hc := mem_valAllSymBs_iff.mp hm
    have haux : ∀ {w₀ w₁ : Val} {vh : ValHole}, w₀.update vh (.symB σ τ) = some w₁ →
        valContainsSymB σ' w₁ = Bool.true → σ' = σ ∨ valContainsSymB σ' w₀ = Bool.true := by
      intro w₀ w₁ vh hu hcw
      induction w₀ generalizing vh w₁ with
      | pair a b iha ihb =>
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.update, Option.some.injEq] at hu; subst hu
          simp only [valContainsSymB, beq_iff_eq] at hcw; exact .inl hcw
        · rw [Val.update_prepend] at hu
          cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try (cases hu; done)
          · obtain ⟨a', ha', rfl⟩ := hu
            simp only [valContainsSymB, Bool.or_eq_true] at hcw ⊢
            rcases hcw with h0 | h1
            · exact (iha ha' h0).imp id .inl
            · exact .inr (.inr h1)
          · obtain ⟨b', hb', rfl⟩ := hu
            simp only [valContainsSymB, Bool.or_eq_true] at hcw ⊢
            rcases hcw with h0 | h1
            · exact .inr (.inl h0)
            · exact (ihb hb' h1).imp id .inr
      | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.update, Option.some.injEq] at hu; subst hu
          simp only [valContainsSymB, beq_iff_eq] at hcw; exact .inl hcw
        · rw [Val.update_prepend] at hu
          cases δ₀ <;> simp only [Option.map_eq_some_iff] at hu <;> try (cases hu; done)
          obtain ⟨a', ha', rfl⟩ := hu
          exact ih ha' hcw
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
      | sym _ _ | symB _ _ | ignored _ =>
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · simp only [Val.update, Option.some.injEq] at hu; subst hu
          simp only [valContainsSymB, beq_iff_eq] at hcw; exact .inl hcw
        · rw [Val.update_prepend] at hu; cases δ₀ <;> cases hu
    exact (haux hup_r hc).imp id mem_valAllSymBs_iff.mpr
  have hvr'_sym_self : ∀ τ', valContainsSymBWithTy v_r' σ τ' = Bool.true → τ' = τ := by
    intro τ' hc
    rcases valContainsSymBWithTy_of_update hup_r hc with h0 | h1
    · exfalso; exact absurd (.inl ⟨id_r, v_r, hget_r, hval_sym_of_sbTy h0⟩) hfreshSym
    · simp only [valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at h1; exact h1.2.symm
  have hvalSymBs_sub : ∀ σ', σ' ∈ stateValSymBs Ω' → σ' = σ ∨ σ' ∈ stateValSymBs Ω := by
    intro σ' hm
    rw [mem_stateValSymBs_iff] at hm
    rcases hm with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
    · rcases hmid_env id w hg with ⟨rfl, rfl⟩ | ⟨_, hg₀⟩
      · rcases hvr'_allSymBs σ' (mem_valAllSymBs_iff.mpr hcw) with rfl | hm₀
        · exact .inl rfl
        · exact .inr (mem_stateValSymBs_iff.mpr (.inl ⟨id, v_r, hget_r, mem_valAllSymBs_iff.mp hm₀⟩))
      · exact .inr (mem_stateValSymBs_iff.mpr (.inl ⟨id, w, hg₀, hcw⟩))
    · simp only [Ω', State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact .inr (mem_stateValSymBs_iff.mpr (.inr ⟨B, hB₀, w, hw, hcw⟩))
      · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hw
        have hm_v := hsym_p.1 B hB w hwB σ' (mem_valAllSymBs_iff.mpr hcw)
        exact .inr (mem_stateValSymBs_of_lookup hlook (mem_valAllSymBs_iff.mp hm_v))
  have hany_sub : ∀ σ' ≠ σ, ∀ τ', stateContainsAnySymWithTy Ω' σ' τ' → stateContainsAnySymWithTy Ω σ' τ' := by
    intro σ' hne τ' hc
    rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
    · rcases hmid_env id w hg with ⟨rfl, rfl⟩ | ⟨_, hg₀⟩
      · exact .inl ⟨id, v_r, hget_r, hvr'_sym_ne σ' hne τ' hcw⟩
      · exact .inl ⟨id, w, hg₀, hcw⟩
    · simp only [Ω', State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact .inr ⟨B, hB₀, w, hw, hcw⟩
      · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hw
        exact stateContainsAnySymWithTy_of_lookup hlook (hsym_p.2.1 B hB w hwB σ' τ' hcw)
  have hsbType_ne : ∀ σ' ≠ σ, ∀ τ', StateSymBType Ω' σ' τ' → StateSymBType Ω σ' τ' := by
    intro σ' hne τ' hc
    rcases hc with (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩) | ⟨B, hB, ℓ, hkp⟩
    · rcases hmid_env id w hg with ⟨rfl, rfl⟩ | ⟨_, hg₀⟩
      · exact .inl (.inl ⟨id, v_r, hget_r, hvr'_symB_ne σ' hne τ' hcw⟩)
      · exact .inl (.inl ⟨id, w, hg₀, hcw⟩)
    · simp only [Ω', State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact .inl (.inr ⟨B, hB₀, w, hw, hcw⟩)
      · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hw
        exact .inl (stateContainsSymBWithTy_of_lookup hlook (hsym_p.2.2.1 B hB w hwB σ' τ' hcw))
    · simp only [Ω', State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact .inr ⟨B, hB₀, ℓ, hkp⟩
      · exfalso
        simp only [A_new, List.mem_append, List.mem_map] at hkp
        rcases hkp with hkp_a | ⟨r, _, hkp_r⟩
        · obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hkp_a
          exact (hno_pl_kp B hB (.keyPres ℓ σ' τ') hpB).2 rfl
        · cases hkp_r
  have hsbType_self : ∀ τ', StateSymBType Ω' σ τ' → τ' = τ := by
    intro τ' hc
    rcases hc with (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩) | ⟨B, hB, ℓ, hkp⟩
    · rcases hmid_env id w hg with ⟨rfl, rfl⟩ | ⟨_, hg₀⟩
      · exact hvr'_sym_self τ' hcw
      · exact absurd (.inl ⟨id, w, hg₀, hval_sym_of_sbTy hcw⟩) hfreshSym
    · simp only [Ω', State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact absurd (.inr ⟨B, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inl ⟨w, hw, hval_sym_of_sbTy hcw⟩⟩) hfreshSym
      · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hw
        have hvc := hsym_p.2.2.2.2.2 B hB w hwB σ (hval_sym_of_sbTy hcw)
        rw [hv_fresh_σ] at hvc; cases hvc
    · simp only [Ω', State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact absurd (.inr ⟨B, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨.keyPres ℓ σ τ', hkp, by simp [AbsProj.containsSym]⟩⟩) hfreshSym
      · simp only [A_new, List.mem_append, List.mem_map] at hkp
        rcases hkp with hkp_a | ⟨r, _, hkp_r⟩
        · obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hkp_a
          exact False.elim ((hno_pl_kp B hB (.keyPres ℓ σ τ') hpB).2 rfl)
        · cases hkp_r
  have hflatMap_pb_nodup : ∀ {w : Val} {Bs : List RegionAbs}, ToAbs w Bs → (∀ σ', w.countSym σ' ≤ 1) →
      ((Bs.flatMap RegionAbs.projs).filterMap AbsProj.projBorrowsSlotData?).Nodup := by
    intro w Bs htoW hcW
    induction htoW with
    | empty _ => exact List.nodup_nil
    | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ => exact List.nodup_nil
    | sumLeft _ ih | sumRight _ ih => exact ih hcW
    | @pair w₀ w₁ Bs₀ Bs₁ hl hr _ ihl ihr =>
      have hc₀ : ∀ σ', w₀.countSym σ' ≤ 1 := fun σ' => by have := hcW σ'; simp [Val.countSym] at this; omega
      have hc₁ : ∀ σ', w₁.countSym σ' ≤ 1 := fun σ' => by have := hcW σ'; simp [Val.countSym] at this; omega
      simp only [List.flatMap_append, List.filterMap_append, List.nodup_append]
      refine ⟨ihl hc₀, ihr hc₁, ?_⟩
      rintro ⟨k₁, d₁⟩ hm₁ ⟨k₂, d₂⟩ hm₂ heq; cases heq
      obtain ⟨p₁, hp₁, hfp₁⟩ := List.mem_filterMap.mp hm₁
      obtain ⟨p₂, hp₂, hfp₂⟩ := List.mem_filterMap.mp hm₂
      obtain ⟨B₁, hB₁, hpB₁⟩ := List.mem_flatMap.mp hp₁
      obtain ⟨B₂, hB₂, hpB₂⟩ := List.mem_flatMap.mp hp₂
      obtain ⟨σ₁, τ₁, R₁, rfl⟩ := (toAbs_sym_props hl).2.2.2.2.1 B₁ hB₁ p₁ hpB₁
      obtain ⟨σ₂, τ₂, R₂, rfl⟩ := (toAbs_sym_props hr).2.2.2.2.1 B₂ hB₂ p₂ hpB₂
      simp only [AbsProj.projBorrowsSlotData?] at hfp₁ hfp₂
      cases hgb₁ : giveBackDataTy? R₁ τ₁ with
      | none => rw [hgb₁] at hfp₁; cases hfp₁
      | some d₁' =>
        rw [hgb₁] at hfp₁; cases hfp₁
        cases hgb₂ : giveBackDataTy? R₂ τ₂ with
        | none => rw [hgb₂] at hfp₂; cases hfp₂
        | some d₂' =>
          rw [hgb₂] at hfp₂; cases hfp₂
          have hpos₁ : 1 ≤ w₀.countSym σ₁ :=
            Val.containsSym_iff_countSym_pos.mp ((toAbs_sym_props hl).2.2.2.1 B₁ hB₁ σ₁ τ₁ R₁ hpB₁).1
          have hpos₂ : 1 ≤ w₁.countSym σ₁ :=
            Val.containsSym_iff_countSym_pos.mp ((toAbs_sym_props hr).2.2.2.1 B₂ hB₂ σ₁ τ₂ R₁ hpB₂).1
          have := hcW σ₁; simp only [Val.countSym] at this; omega
    | @mutBorrow ℓ₀ v₀ As₀ _ _ _ hnb hinner _ _ _ _ =>
      have hnil := toAbs_projs_nil_of_hasNoBorrowsOrBot hinner hnb
      have hflat_projs_nil : ∀ Xs : List RegionAbs, (∀ X ∈ Xs, X.projs = []) → Xs.flatMap RegionAbs.projs = [] := by
        intro Xs hXs; induction Xs with
        | nil => rfl
        | cons B Bs ihB => rw [List.flatMap_cons, hXs B (.head _), List.nil_append]; exact ihB (fun C hC => hXs C (.tail _ hC))
      simp [hflat_projs_nil As₀ hnil]
    | symB absId₀ reg₀ σ₀ τ₀ _ _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact (toAbs_projBorrows_nodup_and_disj (.symB absId₀ reg₀ σ₀ τ₀ ‹_› ‹_›) hcW).1 _ (.head _)
  have hpb_Anew_nd : A_new.projBorrowsData.Nodup := by
    simp only [A_new, RegionAbs.projBorrowsData, List.filterMap_append]
    have hnd_tail : ((τ.distinctRegions.map fun r => AbsProj.projLoans σ τ [r]).filterMap AbsProj.projBorrowsSlotData?) = [] := by
      rw [List.filterMap_map]; simp [Function.comp_def, AbsProj.projBorrowsSlotData?]
    rw [hnd_tail, List.append_nil]
    exact hflatMap_pb_nodup hto (fun σ' => by
      have h1 := valCountSym_le_of_lookup σ' hvl_r
      have h2 := (huniqSym σ').1 id_r v_r hget_r
      omega)
  have hflat_count_lm : ∀ (ℓ : Loan) (Xs : List RegionAbs),
      ((Xs.flatMap RegionAbs.vals |>.flatMap Val.activeLoansMutData).map Prod.fst).count ℓ =
      (Xs.map fun B => (B.vals.flatMap Val.activeLoansMutData |>.map Prod.fst).count ℓ).sum := by
    intro ℓ Xs; induction Xs with
    | nil => simp
    | cons B Bs ihB => simp only [List.flatMap_cons, List.flatMap_append, List.map_append, List.count_append, List.map_cons, List.sum_cons]; rw [ihB]
  have hflat_count_bm : ∀ (ℓ : Loan) (Xs : List RegionAbs),
      ((Xs.flatMap RegionAbs.vals |>.flatMap Val.activeBorrowsMutData).map Prod.fst).count ℓ =
      (Xs.map fun B => (B.vals.flatMap Val.activeBorrowsMutData |>.map Prod.fst).count ℓ).sum := by
    intro ℓ Xs; induction Xs with
    | nil => simp
    | cons B Bs ihB => simp only [List.flatMap_cons, List.flatMap_append, List.map_append, List.count_append, List.map_cons, List.sum_cons]; rw [ihB]
  have hsum_le : ∀ {α : Type} (f : α → Nat) {x : α} {xs : List α}, x ∈ xs → f x ≤ (xs.map f).sum := by
    intro α f x xs hx; induction xs with
    | nil => cases hx
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := ih hx'; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB₀ | rfl
    · exact hproj.inSlotNodup B hB₀
    · simp only [RegionAbs.inSlotData]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · simp only [RegionAbs.loansMutData]
        refine nodup_map_on (nodup_of_count_fst_le_one fun ℓ => ?_) (by rintro ⟨ℓ₁, d₁⟩ _ ⟨ℓ₂, d₂⟩ _ heq; cases heq; rfl)
        rw [hflat_count_lm ℓ As]
        have h1 := toAbs_vals_activeLoansMut_sum_le hto ℓ
        have h2 := valCountLoanMut_le_of_lookup ℓ hvl_r
        have h3 := (huniqLoan ℓ).1 id_r v_r hget_r
        omega
      · dsimp only [A_new, RegionAbs.projLoansData]
        rw [List.filterMap_append]
        have hpl_as : (As.flatMap RegionAbs.projs).filterMap AbsProj.projLoansSlotData? = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro p hp
          obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp
          obtain ⟨σ', τ', R', rfl⟩ := hsym_p.2.2.2.2.1 B hB p hpB
          rfl
        rw [hpl_as, List.nil_append, List.filterMap_map]
        suffices h : ∀ rs : List RegionVar, rs.Nodup →
            (rs.filterMap (AbsProj.projLoansSlotData? ∘ fun r => AbsProj.projLoans σ τ [r])).Nodup from
          h _ (Ty.distinctRegions_nodup τ)
        intro rs hnd
        induction rs with
        | nil => exact List.nodup_nil
        | cons r rs ih =>
          simp only [List.nodup_cons] at hnd
          dsimp only [List.filterMap, Function.comp_def, AbsProj.projLoansSlotData?]
          cases hgb : giveBackDataTy? [r] τ with
          | none => dsimp only [Option.map]; exact ih hnd.2
          | some dty =>
            dsimp only [Option.map]
            simp only [List.nodup_cons, List.mem_filterMap]
            refine ⟨?_, ih hnd.2⟩
            rintro ⟨r', hr', heq⟩
            cases hgb' : giveBackDataTy? [r'] τ with
            | none => rw [hgb'] at heq; cases heq
            | some dty' => rw [hgb'] at heq; cases heq; exact hnd.1 hr'
      · rintro ⟨k₁, d₁⟩ hm₁ ⟨k₂, d₂⟩ hm₂ heq
        simp only [RegionAbs.loansMutData, List.mem_map] at hm₁
        obtain ⟨⟨ℓ₁, d₁'⟩, _, heq1⟩ := hm₁
        cases heq1; cases heq
        obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hm₂
        cases p with
        | projLoans σ' τ' R' =>
          simp only [AbsProj.projLoansSlotData?] at hp
          cases hgb : giveBackDataTy? R' τ' with
          | none => rw [hgb] at hp; cases hp
          | some _ => rw [hgb] at hp; cases hp
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
  · intro B hB
    simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB₀ | rfl
    · exact hproj.outSlotNodup B hB₀
    · simp only [RegionAbs.outSlotData]
      refine List.nodup_append.mpr ⟨?_, hpb_Anew_nd, ?_⟩
      · dsimp only [RegionAbs.borrowsMutData]
        refine nodup_map_on (nodup_of_count_fst_le_one fun ℓ => ?_) (by rintro ⟨ℓ₁, d₁⟩ _ ⟨ℓ₂, d₂⟩ _ heq; cases heq; rfl)
        rw [hflat_count_bm ℓ As]
        have h1 := toAbs_vals_activeBorrowsMut_sum_le hto ℓ
        have h2 := valCountBorrowMut_le_of_lookup ℓ hvl_r
        have h3 := (huniqBor ℓ).1 id_r v_r hget_r
        omega
      · rintro ⟨k₁, d₁⟩ hm₁ ⟨k₂, d₂⟩ hm₂ heq
        simp only [RegionAbs.borrowsMutData, List.mem_map] at hm₁
        obtain ⟨⟨ℓ₁, d₁'⟩, _, heq1⟩ := hm₁
        cases heq1; cases heq
        obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hm₂
        cases p with
        | projBorrows σ' τ' R' =>
          simp only [AbsProj.projBorrowsSlotData?] at hp
          cases hgb : giveBackDataTy? R' τ' with
          | none => rw [hgb] at hp; cases hp
          | some _ => rw [hgb] at hp; cases hp
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
  · intro B hB ℓ σ' τ' hkp hm
    simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB₀ | rfl
    · rcases hvalSymBs_sub σ' hm with rfl | hm₀
      · exact absurd (.inr ⟨B, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨.keyPres ℓ σ' τ', hkp, by simp [AbsProj.containsSym]⟩⟩) hfreshSym
      · exact hproj.noKeyPresInValSymBs B hB₀ ℓ σ' τ' hkp hm₀
    · exfalso
      simp only [List.mem_append, List.mem_map] at hkp
      rcases hkp with hkp_a | ⟨r, _, hkp_r⟩
      · obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hkp_a
        exact (hno_pl_kp B hB (.keyPres ℓ σ' τ') hpB).2 rfl
      · cases hkp_r
  · intro B hB ℓ σ' τ' hkp ⟨τ'', hca⟩
    simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB₀ | rfl
    · have hne : σ' ≠ σ := fun he => by
        subst he
        exact hfreshSym (.inr ⟨B, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨.keyPres ℓ σ' τ', hkp, by simp [AbsProj.containsSym]⟩⟩)
      exact hproj.noKeyPresInValSyms B hB₀ ℓ σ' τ' hkp ⟨τ'', hany_sub σ' hne τ'' hca⟩
    · exfalso
      simp only [List.mem_append, List.mem_map] at hkp
      rcases hkp with hkp_a | ⟨r, _, hkp_r⟩
      · obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hkp_a
        exact (hno_pl_kp B hB (.keyPres ℓ σ' τ') hpB).2 rfl
      · cases hkp_r
  · intro B₁ hB₁ ℓ₁ σ' τ₁ hkp₁ B₂ hB₂ ℓ₂ τ₂ hkp₂
    simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB₁ hB₂
    rcases hB₁ with hB₁₀ | rfl
    · rcases hB₂ with hB₂₀ | rfl
      · exact hproj.keyPresUnique B₁ hB₁₀ ℓ₁ σ' τ₁ hkp₁ B₂ hB₂₀ ℓ₂ τ₂ hkp₂
      · exfalso; simp only [List.mem_append, List.mem_map] at hkp₂
        rcases hkp₂ with hkp_a | ⟨r, _, hkp_r⟩
        · obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hkp_a; exact (hno_pl_kp B hB (.keyPres ℓ₂ σ' τ₂) hpB).2 rfl
        · cases hkp_r
    · exfalso; simp only [List.mem_append, List.mem_map] at hkp₁
      rcases hkp₁ with hkp_a | ⟨r, _, hkp_r⟩
      · obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hkp_a; exact (hno_pl_kp B hB (.keyPres ℓ₁ σ' τ₁) hpB).2 rfl
      · cases hkp_r
  · intro B₁ hB₁ ℓ₁ σ' τ₁ hkp₁ B₂ hB₂ ℓ₂ τ₂ hkp₂
    simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB₁ hB₂
    rcases hB₁ with hB₁₀ | rfl
    · rcases hB₂ with hB₂₀ | rfl
      · exact hproj.keyPresUniqueAbs B₁ hB₁₀ ℓ₁ σ' τ₁ hkp₁ B₂ hB₂₀ ℓ₂ τ₂ hkp₂
      · exfalso; simp only [List.mem_append, List.mem_map] at hkp₂
        rcases hkp₂ with hkp_a | ⟨r, _, hkp_r⟩
        · obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hkp_a; exact (hno_pl_kp B hB (.keyPres ℓ₂ σ' τ₂) hpB).2 rfl
        · cases hkp_r
    · exfalso; simp only [List.mem_append, List.mem_map] at hkp₁
      rcases hkp₁ with hkp_a | ⟨r, _, hkp_r⟩
      · obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hkp_a; exact (hno_pl_kp B hB (.keyPres ℓ₁ σ' τ₁) hpB).2 rfl
      · cases hkp_r
  · intro B hB ℓ σ' τ' hkp ℓ' τ'' hkp'
    simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB₀ | rfl
    · exact hproj.keyPresUniqueLoan B hB₀ ℓ σ' τ' hkp ℓ' τ'' hkp'
    · exfalso; simp only [List.mem_append, List.mem_map] at hkp
      rcases hkp with hkp_a | ⟨r, _, hkp_r⟩
      · obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hkp_a; exact (hno_pl_kp B hB (.keyPres ℓ σ' τ') hpB).2 rfl
      · cases hkp_r
  · intro B hB ℓ σ' τ' hkp
    simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB₀ | rfl
    · have hne : σ' ≠ σ := fun he => by
        subst he
        exact hfreshSym (.inr ⟨B, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨.keyPres ℓ σ' τ', hkp, by simp [AbsProj.containsSym]⟩⟩)
      have hpb_Anew : A_new.projs.countP (fun q => q.isProjBorrows && (q.symId == σ')) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro hqpb hqσ
        simp only [A_new, List.mem_append, List.mem_map] at hq
        rcases hq with hq_a | ⟨r, _, rfl⟩
        · obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hq_a
          obtain ⟨σ₀, τ₀, R₀, rfl⟩ := hsym_p.2.2.2.2.1 C hC q hpC
          dsimp only [AbsProj.symId] at hqσ; rw [hqσ] at hpC
          have hm_v := (hsym_p.2.2.2.1 C hC σ' τ₀ R₀ hpC).2
          exact hproj.noKeyPresInValSymBs B hB₀ ℓ σ' τ' hkp (mem_stateValSymBs_of_lookup hlook (mem_valAllSymBs_iff.mp hm_v))
        · simp [AbsProj.isProjBorrows] at hqpb
      have hpl_Anew : A_new.projs.countP (fun q => q.isProjLoans && (q.symId == σ')) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro hqpl hqσ
        simp only [A_new, List.mem_append, List.mem_map] at hq
        rcases hq with hq_a | ⟨r, _, rfl⟩
        · obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hq_a
          exact (hno_pl_kp C hC q hpC).1 hqpl
        · exact hne (by simpa [AbsProj.symId] using hqσ.symm)
      dsimp only [Ω', State.pushAbs]
      rw [hmid_abs, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hpb_Anew, Nat.add_zero]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hpl_Anew, Nat.add_zero]
      exact hproj.keyPresHasMoreProjLoans B hB₀ ℓ σ' τ' hkp
    · exfalso; simp only [List.mem_append, List.mem_map] at hkp
      rcases hkp with hkp_a | ⟨r, _, hkp_r⟩
      · obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hkp_a; exact (hno_pl_kp C hC (.keyPres ℓ σ' τ') hpC).2 rfl
      · cases hkp_r
  · intro B hB σ' τ' R hpb hm
    simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB₀ | rfl
    · rcases hvalSymBs_sub σ' hm with rfl | hm₀
      · exact absurd (.inr ⟨B, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨.projBorrows σ' τ' R, hpb, by simp [AbsProj.containsSym]⟩⟩) hfreshSym
      · exact hproj.noProjBorrowsInValSymBs B hB₀ σ' τ' R hpb hm₀
    · simp only [List.mem_append, List.mem_map] at hpb
      rcases hpb with hpb_a | ⟨r, _, hpb_r⟩
      · obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hpb_a
        have hcon_v := (hsym_p.2.2.2.1 C hC σ' τ' R hpC).1
        have hne_σ : σ' ≠ σ := fun he => by subst he; rw [hv_fresh_σ] at hcon_v; cases hcon_v
        rw [mem_stateValSymBs_iff] at hm
        rcases hm with ⟨id, w, hg, hcw⟩ | ⟨D, hD, w, hw, hcw⟩
        · rcases hmid_env id w hg with ⟨rfl, rfl⟩ | ⟨hne_id, hg₀⟩
          · have hc_r := valContainsSym_false_of_update_lookup hvl_r hup_r ((huniqSym σ').1 id v_r hget_r) hcon_v
              (by cases hc : Val.containsSym σ' (.symB σ τ)
                  · rfl
                  · simp [Val.containsSym] at hc; exact absurd hc hne_σ)
            rw [valContainsSym_of_valContainsSymB hcw] at hc_r; cases hc_r
          · have hcon_r : v_r.containsSym σ' = Bool.true :=
              Val.containsSym_iff_countSym_pos.mpr
                (by have := valCountSym_le_of_lookup σ' hvl_r; have := Val.containsSym_iff_countSym_pos.mp hcon_v; omega)
            have hne_s := (huniqSym σ').2.1 id_r id v_r w hne_id.symm hget_r hg₀ hcon_r
            rw [valContainsSym_of_valContainsSymB hcw] at hne_s; cases hne_s
        · simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hD
          rcases hD with hD₀ | rfl
          · have hcon_r : v_r.containsSym σ' = Bool.true :=
              Val.containsSym_iff_countSym_pos.mpr
                (by have := valCountSym_le_of_lookup σ' hvl_r; have := Val.containsSym_iff_countSym_pos.mp hcon_v; omega)
            apply (huniqSym σ').2.2.2
            refine ⟨⟨id_r, v_r, hget_r, hcon_r⟩, ?_⟩
            have hpos_w : 1 ≤ w.countSym σ' := Val.containsSym_iff_countSym_pos.mp (valContainsSym_of_valContainsSymB hcw)
            have hsum_D : 1 ≤ D.countSym σ' := by
              have h1 := hsum_le (Val.countSym σ') hw; dsimp only [RegionAbs.countSym] at h1 ⊢; omega
            have hsum_all := hsum_le (RegionAbs.countSym σ') hD₀
            dsimp only [State.absCountSym]; omega
          · obtain ⟨D₀, hD₀, hwD⟩ := List.mem_flatMap.mp hw
            have hdisj := (toAbs_projBorrows_nodup_and_disj hto (fun s => by
              have := valCountSym_le_of_lookup s hvl_r; have := (huniqSym s).1 id_r v_r hget_r; omega)).2 C hC σ' τ' R hpC
            by_cases hDC : D₀ = C
            · subst hDC; rw [hdisj.1 w hwD] at hcw; cases hcw
            · rw [hdisj.2 D₀ hD₀ hDC w hwD] at hcw; cases hcw
      · cases hpb_r
  · intro B hB σ' hst τ_s τ' R hpl
    simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB₀ | rfl
    · have hne : σ' ≠ σ := fun he => by
        subst he
        exact hfreshSym (.inr ⟨B, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨.projLoans σ' τ' R, hpl, by simp [AbsProj.containsSym]⟩⟩)
      exact hproj.projLoansEqUpToRegions B hB₀ σ' hst (hsbType_ne σ' hne hst τ_s) τ' R hpl
    · simp only [List.mem_append, List.mem_map] at hpl
      rcases hpl with hpl_a | ⟨r, _, hpl_r⟩
      · obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hpl_a; exact False.elim ((hno_pl_kp C hC (.projLoans σ' τ' R) hpC).1 rfl)
      · cases hpl_r; have := hsbType_self hst τ_s; subst this; exact .refl _
  · intro B hB σ' hst τ_s τ' R hpl
    simp only [State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB₀ | rfl
    · have hne : σ' ≠ σ := fun he => by
        subst he
        exact hfreshSym (.inr ⟨B, hB₀, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨.projLoans σ' τ' R, hpl, by simp [AbsProj.containsSym]⟩⟩)
      exact hproj.projLoansRefRegionMatch B hB₀ σ' hst (hsbType_ne σ' hne hst τ_s) τ' R hpl
    · simp only [List.mem_append, List.mem_map] at hpl
      rcases hpl with hpl_a | ⟨r, _, hpl_r⟩
      · obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hpl_a; exact False.elim ((hno_pl_kp C hC (.projLoans σ' τ' R) hpC).1 rfl)
      · cases hpl_r; rw [hsbType_self hst τ_s]; exact tyRefRegionsMatch_refl [r] τ
  · intro σ' τ' hst
    by_cases he : σ' = σ
    · subst he; have := hsbType_self τ' hst; subst this; rw [tyNoRefInRef_eq]; exact hnoRefInRef
    · exact hproj.noRefInRef σ' τ' (hsbType_ne σ' he τ' hst)
  · intro σ'
    let g : RegionAbs → List RegionVar := fun C =>
      (C.projs.filter fun p => p.isProjLoans && (p.symId == σ')).flatMap AbsProj.regions
    have hA_g : g A_new = if σ == σ' then τ.distinctRegions else [] := by
      dsimp only [g, A_new]
      rw [List.filter_append, List.flatMap_append]
      have hnil_as : (As.flatMap RegionAbs.projs).filter (fun p => p.isProjLoans && (p.symId == σ')) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hp
        obtain ⟨σ₀, τ₀, R₀, rfl⟩ := hsym_p.2.2.2.2.1 C hC p hpC
        simp [AbsProj.isProjLoans]
      rw [hnil_as, List.flatMap_nil, List.nil_append]
      by_cases he : σ == σ'
      · simp only [he, ↓reduceIte]
        have he' : σ = σ' := beq_iff_eq.mp he
        subst he'
        have hfil_id : (τ.distinctRegions.map fun r => AbsProj.projLoans σ τ [r]).filter
            (fun p => p.isProjLoans && (p.symId == σ)) =
            τ.distinctRegions.map fun r => AbsProj.projLoans σ τ [r] :=
          List.filter_eq_self.mpr fun p hp => by
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
            simp [AbsProj.isProjLoans, AbsProj.symId]
        rw [hfil_id, List.flatMap_map]
        induction τ.distinctRegions with
        | nil => rfl
        | cons r rs ih =>
          dsimp only [AbsProj.regions] at ih
          simp only [List.flatMap_cons, AbsProj.regions]; rw [ih]; rfl
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        have hfil_nil : (τ.distinctRegions.map fun r => AbsProj.projLoans σ τ [r]).filter
            (fun p => p.isProjLoans && (p.symId == σ')) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
          simp [AbsProj.isProjLoans, AbsProj.symId, he]
        rw [hfil_nil]; rfl
    dsimp only [Ω', State.pushAbs]
    rw [hmid_abs, List.flatMap_append, List.flatMap_singleton]
    change (Ω.abs.flatMap g ++ g A_new).Nodup
    rw [hA_g]
    by_cases he : σ == σ'
    · simp only [he, ↓reduceIte]
      have he' : σ = σ' := beq_iff_eq.mp he
      subst he'
      have horig_nil : (Ω.abs.flatMap g) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro C hC
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        rw [List.mem_filter] at hp
        have hps := Bool.and_eq_true _ _ |>.mp hp.2
        exfalso
        exact hfreshSym (.inr ⟨C, hC, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨p, hp.1, by
            cases p <;> simp_all [AbsProj.isProjLoans, AbsProj.symId, AbsProj.containsSym]⟩⟩)
      rw [horig_nil, List.nil_append]
      exact Ty.distinctRegions_nodup τ
    · simp only [he, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact hproj.projLoanRegionsNodup σ'

theorem StateProjWF.preserves_substSymB {Ω : State} {σ_new σ_old : SymId}
    (hproj : StateProjWF Ω) (hfresh : Ω.FreshSym σ_new) :
    StateProjWF (Ω.substSymB σ_new σ_old) := by
  let subS : SymId → SymId := fun s => if s == σ_old then σ_new else s
  have hinj : ∀ s₁ s₂, s₁ ≠ σ_new → s₂ ≠ σ_new → subS s₁ = subS s₂ → s₁ = s₂ := by
    intro s₁ s₂ h1 h2 heq
    dsimp only [subS] at heq
    by_cases hs1 : s₁ = σ_old <;> by_cases hs2 : s₂ = σ_old
    · exact hs1.trans hs2.symm
    · simp [hs1, hs2] at heq; exact absurd heq.symm h2
    · simp [hs1, hs2] at heq; exact absurd heq h1
    · simp [hs1, hs2] at heq; exact heq
  have hmem_sym_abs : ∀ {A : RegionAbs}, A ∈ Ω.abs → ∀ p ∈ A.projs, ∀ s, p.symId? = some s → s ≠ σ_new := by
    intro A hA p hp s hs heq
    subst heq
    exact hfresh (.inr ⟨A, hA, by
      simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨p, hp, by simp [AbsProj.containsSym_iff_symId?, hs]⟩⟩)
  let subSlot : SlotKey × DataTy → SlotKey × DataTy := fun (k, d) =>
    (match k with
     | .loan ℓ => .loan ℓ
     | .symProj s R => .symProj (subS s) R
     | .pending ℓ R => .pending ℓ R
     | .childOut c i => .childOut c i, d)
  have hpl_subst : ∀ ps : List AbsProj,
      (ps.map (AbsProj.substSymB σ_new σ_old)).filterMap AbsProj.projLoansSlotData? =
        (ps.filterMap AbsProj.projLoansSlotData?).map subSlot := by
    intro ps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.filterMap_cons]
      cases p with
      | projLoans s τ R =>
        simp only [AbsProj.substSymB, AbsProj.projLoansSlotData?]
        cases giveBackDataTy? R τ with
        | none => exact ih
        | some dty => simp [List.map_cons, subSlot, subS, ih]
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        simp [AbsProj.substSymB, AbsProj.projLoansSlotData?, ih]
  have hpb_subst : ∀ ps : List AbsProj,
      (ps.map (AbsProj.substSymB σ_new σ_old)).filterMap AbsProj.projBorrowsSlotData? =
        (ps.filterMap AbsProj.projBorrowsSlotData?).map subSlot := by
    intro ps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.filterMap_cons]
      cases p with
      | projBorrows s τ R =>
        simp only [AbsProj.substSymB, AbsProj.projBorrowsSlotData?]
        cases giveBackDataTy? R τ with
        | none => exact ih
        | some dty => simp [List.map_cons, subSlot, subS, ih]
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        simp [AbsProj.substSymB, AbsProj.projBorrowsSlotData?, ih]
  have hlm_subst : ∀ v : Val, (v.substSymB σ_new σ_old).activeLoansMutData = v.activeLoansMutData := by
    intro v; induction v <;> simp [Val.substSymB, Val.activeLoansMutData, *]
  have hbm_subst : ∀ v : Val, (v.substSymB σ_new σ_old).activeBorrowsMutData = v.activeBorrowsMutData := by
    intro v; induction v with
    | borrowMut _ _ ih => simp [Val.substSymB, Val.activeBorrowsMutData, Val.ty_substSymB]
    | _ => simp [Val.substSymB, Val.activeBorrowsMutData, *]
  have hnodup_map_on : ∀ {α β : Type} {f : α → β} {xs : List α},
      xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup := by
    intro α β f xs hnd hinj_f
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
      refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj_f a (.tail _ ha) b (.tail _ hb))⟩
      rintro ⟨y, hy, hxy⟩
      exact hnd.1 (hinj_f y (.tail _ hy) x (.head _) hxy ▸ hy)
  have hval_sb : ∀ v s, valContainsSymB s (v.substSymB σ_new σ_old) = Bool.true →
      ∃ s₀, s = subS s₀ ∧ valContainsSymB s₀ v = Bool.true := by
    intro v s hc
    induction v with
    | symB s₀ τ₀ =>
      simp only [Val.substSymB, valContainsSymB] at hc
      exact ⟨s₀, by dsimp [subS]; exact (beq_iff_eq.mp hc), by simp [valContainsSymB]⟩
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih hc
    | pair _ _ ih₀ ih₁ =>
      simp only [Val.substSymB, valContainsSymB, Bool.or_eq_true] at hc
      rcases hc with h0 | h1
      · obtain ⟨s₀, rfl, hs₀⟩ := ih₀ h0; exact ⟨s₀, rfl, by simp [valContainsSymB, hs₀]⟩
      · obtain ⟨s₀, rfl, hs₀⟩ := ih₁ h1; exact ⟨s₀, rfl, by simp [valContainsSymB, hs₀]⟩
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
      simp [Val.substSymB, valContainsSymB] at hc
  have hval_symB_ty : ∀ v s τ, valContainsSymBWithTy (v.substSymB σ_new σ_old) s τ = Bool.true →
      ∃ s₀, s = subS s₀ ∧ valContainsSymBWithTy v s₀ τ = Bool.true := by
    intro v s τ hc
    induction v with
    | symB s₀ τ₀ =>
      simp only [Val.substSymB, valContainsSymBWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨s₀, by dsimp [subS]; simp only [beq_iff_eq]; exact hc.1.symm, by simp [valContainsSymBWithTy, hc.2]⟩
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih hc
    | pair _ _ ih₀ ih₁ =>
      simp only [Val.substSymB, valContainsSymBWithTy, Bool.or_eq_true] at hc
      rcases hc with h0 | h1
      · obtain ⟨s₀, rfl, hs₀⟩ := ih₀ h0; exact ⟨s₀, rfl, by simp [valContainsSymBWithTy, hs₀]⟩
      · obtain ⟨s₀, rfl, hs₀⟩ := ih₁ h1; exact ⟨s₀, rfl, by simp [valContainsSymBWithTy, hs₀]⟩
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
      simp [Val.substSymB, valContainsSymBWithTy] at hc
  have hval_sym_of_sbTy : ∀ {v : Val} {s : SymId} {τ : Ty},
      valContainsSymBWithTy v s τ = Bool.true → v.containsSym s = Bool.true := by
    intro v s τ hc
    induction v <;> simp_all [valContainsSymBWithTy, Val.containsSym]
    exact hc.imp ‹_› ‹_›
  let invS : SymId → SymId := fun s => if s == σ_new then σ_old else s
  have hval_any_ty : ∀ v s τ, v.containsSym σ_new = Bool.false →
      valContainsAnySymWithTy (v.substSymB σ_new σ_old) s τ = Bool.true →
      valContainsAnySymWithTy v (invS s) τ = Bool.true := by
    intro v s τ hfr hc
    induction v with
    | sym s₀ τ₀ =>
      simp only [Val.substSymB, valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨rfl, rfl⟩
      have hne : s₀ ≠ σ_new := by
        intro he; subst he; simp [Val.containsSym] at hfr
      simp [invS, hne, valContainsAnySymWithTy]
    | symB s₀ τ₀ =>
      simp only [Val.substSymB, valContainsAnySymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨hs, rfl⟩
      have hne : s₀ ≠ σ_new := by
        intro he; subst he; simp [Val.containsSym] at hfr
      have hinv : invS s = s₀ := by
        rw [← hs]
        by_cases hso : s₀ = σ_old
        · subst hso; simp [invS]
        · simp [invS, hso, hne]
      simp [valContainsAnySymWithTy, hinv]
    | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
      exact ih hfr hc
    | pair v₀ v₁ ih₀ ih₁ =>
      simp only [Val.containsSym, Bool.or_eq_false_iff] at hfr
      simp only [Val.substSymB, valContainsAnySymWithTy, Bool.or_eq_true] at hc ⊢
      exact hc.imp (ih₀ hfr.1) (ih₁ hfr.2)
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
      simp [Val.substSymB, valContainsAnySymWithTy] at hc
  have hsbType_iff : ∀ s τ, StateSymBType (Ω.substSymB σ_new σ_old) s τ →
      StateSymBType Ω (invS s) τ := by
    intro s τ hc
    rcases hc with (⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩) | ⟨B, hB, ℓ, hkp⟩
    · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
      obtain ⟨v, hv, rfl⟩ := hg
      obtain ⟨s₀, rfl, hs₀⟩ := hval_symB_ty v s τ hcw
      have hne : s₀ ≠ σ_new := fun he => by
        subst he; exact hfresh (.inl ⟨id, v, hv, hval_sym_of_sbTy hs₀⟩)
      have hinv : invS (subS s₀) = s₀ := by
        by_cases hso : s₀ = σ_old <;> simp [invS, subS, hso, hne]
      rw [hinv]
      exact .inl (.inl ⟨id, v, hv, hs₀⟩)
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      obtain ⟨s₀, rfl, hs₀⟩ := hval_symB_ty v s τ hcw
      have hne : s₀ ≠ σ_new := fun he => by
        subst he
        exact hfresh (.inr ⟨A, hA, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inl ⟨v, hv, hval_sym_of_sbTy hs₀⟩⟩)
      have hinv : invS (subS s₀) = s₀ := by
        by_cases hso : s₀ = σ_old <;> simp [invS, subS, hso, hne]
      rw [hinv]
      exact .inl (.inr ⟨A, hA, v, hv, hs₀⟩)
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hkp
      cases p with
      | keyPres ℓ₀ s₀ τ₀ =>
        simp only [AbsProj.substSymB, AbsProj.keyPres.injEq] at hpeq
        rcases hpeq with ⟨rfl, hs, rfl⟩
        have hne : s₀ ≠ σ_new := hmem_sym_abs hA (.keyPres ℓ₀ s₀ τ₀) hp s₀ rfl
        have hinv : invS s = s₀ := by
          rw [← hs]
          by_cases hso : s₀ = σ_old <;> simp [invS, hso, hne]
        rw [hinv]
        exact .inr ⟨A, hA, ℓ₀, hp⟩
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
  have hvalSymBs_inv : ∀ s, s ∈ stateValSymBs (Ω.substSymB σ_new σ_old) →
      invS s ∈ stateValSymBs Ω := by
    intro s hm
    rw [mem_stateValSymBs_iff] at hm
    rcases hm with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
    · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
      obtain ⟨v, hv, rfl⟩ := hg
      obtain ⟨s₀, rfl, hs₀⟩ := hval_sb v s hcw
      have hne : s₀ ≠ σ_new := fun he => by
        subst he; exact hfresh (.inl ⟨id, v, hv, valContainsSym_of_valContainsSymB hs₀⟩)
      have hinv : invS (subS s₀) = s₀ := by
        by_cases hso : s₀ = σ_old <;> simp [invS, subS, hso, hne]
      rw [hinv]
      exact mem_stateValSymBs_iff.mpr (.inl ⟨id, v, hv, hs₀⟩)
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      obtain ⟨s₀, rfl, hs₀⟩ := hval_sb v s hcw
      have hne : s₀ ≠ σ_new := fun he => by
        subst he
        exact hfresh (.inr ⟨A, hA, by
          simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inl ⟨v, hv, valContainsSym_of_valContainsSymB hs₀⟩⟩)
      have hinv : invS (subS s₀) = s₀ := by
        by_cases hso : s₀ = σ_old <;> simp [invS, subS, hso, hne]
      rw [hinv]
      exact mem_stateValSymBs_iff.mpr (.inr ⟨A, hA, v, hv, hs₀⟩)
  have hkp_inv : ∀ {A : RegionAbs}, A ∈ Ω.abs → ∀ {ℓ s τ},
      AbsProj.keyPres ℓ s τ ∈ (A.substSymB σ_new σ_old).projs →
      AbsProj.keyPres ℓ (invS s) τ ∈ A.projs := by
    intro A hA ℓ s τ hkp
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hkp
    cases p with
    | keyPres ℓ₀ s₀ τ₀ =>
      simp only [AbsProj.substSymB, AbsProj.keyPres.injEq] at hpeq
      rcases hpeq with ⟨rfl, hs, rfl⟩
      have hne : s₀ ≠ σ_new := hmem_sym_abs hA _ hp s₀ rfl
      have hinv : invS s = s₀ := by
        rw [← hs]
        by_cases hso : s₀ = σ_old <;> simp [invS, hso, hne]
      rwa [hinv]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    have hin_eq : (A.substSymB σ_new σ_old).inSlotData = A.inSlotData.map subSlot := by
      simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
        RegionAbs.substSymB, List.map_append]
      congr 1
      · rw [List.flatMap_map, List.map_flatMap, List.map_map, List.map_flatMap]
        congr 1; funext v; rw [hlm_subst]; rfl
      · exact hpl_subst A.projs
    rw [hin_eq]
    refine hnodup_map_on (hproj.inSlotNodup A hA) ?_
    rintro ⟨k₁, d₁⟩ h₁ ⟨k₂, d₂⟩ h₂ heq
    simp only [subSlot, Prod.mk.injEq] at heq
    rcases heq with ⟨hk, rfl⟩
    cases k₁ with
    | loan ℓ₁ =>
      cases k₂ with
      | loan ℓ₂ => cases hk; rfl
      | symProj _ _ | pending _ _ | childOut _ _ => cases hk
    | pending ℓ₁ R₁ =>
      cases k₂ with
      | pending ℓ₂ R₂ => cases hk; rfl
      | loan _ | symProj _ _ | childOut _ _ => cases hk
    | childOut c₁ i₁ =>
      cases k₂ with
      | childOut c₂ i₂ => cases hk; rfl
      | loan _ | symProj _ _ | pending _ _ => cases hk
    | symProj s₁ R₁ =>
      cases k₂ with
      | loan _ | pending _ _ | childOut _ _ => cases hk
      | symProj s₂ R₂ =>
        simp only [SlotKey.symProj.injEq] at hk
        rcases hk with ⟨hs, rfl⟩
        have hne1 : s₁ ≠ σ_new := by
          simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
            List.mem_append, List.mem_map] at h₁
          rcases h₁ with ⟨_, _, hcon⟩ | hpl
          · cases hcon
          · obtain ⟨p, hp, hfp⟩ := List.mem_filterMap.mp hpl
            cases p with
            | projLoans s₀ τ₀ R₀ =>
              simp only [AbsProj.projLoansSlotData?] at hfp
              cases hgb : giveBackDataTy? R₀ τ₀ with
              | none => rw [hgb] at hfp; cases hfp
              | some _ => rw [hgb] at hfp; cases hfp; exact hmem_sym_abs hA _ hp _ rfl
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hfp
        have hne2 : s₂ ≠ σ_new := by
          simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData,
            List.mem_append, List.mem_map] at h₂
          rcases h₂ with ⟨_, _, hcon⟩ | hpl
          · cases hcon
          · obtain ⟨p, hp, hfp⟩ := List.mem_filterMap.mp hpl
            cases p with
            | projLoans s₀ τ₀ R₀ =>
              simp only [AbsProj.projLoansSlotData?] at hfp
              cases hgb : giveBackDataTy? R₀ τ₀ with
              | none => rw [hgb] at hfp; cases hfp
              | some _ => rw [hgb] at hfp; cases hfp; exact hmem_sym_abs hA _ hp _ rfl
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hfp
        cases hinj s₁ s₂ hne1 hne2 hs; rfl
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    have hout_eq : (A.substSymB σ_new σ_old).outSlotData = A.outSlotData.map subSlot := by
      simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
        RegionAbs.substSymB, List.map_append]
      congr 1
      · rw [List.flatMap_map, List.map_flatMap, List.map_map, List.map_flatMap]
        congr 1; funext v; rw [hbm_subst]; rfl
      · exact hpb_subst A.projs
    rw [hout_eq]
    refine hnodup_map_on (hproj.outSlotNodup A hA) ?_
    rintro ⟨k₁, d₁⟩ h₁ ⟨k₂, d₂⟩ h₂ heq
    simp only [subSlot, Prod.mk.injEq] at heq
    rcases heq with ⟨hk, rfl⟩
    cases k₁ with
    | loan ℓ₁ =>
      cases k₂ with
      | loan ℓ₂ => cases hk; rfl
      | symProj _ _ | pending _ _ | childOut _ _ => cases hk
    | pending ℓ₁ R₁ =>
      cases k₂ with
      | pending ℓ₂ R₂ => cases hk; rfl
      | loan _ | symProj _ _ | childOut _ _ => cases hk
    | childOut c₁ i₁ =>
      cases k₂ with
      | childOut c₂ i₂ => cases hk; rfl
      | loan _ | symProj _ _ | pending _ _ => cases hk
    | symProj s₁ R₁ =>
      cases k₂ with
      | loan _ | pending _ _ | childOut _ _ => cases hk
      | symProj s₂ R₂ =>
        simp only [SlotKey.symProj.injEq] at hk
        rcases hk with ⟨hs, rfl⟩
        have hne1 : s₁ ≠ σ_new := by
          simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
            List.mem_append, List.mem_map] at h₁
          rcases h₁ with ⟨_, _, hcon⟩ | hpb
          · cases hcon
          · obtain ⟨p, hp, hfp⟩ := List.mem_filterMap.mp hpb
            cases p with
            | projBorrows s₀ τ₀ R₀ =>
              simp only [AbsProj.projBorrowsSlotData?] at hfp
              cases hgb : giveBackDataTy? R₀ τ₀ with
              | none => rw [hgb] at hfp; cases hfp
              | some _ => rw [hgb] at hfp; cases hfp; exact hmem_sym_abs hA _ hp _ rfl
            | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hfp
        have hne2 : s₂ ≠ σ_new := by
          simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData,
            List.mem_append, List.mem_map] at h₂
          rcases h₂ with ⟨_, _, hcon⟩ | hpb
          · cases hcon
          · obtain ⟨p, hp, hfp⟩ := List.mem_filterMap.mp hpb
            cases p with
            | projBorrows s₀ τ₀ R₀ =>
              simp only [AbsProj.projBorrowsSlotData?] at hfp
              cases hgb : giveBackDataTy? R₀ τ₀ with
              | none => rw [hgb] at hfp; cases hfp
              | some _ => rw [hgb] at hfp; cases hfp; exact hmem_sym_abs hA _ hp _ rfl
            | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hfp
        cases hinj s₁ s₂ hne1 hne2 hs; rfl
  · intro B hB ℓ s τ hkp hm
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    exact hproj.noKeyPresInValSymBs A hA ℓ (invS s) τ (hkp_inv hA hkp) (hvalSymBs_inv s hm)
  · intro B hB ℓ s τ hkp ⟨τ', hca⟩
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    have hkp₀ := hkp_inv hA hkp
    rcases hca with ⟨id, w, hg, hcw⟩ | ⟨B', hB', w, hw, hcw⟩
    · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
      obtain ⟨v, hv, rfl⟩ := hg
      have hfr : v.containsSym σ_new = Bool.false := by
        cases hc : v.containsSym σ_new
        · rfl
        · exfalso; exact hfresh (.inl ⟨id, v, hv, hc⟩)
      exact hproj.noKeyPresInValSyms A hA ℓ (invS s) τ hkp₀ ⟨τ', .inl ⟨id, v, hv, hval_any_ty v s τ' hfr hcw⟩⟩
    · obtain ⟨A', hA', rfl⟩ := List.mem_map.mp hB'
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      have hfr : v.containsSym σ_new = Bool.false := by
        cases hc : v.containsSym σ_new
        · rfl
        · exfalso; exact hfresh (.inr ⟨A', hA', by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨v, hv, hc⟩⟩)
      exact hproj.noKeyPresInValSyms A hA ℓ (invS s) τ hkp₀ ⟨τ', .inr ⟨A', hA', v, hv, hval_any_ty v s τ' hfr hcw⟩⟩
  · intro B₁ hB₁ ℓ₁ s τ₁ hkp₁ B₂ hB₂ ℓ₂ τ₂ hkp₂
    obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := List.mem_map.mp hB₂
    exact hproj.keyPresUnique A₁ hA₁ ℓ₁ (invS s) τ₁ (hkp_inv hA₁ hkp₁) A₂ hA₂ ℓ₂ τ₂ (hkp_inv hA₂ hkp₂)
  · intro B₁ hB₁ ℓ₁ s τ₁ hkp₁ B₂ hB₂ ℓ₂ τ₂ hkp₂
    obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hB₁
    obtain ⟨A₂, hA₂, rfl⟩ := List.mem_map.mp hB₂
    exact hproj.keyPresUniqueAbs A₁ hA₁ ℓ₁ (invS s) τ₁ (hkp_inv hA₁ hkp₁) A₂ hA₂ ℓ₂ τ₂ (hkp_inv hA₂ hkp₂)
  · intro B hB ℓ s τ hkp ℓ' τ' hkp'
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    exact hproj.keyPresUniqueLoan A hA ℓ (invS s) τ (hkp_inv hA hkp) ℓ' τ' (hkp_inv hA hkp')
  · intro B hB ℓ s τ hkp
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    have hkp₀ := hkp_inv hA hkp
    have hs_ne_old : σ_old ≠ σ_new → s ≠ σ_old := by
      intro hne_no
      obtain ⟨p₀, _, hpeq⟩ := List.mem_map.mp hkp
      cases p₀ with
      | keyPres _ s₀ _ =>
        simp only [AbsProj.substSymB, AbsProj.keyPres.injEq] at hpeq
        rcases hpeq with ⟨_, hs, _⟩
        rw [← hs]
        by_cases hso : s₀ = σ_old <;> simp [hso, hne_no.symm]
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
    have hsub_sym_eq : ∀ {s₀ : SymId}, s₀ ≠ σ_new →
        ((if s₀ == σ_old then σ_new else s₀) == s) = (s₀ == invS s) := by
      intro s₀ hnq
      by_cases hso : s₀ = σ_old
      · subst hso
        by_cases hs : s = σ_new
        · subst hs; simp [invS]
        · have hne_s : s₀ ≠ s := fun he => hs_ne_old (fun he2 => hs (he.symm.trans he2)) he.symm
          simp [invS, hs, beq_eq_false_iff_ne.mpr hne_s, beq_eq_false_iff_ne.mpr (Ne.symm hs)]
      · by_cases hs : s = σ_new
        · subst hs; simp [invS, beq_eq_false_iff_ne.mpr hnq, beq_eq_false_iff_ne.mpr hso]
        · simp [invS, hs, hso]
    have hcnt_pb : ∀ C ∈ Ω.abs,
        (C.substSymB σ_new σ_old).projs.countP (fun q => q.isProjBorrows && (q.symId == s)) =
          C.projs.countP (fun q => q.isProjBorrows && (q.symId == invS s)) := by
      intro C hC
      rw [RegionAbs.substSymB, List.countP_map]
      have haux : ∀ ps : List AbsProj, (∀ q ∈ ps, ∀ s', q.symId? = some s' → s' ≠ σ_new) →
          ps.countP ((fun q => q.isProjBorrows && (q.symId == s)) ∘ AbsProj.substSymB σ_new σ_old) =
            ps.countP (fun q => q.isProjBorrows && (q.symId == invS s)) := by
        intro ps hps; induction ps with
        | nil => rfl
        | cons q qs ih =>
          rw [List.countP_cons, List.countP_cons]
          have hq : ((AbsProj.substSymB σ_new σ_old q).isProjBorrows &&
              ((AbsProj.substSymB σ_new σ_old q).symId == s)) =
              (q.isProjBorrows && (q.symId == invS s)) := by
            cases q with
            | projBorrows s₀ _ _ =>
              have hnq := hps (.projBorrows s₀ _ _) (.head _) s₀ rfl
              simp only [AbsProj.substSymB, AbsProj.isProjBorrows, AbsProj.symId, Bool.true_and]
              exact hsub_sym_eq hnq
            | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => rfl
          simp only [Function.comp_def] at ih ⊢
          simp only [hq, ih (fun r hr => hps r (.tail _ hr))]
      exact haux C.projs (hmem_sym_abs hC)
    have hcnt_pl : ∀ C ∈ Ω.abs,
        (C.substSymB σ_new σ_old).projs.countP (fun q => q.isProjLoans && (q.symId == s)) =
          C.projs.countP (fun q => q.isProjLoans && (q.symId == invS s)) := by
      intro C hC
      rw [RegionAbs.substSymB, List.countP_map]
      have haux : ∀ ps : List AbsProj, (∀ q ∈ ps, ∀ s', q.symId? = some s' → s' ≠ σ_new) →
          ps.countP ((fun q => q.isProjLoans && (q.symId == s)) ∘ AbsProj.substSymB σ_new σ_old) =
            ps.countP (fun q => q.isProjLoans && (q.symId == invS s)) := by
        intro ps hps; induction ps with
        | nil => rfl
        | cons q qs ih =>
          rw [List.countP_cons, List.countP_cons]
          have hq : ((AbsProj.substSymB σ_new σ_old q).isProjLoans &&
              ((AbsProj.substSymB σ_new σ_old q).symId == s)) =
              (q.isProjLoans && (q.symId == invS s)) := by
            cases q with
            | projLoans s₀ _ _ =>
              have hnq := hps (.projLoans s₀ _ _) (.head _) s₀ rfl
              simp only [AbsProj.substSymB, AbsProj.isProjLoans, AbsProj.symId, Bool.true_and]
              exact hsub_sym_eq hnq
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => rfl
          simp only [Function.comp_def] at ih ⊢
          simp only [hq, ih (fun r hr => hps r (.tail _ hr))]
      exact haux C.projs (hmem_sym_abs hC)
    have h1 : ((Ω.substSymB σ_new σ_old).abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == s)).sum =
        (Ω.abs.map fun C => C.projs.countP fun q => q.isProjBorrows && (q.symId == invS s)).sum := by
      dsimp only [State.substSymB]; rw [List.map_map]
      congr 1; exact List.map_congr_left hcnt_pb
    have h2 : ((Ω.substSymB σ_new σ_old).abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == s)).sum =
        (Ω.abs.map fun C => C.projs.countP fun q => q.isProjLoans && (q.symId == invS s)).sum := by
      dsimp only [State.substSymB]; rw [List.map_map]
      congr 1; exact List.map_congr_left hcnt_pl
    rw [h1, h2]
    exact hproj.keyPresHasMoreProjLoans A hA ℓ (invS s) τ hkp₀
  · intro B hB s τ R hpb hm
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hpb
    cases p with
    | projBorrows s₀ τ₀ R₀ =>
      simp only [AbsProj.substSymB, AbsProj.projBorrows.injEq] at hpeq
      rcases hpeq with ⟨hs, hτ, hR⟩
      have hne : s₀ ≠ σ_new := hmem_sym_abs hA _ hp s₀ rfl
      have hinv : invS s = s₀ := by
        rw [← hs]; by_cases hso : s₀ = σ_old <;> simp [invS, hso, hne]
      exact hproj.noProjBorrowsInValSymBs A hA s₀ τ R (hτ ▸ hR ▸ hp) (hinv ▸ hvalSymBs_inv s hm)
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hpeq
  · intro B hB s τ hst τ' R hpl
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hpl
    cases p with
    | projLoans s₀ τ₀ R₀ =>
      simp only [AbsProj.substSymB, AbsProj.projLoans.injEq] at hpeq
      rcases hpeq with ⟨hs, hτ, hR⟩
      have hne : s₀ ≠ σ_new := hmem_sym_abs hA _ hp s₀ rfl
      have hinv : invS s = s₀ := by
        rw [← hs]; by_cases hso : s₀ = σ_old <;> simp [invS, hso, hne]
      exact hproj.projLoansEqUpToRegions A hA s₀ τ (hinv ▸ hsbType_iff s τ hst) τ' R (hτ ▸ hR ▸ hp)
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hpeq
  · intro B hB s τ hst τ' R hpl
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hpl
    cases p with
    | projLoans s₀ τ₀ R₀ =>
      simp only [AbsProj.substSymB, AbsProj.projLoans.injEq] at hpeq
      rcases hpeq with ⟨hs, hτ, hR⟩
      have hne : s₀ ≠ σ_new := hmem_sym_abs hA _ hp s₀ rfl
      have hinv : invS s = s₀ := by
        rw [← hs]; by_cases hso : s₀ = σ_old <;> simp [invS, hso, hne]
      exact hproj.projLoansRefRegionMatch A hA s₀ τ (hinv ▸ hsbType_iff s τ hst) τ' R (hτ ▸ hR ▸ hp)
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hpeq
  · intro s τ hst; exact hproj.noRefInRef (invS s) τ (hsbType_iff s τ hst)
  · intro s
    by_cases hs_old : σ_old ≠ σ_new ∧ s = σ_old
    · obtain ⟨hne_no, rfl⟩ := hs_old
      have hnil : ((Ω.substSymB σ_new s).abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro B hB
        obtain ⟨A, _, rfl⟩ := List.mem_map.mp hB
        rw [List.flatMap_eq_nil_iff]
        intro p hp
        rw [List.mem_filter] at hp
        obtain ⟨p₀, _, rfl⟩ := List.mem_map.mp hp.1
        exfalso
        have hp_and := Bool.and_eq_true _ _ |>.mp hp.2
        have hsym_eq := beq_iff_eq.mp hp_and.2
        cases p₀ with
        | projLoans s₀ _ _ | projBorrows s₀ _ _ | keyPres _ s₀ _ =>
          simp only [AbsProj.substSymB, AbsProj.symId] at hsym_eq
          by_cases hso : s₀ = s <;> simp [hso, hne_no.symm] at hsym_eq
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp [AbsProj.substSymB, AbsProj.isProjLoans] at hp_and
      rw [hnil]; exact List.nodup_nil
    · have hs_ne_old : σ_old ≠ σ_new → s ≠ σ_old := fun h1 h2 => hs_old ⟨h1, h2⟩
      have heq : ((Ω.substSymB σ_new σ_old).abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions) =
          (Ω.abs.flatMap fun A =>
          (A.projs.filter fun p => p.isProjLoans && (p.symId == invS s)).flatMap AbsProj.regions) := by
        dsimp only [State.substSymB]
        rw [List.flatMap_map]
        have hcongr : ∀ {α β : Type} {xs : List α} {f g : α → List β},
            (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g := by
          intro α β xs f g hfg
          induction xs with
          | nil => rfl
          | cons x xs ih => simp [List.flatMap_cons, hfg x (.head _), ih (fun y hy => hfg y (.tail _ hy))]
        refine hcongr fun A hA => ?_
        dsimp only [Function.comp_def, RegionAbs.substSymB]
        have haux : ∀ ps : List AbsProj, (∀ p ∈ ps, ∀ s', p.symId? = some s' → s' ≠ σ_new) →
            ((ps.map (AbsProj.substSymB σ_new σ_old)).filter fun p => p.isProjLoans && (p.symId == s)).flatMap AbsProj.regions =
            (ps.filter fun p => p.isProjLoans && (p.symId == invS s)).flatMap AbsProj.regions := by
          intro ps hps; induction ps with
          | nil => rfl
          | cons p ps ih =>
            rw [List.map_cons, List.filter_cons, List.filter_cons]
            have hp_f : ((AbsProj.substSymB σ_new σ_old p).isProjLoans &&
                ((AbsProj.substSymB σ_new σ_old p).symId == s)) =
                (p.isProjLoans && (p.symId == invS s)) := by
              cases p with
              | projLoans s₀ _ _ =>
                have hnp := hps (.projLoans s₀ _ _) (.head _) s₀ rfl
                simp only [AbsProj.substSymB, AbsProj.isProjLoans, AbsProj.symId, Bool.true_and]
                by_cases hso : s₀ = σ_old
                · subst hso
                  by_cases hs : s = σ_new
                  · subst hs; simp [invS]
                  · have hne_s : s₀ ≠ s := fun he => hs_ne_old (fun he2 => hs (he.symm.trans he2)) he.symm
                    simp [invS, hs, beq_eq_false_iff_ne.mpr hne_s, beq_eq_false_iff_ne.mpr (Ne.symm hs)]
                · by_cases hs : s = σ_new
                  · subst hs; simp [invS, beq_eq_false_iff_ne.mpr hnp, beq_eq_false_iff_ne.mpr hso]
                  · simp [invS, hs, hso]
              | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => rfl
            have hp_r : (AbsProj.substSymB σ_new σ_old p).regions = p.regions := by
              cases p <;> rfl
            rw [hp_f]
            cases p.isProjLoans && (p.symId == invS s)
            · simp [ih (fun q hq => hps q (.tail _ hq))]
            · simp [List.flatMap_cons, hp_r, ih (fun q hq => hps q (.tail _ hq))]
        exact haux A.projs (hmem_sym_abs hA)
      rw [heq]; exact hproj.projLoanRegionsNodup (invS s)

theorem ReorgWF.preserves_substSymB {Eff : LeanDev.ITree.Effect} {Ω_l : State}
    {σ_new σ_old : SymId} {ρ : SemEnv Eff} (hwf : ReorgWF Ω_l ρ)
    (hbound : Ω_l.containsSym σ_old = Bool.true) (hfresh : Ω_l.FreshSym σ_new)
    (hvals : Ω_l.hasValsSym σ_old = Bool.true)
    {dv : DataVal} (hdv : ρ.getVar (.sym σ_old) = some dv) :
    ReorgWF (Ω_l.substSymB σ_new σ_old) (ρ.setVar (.sym σ_new) dv) := by
  have hrel : StateRelITree (E := Eff) Ω_l (Ω_l.substSymB σ_new σ_old)
      (fun _ => LeanDev.ITree.ITree.ret ())
      (fun ρ => match ρ.getVar (.sym σ_old) with
        | some _ => LeanDev.ITree.ITree.ret ()
        | none => LeanDev.ITree.ITree.ret ()) :=
    .substSymB hbound hfresh hvals
  refine
    { wf := ⟨hrel.preserves_allUniqueAbs hwf.wf.allUniqueAbs,
             hrel.preserves_noMixedLoans hwf.wf.noMixedLoans,
             hrel.preserves_uniqueSym hwf.wf.uniqueSym,
             hrel.preserves_uniqueLoanMut hwf.wf.uniqueLoanMut,
             hrel.preserves_uniqueBorrowMut hwf.wf.uniqueBorrowMut,
             hrel.preserves_noStackedLoanShr hwf.wf.noStackedLoanShr,
             hrel.preserves_envIsEnvVal hwf.wf.envIsEnvVal,
             hrel.preserves_sharedLoansTyped hwf.wf.allUniqueAbs hwf.wf.sharedLoansTyped⟩
      uniqueLoanShr := hrel.preserves_uniqueLoanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr
      loanShrClean := hrel.preserves_loanShrClean hwf.wf.allUniqueAbs hwf.loanShrClean
      envBorrowsHaveLoan := hrel.preserves_envBorrowsHaveLoan hwf.envBorrowsHaveLoan
      sharedLoansBorrowsHaveLoan := hrel.preserves_sharedLoansBorrowsHaveLoan
        hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
      symWT := ?_
      noNestedRef := ?_
      projWF := hwf.projWF.preserves_substSymB hfresh
      noPendingProjs := fun A hA p hp => by
        obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
        obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
        have hnp := hwf.noPendingProjs A₀ hA₀ p₀ hp₀
        cases p₀ <;> exact hnp
      noWaitsOn := fun A hA => by
        obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
        exact hwf.noWaitsOn A₀ hA₀ }
  · intro s τ hc
    have hsub : ∀ v : Val, v.containsSym σ_new = Bool.false →
        valContainsSymWithTy (v.substSymB σ_new σ_old) s τ = Bool.true →
        valContainsSymWithTy v (if s == σ_new then σ_old else s) τ = Bool.true := by
      intro v hfr hcv
      induction v with
      | sym s₀ τ₀ =>
        simp only [Val.substSymB, valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
        rcases hcv with ⟨rfl, rfl⟩
        have hne : s₀ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hfr
        simp [hne, valContainsSymWithTy]
      | symB s₀ τ₀ =>
        simp only [Val.substSymB, valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
        rcases hcv with ⟨hs, rfl⟩
        have hne : s₀ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hfr
        have hinv : (if (s == σ_new) = Bool.true then σ_old else s) = s₀ := by
          rw [← hs]; by_cases hso : s₀ = σ_old <;> simp [hso, hne]
        simp only [valContainsSymWithTy, hinv]; simp
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih hfr hcv
      | pair v₀ v₁ ih₀ ih₁ =>
        simp only [Val.containsSym, Bool.or_eq_false_iff] at hfr
        simp only [Val.substSymB, valContainsSymWithTy, Bool.or_eq_true] at hcv ⊢
        exact hcv.imp (ih₀ hfr.1) (ih₁ hfr.2)
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        simp [Val.substSymB, valContainsSymWithTy] at hcv
    have hc_orig : stateContainsSymWithTy Ω_l (if s == σ_new then σ_old else s) τ := by
      rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
      · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
        obtain ⟨v, hv, rfl⟩ := hg
        have hfr : v.containsSym σ_new = Bool.false := by
          cases hcon : v.containsSym σ_new
          · rfl
          · exfalso; exact hfresh (.inl ⟨id, v, hv, hcon⟩)
        exact .inl ⟨id, v, hv, hsub v hfr hcw⟩
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        have hfr : v.containsSym σ_new = Bool.false := by
          cases hcon : v.containsSym σ_new
          · rfl
          · exfalso; exact hfresh (.inr ⟨A, hA, by
              simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inl ⟨v, hv, hcon⟩⟩)
        exact .inr ⟨A, hA, v, hv, hsub v hfr hcw⟩
    obtain ⟨hv, hget_orig, hty⟩ := hwf.symWT (if s == σ_new then σ_old else s) τ hc_orig
    by_cases hs : s = σ_new
    · subst hs; simp only [beq_self_eq_true, ↓reduceIte] at hget_orig
      rw [hdv] at hget_orig; cases hget_orig
      exact ⟨dv, by simp [SemEnv.getVar, SemEnv.setVar], hty⟩
    · simp only [hs, beq_iff_eq, ↓reduceIte] at hget_orig
      exact ⟨hv, by simpa [SemEnv.getVar, SemEnv.setVar, VarKey.sym.injEq, hs] using hget_orig, hty⟩
  · refine ⟨fun _ _ _ => rfl, fun B hB w hw => ?_⟩
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    have hnn := hwf.noNestedRef.2 A hA v hv
    have hbor : ∀ u : Val, absBorrowMutPayloadOK u = Bool.true →
        absBorrowMutPayloadOK (u.substSymB σ_new σ_old) = Bool.true := by
      intro u hu; induction u <;> simp_all [Val.substSymB, absBorrowMutPayloadOK]
    have hval : ∀ u : Val, absValNoNestedRef u = Bool.true →
        absValNoNestedRef (u.substSymB σ_new σ_old) = Bool.true := by
      intro u hu; induction u with
      | borrowMut _ v₀ _ => exact hbor v₀ hu
      | _ => simp_all [Val.substSymB, absValNoNestedRef]
    exact hval v hnn

private theorem hasOuterLoan_false_of_canMove {v : Val} (h : v.canMove = Bool.true) :
    v.hasOuterLoan = Bool.false := by
  induction v <;> simp_all [Val.canMove, Val.canTakeMutBor, Val.hasOuterLoan]

private theorem absValNoNestedRef_of_plain {v : Val} (hp : v.isPlainVal = Bool.true) :
    absValNoNestedRef v = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, absValNoNestedRef]

private theorem toAbs_noNestedRef_of_hasNoBorrowsOrBot {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (hnb : v.hasNoBorrowsOrBot = Bool.true) :
    ∀ A ∈ As, ∀ x ∈ A.vals, absValNoNestedRef x = Bool.true := by
  have hnb_abs : ∀ u : Val, u.hasNoBorrowsOrBot = Bool.true → absValNoNestedRef u = Bool.true := by
    intro u hu; induction u <;> simp_all [Val.hasNoBorrowsOrBot, absValNoNestedRef]
  induction h with
  | empty _ => intro _ hA; cases hA
  | plain _ _ hp =>
    intro A hA x hx
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hx with rfl
    exact absValNoNestedRef_of_plain hp
  | sumLeft _ ih | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    intro A hA; rcases List.mem_append.mp hA with hl | hr
    · exact ihl hnb.1 A hl
    · exact ihr hnb.2 A hr
  | sharedLoan =>
    intro A hA x hx
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hx with rfl
    exact hnb_abs _ hnb
  | mutLoan =>
    intro A hA x hx
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hx with rfl
    rfl
  | sharedBorrow | mutBorrow | symB => cases hnb

private theorem toAbs_noNestedRef_of_hasOuterLoan_false {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) (hno : v.hasOuterLoan = Bool.false) :
    ∀ A ∈ As, ∀ x ∈ A.vals, absValNoNestedRef x = Bool.true := by
  induction h with
  | empty _ => intro _ hA; cases hA
  | plain _ _ hp =>
    intro A hA x hx
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hx with rfl
    exact absValNoNestedRef_of_plain hp
  | sharedBorrow =>
    intro A hA x hx
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hx with rfl
    rfl
  | sharedLoan | mutLoan => simp [Val.hasOuterLoan] at hno
  | sumLeft _ ih | sumRight _ ih => exact ih (by simpa [Val.hasOuterLoan] using hno)
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hno
    intro A hA; rcases List.mem_append.mp hA with hl | hr
    · exact ihl hno.1 A hl
    · exact ihr hno.2 A hr
  | mutBorrow _ _ hnoBorBot hinner _ _ _ =>
    intro A hA x hx
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_cons.mp hx with rfl | hx'
    · rfl
    · obtain ⟨B, hB, hxB⟩ := List.mem_flatMap.mp hx'
      exact toAbs_noNestedRef_of_hasNoBorrowsOrBot hinner hnoBorBot B hB x hxB
  | symB _ _ _ _ _ _ =>
    intro A hA x hx; rcases List.mem_singleton.mp hA with rfl; cases hx

private theorem valContainsSymWithTy_of_any {v : Val} {σ : SymId} {τ : Ty} :
    valContainsAnySymWithTy v σ τ = Bool.true ↔ valContainsSymWithTy v σ τ = Bool.true := by
  induction v <;> simp [valContainsAnySymWithTy, valContainsSymWithTy, *]

theorem ReorgWF.preserves_toSymbolicWithBorrows {Eff : LeanDev.ITree.Effect} {_R : Type}
    {Ω_l Ω_mid : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    {absId : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ : SemEnv Eff} (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hmove : v.canMove = Bool.true)
    (hmutPlain : v.mutBorrowPayloadsPlain = Bool.true)
    (hflat : τ.flatMut = Bool.true) (hhb : τ.hasBorrows = Bool.true)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hfreshSym : Ω_l.FreshSym σ) (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h (.symB σ τ) = some Ω_mid) (hto : ToAbs v As)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v)
    (hsize : v.sizeof = τ.sizeof) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (huniq : h.UniqueAbsIn Ω_l) (hnoRefInRef : τ.noRefInRef = Bool.true)
    (hnoSymB : v.hasNoSymB = Bool.true) (haddr : h.hasLLBCAddr = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    {dv : DataVal} (hdv : DataValHasTy dv (eraseTyData τ))
    (back : BackClosure Eff) :
    ReorgWF (Ω_mid.pushAbs
      { absId := absId
        regions := regions
        vals := As.flatMap RegionAbs.vals
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) })
      ((ρ.setVar (.sym σ) dv).setBack absId back) := by
  let A_new : RegionAbs :=
    { absId := absId
      regions := regions
      vals := As.flatMap RegionAbs.vals
      projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }
  have hrel : StateRelITree (E := Eff) Ω_l (Ω_mid.pushAbs A_new)
      (fun _ => LeanDev.ITree.ITree.ret ())
      (synthesizeToAbsWithBorrowsITree σ τ absId v As f_v (fun _ => LeanDev.ITree.ITree.ret ()) regions) :=
    .toSymbolicWithBorrows hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs hfreshSym hfreshAbs
      hupd hto he hsize hty huniq hnoRefInRef hnoSymB haddr hnr
  obtain ⟨id_r, v_r, v_r', hr_eq, hget_r, hvl_r, hup_r, heq_mid⟩ :=
    state_update_nonAbs_spec hnotInAbs hlook hupd
  have hvl_r : v_r.lookup (holeToValHole h) = some v := by
    have hl := hlook
    have hlook_root : Ω_l.lookup (Hole.ofRoot h.root) = some v_r := by
      simpa [Hole.ofRoot, hr_eq, State.lookup] using hget_r
    rw [← ofRoot_append_holeToValHole h, State.lookup_append hlook_root] at hl
    exact hl
  have hsym_p := toAbs_sym_props hto
  refine
    { wf := ⟨hrel.preserves_allUniqueAbs hwf.wf.allUniqueAbs,
             hrel.preserves_noMixedLoans hwf.wf.noMixedLoans,
             hrel.preserves_uniqueSym hwf.wf.uniqueSym,
             hrel.preserves_uniqueLoanMut hwf.wf.uniqueLoanMut,
             hrel.preserves_uniqueBorrowMut hwf.wf.uniqueBorrowMut,
             hrel.preserves_noStackedLoanShr hwf.wf.noStackedLoanShr,
             hrel.preserves_envIsEnvVal hwf.wf.envIsEnvVal,
             hrel.preserves_sharedLoansTyped hwf.wf.allUniqueAbs hwf.wf.sharedLoansTyped⟩
      uniqueLoanShr := hrel.preserves_uniqueLoanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr
      loanShrClean := hrel.preserves_loanShrClean hwf.wf.allUniqueAbs hwf.loanShrClean
      envBorrowsHaveLoan := hrel.preserves_envBorrowsHaveLoan hwf.envBorrowsHaveLoan
      sharedLoansBorrowsHaveLoan := hrel.preserves_sharedLoansBorrowsHaveLoan
        hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
      symWT := ?_
      noNestedRef := ?_
      projWF := hwf.projWF.preserves_toSymbolicWithBorrows hwf.wf.allUniqueAbs hwf.wf.uniqueLoanMut
        hwf.wf.uniqueBorrowMut hwf.wf.uniqueSym hlook hnotInAbs hfreshSym hfreshAbs hupd hto hnoRefInRef
      noPendingProjs := fun B hB p hp => by
        simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB₀ | rfl
        · exact hwf.noPendingProjs B hB₀ p hp
        · rcases List.mem_append.mp hp with hp_a | hp_r
          · obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hp_a
            exact toAbs_noPendingProjs hto C hC p hpC
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp_r; rfl
      noWaitsOn := fun B hB => by
        simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB₀ | rfl
        · exact hwf.noWaitsOn B hB₀
        · rfl }
  · intro s τ' hc
    by_cases hs : s = σ
    · subst hs
      have hτ_eq : τ' = τ := by
        rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
        · change Ω_mid id = some w at hg
          rw [heq_mid, State.set_apply] at hg
          simp only [beq_iff_eq] at hg
          split at hg
          · cases hg
            rcases valContainsSymWithTy_of_update hup_r hcw with h0 | h1
            · exfalso; exact absurd (.inl ⟨id_r, v_r, hget_r, containsSym_of_valContainsSymWithTy h0⟩) hfreshSym
            · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h1; exact h1.2.symm
          · exfalso; exact absurd (.inl ⟨id, w, hg, containsSym_of_valContainsSymWithTy hcw⟩) hfreshSym
        · simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB₀ | rfl
          · exfalso; exact absurd (.inr ⟨B, hB₀, by
              simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inl ⟨w, hw, containsSym_of_valContainsSymWithTy hcw⟩⟩) hfreshSym
          · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
            have hcon_v := hsym_p.2.2.2.2.2 C hC w hwC s (containsSym_of_valContainsSymWithTy hcw)
            exfalso; exact absurd (.inl ⟨id_r, v_r, hget_r,
              Val.containsSym_iff_countSym_pos.mpr
                (by have := valCountSym_le_of_lookup s hvl_r; have := Val.containsSym_iff_countSym_pos.mp hcon_v; omega)⟩) hfreshSym
      subst hτ_eq
      exact ⟨dv, by simp [SemEnv.getVar, SemEnv.setVar, SemEnv.setBack], hdv⟩
    · have hc_orig : stateContainsSymWithTy Ω_l s τ' := by
        rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
        · change Ω_mid id = some w at hg
          rw [heq_mid, State.set_apply] at hg
          simp only [beq_iff_eq] at hg
          split at hg
          · cases hg
            rcases valContainsSymWithTy_of_update hup_r hcw with h0 | h1
            · exact .inl ⟨id_r, v_r, hget_r, h0⟩
            · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h1
              exact absurd h1.1.symm hs
          · exact .inl ⟨id, w, hg, hcw⟩
        · simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB₀ | rfl
          · exact .inr ⟨B, hB₀, w, hw, hcw⟩
          · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
            exact stateContainsSymWithTy_of_lookup hlook
              (valContainsSymWithTy_of_any.mp (hsym_p.2.1 C hC w hwC s τ' (valContainsSymWithTy_of_any.mpr hcw)))
      obtain ⟨hv, hget_orig, hty_orig⟩ := hwf.symWT s τ' hc_orig
      exact ⟨hv, by simpa [SemEnv.getVar, SemEnv.setVar, SemEnv.setBack, VarKey.sym.injEq, hs] using hget_orig, hty_orig⟩
  · refine ⟨fun _ _ _ => rfl, fun B hB x hx => ?_⟩
    simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB₀ | rfl
    · exact hwf.noNestedRef.2 B hB₀ x hx
    · obtain ⟨C, hC, hxC⟩ := List.mem_flatMap.mp hx
      exact toAbs_noNestedRef_of_hasOuterLoan_false hto (hasOuterLoan_false_of_canMove hmove) C hC x hxC

end StateRelProjWFPreservation

/-! ## Section 2: `StateRelITree.substSymB` Soundness -/

section StateRelSubstSymB

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem valHasNoBorrowMutAndLoans_substSymB (σ_new σ_old : SymId) (v : Val) :
    valHasNoBorrowMutAndLoans (v.substSymB σ_new σ_old) = valHasNoBorrowMutAndLoans v := by
  induction v <;> simp [Val.substSymB, valHasNoBorrowMutAndLoans, *]

private theorem isBot_substSymB (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).isBot = v.isBot := by
  cases v <;> rfl

private theorem valAllSymBs_substSymB (σ_new σ_old : SymId) (v : Val) :
    valAllSymBs (v.substSymB σ_new σ_old) =
      (valAllSymBs v).map (fun s => if s == σ_old then σ_new else s) := by
  induction v <;> simp [Val.substSymB, valAllSymBs, *]

private theorem stateValSymBs_substSymB (Ω : State) (σ_new σ_old : SymId) :
    (stateValSymBs (Ω.substSymB σ_new σ_old)).Perm
      ((stateValSymBs Ω).map (fun s => if s == σ_old then σ_new else s)) := by
  dsimp only [stateValSymBs, State.substSymB, stateEnvSymBs]
  rw [List.map_append]
  refine List.Perm.append ?_ ?_
  · have hperm := Iris.Std.LawfulFiniteMap.toList_map (M := LLBCSharp.StateF)
      (f := Val.substSymB σ_new σ_old) (m := Ω.env)
    have hperm_f : ((Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF)
        (Iris.Std.PartialMap.map (M := LLBCSharp.StateF) (Val.substSymB σ_new σ_old) Ω.env)).flatMap
        (fun p => valAllSymBs p.2)).Perm
        (((Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) Ω.env).map
          (fun p => (p.1, p.2.substSymB σ_new σ_old))).flatMap (fun p => valAllSymBs p.2)) :=
      list_perm_flatMap (fun p => valAllSymBs p.2) hperm
    refine hperm_f.trans ?_
    rw [List.flatMap_map, List.map_flatMap]
    refine List.Perm.of_eq ?_
    congr 1; funext ⟨id, v⟩
    simp [valAllSymBs_substSymB]
  · rw [List.flatMap_map, List.map_flatMap]
    refine List.Perm.of_eq ?_
    congr 1; funext A
    dsimp only [Function.comp_def, RegionAbs.substSymB]
    rw [List.flatMap_map, List.map_flatMap]
    congr 1; funext v
    simp [valAllSymBs_substSymB]

private theorem symRawShrBagOf_map_substSymB {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {σ_new σ_old : LLBCSharp.SymId} {xs : List LLBCSharp.SymId}
    (h : ∀ σ ∈ xs, S₁ (if σ == σ_old then σ_new else σ) = S₀ σ) :
    symRawShrBagOf (GF := GF) γt S₀ xs ⊢
      symRawShrBagOf γt S₁ (xs.map (fun σ => if σ == σ_old then σ_new else σ)) := by
  induction xs with
  | nil => exact .rfl
  | cons σ xs ih =>
    rw [List.map_cons]
    dsimp only [symRawShrBagOf]
    rw [h σ List.mem_cons_self]
    exact BI.sep_mono .rfl (ih fun s hs => h s (List.mem_cons_of_mem _ hs))

private theorem findSharedLoan?_substSymB (σ_new σ_old ℓ : Loan) (v : Val) :
    (v.substSymB σ_new σ_old).findSharedLoan? ℓ = (v.findSharedLoan? ℓ).map (Val.substSymB σ_new σ_old) := by
  induction v with
  | loanShr ℓ₀ v₀ ih =>
    dsimp only [Val.substSymB, Val.findSharedLoan?]
    split
    · rfl
    · exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [Val.substSymB, Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse]
    rw [ih₀, ih₁]
    cases v₀.findSharedLoan? ℓ <;> rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => rfl

private theorem findSharedLoanVal?_substSymB {Ω : State} {σ_new σ_old : SymId} {ℓ : Loan}
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.substSymB σ_new σ_old).UniqueLoanShr) :
    (Ω.substSymB σ_new σ_old).findSharedLoanVal? ℓ =
      (Ω.findSharedLoanVal? ℓ).map (Val.substSymB σ_new σ_old) := by
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff (hu' ℓ)]
  simp only [Option.map_eq_some_iff, State.findSharedLoanVal?_eq_some_iff (hu ℓ)]
  constructor
  · rintro (⟨id, z, hg, hfz⟩ | ⟨A, hA, z, hz, hfz⟩)
    · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
      rcases hg with ⟨z₀, hg₀, rfl⟩
      rw [findSharedLoan?_substSymB, Option.map_eq_some_iff] at hfz
      rcases hfz with ⟨w₀, hfw₀, rfl⟩
      exact ⟨w₀, .inl ⟨id, z₀, hg₀, hfw₀⟩, rfl⟩
    · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      dsimp only [RegionAbs.substSymB] at hz
      rcases List.mem_map.mp hz with ⟨z₀, hz₀, rfl⟩
      rw [findSharedLoan?_substSymB, Option.map_eq_some_iff] at hfz
      rcases hfz with ⟨w₀, hfw₀, rfl⟩
      exact ⟨w₀, .inr ⟨A₀, hA₀, z₀, hz₀, hfw₀⟩, rfl⟩
  · rintro ⟨w₀, (⟨id, z₀, hg₀, hfw₀⟩ | ⟨A₀, hA₀, z₀, hz₀, hfw₀⟩), rfl⟩
    · refine .inl ⟨id, z₀.substSymB σ_new σ_old, by rw [State.substSymB_apply, hg₀]; rfl, ?_⟩
      rw [findSharedLoan?_substSymB, hfw₀]; rfl
    · refine .inr ⟨A₀.substSymB σ_new σ_old, List.mem_map.mpr ⟨A₀, hA₀, rfl⟩,
        z₀.substSymB σ_new σ_old, List.mem_map.mpr ⟨z₀, hz₀, rfl⟩, ?_⟩
      rw [findSharedLoan?_substSymB, hfw₀]; rfl

theorem ReorgWF.preserves_substSymB_none {Eff : LeanDev.ITree.Effect} {Ω_l : State}
    {σ_new σ_old : SymId} {ρ : SemEnv Eff} (hwf : ReorgWF Ω_l ρ)
    (hbound : Ω_l.containsSym σ_old = Bool.true) (hfresh : Ω_l.FreshSym σ_new)
    (hvals : Ω_l.hasValsSym σ_old = Bool.true)
    (hnone : ρ.getVar (.sym σ_old) = none) :
    ReorgWF (Ω_l.substSymB σ_new σ_old) ρ := by
  have hrel : StateRelITree (E := Eff) Ω_l (Ω_l.substSymB σ_new σ_old)
      (fun _ => LeanDev.ITree.ITree.ret ())
      (fun ρ => match ρ.getVar (.sym σ_old) with
        | some _ => LeanDev.ITree.ITree.ret ()
        | none => LeanDev.ITree.ITree.ret ()) :=
    .substSymB hbound hfresh hvals
  refine
    { wf := ⟨hrel.preserves_allUniqueAbs hwf.wf.allUniqueAbs,
             hrel.preserves_noMixedLoans hwf.wf.noMixedLoans,
             hrel.preserves_uniqueSym hwf.wf.uniqueSym,
             hrel.preserves_uniqueLoanMut hwf.wf.uniqueLoanMut,
             hrel.preserves_uniqueBorrowMut hwf.wf.uniqueBorrowMut,
             hrel.preserves_noStackedLoanShr hwf.wf.noStackedLoanShr,
             hrel.preserves_envIsEnvVal hwf.wf.envIsEnvVal,
             hrel.preserves_sharedLoansTyped hwf.wf.allUniqueAbs hwf.wf.sharedLoansTyped⟩
      uniqueLoanShr := hrel.preserves_uniqueLoanShr hwf.wf.allUniqueAbs hwf.uniqueLoanShr
      loanShrClean := hrel.preserves_loanShrClean hwf.wf.allUniqueAbs hwf.loanShrClean
      envBorrowsHaveLoan := hrel.preserves_envBorrowsHaveLoan hwf.envBorrowsHaveLoan
      sharedLoansBorrowsHaveLoan := hrel.preserves_sharedLoansBorrowsHaveLoan
        hwf.uniqueLoanShr hwf.envBorrowsHaveLoan hwf.sharedLoansBorrowsHaveLoan
      symWT := ?_
      noNestedRef := ?_
      projWF := hwf.projWF.preserves_substSymB hfresh
      noPendingProjs := fun A hA p hp => by
        obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
        obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
        have hnp := hwf.noPendingProjs A₀ hA₀ p₀ hp₀
        cases p₀ <;> exact hnp
      noWaitsOn := fun A hA => by
        obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
        exact hwf.noWaitsOn A₀ hA₀ }
  · intro s τ hc
    have hsub : ∀ v : Val, v.containsSym σ_new = Bool.false →
        valContainsSymWithTy (v.substSymB σ_new σ_old) s τ = Bool.true →
        valContainsSymWithTy v (if s == σ_new then σ_old else s) τ = Bool.true := by
      intro v hfr hcv
      induction v with
      | sym s₀ τ₀ =>
        simp only [Val.substSymB, valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
        rcases hcv with ⟨rfl, rfl⟩
        have hne : s₀ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hfr
        simp [hne, valContainsSymWithTy]
      | symB s₀ τ₀ =>
        simp only [Val.substSymB, valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
        rcases hcv with ⟨hs, rfl⟩
        have hne : s₀ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hfr
        have hinv : (if (s == σ_new) = Bool.true then σ_old else s) = s₀ := by
          rw [← hs]; by_cases hso : s₀ = σ_old <;> simp [hso, hne]
        simp only [valContainsSymWithTy, hinv]; simp
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih hfr hcv
      | pair v₀ v₁ ih₀ ih₁ =>
        simp only [Val.containsSym, Bool.or_eq_false_iff] at hfr
        simp only [Val.substSymB, valContainsSymWithTy, Bool.or_eq_true] at hcv ⊢
        exact hcv.imp (ih₀ hfr.1) (ih₁ hfr.2)
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
        simp [Val.substSymB, valContainsSymWithTy] at hcv
    have hc_orig : stateContainsSymWithTy Ω_l (if s == σ_new then σ_old else s) τ := by
      rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
      · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
        obtain ⟨v, hv, rfl⟩ := hg
        have hfr : v.containsSym σ_new = Bool.false := by
          cases hcon : v.containsSym σ_new
          · rfl
          · exfalso; exact hfresh (.inl ⟨id, v, hv, hcon⟩)
        exact .inl ⟨id, v, hv, hsub v hfr hcw⟩
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        have hfr : v.containsSym σ_new = Bool.false := by
          cases hcon : v.containsSym σ_new
          · rfl
          · exfalso; exact hfresh (.inr ⟨A, hA, by
              simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inl ⟨v, hv, hcon⟩⟩)
        exact .inr ⟨A, hA, v, hv, hsub v hfr hcw⟩
    by_cases hs : s = σ_new
    · subst hs; simp only [beq_self_eq_true, ↓reduceIte] at hc_orig
      obtain ⟨hv, hget_orig, _⟩ := hwf.symWT σ_old τ hc_orig
      rw [hnone] at hget_orig; cases hget_orig
    · simp only [hs, beq_iff_eq, ↓reduceIte] at hc_orig
      exact hwf.symWT s τ hc_orig
  · refine ⟨fun _ _ _ => rfl, fun B hB w hw => ?_⟩
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    have hnn := hwf.noNestedRef.2 A hA v hv
    have hbor : ∀ u : Val, absBorrowMutPayloadOK u = Bool.true →
        absBorrowMutPayloadOK (u.substSymB σ_new σ_old) = Bool.true := by
      intro u hu; induction u <;> simp_all [Val.substSymB, absBorrowMutPayloadOK]
    have hval : ∀ u : Val, absValNoNestedRef u = Bool.true →
        absValNoNestedRef (u.substSymB σ_new σ_old) = Bool.true := by
      intro u hu; induction u with
      | borrowMut _ v₀ _ => exact hbor v₀ hu
      | _ => simp_all [Val.substSymB, absValNoNestedRef]
    exact hval v hnn

private theorem val_containsSym_false_of_fresh {Ω : State} {σ : SymId} (hfresh : Ω.FreshSym σ)
    {id : Ident} {v : Val} (hv : Ω id = some v) : v.containsSym σ = Bool.false := by
  cases hc : v.containsSym σ
  · rfl
  · exfalso; exact hfresh (.inl ⟨id, v, hv, hc⟩)

private theorem absVal_containsSym_false_of_fresh {Ω : State} {σ : SymId} (hfresh : Ω.FreshSym σ)
    {A : RegionAbs} (hA : A ∈ Ω.abs) {v : Val} (hv : v ∈ A.vals) : v.containsSym σ = Bool.false := by
  cases hc : v.containsSym σ
  · rfl
  · exfalso; exact hfresh (.inr ⟨A, hA, by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨v, hv, hc⟩⟩)

private theorem containsSym_of_valContainsSymB {σ : SymId} {v : Val}
    (h : valContainsSymB σ v = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | symB _ _ => simp_all [valContainsSymB, Val.containsSym]
  | pair _ _ ih0 ih1 =>
    simp only [valContainsSymB, Val.containsSym, Bool.or_eq_true] at h ⊢
    exact h.elim (fun h0 => .inl (ih0 h0)) (fun h1 => .inr (ih1 h1))
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | _ => simp [valContainsSymB] at h

private theorem evalValData_substSymB {Ω : State} {ρ ρ' : DataEnv} {σ_new σ_old : SymId}
    (hfresh : Ω.FreshSym σ_new)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.substSymB σ_new σ_old).UniqueLoanShr)
    (hρ_ne : ∀ σ, σ ≠ σ_new → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hρ_some : ∀ σ dv, σ ≠ σ_new → ρ.lookup? (.sym σ) = some dv →
      ρ'.lookup? (.sym (if σ == σ_old then σ_new else σ)) = some dv) :
    ∀ {z : Val} {dv : DataVal}, z.containsSym σ_new = Bool.false →
      EvalValData Ω ρ z (some dv) →
      EvalValData (Ω.substSymB σ_new σ_old) ρ' (z.substSymB σ_new σ_old) (some dv) := by
  suffices hgen : ∀ {z : Val} {dv? : Option DataVal},
      EvalValData Ω ρ z dv? → z.containsSym σ_new = Bool.false → ∀ dv, dv? = some dv →
      EvalValData (Ω.substSymB σ_new σ_old) ρ' (z.substSymB σ_new σ_old) (some dv) by
    intro z dv hns hev; exact hgen hev hns dv rfl
  intro z dv? hev
  induction hev with
  | lit l => intro _ dv hdv; rw [← hdv]; exact .lit l
  | rawPtr bi off τ => intro _ dv hdv; rw [← hdv]; exact .rawPtr bi off τ
  | ignored τ => intro _ dv hdv; rw [← hdv]; exact .ignored τ
  | bot τ => intro _ dv hdv; cases hdv
  | loanMut ℓ τ => intro _ dv hdv; cases hdv
  | sym σ τ =>
    intro hns dv hdv
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB]
    rw [← hdv, ← hρ_ne σ hne]
    exact .sym σ τ
  | symB σ τ =>
    intro hns dv hdv
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB]
    rw [← hρ_some σ dv hne hdv]
    exact .symB (if σ == σ_old then σ_new else σ) τ
  | @pair v₀ v₁ dv₀? dv₁? _ _ ih₀ ih₁ =>
    intro hns dv hdv
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hns
    cases dv₀? with
    | none => cases hdv
    | some d₀ =>
      cases dv₁? with
      | none => cases hdv
      | some d₁ =>
        dsimp only [Val.substSymB]
        rw [← hdv]
        exact .pair (ih₀ hns.1 d₀ rfl) (ih₁ hns.2 d₁ rfl)
  | @left v τ dv? _ ih =>
    intro hns dv hdv
    cases dv? with
    | none => cases hdv
    | some d =>
      dsimp only [Val.substSymB]; rw [← hdv]
      exact .left τ (ih hns d rfl)
  | @right v τ dv? _ ih =>
    intro hns dv hdv
    cases dv? with
    | none => cases hdv
    | some d =>
      dsimp only [Val.substSymB]; rw [← hdv]
      exact .right τ (ih hns d rfl)
  | borrowMut ℓ _ ih =>
    intro hns dv hdv
    exact .borrowMut ℓ (ih hns dv hdv)
  | loanShr ℓ _ ih =>
    intro hns dv hdv
    exact .loanShr ℓ (ih hns dv hdv)
  | @borrowShr ℓ τ w dv? hfind _ ih =>
    intro _ dv hdv
    have hfind' : (Ω.substSymB σ_new σ_old).findSharedLoanVal? ℓ =
        some (w.substSymB σ_new σ_old) := by
      rw [findSharedLoanVal?_substSymB hu hu', hfind]; rfl
    have hns_w : w.containsSym σ_new = Bool.false := by
      cases hc : w.containsSym σ_new
      · rfl
      · exfalso; exact hfresh (EnvStateITree.containsSym_of_findSharedLoanVal? hfind hc)
    exact .borrowShr τ hfind' (ih hns_w dv hdv)
  | @borrowRes ℓ τ w dv? hfind _ ih =>
    intro _ dv hdv
    have hfind' : (Ω.substSymB σ_new σ_old).findSharedLoanVal? ℓ =
        some (w.substSymB σ_new σ_old) := by
      rw [findSharedLoanVal?_substSymB hu hu', hfind]; rfl
    have hns_w : w.containsSym σ_new = Bool.false := by
      cases hc : w.containsSym σ_new
      · rfl
      · exfalso; exact hfresh (EnvStateITree.containsSym_of_findSharedLoanVal? hfind hc)
    exact .borrowRes τ hfind' (ih hns_w dv hdv)

private theorem valMatchesLLBCShr_substSymB {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ ρ' : DataEnv}
    {S_sym S_sym' : SymCtx} {σ_new σ_old : SymId} {v : Val} {u_pl : LLBC.Val} {hv : DataVal}
    (hns : v.containsSym σ_new = Bool.false)
    (hρ_ne : ∀ σ, σ ≠ σ_new → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hρ_some : ∀ σ dv, σ ≠ σ_new → ρ.lookup? (.sym σ) = some dv →
      ρ'.lookup? (.sym (if σ == σ_old then σ_new else σ)) = some dv)
    (hsym : ∀ σ, σ ≠ σ_new → valContainsSymB σ v = Bool.true →
      S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ)
    (hm : ValMatchesLLBCShr L S ρ v u_pl hv S_sym) :
    ValMatchesLLBCShr L S ρ' (v.substSymB σ_new σ_old) u_pl hv S_sym' := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hm
  | sym σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB, ValMatchesLLBCShr] at hm ⊢
    rw [hρ_ne σ hne]; exact hm
  | symB σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    rcases hm with ⟨shrOrig, hlk, hSs, hty, hmt, hsz⟩
    refine ⟨shrOrig, hρ_some σ hv hne hlk, ?_, hty, hmt, hsz⟩
    rw [hsym σ hne (by simp [valContainsSymB])]; exact hSs
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hns
    rcases hm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, h₀, h₁, rfl, rfl,
      ih₀ hns.1 (fun σ hne hc => hsym σ hne (by simp [valContainsSymB, hc])) hm₀,
      ih₁ hns.2 (fun σ hne hc => hsym σ hne (by simp [valContainsSymB, hc])) hm₁⟩
  | left _ _ ih =>
    rcases hm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hns hsym hm₀⟩
  | right _ _ ih =>
    rcases hm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hns hsym hm₀⟩
  | borrowMut _ _ ih =>
    rcases hm with ⟨u₀, rfl, hm₀⟩
    exact ⟨u₀, rfl, ih hns hsym hm₀⟩
  | loanShr _ _ ih =>
    rcases hm with ⟨hS, hm₀⟩
    exact ⟨hS, ih hns hsym hm₀⟩

private theorem ownShrPayload_substSymB {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx} {σ_new σ_old : SymId}
    {q_amb : PosFrac} {a : PL.Addr} {fb fl : FracMap}
    {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hns : v.containsSym σ_new = Bool.false)
    (hρ_ne : ∀ σ, σ ≠ σ_new → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hρ_some : ∀ σ dv, σ ≠ σ_new → ρ.lookup? (.sym σ) = some dv →
      ρ'.lookup? (.sym (if σ == σ_old then σ_new else σ)) = some dv)
    (hsym : ∀ σ, σ ≠ σ_new → valContainsSymB σ v = Bool.true →
      S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ) :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a fb fl v v_llbc hv S_sym ⊢
      OwnShrPayload γt L S ρ' q_amb a fb fl (v.substSymB σ_new σ_old) v_llbc hv S_sym' := by
  induction v generalizing q_amb a fb fl v_llbc hv with
  | lit _ | rawPtr _ _ _ | ignored _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    exact .rfl
  | sym σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB, OwnShrPayload]
    rw [hρ_ne σ hne]
  | symB σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%shrOrig, %⟨hlk, hSs, hty, hmt, hsz, hfb, hfl⟩, Hcells⟩
    iexists shrOrig
    isplitl []
    · ipureintro
      refine ⟨hρ_some σ hv hne hlk, ?_, hty, hmt, hsz, hfb, hfl⟩
      rw [hsym σ hne (by simp [valContainsSymB])]; exact hSs
    · iexact Hcells
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hns
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    · isplitl [H₀]
      · iapply (ih₀ hns.1 (fun σ hn hc => hsym σ hn (by simp [valContainsSymB, hc]))); iexact H₀
      · iapply (ih₁ hns.2 (fun σ hn hc => hsym σ hn (by simp [valContainsSymB, hc]))); iexact H₁
  | left _ _ ih =>
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%vl, %τ', %hv', %hp, Ha, Hv, Hpad⟩
    iexists vl, τ', hv'
    isplitl []; · ipureintro; exact hp
    · iframe Ha Hpad
      iapply (ih hns hsym); iexact Hv
  | right _ _ ih =>
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%vl, %τ', %hv', %hp, Ha, Hv, Hpad⟩
    iexists vl, τ', hv'
    isplitl []; · ipureintro; exact hp
    · iframe Ha Hpad
      iapply (ih hns hsym); iexact Hv
  | borrowMut ℓ _ ih =>
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%a', %vi, %hp, Haddr, Ha, Hv⟩
    iexists a', vi
    isplitl []; · ipureintro; exact hp
    · iframe Haddr Ha
      iapply (ih hns hsym); iexact Hv
  | loanShr ℓ _ ih =>
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%q_keep, %q_out, %v_in, %fli, %hp, Haddr, Hv⟩
    iexists q_keep, q_out, v_in, fli
    isplitl []; · ipureintro; exact hp
    · isplitl [Haddr]; · iexact Haddr
      · iapply (ih hns hsym); iexact Hv

private theorem ownValLoanFrac_substSymB {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx} {σ_new σ_old : SymId}
    {fb fl : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hns : v.containsSym σ_new = Bool.false)
    (hρ_ne : ∀ σ, σ ≠ σ_new → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hρ_some : ∀ σ dv, σ ≠ σ_new → ρ.lookup? (.sym σ) = some dv →
      ρ'.lookup? (.sym (if σ == σ_old then σ_new else σ)) = some dv)
    (hsym : ∀ σ, σ ≠ σ_new → valContainsSymB σ v = Bool.true →
      S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L S ρ' fb fl (v.substSymB σ_new σ_old) v_llbc hv S_sym' := by
  induction v generalizing fb fl v_llbc hv with
  | lit _ | rawPtr _ _ _ | ignored _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    exact .rfl
  | sym σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB, OwnValLoanFrac]
    rw [hρ_ne σ hne]
  | symB σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%shrOrig, %⟨hlk, hSs, hty, hmt, hsz, hfb, hfl⟩⟩
    iexists shrOrig; ipureintro
    refine ⟨hρ_some σ hv hne hlk, ?_, hty, hmt, hsz, hfb, hfl⟩
    rw [hsym σ hne (by simp [valContainsSymB])]; exact hSs
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hns
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    · isplitl [H₀]
      · iapply (ih₀ hns.1 (fun σ hn hc => hsym σ hn (by simp [valContainsSymB, hc]))); iexact H₀
      · iapply (ih₁ hns.2 (fun σ hn hc => hsym σ hn (by simp [valContainsSymB, hc]))); iexact H₁
  | left _ _ ih =>
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%vl, %τ', %hv', %hp, Hv⟩
    iexists vl, τ', hv'
    isplitl []; · ipureintro; exact hp
    · iapply (ih hns hsym); iexact Hv
  | right _ _ ih =>
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%vl, %τ', %hv', %hp, Hv⟩
    iexists vl, τ', hv'
    isplitl []; · ipureintro; exact hp
    · iapply (ih hns hsym); iexact Hv
  | borrowMut ℓ _ ih =>
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%vi, %hp, Hv⟩
    iexists vi
    isplitl []; · ipureintro; exact hp
    · iapply (ih hns hsym); iexact Hv
  | loanShr ℓ v_in _ =>
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%qk, %qo, %a, %vi, %fli, %hp, Ha, Hv⟩
    iexists qk, qo, a, vi, fli
    isplitl []; · ipureintro; exact hp
    · isplitl [Ha]; · iexact Ha
      · iapply (ownShrPayload_substSymB (v := v_in) hns hρ_ne hρ_some hsym); iexact Hv

private theorem val_containsLoan_substSymB (σ_new σ_old ℓ : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).containsLoan ℓ = v.containsLoan ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsLoan, *]

private theorem val_containsLoanMut_substSymB (σ_new σ_old ℓ : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).containsLoanMut ℓ = v.containsLoanMut ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsLoanMut, *]

private theorem val_containsLoanShr_substSymB (σ_new σ_old ℓ : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).containsLoanShr ℓ = v.containsLoanShr ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsLoanShr, *]

private theorem val_containsBorrowShrRes_substSymB (σ_new σ_old ℓ : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsBorrowShrRes, *]

private theorem regionAbs_containsLoanShr_substSymB (σ_new σ_old ℓ : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).containsLoanShr ℓ = A.containsLoanShr ℓ := by
  simp only [RegionAbs.containsLoanShr, RegionAbs.substSymB, List.any_map, Function.comp_def,
    val_containsLoanShr_substSymB]

private theorem foldEnvFrac_map_substSymB {env : Env} (g : Val → Val) (fracs : Ident → FracMap) :
    foldEnvFrac (Iris.Std.PartialMap.map (M := LLBCSharp.StateF) g env) fracs =
      foldEnvFrac env fracs := by
  dsimp only [foldEnvFrac]
  have hperm := Iris.Std.LawfulFiniteMap.toList_map (M := LLBCSharp.StateF) (f := g) (m := env)
  have foldr_perm : ∀ {l₁ l₂ : List (Ident × Val)}, l₁.Perm l₂ →
      List.foldr (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty l₁ =
      List.foldr (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty l₂ := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldr_cons]; rw [ih]
    | swap x y l =>
      simp only [List.foldr_cons]
      funext ℓ; dsimp only [FracMap.add]
      rw [← optQpAdd_assoc, optQpAdd_comm (fracs y.1 ℓ) (fracs x.1 ℓ), optQpAdd_assoc]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine (foldr_perm hperm).trans ?_
  have foldr_map : ∀ (l : List (Ident × Val)),
      List.foldr (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty
        (l.map fun kv => (kv.1, g kv.2)) =
      List.foldr (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty l := by
    intro l; induction l with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, List.foldr_cons]; rw [ih]
  exact foldr_map _

private theorem foldAbsFrac_substSymB (abs : List RegionAbs) (σ_new σ_old : SymId)
    (fracs : AbsId → FracMap) :
    foldAbsFrac (abs.map (RegionAbs.substSymB σ_new σ_old)) fracs = foldAbsFrac abs fracs := by
  induction abs with
  | nil => rfl
  | cons A abs ih => simp only [List.map_cons, foldAbsFrac_cons, RegionAbs.substSymB]; rw [ih]

private theorem list_nodup_map_substSymB {xs : List SymId} {σ_new σ_old : SymId}
    (hnd : xs.Nodup) (hnot : σ_new ∉ xs) :
    (xs.map (fun s => if s == σ_old then σ_new else s)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hnot' : σ_new ≠ x ∧ σ_new ∉ xs := by simpa [List.mem_cons, not_or] using hnot
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 hnot'.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hy_eq⟩
    by_cases hxo : x = σ_old
    · rw [hxo] at hy_eq; simp only [beq_self_eq_true, ↓reduceIte] at hy_eq
      by_cases hyo : y = σ_old
      · exact hnd.1 (hxo ▸ hyo ▸ hy)
      · simp only [hyo, beq_iff_eq, ↓reduceIte] at hy_eq
        exact hnot'.2 (hy_eq ▸ hy)
    · simp only [hxo, beq_iff_eq, ↓reduceIte] at hy_eq
      by_cases hyo : y = σ_old
      · rw [hyo] at hy_eq; simp only [↓reduceIte] at hy_eq
        exact hnot'.1 hy_eq
      · simp only [hyo, ↓reduceIte] at hy_eq
        exact hnd.1 (hy_eq ▸ hy)

theorem stateRel_substSymB_frame {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {σ_new σ_old : SymId}
    (hwf : ReorgWF Ω_l ρ) (hbound : Ω_l.containsSym σ_old = Bool.true)
    (hfresh : Ω_l.FreshSym σ_new) (hvals : Ω_l.hasValsSym σ_old = Bool.true) :
    OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext ⊢
      let ρ' := match ρ.getVar (.sym σ_old) with
        | some dv => ρ.setVar (.sym σ_new) dv
        | none => ρ
      iprop(⌜ReorgWF (Ω_l.substSymB σ_new σ_old) ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.substSymB σ_new σ_old) ρ' S_sym_ext) := by
  let Ω_r := Ω_l.substSymB σ_new σ_old
  let ρ' : SemEnv Eff := match ρ.getVar (.sym σ_old) with
    | some dv => ρ.setVar (.sym σ_new) dv
    | none => ρ
  have hwf' : ReorgWF Ω_r ρ' := by
    cases hget : ρ.getVar (.sym σ_old) with
    | none =>
      simpa [ρ', hget, Ω_r] using hwf.preserves_substSymB_none hbound hfresh hvals hget
    | some dv =>
      simpa [ρ', hget, Ω_r] using hwf.preserves_substSymB (by simpa using hbound) hfresh hvals hget
  have hρ_id : ∀ id, ρ'.vars.lookup? (identKey id) = ρ.vars.lookup? (identKey id) := by
    intro id; dsimp only [ρ']
    cases hget : ρ.getVar (.sym σ_old) with
    | none => rfl
    | some dv => simp [SemEnv.setVar, DataEnv.lookup?_set]
  have hρ_ne : ∀ σ, σ ≠ σ_new → ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := by
    intro σ hne; dsimp only [ρ']
    cases hget : ρ.getVar (.sym σ_old) with
    | none => rfl
    | some dv => simp [SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ_some : ∀ σ dv, σ ≠ σ_new → ρ.vars.lookup? (.sym σ) = some dv →
      ρ'.vars.lookup? (.sym (if σ == σ_old then σ_new else σ)) = some dv := by
    intro σ dv hne hlk; dsimp only [ρ']
    by_cases hso : σ = σ_old
    · rw [hso] at hlk ⊢
      have hget : ρ.getVar (.sym σ_old) = some dv := hlk
      simp [hget, SemEnv.setVar]
    · simp only [hso, beq_iff_eq, ↓reduceIte]
      rw [← hlk]
      cases hget : ρ.getVar (.sym σ_old) with
      | none => rfl
      | some dv₀ => simp [SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ_back : ∀ aid, ρ'.getBack aid = ρ.getBack aid := by
    intro aid; dsimp only [ρ']
    cases ρ.getVar (.sym σ_old) <;> rfl
  have hmem_valAllSymBs : ∀ {s : SymId} {v : Val}, s ∈ valAllSymBs v → valContainsSymB s v = Bool.true := by
    intro s v; induction v with
    | symB _ _ => simp [valAllSymBs, valContainsSymB]
    | pair _ _ ih0 ih1 =>
      simp only [valAllSymBs, valContainsSymB, List.mem_append, Bool.or_eq_true]
      exact fun h => h.elim (fun h0 => .inl (ih0 h0)) (fun h1 => .inr (ih1 h1))
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [valAllSymBs]
  have hσ_not_mem_sb : σ_new ∉ stateValSymBs Ω_l := by
    intro hm
    dsimp only [stateValSymBs, stateEnvSymBs] at hm
    rcases List.mem_append.mp hm with hm_env | hm_abs
    · rcases List.mem_flatMap.mp hm_env with ⟨⟨id, v⟩, hp, hs⟩
      have hget : Ω_l.get? id = some v := (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)).mp hp
      exact hfresh (.inl ⟨id, v, hget, containsSym_of_valContainsSymB (hmem_valAllSymBs hs)⟩)
    · rcases List.mem_flatMap.mp hm_abs with ⟨A, hA, hm_v⟩
      rcases List.mem_flatMap.mp hm_v with ⟨v, hv, hs⟩
      exact hfresh (.inr ⟨A, hA, by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨v, hv, containsSym_of_valContainsSymB (hmem_valAllSymBs hs)⟩⟩)
  unfold OwnStateFrameAt
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
  unfold OwnStateWith
  icases Hst with ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res,
      %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
    Henv, Habs, Hpool, Hsb⟩
  let S_sym' : SymCtx := fun σ => if σ == σ_new then S_sym σ_old else S_sym σ
  have hS_sym_eq : ∀ σ, σ ≠ σ_new → S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ := by
    intro σ hne
    by_cases hso : σ = σ_old
    · subst hso; simp [S_sym']
    · simp [S_sym', hso, hne]
  have hsb_perm := stateValSymBs_substSymB Ω_l σ_new σ_old
  have hsb_nd' : (stateValSymBs Ω_r).Nodup :=
    hsb_perm.nodup_iff.mpr (list_nodup_map_substSymB hsb_nd hσ_not_mem_sb)
  have hsb_dom' : ∀ σ ∈ stateValSymBs Ω_r, (S_sym' σ).isSome = Bool.true := by
    intro σ hmem
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (hsb_perm.mem_iff.mp hmem)
    have hne : s ≠ σ_new := fun he => hσ_not_mem_sb (he ▸ hs)
    rw [hS_sym_eq s hne]
    exact hsb_dom s hs
  have hproj_dom' : ∀ B ∈ Ω_r.abs, ∀ p ∈ B.projs, (S_sym' p.symId).isSome = Bool.true := by
    intro B hB p hp
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hnp := hwf.noPendingProjs A hA q hq
    cases q with
    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp
    | projLoans s _ _ | projBorrows s _ _ | keyPres _ s _ =>
      have hne : s ≠ σ_new := fun he => by
        subst he
        refine hfresh (.inr ⟨A, hA, ?_⟩)
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hq, by simp [AbsProj.containsSym]⟩
      simp only [AbsProj.substSymB, AbsProj.symId]
      rw [hS_sym_eq s hne]
      exact hproj_dom A hA _ hq
  have hfold_env : foldEnvFrac Ω_r.env fracsEnv = foldEnvFrac Ω_l.env fracsEnv :=
    foldEnvFrac_map_substSymB (Val.substSymB σ_new σ_old) fracsEnv
  have hfold_loan : foldEnvFrac Ω_r.env loanFracsEnv = foldEnvFrac Ω_l.env loanFracsEnv :=
    foldEnvFrac_map_substSymB (Val.substSymB σ_new σ_old) loanFracsEnv
  have hfold_abs : foldAbsFrac Ω_r.abs fracsOut = foldAbsFrac Ω_l.abs fracsOut :=
    foldAbsFrac_substSymB Ω_l.abs σ_new σ_old fracsOut
  have hclshr_eq : ∀ ℓ, Ω_r.containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := by
    intro ℓ; constructor
    · rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
        rcases hg with ⟨z, hg₀, rfl⟩
        exact .inl ⟨id, z, hg₀, (val_containsLoanShr_substSymB σ_new σ_old ℓ z) ▸ hc⟩
      · rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
        exact .inr ⟨A, hA, (regionAbs_containsLoanShr_substSymB σ_new σ_old ℓ A) ▸ hc⟩
    · rintro (⟨id, z, hg₀, hc⟩ | ⟨A, hA, hc⟩)
      · exact .inl ⟨id, z.substSymB σ_new σ_old, by rw [State.substSymB_apply, hg₀]; rfl,
          (val_containsLoanShr_substSymB σ_new σ_old ℓ z).trans hc⟩
      · exact .inr ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA,
          (regionAbs_containsLoanShr_substSymB σ_new σ_old ℓ A).trans hc⟩
  have hcl_eq : ∀ ℓ, Ω_r.containsLoan ℓ ↔ Ω_l.containsLoan ℓ := by
    intro ℓ; constructor
    · rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
        rcases hg with ⟨z, hg₀, rfl⟩
        exact .inl ⟨id, z, hg₀, (val_containsLoan_substSymB σ_new σ_old ℓ z) ▸ hc⟩
      · rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
        simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan,
          RegionAbs.substSymB, Bool.or_eq_true, List.any_eq_true, List.mem_map] at hc
        refine .inr ⟨A, hA, ?_⟩
        simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan,
          Bool.or_eq_true, List.any_eq_true]
        rcases hc with ⟨_, ⟨z, hz, rfl⟩, hc⟩ | ⟨_, ⟨p, hp, rfl⟩, hc⟩
        · exact .inl ⟨z, hz, (val_containsLoan_substSymB σ_new σ_old ℓ z) ▸ hc⟩
        · refine .inr ⟨p, hp, ?_⟩
          cases p <;> simp_all [AbsProj.substSymB, AbsProj.containsLoan]
    · rintro (⟨id, z, hg₀, hc⟩ | ⟨A, hA, hc⟩)
      · exact .inl ⟨id, z.substSymB σ_new σ_old, by rw [State.substSymB_apply, hg₀]; rfl,
          (val_containsLoan_substSymB σ_new σ_old ℓ z).trans hc⟩
      · refine .inr ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, ?_⟩
        simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan,
          RegionAbs.substSymB, Bool.or_eq_true, List.any_eq_true, List.mem_map] at hc ⊢
        rcases hc with ⟨z, hz, hc⟩ | ⟨p, hp, hc⟩
        · exact .inl ⟨_, ⟨z, hz, rfl⟩, (val_containsLoan_substSymB σ_new σ_old ℓ z).trans hc⟩
        · refine .inr ⟨_, ⟨p, hp, rfl⟩, ?_⟩
          cases p <;> simp_all [AbsProj.substSymB, AbsProj.containsLoan]
  have hclm_eq : ∀ ℓ, Ω_r.containsLoanMut ℓ ↔ Ω_l.containsLoanMut ℓ := by
    intro ℓ; constructor
    · rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
        rcases hg with ⟨z, hg₀, rfl⟩
        exact .inl ⟨id, z, hg₀, (val_containsLoanMut_substSymB σ_new σ_old ℓ z) ▸ hc⟩
      · rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
        simp only [RegionAbs.containsLoanMut, RegionAbs.substSymB, List.any_eq_true, List.mem_map] at hc
        rcases hc with ⟨_, ⟨z, hz, rfl⟩, hc⟩
        exact .inr ⟨A, hA, List.any_eq_true.mpr ⟨z, hz, (val_containsLoanMut_substSymB σ_new σ_old ℓ z) ▸ hc⟩⟩
    · rintro (⟨id, z, hg₀, hc⟩ | ⟨A, hA, hc⟩)
      · exact .inl ⟨id, z.substSymB σ_new σ_old, by rw [State.substSymB_apply, hg₀]; rfl,
          (val_containsLoanMut_substSymB σ_new σ_old ℓ z).trans hc⟩
      · refine .inr ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, ?_⟩
        simp only [RegionAbs.containsLoanMut, RegionAbs.substSymB, List.any_eq_true, List.mem_map] at hc ⊢
        rcases hc with ⟨z, hz, hc⟩
        exact ⟨_, ⟨z, hz, rfl⟩, (val_containsLoanMut_substSymB σ_new σ_old ℓ z).trans hc⟩
  have hcb_eq : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → Ω_r.containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id, z, hg₀, hc⟩ | ⟨A, hA, hc⟩)
    · exact .inl ⟨id, z.substSymB σ_new σ_old, by rw [State.substSymB_apply, hg₀]; rfl,
        (val_containsBorrowShrRes_substSymB σ_new σ_old ℓ z).trans hc⟩
    · refine .inr ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, ?_⟩
      simp only [RegionAbs.containsBorrowShrRes, RegionAbs.substSymB, List.any_eq_true, List.mem_map] at hc ⊢
      rcases hc with ⟨z, hz, hc⟩
      exact ⟨_, ⟨z, hz, rfl⟩, (val_containsBorrowShrRes_substSymB σ_new σ_old ℓ z).trans hc⟩
  have hpin' : ExtSymCtxPin S_sym_ext S_sym' Ω_r := by
    intro σ_ext sr hs
    obtain ⟨⟨A, hA, τ_A, R_A, hp⟩, hnl, hnv, hss⟩ := hpin σ_ext sr hs
    have hne_new : σ_ext ≠ σ_new := fun he => by
      subst he
      exact hfresh (.inr ⟨A, hA, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨.projBorrows σ_ext τ_A R_A, hp, by simp [AbsProj.containsSym]⟩⟩)
    have hne_old : σ_ext ≠ σ_old := fun he => by
      subst he; exact hnv (State.containsValsSym_of_hasValsSym_true hvals)
    have hcs_sub : ∀ {v : Val}, (v.substSymB σ_new σ_old).containsSym σ_ext = Bool.true →
        v.containsSym σ_ext = Bool.true := fun {v} hc => by
      induction v with
      | sym _ _ => exact hc
      | symB σ' _ =>
        simp only [Val.substSymB] at hc; split at hc
        · simp only [Val.containsSym, beq_iff_eq] at hc; exact False.elim (hne_new hc)
        · exact hc
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simpa [Val.substSymB, Val.containsSym] using ih (by simpa [Val.substSymB, Val.containsSym] using hc)
      | pair _ _ ihl ihr =>
        simp only [Val.substSymB, Val.containsSym, Bool.or_eq_true] at hc ⊢
        rcases hc with h | h
        · exact .inl (ihl h)
        · exact .inr (ihr h)
      | _ => simp [Val.substSymB, Val.containsSym] at hc
    refine ⟨⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, τ_A, R_A, ?_⟩, ?_, ?_, ?_⟩
    · refine List.mem_map.mpr ⟨.projBorrows σ_ext τ_A R_A, hp, ?_⟩
      simp [AbsProj.substSymB, beq_false_of_ne hne_old]
    · intro B hB p hpB hpl heq
      rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      rcases List.mem_map.mp hpB with ⟨p₀, hp₀, rfl⟩
      have hpl₀ : p₀.isProjLoans = Bool.true := by cases p₀ <;> exact hpl
      cases p₀ with
      | projLoans σ₀ τ₀ R₀ =>
        simp only [AbsProj.substSymB, AbsProj.symId] at heq
        split at heq
        · exact hne_new heq.symm
        · exact hnl B₀ hB₀ _ hp₀ hpl₀ heq
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        simp [AbsProj.isProjLoans] at hpl₀
    · rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
        rcases hg with ⟨z, hg₀, rfl⟩
        exact hnv (.inl ⟨id, z, hg₀, hcs_sub hc⟩)
      · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        simp only [RegionAbs.substSymB, RegionAbs.containsValsSym, List.any_eq_true, List.mem_map] at hc
        rcases hc with ⟨_, ⟨z, hz, rfl⟩, hcz⟩
        exact hnv (.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨z, hz, hcs_sub hcz⟩⟩)
    · simp [S_sym', hne_new, hss]
  isplitl []; · ipureintro; exact hwf'
  iexists L, S, S_sym', uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hpin'
  isplitl []
  · ipureintro
    refine ⟨?_, hsb_nd', hsb_dom', hproj_dom', hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
      ?_, ?_, ?_, fun ℓ hs => by rw [hfold_env, hfold_abs] at hs; exact hS ℓ hs, ?_, ?_, ?_, hS_ext⟩
    · simpa [Ω_r, State.substSymB, List.map_map, Function.comp_def, RegionAbs.substSymB] using hnd
    · intro ℓ ⟨id, w, hg, hcw⟩
      rw [hfold_env, hfold_abs, hfold_loan]
      rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
      rcases hg with ⟨z, hg₀, rfl⟩
      rw [val_containsLoanShr_substSymB] at hcw
      exact hshr_e ℓ ⟨id, z, hg₀, hcw⟩
    · intro ℓ B hB hc
      rw [hfold_env, hfold_abs]
      rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
      rw [regionAbs_containsLoanShr_substSymB] at hc
      exact hshr_a ℓ A hA hc
    · intro ℓ q hq
      obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
      exact ⟨hcb_eq ℓ hbor, fun hc => hnoc ((hclshr_eq ℓ).mp hc), by rw [hfold_env, hfold_abs]; exact hft⟩
    · intro ℓ v_shr' hf'
      rw [findSharedLoanVal?_substSymB hwf.uniqueLoanShr hwf'.uniqueLoanShr,
        Option.map_eq_some_iff] at hf'
      rcases hf' with ⟨v_shr, hf, rfl⟩
      obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr hf
      have hns_v : v_shr.containsSym σ_new = Bool.false := by
        cases hc : v_shr.containsSym σ_new
        · rfl
        · exfalso; exact hfresh (EnvStateITree.containsSym_of_findSharedLoanVal? hf hc)
      exact ⟨u_pl, hv_s, hSℓ, hns_u,
        valMatchesLLBCShr_substSymB hns_v hρ_ne hρ_some (fun σ hne _ => hS_sym_eq σ hne) hm⟩
    · intro ℓ u_pl hv_s hq hs
      obtain ⟨w_s, hfw, hew⟩ := hagree ℓ u_pl hv_s hq hs
      have hns_w : w_s.containsSym σ_new = Bool.false := by
        cases hc : w_s.containsSym σ_new
        · rfl
        · exfalso; exact hfresh (EnvStateITree.containsSym_of_findSharedLoanVal? hfw hc)
      refine ⟨w_s.substSymB σ_new σ_old, ?_,
        evalValData_substSymB hfresh hwf.uniqueLoanShr hwf'.uniqueLoanShr hρ_ne hρ_some hns_w hew⟩
      rw [findSharedLoanVal?_substSymB hwf.uniqueLoanShr hwf'.uniqueLoanShr, hfw]; rfl
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heq⟩ := hL_ext ℓ ℓ_pl hLe
      exact ⟨(hcl_eq ℓ).mpr hcl, fun h => hnshr ((hclshr_eq ℓ).mp h), fun h => hnmut ((hclm_eq ℓ).mp h), heq⟩
  · isplitl [Henv]
    · rw [show Ω_r.env = Iris.Std.PartialMap.map (Val.substSymB σ_new σ_old) Ω_l.env from rfl,
        BI.BigSepM.bigSepM_map]
      iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} hget => ?_) $$ Henv
      have hns_v : v.containsSym σ_new = Bool.false :=
        val_containsSym_false_of_fresh hfresh (show Ω_l id = some v from hget)
      iintro Hid
      icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, %⟨hvar, hno_r, hbot⟩, Hpt, Hov⟩
      iapply (OwnIdEntry_equiv id (v.substSymB σ_new σ_old)).mpr
      iexists v_llbc, hv
      isplitl []
      · ipureintro
        refine ⟨hvar, ?_, ?_⟩
        · intro hnone
          rw [valHasNoBorrowMutAndLoans_substSymB]
          exact hno_r hnone
        · intro hnb
          rw [isBot_substSymB] at hnb
          rw [hρ_id id]
          exact hbot hnb
      · iframe Hpt
        iapply (ownValLoanFrac_substSymB hns_v hρ_ne hρ_some (fun σ hne _ => hS_sym_eq σ hne))
        iexact Hov
    · isplitl [Habs]
      · dsimp only [OwnAbsList, Ω_r, State.substSymB]; rw [BI.BigSepL.bigSepL_map]
        iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ A =>
            OwnAbsEntry γt E L S S_sym ρ (fracsReq A.absId) (fracsOut A.absId) A)
          (fun {_ A} hmem => ?_)) $$ Habs
        have hmemA : A ∈ Ω_l.abs := List.mem_of_getElem? hmem
        have hproj_symeq : ∀ σ, RegionAbs.containsProjsSym σ A = Bool.true →
            S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ := by
          intro σ hc
          have hne : σ ≠ σ_new := fun he => by
            subst he
            exact hfresh (.inr ⟨A, hmemA, by simp [RegionAbs.containsSym, hc]⟩)
          exact hS_sym_eq σ hne
        rw [show (A.substSymB σ_new σ_old).absId = A.absId from rfl]
        iintro HA
        iapply (OwnAbsEntry.congr_env (ρ := ρ) (ρ' := ρ') (A := A.substSymB σ_new σ_old) (hρ_back A.absId))
        iapply (OwnAbsEntry.substSymB hproj_symeq)
        iexact HA
      · isplitl [Hpool]
        · iexact Hpool
        · iapply (symRawShrBagOf_perm hsb_perm).mpr
          exact symRawShrBagOf_map_substSymB fun σ hs => hS_sym_eq σ fun he => hσ_not_mem_sb (he ▸ hs)

theorem stateRel_substSymB_sound {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {σ_new σ_old : SymId}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ) (hbound : Ω_l.containsSym σ_old = Bool.true)
    (hfresh : Ω_l.FreshSym σ_new) (hvals : Ω_l.hasValsSym σ_old = Bool.true) :
    ⊢ OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (match ρ.getVar (.sym σ_old) with
          | some dv => k_r (ρ.setVar (.sym σ_new) dv)
          | none => k_r ρ) Φ -∗
      ∃ ρ', ⌜ReorgWF (Ω_l.substSymB σ_new σ_old) ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_l.substSymB σ_new σ_old) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ := by
  iintro Hst Hwp
  icases (stateRel_substSymB_frame hwf hbound hfresh hvals) $$ Hst with ⟨%hwf', Hst'⟩
  iexists (match ρ.getVar (.sym σ_old) with
    | some dv => ρ.setVar (.sym σ_new) dv
    | none => ρ)
  isplitl []; · ipureintro; exact hwf'
  iframe Hst'
  irevert Hwp
  cases ρ.getVar (.sym σ_old) <;> (iintro Hwp; iexact Hwp)

end StateRelSubstSymB

/-! ## Section 3: `ToAbs.symB`, `MergeAbs` Projector Cancellation, & `toSymbolicWithBorrows` Soundness -/

/-! ### 3a. `ToAbs.symB` Soundness Helpers -/

section StateRelToAbsSymB

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Residual resource for forgetting a `.symB σ τ` value into `projBorrows` projections:
    keeps `ℓ_pl ↦mut[γt] v_in` at `.refMut` nodes and `adtForgetBackVal` `adtProj` atoms at `.adt` nodes. -/
def symBForgetRes (γt : LLBC.ThreadId) : Ty → LLBC.Val → IProp GF
  | .pair τ₀ τ₁, .pair v₀ v₁ => iprop(symBForgetRes γt τ₀ v₀ ∗ symBForgetRes γt τ₁ v₁)
  | .sum τ₀ _, .left v₀ _ => symBForgetRes γt τ₀ v₀
  | .sum _ τ₁, .right v₁ _ => symBForgetRes γt τ₁ v₁
  | .refMut _ _, .borrowMut ℓ_pl v_in => iprop(ℓ_pl ↦mut[γt] v_in)
  | .adt _, .adt s_llbc mv ownAux _ =>
      let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
      iprop([∗list] idx ∈ List.range s_llbc.regionArgs.length,
        entry.adtProj idx γt (entry.projKeyOf mv ownAux) (LLBC.adtForgetBackVal s_llbc idx))
  | _, _ => iprop(emp)

private theorem ownValCellsNoAddr_symBForget {E : CoPset} {γt : LLBC.ThreadId}
    {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (hfor : τ.isFlatSymForget = Bool.true)
    (hmatch : SymTyMatchesOwn τ v_llbc hv) :
    LLBC.Iris.ownValCellsNoAddr (GF := GF) γt v_llbc ={E}=∗ symBForgetRes γt τ v_llbc := by
  induction hmatch with
  | bool _ | int _ | unit | rawPtr _ _ _ | ref _ =>
    dsimp only [symBForgetRes]; iintro _; imodintro; ipureintro; trivial
  | unsafeCell _ _ _ => simp [Ty.isFlatSymForget] at hfor
  | refMut _ _ _ _ _ _ =>
    dsimp only [LLBC.Iris.ownValCellsNoAddr, symBForgetRes, LLBC.Iris.mutLoanTok]
    iintro H; imodintro; iexact H
  | @adt s s_llbc mv ownAux vs heq _ hlen _ =>
    dsimp only [LLBC.Iris.ownValCellsNoAddr, symBForgetRes]
    iintro ⟨_, Hown⟩
    let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
    imod entry.hForget hsub $$ Hown with Hprojs
    imodintro
    iapply (BI.BigSepL.bigSepL_mono fun {k idx} _ => ?_) $$ Hprojs
    rw [entry.hForgetVal idx mv]
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.isFlatSymForget, Bool.and_eq_true] at hfor
    dsimp only [LLBC.Iris.ownValCellsNoAddr, symBForgetRes]
    iintro ⟨H₀, H₁⟩
    imod ih₀ hfor.1 $$ H₀ with H₀'
    imod ih₁ hfor.2 $$ H₁ with H₁'
    imodintro; iframe H₀' H₁'
  | left _ _ ih =>
    simp only [Ty.isFlatSymForget, Bool.and_eq_true] at hfor
    dsimp only [LLBC.Iris.ownValCellsNoAddr, symBForgetRes]
    exact ih hfor.1
  | right _ _ ih =>
    simp only [Ty.isFlatSymForget, Bool.and_eq_true] at hfor
    dsimp only [LLBC.Iris.ownValCellsNoAddr, symBForgetRes]
    exact ih hfor.2

private theorem bigSepL_sep_merge {α : Type} {P Q : α → IProp GF} (xs : List α) :
    ([∗list] x ∈ xs, P x) ∗ ([∗list] x ∈ xs, Q x) ⊢ [∗list] x ∈ xs, P x ∗ Q x := by
  induction xs with
  | nil => iintro ⟨_, _⟩; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons x xs ih =>
    iintro ⟨Hp, Hq⟩
    icases BI.BigSepL.bigSepL_cons.mp $$ Hp with ⟨Hx, Hpxs⟩
    icases BI.BigSepL.bigSepL_cons.mp $$ Hq with ⟨Hy, Hqxs⟩
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hx Hy]; · iframe Hx Hy
    · iapply ih; iframe Hpxs Hqxs

private theorem bigSepL_sep_split {α : Type} {P Q : α → IProp GF} (xs : List α) :
    ([∗list] x ∈ xs, P x ∗ Q x) ⊢ ([∗list] x ∈ xs, P x) ∗ ([∗list] x ∈ xs, Q x) := by
  induction xs with
  | nil =>
    iintro _
    isplitl [] <;> (iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
  | cons x xs ih =>
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨⟨Hx, Hy⟩, Hxs⟩
    icases ih $$ Hxs with ⟨Hpxs, Hqxs⟩
    isplitl [Hx Hpxs]
    · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hx Hpxs
    · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hy Hqxs

private theorem list_erase_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    ∃ rem, ys.Perm (xs ++ rem) := by
  induction xs generalizing ys with
  | nil => exact ⟨ys, .rfl⟩
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx_mem : x ∈ ys := hsub x List.mem_cons_self
    have hperm_x := List.perm_cons_erase hx_mem
    have hsub' : ∀ y ∈ xs, y ∈ ys.erase x := fun y hy => by
      have hne : y ≠ x := fun he => hnd.1 (he ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem _ hy))
    obtain ⟨rem, hperm_rem⟩ := ih hnd.2 hsub'
    exact ⟨rem, hperm_x.trans (hperm_rem.cons x)⟩

private theorem bigSepL_nodup_subset {α : Type} [DecidableEq α] {P : α → IProp GF}
    {xs ys : List α} (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    ([∗list] y ∈ ys, P y) ⊢ [∗list] x ∈ xs, P x := by
  obtain ⟨rem, hperm⟩ := list_erase_subset hnd hsub
  iintro H
  ihave H' : ([∗list] y ∈ xs ++ rem, P y) $$ [H]
  · iapply (BI.BigSepL.bigSepL_perm hperm).mp; iexact H
  icases BI.BigSepL.bigSepL_append.mp $$ H' with ⟨Hxs, _⟩
  iexact Hxs

private theorem bigSepL_emp_intro {α : Type} (xs : List α) :
    (emp : IProp GF) ⊢ [∗list] _x ∈ xs, emp := by
  induction xs with
  | nil => iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons _ _ ih =>
    iintro H
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl []; · ipureintro; trivial
    · iapply ih; iexact H

private theorem symShrTokMatch_take {shr : ShrList} {l₀ l₁ : List (LLBC.Loan × Ty × DataVal)}
    (h : SymShrTokMatch shr (l₀ ++ l₁)) : SymShrTokMatch (shr.take l₀.length) l₀ := by
  induction l₀ generalizing shr with
  | nil => simp [SymShrTokMatch]
  | cons x xs ih =>
    cases shr with
    | nil => cases h
    | cons s ss =>
      cases h with | cons hs hrest =>
      exact .cons hs (ih hrest)

private theorem symShrTokMatch_drop {shr : ShrList} {l₀ l₁ : List (LLBC.Loan × Ty × DataVal)}
    (h : SymShrTokMatch shr (l₀ ++ l₁)) : SymShrTokMatch (shr.drop l₀.length) l₁ := by
  induction l₀ generalizing shr with
  | nil => simpa using h
  | cons x xs ih =>
    cases shr with
    | nil => cases h
    | cons s ss =>
      cases h with | cons _ hrest =>
      exact ih hrest

private theorem adtBackIdxs_nodup_and_mem {rs : List RegionVar} (hrs : rs.Nodup) (s : LLBC.AdtSpec) :
    (rs.flatMap fun r => adtShrBackIdxs [r] s ++ adtMutBackIdxs [r] s).Nodup ∧
    ∀ idx ∈ rs.flatMap fun r => adtShrBackIdxs [r] s ++ adtMutBackIdxs [r] s,
      idx ∈ List.range s.regionArgs.length := by
  have hshr_mem : ∀ r idx, idx ∈ adtShrBackIdxs [r] s →
      idx < s.regionArgs.length ∧ s.regionArgs[idx]? = some r ∧ s.regionBackModels[idx]? = some none := by
    intro r idx hm
    simp only [adtShrBackIdxs, List.mem_filter, List.mem_range] at hm
    rcases hm with ⟨hlt, hcond⟩
    cases hr : s.regionArgs[idx]? with
    | none => simp [hr] at hcond
    | some ρ =>
      cases hb : s.regionBackModels[idx]? with
      | none => simp [hr, hb] at hcond
      | some o =>
        cases o with
        | some _ => simp [hr, hb] at hcond
        | none =>
          simp [hr, hb] at hcond
          exact ⟨hlt, hcond ▸ rfl, rfl⟩
  have hmut_mem : ∀ r idx, idx ∈ adtMutBackIdxs [r] s →
      idx < s.regionArgs.length ∧ s.regionArgs[idx]? = some r ∧
        ∃ m, s.regionBackModels[idx]? = some (some m) := by
    intro r idx hm
    simp only [adtMutBackIdxs, List.mem_filter, List.mem_range] at hm
    rcases hm with ⟨hlt, hcond⟩
    cases hr : s.regionArgs[idx]? with
    | none => simp [hr] at hcond
    | some ρ =>
      cases hb : s.regionBackModels[idx]? with
      | none => simp [hr, hb] at hcond
      | some o =>
        cases o with
        | none => simp [hr, hb] at hcond
        | some m =>
          simp [hr, hb] at hcond
          exact ⟨hlt, hcond ▸ rfl, m, rfl⟩
  refine ⟨?_, fun idx hm => ?_⟩
  · induction rs with
    | nil => exact List.nodup_nil
    | cons r rs ih =>
      rw [List.nodup_cons] at hrs
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hrs.2, fun x hx y hy he => ?_⟩
      · rw [List.nodup_append]
        refine ⟨List.nodup_range.filter _, List.nodup_range.filter _, fun x hx y hy he => ?_⟩
        subst he
        have ⟨_, _, h1⟩ := hshr_mem r x hx
        have ⟨_, _, m, h2⟩ := hmut_mem r x hy
        rw [h1] at h2; cases h2
      · subst he
        have hx_r : s.regionArgs[x]? = some r := by
          rcases List.mem_append.mp hx with h | h
          · exact (hshr_mem r x h).2.1
          · exact (hmut_mem r x h).2.1
        rcases List.mem_flatMap.mp hy with ⟨r', hr', hy'⟩
        have hy_r' : s.regionArgs[x]? = some r' := by
          rcases List.mem_append.mp hy' with h | h
          · exact (hshr_mem r' x h).2.1
          · exact (hmut_mem r' x h).2.1
        rw [hx_r] at hy_r'; cases hy_r'
        exact hrs.1 hr'
  · rcases List.mem_flatMap.mp hm with ⟨r, _, hr⟩
    rw [List.mem_range]
    rcases List.mem_append.mp hr with h | h
    · exact (hshr_mem r idx h).1
    · exact (hmut_mem r idx h).1

private theorem peelAdtGB_append_snoc (xs : List Nat) (i : Nat) (gb₀ gb₁ : DataVal)
    (hne : xs ≠ []) :
    peelAdtGB (xs ++ [i]) (.pair gb₀ gb₁) =
      (peelAdtGB xs gb₀).map (fun l => l ++ [(i, gb₁)]) := by
  cases xs with
  | nil => contradiction
  | cons a l =>
    dsimp only [peelAdtGB]
    have hrev_cons : ((a :: l) ++ [i]).reverse = i :: (a :: l).reverse := by simp
    rw [hrev_cons]
    have hrev_ne : (a :: l).reverse ≠ [] := by simp
    cases hrv : (a :: l).reverse with
    | nil => exact False.elim (hrev_ne hrv)
    | cons b bs => rfl

private theorem giveBackDataTyList?_none_of_noBorrows (R : List RegionVar) :
    (∀ τs : LLBC.TyList, τs.hasBorrows = Bool.false → giveBackDataTyList? R τs = none) ∧
    (∀ s : LLBC.AdtSpec, s.hasBorrows = Bool.false → combineAdtBackTys R s = none) ∧
    (∀ τ : LLBC.Ty, τ.hasBorrows = Bool.false → giveBackDataTyLLBC? R τ = none) := by
  let P1 : LLBC.TyList → Prop := fun τs => τs.hasBorrows = Bool.false → giveBackDataTyList? R τs = none
  let P2 : LLBC.AdtSpec → Prop := fun s => s.hasBorrows = Bool.false → combineAdtBackTys R s = none
  let P3 : LLBC.Ty → Prop := fun τ => τ.hasBorrows = Bool.false → giveBackDataTyLLBC? R τ = none
  have mk1 := @LLBC.TyList.rec P1 P2 P3
      (fun _ => rfl)
      (fun hd tl ih_hd ih_tl h => by
        simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
        simp [giveBackDataTyList?, ih_hd h.1, ih_tl h.2, combinePairBackTy])
      (fun name args szm1 m f rs bms ih_args h => by
        simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
        have hrs : rs = [] := List.isEmpty_iff.mp h.1
        subst hrs
        simp [combineAdtBackTys, ih_args h.2, combinePairBackTy])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ ih₀ ih₁ h => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        simp [giveBackDataTyLLBC?, ih₀ h.1, ih₁ h.2, combinePairBackTy])
      (fun _ _ ih₀ ih₁ h => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        simp [giveBackDataTyLLBC?, ih₀ h.1, ih₁ h.2])
      (fun _ _ _ h => by simp [LLBC.Ty.hasBorrows] at h)
      (fun _ _ _ h => by simp [LLBC.Ty.hasBorrows] at h)
      (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun _ ih h => ih h)
  have mk2 := @LLBC.AdtSpec.rec P1 P2 P3
      (fun _ => rfl)
      (fun hd tl ih_hd ih_tl h => by
        simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
        simp [giveBackDataTyList?, ih_hd h.1, ih_tl h.2, combinePairBackTy])
      (fun name args szm1 m f rs bms ih_args h => by
        simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
        have hrs : rs = [] := List.isEmpty_iff.mp h.1
        subst hrs
        simp [combineAdtBackTys, ih_args h.2, combinePairBackTy])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ ih₀ ih₁ h => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        simp [giveBackDataTyLLBC?, ih₀ h.1, ih₁ h.2, combinePairBackTy])
      (fun _ _ ih₀ ih₁ h => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        simp [giveBackDataTyLLBC?, ih₀ h.1, ih₁ h.2])
      (fun _ _ _ h => by simp [LLBC.Ty.hasBorrows] at h)
      (fun _ _ _ h => by simp [LLBC.Ty.hasBorrows] at h)
      (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun _ ih h => ih h)
  have mk3 := @LLBC.Ty.rec P1 P2 P3
      (fun _ => rfl)
      (fun hd tl ih_hd ih_tl h => by
        simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
        simp [giveBackDataTyList?, ih_hd h.1, ih_tl h.2, combinePairBackTy])
      (fun name args szm1 m f rs bms ih_args h => by
        simp only [LLBC.AdtSpec.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
        have hrs : rs = [] := List.isEmpty_iff.mp h.1
        subst hrs
        simp [combineAdtBackTys, ih_args h.2, combinePairBackTy])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ ih₀ ih₁ h => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        simp [giveBackDataTyLLBC?, ih₀ h.1, ih₁ h.2, combinePairBackTy])
      (fun _ _ ih₀ ih₁ h => by
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        simp [giveBackDataTyLLBC?, ih₀ h.1, ih₁ h.2])
      (fun _ _ _ h => by simp [LLBC.Ty.hasBorrows] at h)
      (fun _ _ _ h => by simp [LLBC.Ty.hasBorrows] at h)
      (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun _ ih h => ih h)
  exact ⟨mk1, mk2, mk3⟩

private theorem adt_combineAdtBackTys_peel (r : RegionVar) (s : LLBC.AdtSpec)
    (hnb : s.typeArgs.hasBorrows = Bool.false) :
    (combineAdtBackTys [r] s = none ∧ adtMutBackIdxs [r] s = []) ∨
    (∃ dty, combineAdtBackTys [r] s = some dty ∧
      (adtMutBackIdxs [r] s).isEmpty = Bool.false ∧
      peelAdtGB (adtMutBackIdxs [r] s) (defaultValOfDataTy dty) =
        some ((adtMutBackIdxs [r] s).map fun idx => (idx, LLBC.adtForgetBackVal s idx))) := by
  cases s with | mk name args szm1 model flags rs bms =>
  have hargs : giveBackDataTyList? [r] args = none :=
    (giveBackDataTyList?_none_of_noBorrows [r]).1 args hnb
  dsimp only [combineAdtBackTys]
  rw [hargs]
  have hcomb_none : ∀ o : Option DataTy, combinePairBackTy o none = o := fun o => by cases o <;> rfl
  let f : Nat → Option (Nat × DataTy) := fun idx =>
    match rs[idx]?, bms[idx]? with
    | some ρ, some (some m) =>
      if [r].contains ρ then some (idx, LLBC.modelTyToBackDataTy name m) else none
    | _, _ => none
  let items := (List.range rs.length).filterMap f
  have hitems_fst : items.map Prod.fst = adtMutBackIdxs [r] (.mk name args szm1 model flags rs bms) := by
    dsimp only [items, adtMutBackIdxs]
    have hgen : ∀ l : List Nat, (l.filterMap f).map Prod.fst = l.filter fun idx =>
        match rs[idx]?, bms[idx]? with
        | some ρ, some (some _) => [r].contains ρ
        | _, _ => Bool.false := fun l => by
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.filterMap_cons, List.filter_cons]
        dsimp only [f]
        cases hr : rs[i]? <;> cases hb : bms[i]?
        · exact ih
        · exact ih
        · exact ih
        case some.some ρ bm =>
          cases bm with
          | none => exact ih
          | some m =>
            by_cases hc : ρ = r
            · have hc1 : ([r].contains ρ) = true := by simp [hc]
              simp only [hc1, ↓reduceIte, List.map_cons]
              exact congrArg (i :: ·) ih
            · have hc1 : ([r].contains ρ) = false := by simp [hc]
              simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              exact ih
    exact hgen (List.range rs.length)
  have hzip_eq : (rs.zip bms).foldl (fun acc x =>
      match x.snd with
      | some m => if [r].contains x.fst then combinePairBackTy acc (some (LLBC.modelTyToBackDataTy name m)) else acc
      | none => acc) none =
      items.foldl (fun acc p => combinePairBackTy acc (some p.2)) none := by
    have hzip_left_le : ∀ {α β : Type} (l₁ : List α) (x : α) (l₂ : List β),
        l₂.length ≤ l₁.length → (l₁ ++ [x]).zip l₂ = l₁.zip l₂ := fun {α β} l₁ x l₂ hle => by
      induction l₁ generalizing l₂ with
      | nil => cases l₂ with | nil => rfl | cons _ _ => simp at hle
      | cons a xs ih =>
        cases l₂ with
        | nil => rfl
        | cons b bs =>
          change (a :: (xs ++ [x])).zip (b :: bs) = (a :: xs).zip (b :: bs)
          simp only [List.zip_cons_cons]
          congr 1; exact ih bs (Nat.succ_le_succ_iff.mp hle)
    have hgen : ∀ (n : Nat) (acc : Option DataTy), n ≤ rs.length →
        ((rs.take n).zip (bms.take n)).foldl (fun acc x =>
          match x.snd with
          | some m => if [r].contains x.fst then combinePairBackTy acc (some (LLBC.modelTyToBackDataTy name m)) else acc
          | none => acc) acc =
        ((List.range n).filterMap f).foldl (fun acc p => combinePairBackTy acc (some p.2)) acc := by
      intro n acc hn
      induction n generalizing acc with
      | zero => simp
      | succ n ih =>
        have hlt : n < rs.length := hn
        rw [List.range_succ, List.filterMap_append, List.foldl_append]
        rw [List.take_succ_eq_append_getElem hlt]
        cases hb : bms[n]? with
        | none =>
          have hlen_b : bms.length ≤ n := by
            rcases Nat.lt_or_ge n bms.length with hlt_b | hlen_b
            · simp [List.getElem?_eq_getElem hlt_b] at hb
            · exact hlen_b
          have htb1 : bms.take (n + 1) = bms.take n := by
            rw [List.take_of_length_le (Nat.le_trans hlen_b (Nat.le_succ n)),
                List.take_of_length_le hlen_b]
          have hzip_nil : ((rs.take n ++ [rs[n]]).zip (bms.take n)) = (rs.take n).zip (bms.take n) :=
            hzip_left_le _ _ _ (by simp [List.length_take]; omega)
          rw [htb1, hzip_nil, ih acc (Nat.le_of_lt hlt)]
          simp [f, List.getElem?_eq_getElem hlt, hb]
        | some bm =>
          have hnb' : n < bms.length := (List.getElem?_eq_some_iff.mp hb).1
          have hb_get : bms[n] = bm := (List.getElem?_eq_some_iff.mp hb).2
          rw [List.take_succ_eq_append_getElem hnb', hb_get]
          have hlen_eq : (rs.take n).length = (bms.take n).length := by
            simp [List.length_take]; omega
          rw [List.zip_append hlen_eq, List.foldl_append, ih acc (Nat.le_of_lt hlt)]
          dsimp only [List.zip, List.zipWith, List.foldl, List.filterMap, f]
          rw [List.getElem?_eq_getElem hlt, hb]
          cases bm with
          | none => simp
          | some m =>
            by_cases hc : rs[n] = r <;> simp [hc]
    have htop := hgen rs.length none (Nat.le_refl _)
    rw [List.take_length] at htop
    have hzip_take : (rs.zip (bms.take rs.length)) = rs.zip bms := by
      have hgen_z : ∀ (l₁ : List RegionVar) (l₂ : List (Option LLBC.ModelTy)),
          l₁.zip (l₂.take l₁.length) = l₁.zip l₂ := fun l₁ l₂ => by
        induction l₁ generalizing l₂ with
        | nil => simp
        | cons _ _ ih => cases l₂ <;> simp [ih]
      exact hgen_z rs bms
    rw [hzip_take] at htop
    exact htop
  erw [hzip_eq]
  have hitems_val : ∀ p ∈ items, defaultValOfDataTy p.2 =
      LLBC.adtForgetBackVal (.mk name args szm1 model flags rs bms) p.1 := by
    intro p hp
    rcases List.mem_filterMap.mp hp with ⟨idx, _, hf⟩
    dsimp only [f] at hf
    cases hr : rs[idx]? with
    | none => simp [hr] at hf
    | some ρ =>
      cases hb : bms[idx]? with
      | none => simp [hr, hb] at hf
      | some bm =>
        cases bm with
        | none => simp [hr, hb] at hf
        | some m =>
          simp only [hr, hb] at hf
          by_cases hc : ρ = r
          · simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq, hc,
              ↓reduceIte, Option.some.injEq] at hf
            subst hf
            simp [LLBC.adtForgetBackVal, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.name, hb]
          · simp [hc] at hf
  cases h_empty : items.isEmpty with
  | true =>
    have hnil : items = [] := List.isEmpty_iff.mp h_empty
    rw [← hitems_fst, hnil]
    exact .inl ⟨rfl, rfl⟩
  | false =>
    have hne : items ≠ [] := fun he => by rw [he] at h_empty; cases h_empty
    have hpeel_rev : ∀ (rev : List (Nat × DataTy)), rev ≠ [] →
        ∃ dty, rev.reverse.foldl (fun acc p => combinePairBackTy acc (some p.2)) none = some dty ∧
          peelAdtGB (rev.reverse.map Prod.fst) (defaultValOfDataTy dty) =
            some (rev.reverse.map fun p => (p.1, defaultValOfDataTy p.2)) := fun rev hrev => by
      induction rev with
      | nil => contradiction
      | cons p qs ih =>
        rw [List.reverse_cons, List.foldl_append]
        by_cases hq : qs = []
        · subst hq
          dsimp only [List.reverse_nil, List.nil_append, List.foldl, List.map_cons,
            List.map_nil, combinePairBackTy]
          exact ⟨p.2, rfl, rfl⟩
        · obtain ⟨dy, hdy, hpy⟩ := ih hq
          rw [hdy]
          dsimp only [List.foldl, combinePairBackTy, defaultValOfDataTy]
          refine ⟨.pair dy p.2, rfl, ?_⟩
          rw [List.map_append, List.map_cons, List.map_nil]
          have hne_fst : qs.reverse.map Prod.fst ≠ [] := fun he => hq (by
            have := List.map_eq_nil_iff.mp he; exact List.reverse_eq_nil_iff.mp this)
          change peelAdtGB (List.map Prod.fst qs.reverse ++ [p.fst])
              ((defaultValOfDataTy dy).pair (defaultValOfDataTy p.snd)) = _
          rw [peelAdtGB_append_snoc (qs.reverse.map Prod.fst) p.1
                (defaultValOfDataTy dy) (defaultValOfDataTy p.2) hne_fst, hpy]
          simp [List.map_append]
    have hpeel := hpeel_rev items.reverse (fun he => hne (List.reverse_eq_nil_iff.mp he))
    rw [List.reverse_reverse] at hpeel
    obtain ⟨dty, hdty, hpeel_eq⟩ := hpeel
    rw [hdty, hcomb_none]
    refine .inr ⟨dty, rfl, by rw [← hitems_fst]; simp [hne], ?_⟩
    rw [← hitems_fst, hpeel_eq]
    congr 1
    rw [List.map_map]
    exact List.map_congr_left fun p hp => by simp [hitems_val p hp]

private theorem projResMut_unit_of_giveBackDataTy?_none {γt : LLBC.ThreadId}
    {r : RegionVar} {τ : Ty} (v : LLBC.Val)
    (hfor : τ.isFlatSymForget = Bool.true) (h : giveBackDataTy? [r] τ = none) :
    (emp : IProp GF) ⊢ ProjResMut γt [r] τ v (.lit .unit) := by
  induction τ generalizing v with
  | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ =>
    dsimp only [ProjResMut]; iintro _; ipureintro; rfl
  | refMut ρ τ₀ =>
    dsimp only [giveBackDataTy?] at h
    have hR : ([r].contains ρ) = Bool.false := by cases hc : [r].contains ρ <;> simp_all
    dsimp only [ProjResMut]; simp only [hR, Bool.false_eq_true, ↓reduceIte]; iintro _; ipureintro; trivial
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.isFlatSymForget, Bool.and_eq_true] at hfor
    dsimp only [giveBackDataTy?] at h
    have h01 : giveBackDataTy? [r] τ₀ = none ∧ giveBackDataTy? [r] τ₁ = none := by
      cases h0 : giveBackDataTy? [r] τ₀ <;> cases h1 : giveBackDataTy? [r] τ₁ <;>
        simp_all [combinePairBackTy]
    dsimp only [ProjResMut]; rw [h01.1, h01.2]; iintro _; ipureintro; rfl
  | sum τ₀ τ₁ _ _ =>
    dsimp only [ProjResMut]; rw [h]; iintro _; ipureintro; rfl
  | adt s =>
    simp only [Ty.isFlatSymForget] at hfor
    have hnb : s.typeArgs.hasBorrows = Bool.false := by simpa using hfor
    have hargs : giveBackDataTyList? [r] s.typeArgs = none :=
      (giveBackDataTyList?_none_of_noBorrows [r]).1 s.typeArgs hnb
    have hmut_empty : (adtMutBackIdxs [r] s).isEmpty = Bool.true := by
      rcases adt_combineAdtBackTys_peel r s hnb with ⟨_, hnil⟩ | ⟨dty, hsome, _⟩
      · simp [hnil]
      · dsimp only [giveBackDataTy?] at h; rw [hsome] at h; cases h
    dsimp only [ProjResMut]; simp only [hmut_empty, hargs, Option.isNone_none, Bool.and_self, ↓reduceIte]
    iintro _; ipureintro; trivial

private theorem symBForget_to_projOutputs {γt : LLBC.ThreadId}
    {rs : List RegionVar} (hrs : rs.Nodup)
    {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList}
    (hfor : τ.isFlatSymForget = Bool.true) (hflat : τ.flatMut = Bool.true)
    (hmatch : SymTyMatchesOwn τ v_llbc hv)
    (htok : SymShrTokMatch shr (symShrLeaves τ v_llbc hv)) :
    symRawShrTokBag (GF := GF) γt shr ∗ symBForgetRes γt τ v_llbc ⊢
      [∗list] r ∈ rs,
        ProjResShr γt [r] shr τ v_llbc ∗
          (match symGiveBackData? [r] τ hv with
           | some gb => ProjResMut γt [r] τ v_llbc gb
           | none => emp) := by
  induction hmatch generalizing rs shr with
  | bool _ | int _ | unit | rawPtr _ _ _ =>
    iintro _
    induction rs with
    | nil => iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    | cons r rs ih =>
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl []
      · dsimp only [ProjResShr, symGiveBackData?]; isplitl [] <;> (ipureintro; trivial)
      · exact ih hrs.of_cons
  | unsafeCell _ _ _ => simp [Ty.isFlatSymForget] at hfor
  | @ref ρ τ₀ ℓ_pl hv₀ _ =>
    simp only [symShrLeaves] at htok
    cases shr with
    | nil => cases htok
    | cons p rest =>
      cases rest with
      | cons _ _ => cases htok with | cons _ hrest => cases hrest
      | nil =>
        cases htok with | cons hhd _ =>
        rcases hhd with ⟨rfl, _, _⟩
        dsimp only [symRawShrTokBag, symBForgetRes]
        have h_rs : ∀ {rs : List RegionVar}, rs.Nodup →
            symRawShrTok (GF := GF) γt p.fst p.2.fst p.2.snd ⊢
              [∗list] r ∈ rs,
                ProjResShr γt [r] [p] (.ref ρ τ₀) (.borrowShr p.fst) ∗
                  (match symGiveBackData? [r] (.ref ρ τ₀) hv₀ with
                   | some gb => ProjResMut γt [r] (.ref ρ τ₀) (.borrowShr p.fst) gb
                   | none => emp) := by
          intro rs hrs
          induction rs with
          | nil => iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
          | cons r rs ih =>
            rw [List.nodup_cons] at hrs
            iintro Hraw
            iapply BI.BigSepL.bigSepL_cons.mpr
            by_cases hrr : r = ρ
            · subst hrr
              isplitl [Hraw]
              · dsimp only [ProjResShr, symGiveBackData?]
                simp only [List.contains_cons, beq_self_eq_true, ↓reduceIte]
                isplitl [Hraw]
                · isplitl []; · ipureintro; trivial
                  · iexact Hraw
                · ipureintro; trivial
              · iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ _ => emp) fun {_ r'} hr' => ?_)
                · have hne : r' ≠ r := fun he => hrs.1 (he ▸ List.mem_of_getElem? hr')
                  dsimp only [ProjResShr, symGiveBackData?]
                  simp [hne.symm]
                  iintro _; isplitl [] <;> (ipureintro; trivial)
                · iapply (bigSepL_emp_intro rs); ipureintro; trivial
            · isplitl []
              · dsimp only [ProjResShr, symGiveBackData?]
                simp [Ne.symm hrr]
                isplitl [] <;> (ipureintro; trivial)
              · iapply (ih hrs.2); iexact Hraw
        iintro ⟨⟨Hraw, _⟩, _⟩
        iapply (h_rs hrs); iexact Hraw
  | @refMut ρ τ₀ ℓ_pl v_in hv₀ _ _ _ _ _ hplain =>
    simp only [symShrLeaves] at htok
    cases htok
    dsimp only [Ty.flatMut] at hflat
    have hnb0 : τ₀.hasBorrows = Bool.false := by simpa using hflat
    have hpl := hplain hnb0
    dsimp only [symBForgetRes]
    have h_rs : ∀ {rs : List RegionVar}, rs.Nodup →
        ℓ_pl ↦mut[γt] v_in ⊢
          [∗list] r ∈ rs,
            ProjResShr (GF := GF) γt [r] [] (.refMut ρ τ₀) (.borrowMut ℓ_pl v_in) ∗
              (match symGiveBackData? [r] (.refMut ρ τ₀) hv₀ with
               | some gb => ProjResMut γt [r] (.refMut ρ τ₀) (.borrowMut ℓ_pl v_in) gb
               | none => emp) := by
      intro rs hrs
      induction rs with
      | nil => iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      | cons r rs ih =>
        rw [List.nodup_cons] at hrs
        iintro Hmut
        iapply BI.BigSepL.bigSepL_cons.mpr
        by_cases hrr : r = ρ
        · subst hrr
          isplitl [Hmut]
          · dsimp only [ProjResShr, symGiveBackData?, ProjResMut]
            simp only [List.contains_cons, beq_self_eq_true, ↓reduceIte]
            isplitl []; · ipureintro; trivial
            · iexists v_in; isplitl []; · ipureintro; exact ⟨hnb0, hpl⟩
              · iexact Hmut
          · iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ _ => emp) fun {_ r'} hr' => ?_)
            · have hne : r' ≠ r := fun he => hrs.1 (he ▸ List.mem_of_getElem? hr')
              dsimp only [ProjResShr, symGiveBackData?]
              simp [hne.symm]
              iintro _; isplitl [] <;> (ipureintro; trivial)
            · iapply (bigSepL_emp_intro rs); ipureintro; trivial
        · isplitl []
          · dsimp only [ProjResShr, symGiveBackData?]
            simp [Ne.symm hrr]
            isplitl [] <;> (ipureintro; trivial)
          · iapply (ih hrs.2); iexact Hmut
    iintro ⟨_, Hmut⟩
    iapply (h_rs hrs); iexact Hmut
  | @adt s s_llbc mv ownAux vs heq _ _ _ =>
    simp only [Ty.isFlatSymForget] at hfor
    have hnb_args : s.typeArgs.hasBorrows = Bool.false := by simpa using hfor
    have hfields : s_llbc.name = s.name ∧ s_llbc.flags = s.flags ∧
        s_llbc.regionBackModels = s.regionBackModels ∧ s_llbc.regionArgs.length = s.regionArgs.length := by
      cases heq; exact ⟨rfl, rfl, rfl, ‹_›⟩
    have hadt_id := adtBackIdxs_nodup_and_mem hrs s
    let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
    let key := entry.projKeyOf mv ownAux
    have hsub_idx : ∀ idx ∈ rs.flatMap (fun r => adtShrBackIdxs [r] s ++ adtMutBackIdxs [r] s),
        idx ∈ List.range s_llbc.regionArgs.length := by
      intro idx hm; rw [hfields.2.2.2]; exact hadt_id.2 idx hm
    have h_rs : ∀ {rs : List RegionVar}, rs.Nodup →
        ([∗list] idx ∈ rs.flatMap (fun r => adtShrBackIdxs [r] s ++ adtMutBackIdxs [r] s),
          entry.adtProj idx γt key (LLBC.adtForgetBackVal s_llbc idx)) ⊢
          [∗list] r ∈ rs,
            ProjResShr (GF := GF) γt [r] shr (.adt s) (.adt s_llbc mv ownAux vs) ∗
              (match symGiveBackData? [r] (.adt s) (.adt s.name mv) with
               | some gb => ProjResMut γt [r] (.adt s) (.adt s_llbc mv ownAux vs) gb
               | none => emp) := by
      intro rs hrs
      induction rs with
      | nil => iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
      | cons r rs ih =>
        rw [List.nodup_cons] at hrs
        rw [List.flatMap_cons]
        iintro Hsub
        icases BI.BigSepL.bigSepL_append.mp $$ Hsub with ⟨Hr, Hrest⟩
        icases BI.BigSepL.bigSepL_append.mp $$ Hr with ⟨Hr_shr, Hr_mut⟩
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl [Hr_shr Hr_mut]
        · isplitl [Hr_shr]
          · dsimp only [ProjResShr]
            cases h_emp : (adtShrBackIdxs [r] s).isEmpty with
            | true => simp only [↓reduceIte]; ipureintro; trivial
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              isplitl []; · ipureintro; exact heq
              · dsimp only [adtProjListShr]
                iapply (BI.BigSepL.bigSepL_mono fun {_ idx} hidx => ?_) $$ Hr_shr
                have hmem := List.mem_of_getElem? hidx
                simp only [adtShrBackIdxs, List.mem_filter] at hmem
                have hbm : s_llbc.regionBackModels[idx]? = some none := by
                  rw [hfields.2.2.1]
                  cases hr : s.regionArgs[idx]? <;> cases hb : s.regionBackModels[idx]?
                  · simp_all
                  · simp_all
                  · simp_all
                  case some.some ρ o => cases o with | none => rfl | some _ => simp_all
                have hfval : LLBC.adtForgetBackVal s_llbc idx = .lit .unit := by
                  simp [LLBC.adtForgetBackVal, hbm]
                rw [hfval]
          · rcases adt_combineAdtBackTys_peel r s hnb_args with ⟨hnone, hmut_nil⟩ | ⟨dty, hsome, hne, hpeel⟩
            · dsimp only [symGiveBackData?, Option.map]; rw [hnone]; dsimp only [Option.map]; ipureintro; trivial
            · dsimp only [symGiveBackData?]; rw [hsome, Option.map_some]
              dsimp only [ProjResMut]
              have hargs : giveBackDataTyList? [r] s.typeArgs = none :=
                (giveBackDataTyList?_none_of_noBorrows [r]).1 s.typeArgs hnb_args
              simp only [hne, hargs, Option.isNone_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              isplitl []; · ipureintro; exact heq
              · dsimp only [adtMutProjList]
                rw [hpeel]
                dsimp only
                rw [BI.BigSepL.bigSepL_map]
                iapply (BI.BigSepL.bigSepL_mono fun {_ idx} _ => ?_) $$ Hr_mut
                have hf_eq : LLBC.adtForgetBackVal s idx = LLBC.adtForgetBackVal s_llbc idx := by
                  simp [LLBC.adtForgetBackVal, hfields.1, hfields.2.2.1]
                rw [hf_eq]
        · iapply (ih hrs.2); iexact Hrest
    dsimp only [symBForgetRes]
    iintro ⟨_, Hprojs⟩
    iapply (h_rs hrs)
    iapply (bigSepL_nodup_subset hadt_id.1 (ys := List.range s_llbc.regionArgs.length) hsub_idx)
    iexact Hprojs
  | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ hm₀ hm₁ ih₀ ih₁ =>
    simp only [Ty.isFlatSymForget, Bool.and_eq_true] at hfor
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [symShrLeaves] at htok
    have hlen₀ : (symShrLeaves τ₀ v₀ hv₀).length = symShrLeafCount τ₀ v₀ :=
      symShrLeaves_length_of_own hm₀
    have htok₀ := symShrTokMatch_take htok
    have htok₁ := symShrTokMatch_drop htok
    have htake_drop : shr.take (symShrLeafCount τ₀ v₀) ++ shr.drop (symShrLeafCount τ₀ v₀) = shr :=
      List.take_append_drop _ _
    dsimp only [symBForgetRes]
    iintro ⟨Hraw, ⟨Hf₀, Hf₁⟩⟩
    ihave Hraw_sp : (symRawShrTokBag (GF := GF) γt (shr.take (symShrLeafCount τ₀ v₀)) ∗
        symRawShrTokBag γt (shr.drop (symShrLeafCount τ₀ v₀))) $$ [Hraw]
    · iapply (symRawShrTokBag_append γt _ _).mp; rw [htake_drop]; iexact Hraw
    icases Hraw_sp with ⟨Hr₀, Hr₁⟩
    ihave Hp₀ : ([∗list] r ∈ rs,
        ProjResShr (GF := GF) γt [r] (shr.take (symShrLeafCount τ₀ v₀)) τ₀ v₀ ∗
          (match symGiveBackData? [r] τ₀ hv₀ with
           | some gb => ProjResMut γt [r] τ₀ v₀ gb
           | none => emp)) $$ [Hr₀ Hf₀]
    · rw [← hlen₀]; iapply (ih₀ hrs hfor.1 hflat.1 htok₀); iframe Hr₀ Hf₀
    ihave Hp₁ : ([∗list] r ∈ rs,
        ProjResShr (GF := GF) γt [r] (shr.drop (symShrLeafCount τ₀ v₀)) τ₁ v₁ ∗
          (match symGiveBackData? [r] τ₁ hv₁ with
           | some gb => ProjResMut γt [r] τ₁ v₁ gb
           | none => emp)) $$ [Hr₁ Hf₁]
    · rw [← hlen₀]; iapply (ih₁ hrs hfor.2 hflat.2 htok₁); iframe Hr₁ Hf₁
    ihave Hmerged : ([∗list] r ∈ rs,
        (ProjResShr (GF := GF) γt [r] (shr.take (symShrLeafCount τ₀ v₀)) τ₀ v₀ ∗
          (match symGiveBackData? [r] τ₀ hv₀ with
           | some gb => ProjResMut γt [r] τ₀ v₀ gb
           | none => emp)) ∗
        (ProjResShr (GF := GF) γt [r] (shr.drop (symShrLeafCount τ₀ v₀)) τ₁ v₁ ∗
          (match symGiveBackData? [r] τ₁ hv₁ with
           | some gb => ProjResMut γt [r] τ₁ v₁ gb
           | none => emp))) $$ [Hp₀ Hp₁]
    · iapply (bigSepL_sep_merge rs); iframe Hp₀ Hp₁
    iapply (BI.BigSepL.bigSepL_mono fun {_ r} _ => ?_) $$ Hmerged
    dsimp only [ProjResShr, symGiveBackData?]
    iintro ⟨⟨Hs₀, Hm₀⟩, ⟨Hs₁, Hm₁⟩⟩
    isplitl [Hs₀ Hs₁]; · iframe Hs₀ Hs₁
    · have h0 := symGiveBackData?_isSome [r] τ₀ hv₀
      have h1 := symGiveBackData?_isSome [r] τ₁ hv₁
      cases hgb₀ : symGiveBackData? [r] τ₀ hv₀ <;>
        cases hgb₁ : symGiveBackData? [r] τ₁ hv₁ <;>
        dsimp only [combinePairBackVal, ProjResMut]
      · ipureintro; trivial
      · have hty0 : giveBackDataTy? [r] τ₀ = none := by cases hg0 : giveBackDataTy? [r] τ₀ <;> simp_all
        obtain ⟨d1, hty1⟩ : ∃ d1, giveBackDataTy? [r] τ₁ = some d1 := by cases hg1 : giveBackDataTy? [r] τ₁ <;> simp_all
        rw [hty0, hty1]; dsimp only [combinePairBackTy]; iexact Hm₁
      · obtain ⟨d0, hty0⟩ : ∃ d0, giveBackDataTy? [r] τ₀ = some d0 := by cases hg0 : giveBackDataTy? [r] τ₀ <;> simp_all
        have hty1 : giveBackDataTy? [r] τ₁ = none := by cases hg1 : giveBackDataTy? [r] τ₁ <;> simp_all
        rw [hty0, hty1]; dsimp only [combinePairBackTy]; iexact Hm₀
      · obtain ⟨d0, hty0⟩ : ∃ d0, giveBackDataTy? [r] τ₀ = some d0 := by cases hg0 : giveBackDataTy? [r] τ₀ <;> simp_all
        obtain ⟨d1, hty1⟩ : ∃ d1, giveBackDataTy? [r] τ₁ = some d1 := by cases hg1 : giveBackDataTy? [r] τ₁ <;> simp_all
        rw [hty0, hty1]; dsimp only [combinePairBackTy]; iframe Hm₀ Hm₁
  | @left τ₀ τ₁ v₀ τ₁_llbc hv₀ hm₀ _ ih₀ =>
    simp only [Ty.isFlatSymForget, Bool.and_eq_true] at hfor
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [symShrLeaves] at htok
    dsimp only [symBForgetRes]
    iintro H
    ihave Hp₀ := ih₀ hrs hfor.1 hflat.1 htok $$ H
    iapply (BI.BigSepL.bigSepL_mono fun {_ r} _ => ?_) $$ Hp₀
    dsimp only [ProjResShr, symGiveBackData?, ProjResMut]
    iintro ⟨Hs₀, Hm₀⟩
    isplitl [Hs₀]; · iexact Hs₀
    · cases hgb_sum : giveBackDataTy? [r] (.sum τ₀ τ₁) with
      | none => ipureintro; trivial
      | some _ =>
        cases hgb₀ : symGiveBackData? [r] τ₀ hv₀ with
        | some gb₀ => dsimp only [Option.getD]; iexact Hm₀
        | none =>
          dsimp only [Option.getD]
          have hgb₀_ty : giveBackDataTy? [r] τ₀ = none := by
            have := symGiveBackData?_isSome [r] τ₀ hv₀; rw [hgb₀] at this
            cases hty0 : giveBackDataTy? [r] τ₀ <;> simp_all
          exact projResMut_unit_of_giveBackDataTy?_none v₀ hfor.1 hgb₀_ty
  | @right τ₀ τ₁ v₁ τ₀_llbc hv₁ hm₁ _ ih₁ =>
    simp only [Ty.isFlatSymForget, Bool.and_eq_true] at hfor
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [symShrLeaves] at htok
    dsimp only [symBForgetRes]
    iintro H
    ihave Hp₁ := ih₁ hrs hfor.2 hflat.2 htok $$ H
    iapply (BI.BigSepL.bigSepL_mono fun {_ r} _ => ?_) $$ Hp₁
    dsimp only [ProjResShr, symGiveBackData?, ProjResMut]
    iintro ⟨Hs₁, Hm₁⟩
    isplitl [Hs₁]; · iexact Hs₁
    · cases hgb_sum : giveBackDataTy? [r] (.sum τ₀ τ₁) with
      | none => ipureintro; trivial
      | some _ =>
        cases hgb₁ : symGiveBackData? [r] τ₁ hv₁ with
        | some gb₁ => dsimp only [Option.getD]; iexact Hm₁
        | none =>
          dsimp only [Option.getD]
          have hgb₁_ty : giveBackDataTy? [r] τ₁ = none := by
            have := symGiveBackData?_isSome [r] τ₁ hv₁; rw [hgb₁] at this
            cases hty1 : giveBackDataTy? [r] τ₁ <;> simp_all
          exact projResMut_unit_of_giveBackDataTy?_none v₁ hfor.2 hgb₁_ty

private theorem absProjShrOutputs_symB {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ : Ty} {v_llbc : LLBC.Val} {shrOrig : ShrList}
    (hS : S_sym σ = some (.owned v_llbc shrOrig)) (rs : List RegionVar) :
    ([∗list] r ∈ rs, ProjResShr (GF := GF) γt [r] shrOrig τ v_llbc) ⊢
      absProjShrOutputs γt S_sym (rs.map fun r => .projBorrows σ τ [r]) := by
  induction rs with
  | nil => simp only [List.map_nil, absProjShrOutputs]; exact .rfl
  | cons r rs ih =>
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hr, Hrs⟩
    rw [List.map_cons]; dsimp only [absProjShrOutputs]
    isplitl [Hr]
    · dsimp only [projShrAtom]; rw [hS]; dsimp only [SymReal.shrOrig, SymReal.lv]; iexact Hr
    · iapply ih; iexact Hrs

private theorem absProjMutOutputs_symB {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ : Ty} {v_llbc : LLBC.Val} {shrOrig : ShrList} {hv : DataVal}
    (hS : S_sym σ = some (.owned v_llbc shrOrig)) (rs : List RegionVar) :
    ([∗list] r ∈ rs, match symGiveBackData? [r] τ hv with
      | some gb => ProjResMut (GF := GF) γt [r] τ v_llbc gb
      | none => emp) ⊢
      absProjMutOutputs γt S_sym (rs.map fun r => .projBorrows σ τ [r])
        (rs.filterMap fun r => symGiveBackData? [r] τ hv) := by
  induction rs with
  | nil => simp only [List.map_nil, List.filterMap_nil, absProjMutOutputs]; exact .rfl
  | cons r rs ih =>
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hr, Hrs⟩
    rw [List.map_cons, List.filterMap_cons]
    dsimp only [absProjMutOutputs]
    have his := symGiveBackData?_isSome [r] τ hv
    cases hgb : symGiveBackData? [r] τ hv with
    | none =>
      have hty : giveBackDataTy? [r] τ = none := by
        cases h0 : giveBackDataTy? [r] τ <;> simp_all
      rw [hty]; iapply ih; iexact Hrs
    | some gb =>
      have hty : ∃ d, giveBackDataTy? [r] τ = some d := by
        cases h0 : giveBackDataTy? [r] τ <;> simp_all
      rcases hty with ⟨d, hd⟩
      rw [hd]
      isplitl [Hr]
      · dsimp only [projMutAtom]; rw [hS]; dsimp only [SymReal.lv]; iexact Hr
      · iapply ih; iexact Hrs

private theorem absProjShrInputs_symB_nil {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ : Ty} (rs : List RegionVar) :
    absProjShrInputs (GF := GF) γt S_sym (rs.map fun r => .projBorrows σ τ [r]) = iprop(emp) := by
  induction rs <;> simp [absProjShrInputs, *]

private theorem absProjMutInputs_symB_nil {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ : Ty} (rs : List RegionVar) :
    absProjMutInputs (GF := GF) γt S_sym (rs.map fun r => .projBorrows σ τ [r]) [] = iprop(emp) := by
  induction rs <;> simp [absProjMutInputs, *]

theorem toAbs_symB_ownAbsEntry {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : SemEnv Eff} {absId : AbsId} {regions : List RegionVar} {σ : SymId} {τ : Ty}
    {v_llbc : LLBC.Val} {shrOrig : ShrList} {hv : DataVal}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (hS_sym : S_sym σ = some (.owned v_llbc shrOrig))
    (hmatch : SymTyMatchesOwn τ v_llbc hv)
    (htok : SymShrTokMatch shrOrig (symShrLeaves τ v_llbc hv))
    (hfor : τ.isFlatSymForget = Bool.true) (hflat : τ.flatMut = Bool.true) :
    symRawShrTokBag (GF := GF) γt shrOrig ∗ LLBC.Iris.ownValCellsNoAddr γt v_llbc ={E}=∗
      let A : RegionAbs :=
        { absId := absId, regions := regions, vals := [],
          projs := τ.distinctRegions.map fun r => .projBorrows σ τ [r] }
      let outVals := τ.distinctRegions.filterMap fun r => symGiveBackData? [r] τ hv
      let back : BackClosure Eff := fun _ => LeanDev.ITree.ITree.ret outVals
      OwnAbsEntry γt E L S S_sym (ρ.setBack absId back) FracMap.empty FracMap.empty A := by
  let A : RegionAbs :=
    { absId := absId, regions := regions, vals := [],
      projs := τ.distinctRegions.map fun r => .projBorrows σ τ [r] }
  let outVals := τ.distinctRegions.filterMap fun r => symGiveBackData? [r] τ hv
  let back : BackClosure Eff := fun _ => LeanDev.ITree.ITree.ret outVals
  iintro ⟨Hraw, Hcells⟩
  imod ownValCellsNoAddr_symBForget hsub hfor hmatch $$ Hcells with Hforget
  imodintro
  ihave Hboth := symBForget_to_projOutputs (Ty.distinctRegions_nodup τ) hfor hflat hmatch htok $$ [Hraw Hforget]
  · iframe Hraw Hforget
  icases bigSepL_sep_split τ.distinctRegions $$ Hboth with ⟨Hp_shr, Hp_mut⟩
  ihave Hpsh : absProjShrOutputs (GF := GF) γt S_sym A.projs $$ [Hp_shr]
  · iapply absProjShrOutputs_symB hS_sym τ.distinctRegions; iexact Hp_shr
  ihave Hpmh : absProjMutOutputs (GF := GF) γt S_sym A.projs outVals $$ [Hp_mut]
  · iapply absProjMutOutputs_symB hS_sym τ.distinctRegions; iexact Hp_mut
  dsimp only [OwnAbsEntry, InterpAbs]
  isplitl []
  · unfold TriplesAddrAgree
    imodintro
    iintro %ℓ_s %ℓ %p %a_r %a %u_pl %hv_s ⟨%hT, _⟩
    exfalso; rcases hT with ⟨_, hc, _⟩; cases hc
  iexists back, [], (absProjShrOutputs γt S_sym A.projs), (absProjMutOutputs γt S_sym A.projs outVals)
  isplitl []
  · ipureintro
    refine ⟨?_, fun ℓ hs => by simp [FracMap.empty] at hs⟩
    simp [SemEnv.getBack, SemEnv.setBack]; rfl
  isplitl []; · dsimp only [rawShrTokBag]; itrivial
  isplitl [Hpsh]; · iexact Hpsh
  isplitl [Hpmh]; · iexact Hpmh
  isplitl []
  · ipureintro; intro ℓ; simp [FracMap.empty, RegionAbs.containsBorrowShrRes]
  isplit
  · iintro _ %ls_in _ Hshr _ Hpsh' _
    imodintro
    iexists []
    isplitl []
    · ipureintro; exact ⟨List.nodup_nil, fun ℓ hs => by simp [FracMap.empty] at hs⟩
    isplitl []
    · dsimp only [shrTokBag]; itrivial
    · iexact Hpsh'
  · iintro %loanHVs %Φ_panic %Ψ %ls_in %hpre Hwp Hmut Hpmut Hpmh' Hshr _ Hpsh' _
    have hnil_loans : regionAbsLoanMutTys A = [] := rfl
    have hnl : A.numLoansMut = 0 := rfl
    have hnb : A.numBorrowsMut = 0 := rfl
    have hno : A.numOutSlots = outVals.length := by
      have hgen : ∀ rs : List RegionVar,
          (List.filterMap AbsProj.projBorrowsSlotData? (rs.map fun r => AbsProj.projBorrows σ τ [r])).length =
          (rs.filterMap fun r => symGiveBackData? [r] τ hv).length := fun rs => by
        induction rs with
        | nil => rfl
        | cons r rs ih =>
          rw [List.map_cons, List.filterMap_cons, List.filterMap_cons]
          dsimp only [AbsProj.projBorrowsSlotData?]
          have his := symGiveBackData?_isSome [r] τ hv
          cases hgb : symGiveBackData? [r] τ hv with
          | none =>
            have h0 : giveBackDataTy? [r] τ = none := by
              cases hg : giveBackDataTy? [r] τ <;> simp_all
            rw [h0]; exact ih
          | some gb =>
            have h0 : ∃ d, giveBackDataTy? [r] τ = some d := by
              cases hg : giveBackDataTy? [r] τ <;> simp_all
            rcases h0 with ⟨d, hd⟩
            rw [hd]; dsimp only [Option.map]; rw [List.length_cons, List.length_cons, ih]
      dsimp only [A, RegionAbs.numOutSlots, RegionAbs.outSlotData, RegionAbs.borrowsMutData,
        RegionAbs.projBorrowsData, outVals, List.flatMap_nil, List.map_nil, List.nil_append]
      exact hgen τ.distinctRegions
    have hnil_bor : regionAbsBorrowMutTys A = [] := rfl
    have hret_take : outVals.take A.numBorrowsMut = [] := by rw [hnb]; simp
    have hret_drop : outVals.drop A.numBorrowsMut = outVals := by rw [hnb]; simp
    have hret : LeanDev.ITree.Iris.wpMWith E Φ_panic (back loanHVs) Ψ ⊢ |={E}=> Ψ outVals := by
      dsimp only [back, LeanDev.ITree.Iris.wpMWith]
      rw [LeanDev.ITree.Iris.wpWith_ret]
    ihave Hwp' : (|={E}=> Ψ outVals) $$ [Hwp]
    · iapply hret; iexact Hwp
    imod Hwp' with hΨ
    imodintro
    iexists outVals, []
    isplitl []
    · ipureintro
      exact ⟨hno.symm, List.nodup_nil, fun ℓ hs => by simp [FracMap.empty] at hs⟩
    iframe hΨ
    isplitl []
    · rw [hnil_bor, hret_take]; dsimp only [absMutBorrowOutputsWithKP]; ipureintro; trivial
    isplitl [Hpmh']
    · rw [hret_drop]; iexact Hpmh'
    isplitl []
    · dsimp only [shrTokBag]; itrivial
    · iexact Hpsh'

end StateRelToAbsSymB

/-! ## Section 3b: `MergeAbs` Projector Cancellation & Key-Preservation Helpers -/

section StateRelMergeAbsProj

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem RegionAbs.numLoansMut_eq_numLoansMutI (A : RegionAbs) :
    A.numLoansMut = A.numLoansMutI := by
  simp [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI, List.length_flatMap]

private theorem RegionAbs.numBorrowsMut_eq_numBorrowsMutI (A : RegionAbs) :
    A.numBorrowsMut = A.numBorrowsMutI := by
  simp [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI, List.length_flatMap]

theorem StateProjWF.mergeAbs_disj_projLoansData {Ω : State} (hproj : StateProjWF Ω)
    {A₀ A₁ : RegionAbs} (hA₀ : A₀ ∈ Ω.abs) (hA₁ : A₁ ∈ Ω.abs) (hne : A₀.absId ≠ A₁.absId) :
    ∀ p ∈ A₀.projLoansData, ∀ q ∈ A₁.projLoansData, p.1 ≠ q.1 := by
  intro p hp q hq heq
  obtain ⟨p₀, hp₀, hfp₀⟩ := List.mem_filterMap.mp hp
  obtain ⟨p₁, hp₁, hfp₁⟩ := List.mem_filterMap.mp hq
  cases p₀ with
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hfp₀
  | projLoans σ₀ τ₀ R₀ =>
    cases p₁ with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hfp₁
    | projLoans σ₁ τ₁ R₁ =>
      simp only [AbsProj.projLoansSlotData?] at hfp₀ hfp₁
      cases hgb₀ : giveBackDataTy? R₀ τ₀ with
      | none => rw [hgb₀] at hfp₀; cases hfp₀
      | some d₀ =>
        rw [hgb₀] at hfp₀; cases hfp₀
        cases hgb₁ : giveBackDataTy? R₁ τ₁ with
        | none => rw [hgb₁] at hfp₁; cases hfp₁
        | some d₁ =>
          rw [hgb₁] at hfp₁; cases hfp₁
          cases heq
          have hne_nil : R₀ ≠ [] := fun he => by subst he; rw [giveBackDataTy?_nil] at hgb₀; cases hgb₀
          obtain ⟨ρ, hρ⟩ := List.exists_mem_of_ne_nil R₀ hne_nil
          have hnd01 : ([A₀, A₁] : List RegionAbs).Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
              List.nodup_nil, not_false_eq_true, and_true]
            exact fun he => hne (congrArg RegionAbs.absId he)
          obtain ⟨rem, hperm_abs⟩ := list_erase_subset (xs := [A₀, A₁]) hnd01 (fun B hB => by
            rcases List.mem_cons.mp hB with rfl | hB'
            · exact hA₀
            · rcases List.mem_cons.mp hB' with rfl | hB''
              · exact hA₁
              · cases hB'')
          have hreg := hproj.projLoanRegionsNodup σ₀
          have hnd_perm := (perm_flatMap (fun B =>
            (B.projs.filter fun p => p.isProjLoans && (p.symId == σ₀)).flatMap AbsProj.regions) hperm_abs).nodup_iff.mp hreg
          change (([A₀, A₁] ++ rem).flatMap _).Nodup at hnd_perm
          rw [List.cons_append, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_cons, List.nodup_append] at hnd_perm
          have hmem₀ : ρ ∈ (A₀.projs.filter fun p => p.isProjLoans && (p.symId == σ₀)).flatMap AbsProj.regions :=
            List.mem_flatMap.mpr ⟨.projLoans σ₀ τ₀ R₀, List.mem_filter.mpr ⟨hp₀, by simp [AbsProj.isProjLoans, AbsProj.symId]⟩, hρ⟩
          have hmem₁ : ρ ∈ (A₁.projs.filter fun p => p.isProjLoans && (p.symId == σ₀)).flatMap AbsProj.regions :=
            List.mem_flatMap.mpr ⟨.projLoans σ₀ τ₁ R₀, List.mem_filter.mpr ⟨hp₁, by simp [AbsProj.isProjLoans, AbsProj.symId]⟩, hρ⟩
          exact hnd_perm.2.2 ρ hmem₀ ρ (List.mem_append_left _ hmem₁) rfl

theorem mergeAbs_proj_partition {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∃ (canc : List (AbsProj × AbsProj)) (uncanc₀ uncanc₁ : List AbsProj),
      A₀.projs.Perm (canc.map Prod.fst ++ uncanc₀) ∧
      A₁.projs.Perm (canc.map Prod.snd ++ uncanc₁) ∧
      A.projs.Perm (uncanc₀ ++ uncanc₁) ∧
      (∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
        c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
        projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧
        τ₀.noRawPtrRegions = Bool.true) := by
  induction hm with
  | union A₀ A₁ absId =>
    exact ⟨[], A₀.projs, A₁.projs, .rfl, .rfl, .rfl, fun _ h => nomatch h⟩
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih
  | @projCancel A₀ A₁ A σ τ₀ τ₁ R₀ R₁ pre₀ suf₀ pre₁ suf₁ hprojs₀ hprojs₁ hmatch hnr _ ih =>
    obtain ⟨canc, uncanc₀, uncanc₁, hp₀, hp₁, hpA, hspec⟩ := ih
    have hm₀ : A₀.projs.Perm (.projLoans σ τ₀ R₀ :: (pre₀ ++ suf₀)) := by
      rw [hprojs₀, List.append_assoc]; exact List.perm_middle
    have hm₁ : A₁.projs.Perm (.projBorrows σ τ₁ R₁ :: (pre₁ ++ suf₁)) := by
      rw [hprojs₁, List.append_assoc]; exact List.perm_middle
    refine ⟨(.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) :: canc, uncanc₀, uncanc₁,
      hm₀.trans (.cons _ hp₀), hm₁.trans (.cons _ hp₁), hpA, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨σ, τ₀, R₀, τ₁, R₁, rfl, hmatch, hnr⟩
    · exact hspec c hc

private theorem absProjShrInputs_perm {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {ps₀ ps₁ : List AbsProj} (hp : ps₀.Perm ps₁) :
    absProjShrInputs (GF := GF) γt S_sym ps₀ ⊢ absProjShrInputs γt S_sym ps₁ := by
  induction hp with
  | nil => exact .rfl
  | cons x _ ih =>
    cases x with
    | projLoans σ τ R => exact BI.sep_mono .rfl ih
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih
  | swap x y l =>
    cases x <;> cases y <;> dsimp only [absProjShrInputs] <;>
      first | exact .rfl | exact BI.sep_left_comm.mp
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem absProjShrOutputs_perm {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {ps₀ ps₁ : List AbsProj} (hp : ps₀.Perm ps₁) :
    absProjShrOutputs (GF := GF) γt S_sym ps₀ ⊢ absProjShrOutputs γt S_sym ps₁ := by
  induction hp with
  | nil => exact .rfl
  | cons x _ ih =>
    cases x with
    | projBorrows σ τ R => exact BI.sep_mono .rfl ih
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih
  | swap x y l =>
    cases x <;> cases y <;> dsimp only [absProjShrOutputs] <;>
      first | exact .rfl | exact BI.sep_left_comm.mp
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem absProjShrInputs_emp_of_canc_snd {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {canc : List (AbsProj × AbsProj)}
    (hspec : ∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
      c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
      projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true) :
    (emp : IProp GF) ⊢ absProjShrInputs γt S_sym (canc.map Prod.snd) := by
  induction canc with
  | nil => exact .rfl
  | cons c canc ih =>
    obtain ⟨_, _, _, _, _, heq, _⟩ := hspec c List.mem_cons_self
    rw [List.map_cons, heq]
    exact ih fun d hd => hspec d (List.mem_cons_of_mem _ hd)

private theorem absProjShrOutputs_emp_of_canc_fst {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {canc : List (AbsProj × AbsProj)}
    (hspec : ∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
      c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
      projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true) :
    (emp : IProp GF) ⊢ absProjShrOutputs γt S_sym (canc.map Prod.fst) := by
  induction canc with
  | nil => exact .rfl
  | cons c canc ih =>
    obtain ⟨_, _, _, _, _, heq, _⟩ := hspec c List.mem_cons_self
    rw [List.map_cons, heq]
    exact ih fun d hd => hspec d (List.mem_cons_of_mem _ hd)

private theorem absProjShr_canc_transfer {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {canc : List (AbsProj × AbsProj)}
    (hspec : ∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
      c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
      projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true) :
    absProjShrOutputs (GF := GF) γt S_sym (canc.map Prod.snd) ⊢
      absProjShrInputs γt S_sym (canc.map Prod.fst) := by
  induction canc with
  | nil => exact .rfl
  | cons c canc ih =>
    obtain ⟨σ, τ₀, R₀, τ₁, R₁, heq, hmatch, _⟩ := hspec c List.mem_cons_self
    rw [List.map_cons, List.map_cons, heq]
    dsimp only [absProjShrOutputs, absProjShrInputs]
    have hstep := absProjShrCancel (GF := GF) (γt := γt) (S_sym := S_sym)
      (pre₀ := []) (suf₀ := []) (pre₁ := []) (suf₁ := []) (σ := σ) hmatch
    have hatom : projShrAtom (GF := GF) γt S_sym σ τ₁ R₁ ⊢ projShrAtom γt S_sym σ τ₀ R₀ := by
      iintro H
      ihave H' : (absProjShrInputs (GF := GF) γt S_sym ([] ++ [] : List AbsProj) ∗
          absProjShrOutputs γt S_sym ([] ++ [.projBorrows σ τ₁ R₁] ++ [])) $$ [H]
      · dsimp only [absProjShrInputs, absProjShrOutputs, List.nil_append, List.cons_append]
        isplitl []; · ipureintro; trivial
        · isplitl [H]; · iexact H
          · ipureintro; trivial
      icases hstep $$ H' with ⟨Hi, _⟩
      irevert Hi
      dsimp only [absProjShrInputs, List.nil_append, List.cons_append]
      iintro ⟨Ha, _⟩; iexact Ha
    exact BI.sep_mono hatom (ih fun d hd => hspec d (List.mem_cons_of_mem _ hd))

theorem absProjShr_merge_step {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∃ U_in₀ U_out₁ : IProp GF,
      (absProjShrInputs (GF := GF) γt S_sym A.projs ⊢ U_in₀ ∗ absProjShrInputs γt S_sym A₁.projs) ∧
      (U_in₀ ∗ absProjShrOutputs γt S_sym A₁.projs ⊢ absProjShrInputs γt S_sym A₀.projs ∗ U_out₁) ∧
      (absProjShrOutputs γt S_sym A₀.projs ∗ U_out₁ ⊢ absProjShrOutputs γt S_sym A.projs) := by
  obtain ⟨canc, uncanc₀, uncanc₁, hp₀, hp₁, hpA, hspec⟩ := mergeAbs_proj_partition hm
  refine ⟨absProjShrInputs γt S_sym uncanc₀, absProjShrOutputs γt S_sym uncanc₁, ?_, ?_, ?_⟩
  · refine (absProjShrInputs_perm hpA).trans ?_
    refine (absProjShrInputs_append uncanc₀ uncanc₁).mp.trans (BI.sep_mono .rfl ?_)
    refine .trans ?_ (absProjShrInputs_perm hp₁.symm)
    refine .trans ?_ (absProjShrInputs_append (canc.map Prod.snd) uncanc₁).mpr
    exact BI.emp_sep.mpr.trans (BI.sep_mono (absProjShrInputs_emp_of_canc_snd hspec) .rfl)
  · refine (BI.sep_mono .rfl ((absProjShrOutputs_perm hp₁).trans (absProjShrOutputs_append _ _).mp)).trans ?_
    iintro ⟨Hu0, ⟨Hc1, Hu1⟩⟩
    isplitl [Hu0 Hc1]
    · iapply (absProjShrInputs_perm hp₀.symm)
      iapply (absProjShrInputs_append (canc.map Prod.fst) uncanc₀).mpr
      isplitl [Hc1]
      · iapply (absProjShr_canc_transfer hspec); iexact Hc1
      · iexact Hu0
    · iexact Hu1
  · refine (BI.sep_mono ((absProjShrOutputs_perm hp₀).trans (absProjShrOutputs_append _ _).mp) .rfl).trans ?_
    iintro ⟨⟨_, Hu0⟩, Hu1⟩
    iapply (absProjShrOutputs_perm hpA.symm)
    iapply (absProjShrOutputs_append uncanc₀ uncanc₁).mpr
    iframe Hu0 Hu1

private def AbsProj.projLoansTyped? : AbsProj → Option ((SymId × Ty × List RegionVar) × DataTy)
  | .projLoans σ τ R => (giveBackDataTy? R τ).map fun d => ((σ, τ, R), d)
  | _ => none

private def AbsProj.projBorrowsTyped? : AbsProj → Option ((SymId × Ty × List RegionVar) × DataTy)
  | .projBorrows σ τ R => (giveBackDataTy? R τ).map fun d => ((σ, τ, R), d)
  | _ => none

private def projTypedSlot (x : (SymId × Ty × List RegionVar) × DataTy) : SlotKey × DataTy :=
  (.symProj x.1.1 x.1.2.2, x.2)

private def projMutListSep (γt : LLBC.ThreadId) (S_sym : SymCtx) :
    List ((SymId × Ty × List RegionVar) × DataTy) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | x :: xs, hv :: hvs => iprop(projMutAtom γt S_sym x.1.1 x.1.2.1 x.1.2.2 hv ∗ projMutListSep γt S_sym xs hvs)
  | _, _ => iprop(False)

private theorem projMutListSep_congr_hvs {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {xs : List ((SymId × Ty × List RegionVar) × DataTy)} {hvs₀ hvs₁ : List DataVal},
      hvs₀ = hvs₁ → projMutListSep (GF := GF) γt S_sym xs hvs₀ = projMutListSep γt S_sym xs hvs₁
  | _, _, _, rfl => rfl

private theorem absProjMutInputs_eq_projMutListSep {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absProjMutInputs (GF := GF) γt S_sym ps hvs =
        projMutListSep γt S_sym (ps.filterMap AbsProj.projLoansTyped?) hvs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | .projBorrows _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
    absProjMutInputs_eq_projMutListSep ps hvs
  | .projLoans σ τ R :: ps, hvs => by
    dsimp only [absProjMutInputs, List.filterMap_cons, AbsProj.projLoansTyped?]
    cases hgb : giveBackDataTy? R τ with
    | none => simp only [Option.map_none]; exact absProjMutInputs_eq_projMutListSep ps hvs
    | some d =>
      simp only [Option.map_some]
      cases hvs with
      | nil => rfl
      | cons hv hvs' =>
        dsimp only [projMutListSep]; rw [absProjMutInputs_eq_projMutListSep ps hvs']

private theorem absProjMutOutputs_eq_projMutListSep {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absProjMutOutputs (GF := GF) γt S_sym ps hvs =
        projMutListSep γt S_sym (ps.filterMap AbsProj.projBorrowsTyped?) hvs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | .projLoans _ _ _ :: ps, hvs | .pendingProjLoans _ _ _ :: ps, hvs
  | .pendingProjBorrows _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
    absProjMutOutputs_eq_projMutListSep ps hvs
  | .projBorrows σ τ R :: ps, hvs => by
    dsimp only [absProjMutOutputs, List.filterMap_cons, AbsProj.projBorrowsTyped?]
    cases hgb : giveBackDataTy? R τ with
    | none => simp only [Option.map_none]; exact absProjMutOutputs_eq_projMutListSep ps hvs
    | some d =>
      simp only [Option.map_some]
      cases hvs with
      | nil => rfl
      | cons hv hvs' =>
        dsimp only [projMutListSep]; rw [absProjMutOutputs_eq_projMutListSep ps hvs']

private theorem projMutListSep_append {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {xs₀ xs₁ : List ((SymId × Ty × List RegionVar) × DataTy)} {hvs₀ hvs₁ : List DataVal},
      hvs₀.length = xs₀.length →
      projMutListSep (GF := GF) γt S_sym (xs₀ ++ xs₁) (hvs₀ ++ hvs₁) ⊣⊢
        projMutListSep γt S_sym xs₀ hvs₀ ∗ projMutListSep γt S_sym xs₁ hvs₁
  | [], _, [], _, _ => BI.emp_sep.symm
  | [], _, _ :: _, _, h => by simp at h
  | _ :: xs₀, xs₁, [], hvs₁, h => by simp at h
  | x :: xs₀, xs₁, hv :: hvs₀, hvs₁, h => by
    dsimp only [List.cons_append, projMutListSep]
    have ih := projMutListSep_append (γt := γt) (S_sym := S_sym)
      (xs₀ := xs₀) (xs₁ := xs₁) (hvs₀ := hvs₀) (hvs₁ := hvs₁) (Nat.succ.inj h)
    exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

private theorem lookupSlotDataVal_zip_of_nodup {xs : List (SlotKey × DataTy)} {hvs : List DataVal}
    (hnd : xs.Nodup) (hlen : hvs.length = xs.length) (x : SlotKey × DataTy) (hx : x ∈ xs) :
    (xs.zip hvs).findSome? (fun (q, dv) => if q == x then some dv else none) =
      some (lookupSlotDataVal (xs.zip hvs) x) := by
  induction xs generalizing hvs with
  | nil => cases hx
  | cons y ys ih =>
    cases hvs with
    | nil => simp at hlen
    | cons hv hvs' =>
      rw [List.nodup_cons] at hnd
      simp only [List.zip_cons_cons, List.findSome?_cons, lookupSlotDataVal]
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp
      · have hne : y ≠ x := fun he => hnd.1 (he ▸ hx')
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd.2 (Nat.succ.inj hlen) hx'

private theorem projMutListSep_lookup_cons_hd {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {x : (SymId × Ty × List RegionVar) × DataTy} {xs : List ((SymId × Ty × List RegionVar) × DataTy)}
    {hv : DataVal} {hvs : List DataVal} :
    projMutListSep (GF := GF) γt S_sym (x :: xs) (hv :: hvs) ⊢
      projMutAtom γt S_sym x.1.1 x.1.2.1 x.1.2.2 hv ∗ projMutListSep γt S_sym xs hvs := .rfl

private theorem lookupSlotDataVal_zip_map_id {α : Type} (keyOf : α → SlotKey × DataTy)
    (xs : List α) (hvs : List DataVal) (hnd : (xs.map keyOf).Nodup) (hlen : hvs.length = xs.length) :
    xs.map (fun x => lookupSlotDataVal ((xs.map keyOf).zip hvs) (keyOf x)) = hvs := by
  induction xs generalizing hvs with
  | nil => cases hvs with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases hvs with
    | nil => simp at hlen
    | cons hv hvs' =>
      rw [List.map_cons, List.nodup_cons] at hnd
      have hhd : lookupSlotDataVal (((keyOf x) :: xs.map keyOf).zip (hv :: hvs')) (keyOf x) = hv := by
        simp [lookupSlotDataVal]
      have htl : xs.map (fun y => lookupSlotDataVal (((keyOf x) :: xs.map keyOf).zip (hv :: hvs')) (keyOf y)) =
          xs.map (fun y => lookupSlotDataVal ((xs.map keyOf).zip hvs') (keyOf y)) := by
        refine List.map_congr_left fun y hy => ?_
        have hne : keyOf x ≠ keyOf y := fun he => hnd.1 (he ▸ List.mem_map_of_mem hy)
        simp [lookupSlotDataVal, hne]
      rw [List.map_cons, List.map_cons, hhd, htl, ih hvs' hnd.2 (Nat.succ.inj hlen)]

private theorem projMutListSep_perm {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {xs₀ xs₁ : List ((SymId × Ty × List RegionVar) × DataTy)} {hvs : List DataVal}
    (hp : xs₀.Perm xs₁) (hnd : (xs₀.map projTypedSlot).Nodup) (hlen : hvs.length = xs₀.length) :
    projMutListSep (GF := GF) γt S_sym xs₀ hvs ⊢
      projMutListSep γt S_sym xs₁
        (xs₁.map fun x => lookupSlotDataVal ((xs₀.map projTypedSlot).zip hvs) (projTypedSlot x)) := by
  induction hp generalizing hvs with
  | nil => cases hvs with | nil => exact .rfl | cons _ _ => simp at hlen
  | @cons x l₀ l₁ hp' ih =>
    cases hvs with
    | nil => simp at hlen
    | cons hv hvs' =>
      rw [List.map_cons, List.nodup_cons] at hnd
      have hnd1 : (l₁.map projTypedSlot).Nodup := (hp'.map projTypedSlot).nodup_iff.mp hnd.2
      have hhd : lookupSlotDataVal (((projTypedSlot x) :: l₀.map projTypedSlot).zip (hv :: hvs'))
          (projTypedSlot x) = hv := by simp [lookupSlotDataVal]
      have htl : l₁.map (fun y => lookupSlotDataVal (((projTypedSlot x) :: l₀.map projTypedSlot).zip (hv :: hvs'))
          (projTypedSlot y)) =
          l₁.map (fun y => lookupSlotDataVal ((l₀.map projTypedSlot).zip hvs') (projTypedSlot y)) := by
        refine List.map_congr_left fun y hy => ?_
        have hne : projTypedSlot x ≠ projTypedSlot y :=
          fun he => hnd.1 (he ▸ List.mem_map_of_mem (hp'.symm.subset hy))
        simp [lookupSlotDataVal, hne]
      rw [List.map_cons, List.map_cons, hhd, htl]
      exact BI.sep_mono .rfl (ih hnd.2 (Nat.succ.inj hlen))
  | @swap x y l =>
    cases hvs with
    | nil => simp at hlen
    | cons hv₀ hvs' =>
      cases hvs' with
      | nil => simp at hlen
      | cons hv₁ hvs'' =>
        simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        have hne_yx : projTypedSlot x ≠ projTypedSlot y := fun he => hnd.1.1 he.symm
        have h1 : lookupSlotDataVal (((projTypedSlot y, hv₀) :: (projTypedSlot x, hv₁) :: (l.map projTypedSlot).zip hvs''))
            (projTypedSlot x) = hv₁ := by
          simp [lookupSlotDataVal, hne_yx.symm]
        have h2 : lookupSlotDataVal (((projTypedSlot y, hv₀) :: (projTypedSlot x, hv₁) :: (l.map projTypedSlot).zip hvs''))
            (projTypedSlot y) = hv₀ := by
          simp [lookupSlotDataVal]
        have htl : l.map (fun z => lookupSlotDataVal
            ((projTypedSlot y, hv₀) :: (projTypedSlot x, hv₁) :: (l.map projTypedSlot).zip hvs'') (projTypedSlot z)) = hvs'' := by
          have htl' : l.map (fun z => lookupSlotDataVal ((l.map projTypedSlot).zip hvs'') (projTypedSlot z)) = hvs'' :=
            lookupSlotDataVal_zip_map_id projTypedSlot l hvs'' hnd.2.2 (by simpa using hlen)
          rw [← htl']
          refine List.map_congr_left fun z hz => ?_
          have hne_yz : projTypedSlot y ≠ projTypedSlot z := fun he => hnd.1.2 (he ▸ List.mem_map_of_mem hz)
          have hne_xz : projTypedSlot x ≠ projTypedSlot z := fun he => hnd.2.1 (he ▸ List.mem_map_of_mem hz)
          simp only [lookupSlotDataVal, beq_iff_eq] at htl'
          simp [lookupSlotDataVal, hne_yz, hne_xz, htl']
        simp only [List.map_cons, List.zip_cons_cons]
        rw [h1, h2, htl]
        exact BI.sep_left_comm.mp
  | @trans l₀ l₁ l₂ hp₁ hp₂ ih₁ ih₂ =>
    have hnd1 : (l₁.map projTypedSlot).Nodup := (hp₁.map projTypedSlot).nodup_iff.mp hnd
    have hlen1 : (l₁.map fun x => lookupSlotDataVal ((l₀.map projTypedSlot).zip hvs) (projTypedSlot x)).length = l₁.length := by
      simp
    refine (ih₁ hnd hlen).trans ?_
    refine (ih₂ hnd1 hlen1).trans ?_
    rw [projMutListSep_congr_hvs]
    refine List.map_congr_left fun z hz => ?_
    have hz1 : z ∈ l₁ := hp₂.symm.subset hz
    have hlook : lookupSlotDataVal ((l₁.map projTypedSlot).zip
        (l₁.map fun x => lookupSlotDataVal ((l₀.map projTypedSlot).zip hvs) (projTypedSlot x))) (projTypedSlot z) =
        lookupSlotDataVal ((l₀.map projTypedSlot).zip hvs) (projTypedSlot z) := by
      clear ih₁ ih₂ hp₁ hp₂ hz hlen1
      induction l₁ with
      | nil => cases hz1
      | cons w ws ihw =>
        rw [List.map_cons, List.nodup_cons] at hnd1
        rw [List.map_cons, List.map_cons, List.zip_cons_cons, lookupSlotDataVal, List.findSome?_cons]
        rcases List.mem_cons.mp hz1 with rfl | hzw
        · simp
        · have hne : projTypedSlot w ≠ projTypedSlot z := fun he => hnd1.1 (he ▸ List.mem_map_of_mem hzw)
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          exact ihw hnd1.2 hzw
    exact hlook

private theorem filterMap_projLoansTyped?_map (ps : List AbsProj) :
    (ps.filterMap AbsProj.projLoansTyped?).map projTypedSlot = ps.filterMap AbsProj.projLoansSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih
    | projLoans σ τ R =>
      simp only [List.filterMap_cons, AbsProj.projLoansTyped?, AbsProj.projLoansSlotData?]
      cases giveBackDataTy? R τ with
      | none => exact ih
      | some d => simp [projTypedSlot, ih]

private theorem filterMap_projBorrowsTyped?_map (ps : List AbsProj) :
    (ps.filterMap AbsProj.projBorrowsTyped?).map projTypedSlot = ps.filterMap AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih
    | projBorrows σ τ R =>
      simp only [List.filterMap_cons, AbsProj.projBorrowsTyped?, AbsProj.projBorrowsSlotData?]
      cases giveBackDataTy? R τ with
      | none => exact ih
      | some d => simp [projTypedSlot, ih]

private theorem list_perm_filterMap {α β : Type} (f : α → Option β) {xs ys : List α}
    (hp : xs.Perm ys) : (xs.filterMap f).Perm (ys.filterMap f) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih =>
    dsimp only [List.filterMap_cons]
    cases f x with
    | none => exact ih
    | some _ => exact .cons _ ih
  | swap x y l =>
    dsimp only [List.filterMap_cons]
    cases f x <;> cases f y <;> first | exact .rfl | exact .swap _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem filterMap_append {α β : Type} (f : α → Option β) (xs ys : List α) :
    (xs ++ ys).filterMap f = xs.filterMap f ++ ys.filterMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => dsimp only [List.cons_append, List.filterMap_cons]; cases f x <;> simp [ih]

private theorem lookupSlotDataVal_append_right_none
    (xs ys : List ((SlotKey × DataTy) × DataVal)) (p : SlotKey × DataTy)
    (hne : ∀ q ∈ ys, q.1 ≠ p) :
    lookupSlotDataVal (xs ++ ys) p = lookupSlotDataVal xs p := by
  simp only [lookupSlotDataVal, List.findSome?_append]
  have hnone : ys.findSome? (fun (q, dv) => if q == p then some dv else none) = none := by
    rw [List.findSome?_eq_none_iff]; intro q hq; simp [hne q hq]
  rw [hnone, Option.or_none]

theorem mergeAbs_inSlotData_loans_eq {A : RegionAbs} {inHVs : List DataVal}
    (hlen : inHVs.length = A.numInSlots) (ℓ : Loan) (d : DataTy) :
    lookupSlotDataVal (A.inSlotData.zip inHVs) (.loan ℓ, d) =
      lookupLoanDataVal (A.loansMutData.zip (inHVs.take A.numLoansMut)) (ℓ, d) := by
  have hlen_l : (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length = A.numLoansMut := by
    rw [List.length_map, A.loansMutData_length, RegionAbs.numLoansMut_eq_numLoansMutI]
  have hzip : A.inSlotData.zip inHVs =
      (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (inHVs.take A.numLoansMut) ++
      A.projLoansData.zip (inHVs.drop A.numLoansMut) := by
    have htake : (inHVs.take A.numLoansMut).length = (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length := by
      rw [hlen_l, List.length_take]; simp only [RegionAbs.numInSlots_eq] at hlen; omega
    have hsp := @List.zip_append _ _ (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d')))
      A.projLoansData (inHVs.take A.numLoansMut) (inHVs.drop A.numLoansMut) htake.symm
    simpa [RegionAbs.inSlotData, List.take_append_drop] using hsp
  have hno_proj : ∀ q ∈ A.projLoansData.zip (inHVs.drop A.numLoansMut), q.1 ≠ (SlotKey.loan ℓ, d) := by
    intro q hq heq
    have hq1 : q.1 ∈ A.projLoansData := (List.of_mem_zip hq).1
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hq1
    cases p with
    | projLoans σ τ R =>
      simp only [AbsProj.projLoansSlotData?] at hp
      cases hg : giveBackDataTy? R τ with
      | none => simp [hg] at hp
      | some _ => simp [hg] at hp; rw [← hp] at heq; cases heq
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
  rw [hzip, lookupSlotDataVal_append_right_none _ _ _ hno_proj]
  exact lookupSlotDataVal_map_loan A.loansMutData (inHVs.take A.numLoansMut) ℓ d

theorem mergeAbs_inSlotData_proj_eq {A : RegionAbs} {inHVs : List DataVal}
    (hlen : inHVs.length = A.numInSlots) (σ : SymId) (R : List RegionVar) (d : DataTy) :
    lookupSlotDataVal (A.inSlotData.zip inHVs) (.symProj σ R, d) =
      lookupSlotDataVal (A.projLoansData.zip (inHVs.drop A.numLoansMut)) (.symProj σ R, d) := by
  have hlen_l : (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length = A.numLoansMut := by
    rw [List.length_map, A.loansMutData_length, RegionAbs.numLoansMut_eq_numLoansMutI]
  have hzip : A.inSlotData.zip inHVs =
      (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (inHVs.take A.numLoansMut) ++
      A.projLoansData.zip (inHVs.drop A.numLoansMut) := by
    have htake : (inHVs.take A.numLoansMut).length = (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length := by
      rw [hlen_l, List.length_take]; simp only [RegionAbs.numInSlots_eq] at hlen; omega
    have hsp := @List.zip_append _ _ (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d')))
      A.projLoansData (inHVs.take A.numLoansMut) (inHVs.drop A.numLoansMut) htake.symm
    simpa [RegionAbs.inSlotData, List.take_append_drop] using hsp
  rw [hzip]
  apply lookupSlotDataVal_append_of_forall_ne
  intro q hq heq
  have hq1 := (List.of_mem_zip hq).1
  rcases List.mem_map.mp hq1 with ⟨⟨ℓ', d'⟩, _, hq_eq⟩
  rw [← hq_eq] at heq; cases heq

theorem mergeAbs_outSlotData_borrows_eq {A : RegionAbs} {outHVs : List DataVal}
    (hlen : outHVs.length = A.numOutSlots) (ℓ : Loan) (d : DataTy) :
    lookupSlotDataVal (A.outSlotData.zip outHVs) (.loan ℓ, d) =
      lookupLoanDataVal (A.borrowsMutData.zip (outHVs.take A.numBorrowsMut)) (ℓ, d) := by
  have hlen_b : (A.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length = A.numBorrowsMut := by
    rw [List.length_map, A.borrowsMutData_length, RegionAbs.numBorrowsMut_eq_numBorrowsMutI]
  have hzip : A.outSlotData.zip outHVs =
      (A.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (outHVs.take A.numBorrowsMut) ++
      A.projBorrowsData.zip (outHVs.drop A.numBorrowsMut) := by
    have htake : (outHVs.take A.numBorrowsMut).length = (A.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length := by
      rw [hlen_b, List.length_take]; simp only [RegionAbs.numOutSlots_eq] at hlen; omega
    have hsp := @List.zip_append _ _ (A.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d')))
      A.projBorrowsData (outHVs.take A.numBorrowsMut) (outHVs.drop A.numBorrowsMut) htake.symm
    simpa [RegionAbs.outSlotData, List.take_append_drop] using hsp
  have hno_proj : ∀ q ∈ A.projBorrowsData.zip (outHVs.drop A.numBorrowsMut), q.1 ≠ (SlotKey.loan ℓ, d) := by
    intro q hq heq
    have hq1 : q.1 ∈ A.projBorrowsData := (List.of_mem_zip hq).1
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hq1
    cases p with
    | projBorrows σ τ R =>
      simp only [AbsProj.projBorrowsSlotData?] at hp
      cases hg : giveBackDataTy? R τ with
      | none => simp [hg] at hp
      | some _ => simp [hg] at hp; rw [← hp] at heq; cases heq
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
  rw [hzip, lookupSlotDataVal_append_right_none _ _ _ hno_proj]
  exact lookupSlotDataVal_map_loan A.borrowsMutData (outHVs.take A.numBorrowsMut) ℓ d

theorem mergeAbs_outSlotData_proj_eq {A : RegionAbs} {outHVs : List DataVal}
    (hlen : outHVs.length = A.numOutSlots) (σ : SymId) (R : List RegionVar) (d : DataTy) :
    lookupSlotDataVal (A.outSlotData.zip outHVs) (.symProj σ R, d) =
      lookupSlotDataVal (A.projBorrowsData.zip (outHVs.drop A.numBorrowsMut)) (.symProj σ R, d) := by
  have hlen_b : (A.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length = A.numBorrowsMut := by
    rw [List.length_map, A.borrowsMutData_length, RegionAbs.numBorrowsMut_eq_numBorrowsMutI]
  have hzip : A.outSlotData.zip outHVs =
      (A.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (outHVs.take A.numBorrowsMut) ++
      A.projBorrowsData.zip (outHVs.drop A.numBorrowsMut) := by
    have htake : (outHVs.take A.numBorrowsMut).length = (A.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length := by
      rw [hlen_b, List.length_take]; simp only [RegionAbs.numOutSlots_eq] at hlen; omega
    have hsp := @List.zip_append _ _ (A.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d')))
      A.projBorrowsData (outHVs.take A.numBorrowsMut) (outHVs.drop A.numBorrowsMut) htake.symm
    simpa [RegionAbs.outSlotData, List.take_append_drop] using hsp
  rw [hzip]
  apply lookupSlotDataVal_append_of_forall_ne
  intro q hq heq
  have hq1 := (List.of_mem_zip hq).1
  rcases List.mem_map.mp hq1 with ⟨⟨ℓ', d'⟩, _, hq_eq⟩
  rw [← hq_eq] at heq; cases heq

theorem mergeAbs_lookup_loan_cancelProj {A₀ A₁ A : RegionAbs}
    {inHVs outHVs₁ : List DataVal}
    (h_in : inHVs.length = A.numInSlots) (h_out1 : outHVs₁.length = A₁.numOutSlots)
    (ℓ : Loan) (d : DataTy) :
    lookupSlotDataVal (cancelProjOutTable A₀ A₁ (A₁.outSlotData.zip outHVs₁) ++
      A₁.outSlotData.zip outHVs₁ ++ A.inSlotData.zip inHVs) (.loan ℓ, d) =
      lookupLoanDataVal (A₁.borrowsMutData.zip (outHVs₁.take A₁.numBorrowsMut) ++
        A.loansMutData.zip (inHVs.take A.numLoansMut)) (ℓ, d) := by
  rw [List.append_assoc, lookupSlotDataVal_cancelProjOutTable_loan]
  have h1 : A₁.outSlotData.zip outHVs₁ =
      (A₁.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (outHVs₁.take A₁.numBorrowsMut) ++
      A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut) := by
    have htk : (outHVs₁.take A₁.numBorrowsMut).length = (A₁.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length := by
      rw [List.length_map, A₁.borrowsMutData_length, RegionAbs.numBorrowsMut_eq_numBorrowsMutI, List.length_take]
      simp only [RegionAbs.numOutSlots_eq, RegionAbs.numBorrowsMut_eq_numBorrowsMutI] at h_out1; omega
    have hsp := @List.zip_append _ _ (A₁.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d')))
      A₁.projBorrowsData (outHVs₁.take A₁.numBorrowsMut) (outHVs₁.drop A₁.numBorrowsMut) htk.symm
    simpa [RegionAbs.outSlotData, List.take_append_drop] using hsp
  have hA : A.inSlotData.zip inHVs =
      (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (inHVs.take A.numLoansMut) ++
      A.projLoansData.zip (inHVs.drop A.numLoansMut) := by
    have htk : (inHVs.take A.numLoansMut).length = (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length := by
      rw [List.length_map, A.loansMutData_length, RegionAbs.numLoansMut_eq_numLoansMutI, List.length_take]
      simp only [RegionAbs.numInSlots_eq, RegionAbs.numLoansMut_eq_numLoansMutI] at h_in; omega
    have hsp := @List.zip_append _ _ (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d')))
      A.projLoansData (inHVs.take A.numLoansMut) (inHVs.drop A.numLoansMut) htk.symm
    simpa [RegionAbs.inSlotData, List.take_append_drop] using hsp
  have hno_p1 : ∀ q ∈ A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut), q.1 ≠ (SlotKey.loan ℓ, d) := by
    intro q hq heq
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp (List.of_mem_zip hq).1
    cases p with
    | projBorrows σ τ R =>
      simp only [AbsProj.projBorrowsSlotData?] at hp
      cases hg : giveBackDataTy? R τ with
      | none => simp [hg] at hp
      | some _ => simp [hg] at hp; rw [← hp] at heq; cases heq
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
  have hno_pA : ∀ q ∈ A.projLoansData.zip (inHVs.drop A.numLoansMut), q.1 ≠ (SlotKey.loan ℓ, d) := by
    intro q hq heq
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp (List.of_mem_zip hq).1
    cases p with
    | projLoans σ τ R =>
      simp only [AbsProj.projLoansSlotData?] at hp
      cases hg : giveBackDataTy? R τ with
      | none => simp [hg] at hp
      | some _ => simp [hg] at hp; rw [← hp] at heq; cases heq
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
  have hcomb : lookupSlotDataVal (A₁.outSlotData.zip outHVs₁ ++ A.inSlotData.zip inHVs) (.loan ℓ, d) =
      lookupSlotDataVal ((A₁.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (outHVs₁.take A₁.numBorrowsMut) ++
        (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (inHVs.take A.numLoansMut)) (.loan ℓ, d) := by
    rw [h1, hA]
    simp only [lookupSlotDataVal, List.findSome?_append]
    have hn1 : (A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut)).findSome?
        (fun (q, dv) => if q == (SlotKey.loan ℓ, d) then some dv else none) = none := by
      rw [List.findSome?_eq_none_iff]; intro q hq; simp [hno_p1 q hq]
    have hnA : (A.projLoansData.zip (inHVs.drop A.numLoansMut)).findSome?
        (fun (q, dv) => if q == (SlotKey.loan ℓ, d) then some dv else none) = none := by
      rw [List.findSome?_eq_none_iff]; intro q hq; simp [hno_pA q hq]
    rw [hn1, hnA]; simp
  rw [hcomb]
  have hzip_map : (A₁.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (outHVs₁.take A₁.numBorrowsMut) ++
      (A.loansMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (inHVs.take A.numLoansMut) =
      ((A₁.borrowsMutData ++ A.loansMutData).map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip
        (outHVs₁.take A₁.numBorrowsMut ++ inHVs.take A.numLoansMut) := by
    rw [List.map_append]
    refine (List.zip_append ?_).symm
    rw [List.length_map, A₁.borrowsMutData_length, RegionAbs.numBorrowsMut_eq_numBorrowsMutI, List.length_take]
    simp only [RegionAbs.numOutSlots_eq, RegionAbs.numBorrowsMut_eq_numBorrowsMutI] at h_out1; omega
  rw [hzip_map, lookupSlotDataVal_map_loan]
  congr 1
  refine List.zip_append ?_
  rw [A₁.borrowsMutData_length, RegionAbs.numBorrowsMut_eq_numBorrowsMutI, List.length_take]
  simp only [RegionAbs.numOutSlots_eq, RegionAbs.numBorrowsMut_eq_numBorrowsMutI] at h_out1; omega

theorem mergeAbs_lookup_loan_out {A₀ A₁ : RegionAbs}
    {outHVs₀ outHVs₁ : List DataVal}
    (h_out0 : outHVs₀.length = A₀.numOutSlots) (h_out1 : outHVs₁.length = A₁.numOutSlots)
    (ℓ : Loan) (d : DataTy) :
    lookupSlotDataVal (A₀.outSlotData.zip outHVs₀ ++ A₁.outSlotData.zip outHVs₁) (.loan ℓ, d) =
      lookupLoanDataVal (A₀.borrowsMutData.zip (outHVs₀.take A₀.numBorrowsMut) ++
        A₁.borrowsMutData.zip (outHVs₁.take A₁.numBorrowsMut)) (ℓ, d) := by
  have h0 : A₀.outSlotData.zip outHVs₀ =
      (A₀.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (outHVs₀.take A₀.numBorrowsMut) ++
      A₀.projBorrowsData.zip (outHVs₀.drop A₀.numBorrowsMut) := by
    have htk : (outHVs₀.take A₀.numBorrowsMut).length = (A₀.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length := by
      rw [List.length_map, A₀.borrowsMutData_length, RegionAbs.numBorrowsMut_eq_numBorrowsMutI, List.length_take]
      simp only [RegionAbs.numOutSlots_eq, RegionAbs.numBorrowsMut_eq_numBorrowsMutI] at h_out0; omega
    have hsp := @List.zip_append _ _ (A₀.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d')))
      A₀.projBorrowsData (outHVs₀.take A₀.numBorrowsMut) (outHVs₀.drop A₀.numBorrowsMut) htk.symm
    simpa [RegionAbs.outSlotData, List.take_append_drop] using hsp
  have h1 : A₁.outSlotData.zip outHVs₁ =
      (A₁.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (outHVs₁.take A₁.numBorrowsMut) ++
      A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut) := by
    have htk : (outHVs₁.take A₁.numBorrowsMut).length = (A₁.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).length := by
      rw [List.length_map, A₁.borrowsMutData_length, RegionAbs.numBorrowsMut_eq_numBorrowsMutI, List.length_take]
      simp only [RegionAbs.numOutSlots_eq, RegionAbs.numBorrowsMut_eq_numBorrowsMutI] at h_out1; omega
    have hsp := @List.zip_append _ _ (A₁.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d')))
      A₁.projBorrowsData (outHVs₁.take A₁.numBorrowsMut) (outHVs₁.drop A₁.numBorrowsMut) htk.symm
    simpa [RegionAbs.outSlotData, List.take_append_drop] using hsp
  have hno_p0 : ∀ q ∈ A₀.projBorrowsData.zip (outHVs₀.drop A₀.numBorrowsMut), q.1 ≠ (SlotKey.loan ℓ, d) := by
    intro q hq heq
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp (List.of_mem_zip hq).1
    cases p with
    | projBorrows σ τ R =>
      simp only [AbsProj.projBorrowsSlotData?] at hp
      cases hg : giveBackDataTy? R τ with
      | none => simp [hg] at hp
      | some _ => simp [hg] at hp; rw [← hp] at heq; cases heq
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
  have hno_p1 : ∀ q ∈ A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut), q.1 ≠ (SlotKey.loan ℓ, d) := by
    intro q hq heq
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp (List.of_mem_zip hq).1
    cases p with
    | projBorrows σ τ R =>
      simp only [AbsProj.projBorrowsSlotData?] at hp
      cases hg : giveBackDataTy? R τ with
      | none => simp [hg] at hp
      | some _ => simp [hg] at hp; rw [← hp] at heq; cases heq
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
  have hcomb : lookupSlotDataVal (A₀.outSlotData.zip outHVs₀ ++ A₁.outSlotData.zip outHVs₁) (.loan ℓ, d) =
      lookupSlotDataVal ((A₀.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (outHVs₀.take A₀.numBorrowsMut) ++
        (A₁.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (outHVs₁.take A₁.numBorrowsMut)) (.loan ℓ, d) := by
    rw [h0, h1]
    simp only [lookupSlotDataVal, List.findSome?_append]
    have hn0 : (A₀.projBorrowsData.zip (outHVs₀.drop A₀.numBorrowsMut)).findSome?
        (fun (q, dv) => if q == (SlotKey.loan ℓ, d) then some dv else none) = none := by
      rw [List.findSome?_eq_none_iff]; intro q hq; simp [hno_p0 q hq]
    have hn1 : (A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut)).findSome?
        (fun (q, dv) => if q == (SlotKey.loan ℓ, d) then some dv else none) = none := by
      rw [List.findSome?_eq_none_iff]; intro q hq; simp [hno_p1 q hq]
    rw [hn0, hn1]; simp
  rw [hcomb]
  have hzip_map : (A₀.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (outHVs₀.take A₀.numBorrowsMut) ++
      (A₁.borrowsMutData.map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip (outHVs₁.take A₁.numBorrowsMut) =
      ((A₀.borrowsMutData ++ A₁.borrowsMutData).map (fun (ℓ', d') => (SlotKey.loan ℓ', d'))).zip
        (outHVs₀.take A₀.numBorrowsMut ++ outHVs₁.take A₁.numBorrowsMut) := by
    rw [List.map_append]
    refine (List.zip_append ?_).symm
    rw [List.length_map, A₀.borrowsMutData_length, RegionAbs.numBorrowsMut_eq_numBorrowsMutI, List.length_take]
    simp only [RegionAbs.numOutSlots_eq, RegionAbs.numBorrowsMut_eq_numBorrowsMutI] at h_out0; omega
  rw [hzip_map, lookupSlotDataVal_map_loan]
  congr 1
  refine List.zip_append ?_
  rw [A₀.borrowsMutData_length, RegionAbs.numBorrowsMut_eq_numBorrowsMutI, List.length_take]
  simp only [RegionAbs.numOutSlots_eq, RegionAbs.numBorrowsMut_eq_numBorrowsMutI] at h_out0; omega

private theorem list_getElem?_eq_some_of_mem {α : Type} {xs : List α} {x : α} (h : x ∈ xs) :
    ∃ i : Nat, xs[i]? = some x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨0, rfl⟩
    · obtain ⟨i, hi⟩ := ih h'; exact ⟨i + 1, hi⟩

private theorem findSome?_eq_some_of_unique {α β : Type} (f : α → Option β) (xs : List α)
    (i : Nat) (x : α) (b : β) (hi : xs[i]? = some x) (hfx : f x = some b)
    (huniq : ∀ j y, xs[j]? = some y → (f y).isSome = Bool.true → j = i) :
    xs.findSome? f = some b := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons z zs ih =>
    dsimp only [List.findSome?_cons]
    cases i with
    | zero =>
      dsimp only [List.getElem?_cons_zero] at hi
      cases hi; rw [hfx]
    | succ i' =>
      dsimp only [List.getElem?_cons_succ] at hi
      have hz : f z = none := by
        cases hfz : f z with
        | none => rfl
        | some b' =>
          have h0 : 0 = i' + 1 := huniq 0 z rfl (by simp [hfz])
          cases h0
      rw [hz]
      refine ih i' hi (fun j y hj hfy => ?_)
      have hsucc := huniq (j + 1) y hj hfy
      exact Nat.succ.inj hsucc

private theorem cancelProjOutTable_lookup_canc {A₀ A₁ A : RegionAbs}
    {inHVs outHVs₁ : List DataVal} {σ : SymId} {τ₀ τ₁ : Ty} {R₀ R₁ : List RegionVar} {d : DataTy}
    (hp₀ : AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs)
    (hp₁ : AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs)
    (hmatch : projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true)
    (hgb₀ : giveBackDataTy? R₀ τ₀ = some d)
    (hnd_in0 : A₀.projLoansData.Nodup)
    (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (h_out1 : outHVs₁.length = A₁.numOutSlots) :
    lookupSlotDataVal (cancelProjOutTable A₀ A₁ (A₁.outSlotData.zip outHVs₁) ++
        A₁.outSlotData.zip outHVs₁ ++ A.inSlotData.zip inHVs) (.symProj σ R₀, d) =
      lookupSlotDataVal (A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut)) (.symProj σ R₁, d) := by
  have hgb₁ : giveBackDataTy? R₁ τ₁ = some d := by
    rw [← giveBackDataTy?_eq_of_projMaskMatch hmatch, hgb₀]
  let outTable₁ := A₁.outSlotData.zip outHVs₁
  let f₁ : AbsProj → Option DataVal := fun
    | .projBorrows σ' τ' R' =>
      if (σ' == σ) && projMaskMatch τ₀ R₀ τ' R' then
        (giveBackDataTy? R' τ').map (fun dty' => lookupSlotDataVal outTable₁ (.symProj σ' R', dty'))
      else none
    | _ => none
  have hf₁_p1 : f₁ (.projBorrows σ τ₁ R₁) = some (lookupSlotDataVal outTable₁ (.symProj σ R₁, d)) := by
    dsimp only [f₁]
    simp [hmatch, hgb₁]
  obtain ⟨i₁, hi₁⟩ := list_getElem?_eq_some_of_mem hp₁
  have hfind₁ : A₁.projs.findSome? f₁ = some (lookupSlotDataVal outTable₁ (.symProj σ R₁, d)) := by
    refine findSome?_eq_some_of_unique f₁ A₁.projs i₁ (.projBorrows σ τ₁ R₁) _ hi₁ hf₁_p1 ?_
    intro j₁ y hj₁ hfy
    cases y with
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => simp [f₁] at hfy
    | projBorrows σ' τ₁' R₁' =>
      dsimp only [f₁] at hfy
      by_cases hcond : ((σ' == σ) && projMaskMatch τ₀ R₀ τ₁' R₁') = Bool.true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨hσ, hmatch'⟩
        subst hσ
        rcases Classical.em (j₁ = i₁) with rfl | hne
        · rfl
        · exfalso
          exact (RegionAbs.uniqProjCancel_spec huniqProjCancel).2 i₁ j₁ σ' τ₁ R₁ τ₁' R₁' (Ne.symm hne)
            hi₁ hj₁ τ₀ R₀ hp₀ ⟨hmatch, hmatch'⟩
      · have hcf : ((σ' == σ) && projMaskMatch τ₀ R₀ τ₁' R₁') = Bool.false :=
          Bool.eq_false_iff.mpr hcond
        simp [hcf] at hfy
  let f₀ : AbsProj → Option ((SlotKey × DataTy) × DataVal) := fun
    | .projLoans σ' τ' R' =>
      match giveBackDataTy? R' τ' with
      | some dty' =>
        match A₁.projs.findSome? (fun
          | .projBorrows σ'' τ'' R'' =>
            if (σ'' == σ') && projMaskMatch τ' R' τ'' R'' then
              (giveBackDataTy? R'' τ'').map (fun dty'' => lookupSlotDataVal outTable₁ (.symProj σ'' R'', dty''))
            else none
          | _ => none) with
        | some dv => some ((.symProj σ' R', dty'), dv)
        | none => none
      | none => none
    | _ => none
  have hmem_canc : ((SlotKey.symProj σ R₀, d), lookupSlotDataVal outTable₁ (.symProj σ R₁, d)) ∈
      cancelProjOutTable A₀ A₁ outTable₁ := by
    dsimp only [cancelProjOutTable]
    refine List.mem_filterMap.mpr ⟨.projLoans σ τ₀ R₀, hp₀, ?_⟩
    change f₀ (.projLoans σ τ₀ R₀) = some _
    dsimp only [f₀]
    rw [hgb₀]; dsimp only
    change (match A₁.projs.findSome? f₁ with | some dv => some ((SlotKey.symProj σ R₀, d), dv) | none => none) = some _
    rw [hfind₁]
  have hnd_keys : ((cancelProjOutTable A₀ A₁ outTable₁).map Prod.fst).Nodup := by
    have hpf : ∀ p kv, f₀ p = some kv → AbsProj.projLoansSlotData? p = some kv.1 := by
      have hopt_fst : ∀ (opt : Option DataVal) (a : SlotKey × DataTy) (kv : (SlotKey × DataTy) × DataVal),
          (match opt with | some dv => some (a, dv) | none => none) = some kv → a = kv.1 := by
        rintro (⟨dv⟩ | ⟨⟩) a kv h <;> cases h <;> rfl
      intro p kv hp_f
      cases p with
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp_f
      | projLoans σ'' τ'' R'' =>
        dsimp only [f₀, AbsProj.projLoansSlotData?] at hp_f ⊢
        cases hg'' : giveBackDataTy? R'' τ'' with
        | none => simp [hg''] at hp_f
        | some dty'' =>
          rw [hg''] at hp_f
          dsimp only at hp_f ⊢
          exact congrArg some (hopt_fst _ _ _ hp_f)
    have hgen : ∀ (ps : List AbsProj), (ps.filterMap AbsProj.projLoansSlotData?).Nodup →
        ((ps.filterMap f₀).map Prod.fst).Nodup := fun ps hnd => by
      induction ps with
      | nil => simp
      | cons p ps ih =>
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih hnd
        | projLoans σ' τ' R' =>
          simp only [List.filterMap_cons, AbsProj.projLoansSlotData?] at hnd
          simp only [List.filterMap_cons]
          cases hg : giveBackDataTy? R' τ' with
          | none =>
            simp only [hg, Option.map_none] at hnd
            have hnone : f₀ (.projLoans σ' τ' R') = none := by simp [f₀, hg]
            rw [hnone]; exact ih hnd
          | some dty' =>
            simp only [hg, Option.map_some, List.nodup_cons] at hnd
            cases hf_p : f₀ (.projLoans σ' τ' R') with
            | none => exact ih hnd.2
            | some kv =>
              have hkv1 : kv.1 = (.symProj σ' R', dty') := by
                have hs := hpf (.projLoans σ' τ' R') kv hf_p
                simp [AbsProj.projLoansSlotData?, hg] at hs
                exact hs.symm
              rw [List.map_cons, List.nodup_cons, hkv1]
              refine ⟨fun hm => hnd.1 ?_, ih hnd.2⟩
              rcases List.mem_map.mp hm with ⟨⟨k, v⟩, hkv, hk⟩
              rcases List.mem_filterMap.mp hkv with ⟨q, hq, hfq⟩
              have hqs := hpf q (k, v) hfq
              dsimp only at hk; rw [hk] at hqs
              exact List.mem_filterMap.mpr ⟨q, hq, hqs⟩
    exact hgen A₀.projs hnd_in0
  have hlook_find_some : ∀ (tbl : List ((SlotKey × DataTy) × DataVal)) (k : SlotKey × DataTy) (v : DataVal),
      (tbl.map Prod.fst).Nodup → (k, v) ∈ tbl →
      tbl.findSome? (fun (q, dv) => if q == k then some dv else none) = some v := by
    intro tbl k v hnd_t hm
    induction tbl with
    | nil => cases hm
    | cons e tbl ih =>
      rw [List.map_cons, List.nodup_cons] at hnd_t
      simp only [List.findSome?_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp
      · have hne : e.1 ≠ k := fun he => hnd_t.1 (he ▸ List.mem_map.mpr ⟨(k, v), hm', rfl⟩)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd_t.2 hm'
  have hfind_canc := hlook_find_some (cancelProjOutTable A₀ A₁ outTable₁) (.symProj σ R₀, d)
    (lookupSlotDataVal outTable₁ (.symProj σ R₁, d)) hnd_keys hmem_canc
  rw [List.append_assoc, lookupSlotDataVal, List.findSome?_append, hfind_canc]
  exact mergeAbs_outSlotData_proj_eq h_out1 σ R₁ d

private theorem findSome?_eq_some_exists {α β : Type} (f : α → Option β) (xs : List α) {b : β}
    (h : xs.findSome? f = some b) : ∃ x ∈ xs, f x = some b := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    dsimp only [List.findSome?_cons] at h
    cases hfy : f y with
    | some b' => rw [hfy] at h; cases h; exact ⟨y, List.mem_cons_self, hfy⟩
    | none => rw [hfy] at h; obtain ⟨x, hx, hfx⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

private theorem cancelProjOutTable_lookup_uncanc {A₀ A₁ A : RegionAbs}
    {inHVs outHVs₁ : List DataVal} {σ : SymId} {τ₀ : Ty} {R₀ : List RegionVar} {d : DataTy}
    (hpA : AbsProj.projLoans σ τ₀ R₀ ∈ A.projs)
    (hp₀ : AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs)
    (hnoUncancProj : ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
      AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs → AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (h_in : inHVs.length = A.numInSlots) :
    lookupSlotDataVal (cancelProjOutTable A₀ A₁ (A₁.outSlotData.zip outHVs₁) ++
        A₁.outSlotData.zip outHVs₁ ++ A.inSlotData.zip inHVs) (.symProj σ R₀, d) =
      lookupSlotDataVal (A.projLoansData.zip (inHVs.drop A.numLoansMut)) (.symProj σ R₀, d) := by
  have hno_b1 : ∀ τ₁ R₁, AbsProj.projBorrows σ τ₁ R₁ ∉ A₁.projs := fun τ₁ R₁ hm =>
    (hnoUncancProj σ τ₀ τ₁ R₀ R₁ hp₀ hm).1 hpA
  rw [List.append_assoc]
  rw [lookupSlotDataVal_append_of_forall_ne]
  · rw [lookupSlotDataVal_append_of_forall_ne]
    · exact mergeAbs_inSlotData_proj_eq h_in σ R₀ d
    · intro q hq heq
      have hq1 := (List.of_mem_zip hq).1
      rcases List.mem_append.mp hq1 with hbm | hpb
      · rcases List.mem_map.mp hbm with ⟨⟨ℓ, d'⟩, _, hql⟩
        rw [← hql] at heq; cases heq
      · obtain ⟨p, hp, hfp⟩ := List.mem_filterMap.mp hpb
        cases p with
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hfp
        | projBorrows σ' τ₁ R₁ =>
          simp only [AbsProj.projBorrowsSlotData?] at hfp
          cases hg : giveBackDataTy? R₁ τ₁ with
          | none => simp [hg] at hfp
          | some _ => simp [hg] at hfp; rw [← hfp] at heq; cases heq; exact hno_b1 τ₁ _ hp
  · intro q hq heq
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hq
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hp
    | projLoans σ' τ' R' =>
      dsimp only at hp
      cases hg : giveBackDataTy? R' τ' with
      | none => simp [hg] at hp
      | some d' =>
        simp only [hg] at hp
        split at hp
        · next dv hfind =>
          cases hp
          dsimp only at heq; cases heq
          obtain ⟨p₁, hp₁, hfp₁⟩ := findSome?_eq_some_exists _ _ hfind
          cases p₁ with
          | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hfp₁
          | projBorrows σ'' τ'' R'' =>
            dsimp only at hfp₁
            by_cases hcond : ((σ'' == σ) && projMaskMatch τ' R₀ τ'' R'') = Bool.true
            · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨rfl, _⟩
              exact hno_b1 τ'' R'' hp₁
            · have hcf : ((σ'' == σ) && projMaskMatch τ' R₀ τ'' R'') = Bool.false :=
                Bool.eq_false_iff.mpr hcond
              simp [hcf] at hfp₁
        · cases hp

private theorem canc_projMut_transfer {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {A₀ A₁ A : RegionAbs} {inHVs outHVs₁ : List DataVal}
    (canc : List (AbsProj × AbsProj))
    (hspec : ∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
      c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
      projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true)
    (hp₀_sub : ∀ c ∈ canc, c.1 ∈ A₀.projs)
    (hp₁_sub : ∀ c ∈ canc, c.2 ∈ A₁.projs)
    (hnd_in0 : A₀.projLoansData.Nodup)
    (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (h_out1 : outHVs₁.length = A₁.numOutSlots) :
    projMutListSep (GF := GF) γt S_sym ((canc.map Prod.snd).filterMap AbsProj.projBorrowsTyped?)
        (((canc.map Prod.snd).filterMap AbsProj.projBorrowsTyped?).map fun x =>
          lookupSlotDataVal (A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut)) (projTypedSlot x)) ⊢
      projMutListSep γt S_sym ((canc.map Prod.fst).filterMap AbsProj.projLoansTyped?)
        (((canc.map Prod.fst).filterMap AbsProj.projLoansTyped?).map fun x =>
          lookupSlotDataVal (cancelProjOutTable A₀ A₁ (A₁.outSlotData.zip outHVs₁) ++
            A₁.outSlotData.zip outHVs₁ ++ A.inSlotData.zip inHVs) (projTypedSlot x)) := by
  induction canc with
  | nil => exact .rfl
  | cons c canc ih =>
    obtain ⟨σ, τ₀, R₀, τ₁, R₁, heq, hmatch, hnr⟩ := hspec c List.mem_cons_self
    have hc0 : AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs := by
      have := hp₀_sub c List.mem_cons_self; rw [heq] at this; exact this
    have hc1 : AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs := by
      have := hp₁_sub c List.mem_cons_self; rw [heq] at this; exact this
    have hgb_eq := giveBackDataTy?_eq_of_projMaskMatch hmatch
    have ih' := ih (fun d hd => hspec d (List.mem_cons_of_mem _ hd))
      (fun d hd => hp₀_sub d (List.mem_cons_of_mem _ hd))
      (fun d hd => hp₁_sub d (List.mem_cons_of_mem _ hd))
    rw [List.map_cons, List.map_cons, heq]
    dsimp only [List.filterMap_cons, AbsProj.projBorrowsTyped?, AbsProj.projLoansTyped?]
    cases hgb₀ : giveBackDataTy? R₀ τ₀ with
    | none =>
      have hgb₁ : giveBackDataTy? R₁ τ₁ = none := by rw [← hgb_eq, hgb₀]
      rw [hgb₁]; exact ih'
    | some d =>
      have hgb₁ : giveBackDataTy? R₁ τ₁ = some d := by rw [← hgb_eq, hgb₀]
      rw [hgb₁]
      dsimp only [Option.map_some, List.map_cons, projMutListSep]
      have hdv_eq := cancelProjOutTable_lookup_canc (A := A) (inHVs := inHVs)
        hc0 hc1 hmatch hgb₀ hnd_in0 huniqProjCancel h_out1
      have hatom : projMutAtom (GF := GF) γt S_sym σ τ₁ R₁
            (lookupSlotDataVal (A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut))
              (projTypedSlot ((σ, τ₁, R₁), d))) ⊢
          projMutAtom γt S_sym σ τ₀ R₀
            (lookupSlotDataVal (cancelProjOutTable A₀ A₁ (A₁.outSlotData.zip outHVs₁) ++
              A₁.outSlotData.zip outHVs₁ ++ A.inSlotData.zip inHVs)
              (projTypedSlot ((σ, τ₀, R₀), d))) := by
        dsimp only [projTypedSlot] at hdv_eq ⊢
        rw [hdv_eq]
        exact absProjMutCancel hmatch hnr
      exact BI.sep_mono hatom ih'

private theorem filterMap_projLoansTyped?_canc_snd {canc : List (AbsProj × AbsProj)}
    (hspec : ∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
      c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
      projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true) :
    (canc.map Prod.snd).filterMap AbsProj.projLoansTyped? = [] := by
  induction canc with
  | nil => rfl
  | cons c canc ih =>
    obtain ⟨_, _, _, _, _, heq, _⟩ := hspec c List.mem_cons_self
    rw [List.map_cons, heq]
    exact ih fun d hd => hspec d (List.mem_cons_of_mem _ hd)

private theorem filterMap_projBorrowsTyped?_canc_fst {canc : List (AbsProj × AbsProj)}
    (hspec : ∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
      c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
      projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true) :
    (canc.map Prod.fst).filterMap AbsProj.projBorrowsTyped? = [] := by
  induction canc with
  | nil => rfl
  | cons c canc ih =>
    obtain ⟨_, _, _, _, _, heq, _⟩ := hspec c List.mem_cons_self
    rw [List.map_cons, heq]
    exact ih fun d hd => hspec d (List.mem_cons_of_mem _ hd)

private theorem lookupSlotDataVal_zip_map_idem
    {xs : List ((SymId × Ty × List RegionVar) × DataTy)}
    (hnd : (xs.map projTypedSlot).Nodup)
    (tbl : List ((SlotKey × DataTy) × DataVal))
    {z : (SymId × Ty × List RegionVar) × DataTy} (hz : z ∈ xs) :
    lookupSlotDataVal ((xs.map projTypedSlot).zip (xs.map fun x => lookupSlotDataVal tbl (projTypedSlot x)))
        (projTypedSlot z) =
      lookupSlotDataVal tbl (projTypedSlot z) := by
  induction xs with
  | nil => cases hz
  | cons w ws ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.map_cons, List.zip_cons_cons, lookupSlotDataVal, List.findSome?_cons]
    rcases List.mem_cons.mp hz with rfl | hzw
    · simp
    · have hne : projTypedSlot w ≠ projTypedSlot z := fun he => hnd.1 (he ▸ List.mem_map_of_mem hzw)
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hzw

private theorem lookupSlotDataVal_append_of_mem_fst
    (xs ys : List ((SlotKey × DataTy) × DataVal)) (k : SlotKey × DataTy)
    (hk : k ∈ xs.map Prod.fst) :
    lookupSlotDataVal (xs ++ ys) k = lookupSlotDataVal xs k := by
  induction xs with
  | nil => cases hk
  | cons e es ih =>
    rw [List.map_cons] at hk
    simp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
    rcases List.mem_cons.mp hk with rfl | hk'
    · simp
    · by_cases heq : e.1 = k
      · simp [heq]
      · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]; exact ih hk'

private theorem absProjMut_split_in {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {A A₁ : RegionAbs} {uncanc₀ uncanc₁ : List AbsProj}
    (hpA : A.projs.Perm (uncanc₀ ++ uncanc₁))
    (hp_in1 : (A₁.projs.filterMap AbsProj.projLoansTyped?).Perm (uncanc₁.filterMap AbsProj.projLoansTyped?))
    (hnd_inA : ((A.projs.filterMap AbsProj.projLoansTyped?).map projTypedSlot).Nodup)
    {inHVs : List DataVal} (h_in : inHVs.length = A.numInSlots) :
    absProjMutInputs (GF := GF) γt S_sym A.projs (inHVs.drop A.numLoansMut) ⊢
      projMutListSep γt S_sym (uncanc₀.filterMap AbsProj.projLoansTyped?)
        ((uncanc₀.filterMap AbsProj.projLoansTyped?).map fun x =>
          lookupSlotDataVal (A.projLoansData.zip (inHVs.drop A.numLoansMut)) (projTypedSlot x)) ∗
      absProjMutInputs γt S_sym A₁.projs
        ((A₁.inSlotData.map (lookupSlotDataVal (A.inSlotData.zip inHVs))).drop A₁.numLoansMut) := by
  have hp_inA : (A.projs.filterMap AbsProj.projLoansTyped?).Perm
      (uncanc₀.filterMap AbsProj.projLoansTyped? ++ uncanc₁.filterMap AbsProj.projLoansTyped?) := by
    rw [← filterMap_append]; exact list_perm_filterMap AbsProj.projLoansTyped? hpA
  rw [absProjMutInputs_eq_projMutListSep, absProjMutInputs_eq_projMutListSep]
  have hlen_d : (inHVs.drop A.numLoansMut).length = (A.projs.filterMap AbsProj.projLoansTyped?).length := by
    rw [List.length_drop, h_in, RegionAbs.numInSlots_eq, ← filterMap_projLoansTyped?_map, List.length_map]
    omega
  refine (projMutListSep_perm hp_inA hnd_inA hlen_d).trans ?_
  rw [List.map_append]
  refine (projMutListSep_append (by simp)).mp.trans (BI.sep_mono ?_ ?_)
  · rw [filterMap_projLoansTyped?_map]; exact .rfl
  · have hnd_comb : ((uncanc₀.filterMap AbsProj.projLoansTyped? ++ uncanc₁.filterMap AbsProj.projLoansTyped?).map projTypedSlot).Nodup :=
      (hp_inA.map projTypedSlot).nodup_iff.mp hnd_inA
    have hnd_xs1 : ((uncanc₁.filterMap AbsProj.projLoansTyped?).map projTypedSlot).Nodup := by
      rw [List.map_append, List.nodup_append] at hnd_comb; exact hnd_comb.2.1
    refine (projMutListSep_perm hp_in1.symm hnd_xs1 (by simp)).trans ?_
    rw [projMutListSep_congr_hvs]
    have hdrop1 : (A₁.inSlotData.map (lookupSlotDataVal (A.inSlotData.zip inHVs))).drop A₁.numLoansMut =
        (A₁.projs.filterMap AbsProj.projLoansTyped?).map (fun x => lookupSlotDataVal (A.inSlotData.zip inHVs) (projTypedSlot x)) := by
      rw [RegionAbs.inSlotData, List.map_append, List.drop_left' (by
        rw [List.length_map, List.length_map, A₁.loansMutData_length, RegionAbs.numLoansMut_eq_numLoansMutI])]
      dsimp only [RegionAbs.projLoansData]
      rw [← filterMap_projLoansTyped?_map A₁.projs, List.map_map]; rfl
    rw [hdrop1]
    refine List.map_congr_left fun z hz => ?_
    rw [lookupSlotDataVal_zip_map_idem hnd_xs1 _ (hp_in1.subset hz), filterMap_projLoansTyped?_map]
    exact (mergeAbs_inSlotData_proj_eq h_in z.1.1 z.1.2.2 z.2).symm

private theorem absProjMut_feed_zero {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {A₀ A₁ A : RegionAbs} {canc : List (AbsProj × AbsProj)} {uncanc₀ uncanc₁ : List AbsProj}
    (hp₀ : A₀.projs.Perm (canc.map Prod.fst ++ uncanc₀))
    (hp₁ : A₁.projs.Perm (canc.map Prod.snd ++ uncanc₁))
    (hpA : A.projs.Perm (uncanc₀ ++ uncanc₁))
    (hspec : ∀ c ∈ canc, ∃ σ τ₀ R₀ τ₁ R₁,
      c = (.projLoans σ τ₀ R₀, .projBorrows σ τ₁ R₁) ∧
      projMaskMatch τ₀ R₀ τ₁ R₁ = Bool.true ∧ τ₀.noRawPtrRegions = Bool.true)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁, .projLoans σ τ₀ R₀ ∈ A₀.projs → .projBorrows σ τ₁ R₁ ∈ A₁.projs →
      .projLoans σ τ₀ R₀ ∉ A.projs ∧ .projBorrows σ τ₁ R₁ ∉ A.projs)
    (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (hnd_in0 : A₀.projLoansData.Nodup) (hnd_out1 : A₁.projBorrowsData.Nodup)
    {inHVs outHVs₁ : List DataVal} (h_in : inHVs.length = A.numInSlots) (h_out1 : outHVs₁.length = A₁.numOutSlots) :
    projMutListSep (GF := GF) γt S_sym (uncanc₀.filterMap AbsProj.projLoansTyped?)
        ((uncanc₀.filterMap AbsProj.projLoansTyped?).map fun x =>
          lookupSlotDataVal (A.projLoansData.zip (inHVs.drop A.numLoansMut)) (projTypedSlot x)) ∗
      absProjMutOutputs γt S_sym A₁.projs (outHVs₁.drop A₁.numBorrowsMut) ⊢
      absProjMutInputs γt S_sym A₀.projs
        ((A₀.inSlotData.map (lookupSlotDataVal
          (cancelProjOutTable A₀ A₁ (A₁.outSlotData.zip outHVs₁) ++
            A₁.outSlotData.zip outHVs₁ ++ A.inSlotData.zip inHVs))).drop A₀.numLoansMut) ∗
      projMutListSep γt S_sym (uncanc₁.filterMap AbsProj.projBorrowsTyped?)
        ((uncanc₁.filterMap AbsProj.projBorrowsTyped?).map fun x =>
          lookupSlotDataVal (A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut)) (projTypedSlot x)) := by
  have hp_in0 : (A₀.projs.filterMap AbsProj.projLoansTyped?).Perm
      ((canc.map Prod.fst).filterMap AbsProj.projLoansTyped? ++ uncanc₀.filterMap AbsProj.projLoansTyped?) := by
    rw [← filterMap_append]; exact list_perm_filterMap AbsProj.projLoansTyped? hp₀
  have hp_out1 : (A₁.projs.filterMap AbsProj.projBorrowsTyped?).Perm
      ((canc.map Prod.snd).filterMap AbsProj.projBorrowsTyped? ++ uncanc₁.filterMap AbsProj.projBorrowsTyped?) := by
    rw [← filterMap_append]; exact list_perm_filterMap AbsProj.projBorrowsTyped? hp₁
  rw [absProjMutOutputs_eq_projMutListSep, absProjMutInputs_eq_projMutListSep]
  have hlen_d1 : (outHVs₁.drop A₁.numBorrowsMut).length = (A₁.projs.filterMap AbsProj.projBorrowsTyped?).length := by
    rw [List.length_drop, h_out1, RegionAbs.numOutSlots_eq, ← filterMap_projBorrowsTyped?_map, List.length_map]
    omega
  have hnd_out1' : ((A₁.projs.filterMap AbsProj.projBorrowsTyped?).map projTypedSlot).Nodup := by
    rw [filterMap_projBorrowsTyped?_map]; exact hnd_out1
  iintro ⟨Hu0, H1⟩
  ihave H1p : projMutListSep (GF := GF) γt S_sym
      ((canc.map Prod.snd).filterMap AbsProj.projBorrowsTyped? ++ uncanc₁.filterMap AbsProj.projBorrowsTyped?)
      (((canc.map Prod.snd).filterMap AbsProj.projBorrowsTyped?).map (fun x =>
          lookupSlotDataVal (A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut)) (projTypedSlot x)) ++
        (uncanc₁.filterMap AbsProj.projBorrowsTyped?).map (fun x =>
          lookupSlotDataVal (A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut)) (projTypedSlot x))) $$ [H1]
  · rw [← List.map_append]
    dsimp only [RegionAbs.projBorrowsData]; rw [← filterMap_projBorrowsTyped?_map]
    iapply (projMutListSep_perm hp_out1 hnd_out1' hlen_d1); iexact H1
  icases (projMutListSep_append (by simp)).mp $$ H1p with ⟨Hc1, Hu1⟩
  isplitl [Hu0 Hc1]
  · have hc0 : ∀ c ∈ canc, c.1 ∈ A₀.projs := fun c hc => hp₀.symm.subset (List.mem_append_left _ (List.mem_map_of_mem hc))
    have hc1 : ∀ c ∈ canc, c.2 ∈ A₁.projs := fun c hc => hp₁.symm.subset (List.mem_append_left _ (List.mem_map_of_mem hc))
    have hnd_in0' : ((A₀.projs.filterMap AbsProj.projLoansTyped?).map projTypedSlot).Nodup := by
      rw [filterMap_projLoansTyped?_map]; exact hnd_in0
    have hnd_c0_u0 : (((canc.map Prod.fst).filterMap AbsProj.projLoansTyped? ++
        uncanc₀.filterMap AbsProj.projLoansTyped?).map projTypedSlot).Nodup :=
      (hp_in0.map projTypedSlot).nodup_iff.mp hnd_in0'
    let fullTbl := cancelProjOutTable A₀ A₁ (A₁.outSlotData.zip outHVs₁) ++
        A₁.outSlotData.zip outHVs₁ ++ A.inSlotData.zip inHVs
    ihave Hc0 : projMutListSep (GF := GF) γt S_sym ((canc.map Prod.fst).filterMap AbsProj.projLoansTyped?)
        (((canc.map Prod.fst).filterMap AbsProj.projLoansTyped?).map fun x => lookupSlotDataVal fullTbl (projTypedSlot x)) $$ [Hc1]
    · iapply (canc_projMut_transfer canc hspec hc0 hc1 hnd_in0 huniqProjCancel h_out1); iexact Hc1
    ihave Hu0' : projMutListSep (GF := GF) γt S_sym (uncanc₀.filterMap AbsProj.projLoansTyped?)
        ((uncanc₀.filterMap AbsProj.projLoansTyped?).map fun x => lookupSlotDataVal fullTbl (projTypedSlot x)) $$ [Hu0]
    · have hcon : (uncanc₀.filterMap AbsProj.projLoansTyped?).map
            (fun x => lookupSlotDataVal (A.projLoansData.zip (inHVs.drop A.numLoansMut)) (projTypedSlot x)) =
          (uncanc₀.filterMap AbsProj.projLoansTyped?).map (fun x => lookupSlotDataVal fullTbl (projTypedSlot x)) := by
        refine List.map_congr_left fun z hz => ?_
        obtain ⟨p, hp_u, hfp⟩ := List.mem_filterMap.mp hz
        cases p with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => cases hfp
        | projLoans σ τ R =>
          simp only [AbsProj.projLoansTyped?] at hfp
          cases hg : giveBackDataTy? R τ <;> simp [hg] at hfp
          rcases hfp with ⟨rfl, rfl⟩
          exact (cancelProjOutTable_lookup_uncanc
            (hpA.symm.subset (List.mem_append_left _ hp_u))
            (hp₀.symm.subset (List.mem_append_right _ hp_u)) hnoUncancProj h_in).symm
      rw [← hcon]; iexact Hu0
    ihave Hboth : projMutListSep (GF := GF) γt S_sym
        ((canc.map Prod.fst).filterMap AbsProj.projLoansTyped? ++ uncanc₀.filterMap AbsProj.projLoansTyped?)
        (((canc.map Prod.fst).filterMap AbsProj.projLoansTyped? ++ uncanc₀.filterMap AbsProj.projLoansTyped?).map
          fun x => lookupSlotDataVal fullTbl (projTypedSlot x)) $$ [Hc0 Hu0']
    · rw [List.map_append]; iapply (projMutListSep_append (by simp)).mpr; iframe Hc0 Hu0'
    have hdrop0 : (A₀.inSlotData.map (lookupSlotDataVal fullTbl)).drop A₀.numLoansMut =
        (A₀.projs.filterMap AbsProj.projLoansTyped?).map (fun x => lookupSlotDataVal fullTbl (projTypedSlot x)) := by
      rw [RegionAbs.inSlotData, List.map_append, List.drop_left' (by
        rw [List.length_map, List.length_map, A₀.loansMutData_length, RegionAbs.numLoansMut_eq_numLoansMutI])]
      dsimp only [RegionAbs.projLoansData]
      rw [← filterMap_projLoansTyped?_map, List.map_map]; rfl
    have hcon_fin : (A₀.projs.filterMap AbsProj.projLoansTyped?).map
          (fun x => lookupSlotDataVal ((canc.map Prod.fst).filterMap AbsProj.projLoansTyped? ++
            uncanc₀.filterMap AbsProj.projLoansTyped? |>.map projTypedSlot |>.zip
              (((canc.map Prod.fst).filterMap AbsProj.projLoansTyped? ++
                uncanc₀.filterMap AbsProj.projLoansTyped?).map fun x => lookupSlotDataVal fullTbl (projTypedSlot x)))
            (projTypedSlot x)) =
        (A₀.inSlotData.map (lookupSlotDataVal fullTbl)).drop A₀.numLoansMut := by
      rw [hdrop0]
      refine List.map_congr_left fun z hz => ?_
      exact lookupSlotDataVal_zip_map_idem hnd_c0_u0 fullTbl (hp_in0.subset hz)
    rw [← hcon_fin]
    iapply (projMutListSep_perm hp_in0.symm hnd_c0_u0 (by simp))
    iexact Hboth
  · iexact Hu1

private theorem absProjMut_join_out {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {A₀ A₁ A : RegionAbs} {uncanc₀ uncanc₁ : List AbsProj}
    (hpA : A.projs.Perm (uncanc₀ ++ uncanc₁))
    (hp_out0 : (A₀.projs.filterMap AbsProj.projBorrowsTyped?).Perm (uncanc₀.filterMap AbsProj.projBorrowsTyped?))
    (h_u1_sub : ∀ x ∈ uncanc₁.filterMap AbsProj.projBorrowsTyped?,
      projTypedSlot x ∈ A₁.projBorrowsData)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (hnd_out0 : A₀.projBorrowsData.Nodup)
    (hnd_outA : ((A.projs.filterMap AbsProj.projBorrowsTyped?).map projTypedSlot).Nodup)
    {outHVs₀ outHVs₁ : List DataVal}
    (h_out0 : outHVs₀.length = A₀.numOutSlots) (h_out1 : outHVs₁.length = A₁.numOutSlots) :
    absProjMutOutputs (GF := GF) γt S_sym A₀.projs (outHVs₀.drop A₀.numBorrowsMut) ∗
      projMutListSep γt S_sym (uncanc₁.filterMap AbsProj.projBorrowsTyped?)
        ((uncanc₁.filterMap AbsProj.projBorrowsTyped?).map fun x =>
          lookupSlotDataVal (A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut)) (projTypedSlot x)) ⊢
      absProjMutOutputs γt S_sym A.projs
        ((A.outSlotData.map (lookupSlotDataVal
          (A₀.outSlotData.zip outHVs₀ ++ A₁.outSlotData.zip outHVs₁))).drop A.numBorrowsMut) := by
  have hp_outA : (A.projs.filterMap AbsProj.projBorrowsTyped?).Perm
      (uncanc₀.filterMap AbsProj.projBorrowsTyped? ++ uncanc₁.filterMap AbsProj.projBorrowsTyped?) := by
    rw [← filterMap_append]; exact list_perm_filterMap AbsProj.projBorrowsTyped? hpA
  rw [absProjMutOutputs_eq_projMutListSep, absProjMutOutputs_eq_projMutListSep]
  have hlen_d0 : (outHVs₀.drop A₀.numBorrowsMut).length = (A₀.projs.filterMap AbsProj.projBorrowsTyped?).length := by
    rw [List.length_drop, h_out0, RegionAbs.numOutSlots_eq, ← filterMap_projBorrowsTyped?_map, List.length_map]
    omega
  have hnd_out0' : ((A₀.projs.filterMap AbsProj.projBorrowsTyped?).map projTypedSlot).Nodup := by
    rw [filterMap_projBorrowsTyped?_map]; exact hnd_out0
  let outTbl := A₀.outSlotData.zip outHVs₀ ++ A₁.outSlotData.zip outHVs₁
  refine (BI.sep_mono (projMutListSep_perm hp_out0 hnd_out0' hlen_d0) .rfl).trans ?_
  iintro ⟨Hx0, Hu1⟩
  ihave Hx0' : projMutListSep (GF := GF) γt S_sym (uncanc₀.filterMap AbsProj.projBorrowsTyped?)
      ((uncanc₀.filterMap AbsProj.projBorrowsTyped?).map fun x => lookupSlotDataVal outTbl (projTypedSlot x)) $$ [Hx0]
  · have hcon : (uncanc₀.filterMap AbsProj.projBorrowsTyped?).map (fun x =>
          lookupSlotDataVal ((A₀.projs.filterMap AbsProj.projBorrowsTyped?).map projTypedSlot |>.zip
            (outHVs₀.drop A₀.numBorrowsMut)) (projTypedSlot x)) =
        (uncanc₀.filterMap AbsProj.projBorrowsTyped?).map (fun x => lookupSlotDataVal outTbl (projTypedSlot x)) := by
      refine List.map_congr_left fun z hz => ?_
      dsimp only [projTypedSlot]
      rw [filterMap_projBorrowsTyped?_map]
      change lookupSlotDataVal (A₀.projBorrowsData.zip (outHVs₀.drop A₀.numBorrowsMut))
          (SlotKey.symProj z.1.1 z.1.2.2, z.2) = _
      rw [← mergeAbs_outSlotData_proj_eq h_out0 z.1.1 z.1.2.2 z.2]
      have hmem_z : projTypedSlot z ∈ A₀.projBorrowsData := by
        dsimp only [RegionAbs.projBorrowsData]
        rw [← filterMap_projBorrowsTyped?_map]
        exact (hp_out0.map projTypedSlot).symm.subset (List.mem_map_of_mem hz)
      have hlen_zip : A₀.outSlotData.length ≤ outHVs₀.length := by
        rw [h_out0]; exact Nat.le_refl _
      have hmem_o0 : projTypedSlot z ∈ (A₀.outSlotData.zip outHVs₀).map Prod.fst := by
        rw [List.map_fst_zip hlen_zip]; exact List.mem_append_right _ hmem_z
      exact (lookupSlotDataVal_append_of_mem_fst _ _ _ hmem_o0).symm
    rw [← hcon]; iexact Hx0
  ihave Hu1' : projMutListSep (GF := GF) γt S_sym (uncanc₁.filterMap AbsProj.projBorrowsTyped?)
      ((uncanc₁.filterMap AbsProj.projBorrowsTyped?).map fun x => lookupSlotDataVal outTbl (projTypedSlot x)) $$ [Hu1]
  · have hcon : (uncanc₁.filterMap AbsProj.projBorrowsTyped?).map (fun x =>
          lookupSlotDataVal (A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut)) (projTypedSlot x)) =
        (uncanc₁.filterMap AbsProj.projBorrowsTyped?).map (fun x => lookupSlotDataVal outTbl (projTypedSlot x)) := by
      refine List.map_congr_left fun z hz => ?_
      dsimp only [projTypedSlot]
      rw [← mergeAbs_outSlotData_proj_eq h_out1 z.1.1 z.1.2.2 z.2]
      dsimp only [outTbl]
      refine (lookupSlotDataVal_append_of_forall_ne _ _ _ ?_).symm
      intro q hq heq
      rcases List.mem_append.mp (List.of_mem_zip hq).1 with hbm | hpb
      · rcases List.mem_map.mp hbm with ⟨⟨ℓ, d'⟩, _, hql⟩
        rw [← hql] at heq; cases heq
      · exact hdisjProjBorrows q.1 hpb (SlotKey.symProj z.1.1 z.1.2.2, z.2) (h_u1_sub z hz) (congrArg Prod.fst heq)
    rw [← hcon]; iexact Hu1
  ihave Hboth : projMutListSep (GF := GF) γt S_sym
      (uncanc₀.filterMap AbsProj.projBorrowsTyped? ++ uncanc₁.filterMap AbsProj.projBorrowsTyped?)
      ((uncanc₀.filterMap AbsProj.projBorrowsTyped? ++ uncanc₁.filterMap AbsProj.projBorrowsTyped?).map
        fun x => lookupSlotDataVal outTbl (projTypedSlot x)) $$ [Hx0' Hu1']
  · rw [List.map_append]; iapply (projMutListSep_append (by simp)).mpr; iframe Hx0' Hu1'
  have hnd_comb : ((uncanc₀.filterMap AbsProj.projBorrowsTyped? ++
      uncanc₁.filterMap AbsProj.projBorrowsTyped?).map projTypedSlot).Nodup :=
    (hp_outA.map projTypedSlot).nodup_iff.mp hnd_outA
  have hdropA : (A.outSlotData.map (lookupSlotDataVal outTbl)).drop A.numBorrowsMut =
      (A.projs.filterMap AbsProj.projBorrowsTyped?).map (fun x => lookupSlotDataVal outTbl (projTypedSlot x)) := by
    rw [RegionAbs.outSlotData, List.map_append, List.drop_left' (by
      rw [List.length_map, List.length_map, A.borrowsMutData_length, RegionAbs.numBorrowsMut_eq_numBorrowsMutI])]
    dsimp only [RegionAbs.projBorrowsData]
    rw [← filterMap_projBorrowsTyped?_map, List.map_map]; rfl
  have hcon_fin : (A.projs.filterMap AbsProj.projBorrowsTyped?).map
        (fun x => lookupSlotDataVal ((uncanc₀.filterMap AbsProj.projBorrowsTyped? ++
          uncanc₁.filterMap AbsProj.projBorrowsTyped?).map projTypedSlot |>.zip
            ((uncanc₀.filterMap AbsProj.projBorrowsTyped? ++
              uncanc₁.filterMap AbsProj.projBorrowsTyped?).map fun x => lookupSlotDataVal outTbl (projTypedSlot x)))
          (projTypedSlot x)) =
      (A.outSlotData.map (lookupSlotDataVal outTbl)).drop A.numBorrowsMut := by
    rw [hdropA]
    refine List.map_congr_left fun z hz => ?_
    exact lookupSlotDataVal_zip_map_idem hnd_comb outTbl (hp_outA.subset hz)
  rw [← hcon_fin]
  iapply (projMutListSep_perm hp_outA.symm hnd_comb (by simp))
  iexact Hboth

theorem absProjMut_merge_step {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    (hnoUncancProj : ∀ σ τ₀ τ₁ R₀ R₁, .projLoans σ τ₀ R₀ ∈ A₀.projs → .projBorrows σ τ₁ R₁ ∈ A₁.projs →
      .projLoans σ τ₀ R₀ ∉ A.projs ∧ .projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (hnd_in0 : A₀.projLoansData.Nodup) (hnd_in1 : A₁.projLoansData.Nodup)
    (hnd_out0 : A₀.projBorrowsData.Nodup) (hnd_out1 : A₁.projBorrowsData.Nodup)
    (hdisj_inProj : ∀ p ∈ A₀.projLoansData, ∀ q ∈ A₁.projLoansData, p.1 ≠ q.1) :
    ∃ (U_in0 : List DataVal → IProp GF) (U_out1 : List DataVal → IProp GF),
      (∀ (inHVs : List DataVal), inHVs.length = A.numInSlots →
        absProjMutInputs (GF := GF) γt S_sym A.projs (inHVs.drop A.numLoansMut) ⊢
          U_in0 inHVs ∗
          absProjMutInputs γt S_sym A₁.projs
            ((A₁.inSlotData.map (lookupSlotDataVal (A.inSlotData.zip inHVs))).drop A₁.numLoansMut)) ∧
      (∀ (inHVs outHVs₁ : List DataVal),
        inHVs.length = A.numInSlots → outHVs₁.length = A₁.numOutSlots →
        U_in0 inHVs ∗ absProjMutOutputs (GF := GF) γt S_sym A₁.projs (outHVs₁.drop A₁.numBorrowsMut) ⊢
          absProjMutInputs γt S_sym A₀.projs
            ((A₀.inSlotData.map (lookupSlotDataVal
              (cancelProjOutTable A₀ A₁ (A₁.outSlotData.zip outHVs₁) ++
                A₁.outSlotData.zip outHVs₁ ++ A.inSlotData.zip inHVs))).drop A₀.numLoansMut) ∗
          U_out1 outHVs₁) ∧
      (∀ (outHVs₀ outHVs₁ : List DataVal),
        outHVs₀.length = A₀.numOutSlots → outHVs₁.length = A₁.numOutSlots →
        absProjMutOutputs (GF := GF) γt S_sym A₀.projs (outHVs₀.drop A₀.numBorrowsMut) ∗ U_out1 outHVs₁ ⊢
          absProjMutOutputs γt S_sym A.projs
            ((A.outSlotData.map (lookupSlotDataVal
              (A₀.outSlotData.zip outHVs₀ ++ A₁.outSlotData.zip outHVs₁))).drop A.numBorrowsMut)) := by
  obtain ⟨canc, uncanc₀, uncanc₁, hp₀, hp₁, hpA, hspec⟩ := mergeAbs_proj_partition hm
  have hp_in0 : (A₀.projs.filterMap AbsProj.projLoansTyped?).Perm
      ((canc.map Prod.fst).filterMap AbsProj.projLoansTyped? ++ uncanc₀.filterMap AbsProj.projLoansTyped?) := by
    rw [← filterMap_append]; exact list_perm_filterMap AbsProj.projLoansTyped? hp₀
  have hp_in1 : (A₁.projs.filterMap AbsProj.projLoansTyped?).Perm (uncanc₁.filterMap AbsProj.projLoansTyped?) := by
    have h := list_perm_filterMap AbsProj.projLoansTyped? hp₁
    rw [filterMap_append, filterMap_projLoansTyped?_canc_snd hspec, List.nil_append] at h; exact h
  have hp_inA : (A.projs.filterMap AbsProj.projLoansTyped?).Perm
      (uncanc₀.filterMap AbsProj.projLoansTyped? ++ uncanc₁.filterMap AbsProj.projLoansTyped?) := by
    rw [← filterMap_append]; exact list_perm_filterMap AbsProj.projLoansTyped? hpA
  have hp_out0 : (A₀.projs.filterMap AbsProj.projBorrowsTyped?).Perm (uncanc₀.filterMap AbsProj.projBorrowsTyped?) := by
    have h := list_perm_filterMap AbsProj.projBorrowsTyped? hp₀
    rw [filterMap_append, filterMap_projBorrowsTyped?_canc_fst hspec, List.nil_append] at h; exact h
  have hp_out1 : (A₁.projs.filterMap AbsProj.projBorrowsTyped?).Perm
      ((canc.map Prod.snd).filterMap AbsProj.projBorrowsTyped? ++ uncanc₁.filterMap AbsProj.projBorrowsTyped?) := by
    rw [← filterMap_append]; exact list_perm_filterMap AbsProj.projBorrowsTyped? hp₁
  have hp_outA : (A.projs.filterMap AbsProj.projBorrowsTyped?).Perm
      (uncanc₀.filterMap AbsProj.projBorrowsTyped? ++ uncanc₁.filterMap AbsProj.projBorrowsTyped?) := by
    rw [← filterMap_append]; exact list_perm_filterMap AbsProj.projBorrowsTyped? hpA
  have hnd_inA : ((A.projs.filterMap AbsProj.projLoansTyped?).map projTypedSlot).Nodup := by
    rw [(hp_inA.map projTypedSlot).nodup_iff, List.map_append, List.nodup_append]
    have hnd_u0 : ((uncanc₀.filterMap AbsProj.projLoansTyped?).map projTypedSlot).Nodup := by
      have h := (hp_in0.map projTypedSlot).nodup_iff.mp (by rw [filterMap_projLoansTyped?_map]; exact hnd_in0)
      rw [List.map_append, List.nodup_append] at h; exact h.2.1
    have hnd_u1 : ((uncanc₁.filterMap AbsProj.projLoansTyped?).map projTypedSlot).Nodup :=
      (hp_in1.map projTypedSlot).nodup_iff.mp (by rw [filterMap_projLoansTyped?_map]; exact hnd_in1)
    refine ⟨hnd_u0, hnd_u1, fun a ha b hb heq => ?_⟩
    subst heq
    have ha0 : a ∈ A₀.projLoansData := by
      dsimp only [RegionAbs.projLoansData]
      rw [← filterMap_projLoansTyped?_map]
      exact (hp_in0.map projTypedSlot).symm.subset (by rw [List.map_append]; exact List.mem_append_right _ ha)
    have hb1 : a ∈ A₁.projLoansData := by
      dsimp only [RegionAbs.projLoansData]
      rw [← filterMap_projLoansTyped?_map]
      exact (hp_in1.map projTypedSlot).symm.subset hb
    exact hdisj_inProj a ha0 a hb1 rfl
  have hnd_outA : ((A.projs.filterMap AbsProj.projBorrowsTyped?).map projTypedSlot).Nodup := by
    rw [(hp_outA.map projTypedSlot).nodup_iff, List.map_append, List.nodup_append]
    have hnd_u0 : ((uncanc₀.filterMap AbsProj.projBorrowsTyped?).map projTypedSlot).Nodup :=
      (hp_out0.map projTypedSlot).nodup_iff.mp (by rw [filterMap_projBorrowsTyped?_map]; exact hnd_out0)
    have hnd_u1 : ((uncanc₁.filterMap AbsProj.projBorrowsTyped?).map projTypedSlot).Nodup := by
      have h := (hp_out1.map projTypedSlot).nodup_iff.mp (by rw [filterMap_projBorrowsTyped?_map]; exact hnd_out1)
      rw [List.map_append, List.nodup_append] at h; exact h.2.1
    refine ⟨hnd_u0, hnd_u1, fun a ha b hb heq => ?_⟩
    subst heq
    have ha0 : a ∈ A₀.projBorrowsData := by
      dsimp only [RegionAbs.projBorrowsData]
      rw [← filterMap_projBorrowsTyped?_map]
      exact (hp_out0.map projTypedSlot).symm.subset ha
    have hb1 : a ∈ A₁.projBorrowsData := by
      dsimp only [RegionAbs.projBorrowsData]
      rw [← filterMap_projBorrowsTyped?_map]
      exact (hp_out1.map projTypedSlot).symm.subset (by rw [List.map_append]; exact List.mem_append_right _ hb)
    exact hdisjProjBorrows a ha0 a hb1 rfl
  refine ⟨fun inHVs => projMutListSep γt S_sym (uncanc₀.filterMap AbsProj.projLoansTyped?)
      ((uncanc₀.filterMap AbsProj.projLoansTyped?).map fun x =>
        lookupSlotDataVal (A.projLoansData.zip (inHVs.drop A.numLoansMut)) (projTypedSlot x)),
    fun outHVs₁ => projMutListSep γt S_sym (uncanc₁.filterMap AbsProj.projBorrowsTyped?)
      ((uncanc₁.filterMap AbsProj.projBorrowsTyped?).map fun x =>
        lookupSlotDataVal (A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut)) (projTypedSlot x)),
    fun inHVs h_in => absProjMut_split_in hpA hp_in1 hnd_inA h_in,
    fun inHVs outHVs₁ h_in h_out1 => absProjMut_feed_zero hp₀ hp₁ hpA hspec hnoUncancProj huniqProjCancel hnd_in0 hnd_out1 h_in h_out1,
    fun outHVs₀ outHVs₁ h_out0 h_out1 =>
      absProjMut_join_out hpA hp_out0 (fun x hx => by
        dsimp only [RegionAbs.projBorrowsData]
        rw [← filterMap_projBorrowsTyped?_map]
        exact (hp_out1.map projTypedSlot).symm.subset
          (by rw [List.map_append]; exact List.mem_append_right _ (List.mem_map_of_mem hx)))
        hdisjProjBorrows hnd_out0 hnd_outA h_out0 h_out1⟩

theorem mergeAbs_projs_filter_keyPres {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    A.projs.filter AbsProj.isKeyPres =
      A₀.projs.filter AbsProj.isKeyPres ++ A₁.projs.filter AbsProj.isKeyPres := by
  induction hm with
  | union => simp [List.filter_append]
  | mutCancel _ _ _ ih | sharedCancel _ _ _ ih => exact ih
  | projCancel hprojs₀ hprojs₁ _ _ _ ih =>
    rw [hprojs₀, hprojs₁] at *
    simpa [List.filter_append, AbsProj.isKeyPres] using ih

theorem absProjKeyPresFor?_append_eq {ℓ : Loan} (ps₀ ps₁ : List AbsProj) :
    absProjKeyPresFor? ℓ (ps₀ ++ ps₁) = (absProjKeyPresFor? ℓ ps₀).or (absProjKeyPresFor? ℓ ps₁) := by
  induction ps₀ with
  | nil => rfl
  | cons p ps₀ ih =>
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih
    | keyPres ℓ' σ' τ' =>
      dsimp only [List.cons_append, absProjKeyPresFor?]
      split
      · rfl
      · exact ih

theorem absProjKeyPresFor?_filter_keyPres (ℓ : Loan) (ps : List AbsProj) :
    absProjKeyPresFor? ℓ (ps.filter AbsProj.isKeyPres) = absProjKeyPresFor? ℓ ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih
    | keyPres ℓ' σ' τ' =>
      simp only [List.filter_cons, AbsProj.isKeyPres, ↓reduceIte, absProjKeyPresFor?]
      split
      · rfl
      · exact ih

theorem mergeAbs_keyPres_helpers {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A)
    (hdisjKeyPres : RegionAbs.disjKeyPres A₀ A₁ = Bool.true) :
    (∀ ℓ, A₀.containsLoanMut ℓ = Bool.true → absProjKeyPresFor? ℓ A₁.projs = none) ∧
    (∀ ℓ, A₀.containsBorrowMut ℓ = Bool.true → absProjKeyPresFor? ℓ A.projs = absProjKeyPresFor? ℓ A₀.projs) ∧
    (∀ ℓ, A₁.containsBorrowMut ℓ = Bool.true → absProjKeyPresFor? ℓ A.projs = absProjKeyPresFor? ℓ A₁.projs) := by
  have hdkp := RegionAbs.of_disjKeyPres hdisjKeyPres
  have hfil := mergeAbs_projs_filter_keyPres hm
  refine ⟨fun ℓ h0 => ?_, fun ℓ h0 => ?_, fun ℓ h1 => ?_⟩
  · refine absProjKeyPresFor?_eq_none_of_noKeyPres fun ℓ' σ' τ' hm1 he => ?_
    subst he
    have hfalse := (hdkp.2 ℓ' σ' τ' hm1).2
    rw [h0] at hfalse; cases hfalse
  · have hnone₁ : absProjKeyPresFor? ℓ A₁.projs = none :=
      absProjKeyPresFor?_eq_none_of_noKeyPres fun ℓ' σ' τ' hm1 he => by
        subst he; have hfalse := (hdkp.2 ℓ' σ' τ' hm1).1; rw [h0] at hfalse; cases hfalse
    rw [← absProjKeyPresFor?_filter_keyPres ℓ A.projs, hfil, absProjKeyPresFor?_append_eq,
      absProjKeyPresFor?_filter_keyPres, absProjKeyPresFor?_filter_keyPres, hnone₁, Option.or_none]
  · have hnone₀ : absProjKeyPresFor? ℓ A₀.projs = none :=
      absProjKeyPresFor?_eq_none_of_noKeyPres fun ℓ' σ' τ' hm0 he => by
        subst he; have hfalse := (hdkp.1 ℓ' σ' τ' hm0).1; rw [h1] at hfalse; cases hfalse
    rw [← absProjKeyPresFor?_filter_keyPres ℓ A.projs, hfil, absProjKeyPresFor?_append_eq,
      absProjKeyPresFor?_filter_keyPres, absProjKeyPresFor?_filter_keyPres, hnone₀, Option.none_or]

end StateRelMergeAbsProj

/-! ### 3c. `toSymbolicWithBorrows` Soundness -/

section StateRelToSymbolicWithBorrows

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

private theorem eqUpToRegions_sizeof_eq :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.sizeof = τ₂.sizeof
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp [Ty.sizeof, eqUpToRegions_sizeof_eq h₀, eqUpToRegions_sizeof_eq h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [Ty.sizeof, eqUpToRegions_sizeof_eq h₀, eqUpToRegions_sizeof_eq h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by simp [Ty.sizeof, eqUpToRegions_sizeof_eq h]
  | .adt _, .adt _, .adt h => by
    cases h with | mk hlen hargs =>
    simp [Ty.sizeof, LLBC.AdtSpec.sizeof]

private theorem llbc_eqUpToRegions_hasBorrows :
    ∀ t₁ : LLBC.Ty, ∀ t₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions t₁ t₂ → t₁.hasBorrows = t₂.hasBorrows :=
  @LLBC.Ty.rec
    (motive_1 := fun l₁ => ∀ l₂, LLBC.TyList.EqUpToRegions l₁ l₂ → l₁.hasBorrows = l₂.hasBorrows)
    (motive_2 := fun s₁ => ∀ s₂, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁.hasBorrows = s₂.hasBorrows)
    (motive_3 := fun t₁ => ∀ t₂, LLBC.Ty.EqUpToRegions t₁ t₂ → t₁.hasBorrows = t₂.hasBorrows)
    (fun _ hl => by cases hl; rfl)
    (fun _ _ ih₀ ih₁ _ hl => by
      cases hl with | cons ha hb => simp [LLBC.TyList.hasBorrows, ih₀ _ ha, ih₁ _ hb])
    (fun _ _ _ _ _ rs _ iha _ hs => by
      cases hs with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]
      cases rs <;> cases rs' <;> simp at hlen ⊢
      all_goals exact iha _ hargs)
    (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl)
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | pair h₀ h₁ => simp [LLBC.Ty.hasBorrows, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | sum h₀ h₁ => simp [LLBC.Ty.hasBorrows, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ hh => by cases hh; rfl) (fun _ _ _ _ hh => by cases hh; rfl)
    (fun _ _ _ hh => by cases hh; rfl)
    (fun _ ih _ hh => by cases hh with | unsafeCell h₀ => simp [LLBC.Ty.hasBorrows, ih _ h₀])
    (fun _ ih _ hh => by cases hh with | adt hs => exact ih _ hs)

private theorem eqUpToRegions_hasBorrows :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp [Ty.hasBorrows, eqUpToRegions_hasBorrows h₀, eqUpToRegions_hasBorrows h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [Ty.hasBorrows, eqUpToRegions_hasBorrows h₀, eqUpToRegions_hasBorrows h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by
    simp [Ty.hasBorrows, eqUpToRegions_hasBorrows h]
  | .adt _, .adt _, .adt h =>
    llbc_eqUpToRegions_hasBorrows (.adt _) (.adt _) (.adt h)

private theorem llbc_eq_of_eqUpToRegions_of_hasNoRegions :
    ∀ τ₁ : LLBC.Ty, llbcHasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ := by
  refine @LLBC.Ty.rec
    (motive_1 := fun τs₁ => llbcListHasNoRegions τs₁ = Bool.true →
      ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
    (motive_2 := fun s₁ => llbcAdtHasNoRegions s₁ = Bool.true →
      ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
    (motive_3 := fun τ₁ => llbcHasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ihhd ihtl hem _ h => by
      cases h with | cons hhd htl =>
      simp only [llbcListHasNoRegions, Bool.and_eq_true] at hem
      rw [ihhd hem.1 _ hhd, ihtl hem.2 _ htl])
    (fun _ _ _ _ _ _ _ iha hem _ h => by
      cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [llbcAdtHasNoRegions, Bool.and_eq_true, List.isEmpty_iff] at hem
      rcases hem with ⟨rfl, ha⟩
      have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hrs₂
      rw [iha ha _ hargs])
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ hem _ h => by
      cases h with | pair h₀ h₁ =>
      simp only [llbcHasNoRegions, Bool.and_eq_true] at hem
      rw [ih₀ hem.1 _ h₀, ih₁ hem.2 _ h₁])
    (fun _ _ ih₀ ih₁ hem _ h => by
      cases h with | sum h₀ h₁ =>
      simp only [llbcHasNoRegions, Bool.and_eq_true] at hem
      rw [ih₀ hem.1 _ h₀, ih₁ hem.2 _ h₁])
    (fun _ _ _ hem _ _ => by simp [llbcHasNoRegions] at hem)
    (fun _ _ _ hem _ _ => by simp [llbcHasNoRegions] at hem)
    (fun _ ih hem _ h => by
      cases h with | rawPtr h₀ =>
      simp only [llbcHasNoRegions] at hem; rw [ih hem _ h₀])
    (fun _ ih hem _ h => by
      cases h with | unsafeCell h₀ =>
      simp only [llbcHasNoRegions] at hem; rw [ih hem _ h₀])
    (fun _ ih hem _ h => by
      cases h with | adt ha =>
      simp only [llbcHasNoRegions] at hem; rw [ih hem _ ha])

private theorem eq_of_eqUpToRegions_of_hasNoRegions :
    ∀ {τ₁ τ₂ : Ty}, τ₁.hasNoRegions = Bool.true → EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _ | .int, .int, _, _ | .unit, .unit, _, _ => rfl
  | .pair _ _, .pair _ _, hem, .pair h₀ h₁ => by
    simp only [Ty.hasNoRegions, Bool.and_eq_true] at hem
    rw [eq_of_eqUpToRegions_of_hasNoRegions hem.1 h₀,
      eq_of_eqUpToRegions_of_hasNoRegions hem.2 h₁]
  | .sum _ _, .sum _ _, hem, .sum h₀ h₁ => by
    simp only [Ty.hasNoRegions, Bool.and_eq_true] at hem
    rw [eq_of_eqUpToRegions_of_hasNoRegions hem.1 h₀,
      eq_of_eqUpToRegions_of_hasNoRegions hem.2 h₁]
  | .ref _ _, _, hem, _ | .refMut _ _, _, hem, _ => by simp [Ty.hasNoRegions] at hem
  | .rawPtr _, .rawPtr _, hem, .rawPtr h₀ => by
    simp only [Ty.hasNoRegions] at hem; rw [eq_of_eqUpToRegions_of_hasNoRegions hem h₀]
  | .unsafeCell _, .unsafeCell _, hem, .unsafeCell h₀ => by
    simp only [Ty.hasNoRegions] at hem; rw [eq_of_eqUpToRegions_of_hasNoRegions hem h₀]
  | .adt _, .adt _, hem, .adt ha => by
    simp only [Ty.hasNoRegions] at hem
    have := llbc_eq_of_eqUpToRegions_of_hasNoRegions (.adt _) hem (.adt _) (.adt ha)
    cases this; rfl

private theorem llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false :
    ∀ s₁ : LLBC.AdtSpec, s₁.hasBorrows = Bool.false → adtSpecNoRawPtrRegions s₁ = Bool.true →
      ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂ := by
  have hrec : ∀ τ₁ : LLBC.Ty, τ₁.hasBorrows = Bool.false → llbcTyNoRawPtrRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ :=
    @LLBC.Ty.rec
      (motive_1 := fun τs₁ => τs₁.hasBorrows = Bool.false → llbcTyListNoRawPtrRegions τs₁ = Bool.true →
        ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
      (motive_2 := fun s₁ => s₁.hasBorrows = Bool.false → adtSpecNoRawPtrRegions s₁ = Bool.true →
        ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
      (motive_3 := fun τ₁ => τ₁.hasBorrows = Bool.false → llbcTyNoRawPtrRegions τ₁ = Bool.true →
        ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
      (fun _ _ _ h => by cases h; rfl)
      (fun _ _ ihhd ihtl hnb hnr _ h => by
        cases h with | cons hhd htl =>
        simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbcTyListNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ihhd hnb.1 hnr.1 _ hhd, ihtl hnb.2 hnr.2 _ htl])
      (fun _ _ _ _ _ _ _ iha hnb hnr _ h => by
        cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
        simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
          Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
        simp only [adtSpecNoRawPtrRegions] at hnr
        rcases hnb with ⟨rfl, ha⟩
        have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
        subst hrs₂
        rw [iha ha hnr _ hargs])
      (fun _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h; rfl)
      (fun _ _ ih₀ ih₁ hnb hnr _ h => by
        cases h with | pair h₀ h₁ =>
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ih₀ hnb.1 hnr.1 _ h₀, ih₁ hnb.2 hnr.2 _ h₁])
      (fun _ _ ih₀ ih₁ hnb hnr _ h => by
        cases h with | sum h₀ h₁ =>
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ih₀ hnb.1 hnr.1 _ h₀, ih₁ hnb.2 hnr.2 _ h₁])
      (fun _ _ _ hnb _ _ _ => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ hnb _ _ _ => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ hnr _ h => by
        cases h with | rawPtr h₀ =>
        simp only [llbcTyNoRawPtrRegions] at hnr
        rw [llbc_eq_of_eqUpToRegions_of_hasNoRegions _ hnr _ h₀])
      (fun _ ih hnb hnr _ h => by
        cases h with | unsafeCell h₀ =>
        simp only [LLBC.Ty.hasBorrows] at hnb
        simp only [llbcTyNoRawPtrRegions] at hnr
        rw [ih hnb hnr _ h₀])
      (fun _ ih hnb hnr _ h => by
        cases h with | adt ha =>
        simp only [LLBC.Ty.hasBorrows] at hnb
        simp only [llbcTyNoRawPtrRegions] at hnr
        rw [ih hnb hnr _ ha])
  intro s₁ hnb hnr s₂ ha
  have := hrec (.adt s₁) hnb hnr (.adt s₂) (.adt ha)
  cases this; rfl

private theorem eq_of_eqUpToRegions_of_hasBorrows_false :
    ∀ {τ₁ τ₂ : Ty}, τ₁.hasBorrows = Bool.false → τ₁.noRawPtrRegions = Bool.true →
      EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _, _ | .int, .int, _, _, _ | .unit, .unit, _, _, _ => rfl
  | .pair _ _, .pair _ _, hnb, hnr, .pair h₀ h₁ => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rw [eq_of_eqUpToRegions_of_hasBorrows_false hnb.1 hnr.1 h₀,
      eq_of_eqUpToRegions_of_hasBorrows_false hnb.2 hnr.2 h₁]
  | .sum _ _, .sum _ _, hnb, hnr, .sum h₀ h₁ => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rw [eq_of_eqUpToRegions_of_hasBorrows_false hnb.1 hnr.1 h₀,
      eq_of_eqUpToRegions_of_hasBorrows_false hnb.2 hnr.2 h₁]
  | .ref _ _, _, hnb, _, _ | .refMut _ _, _, hnb, _, _ => by simp [Ty.hasBorrows] at hnb
  | .rawPtr _, .rawPtr _, _, hnr, .rawPtr h₀ => by
    simp only [Ty.noRawPtrRegions] at hnr
    rw [eq_of_eqUpToRegions_of_hasNoRegions hnr h₀]
  | .unsafeCell _, .unsafeCell _, hnb, hnr, .unsafeCell h₀ => by
    simp only [Ty.hasBorrows] at hnb
    simp only [Ty.noRawPtrRegions] at hnr
    rw [eq_of_eqUpToRegions_of_hasBorrows_false hnb hnr h₀]
  | .adt _, .adt _, hnb, hnr, .adt ha => by
    simp only [Ty.hasBorrows] at hnb
    simp only [Ty.noRawPtrRegions] at hnr
    rw [llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false _ hnb hnr _ ha]

private theorem llbc_eqUpToRegions_hasNoRegions :
    ∀ t₁ : LLBC.Ty, ∀ t₂ : LLBC.Ty,
      LLBC.Ty.EqUpToRegions t₁ t₂ → llbcHasNoRegions t₁ = llbcHasNoRegions t₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun a => ∀ b, LLBC.TyList.EqUpToRegions a b → llbcListHasNoRegions a = llbcListHasNoRegions b)
    (motive_2 := fun a => ∀ b, LLBC.AdtSpec.EqUpToRegions a b → llbcAdtHasNoRegions a = llbcAdtHasNoRegions b)
    (motive_3 := fun a => ∀ b, LLBC.Ty.EqUpToRegions a b → llbcHasNoRegions a = llbcHasNoRegions b)
    (fun _ hb => by cases hb; rfl)
    (fun _ _ ih₀ ih₁ _ hb => by
      cases hb with | cons h₀ h₁ => simp [llbcListHasNoRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ _ rs _ iha _ hb => by
      cases hb with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [llbcAdtHasNoRegions]
      cases rs <;> cases rs' <;> simp at hlen ⊢
      all_goals exact iha _ hargs)
    (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl)
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | pair h₀ h₁ => simp [llbcHasNoRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | sum h₀ h₁ => simp [llbcHasNoRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ hh => by cases hh; rfl) (fun _ _ _ _ hh => by cases hh; rfl)
    (fun _ ih _ hh => by cases hh with | rawPtr h₀ => simp [llbcHasNoRegions, ih _ h₀])
    (fun _ ih _ hh => by cases hh with | unsafeCell h₀ => simp [llbcHasNoRegions, ih _ h₀])
    (fun _ ih _ hh => by cases hh with | adt hs => exact ih _ hs)

private theorem llbc_eqUpToRegions_tyNoRawPtrRegions :
    ∀ t₁ : LLBC.Ty, ∀ t₂ : LLBC.Ty,
      LLBC.Ty.EqUpToRegions t₁ t₂ → llbcTyNoRawPtrRegions t₁ = llbcTyNoRawPtrRegions t₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun a => ∀ b, LLBC.TyList.EqUpToRegions a b → llbcTyListNoRawPtrRegions a = llbcTyListNoRawPtrRegions b)
    (motive_2 := fun a => ∀ b, LLBC.AdtSpec.EqUpToRegions a b → adtSpecNoRawPtrRegions a = adtSpecNoRawPtrRegions b)
    (motive_3 := fun a => ∀ b, LLBC.Ty.EqUpToRegions a b → llbcTyNoRawPtrRegions a = llbcTyNoRawPtrRegions b)
    (fun _ hb => by cases hb; rfl)
    (fun _ _ ih₀ ih₁ _ hb => by
      cases hb with | cons h₀ h₁ => simp [llbcTyListNoRawPtrRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ _ _ _ iha _ hb => by
      cases hb with | mk _ hargs => exact iha _ hargs)
    (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl)
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | pair h₀ h₁ => simp [llbcTyNoRawPtrRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | sum h₀ h₁ => simp [llbcTyNoRawPtrRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih _ hh => by cases hh with | ref _ _ h₀ => simpa [llbcTyNoRawPtrRegions] using ih _ h₀)
    (fun _ _ ih _ hh => by cases hh with | refMut _ _ h₀ => simpa [llbcTyNoRawPtrRegions] using ih _ h₀)
    (fun _ _ _ hh => by cases hh with | rawPtr h₀ => simpa [llbcTyNoRawPtrRegions] using llbc_eqUpToRegions_hasNoRegions _ _ h₀)
    (fun _ ih _ hh => by cases hh with | unsafeCell h₀ => simpa [llbcTyNoRawPtrRegions] using ih _ h₀)
    (fun _ ih _ hh => by cases hh with | adt hs => exact ih _ hs)

private theorem eqUpToRegions_hasNoRegions :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasNoRegions = τ₂.hasNoRegions
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions h₀, eqUpToRegions_hasNoRegions h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions h₀, eqUpToRegions_hasNoRegions h₁]
  | .rawPtr _, .rawPtr _, .rawPtr h => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions h]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions h]
  | .adt _, .adt _, .adt hs => llbc_eqUpToRegions_hasNoRegions (.adt _) (.adt _) (.adt hs)

private theorem eqUpToRegions_noRawPtrRegions :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.noRawPtrRegions = τ₂.noRawPtrRegions
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions h₀, eqUpToRegions_noRawPtrRegions h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions h₀, eqUpToRegions_noRawPtrRegions h₁]
  | .ref _ _, .ref _ _, .ref _ _ h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions h]
  | .refMut _ _, .refMut _ _, .refMut _ _ h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions h]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions h]
  | .rawPtr _, .rawPtr _, .rawPtr h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_hasNoRegions h]
  | .adt _, .adt _, .adt hs => llbc_eqUpToRegions_tyNoRawPtrRegions (.adt _) (.adt _) (.adt hs)

private theorem symTyMatchesShr_of_eqUpToRegions {τ₁ τ₂ : Ty} {v : LLBC.Val} {hv : DataVal}
    (heq : EqUpToRegions τ₁ τ₂) (hnr : τ₁.noRawPtrRegions = Bool.true)
    (h : SymTyMatchesShr τ₁ v hv) : SymTyMatchesShr τ₂ v hv := by
  induction h generalizing τ₂ with
  | bool b => cases heq; exact .bool b
  | int n => cases heq; exact .int n
  | unit => cases heq; exact .unit
  | rawPtr bi off _ => cases heq; exact .rawPtr bi off _
  | unsafeCell hsz hnb =>
    cases heq with | unsafeCell heq₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    exact .unsafeCell (hsz.trans (eqUpToRegions_sizeof_eq heq₀))
      (fun hnb₂ => by
        have hnb₁ : _ := eqUpToRegions_hasBorrows heq₀ ▸ hnb₂
        have heq' := eq_of_eqUpToRegions_of_hasBorrows_false hnb₁ hnr heq₀
        subst heq'; exact hnb hnb₁)
  | @adt s s_llbc mv shrAux hadt hmv hnb =>
    cases heq with | @adt _ s' hadt₂ =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hname : s.name = s'.name := by cases hadt₂; rfl
    rw [hname]
    exact .adt (hadt.trans hadt₂) hmv (fun hnb₂ => by
      have hnb₁ : s.hasBorrows = Bool.false :=
        (eqUpToRegions_hasBorrows (.adt hadt₂)).trans hnb₂
      have hs := hnb hnb₁; subst hs
      exact llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false _ hnb₁ hnr _ hadt₂)
  | ref ht =>
    cases heq with | ref _ _ heq₀ =>
    exact .ref (eraseTyData_eq_of_eqUpToRegions heq₀ ▸ ht)
  | refMut his houter hnoshr hsz ht hplain =>
    cases heq with | refMut _ _ heq₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    exact .refMut his houter hnoshr (hsz.trans (eqUpToRegions_sizeof_eq heq₀))
      (eraseTyData_eq_of_eqUpToRegions heq₀ ▸ ht)
      (fun hnb₂ => by
        have hnb₁ : _ := eqUpToRegions_hasBorrows heq₀ ▸ hnb₂
        have heq' := eq_of_eqUpToRegions_of_hasBorrows_false hnb₁ hnr heq₀
        subst heq'; exact hplain hnb₁)
  | pair _ _ ih₀ ih₁ =>
    cases heq with | pair heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .pair (ih₀ heq₀ hnr.1) (ih₁ heq₁ hnr.2)
  | left _ hsz₁ ih =>
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .left (ih heq₀ hnr.1) (hsz₁.trans (eqUpToRegions_sizeof_eq heq₁))
  | right _ hsz₀ ih =>
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .right (ih heq₁ hnr.2) (hsz₀.trans (eqUpToRegions_sizeof_eq heq₀))

private theorem shrPlainValTy_llbc_props {τ : Ty} {u : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ u hv) :
    u.isLLBC = Bool.true ∧ u.hasOuterLoan = Bool.false := by
  induction h with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ =>
    exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih₀, ih₁]
  | left _ _ ih => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih]
  | right _ _ ih => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih]

private theorem symTyMatchesShr_of_valMatchesLLBCShr {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {w : Val} {τ : Ty} {u_pl : LLBC.Val} {hv : DataVal},
      w.canTakeImmBor = Bool.true →
      τ.hasTopRef = Bool.false →
      τ.flatMut = Bool.true →
      τ.noRawPtrRegions = Bool.true →
      EqUpToRegions w.ty τ →
      u_pl.hasNoLoanShr = Bool.true →
      ValMatchesLLBCShr L S ρ w u_pl hv S_sym →
      SymTyMatchesShr τ u_pl hv ∧ u_pl.sizeof = τ.sizeof := by
  intro w
  induction w with
  | lit l =>
    intro τ u_pl hv _ _ _ _ heq _ hm
    rcases hm with ⟨rfl, rfl⟩
    cases l <;> cases heq <;> exact ⟨by constructor, rfl⟩
  | rawPtr bi off τ_p =>
    intro τ u_pl hv _ _ _ _ heq _ hm
    rcases hm with ⟨rfl, rfl⟩
    cases heq; exact ⟨.rawPtr bi off _, rfl⟩
  | bot _ | loanMut _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ hc; simp [Val.canTakeImmBor] at hc
  | loanShr _ _ ih =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm
    exact ih hc htop hflat hnr heq hns hm.2
  | borrowShr _ _ =>
    intro τ _ _ _ htop _ _ heq
    cases heq; simp [Ty.hasTopRef] at htop
  | sym _ τ_w =>
    intro τ u_pl hv _ _ _ hnr heq _ hm
    rcases hm with ⟨_, hsp, hsz⟩
    have hnr_w : τ_w.noRawPtrRegions = Bool.true := (eqUpToRegions_noRawPtrRegions heq).trans hnr
    exact ⟨symTyMatchesShr_of_eqUpToRegions heq hnr_w (SymTyMatchesShr.of_shrPlainValTy hsp),
      hsz.trans (eqUpToRegions_sizeof_eq heq)⟩
  | symB _ τ_w =>
    intro τ u_pl hv _ _ _ hnr heq _ hm
    rcases hm with ⟨_, _, _, hsym, _, hsz⟩
    have hnr_w : τ_w.noRawPtrRegions = Bool.true := (eqUpToRegions_noRawPtrRegions heq).trans hnr
    exact ⟨symTyMatchesShr_of_eqUpToRegions heq hnr_w hsym,
      hsz.trans (eqUpToRegions_sizeof_eq heq)⟩
  | left w₀ τ₁_w ih =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rcases hm with ⟨u₀, τ₁_llbc, hv₀, rfl, hsz₁, rfl, hm₀⟩
    obtain ⟨hs₀, hsz₀⟩ := ih (u_pl := u₀) hc htop.1 hflat.1 hnr.1 heq₀ hns hm₀
    have hsz₁' := hsz₁.trans (eqUpToRegions_sizeof_eq heq₁)
    exact ⟨.left hs₀ hsz₁', by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁']⟩
  | right w₁ τ₀_w ih =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rcases hm with ⟨u₁, τ₀_llbc, hv₁, rfl, hsz₀, rfl, hm₁⟩
    obtain ⟨hs₁, hsz₁⟩ := ih (u_pl := u₁) hc htop.2 hflat.2 hnr.2 heq₁ hns hm₁
    have hsz₀' := hsz₀.trans (eqUpToRegions_sizeof_eq heq₀)
    exact ⟨.right hs₁ hsz₀', by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₁, hsz₀']⟩
  | pair w₀ w₁ ih₀ ih₁ =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm
    cases heq with | pair heq₀ heq₁ =>
    simp only [Val.canTakeImmBor, Bool.and_eq_true] at hc
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    simp only [LLBC.Val.hasNoLoanShr, Bool.and_eq_true] at hns
    obtain ⟨hs₀, hsz₀⟩ := ih₀ hc.1 htop.1 hflat.1 hnr.1 heq₀ hns.1 hm₀
    obtain ⟨hs₁, hsz₁⟩ := ih₁ hc.2 htop.2 hflat.2 hnr.2 heq₁ hns.2 hm₁
    exact ⟨.pair hs₀ hs₁, by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁]⟩
  | borrowMut ℓ_w w_in ih =>
    intro τ u_pl hv hc _ hflat hnr heq hns hm
    cases heq with | @refMut _ _ ρ_t τ_in heq_in =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    simp only [Ty.noRawPtrRegions] at hnr
    rcases hm with ⟨u_in, rfl, hm_in⟩
    have hnoBor_props : ∀ t : Ty, t.hasBorrows = Bool.false → t.hasTopRef = Bool.false ∧ t.flatMut = Bool.true := by
      intro t ht
      induction t with
      | bool | int | unit | rawPtr _ => exact ⟨rfl, rfl⟩
      | pair t₀ t₁ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        simp [Ty.hasTopRef, Ty.flatMut, (ih₀ ht.1).1, (ih₀ ht.1).2, (ih₁ ht.2).1, (ih₁ ht.2).2]
      | sum t₀ t₁ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        simp [Ty.hasTopRef, Ty.flatMut, (ih₀ ht.1).1, (ih₀ ht.1).2, (ih₁ ht.2).1, (ih₁ ht.2).2]
      | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at ht
      | unsafeCell t₀ =>
        simp only [Ty.hasBorrows] at ht
        simp [Ty.hasTopRef, Ty.flatMut, ht]
      | adt s =>
        simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq,
          Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
        simp [Ty.hasTopRef, Ty.flatMut, LLBC.AdtSpec.flatMut_eq, ht.2]
    obtain ⟨htop_in, hflat_in⟩ := hnoBor_props τ_in hflat
    have hns_in : u_in.hasNoLoanShr = Bool.true := hns
    obtain ⟨hs_in, hsz_in⟩ := ih (u_pl := u_in) hc htop_in hflat_in hnr heq_in hns_in hm_in
    have hsp := SymTyMatchesShr.to_shrPlainValTy hs_in hflat
    obtain ⟨his, houter⟩ := shrPlainValTy_llbc_props hsp
    exact ⟨.refMut his houter hns_in hsz_in hs_in.valHasType (fun _ => hsp), rfl⟩

private theorem canMove_hasNoSymB_props : ∀ {v : Val},
    v.canMove = Bool.true → v.hasNoSymB = Bool.true →
    v.hasOuterLoan = Bool.false ∧ v.isBot = Bool.false ∧
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
    (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
    valAllSymBs v = [] := by
  intro v hm hn
  induction v with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ =>
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ => simp [Val.hasNoSymB] at hn
  | left w _ ih | right w _ ih =>
    rcases ih hm hn with ⟨h1, _, h3, h4, h6, h7⟩
    exact ⟨h1, rfl, h3, h4, h6, h7⟩
  | borrowMut _ w ih =>
    rcases ih hm hn with ⟨_, _, h3, h4, h6, h7⟩
    exact ⟨rfl, rfl, h3, h4, h6, h7⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
    rcases ih₀ hm.1 hn.1 with ⟨a1, _, a3, a4, a6, a7⟩
    rcases ih₁ hm.2 hn.2 with ⟨b1, _, b3, b4, b6, b7⟩
    exact ⟨by simp [Val.hasOuterLoan, a1, b1], rfl,
      fun ℓ => by simp [Val.containsLoanShr, a3 ℓ, b3 ℓ],
      fun ℓ => by simp [Val.containsLoanMut, a4 ℓ, b4 ℓ],
      fun ℓ => by simp [Val.findSharedLoan?, a6 ℓ, b6 ℓ],
      by simp [valAllSymBs, a7, b7]⟩

private theorem isPlainVal_noRefs {v : Val} (h : v.isPlainVal = Bool.true) :
    (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧ v.activeBorrowsMutData = [] := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsBorrowShrRes, Val.containsLoanShr,
    Val.containsLoanMut, activeLoanMutTys, activeBorrowMutTys, Val.activeBorrowsMutData]

private theorem toAbs_isPlainVal_props {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (hp : v.isPlainVal = Bool.true) :
    As.flatMap RegionAbs.projs = [] ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, w.isPlainVal = Bool.true) := by
  induction hto with
  | empty _ => exact ⟨rfl, fun _ h => nomatch h⟩
  | plain _ _ _ => exact ⟨rfl, fun A hA w hw => by
      rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_singleton.mp hw with rfl; exact hp⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hp
  | pair _ _ _ ihl ihr =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    obtain ⟨pl, vl⟩ := ihl hp.1; obtain ⟨pr, vr⟩ := ihr hp.2
    refine ⟨by simp [List.flatMap_append, pl, pr], fun A hA w hw => ?_⟩
    rcases List.mem_append.mp hA with hl | hr
    · exact vl A hl w hw
    · exact vr A hr w hw
  | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ | mutBorrow _ _ _ _ _ _ _ | symB _ _ _ _ _ _ =>
    simp [Val.isPlainVal] at hp

private theorem toAbs_of_canMove_hasNoSymB_props {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (hm : v.canMove = Bool.true) (hn : v.hasNoSymB = Bool.true)
    (hmp : v.mutBorrowPayloadsPlain = Bool.true) :
    As.flatMap RegionAbs.projs = [] ∧
    (∀ ℓ, (As.flatMap RegionAbs.vals).any (Val.containsBorrowShrRes ℓ) = v.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, (As.flatMap RegionAbs.vals).any (Val.containsLoanShr ℓ) = Bool.false) ∧
    (∀ ℓ, (As.flatMap RegionAbs.vals).any (Val.containsLoanMut ℓ) = Bool.false) ∧
    (As.flatMap RegionAbs.vals).flatMap activeLoanMutTys = [] ∧
    (As.flatMap RegionAbs.vals).flatMap activeBorrowMutTys = activeBorrowMutTys v ∧
    (As.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMutData = v.activeBorrowsMutData := by
  have hnoBor_props : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true →
      (∀ ℓ, w.containsBorrowShrRes ℓ = Bool.false) ∧
      activeBorrowMutTys w = [] ∧ w.activeBorrowsMutData = [] := by
    intro w hno
    induction w with
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ =>
      exact ⟨fun _ => rfl, rfl, rfl⟩
    | left u _ ih | right u _ ih => exact ih hno
    | pair v₀ v₁ ih₀ ih₁ =>
      simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hno
      obtain ⟨a1, a2, a3⟩ := ih₀ hno.1
      obtain ⟨b1, b2, b3⟩ := ih₁ hno.2
      exact ⟨fun ℓ => by simp [Val.containsBorrowShrRes, a1 ℓ, b1 ℓ],
        by simp [activeBorrowMutTys, a2, b2],
        by simp [Val.activeBorrowsMutData, a3, b3]⟩
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
      simp [Val.hasNoLoansOrBorrows] at hno
  induction hto with
  | @empty v' hno =>
    obtain ⟨hbr, hbm, hbmd⟩ := hnoBor_props v' hno
    exact ⟨rfl, fun ℓ => by simp [hbr ℓ], fun _ => rfl, fun _ => rfl, rfl, hbm.symm, hbmd.symm⟩
  | plain _ _ hp =>
    obtain ⟨hbr, hls, hlm, hal, hab, hbd⟩ := isPlainVal_noRefs hp
    exact ⟨rfl, fun ℓ => by simp [hbr ℓ], fun ℓ => by simp [hls ℓ], fun ℓ => by simp [hlm ℓ],
      by simp [hal], by simp [hab], by simp [hbd]⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hm hn hmp
  | pair _ _ _ ihl ihr =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
    simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
    rcases ihl hm.1 hn.1 hmp.1 with ⟨a1, a2, a3, a4, a6, a7, a8⟩
    rcases ihr hm.2 hn.2 hmp.2 with ⟨b1, b2, b3, b4, b6, b7, b8⟩
    refine ⟨by simp [List.flatMap_append, a1, b1],
      fun ℓ => by simp [List.flatMap_append, List.any_append, a2 ℓ, b2 ℓ, Val.containsBorrowShrRes],
      fun ℓ => by simp [List.flatMap_append, List.any_append, a3 ℓ, b3 ℓ],
      fun ℓ => by simp [List.flatMap_append, List.any_append, a4 ℓ, b4 ℓ],
      by simp [List.flatMap_append, a6, b6],
      by simp [List.flatMap_append, a7, b7, activeBorrowMutTys],
      by simp [List.flatMap_append, a8, b8, Val.activeBorrowsMutData]⟩
  | sharedBorrow _ _ ℓ τ =>
    exact ⟨rfl, fun ℓ' => by simp [Val.containsBorrowShrRes], fun _ => rfl, fun _ => rfl,
      rfl, rfl, rfl⟩
  | sharedLoan _ _ _ _ | mutLoan _ _ _ _ => simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ _ _ _ _ => simp [Val.hasNoSymB] at hn
  | @mutBorrow ℓ w As_in absId regions τ_m hnoBor hinner _ _ hty =>
    have hp_w : w.isPlainVal = Bool.true := hmp
    obtain ⟨hp_in, hw_in⟩ := toAbs_isPlainVal_props hinner hp_w
    have hw_props := isPlainVal_noRefs hp_w
    have hbr_in : ∀ ℓ', (As_in.flatMap RegionAbs.vals).any (Val.containsBorrowShrRes ℓ') = Bool.false := fun ℓ' => by
      simp only [List.any_eq_false, List.mem_flatMap, Bool.not_eq_true]; rintro z ⟨B, hB, hz⟩
      exact (isPlainVal_noRefs (hw_in B hB z hz)).1 ℓ'
    have hls_in : ∀ ℓ', (As_in.flatMap RegionAbs.vals).any (Val.containsLoanShr ℓ') = Bool.false := fun ℓ' => by
      simp only [List.any_eq_false, List.mem_flatMap, Bool.not_eq_true]; rintro z ⟨B, hB, hz⟩
      exact (isPlainVal_noRefs (hw_in B hB z hz)).2.1 ℓ'
    have hlm_in : ∀ ℓ', (As_in.flatMap RegionAbs.vals).any (Val.containsLoanMut ℓ') = Bool.false := fun ℓ' => by
      simp only [List.any_eq_false, List.mem_flatMap, Bool.not_eq_true]; rintro z ⟨B, hB, hz⟩
      exact (isPlainVal_noRefs (hw_in B hB z hz)).2.2.1 ℓ'
    have hal_in : (As_in.flatMap RegionAbs.vals).flatMap activeLoanMutTys = [] := by
      rw [List.flatMap_eq_nil_iff]; intro z hz; obtain ⟨B, hB, hzB⟩ := List.mem_flatMap.mp hz
      exact (isPlainVal_noRefs (hw_in B hB z hzB)).2.2.2.1
    have hab_in : (As_in.flatMap RegionAbs.vals).flatMap activeBorrowMutTys = [] := by
      rw [List.flatMap_eq_nil_iff]; intro z hz; obtain ⟨B, hB, hzB⟩ := List.mem_flatMap.mp hz
      exact (isPlainVal_noRefs (hw_in B hB z hzB)).2.2.2.2.1
    have hbd_in : (As_in.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMutData = [] := by
      rw [List.flatMap_eq_nil_iff]; intro z hz; obtain ⟨B, hB, hzB⟩ := List.mem_flatMap.mp hz
      exact (isPlainVal_noRefs (hw_in B hB z hzB)).2.2.2.2.2
    refine ⟨by simp [List.flatMap_cons, hp_in],
      fun ℓ' => by simp [List.flatMap_cons, hbr_in ℓ', hw_props.1 ℓ', Val.containsBorrowShrRes],
      fun ℓ' => by simp [List.flatMap_cons, hls_in ℓ', Val.containsLoanShr],
      fun ℓ' => by simp [List.flatMap_cons, hlm_in ℓ', Val.containsLoanMut],
      by simp [List.flatMap_cons, hal_in, activeLoanMutTys],
      by simp [List.flatMap_cons, hab_in, activeBorrowMutTys, Val.ty, hty],
      by simp [List.flatMap_cons, hbd_in, Val.activeBorrowsMutData, Val.ty, hty]⟩

private theorem ownValLoanFrac_symCtx_indep_of_hasNoSymB {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {fb fl : FracMap}
    {v : Val} {v_llbc : LLBC.Val} {hv : DataVal} {S_sym₀ S_sym₁ : SymCtx}
    (hno : v.hasNoSymB = Bool.true) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym₀ ⊣⊢
      OwnValLoanFrac γt L S ρ fb fl v v_llbc hv S_sym₁ := by
  refine OwnValLoanFrac.congr_symCtx_of_symB (GF := GF) fun σ hc => ?_
  exfalso
  clear S_sym₀ S_sym₁ fb fl v_llbc hv ρ L S γt
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymB] at hc
  | symB _ _ => simp [Val.hasNoSymB] at hno
  | left w _ ih | right w _ ih | borrowMut _ w ih | loanShr _ w ih => exact ih hno hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasNoSymB, Bool.and_eq_true] at hno
    simp only [valContainsSymB, Bool.or_eq_true] at hc
    exact hc.elim (ih₀ hno.1) (ih₁ hno.2)

private theorem readHoleStateData?_of_ownValLoanFrac {Eff : LeanDev.ITree.Effect}
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : SemEnv Eff}
    {h : Hole} {id : Ident} {v : Val} {fb fl : FracMap} {v_llbc : LLBC.Val} {hv_root hu : DataVal}
    {S_sym : SymCtx}
    (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hlook : Ω.lookup h = some v) (hmove : v.canMove = Bool.true) (hnoSymB : v.hasNoSymB = Bool.true)
    (hρ : ρ.vars.lookup? (identKey id) = some hv_root)
    (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    OwnValLoanFrac (GF := GF) γt L S ρ.vars fb fl v v_llbc hu S_sym ⊢
      ⌜readHoleStateData? Ω ρ.vars h = some hu⌝ := by
  have hstrip : v.stripLoans = v := by
    have hno := (canMove_hasNoSymB_props hmove hnoSymB).1
    cases v <;> simp [Val.hasOuterLoan] at hno <;> rfl
  have heval_prev : evalHolePrevData? ρ.vars h = some hu := by
    clear hlook hmove hnoSymB hstrip
    induction h generalizing hu with
    | id x =>
      dsimp only [Hole.root] at hr; cases hr
      dsimp only [holeToValHole, dataValLookup?] at hlk; cases hlk; exact hρ
    | abs _ _ => simp [Hole.insideAbs] at hna
    | step h δ ih =>
      cases δ <;> simp only [Hole.insideAbs, Hole.root, holeToValHole, evalHolePrevData?, dataValLookup?] at hna hr hlk ⊢
      · cases hp : dataValLookup? hv_root (holeToValHole h) with
        | none => rw [hp] at hlk; cases hlk
        | some w =>
          rw [ih hna hr hp]; rw [hp] at hlk
          cases w <;> simp at hlk; subst hlk; rfl
      · cases hp : dataValLookup? hv_root (holeToValHole h) with
        | none => rw [hp] at hlk; cases hlk
        | some w =>
          rw [ih hna hr hp]; rw [hp] at hlk
          cases w <;> simp at hlk; subst hlk; rfl
      · cases hp : dataValLookup? hv_root (holeToValHole h) with
        | none => rw [hp] at hlk; cases hlk
        | some w =>
          rw [ih hna hr hp]; rw [hp] at hlk
          cases w <;> simp at hlk; subst hlk; rfl
      · cases hp : dataValLookup? hv_root (holeToValHole h) with
        | none => rw [hp] at hlk; cases hlk
        | some w =>
          rw [ih hna hr hp]; rw [hp] at hlk
          cases w <;> simp at hlk; subst hlk; rfl
      · exact ih hna hr hlk
      · exact ih hna hr hlk
  cases v with
  | sym σ₀ τ₀ =>
    dsimp only [OwnValLoanFrac]
    iintro H
    icases H with ⟨%hρσ, _⟩
    ipureintro; simp [readHoleStateData?, hlook, hstrip, hρσ]
  | borrowMut ℓ₀ w₀ =>
    cases w₀ with
    | sym σ₀ τ₀ =>
      dsimp only [OwnValLoanFrac]
      iintro H
      icases H with ⟨%v_in, _, %hρσ, _⟩
      ipureintro; simp [readHoleStateData?, hlook, hstrip, hρσ]
    | bot _ | loanMut _ _ => simp [Val.canMove, Val.canTakeMutBor] at hmove
    | symB _ _ => simp [Val.hasNoSymB] at hnoSymB
    | lit _ | rawPtr _ _ _ | loanShr _ _ | borrowMut _ _
    | borrowShr _ _ | borrowRes _ _ | pair _ _ | left _ _ | right _ _ | ignored _ =>
      iintro _
      ipureintro
      dsimp only [readHoleStateData?]; rw [hlook, Option.map_some, hstrip]
      exact heval_prev
  | bot _ | loanMut _ _ => simp [Val.canMove, Val.canTakeMutBor] at hmove
  | symB _ _ => simp [Val.hasNoSymB] at hnoSymB
  | lit _ | rawPtr _ _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _
  | pair _ _ | left _ _ | right _ _ | ignored _ =>
    iintro _
    ipureintro
    dsimp only [readHoleStateData?]; rw [hlook, Option.map_some, hstrip]
    exact heval_prev

private theorem eqUpToRegions_trans {τ₁ τ₂ τ₃ : Ty}
    (h₁ : EqUpToRegions τ₁ τ₂) (h₂ : EqUpToRegions τ₂ τ₃) : EqUpToRegions τ₁ τ₃ :=
  eqUpToRegions_iff_eraseRegions_eq.mpr
    ((eqUpToRegions_iff_eraseRegions_eq.mp h₁).trans (eqUpToRegions_iff_eraseRegions_eq.mp h₂))

private theorem eqUpToRegions_symm {τ₁ τ₂ : Ty}
    (h : EqUpToRegions τ₁ τ₂) : EqUpToRegions τ₂ τ₁ :=
  eqUpToRegions_iff_eraseRegions_eq.mpr (eqUpToRegions_iff_eraseRegions_eq.mp h).symm

private def borrowMutLLBCMatch (L : Loan → LLBC.Loan) : Val → LLBC.Val → Prop
  | .pair v₀ v₁, .pair u₀ u₁ => borrowMutLLBCMatch L v₀ u₀ ∧ borrowMutLLBCMatch L v₁ u₁
  | .left v₀ _, .left u₀ _ | .right v₀ _, .right u₀ _ => borrowMutLLBCMatch L v₀ u₀
  | .borrowMut ℓ _, .borrowMut ℓ_pl _ => L ℓ = ℓ_pl
  | .lit _, _ | .rawPtr _ _ _, _ | .sym _ _, _ | .borrowShr _ _, _
  | .symB _ _, _ | .bot _, _ | .loanMut _ _, _ | .loanShr _ _, _
  | .borrowRes _ _, _ | .ignored _, _ => True
  | _, _ => False

private abbrev ShrOrigEntry := Loan × LLBC.Loan × PosFrac × LLBC.Val × DataVal

private def shrOfEntries (xs : List ShrOrigEntry) : ShrList :=
  xs.map fun (_, ℓ_pl, q, u_pl, _) => (ℓ_pl, q, u_pl)

private def fracOfEntries (xs : List ShrOrigEntry) : FracMap :=
  xs.foldr (fun (ℓ, _, q, _, _) acc => FracMap.add (FracMap.single ℓ q.toShrFrac) acc) FracMap.empty

private theorem shrOfEntries_append (xs ys : List ShrOrigEntry) :
    shrOfEntries (xs ++ ys) = shrOfEntries xs ++ shrOfEntries ys :=
  List.map_append ..

private theorem fracOfEntries_append (xs ys : List ShrOrigEntry) :
    fracOfEntries (xs ++ ys) = FracMap.add (fracOfEntries xs) (fracOfEntries ys) := by
  induction xs with
  | nil => simp [fracOfEntries, FracMap.empty_add]
  | cons x xs ih =>
    change FracMap.add (FracMap.single x.1 x.2.2.1.toShrFrac) (fracOfEntries (xs ++ ys)) =
      FracMap.add (FracMap.add (FracMap.single x.1 x.2.2.1.toShrFrac) (fracOfEntries xs)) (fracOfEntries ys)
    rw [ih, FracMap.add_assoc]

private theorem ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions :
    ∀ {τ₁ τ₂ : Ty} {v : LLBC.Val} {hv : DataVal},
      OwnPlainValTy τ₁ v hv → EqUpToRegions τ₁ τ₂ → τ₂.noRawPtrRegions = Bool.true →
      SymTyMatchesOwn τ₂ v hv ∧ symShrLeaves τ₂ v hv = [] ∧ v.sizeof = τ₂.sizeof
  | .bool, .bool, _, _, h, _, _ => by
    cases h with | bool b => exact ⟨.bool b, rfl, rfl⟩
  | .int, .int, _, _, h, _, _ => by
    cases h with | int n => exact ⟨.int n, rfl, rfl⟩
  | .unit, .unit, _, _, h, _, _ => by
    cases h; exact ⟨.unit, rfl, rfl⟩
  | .rawPtr _, .rawPtr _, _, _, h, _, _ => by
    cases h with | rawPtr bi off _ => exact ⟨.rawPtr bi off _, rfl, rfl⟩
  | .unsafeCell τ₀, .unsafeCell τ', _, _, h, .unsafeCell heq₀, hnr => by
    cases h with | unsafeCell hlen =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hnr₀ : τ₀.noRawPtrRegions = Bool.true := (eqUpToRegions_noRawPtrRegions heq₀).trans hnr
    refine ⟨.unsafeCell ((sizeof_toLLBCTy τ₀).trans (eqUpToRegions_sizeof_eq heq₀))
      (hlen.trans (eqUpToRegions_sizeof_eq heq₀)) (fun hnb' => by
        have hnb₀ : τ₀.hasBorrows = Bool.false := (eqUpToRegions_hasBorrows heq₀).trans hnb'
        rw [eq_of_eqUpToRegions_of_hasBorrows_false hnb₀ hnr₀ heq₀]),
      rfl, by simp [LLBC.Val.sizeof, Ty.sizeof, eqUpToRegions_sizeof_eq heq₀]⟩
  | .adt s₀, .adt s', _, _, h, .adt hadt, hnr => by
    cases h with | adt hmv hlen =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hnr₀ : adtSpecNoRawPtrRegions s₀ = Bool.true :=
      (llbc_eqUpToRegions_tyNoRawPtrRegions (.adt s₀) (.adt s') (.adt hadt)).trans hnr
    have hname : s₀.name = s'.name := by cases hadt; rfl
    have hsz_s : s₀.sizeof = s'.sizeof := by cases hadt; simp [LLBC.AdtSpec.sizeof]
    rw [hname]
    refine ⟨.adt hadt hmv hlen (fun hnb' => by
        have hnb₀ : s₀.hasBorrows = Bool.false :=
          (eqUpToRegions_hasBorrows (.adt hadt)).trans hnb'
        exact llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false _ hnb₀ hnr₀ _ hadt),
      rfl, by simp [LLBC.Val.sizeof, Ty.sizeof, hsz_s]⟩
  | .pair a₀ a₁, .pair b₀ b₁, _, _, .pair h₀ h₁, .pair heq₀ heq₁, hnr => by
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    obtain ⟨s₀, l₀, sz₀⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions h₀ heq₀ hnr.1
    obtain ⟨s₁, l₁, sz₁⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions h₁ heq₁ hnr.2
    exact ⟨.pair s₀ s₁, by simp [symShrLeaves, l₀, l₁], by simp [LLBC.Val.sizeof, Ty.sizeof, sz₀, sz₁]⟩
  | .sum a₀ a₁, .sum b₀ b₁, _, _, .left h₀ hsz₁, .sum heq₀ heq₁, hnr => by
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    obtain ⟨s₀, l₀, sz₀⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions h₀ heq₀ hnr.1
    have hsz₁' := hsz₁.trans (eqUpToRegions_sizeof_eq heq₁)
    exact ⟨.left s₀ hsz₁', by simpa [symShrLeaves] using l₀,
      by simp [LLBC.Val.sizeof, Ty.sizeof, sz₀, hsz₁']⟩
  | .sum a₀ a₁, .sum b₀ b₁, _, _, .right h₁ hsz₀, .sum heq₀ heq₁, hnr => by
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    obtain ⟨s₁, l₁, sz₁⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions h₁ heq₁ hnr.2
    have hsz₀' := hsz₀.trans (eqUpToRegions_sizeof_eq heq₀)
    exact ⟨.right s₁ hsz₀', by simpa [symShrLeaves] using l₁,
      by simp [LLBC.Val.sizeof, Ty.sizeof, sz₁, hsz₀']⟩

private theorem toSymbolicWithBorrows_prep {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {fb fl : FracMap},
      v.canMove = Bool.true →
      v.hasNoSymB = Bool.true →
      v.mutBorrowPayloadsPlain = Bool.true →
      τ.flatMut = Bool.true →
      τ.noRawPtrRegions = Bool.true →
      τ.noRefInRef = Bool.true →
      EqUpToRegions v.ty τ →
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s,
          w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          v.badBorrowShrResTy ℓ τ_ref = 0 ∧
          S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym) →
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
        ∃ (xs : List ShrOrigEntry),
          ⌜SymTyMatchesOwn τ v_llbc hv ∧
           SymShrTokMatch (shrOfEntries xs) (symShrLeaves τ v_llbc hv) ∧
           v_llbc.sizeof = τ.sizeof ∧
           fb = fracOfEntries xs ∧
           fl = FracMap.empty ∧
           borrowMutLLBCMatch L v v_llbc ∧
           (∀ p ∈ xs, L p.1 = p.2.1 ∧ S p.1 = some (p.2.2.2.1, p.2.2.2.2))⌝ ∗
          symRawShrTokBag γt (shrOfEntries xs) := by
  intro v
  induction v with
  | lit l =>
    intro τ v_llbc hv fb fl _ _ _ _ _ _ heq _
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    iexists []
    isplit
    · ipureintro
      refine ⟨by cases l <;> cases heq <;> constructor, by simp [shrOfEntries, symShrLeaves, SymShrTokMatch],
        by cases l <;> cases heq <;> rfl, rfl, rfl, trivial, fun _ h => nomatch h⟩
    · simp only [shrOfEntries, List.map_nil, symRawShrTokBag]; ipureintro; trivial
  | rawPtr bi off τ_p =>
    intro τ v_llbc hv fb fl _ _ _ _ _ _ heq _
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    cases heq
    iexists []
    isplit
    · ipureintro
      refine ⟨.rawPtr bi off _, by simp [shrOfEntries, symShrLeaves, SymShrTokMatch],
        rfl, rfl, rfl, trivial, fun _ h => nomatch h⟩
    · simp only [shrOfEntries, List.map_nil, symRawShrTokBag]; ipureintro; trivial
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ _ _ hm; simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ =>
    intro _ _ _ _ _ _ hn; simp [Val.hasNoSymB] at hn
  | sym σ_w τ_w =>
    intro τ v_llbc hv fb fl _ _ _ _ hnr _ heq _
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨_, hplain, _, rfl, rfl⟩
    obtain ⟨hsym, hleaves, hsz'⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions hplain heq hnr
    iexists []
    isplit
    · ipureintro
      refine ⟨hsym, by simp [shrOfEntries, hleaves, SymShrTokMatch], hsz', rfl, rfl, trivial, fun _ h => nomatch h⟩
    · simp only [shrOfEntries, List.map_nil, symRawShrTokBag]; ipureintro; trivial
  | left w τ₁_w ih =>
    intro τ v_llbc hv fb fl hm hn hmp hflat hnr hnoRef heq hshr
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v₀, %τ₁_llbc, %hv₀, %⟨rfl, hsz₁, rfl⟩, Hv₀⟩
    have hshr₀ : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          w.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ hc => by
      obtain ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩ := hshr ℓ hc
      exact ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩
    icases ih hm hn hmp hflat.1 hnr.1 hnoRef.1 heq₀ hshr₀ $$ Hv₀ with
      ⟨%xs, ⟨%hm₀, %htok₀, %hsz₀, %hfb, %hfl, %hbm₀, %hxs⟩, Hbag⟩
    have hsz₁' : τ₁_llbc.sizeof = _ := hsz₁.trans (eqUpToRegions_sizeof_eq heq₁)
    iexists xs
    isplitl []
    · ipureintro
      refine ⟨.left hm₀ hsz₁', by simpa [symShrLeaves] using htok₀,
        by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁'], hfb, hfl, hbm₀, hxs⟩
    · iexact Hbag
  | right w τ₀_w ih =>
    intro τ v_llbc hv fb fl hm hn hmp hflat hnr hnoRef heq hshr
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v₁, %τ₀_llbc, %hv₁, %⟨rfl, hsz₀, rfl⟩, Hv₁⟩
    have hshr₁ : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          w.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ hc => by
      obtain ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩ := hshr ℓ hc
      exact ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩
    icases ih hm hn hmp hflat.2 hnr.2 hnoRef.2 heq₁ hshr₁ $$ Hv₁ with
      ⟨%xs, ⟨%hm₁, %htok₁, %hsz₁, %hfb, %hfl, %hbm₁, %hxs⟩, Hbag⟩
    have hsz₀' : τ₀_llbc.sizeof = _ := hsz₀.trans (eqUpToRegions_sizeof_eq heq₀)
    iexists xs
    isplitl []
    · ipureintro
      refine ⟨.right hm₁ hsz₀', by simpa [symShrLeaves] using htok₁,
        by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₁, hsz₀'], hfb, hfl, hbm₁, hxs⟩
    · iexact Hbag
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ v_llbc hv fb fl hm hn hmp hflat hnr hnoRef heq hshr
    cases heq with | pair heq₀ heq₁ =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
    simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨rfl, rfl, rfl, rfl⟩, Hv₀, Hv₁⟩
    have hshr₀ : ∀ ℓ, v₀.containsBorrowShrRes ℓ = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          v₀.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ hc => by
      obtain ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩ :=
        hshr ℓ (by simp [Val.containsBorrowShrRes, hc])
      simp only [Val.badBorrowShrResTy] at hbad
      exact ⟨ws, τr, up, hs, hc1, hc3, Nat.eq_zero_of_add_eq_zero_right hbad, hc4, hc5, hc6⟩
    have hshr₁ : ∀ ℓ, v₁.containsBorrowShrRes ℓ = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          v₁.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ hc => by
      obtain ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩ :=
        hshr ℓ (by simp [Val.containsBorrowShrRes, hc])
      simp only [Val.badBorrowShrResTy] at hbad
      exact ⟨ws, τr, up, hs, hc1, hc3, Nat.eq_zero_of_add_eq_zero_left hbad, hc4, hc5, hc6⟩
    icases ih₀ hm.1 hn.1 hmp.1 hflat.1 hnr.1 hnoRef.1 heq₀ hshr₀ $$ Hv₀ with
      ⟨%xs₀, ⟨%hm₀, %htok₀, %hsz₀, %hfb₀, %hfl₀, %hbm₀, %hxs₀⟩, Hbag₀⟩
    icases ih₁ hm.2 hn.2 hmp.2 hflat.2 hnr.2 hnoRef.2 heq₁ hshr₁ $$ Hv₁ with
      ⟨%xs₁, ⟨%hm₁, %htok₁, %hsz₁, %hfb₁, %hfl₁, %hbm₁, %hxs₁⟩, Hbag₁⟩
    iexists (xs₀ ++ xs₁)
    isplitl []
    · ipureintro
      refine ⟨.pair hm₀ hm₁, ?_, by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁],
        by rw [fracOfEntries_append, hfb₀, hfb₁], by simp [hfl₀, hfl₁, FracMap.add_empty], ⟨hbm₀, hbm₁⟩, ?_⟩
      · rw [shrOfEntries_append]; simp only [symShrLeaves]
        exact htok₀.append htok₁
      · intro p hp; rcases List.mem_append.mp hp with hp₀ | hp₁
        · exact hxs₀ p hp₀
        · exact hxs₁ p hp₁
    · rw [shrOfEntries_append]
      iapply (symRawShrTokBag_append γt (shrOfEntries xs₀) (shrOfEntries xs₁)).mpr
      iframe Hbag₀ Hbag₁
  | borrowShr ℓ τ_w =>
    intro τ v_llbc hv fb fl _ _ _ hflat hnr hnoRef heq hshr
    cases heq with | @ref _ r_t _ τ_b heq_b =>
    simp only [Ty.flatMut] at hflat
    simp only [Ty.noRawPtrRegions] at hnr
    simp only [Ty.noRefInRef, Bool.and_eq_true, Bool.not_eq_true'] at hnoRef
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
    rcases hp with ⟨rfl, hS, rfl, rfl, rfl⟩
    obtain ⟨w_shr, τ_ref, u_pl', hv_s', hcan, heq_w, hbad, hS', hnoshr', hval⟩ :=
      hshr ℓ (by simp [Val.containsBorrowShrRes])
    rw [hS] at hS'; cases hS'
    have heq_wref : EqUpToRegions τ_w τ_ref := by
      simp only [Val.badBorrowShrResTy, beq_self_eq_true, Bool.true_and] at hbad
      cases hd : decide (EqUpToRegions τ_w τ_ref) with
      | true => exact of_decide_eq_true hd
      | false => simp [hd] at hbad
    have heq_wb : EqUpToRegions w_shr.ty τ_b :=
      eqUpToRegions_trans heq_w (eqUpToRegions_trans (eqUpToRegions_symm heq_wref) heq_b)
    obtain ⟨hsym_shr, hsz_shr⟩ :=
      symTyMatchesShr_of_valMatchesLLBCShr hcan hnoRef.1 hflat hnr heq_wb hnoshr' hval
    iexists [(ℓ, L ℓ, q, u_pl, hv)]
    isplitl []
    · ipureintro
      refine ⟨.ref hsym_shr.valHasType, ?_, rfl, by simp [fracOfEntries, FracMap.add_empty], rfl,
        trivial, fun p hp => ?_⟩
      · simp only [shrOfEntries, List.map_cons, List.map_nil, symShrLeaves, SymShrTokMatch]
        exact .cons ⟨rfl, hsym_shr, hsz_shr⟩ .nil
      · rcases List.mem_singleton.mp hp with rfl; exact ⟨rfl, hS⟩
    · simp only [shrOfEntries, List.map_cons, List.map_nil, symRawShrTokBag, symRawShrTok]
      isplitr []; · iexists a_pl; iframe Hshr Haddr
      · ipureintro; trivial
  | borrowMut ℓ w ih =>
    intro τ v_llbc hv fb fl hm hn hmp hflat hnr hnoRef heq hshr
    cases heq with | @refMut _ r_t _ τ_in heq_in =>
    simp only [Val.canMove, Val.canTakeMutBor] at hm
    simp only [Val.hasNoSymB] at hn
    have hplain_w : w.isPlainVal = Bool.true := hmp
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    simp only [Ty.noRawPtrRegions] at hnr
    simp only [Ty.noRefInRef] at hnoRef
    have hnb_w : w.ty.hasBorrows = Bool.false :=
      (eqUpToRegions_hasBorrows heq_in).trans hflat
    have hnr_w : w.ty.noRawPtrRegions = Bool.true :=
      (eqUpToRegions_noRawPtrRegions heq_in).trans hnr
    have hw_eq : w.ty = τ_in :=
      eq_of_eqUpToRegions_of_hasBorrows_false hnb_w hnr_w heq_in
    have hflat_in : τ_in.flatMut = Bool.true := by
      have hfm : ∀ t : Ty, t.hasBorrows = Bool.false → t.flatMut = Bool.true := by
        intro t ht
        induction t with
        | bool | int | unit | rawPtr _ => rfl
        | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at ht
        | pair t₀ t₁ ih₀ ih₁ =>
          simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
          simp [Ty.flatMut, ih₀ ht.1, ih₁ ht.2]
        | sum t₀ t₁ ih₀ ih₁ =>
          simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
          simp [Ty.flatMut, ih₀ ht.1, ih₁ ht.2]
        | unsafeCell t₀ =>
          simp only [Ty.hasBorrows] at ht; simp [Ty.flatMut, ht]
        | adt s =>
          simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq,
            Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
          simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, ht.2]
      exact hfm τ_in hflat
    have hmp_in : w.mutBorrowPayloadsPlain = Bool.true := by
      have hmpp : ∀ u : Val, u.isPlainVal = Bool.true → u.mutBorrowPayloadsPlain = Bool.true := by
        intro u hu
        induction u with
        | lit _ | rawPtr _ _ _ | sym _ _ => rfl
        | pair _ _ ih₀ ih₁ =>
          simp only [Val.isPlainVal, Bool.and_eq_true] at hu
          simp [Val.mutBorrowPayloadsPlain, ih₀ hu.1, ih₁ hu.2]
        | left _ _ ih₀ | right _ _ ih₀ => exact ih₀ hu
        | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _
        | borrowRes _ _ | symB _ _ | ignored _ => simp [Val.isPlainVal] at hu
      exact hmpp w hplain_w
    have hno_br_w : ∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.false :=
      (isPlainVal_noRefs hplain_w).1
    have hshr_in : ∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          w.badBorrowShrResTy ℓ' τ_ref = 0 ∧ S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ' hc => by
      rw [hno_br_w ℓ'] at hc; cases hc
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v_in, %rfl, Hv_in⟩
    icases ih hm hn hmp_in hflat_in hnr hnoRef heq_in hshr_in $$ Hv_in with
      ⟨%xs, ⟨%hm_in, %htok_in, %hsz_in, %hfb_in, %hfl_in, _, %hxs⟩, Hbag⟩
    have hplain_in : OwnPlainValTy τ_in v_in hv := hm_in.to_ownPlainValTy hflat
    have his : v_in.isLLBC = Bool.true := hm_in.isLLBC
    have houter : v_in.hasOuterLoan = Bool.false := hm_in.hasOuterLoan_false
    have hnoshr : v_in.hasNoLoanShr = Bool.true := hm_in.hasNoLoanShr
    have hno_shr_bag : symShrLeaves τ_in v_in hv = [] := by
      have hleaves_nil : ∀ {t u d}, OwnPlainValTy t u d → symShrLeaves t u d = [] := by
        intro t u d hp; induction hp with
        | bool | int | unit | rawPtr | unsafeCell | adt => rfl
        | pair _ _ ih₀ ih₁ => simp [symShrLeaves, ih₀, ih₁]
        | left _ _ ih₀ | right _ _ ih₀ => simpa [symShrLeaves] using ih₀
      exact hleaves_nil hplain_in
    rw [hno_shr_bag] at htok_in
    have hxs_nil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons _ _ => cases htok_in
    subst hxs_nil
    iexists []
    isplitl []
    · ipureintro
      refine ⟨.refMut his houter hnoshr hsz_in hm_in.valHasType (fun _ => hplain_in),
        by simp [shrOfEntries, symShrLeaves, SymShrTokMatch], rfl, hfb_in, hfl_in, rfl,
        fun _ h => nomatch h⟩
    · iexact Hbag

private theorem bigSepL_extract_mem {α : Type} [DecidableEq α] {P : α → IProp GF}
    {xs : List α} {a : α} (_hnd : xs.Nodup) (hmem : a ∈ xs) :
    ([∗list] x ∈ xs, P x) ⊢ P a ∗ ([∗list] x ∈ xs.erase a, P x) := by
  have hperm : xs.Perm (a :: xs.erase a) := List.perm_cons_erase hmem
  iintro H
  ihave Hperm := (BI.BigSepL.bigSepL_perm hperm).mp $$ H
  icases BI.BigSepL.bigSepL_cons.mp $$ Hperm with ⟨Ha, Hrest⟩
  iframe Ha Hrest

private theorem projResShr_ref_self {γt : LLBC.ThreadId} {ρ : RegionVar}
    {p : LLBC.Loan × PosFrac × LLBC.Val} {τ₀ : Ty} {v_llbc : LLBC.Val} :
    ProjResShr (GF := GF) γt [ρ] [p] (.ref ρ τ₀) v_llbc ⊢ symRawShrTok γt p.1 p.2.1 p.2.2 := by
  rcases p with ⟨ℓ_pl, q, u_pl⟩
  have hmem : ([ρ].contains ρ) = Bool.true := by simp
  cases v_llbc with
  | borrowShr ℓ_pl' =>
    dsimp only [ProjResShr]; rw [hmem]; simp only [ite_true]
    iintro ⟨_, Hraw⟩; iexact Hraw
  | _ =>
    all_goals
      dsimp only [ProjResShr]; rw [hmem]; simp only [ite_true]
      iintro %hf; cases hf

private theorem projResShr_distinctRegions_to_symRawShrTokBag {γt : LLBC.ThreadId} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList} {rs : List RegionVar},
      rs.Nodup →
      (∀ ρ ∈ τ.allRegions, ρ ∈ rs) →
      SymTyMatchesOwn τ v_llbc hv →
      SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
      ([∗list] r ∈ rs, ProjResShr (GF := GF) γt [r] shr τ v_llbc) ⊢ symRawShrTokBag γt shr := by
  intro τ
  induction τ with
  | bool =>
    intro v_llbc hv shr rs _ _ hmatch htok
    cases hmatch; simp only [symShrLeaves] at htok
    cases shr with
    | nil => dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
    | cons _ _ => cases htok
  | int =>
    intro v_llbc hv shr rs _ _ hmatch htok
    cases hmatch; simp only [symShrLeaves] at htok
    cases shr with
    | nil => dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
    | cons _ _ => cases htok
  | unit =>
    intro v_llbc hv shr rs _ _ hmatch htok
    cases hmatch; simp only [symShrLeaves] at htok
    cases shr with
    | nil => dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
    | cons _ _ => cases htok
  | rawPtr _ =>
    intro v_llbc hv shr rs _ _ hmatch htok
    cases hmatch; simp only [symShrLeaves] at htok
    cases shr with
    | nil => dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
    | cons _ _ => cases htok
  | unsafeCell _ =>
    intro v_llbc hv shr rs _ _ hmatch htok
    cases hmatch; simp only [symShrLeaves] at htok
    cases shr with
    | nil => dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
    | cons _ _ => cases htok
  | refMut _ _ =>
    intro v_llbc hv shr rs _ _ hmatch htok
    cases hmatch; simp only [symShrLeaves] at htok
    cases shr with
    | nil => dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
    | cons _ _ => cases htok
  | adt _ =>
    intro v_llbc hv shr rs _ _ hmatch htok
    cases hmatch; simp only [symShrLeaves] at htok
    cases shr with
    | nil => dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
    | cons _ _ => cases htok
  | ref ρ τ₀ =>
    intro v_llbc hv shr rs hnd hsub hmatch htok
    cases hmatch with | @ref _ _ ℓ_pl _ _ =>
    simp only [symShrLeaves] at htok
    cases shr with
    | nil => cases htok
    | cons p rest =>
      cases rest with
      | cons _ _ => cases htok with | cons _ hrest => cases hrest
      | nil =>
        cases htok with | cons hhd _ =>
        have hmem : ρ ∈ rs := hsub ρ (by simp [Ty.allRegions])
        iintro H
        icases bigSepL_extract_mem hnd hmem $$ H with ⟨Hρ, _⟩
        ihave Hraw := projResShr_ref_self $$ Hρ
        dsimp only [symRawShrTokBag]
        isplitl [Hraw]; · iexact Hraw
        · ipureintro; trivial
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc hv shr rs hnd hsub hmatch htok
    cases hmatch with
    | left hm₀ _ =>
      have hsub₀ : ∀ ρ ∈ τ₀.allRegions, ρ ∈ rs := fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])
      exact ih₀ hnd hsub₀ hm₀ (by simpa [symShrLeaves] using htok)
    | right hm₁ _ =>
      have hsub₁ : ∀ ρ ∈ τ₁.allRegions, ρ ∈ rs := fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])
      exact ih₁ hnd hsub₁ hm₁ (by simpa [symShrLeaves] using htok)
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc hv shr rs hnd hsub hmatch htok
    cases hmatch with | @pair _ _ v₀ v₁ hv₀ hv₁ hm₀ hm₁ =>
    simp only [symShrLeaves, symShrTokMatch_append_iff, symShrLeaves_length_of_own hm₀] at htok
    have hsub₀ : ∀ ρ ∈ τ₀.allRegions, ρ ∈ rs := fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])
    have hsub₁ : ∀ ρ ∈ τ₁.allRegions, ρ ∈ rs := fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])
    iintro H
    have hsplit : ([∗list] r ∈ rs, ProjResShr (GF := GF) γt [r] shr (.pair τ₀ τ₁) (.pair v₀ v₁)) ⊢
        ([∗list] r ∈ rs, ProjResShr γt [r] (shr.take (symShrLeafCount τ₀ v₀)) τ₀ v₀) ∗
        ([∗list] r ∈ rs, ProjResShr γt [r] (shr.drop (symShrLeafCount τ₀ v₀)) τ₁ v₁) := by
      dsimp only [ProjResShr]; exact bigSepL_sep_split rs
    icases hsplit $$ H with ⟨H₀, H₁⟩
    ihave Hb₀ := ih₀ hnd hsub₀ hm₀ htok.1 $$ H₀
    ihave Hb₁ := ih₁ hnd hsub₁ hm₁ htok.2 $$ H₁
    have hbag_rw : symRawShrTokBag (GF := GF) γt
        (shr.take (symShrLeafCount τ₀ v₀) ++ shr.drop (symShrLeafCount τ₀ v₀)) ⊢
        symRawShrTokBag γt shr := by
      rw [List.take_append_drop]
    iapply hbag_rw
    iapply (symRawShrTokBag_append γt _ _).mpr
    iframe Hb₀ Hb₁

private theorem symRawShrTokBag_to_shrTokBag {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {xs : List ShrOrigEntry},
      (∀ p ∈ xs, L p.1 = p.2.1 ∧ S p.1 = some (p.2.2.2.1, p.2.2.2.2)) →
      symRawShrTokBag (GF := GF) γt (shrOfEntries xs) ⊢
        ∃ ls_out : List Loan,
          ⌜ls_out.Nodup ∧ ∀ ℓ, (fracOfEntries xs ℓ).isSome = Bool.true → ℓ ∈ ls_out⌝ ∗
          shrTokBag γt L S (fracOfEntries xs) ls_out
  | [], _ => by
    iintro _
    iexists []
    isplit
    · ipureintro; exact ⟨List.nodup_nil, fun ℓ h => by simp [fracOfEntries, FracMap.empty] at h⟩
    · dsimp only [fracOfEntries, List.foldr_nil]
      iapply shrTokBag_empty
  | (ℓ, ℓ_pl, q, u_pl, hv_s) :: rest, hxs => by
    obtain ⟨hL, hS⟩ := hxs (ℓ, ℓ_pl, q, u_pl, hv_s) List.mem_cons_self
    have hrest := symRawShrTokBag_to_shrTokBag (γt := γt) (L := L) (S := S)
      (xs := rest) (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
    change symRawShrTokBag (GF := GF) γt ((ℓ_pl, q, u_pl) :: shrOfEntries rest) ⊢ _
    have hfe : fracOfEntries ((ℓ, ℓ_pl, q, u_pl, hv_s) :: rest) =
        FracMap.add (FracMap.single ℓ q.toShrFrac) (fracOfEntries rest) := rfl
    rw [hfe]
    dsimp only [symRawShrTokBag]
    iintro ⟨Hraw, Hbag⟩
    ihave Htok : optShrTok (GF := GF) γt L S ℓ (some q.toShrFrac) $$ [Hraw]
    · iapply (symRawShrTok_to_optShrTok γt L S ℓ ℓ_pl q u_pl hv_s hL hS) $$ Hraw
    icases hrest $$ Hbag with ⟨%ls, ⟨%hnd, %hcov⟩, Hls⟩
    let ls' := if ℓ ∈ ls then ls else ℓ :: ls
    have hnd' : ls'.Nodup := by
      by_cases hm : ℓ ∈ ls
      · simp [ls', hm, hnd]
      · simp [ls', hm, hnd]
    have hcov' : ∀ ℓ', (FracMap.add (FracMap.single ℓ q.toShrFrac) (fracOfEntries rest) ℓ').isSome = Bool.true → ℓ' ∈ ls' := by
      intro ℓ' hs
      by_cases he : ℓ' = ℓ
      · subst he
        by_cases hm : ℓ' ∈ ls
        · simp [ls', hm]
        · simp [ls', hm]
      · have hs' : (fracOfEntries rest ℓ').isSome = Bool.true := by
          simp only [FracMap.add, FracMap.single, beq_false_of_ne he] at hs; exact hs
        have hmem := hcov ℓ' hs'
        by_cases hm : ℓ ∈ ls
        · simp [ls', hm, hmem]
        · simp [ls', hm, hmem]
    iexists ls'
    isplit
    · ipureintro; exact ⟨hnd', hcov'⟩
    · iapply (shrTokBag_deposit_single γt L S ℓ q.toShrFrac hnd hcov)
      iframe Htok Hls

private theorem nodup_fst_filterMap {α : Type} (f : RegionVar × DataVal → Option α)
    (g : α → RegionVar) (hg : ∀ p a, f p = some a → g a = p.1)
    {xs : List (RegionVar × DataVal)} (hnd : (xs.map Prod.fst).Nodup) :
    ((xs.filterMap f).map g).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases hf : f x with
    | none => exact ih hnd.2
    | some a =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, ih hnd.2⟩
      obtain ⟨b, hb, hgb⟩ := List.mem_map.mp hmem
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hb
      have hxy : x.1 = y.1 := (hg x a hf).symm.trans (hgb.symm.trans (hg y b hfy))
      rw [hxy]
      exact List.mem_map_of_mem hy

private theorem projResMut_pair_none_some {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ u₁ : LLBC.Val} {dv : DataVal} {dt₁ : DataTy}
    (h0 : giveBackDataTy? R τ₀ = none) (h1 : giveBackDataTy? R τ₁ = some dt₁) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair u₀ u₁) dv ⊢ ProjResMut γt R τ₁ u₁ dv := by
  dsimp only [ProjResMut]; rw [h0, h1]

private theorem projResMut_pair_some_none {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ u₁ : LLBC.Val} {dv : DataVal} {dt₀ : DataTy}
    (h0 : giveBackDataTy? R τ₀ = some dt₀) (h1 : giveBackDataTy? R τ₁ = none) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair u₀ u₁) dv ⊢ ProjResMut γt R τ₀ u₀ dv := by
  dsimp only [ProjResMut]; rw [h0, h1]

private theorem projResMut_pair_some_some {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ u₁ : LLBC.Val} {dv₀ dv₁ : DataVal} {dt₀ dt₁ : DataTy}
    (h0 : giveBackDataTy? R τ₀ = some dt₀) (h1 : giveBackDataTy? R τ₁ = some dt₁) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair u₀ u₁) (.pair dv₀ dv₁) ⊢
      ProjResMut γt R τ₀ u₀ dv₀ ∗ ProjResMut γt R τ₁ u₁ dv₁ := by
  dsimp only [ProjResMut]; rw [h0, h1]

private theorem projResMut_pair_some_some_elim {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ u₁ : LLBC.Val} {dv : DataVal} {dt₀ dt₁ : DataTy}
    (h0 : giveBackDataTy? R τ₀ = some dt₀) (h1 : giveBackDataTy? R τ₁ = some dt₁)
    (hnp : ∀ a b, dv ≠ .pair a b) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair u₀ u₁) dv ⊢ ⌜False⌝ := by
  cases dv with
  | pair a b => exact absurd rfl (hnp a b)
  | _ => dsimp only [ProjResMut]; rw [h0, h1]

private theorem projResMut_list_split_pair {γt : LLBC.ThreadId}
    {τ₀ τ₁ : Ty} {u₀ u₁ : LLBC.Val} :
    ∀ regVals : List (RegionVar × DataVal),
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] (.pair τ₀ τ₁) (.pair u₀ u₁) p.2) ⊢
        ⌜(∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₀).isSome = Bool.true →
            ∃ dv₀, (r, dv₀) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).1.map (r, ·)) ∧
         (∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₁).isSome = Bool.true →
            ∃ dv₁, (r, dv₁) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).2.map (r, ·))⌝ ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).1.map (r, ·),
          ProjResMut γt [p.1] τ₀ u₀ p.2) ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).2.map (r, ·),
          ProjResMut γt [p.1] τ₁ u₁ p.2)
  | [] => by
    iintro _
    isplit
    · ipureintro; exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    · simp only [List.filterMap_nil]
      isplitl [] <;> (iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
  | (r, dv) :: rest => by
    have ih := projResMut_list_split_pair (γt := γt) (τ₀ := τ₀) (τ₁ := τ₁) (u₀ := u₀) (u₁ := u₁) rest
    dsimp only [List.filterMap_cons]
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    icases ih $$ Htl with ⟨⟨%hp₀, %hp₁⟩, Ht₀, Ht₁⟩
    dsimp only [splitRegGBsPair]
    cases h0 : giveBackDataTy? [r] τ₀ <;> cases h1 : giveBackDataTy? [r] τ₁
    · simp only [Option.map_none]
      isplit
      · ipureintro
        refine ⟨fun r' dv' hm hg => ?_, fun r' dv' hm hg => ?_⟩
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; simp [h0] at hg
          · exact hp₀ r' dv' ht hg
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; simp [h1] at hg
          · exact hp₁ r' dv' ht hg
      · iframe Ht₀ Ht₁
    · simp only [Option.map_none, Option.map_some]
      ihave Hhd₁ := projResMut_pair_none_some h0 h1 $$ Hhd
      isplit
      · ipureintro
        refine ⟨fun r' dv' hm hg => ?_, fun r' dv' hm hg => ?_⟩
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; simp [h0] at hg
          · exact hp₀ r' dv' ht hg
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; exact ⟨dv, List.mem_cons_self⟩
          · exact (hp₁ r' dv' ht hg).imp fun _ h => List.mem_cons_of_mem _ h
      · isplitl [Ht₀]; · iexact Ht₀
        · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₁ Ht₁
    · simp only [Option.map_none, Option.map_some]
      ihave Hhd₀ := projResMut_pair_some_none h0 h1 $$ Hhd
      isplit
      · ipureintro
        refine ⟨fun r' dv' hm hg => ?_, fun r' dv' hm hg => ?_⟩
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; exact ⟨dv, List.mem_cons_self⟩
          · exact (hp₀ r' dv' ht hg).imp fun _ h => List.mem_cons_of_mem _ h
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; simp [h1] at hg
          · exact hp₁ r' dv' ht hg
      · isplitr [Ht₁]; · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₀ Ht₀
        · iexact Ht₁
    · cases dv with
      | pair dv₀ dv₁ =>
        simp only [Option.map_some]
        icases projResMut_pair_some_some h0 h1 $$ Hhd with ⟨H₀, H₁⟩
        isplit
        · ipureintro
          refine ⟨fun r' dv' hm hg => ?_, fun r' dv' hm hg => ?_⟩
          · rcases List.mem_cons.mp hm with he | ht
            · cases he; exact ⟨dv₀, List.mem_cons_self⟩
            · exact (hp₀ r' dv' ht hg).imp fun _ h => List.mem_cons_of_mem _ h
          · rcases List.mem_cons.mp hm with he | ht
            · cases he; exact ⟨dv₁, List.mem_cons_self⟩
            · exact (hp₁ r' dv' ht hg).imp fun _ h => List.mem_cons_of_mem _ h
        · isplitl [H₀ Ht₀]
          · iapply BI.BigSepL.bigSepL_cons.mpr; iframe H₀ Ht₀
          · iapply BI.BigSepL.bigSepL_cons.mpr; iframe H₁ Ht₁
      | _ =>
        all_goals
          icases projResMut_pair_some_some_elim h0 h1 (fun _ _ h => by cases h) $$ Hhd with %hf
          cases hf

private theorem projResMut_sum_left_some {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {dv₀ : DataVal} {dt : DataTy}
    (hg : giveBackDataTy? R (.sum τ₀ τ₁) = some dt) :
    ProjResMut (GF := GF) γt R (.sum τ₀ τ₁) (.left u₀ τ₁_llbc) (.inl dv₀) ⊢
      ProjResMut γt R τ₀ u₀ dv₀ := by
  dsimp only [ProjResMut]; rw [hg]

private theorem projResMut_sum_left_elim {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {dv : DataVal} {dt : DataTy}
    (hg : giveBackDataTy? R (.sum τ₀ τ₁) = some dt)
    (hni : ∀ a, dv ≠ .inl a) :
    ProjResMut (GF := GF) γt R (.sum τ₀ τ₁) (.left u₀ τ₁_llbc) dv ⊢ ⌜False⌝ := by
  cases dv with
  | inl a => exact absurd rfl (hni a)
  | _ => dsimp only [ProjResMut]; rw [hg]

private theorem projResMut_sum_right_some {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {dv₁ : DataVal} {dt : DataTy}
    (hg : giveBackDataTy? R (.sum τ₀ τ₁) = some dt) :
    ProjResMut (GF := GF) γt R (.sum τ₀ τ₁) (.right u₁ τ₀_llbc) (.inr dv₁) ⊢
      ProjResMut γt R τ₁ u₁ dv₁ := by
  dsimp only [ProjResMut]; rw [hg]

private theorem projResMut_sum_right_elim {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {dv : DataVal} {dt : DataTy}
    (hg : giveBackDataTy? R (.sum τ₀ τ₁) = some dt)
    (hnr : ∀ a, dv ≠ .inr a) :
    ProjResMut (GF := GF) γt R (.sum τ₀ τ₁) (.right u₁ τ₀_llbc) dv ⊢ ⌜False⌝ := by
  cases dv with
  | inr a => exact absurd rfl (hnr a)
  | _ => dsimp only [ProjResMut]; rw [hg]

private theorem projResMut_list_split_left {γt : LLBC.ThreadId}
    {τ₀ τ₁ : Ty} {u₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} :
    ∀ regVals : List (RegionVar × DataVal),
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] (.sum τ₀ τ₁) (.left u₀ τ₁_llbc) p.2) ⊢
        ⌜∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₀).isSome = Bool.true →
            ∃ dv₀, (r, dv₀) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsLeft [r] τ₀ τ₁ dv).map (r, ·)⌝ ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsLeft [r] τ₀ τ₁ dv).map (r, ·),
          ProjResMut γt [p.1] τ₀ u₀ p.2)
  | [] => by
    iintro _
    isplit
    · ipureintro; exact fun _ _ h => (nomatch h)
    · simp only [List.filterMap_nil]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | (r, dv) :: rest => by
    have ih := projResMut_list_split_left (γt := γt) (τ₀ := τ₀) (τ₁ := τ₁) (u₀ := u₀) (τ₁_llbc := τ₁_llbc) rest
    dsimp only [List.filterMap_cons]
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    icases ih $$ Htl with ⟨%hp, Ht₀⟩
    dsimp only [splitRegGBsLeft]
    cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁) with
    | none =>
      have hg₀ : giveBackDataTy? [r] τ₀ = none := by
        dsimp only [giveBackDataTy?] at hg
        cases h0 : giveBackDataTy? [r] τ₀ <;> cases h1 : giveBackDataTy? [r] τ₁ <;> simp [h0, h1] at hg ⊢
      rw [hg₀]; simp only [Option.map_none]
      isplit
      · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
        · cases he; simp [hg₀] at hg'
        · exact hp r' dv' ht hg'
      · iexact Ht₀
    | some _ =>
      cases dv with
      | inl dv₀ =>
        cases h0 : giveBackDataTy? [r] τ₀ with
        | none =>
          simp only [Option.map_none]
          isplit
          · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; simp [h0] at hg'
            · exact hp r' dv' ht hg'
          · iexact Ht₀
        | some _ =>
          simp only [Option.map_some]
          ihave Hhd₀ := projResMut_sum_left_some hg $$ Hhd
          isplit
          · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; exact ⟨dv₀, List.mem_cons_self⟩
            · exact (hp r' dv' ht hg').imp fun _ h => List.mem_cons_of_mem _ h
          · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₀ Ht₀
      | _ =>
        all_goals
          icases projResMut_sum_left_elim hg (fun _ h => by cases h) $$ Hhd with %hf
          cases hf

private theorem projResMut_list_split_right {γt : LLBC.ThreadId}
    {τ₀ τ₁ : Ty} {u₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} :
    ∀ regVals : List (RegionVar × DataVal),
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] (.sum τ₀ τ₁) (.right u₁ τ₀_llbc) p.2) ⊢
        ⌜∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₁).isSome = Bool.true →
            ∃ dv₁, (r, dv₁) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsRight [r] τ₀ τ₁ dv).map (r, ·)⌝ ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsRight [r] τ₀ τ₁ dv).map (r, ·),
          ProjResMut γt [p.1] τ₁ u₁ p.2)
  | [] => by
    iintro _
    isplit
    · ipureintro; exact fun _ _ h => (nomatch h)
    · simp only [List.filterMap_nil]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | (r, dv) :: rest => by
    have ih := projResMut_list_split_right (γt := γt) (τ₀ := τ₀) (τ₁ := τ₁) (u₁ := u₁) (τ₀_llbc := τ₀_llbc) rest
    dsimp only [List.filterMap_cons]
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    icases ih $$ Htl with ⟨%hp, Ht₁⟩
    dsimp only [splitRegGBsRight]
    cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁) with
    | none =>
      have hg₁ : giveBackDataTy? [r] τ₁ = none := by
        dsimp only [giveBackDataTy?] at hg
        cases h0 : giveBackDataTy? [r] τ₀ <;> cases h1 : giveBackDataTy? [r] τ₁ <;> simp [h0, h1] at hg ⊢
      rw [hg₁]; simp only [Option.map_none]
      isplit
      · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
        · cases he; simp [hg₁] at hg'
        · exact hp r' dv' ht hg'
      · iexact Ht₁
    | some _ =>
      cases dv with
      | inr dv₁ =>
        cases h1 : giveBackDataTy? [r] τ₁ with
        | none =>
          simp only [Option.map_none]
          isplit
          · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; simp [h1] at hg'
            · exact hp r' dv' ht hg'
          · iexact Ht₁
        | some _ =>
          simp only [Option.map_some]
          ihave Hhd₁ := projResMut_sum_right_some hg $$ Hhd
          isplit
          · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; exact ⟨dv₁, List.mem_cons_self⟩
            · exact (hp r' dv' ht hg').imp fun _ h => List.mem_cons_of_mem _ h
          · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₁ Ht₁
      | _ =>
        all_goals
          icases projResMut_sum_right_elim hg (fun _ h => by cases h) $$ Hhd with %hf
          cases hf

private theorem projSymBRegVal?_eq_some_of_mem {r : RegionVar} {dv : DataVal} :
    ∀ {regVals : List (RegionVar × DataVal)},
      (regVals.map Prod.fst).Nodup → (r, dv) ∈ regVals →
      projSymBRegVal? regVals r = some dv
  | [], _, hmem => nomatch hmem
  | (r', dv') :: rest, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [projSymBRegVal?]
    simp only [List.find?]
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htl
    · simp
    · have hmem_fst : r ∈ rest.map Prod.fst := List.mem_map_of_mem htl
      have hne : (r' == r) = Bool.false := beq_false_of_ne (fun heq => hnd.1 (heq ▸ hmem_fst))
      simp only [hne]
      exact projSymBRegVal?_eq_some_of_mem hnd.2 htl

private theorem absMutBorrowOutputs_append {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs₀ hvs₁ : List DataVal},
      slots₀.length = hvs₀.length →
      absMutBorrowOutputs (GF := GF) γt L slots₀ hvs₀ ∗
        absMutBorrowOutputs γt L slots₁ hvs₁ ⊢
        absMutBorrowOutputs γt L (slots₀ ++ slots₁) (hvs₀ ++ hvs₁)
  | [], slots₁, hvs₀, hvs₁, hlen => by
    cases hvs₀ with
    | nil =>
      simp only [List.nil_append]
      iintro ⟨_, H₁⟩; iexact H₁
    | cons _ _ => cases hlen
  | _ :: _, _, [], _, hlen => by cases hlen
  | (ℓ, τ) :: rest, slots₁, hv :: hvs₀, hvs₁, hlen => by
    dsimp only [List.cons_append, absMutBorrowOutputs]
    iintro ⟨⟨Hhd, Htl⟩, H₁⟩
    isplitl [Hhd]; · iexact Hhd
    · iapply (absMutBorrowOutputs_append (Nat.succ.inj hlen)); iframe Htl H₁

private theorem projResMut_collectHelperOutTable {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {v : Val} {τ : Ty} {u_llbc : LLBC.Val} {hu : DataVal}
      {regVals : List (RegionVar × DataVal)},
      v.canMove = Bool.true →
      v.mutBorrowPayloadsPlain = Bool.true →
      EqUpToRegions v.ty τ →
      τ.flatMut = Bool.true →
      τ.noRawPtrRegions = Bool.true →
      SymTyMatchesOwn τ u_llbc hu →
      borrowMutLLBCMatch L v u_llbc →
      (regVals.map Prod.fst).Nodup →
      (∀ r ∈ τ.allRegions, (giveBackDataTy? [r] τ).isSome = Bool.true →
        ∃ dv, (r, dv) ∈ regVals) →
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] τ u_llbc p.2) ⊢
        ∃ outTable : List ((SlotKey × DataTy) × DataVal),
          ⌜collectHelperOutTable regVals v τ = some outTable ∧
           outTable.map Prod.fst = v.activeBorrowsMutData.map (fun (ℓ, dty) => (.loan ℓ, dty)) ∧
           (activeBorrowMutTys v).length = outTable.length⌝ ∗
          absMutBorrowOutputs γt L (activeBorrowMutTys v) (outTable.map Prod.snd) := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | borrowShr _ _ =>
    intro τ u_llbc hu regVals _ _ _ _ _ _ _ _ _
    iintro _
    iexists []
    isplit
    · ipureintro; refine ⟨?_, rfl, rfl⟩
      cases τ <;> simp [collectHelperOutTable]
    · simp only [activeBorrowMutTys, List.map_nil, absMutBorrowOutputs]; ipureintro; trivial
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ _ hm; simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ =>
    intro τ u_llbc hu regVals _ _ _ _ _ _ _ _ _
    iintro _
    iexists []
    isplit
    · ipureintro; refine ⟨?_, rfl, rfl⟩
      cases τ <;> simp [collectHelperOutTable]
    · simp only [activeBorrowMutTys, List.map_nil, absMutBorrowOutputs]; ipureintro; trivial
  | left w τ₁_w ih =>
    intro τ u_llbc hu regVals hm hmp heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @sum _ _ τ₀_t τ₁_t heq₀ _ =>
    cases hmatch with
    | @left _ _ u₀ τ₁_llbc _ hm₀ _ =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hflat
      simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
      let regVals₀ := regVals.filterMap fun (r, dv) => (splitRegGBsLeft [r] τ₀_t τ₁_t dv).map (r, ·)
      have hnd₀ : (regVals₀.map Prod.fst).Nodup :=
        nodup_fst_filterMap _ Prod.fst (fun (r, dv) a h => by
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨_, _, rfl⟩ := h; rfl) hnd
      iintro H
      icases projResMut_list_split_left regVals $$ H with ⟨%hp₀, H₀⟩
      have hsub₀ : ∀ r ∈ τ₀_t.allRegions, (giveBackDataTy? [r] τ₀_t).isSome = Bool.true →
          ∃ dv₀, (r, dv₀) ∈ regVals₀ := by
        intro r hr hg
        have hg_sum : (giveBackDataTy? [r] (.sum τ₀_t τ₁_t)).isSome = Bool.true := by
          cases h0 : giveBackDataTy? [r] τ₀_t <;> simp [h0] at hg
          simp [giveBackDataTy?, h0]
        obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) hg_sum
        exact hp₀ r dv hmem hg
      icases ih hm hmp heq₀ hflat.1 hnr.1 hm₀ hbm hnd₀ hsub₀ $$ H₀ with
        ⟨%out₀, ⟨%hcol₀, %hk₀, %hlen₀⟩, Hout₀⟩
      iexists out₀
      isplit
      · ipureintro; refine ⟨hcol₀, hk₀, hlen₀⟩
      · dsimp only [activeBorrowMutTys]; iexact Hout₀
    | right _ _ => simp [borrowMutLLBCMatch] at hbm
  | right w τ₀_w ih =>
    intro τ u_llbc hu regVals hm hmp heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @sum _ _ τ₀_t τ₁_t _ heq₁ =>
    cases hmatch with
    | @right _ _ u₁ τ₀_llbc _ hm₁ _ =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hflat
      simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
      let regVals₁ := regVals.filterMap fun (r, dv) => (splitRegGBsRight [r] τ₀_t τ₁_t dv).map (r, ·)
      have hnd₁ : (regVals₁.map Prod.fst).Nodup :=
        nodup_fst_filterMap _ Prod.fst (fun (r, dv) a h => by
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨_, _, rfl⟩ := h; rfl) hnd
      iintro H
      icases projResMut_list_split_right regVals $$ H with ⟨%hp₁, H₁⟩
      have hsub₁ : ∀ r ∈ τ₁_t.allRegions, (giveBackDataTy? [r] τ₁_t).isSome = Bool.true →
          ∃ dv₁, (r, dv₁) ∈ regVals₁ := by
        intro r hr hg
        have hg_sum : (giveBackDataTy? [r] (.sum τ₀_t τ₁_t)).isSome = Bool.true := by
          cases h1 : giveBackDataTy? [r] τ₁_t <;> simp [h1] at hg
          cases h0 : giveBackDataTy? [r] τ₀_t <;> simp [giveBackDataTy?, h0, h1]
        obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) hg_sum
        exact hp₁ r dv hmem hg
      icases ih hm hmp heq₁ hflat.2 hnr.2 hm₁ hbm hnd₁ hsub₁ $$ H₁ with
        ⟨%out₁, ⟨%hcol₁, %hk₁, %hlen₁⟩, Hout₁⟩
      iexists out₁
      isplit
      · ipureintro; refine ⟨hcol₁, hk₁, hlen₁⟩
      · dsimp only [activeBorrowMutTys]; iexact Hout₁
    | left _ _ => simp [borrowMutLLBCMatch] at hbm
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ u_llbc hu regVals hm hmp heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @pair _ _ τ₀_t τ₁_t heq₀ heq₁ =>
    cases hmatch with | @pair _ _ u₀ u₁ _ _ hm₀ hm₁ =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    let regVals₀ := regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀_t τ₁_t dv).1.map (r, ·)
    let regVals₁ := regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀_t τ₁_t dv).2.map (r, ·)
    have hnd₀ : (regVals₀.map Prod.fst).Nodup :=
      nodup_fst_filterMap _ Prod.fst (fun (r, dv) a h => by
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h; rfl) hnd
    have hnd₁ : (regVals₁.map Prod.fst).Nodup :=
      nodup_fst_filterMap _ Prod.fst (fun (r, dv) a h => by
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h; rfl) hnd
    iintro H
    icases projResMut_list_split_pair regVals $$ H with ⟨⟨%hp₀, %hp₁⟩, H₀, H₁⟩
    have hsub₀ : ∀ r ∈ τ₀_t.allRegions, (giveBackDataTy? [r] τ₀_t).isSome = Bool.true →
        ∃ dv₀, (r, dv₀) ∈ regVals₀ := by
      intro r hr hg
      have hg_pair : (giveBackDataTy? [r] (.pair τ₀_t τ₁_t)).isSome = Bool.true := by
        cases h0 : giveBackDataTy? [r] τ₀_t <;> simp [h0] at hg
        cases h1 : giveBackDataTy? [r] τ₁_t <;> simp [giveBackDataTy?, combinePairBackTy, h0, h1]
      obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) hg_pair
      exact hp₀ r dv hmem hg
    have hsub₁ : ∀ r ∈ τ₁_t.allRegions, (giveBackDataTy? [r] τ₁_t).isSome = Bool.true →
        ∃ dv₁, (r, dv₁) ∈ regVals₁ := by
      intro r hr hg
      have hg_pair : (giveBackDataTy? [r] (.pair τ₀_t τ₁_t)).isSome = Bool.true := by
        cases h1 : giveBackDataTy? [r] τ₁_t <;> simp [h1] at hg
        cases h0 : giveBackDataTy? [r] τ₀_t <;> simp [giveBackDataTy?, combinePairBackTy, h0, h1]
      obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) hg_pair
      exact hp₁ r dv hmem hg
    icases ih₀ hm.1 hmp.1 heq₀ hflat.1 hnr.1 hm₀ hbm.1 hnd₀ hsub₀ $$ H₀ with
      ⟨%out₀, ⟨%hcol₀, %hk₀, %hlen₀⟩, Hout₀⟩
    icases ih₁ hm.2 hmp.2 heq₁ hflat.2 hnr.2 hm₁ hbm.2 hnd₁ hsub₁ $$ H₁ with
      ⟨%out₁, ⟨%hcol₁, %hk₁, %hlen₁⟩, Hout₁⟩
    iexists (out₀ ++ out₁)
    isplit
    · ipureintro
      refine ⟨by dsimp only [collectHelperOutTable]; rw [hcol₀, hcol₁],
        by simp [Val.activeBorrowsMutData, List.map_append, hk₀, hk₁],
        by simp [activeBorrowMutTys, List.length_append, hlen₀, hlen₁]⟩
    · rw [List.map_append]
      dsimp only [activeBorrowMutTys]
      iapply (absMutBorrowOutputs_append (by simpa using hlen₀))
      iframe Hout₀ Hout₁
  | borrowMut ℓ w =>
    intro τ u_llbc hu regVals _ _ heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @refMut _ r _ τ_in heq_in =>
    cases hmatch with | @refMut _ _ ℓ_pl v_in _ _ _ _ _ _ _ =>
    have hL : L ℓ = ℓ_pl := hbm
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    simp only [Ty.noRawPtrRegions] at hnr
    have hnb_w : w.ty.hasBorrows = Bool.false :=
      (eqUpToRegions_hasBorrows heq_in).trans hflat
    have hnr_w : w.ty.noRawPtrRegions = Bool.true :=
      (eqUpToRegions_noRawPtrRegions heq_in).trans hnr
    have hw_eq : w.ty = τ_in :=
      eq_of_eqUpToRegions_of_hasBorrows_false hnb_w hnr_w heq_in
    obtain ⟨gb, hmem⟩ := hsub r (by simp [Ty.allRegions]) (by simp [giveBackDataTy?])
    have hproj_r : projSymBRegVal? regVals r = some gb :=
      projSymBRegVal?_eq_some_of_mem hnd hmem
    have hnd_pairs : regVals.Nodup := by
      clear hsub hmem hproj_r; induction regVals with
      | nil => exact .nil
      | cons p ps ihp =>
        rw [List.map_cons, List.nodup_cons] at hnd
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_map_of_mem hm), ihp hnd.2⟩
    iintro H
    icases bigSepL_extract_mem hnd_pairs hmem $$ H with ⟨Hhd, _⟩
    icases (ProjResMut.expandSymRefMut (r := r) (R := [r]) (by simp)).mp $$ Hhd with
      ⟨%v_out_llbc, %⟨_, hplain⟩, Hpt⟩
    rw [← hw_eq] at hplain
    iexists [((.loan ℓ, eraseTyData w.ty), gb)]
    isplit
    · ipureintro
      refine ⟨by simp [collectHelperOutTable, hproj_r], rfl, rfl⟩
    · simp only [activeBorrowMutTys, List.map_cons, List.map_nil,
        absMutBorrowOutputs]
      isplitl [Hpt]
      · rw [hL]; iexists v_out_llbc; iframe Hpt; ipureintro; exact hplain
      · ipureintro; trivial

private theorem val_containsBorrowShrRes_of_lookup :
    ∀ {v_r v : Val} {vh : ValHole} {ℓ : Loan},
      v_r.lookup vh = some v → v.containsBorrowShrRes ℓ = Bool.true →
      v_r.containsBorrowShrRes ℓ = Bool.true := by
  intro v_r
  induction v_r with
  | pair a b iha ihb =>
    intro v vh ℓ hl hc
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · simp [Val.containsBorrowShrRes, iha hl hc]
      · simp [Val.containsBorrowShrRes, ihb hl hc]
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    intro v vh ℓ hl hc
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact ih hl hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v vh ℓ hl hc
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem badBorrowShrResTy_le_of_lookup :
    ∀ {v_r v : Val} {vh : ValHole} {ℓ : Loan} {τ_ref : Ty},
      v_r.lookup vh = some v → v.badBorrowShrResTy ℓ τ_ref ≤ v_r.badBorrowShrResTy ℓ τ_ref := by
  intro v_r
  induction v_r with
  | pair a b iha ihb =>
    intro v vh ℓ τ_ref hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · exact Nat.le_trans (iha hl) (by simp only [Val.badBorrowShrResTy]; omega)
      · exact Nat.le_trans (ihb hl) (by simp only [Val.badBorrowShrResTy]; omega)
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    intro v vh ℓ τ_ref hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact ih hl
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v vh ℓ τ_ref hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem countBorrowMut_le_of_lookup :
    ∀ {v_r v : Val} {vh : ValHole} {ℓ : Loan},
      v_r.lookup vh = some v → v.countBorrowMut ℓ ≤ v_r.countBorrowMut ℓ := by
  intro v_r
  induction v_r with
  | pair a b iha ihb =>
    intro v vh ℓ hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · exact Nat.le_trans (iha hl) (by simp only [Val.countBorrowMut]; omega)
      · exact Nat.le_trans (ihb hl) (by simp only [Val.countBorrowMut]; omega)
  | left a _ ih | right a _ ih | loanShr _ a ih =>
    intro v vh ℓ hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact ih hl
  | borrowMut ℓ' a ih =>
    intro v vh ℓ hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact Nat.le_trans (ih hl) (by simp only [Val.countBorrowMut]; omega)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v vh ℓ hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem countBorrowMut_pos_of_mem_activeBorrowsMutData :
    ∀ {v : Val} {ℓ : Loan},
      ℓ ∈ v.activeBorrowsMutData.map Prod.fst → 0 < v.countBorrowMut ℓ := by
  intro v
  induction v with
  | pair a b iha ihb =>
    intro ℓ hm
    simp only [Val.activeBorrowsMutData, List.map_append, List.mem_append, Val.countBorrowMut] at hm ⊢
    rcases hm with h | h
    · have := iha h; omega
    · have := ihb h; omega
  | left a _ ih | right a _ ih | loanShr _ a ih =>
    intro ℓ hm; exact ih hm
  | borrowMut ℓ' _ =>
    intro ℓ hm
    simp only [Val.activeBorrowsMutData, List.map_cons, List.map_nil, List.mem_singleton] at hm
    subst hm; simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte]; omega
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro ℓ hm; simp [Val.activeBorrowsMutData] at hm

private theorem activeBorrowsMutData_nodup_of_countBorrowMut_le_one :
    ∀ {v : Val}, (∀ ℓ, v.countBorrowMut ℓ ≤ 1) → (v.activeBorrowsMutData.map Prod.fst).Nodup := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro _; exact List.nodup_nil
  | left a _ ih | right a _ ih | loanShr _ a ih =>
    intro hc; exact ih hc
  | borrowMut ℓ _ =>
    intro _; simp [Val.activeBorrowsMutData]
  | pair a b iha ihb =>
    intro hc
    simp only [Val.activeBorrowsMutData, List.map_append, List.nodup_append]
    refine ⟨iha (fun ℓ => by have := hc ℓ; simp only [Val.countBorrowMut] at this; omega),
      ihb (fun ℓ => by have := hc ℓ; simp only [Val.countBorrowMut] at this; omega),
      fun ℓ₁ ha ℓ₂ hb heq => ?_⟩
    subst heq
    have ha' := countBorrowMut_pos_of_mem_activeBorrowsMutData ha
    have hb' := countBorrowMut_pos_of_mem_activeBorrowsMutData hb
    have hle := hc ℓ₁; simp only [Val.countBorrowMut] at hle; omega

private theorem valAllSymBs_eq_nil_of_hasNoSymB :
    ∀ {v : Val}, v.hasNoSymB = Bool.true → valAllSymBs v = [] := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ => intro _; rfl
  | symB _ _ => intro h; simp [Val.hasNoSymB] at h
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    intro h; exact ih h
  | pair a b iha ihb =>
    intro h
    simp only [Val.hasNoSymB, Bool.and_eq_true] at h
    simp [valAllSymBs, iha h.1, ihb h.2]

private theorem valAllSymBs_update_symB :
    ∀ {v_r v v_r' : Val} {vh : ValHole} {σ : SymId} {τ : Ty},
      v_r.lookup vh = some v → v.hasNoSymB = Bool.true →
      v_r.update vh (.symB σ τ) = some v_r' →
      (valAllSymBs v_r').Perm (σ :: valAllSymBs v_r) := by
  intro v_r
  induction v_r with
  | pair a b iha ihb =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB hn]; rfl
    · rw [Val.lookup_prepend] at hl
      rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;>
        try (cases hl; done)
      · obtain ⟨a', ha', rfl⟩ := hu
        exact (iha hl hn ha').append_right (valAllSymBs b)
      · obtain ⟨b', hb', rfl⟩ := hu
        exact ((ihb hl hn hb').append_left (valAllSymBs a)).trans List.perm_middle
  | left a τ₁ ih =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB hn]; rfl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      simpa [valAllSymBs] using ih hl hn ha'
  | right a τ₀ ih =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB hn]; rfl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      simpa [valAllSymBs] using ih hl hn ha'
  | borrowMut ℓ₀ a ih =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB hn]; rfl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      simpa [valAllSymBs] using ih hl hn ha'
  | loanShr ℓ₀ a ih =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB hn]; rfl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      simpa [valAllSymBs] using ih hl hn ha'
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB hn]; rfl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem hasNoLoans_of_canMove : ∀ {v : Val}, v.canMove = Bool.true →
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
    (∀ ℓ, v.findSharedLoan? ℓ = none) := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    intro _; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro h; simp [Val.canMove, Val.canTakeMutBor] at h
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    intro h; exact ih h
  | pair a b iha ihb =>
    intro h
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at h
    obtain ⟨a1, a2, a3⟩ := iha h.1
    obtain ⟨b1, b2, b3⟩ := ihb h.2
    exact ⟨fun ℓ => by simp [Val.containsLoanShr, a1 ℓ, b1 ℓ],
      fun ℓ => by simp [Val.containsLoanMut, a2 ℓ, b2 ℓ],
      fun ℓ => by simp [Val.findSharedLoan?, a3 ℓ, b3 ℓ]⟩

private theorem toAbs_containsLoan_of_canMove {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (hm : v.canMove = Bool.true) (hmp : v.mutBorrowPayloadsPlain = Bool.true) :
    ∀ ℓ, v.containsLoan ℓ = Bool.true →
      (As.flatMap RegionAbs.vals).any (Val.containsLoan ℓ) = Bool.true := by
  have hno_cl : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → ∀ ℓ, w.containsLoan ℓ = Bool.false := by
    intro w hw ℓ
    induction w with
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => rfl
    | left a _ ih | right a _ ih => exact ih hw
    | pair a b iha ihb =>
      simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hw
      simp [Val.containsLoan, iha hw.1, ihb hw.2]
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
      simp [Val.hasNoLoansOrBorrows] at hw
  have hp_noloan : ∀ w : Val, w.isPlainVal = Bool.true → w.hasNoLoansOrBorrows = Bool.true := by
    intro w hw
    exact Val.hasNoLoansOrBorrows_of_isPlainOrIgnored (by cases w <;> simp_all [Val.isPlainVal, Val.isPlainOrIgnored])
  induction hto with
  | empty hno => intro ℓ hc; rw [hno_cl _ hno ℓ] at hc; cases hc
  | plain _ _ hp =>
    intro ℓ hc
    rw [hno_cl _ (hp_noloan _ hp) ℓ] at hc; cases hc
  | sumLeft _ ih | sumRight _ ih => exact ih hm hmp
  | pair _ _ _ ihl ihr =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
    intro ℓ hc
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    simp only [List.flatMap_append, List.any_append, Bool.or_eq_true]
    rcases hc with hl | hr
    · exact Or.inl (ihl hm.1 hmp.1 ℓ hl)
    · exact Or.inr (ihr hm.2 hmp.2 ℓ hr)
  | sharedBorrow _ _ ℓ' τ =>
    intro ℓ hc; simp [Val.containsLoan] at hc ⊢; exact hc
  | sharedLoan _ _ _ _ | mutLoan _ _ _ _ => simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ _ _ _ _ => intro ℓ hc; simp [Val.containsLoan] at hc
  | @mutBorrow ℓ' w _ _ _ _ _ _ _ _ _ =>
    intro ℓ hc
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with he | hw
    · simp [List.flatMap, Val.containsLoan, he]
    · have hno_w := hp_noloan _ hmp
      rw [hno_cl _ hno_w ℓ] at hw; cases hw

private theorem valHole_insideSharedValue_prepend (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideSharedValue = (δ.isShared || vh.insideSharedValue) := by
  induction vh with
  | here => simp [Hole.ValHole.prepend, ValHole.insideSharedValue]
  | step vh' δ' ih =>
    simp [Hole.ValHole.prepend, ValHole.insideSharedValue, ih, Bool.or_left_comm]

private theorem val_update_symB_props :
    ∀ {v_r v v_r' : Val} {vh : ValHole} {σ : SymId} {τ : Ty},
      vh.insideSharedValue = Bool.false →
      v_r.lookup vh = some v → v.canMove = Bool.true →
      v_r.update vh (.symB σ τ) = some v_r' →
      (∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ) ∧
      (∀ ℓ, v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ) ∧
      (∀ ℓ, v_r'.findSharedLoan? ℓ = v_r.findSharedLoan? ℓ) ∧
      (∀ ℓ, v_r.containsBorrowShrRes ℓ = Bool.true →
        v_r'.containsBorrowShrRes ℓ = Bool.true ∨ v.containsBorrowShrRes ℓ = Bool.true) ∧
      (∀ ℓ, v_r.containsLoan ℓ = Bool.true →
        v_r'.containsLoan ℓ = Bool.true ∨ v.containsLoan ℓ = Bool.true) := by
  intro v_r
  induction v_r with
  | pair a b iha ihb =>
    intro v v_r' vh σ τ hns hl hm hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      obtain ⟨h1, h2, h3⟩ := hasNoLoans_of_canMove hm
      exact ⟨fun ℓ => by rw [h1 ℓ]; rfl,
        fun ℓ => by rw [h2 ℓ]; rfl,
        fun ℓ => by rw [h3 ℓ]; rfl,
        fun ℓ hb => Or.inr hb, fun ℓ hc => Or.inr hc⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      have hns' : vh'.insideSharedValue = Bool.false := by
        rw [valHole_insideSharedValue_prepend, Bool.or_eq_false_iff] at hns
        exact hns.2
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;>
        try (cases hl; done)
      · obtain ⟨a', ha', rfl⟩ := hu
        obtain ⟨p1, p2, p3, p4, p5⟩ := iha hns' hl hm ha'
        refine ⟨fun ℓ => by simp [Val.containsLoanShr, p1 ℓ],
          fun ℓ => by simp [Val.containsLoanMut, p2 ℓ],
          fun ℓ => by simp [Val.findSharedLoan?, p3 ℓ],
          fun ℓ hb => ?_, fun ℓ hc => ?_⟩
        · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb ⊢
          rcases hb with ha | hb'
          · exact (p4 ℓ ha).imp_left Or.inl
          · exact Or.inl (Or.inr hb')
        · simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
          rcases hc with ha | hb'
          · exact (p5 ℓ ha).imp_left Or.inl
          · exact Or.inl (Or.inr hb')
      · obtain ⟨b', hb', rfl⟩ := hu
        obtain ⟨p1, p2, p3, p4, p5⟩ := ihb hns' hl hm hb'
        refine ⟨fun ℓ => by simp [Val.containsLoanShr, p1 ℓ],
          fun ℓ => by simp [Val.containsLoanMut, p2 ℓ],
          fun ℓ => by simp [Val.findSharedLoan?, p3 ℓ],
          fun ℓ hb => ?_, fun ℓ hc => ?_⟩
        · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb ⊢
          rcases hb with ha' | hb'
          · exact Or.inl (Or.inl ha')
          · exact (p4 ℓ hb').imp_left Or.inr
        · simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
          rcases hc with ha' | hb'
          · exact Or.inl (Or.inl ha')
          · exact (p5 ℓ hb').imp_left Or.inr
  | left a τ₁ ih =>
    intro v v_r' vh σ τ hns hl hm hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      obtain ⟨h1, h2, h3⟩ := hasNoLoans_of_canMove hm
      exact ⟨fun ℓ => by rw [h1 ℓ]; rfl, fun ℓ => by rw [h2 ℓ]; rfl, fun ℓ => by rw [h3 ℓ]; rfl,
        fun _ hb => Or.inr hb, fun _ hc => Or.inr hc⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      have hns' : vh'.insideSharedValue = Bool.false := by
        rw [valHole_insideSharedValue_prepend, Bool.or_eq_false_iff] at hns; exact hns.2
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      obtain ⟨p1, p2, p3, p4, p5⟩ := ih hns' hl hm ha'
      exact ⟨p1, p2, p3, p4, p5⟩
  | right a τ₀ ih =>
    intro v v_r' vh σ τ hns hl hm hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      obtain ⟨h1, h2, h3⟩ := hasNoLoans_of_canMove hm
      exact ⟨fun ℓ => by rw [h1 ℓ]; rfl, fun ℓ => by rw [h2 ℓ]; rfl, fun ℓ => by rw [h3 ℓ]; rfl,
        fun _ hb => Or.inr hb, fun _ hc => Or.inr hc⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      have hns' : vh'.insideSharedValue = Bool.false := by
        rw [valHole_insideSharedValue_prepend, Bool.or_eq_false_iff] at hns; exact hns.2
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      obtain ⟨p1, p2, p3, p4, p5⟩ := ih hns' hl hm ha'
      exact ⟨p1, p2, p3, p4, p5⟩
  | borrowMut ℓ₀ a ih =>
    intro v v_r' vh σ τ hns hl hm hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      obtain ⟨h1, h2, h3⟩ := hasNoLoans_of_canMove hm
      exact ⟨fun ℓ => by rw [h1 ℓ]; rfl, fun ℓ => by rw [h2 ℓ]; rfl, fun ℓ => by rw [h3 ℓ]; rfl,
        fun _ hb => Or.inr hb, fun _ hc => Or.inr hc⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      have hns' : vh'.insideSharedValue = Bool.false := by
        rw [valHole_insideSharedValue_prepend, Bool.or_eq_false_iff] at hns; exact hns.2
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      obtain ⟨p1, p2, p3, p4, p5⟩ := ih hns' hl hm ha'
      exact ⟨p1, p2, p3, p4, fun ℓ hc => by
        simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
        rcases hc with he | ha
        · exact Or.inl (Or.inl he)
        · exact (p5 ℓ ha).imp_left Or.inr⟩
  | loanShr ℓ₀ a =>
    intro v v_r' vh σ τ hns hl hm _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl
      simp [Val.canMove, Val.canTakeMutBor] at hm
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      rw [valHole_insideSharedValue_prepend] at hns
      simp [ValStep.isShared] at hns
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v v_r' vh σ τ _ hl hm hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      obtain ⟨h1, h2, h3⟩ := hasNoLoans_of_canMove hm
      exact ⟨fun ℓ => by rw [h1 ℓ]; rfl, fun ℓ => by rw [h2 ℓ]; rfl, fun ℓ => by rw [h3 ℓ]; rfl,
        fun _ hb => Or.inr hb, fun _ hc => Or.inr hc⟩
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem holeHasLLBCAddr_spec_proj {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {h : Hole} {id : Ident} {v_r u : Val}
    (ha : h.hasLLBCAddr = Bool.true) (hroot : h.root = .id id)
    (hvl : v_r.lookup (holeToValHole h) = some u)
    (hvar : match id with | .var _ => (idRtLoc? uMap bMap id).isSome = Bool.true | .unnamed _ => True)
    (hno : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v_r = Bool.true) :
    ∃ loc, idRtLoc? uMap bMap id = some loc := by
  have hna := Hole.insideAbs_false_of_hasLLBCAddr ha
  suffices hh : ∀ h' : Hole, h'.hasLLBCAddr = Bool.true → h'.insideAbs = Bool.false →
      h'.root = .id id → ∀ w, v_r.lookup (holeToValHole h') = some w →
      ∃ loc, idRtLoc? uMap bMap id = some loc from
    hh h ha hna hroot u hvl
  intro h' ha' hna' hr' w hlw
  induction h' generalizing w with
  | id id' =>
    dsimp only [Hole.root] at hr'; cases hr'
    cases id with
    | var x =>
      cases hl : idRtLoc? uMap bMap (.var x) with
      | none => simp [hl] at hvar
      | some loc => exact ⟨loc, rfl⟩
    | unnamed _ => simp [Hole.hasLLBCAddr] at ha'
  | abs _ _ => cases ha'
  | step h'' δ ih =>
    cases hm : v_r.lookup (holeToValHole h'') with
    | none => cases δ <;> simp [holeToValHole, Val.lookup, hm] at hlw
    | some p =>
      cases δ with
      | borrowMut =>
        cases hl : idRtLoc? uMap bMap id with
        | some loc => exact ⟨loc, rfl⟩
        | none =>
          have hno_p := valHasNoBorrowMutAndLoans_of_lookup (hno hl) hm
          simp only [holeToValHole, Val.lookup, hm] at hlw
          cases p <;> simp [valHasNoBorrowMutAndLoans] at hlw hno_p
      | _ => exact ih ha' hna' hr' p hm

private theorem holeToITreeState_ne_none_of_canMove {E : LeanDev.ITree.Effect}
    {Ω : State} {h : Hole} {v : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hmove : v.canMove = Bool.true) (hnoSymB : v.hasNoSymB = Bool.true) :
    ∃ f_h, holeToITreeState (E := E) Ω h = some f_h := by
  have hstrip : v.stripLoans = v := by
    have hno := (canMove_hasNoSymB_props hmove hnoSymB).1
    cases v <;> simp [Val.hasOuterLoan] at hno <;> rfl
  obtain ⟨f, hf⟩ := evalHoleITree_ne_none hna
  dsimp only [holeToITreeState]
  rw [hlook, Option.map_some, hstrip]
  cases v with
  | bot _ | loanMut _ _ => simp [Val.canMove, Val.canTakeMutBor] at hmove
  | sym _ _ | symB _ _ => exact ⟨_, rfl⟩
  | borrowMut _ w =>
    cases w <;> exact ⟨_, by first | rfl | exact hf⟩
  | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _
  | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact ⟨f, hf⟩

private theorem ownValLoanFrac_bor_isSome_eq_containsBorrowShrRes {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {v : Val} {fb fl : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
      v.canMove = Bool.true → v.hasNoSymB = Bool.true →
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
        ⌜∀ ℓ, (fb ℓ).isSome = v.containsBorrowShrRes ℓ⌝ := by
  intro v
  induction v with
  | lit _ =>
    intro fb fl v_llbc hv _ _
    dsimp only [OwnValLoanFrac]
    iintro %⟨_, _, rfl, _⟩; ipureintro; intro ℓ; rfl
  | rawPtr _ _ _ =>
    intro fb fl v_llbc hv _ _
    dsimp only [OwnValLoanFrac]
    iintro %⟨_, _, rfl, _⟩; ipureintro; intro ℓ; rfl
  | sym _ _ =>
    intro fb fl v_llbc hv _ _
    dsimp only [OwnValLoanFrac]
    iintro %⟨_, _, _, rfl, _⟩; ipureintro; intro ℓ; rfl
  | borrowShr ℓ' _ =>
    intro fb fl v_llbc hv _ _
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q, %a, %u, %hs, %hp, _, _⟩
    rcases hp with ⟨_, _, _, rfl, _⟩
    ipureintro; intro ℓ
    by_cases he : ℓ = ℓ'
    · subst he; simp [FracMap.single, Val.containsBorrowShrRes]
    · simp [FracMap.single, beq_false_of_ne he, Val.containsBorrowShrRes]
  | borrowMut _ w ih =>
    intro fb fl v_llbc hv hm hn
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v_in, _, Hw⟩
    ihave %ih' := ih hm hn $$ Hw
    ipureintro; exact ih'
  | left w _ ih =>
    intro fb fl v_llbc hv hm hn
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v₀, %τ₁, %hv₀, _, Hw⟩
    ihave %ih' := ih hm hn $$ Hw
    ipureintro; exact ih'
  | right w _ ih =>
    intro fb fl v_llbc hv hm hn
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v₁, %τ₀, %hv₁, _, Hw⟩
    ihave %ih' := ih hm hn $$ Hw
    ipureintro; exact ih'
  | pair v₀ v₁ ih₀ ih₁ =>
    intro fb fl v_llbc hv hm hn
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨_, _, rfl, _⟩
    ihave %ih0 := ih₀ hm.1 hn.1 $$ H₀
    ihave %ih1 := ih₁ hm.2 hn.2 $$ H₁
    ipureintro; intro ℓ
    simp only [FracMap.add, Val.containsBorrowShrRes, ← ih0 ℓ, ← ih1 ℓ]
    cases fb₀ ℓ <;> cases fb₁ ℓ <;> rfl
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ _ hm _; simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ =>
    intro _ _ _ _ _ hn; simp [Val.hasNoSymB] at hn

private theorem valMatchesLLBCShr_congr_sym {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ₀ ρ₁ : DataEnv} {S_sym₀ S_sym₁ : SymCtx} :
    ∀ {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      (∀ σ, v.containsSym σ = Bool.true → ρ₁.lookup? (.sym σ) = ρ₀.lookup? (.sym σ) ∧ S_sym₁ σ = S_sym₀ σ) →
      ValMatchesLLBCShr L S ρ₀ v u_pl hv S_sym₀ → ValMatchesLLBCShr L S ρ₁ v u_pl hv S_sym₁
  | .lit _, _, _, _, h => h
  | .rawPtr _ _ _, _, _, _, h => h
  | .bot _, _, _, _, h => h
  | .loanMut _ _, _, _, _, h => h
  | .borrowShr _ _, _, _, _, h => h
  | .borrowRes _ _, _, _, _, h => h
  | .ignored _, _, _, _, h => h
  | .sym σ τ, u_pl, hv, hcongr, h => by
    obtain ⟨hρ, hsp, hsz⟩ := h
    exact ⟨(hcongr σ (by simp [Val.containsSym])).1.trans hρ, hsp, hsz⟩
  | .symB σ τ, u_pl, hv, hcongr, ⟨shr, hρ, hS, hm, ht, hsz⟩ => by
    have hc := hcongr σ (by simp [Val.containsSym])
    exact ⟨shr, hc.1.trans hρ, hc.2.trans hS, hm, ht, hsz⟩
  | .left w _, u_pl, hv, hcongr, h => by
    obtain ⟨v₀, τ₁, hv₀, rfl, hsz, rfl, hw⟩ := h
    exact ⟨v₀, τ₁, hv₀, rfl, hsz, rfl, valMatchesLLBCShr_congr_sym hcongr hw⟩
  | .right w _, u_pl, hv, hcongr, h => by
    obtain ⟨v₀, τ₀, hv₀, rfl, hsz, rfl, hw⟩ := h
    exact ⟨v₀, τ₀, hv₀, rfl, hsz, rfl, valMatchesLLBCShr_congr_sym hcongr hw⟩
  | .borrowMut ℓ w, u_pl, hv, hcongr, h => by
    obtain ⟨v_in, rfl, hw⟩ := h
    exact ⟨v_in, rfl, valMatchesLLBCShr_congr_sym hcongr hw⟩
  | .loanShr ℓ w, u_pl, hv, hcongr, ⟨hS, hw⟩ =>
    ⟨hS, valMatchesLLBCShr_congr_sym hcongr hw⟩
  | .pair v₀ v₁, u_pl, hv, hcongr, h => by
    obtain ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, h0, h1⟩ := h
    exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl,
      valMatchesLLBCShr_congr_sym (fun s hs => hcongr s (by simp [Val.containsSym, hs])) h0,
      valMatchesLLBCShr_congr_sym (fun s hs => hcongr s (by simp [Val.containsSym, hs])) h1⟩

private theorem lookupSlotDataVal_cons_ne {k₁ k₂ : SlotKey × DataTy} {dv : DataVal}
    {rest : List ((SlotKey × DataTy) × DataVal)} (hne : k₁ ≠ k₂) :
    lookupSlotDataVal ((k₁, dv) :: rest) k₂ = lookupSlotDataVal rest k₂ := by
  dsimp only [lookupSlotDataVal, List.findSome?]
  simp [beq_false_of_ne hne]

private theorem map_lookupSlotDataVal_of_nodup :
    ∀ {t : List ((SlotKey × DataTy) × DataVal)},
      (t.map Prod.fst).Nodup → (t.map Prod.fst).map (lookupSlotDataVal t) = t.map Prod.snd
  | [], _ => rfl
  | (k, dv) :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hhd : lookupSlotDataVal ((k, dv) :: rest) k = dv := by
      simp [lookupSlotDataVal]
    have htl : (rest.map Prod.fst).map (lookupSlotDataVal ((k, dv) :: rest)) =
        (rest.map Prod.fst).map (lookupSlotDataVal rest) :=
      List.map_congr_left fun k' hk' =>
        lookupSlotDataVal_cons_ne (fun heq => hnd.1 (heq ▸ hk'))
    simp only [List.map_cons, hhd, htl, map_lookupSlotDataVal_of_nodup hnd.2]

private theorem absProjShrInputs_projLoans_regions {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ : Ty} {u_llbc : LLBC.Val} {shr : ShrList}
    (hS : S_sym σ = some (.owned u_llbc shr)) :
    ∀ rs : List RegionVar,
      absProjShrInputs (GF := GF) γt S_sym (rs.map fun r => .projLoans σ τ [r]) ⊢
        [∗list] r ∈ rs, ProjResShr γt [r] shr τ u_llbc
  | [] => .rfl
  | r :: rest => by
    simp only [List.map_cons, absProjShrInputs, projShrAtom, hS, SymReal.shrOrig, SymReal.lv]
    iintro ⟨Hhd, Htl⟩
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hhd]; · iexact Hhd
    · iapply (absProjShrInputs_projLoans_regions hS rest); iexact Htl

private theorem absProjMutInputs_projLoans_regions {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ : Ty} {u_llbc : LLBC.Val} {shr : ShrList}
    (hS : S_sym σ = some (.owned u_llbc shr)) :
    ∀ {rs : List RegionVar} {inVals : List DataVal},
      rs.Nodup →
      let inTable := ((rs.map fun r => .projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip inVals
      let regVals := rs.filterMap fun r =>
        match giveBackDataTy? [r] τ with
        | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
        | none => none
      absProjMutInputs (GF := GF) γt S_sym (rs.map fun r => .projLoans σ τ [r]) inVals ⊢
        ⌜(regVals.map Prod.fst).Nodup ∧
         (∀ r ∈ rs, (giveBackDataTy? [r] τ).isSome = Bool.true → ∃ dv, (r, dv) ∈ regVals)⌝ ∗
        ([∗list] p ∈ regVals, ProjResMut γt [p.1] τ u_llbc p.2)
  | [], [], _ => by
    simp only [List.map_nil, List.filterMap_nil]
    iintro _
    isplit; · ipureintro; exact ⟨List.nodup_nil, fun _ h => (nomatch h)⟩
    · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | [], _ :: _, _ => by
    simp only [List.map_nil, absProjMutInputs]; iintro %hf; cases hf
  | r :: rest, inVals, hnd => by
    rw [List.nodup_cons] at hnd
    have filterMap_congr : ∀ {α β : Type} {xs : List α} {f g : α → Option β},
        (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g := by
      intro α β xs f g hfg
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filterMap_cons, hfg x List.mem_cons_self,
          ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy))]
    cases hg : giveBackDataTy? [r] τ with
    | none =>
      have happ_none : ∀ (xs : List AbsProj) (vs : List DataVal),
          absProjMutInputs (GF := GF) γt S_sym (.projLoans σ τ [r] :: xs) vs =
            absProjMutInputs (GF := GF) γt S_sym xs vs := by
        intro xs vs; cases vs <;> simp [absProjMutInputs, hg]
      dsimp only
      rw [List.map_cons, happ_none]
      simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hg, Option.map_none]
      have ih := absProjMutInputs_projLoans_regions (γt := γt) (τ := τ) hS (rs := rest) (inVals := inVals) hnd.2
      iintro H
      icases ih $$ H with ⟨⟨%hnd_r, %hsub_r⟩, Hreg⟩
      isplit
      · ipureintro
        refine ⟨hnd_r, fun r' hm hg' => ?_⟩
        rcases List.mem_cons.mp hm with rfl | htl
        · simp [hg] at hg'
        · exact hsub_r r' htl hg'
      · iexact Hreg
    | some dty =>
      cases inVals with
      | nil =>
        dsimp only
        rw [List.map_cons]
        simp only [absProjMutInputs, hg]
        iintro %hf; cases hf
      | cons hv tl =>
        have happ_some : ∀ (xs : List AbsProj) (vs : List DataVal),
            absProjMutInputs (GF := GF) γt S_sym (.projLoans σ τ [r] :: xs) (hv :: vs) =
              iprop(projMutAtom γt S_sym σ τ [r] hv ∗ absProjMutInputs γt S_sym xs vs) := by
          intro xs vs; simp [absProjMutInputs, hg]
        dsimp only
        rw [List.map_cons, happ_some]
        simp only [AbsProj.projLoansSlotData?, hg, List.filterMap_cons,
          Option.map_some, List.zip_cons_cons]
        have ih := absProjMutInputs_projLoans_regions (γt := γt) (τ := τ) hS (rs := rest) (inVals := tl) hnd.2
        have hhd_val : lookupSlotDataVal (((SlotKey.symProj σ [r], dty), hv) ::
            ((rest.map fun r => AbsProj.projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip tl)
            (SlotKey.symProj σ [r], dty) = hv := by
          simp [lookupSlotDataVal]
        have hreg_congr :
            (rest.filterMap fun r' => match giveBackDataTy? [r'] τ with
              | some dty' => some (r', lookupSlotDataVal
                  (((SlotKey.symProj σ [r], dty), hv) ::
                    ((rest.map fun r => AbsProj.projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip tl)
                  (SlotKey.symProj σ [r'], dty'))
              | none => none) =
            (rest.filterMap fun r' => match giveBackDataTy? [r'] τ with
              | some dty' => some (r', lookupSlotDataVal
                  (((rest.map fun r => AbsProj.projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip tl)
                  (SlotKey.symProj σ [r'], dty'))
              | none => none) := by
          refine filterMap_congr fun r' hr' => ?_
          cases giveBackDataTy? [r'] τ with
          | none => rfl
          | some dty' =>
            have hne : (SlotKey.symProj σ [r], dty) ≠ (SlotKey.symProj σ [r'], dty') := fun heq => by
              cases heq; exact hnd.1 hr'
            dsimp only
            rw [lookupSlotDataVal_cons_ne hne]
        have hproj_hd : projMutAtom (GF := GF) γt S_sym σ τ [r] hv = ProjResMut γt [r] τ u_llbc hv := by
          simp [projMutAtom, hS]
        rw [hproj_hd]
        iintro ⟨Hhd, Htl⟩
        icases ih $$ Htl with ⟨⟨%hnd_r, %hsub_r⟩, Hreg⟩
        rw [hhd_val, hreg_congr]
        isplit
        · ipureintro
          refine ⟨?_, ?_⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => hnd.1 ?_, hnd_r⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
            obtain ⟨r', hr', hfr'⟩ := List.mem_filterMap.mp hp
            cases hgt : giveBackDataTy? [r'] τ <;> rw [hgt] at hfr' <;> cases hfr'
            exact hr'
          · intro r' hm hg'
            rcases List.mem_cons.mp hm with rfl | htl
            · exact ⟨hv, List.mem_cons_self⟩
            · exact (hsub_r r' htl hg').imp fun _ h => List.mem_cons_of_mem _ h
        · iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hhd]; · iexact Hhd
          · iexact Hreg

private theorem absProjMutOutputs_emp_of_noProjBorrows_proj {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ σ τ R, AbsProj.projBorrows σ τ R ∈ ps → False) →
      absProjMutOutputs (GF := GF) γt S_sym ps [] = iprop(emp)
  | [], _ => rfl
  | .projLoans _ _ _ :: ps, h =>
    absProjMutOutputs_emp_of_noProjBorrows_proj (ps := ps) fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)
  | .pendingProjLoans _ _ _ :: ps, h =>
    absProjMutOutputs_emp_of_noProjBorrows_proj (ps := ps) fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)
  | .pendingProjBorrows _ _ _ :: ps, h =>
    absProjMutOutputs_emp_of_noProjBorrows_proj (ps := ps) fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)
  | .keyPres _ _ _ :: ps, h =>
    absProjMutOutputs_emp_of_noProjBorrows_proj (ps := ps) fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)
  | .projBorrows σ τ R :: _, h => False.elim (h σ τ R List.mem_cons_self)

private theorem val_containsSym_of_valHole_lookup {σ : SymId} :
    ∀ {vh : ValHole} {x y : Val}, x.lookup vh = some y →
      y.containsSym σ = Bool.true → x.containsSym σ = Bool.true
  | .here, _, _, hl, hcy => by cases hl; exact hcy
  | .step vh δ, x, y, hl, hcy => by
    cases hsub : x.lookup vh with
    | none => cases δ <;> simp [Val.lookup, hsub] at hl
    | some z =>
      refine val_containsSym_of_valHole_lookup hsub ?_
      cases δ <;> cases z <;> simp_all [Val.lookup, Val.containsSym]

theorem stateRel_toSymbolicWithBorrows_sound {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {E : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω_l Ω_mid : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    {absId : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : ReorgWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hmove : v.canMove = Bool.true)
    (hmutPlain : v.mutBorrowPayloadsPlain = Bool.true)
    (hflat : τ.flatMut = Bool.true) (hhb : τ.hasBorrows = Bool.true)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hfreshSym : Ω_l.FreshSym σ) (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h (.symB σ τ) = some Ω_mid)
    (hto : ToAbs v As)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v)
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (huniq : h.UniqueAbsIn Ω_l)
    (hnoRefInRef : τ.noRefInRef = Bool.true)
    (hnoSymB : v.hasNoSymB = Bool.true)
    (haddr : h.hasLLBCAddr = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true) :
    let A_helper : RegionAbs :=
      { absId := absId
        regions := regions
        vals := As.flatMap RegionAbs.vals
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) };
    ⊢ OwnStateFrameAt (GF := GF) γt E bMap qTargets L_ext S_ext Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (synthesizeToAbsWithBorrowsITree σ τ absId v As f_v k_r regions ρ) Φ -∗
      ∃ ρ', ⌜ReorgWF (Ω_mid.pushAbs A_helper) ρ'⌝ ∗
        OwnStateFrameAt γt E bMap qTargets L_ext S_ext (Ω_mid.pushAbs A_helper) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith E Φ_panic (k_r ρ') Φ := by
  intro A_helper
  let backHelper : BackClosure Eff := fun inVals =>
    let inTable := A_helper.inSlotData.zip inVals
    let regVals := τ.distinctRegions.filterMap fun r =>
      match giveBackDataTy? [r] τ with
      | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
      | none => none
    match collectHelperOutTable regVals v τ with
    | some outTable => LeanDev.ITree.ITree.ret (A_helper.outSlotData.map (lookupSlotDataVal outTable))
    | none => LeanDev.ITree.ITree.panic
  have heq_vty : EqUpToRegions v.ty τ := eqUpToRegions_eraseRegions_left_iff.mp hty
  obtain ⟨id_r, v_r, v_r', hr_eq, hget_r, hvl_r, hup_r, heq_mid⟩ :=
    state_update_nonAbs_spec hnotInAbs hlook hupd
  have hvl_r : v_r.lookup (holeToValHole h) = some v := by
    have hl := hlook
    have hlook_root : Ω_l.lookup (Hole.ofRoot h.root) = some v_r := by
      simpa [Hole.ofRoot, hr_eq, State.lookup] using hget_r
    rw [← ofRoot_append_holeToValHole h, State.lookup_append hlook_root] at hl
    exact hl
  have hto_props := toAbs_of_canMove_hasNoSymB_props hto hmove hnoSymB hmutPlain
  have hprojs_helper : A_helper.projs = τ.distinctRegions.map (fun r => .projLoans σ τ [r]) := by
    dsimp only [A_helper]; rw [hto_props.1, List.nil_append]
  have hnoPB : ∀ σ' τ' R', AbsProj.projBorrows σ' τ' R' ∈ A_helper.projs → False := by
    intro σ' τ' R' hm
    rw [hprojs_helper, List.mem_map] at hm
    obtain ⟨_, _, hne⟩ := hm; cases hne
  have hnoKP : ∀ ℓ' σ' τ', AbsProj.keyPres ℓ' σ' τ' ∈ A_helper.projs → False := by
    intro ℓ' σ' τ' hm
    rw [hprojs_helper, List.mem_map] at hm
    obtain ⟨_, _, hne⟩ := hm; cases hne
  have hno_loans_v := hasNoLoans_of_canMove hmove
  have hnotShr_vh : (holeToValHole h).insideSharedValue = Bool.false := by
    have hnb : ∀ h' : Hole, h'.insideBorrowedValue = Bool.false →
        (holeToValHole h').insideSharedValue = Bool.false := by
      intro h' hb'
      induction h' with
      | id _ | abs _ _ => rfl
      | step h'' δ'' ih' =>
        simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hb'
        cases δ'' <;> simp [holeToValHole, ValHole.insideSharedValue, ValStep.isBorrowed,
          ValStep.isShared, ih' hb'.2] at hb' ⊢
    exact hnb h hnotInBor
  have hupd_props := val_update_symB_props hnotShr_vh hvl_r hmove hup_r
  have hto_cl := toAbs_containsLoan_of_canMove hto hmove hmutPlain
  have hperm_vr' : (valAllSymBs v_r').Perm (σ :: valAllSymBs v_r) :=
    valAllSymBs_update_symB hvl_r hnoSymB hup_r
  have hno_abs_symBs : A_helper.vals.flatMap valAllSymBs = [] := by
    have hns : ∀ w ∈ A_helper.vals, valAllSymBs w = [] := by
      intro w hw
      obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hw
      exact List.eq_nil_iff_forall_not_mem.mpr fun s hs => by
        have hmem := (toAbs_sym_props hto).1 B hB w hwB s hs
        rw [valAllSymBs_eq_nil_of_hasNoSymB hnoSymB] at hmem
        cases hmem
    suffices hsuff : ∀ xs : List Val, (∀ w ∈ xs, valAllSymBs w = []) → xs.flatMap valAllSymBs = [] from
      hsuff A_helper.vals hns
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.flatMap_cons, hxs w List.mem_cons_self, List.nil_append]
      exact ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)
  have hno_loansMutI_helper : A_helper.loansMutI = [] := by
    have hmt := hto_props.2.2.2.2.1
    have : ∀ x : Val, x.activeLoansMutI.length = (activeLoanMutTys x).length := by
      intro x; induction x <;> simp [Val.activeLoansMutI, activeLoanMutTys, *]
    apply List.eq_nil_of_length_eq_zero
    simp only [RegionAbs.loansMutI, List.length_flatMap]
    have hlen_mt : (A_helper.vals.flatMap activeLoanMutTys).length = 0 := by rw [hmt]; rfl
    rw [List.length_flatMap] at hlen_mt
    simpa [this] using hlen_mt
  have hno_loansMut_helper : A_helper.loansMutData = [] := by
    have hlen : A_helper.loansMutData.length = A_helper.loansMutI.length := by
      simp only [RegionAbs.loansMutData, RegionAbs.loansMutI, List.length_flatMap]
      congr 1; exact List.map_congr_left fun w _ => Val.activeLoansMutData_length w
    exact List.eq_nil_of_length_eq_zero (by rw [hlen, hno_loansMutI_helper]; rfl)
  have hno_abs_loansShr : ∀ ℓ, A_helper.containsLoanShr ℓ = Bool.false :=
    fun ℓ => hto_props.2.2.1 ℓ
  have hno_abs_loansMut : ∀ ℓ, A_helper.containsLoanMut ℓ = Bool.false :=
    fun ℓ => hto_props.2.2.2.1 ℓ
  have h_helper_br : ∀ ℓ, A_helper.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ :=
    fun ℓ => hto_props.2.1 ℓ
  have hnoNested_helper : ∀ z ∈ A_helper.vals, valNoNestedLoanShr z = Bool.true := by
    intro z hz
    have hno_cls : ∀ ℓ, z.containsLoanShr ℓ = Bool.false := fun ℓ => by
      have h := hno_abs_loansShr ℓ
      dsimp only [RegionAbs.containsLoanShr] at h
      cases hc : z.containsLoanShr ℓ <;> try rfl
      rw [List.any_eq_true.mpr ⟨z, hz, hc⟩] at h; cases h
    apply valNoNestedLoanShr_of_valHasNoLoanShr
    suffices hs : ∀ w : Val, (∀ ℓ, w.containsLoanShr ℓ = Bool.false) → valHasNoLoanShr w = Bool.true from
      hs z hno_cls
    intro w hw
    induction w with
    | loanShr ℓ' _ =>
      have h := hw ℓ'
      simp [Val.containsLoanShr] at h
    | left a _ ih | right a _ ih | borrowMut _ a ih =>
      exact ih fun ℓ => by simpa [Val.containsLoanShr] using hw ℓ
    | pair a b iha ihb =>
      simp only [valHasNoLoanShr, Bool.and_eq_true]
      refine ⟨iha fun ℓ => ?_, ihb fun ℓ => ?_⟩
      · have h := hw ℓ; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.1
      · have h := hw ℓ; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.2
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
    | sym _ _ | symB _ _ | ignored _ => rfl
  have hbm_nodup : (v.activeBorrowsMutData.map Prod.fst).Nodup :=
    activeBorrowsMutData_nodup_of_countBorrowMut_le_one fun ℓ =>
      Nat.le_trans (countBorrowMut_le_of_lookup hvl_r) ((hwf.wf.uniqueBorrowMut ℓ).1 id_r v_r hget_r)
  have hbor_mut_helper : regionAbsBorrowMutTys A_helper = activeBorrowMutTys v :=
    hto_props.2.2.2.2.2.1
  have hbor_data_helper : A_helper.borrowsMutData = v.activeBorrowsMutData :=
    hto_props.2.2.2.2.2.2
  have hole_append_absId? : ∀ (h₀ : Hole) (vh : ValHole), (h₀.append vh).absId? = h₀.absId? := by
    intro h₀ vh
    induction vh with
    | here => rfl
    | step vh' δ ih => simp [Hole.append, Hole.absId?, ih]
  unfold OwnStateFrameAt OwnStateWith
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
    %f_pool, %ls_pool, %hpin, ⟨⟨%hnd_abs, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res,
      %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext⟩,
      Henv, Habs, Hpool, Hsb⟩⟩ Hwp
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget_r).1 $$ Henv with ⟨Hid_r, Henv_rest⟩
  icases OwnIdEntry.lookup_acc_sym hvl_r hnotShr_vh $$ Hid_r with
    ⟨%v_llbc, %hv, %u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, %loc?,
      ⟨%hloc_eq, %hvar_r, %hρ_r, %hvl_llbc, %hhl_dv, %hfb_split, %hfl_split, %hno_loc⟩,
      Hpt, Hu, Hclose_id⟩
  have hρ_id : ρ.vars.lookup? (identKey id_r) = some hv :=
    hρ_r (by cases hvr_bot : v_r <;> try rfl
             exfalso
             rw [hvr_bot] at hvl_r
             rcases Hole.ValHole.cases_head (holeToValHole h) with he | ⟨δ, vh', hdv⟩
             · rw [he] at hvl_r; simp [Val.lookup] at hvl_r; subst hvl_r; simp [Val.canMove, Val.canTakeMutBor] at hmove
             · rw [hdv, Val.lookup_prepend] at hvl_r; cases δ <;> cases hvl_r)
  have hloc_ex : ∃ loc, idRtLoc? uMap bMap id_r = some loc :=
    holeHasLLBCAddr_spec_proj haddr hr_eq hvl_r
      (by cases id_r with
          | var _ => simpa [← hloc_eq] using hvar_r
          | unnamed _ => trivial)
      (by intro hn; exact hno_loc (hloc_eq.trans hn))
  obtain ⟨loc, hloc_some⟩ := hloc_ex
  have hloc_not_none : loc? = none → False := fun hn => by
    rw [hloc_eq, hloc_some] at hn; cases hn
  ihave %hread_hu := readHoleStateData?_of_ownValLoanFrac hnotInAbs hr_eq hlook hmove hnoSymB hρ_id hhl_dv $$ Hu
  ihave %hfb_bor := ownValLoanFrac_bor_isSome_eq_containsBorrowShrRes hmove hnoSymB $$ Hu
  have hshr_prem : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true →
      ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
        EqUpToRegions w_shr.ty τ_ref ∧
        v.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars w_shr u_pl hv_s S_sym := by
    intro ℓ hc
    have hc_vr : v_r.containsBorrowShrRes ℓ = Bool.true := val_containsBorrowShrRes_of_lookup hvl_r hc
    have hcl_shr : Ω_l.containsLoanShr ℓ := hwf.envBorrowsHaveLoan id_r v_r ℓ hget_r hc_vr
    obtain ⟨w_shr, hfind_w⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ) hcl_shr
    obtain ⟨u_pl, hv_s, hS_l, hno_pl, hmatch_w⟩ := hval ℓ w_shr hfind_w
    obtain ⟨τ_ref, hz_loan, hz_bor⟩ := hwf.wf.sharedLoansTyped ℓ
    have hfind_spec := (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)).mp hfind_w
    have hfs_lookup : ∀ {z w : Val}, z.findSharedLoan? ℓ = some w →
        ∃ vh, z.lookup vh = some (.loanShr ℓ w) := by
      intro z
      induction z with
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
      | sym _ _ | symB _ _ | ignored _ => intro w h; cases h
      | left a _ ih =>
        intro w h; obtain ⟨vh, hlk⟩ := ih h
        exact ⟨Hole.ValHole.prepend .left vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | right a _ ih =>
        intro w h; obtain ⟨vh, hlk⟩ := ih h
        exact ⟨Hole.ValHole.prepend .right vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | borrowMut _ a ih =>
        intro w h; obtain ⟨vh, hlk⟩ := ih h
        exact ⟨Hole.ValHole.prepend .borrowMut vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | pair a b iha ihb =>
        intro w h; simp only [Val.findSharedLoan?] at h
        cases ha : a.findSharedLoan? ℓ with
        | some wa =>
          rw [ha] at h; cases h
          obtain ⟨vh, hlk⟩ := iha ha
          exact ⟨Hole.ValHole.prepend .fst vh, by rw [Val.lookup_prepend]; exact hlk⟩
        | none =>
          rw [ha] at h
          obtain ⟨vh, hlk⟩ := ihb h
          exact ⟨Hole.ValHole.prepend .snd vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | loanShr ℓ' a ih =>
        intro w h; dsimp only [Val.findSharedLoan?] at h
        by_cases he : ℓ' = ℓ
        · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          exact ⟨.here, rfl⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨vh, hlk⟩ := ih h
          exact ⟨Hole.ValHole.prepend .loanShr vh, by rw [Val.lookup_prepend]; exact hlk⟩
    have hloan_hole : ∃ h_s, h_s.UniqueAbsIn Ω_l ∧ Ω_l.lookup h_s = some (.loanShr ℓ w_shr) := by
      rcases hfind_spec with ⟨id_s, z_s, hid_s, hz_s⟩ | ⟨B, hB, z_s, hz_mem, hz_s⟩
      · obtain ⟨vh_s, hlk_s⟩ := hfs_lookup hz_s
        refine ⟨(Hole.ofRoot (.id id_s)).append vh_s, ?_, ?_⟩
        · simp [Hole.UniqueAbsIn, hole_append_absId?, Hole.ofRoot, Hole.absId?]
        · rw [State.lookup_append (by simpa [Hole.ofRoot, State.lookup] using hid_s)]; exact hlk_s
      · obtain ⟨idx_B, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hz_mem
        obtain ⟨vh_s, hlk_s⟩ := hfs_lookup hz_s
        have hfindB : Ω_l.findAbs? B.absId = some B := by
          have hall := hwf.wf.allUniqueAbs
          dsimp only [State.AllUniqueAbs] at hall
          dsimp only [State.findAbs?]
          generalize Ω_l.abs = Bs at hall hB ⊢
          induction Bs with
          | nil => cases hB
          | cons C Cs ihB =>
            rw [List.map_cons, List.nodup_cons] at hall
            dsimp only [List.find?]
            rcases List.mem_cons.mp hB with rfl | htl
            · simp
            · have hne : (C.absId == B.absId) = Bool.false :=
                beq_false_of_ne (fun he => hall.1 (he ▸ List.mem_map_of_mem htl))
              rw [hne]; exact ihB hall.2 htl
        refine ⟨(Hole.abs B.absId idx_B).append vh_s, ?_, ?_⟩
        · have huniq_B := hwf.wf.allUniqueAbs.uniqueAbsAt B.absId
          simpa [Hole.UniqueAbsIn, hole_append_absId?, Hole.absId?] using huniq_B
        · rw [State.lookup_append]; · exact hlk_s
          · simp [State.lookup, hfindB, hidx_lt]
    obtain ⟨h_s, huniq_s, hlk_s⟩ := hloan_hole
    have heq_w : EqUpToRegions w_shr.ty τ_ref :=
      eqUpToRegions_of_isZeroOf_badLoanShrTy hz_loan huniq_s hlk_s
    have hclean := lookup_badLoanShrClean_zero hwf.loanShrClean hlk_s huniq_s
    simp only [Val.badLoanShrClean] at hclean
    have hcan_w : w_shr.canTakeImmBor = Bool.true :=
      Val.badInShared_eq_zero_iff_canTakeImmBor.mp (Nat.eq_zero_of_add_eq_zero_right hclean)
    have hbad_zero : v.badBorrowShrResTy ℓ τ_ref = 0 :=
      Classical.byContradiction fun hnz =>
        IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref)
          hlook huniq (Nat.pos_of_ne_zero hnz) hz_bor
    exact ⟨w_shr, τ_ref, u_pl, hv_s, hcan_w, heq_w, hbad_zero, hS_l, hno_pl, hmatch_w⟩
  icases toSymbolicWithBorrows_prep hmove hnoSymB hmutPlain hflat hnr hnoRefInRef heq_vty hshr_prem $$ Hu with
    ⟨%xs, ⟨%hm_u, %htok_u, %hsz_u, %hfb_u, %hfl_u, %hbm_u, %hxs⟩, Hbag⟩
  let ρ' := (ρ.setVar (.sym σ) hu).setBack absId backHelper
  let S_sym' := S_sym.put σ (.owned u_llbc (shrOfEntries xs))
  let fracsEnv' : Ident → FracMap := fun id' => if id' == id_r then fb_ctx else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' => if id' == id_r then fl_ctx else loanFracsEnv id'
  let fracsReq' : AbsId → FracMap := fun a => if a == absId then FracMap.empty else fracsReq a
  let fracsOut' : AbsId → FracMap := fun a => if a == absId then fb_u else fracsOut a
  have hS_sym'_σ : S_sym' σ = some (.owned u_llbc (shrOfEntries xs)) := SymCtx.put_self ..
  have hρ'_σ : ρ'.vars.lookup? (.sym σ) = some hu := by
    simp [ρ', SemEnv.setVar, SemEnv.setBack, DataEnv.lookup?_set]
  have hρ'_id_eq : ∀ id', ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') := by
    intro id'; cases id' <;> simp [ρ', SemEnv.setVar, SemEnv.setBack, DataEnv.lookup?_set]
  have hρ'_sym_ne : ∀ σ', σ' ≠ σ → ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := by
    intro σ' hne; simp [ρ', SemEnv.setVar, SemEnv.setBack, DataEnv.lookup?_set, hne]
  have hS_sym'_ne : ∀ σ', σ' ≠ σ → S_sym' σ' = S_sym σ' := fun σ' hne =>
    SymCtx.put_ne S_sym hne _
  have hnot_fresh_neq : ∀ σ', ¬ Ω_l.FreshSym σ' → σ' ≠ σ := fun σ' hnf he => hnf (he ▸ hfreshSym)
  have hρ'_back : ∀ B ∈ Ω_l.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun B hB => by
    have hne : B.absId ≠ absId := fun he => hfreshAbs ⟨B, hB, he⟩
    simp [ρ', SemEnv.setVar, SemEnv.setBack, SemEnv.getBack, hne]
  have hσ_not_sb : σ ∉ stateValSymBs Ω_l := fun hm =>
    hfreshSym (mem_stateValSymBs_imp_containsSym hm)
  have hσ_not_vr : σ ∉ valAllSymBs v_r := fun hm => by
    have hperm := stateEnvSymBs_delete hget_r
    have hm1 : σ ∈ stateEnvSymBs Ω_l.env := hperm.symm.subset (List.mem_append_left _ hm)
    exact hσ_not_sb (List.mem_append_left _ hm1)
  have hσ_not_rem : σ ∉ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) ++
      Ω_l.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) := by
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hσ_not_sb (List.mem_append_left _ ((stateEnvSymBs_delete hget_r).symm.subset (List.mem_append_right _ h1)))
    · exact hσ_not_sb (List.mem_append_right _ h2)
  ihave hsymB_id_entry : OwnValLoanFrac (GF := GF) γt L S ρ'.vars FracMap.empty FracMap.empty (.symB σ τ) u_llbc hu S_sym' $$ []
  · dsimp only [OwnValLoanFrac]
    iexists (shrOfEntries xs)
    ipureintro
    exact ⟨hρ'_σ, hS_sym'_σ, hm_u, htok_u, hsz_u, rfl, rfl⟩
  have hupd_id : ∀ {id' u'}, id' ≠ id_r → Ω_l id' = some u' →
      ∀ σ', u'.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' ∧ ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := by
    intro id' u' _ hget' σ' hc
    have hne : σ' ≠ σ := hnot_fresh_neq σ' fun hf => hf (.inl ⟨id', u', hget', hc⟩)
    exact ⟨hS_sym'_ne σ' hne, hρ'_sym_ne σ' hne⟩
  have hvr_syms : ∀ σ', v_r.containsSym σ' = Bool.true →
      ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') ∧ S_sym' σ' = S_sym σ' := by
    intro σ' hc
    have hne : σ' ≠ σ := hnot_fresh_neq σ' fun hf => hf (.inl ⟨id_r, v_r, hget_r, hc⟩)
    exact ⟨hρ'_sym_ne σ' hne, hS_sym'_ne σ' hne⟩
  icases Hclose_id $$ %L %S %ρ'.vars %S_sym' %(.symB σ τ) %u_llbc %hu %FracMap.empty %FracMap.empty %v_r'
    %⟨hup_r, fun _ _ => rfl, fun _ _ => rfl, fun s hs => (hvr_syms s hs).1, fun s hs => (hvr_syms s hs).2,
      fun hn => False.elim (hloc_not_none hn)⟩
    hsymB_id_entry with ⟨%v_llbc', %hv', ⟨%hup_llbc', %hup_dv'⟩, Hmk_id⟩
  have hv_llbc_eq : v_llbc' = v_llbc := by
    have hself := LLBC.Val.update_self_of_lookup hvl_llbc
    rw [hself] at hup_llbc'; cases hup_llbc'; rfl
  have hhv_eq : hv' = hv := by
    have hself := dataValUpdate?_self hv (holeToValHole h) hhl_dv
    rw [hself] at hup_dv'; cases hup_dv'; rfl
  subst hv_llbc_eq hhv_eq
  ihave Hid_r'' : OwnIdEntry (GF := GF) γt L S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv' id_r v_r' $$ [Hpt Hmk_id]
  · have hcongr_id :
        OwnIdEntry (GF := GF) γt L S S_sym' ρ'.vars uMap bMap
          (fun id' => if id' == id_r then FracMap.add FracMap.empty fb_ctx else fracsEnv id')
          (fun id' => if id' == id_r then FracMap.add FracMap.empty fl_ctx else loanFracsEnv id')
          id_r v_r' ⊢
        OwnIdEntry γt L S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv' id_r v_r' :=
      OwnIdEntry.congr_frac
        (by simp [fracsEnv', FracMap.empty_add])
        (by simp [loanFracsEnv', FracMap.empty_add])
    iapply hcongr_id
    ihave Hres := Hmk_id $$ Hpt
    iapply Hres
    ipureintro; intro _; exact (hρ'_id_eq id_r).trans hρ_id
  have hfl_ctx_eq : fl_ctx = loanFracsEnv id_r := by
    rw [hfl_split, hfl_u, FracMap.empty_add]
  ihave Henv_new : ([∗map] id ↦ w ∈ Ω_mid.env,
      OwnIdEntry (GF := GF) γt L S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv' id w) $$ [Hid_r'' Henv_rest]
  · rw [heq_mid]; dsimp only [LLBCSharp.State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hid_r'']; · iexact Hid_r''
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
            (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) id' = some u' →
          OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv' id' u' := by
        intro id' u' hdel
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne
          have hget' : Ω_l id' = some u' := hdel
          have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' u' :=
            OwnIdEntry.congr_env (fun _ => hρ'_id_eq id') (fun s hs => ((hupd_id (Ne.symm hne) hget' s hs).2).symm)
          have h2 : OwnIdEntry (GF := GF) γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym' ρ'.vars uMap bMap fracsEnv loanFracsEnv id' u' :=
            OwnIdEntry.congr_symCtx fun s hs => ((hupd_id (Ne.symm hne) hget' s hs).1).symm
          have h3 : OwnIdEntry (GF := GF) γt L S S_sym' ρ'.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv' id' u' :=
            OwnIdEntry.congr_frac
              (by simp [fracsEnv', Ne.symm hne])
              (by simp [loanFracsEnv', Ne.symm hne])
          exact (h1.trans h2).trans h3
      iapply (BI.BigSepM.bigSepM_mono hmono); iexact Henv_rest
  ihave Habs_old : OwnAbsList (GF := GF) γt E L S S_sym' ρ' fracsReq' fracsOut' Ω_l.abs $$ [Habs]
  · have ha1 : OwnAbsList (GF := GF) γt E L S S_sym ρ fracsReq fracsOut Ω_l.abs ⊢
        OwnAbsList γt E L S S_sym ρ' fracsReq fracsOut Ω_l.abs :=
      OwnAbsList.congr_env hρ'_back
    have ha2 : OwnAbsList (GF := GF) γt E L S S_sym ρ' fracsReq fracsOut Ω_l.abs ⊢
        OwnAbsList γt E L S S_sym' ρ' fracsReq fracsOut Ω_l.abs :=
      OwnAbsList.congr_symCtx fun B hB s hs =>
        hS_sym'_ne s (hnot_fresh_neq s fun hf => hf (.inr ⟨B, hB, (Bool.or_eq_true _ _).mpr (Or.inr hs)⟩))
    have ha3 : OwnAbsList (GF := GF) γt E L S S_sym' ρ' fracsReq fracsOut Ω_l.abs ⊢
        OwnAbsList γt E L S S_sym' ρ' fracsReq' fracsOut' Ω_l.abs :=
      OwnAbsList.congr_fracs
        (fun B hB => by
          have hne : B.absId ≠ absId := fun he => hfreshAbs ⟨B, hB, he⟩
          simp [fracsReq', hne])
        (fun B hB => by
          have hne : B.absId ≠ absId := fun he => hfreshAbs ⟨B, hB, he⟩
          simp [fracsOut', hne])
    iapply ((ha1.trans ha2).trans ha3); iexact Habs
  -- Build OwnAbsEntry for A_helper
  ihave Hhelper_abs : OwnAbsEntry (GF := GF) γt E L S S_sym' ρ' FracMap.empty fb_u A_helper $$ []
  · dsimp only [OwnAbsEntry, InterpAbs]
    isplitl []
    · iapply (TriplesAddrAgree.of_noNested hnoNested_helper)
    iexists backHelper, [], iprop(emp), iprop(emp)
    isplitl []
    · ipureintro; refine ⟨?_, fun ℓ hs => by simp [FracMap.empty] at hs⟩
      dsimp only [A_helper, ρ', SemEnv.getBack, SemEnv.setBack, SemEnv.setVar]
      simp
    isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; intro ℓ; rw [hfb_bor ℓ, h_helper_br ℓ]
    isplit
    · iintro _ %ls_in _ _ _ _ Hpsi
      ihave Hpsi' : absProjShrInputs (GF := GF) γt S_sym' (τ.distinctRegions.map fun r => .projLoans σ τ [r]) $$ [Hpsi]
      · rw [← hprojs_helper]; iexact Hpsi
      ihave Hprs := absProjShrInputs_projLoans_regions hS_sym'_σ τ.distinctRegions $$ Hpsi'
      ihave Hbag_out := projResShr_distinctRegions_to_symRawShrTokBag
        (Ty.distinctRegions_nodup τ) (fun ρ hρ => (Ty.mem_distinctRegions τ ρ).mpr hρ) hm_u htok_u $$ Hprs
      icases symRawShrTokBag_to_shrTokBag (L := L) (S := S) hxs $$ Hbag_out with ⟨%ls_out, %hls_out, Htok_out⟩
      imodintro
      iexists ls_out
      isplitl []
      · ipureintro; rw [← hfb_u] at hls_out; exact hls_out
      · isplitl [Htok_out]
        · rw [← hfb_u]; iexact Htok_out
        · iapply (absProjShrOutputs_emp_of_noProjBorrows hnoPB); ipureintro; trivial
    · iintro %loanHVs %Φ_panic %Ψ %ls_in ⟨%hlen, _, _⟩ Hwp_back Hmut Hpmut _ _ _ _ Hpsi
      have hnl : A_helper.numLoansMut = 0 := by
        simp [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, hno_loansMutI_helper]
      have hnb : A_helper.numBorrowsMut = (activeBorrowMutTys v).length := by
        have := regionAbsBorrowMutTys_length A_helper
        rw [hbor_mut_helper] at this; exact this.symm
      have hdrop : loanHVs.drop A_helper.numLoansMut = loanHVs := by rw [hnl]; simp
      have h_inSlot_eq : A_helper.inSlotData =
          (A_helper.projs.filterMap AbsProj.projLoansSlotData?) := by
        simp [RegionAbs.inSlotData, hno_loansMut_helper, RegionAbs.projLoansData]
      ihave Hpmut' : absProjMutInputs (GF := GF) γt S_sym'
          (τ.distinctRegions.map fun r => .projLoans σ τ [r]) loanHVs $$ [Hpmut]
      · rw [hprojs_helper, hdrop]; iexact Hpmut
      ihave Hpsi' : absProjShrInputs (GF := GF) γt S_sym'
          (τ.distinctRegions.map fun r => .projLoans σ τ [r]) $$ [Hpsi]
      · rw [← hprojs_helper]; iexact Hpsi
      ihave Hregs := absProjMutInputs_projLoans_regions hS_sym'_σ (rs := τ.distinctRegions)
        (inVals := loanHVs) (Ty.distinctRegions_nodup τ) $$ Hpmut'
      icases Hregs with ⟨⟨%hnd_reg, %hsub_reg⟩, Hproj_mut⟩
      have hsub_all : ∀ r ∈ τ.allRegions, (giveBackDataTy? [r] τ).isSome = Bool.true →
          ∃ dv, (r, dv) ∈ (τ.distinctRegions.filterMap fun r =>
            match giveBackDataTy? [r] τ with
            | some dty => some (r, lookupSlotDataVal ((A_helper.inSlotData.zip loanHVs)) (.symProj σ [r], dty))
            | none => none) := by
        intro r hr hg
        simpa [h_inSlot_eq, hprojs_helper] using
          hsub_reg r ((Ty.mem_distinctRegions τ r).mpr hr) hg
      have hnd_reg' : ((τ.distinctRegions.filterMap fun r =>
          match giveBackDataTy? [r] τ with
          | some dty => some (r, lookupSlotDataVal (A_helper.inSlotData.zip loanHVs) (.symProj σ [r], dty))
          | none => none).map Prod.fst).Nodup := by
        simpa [h_inSlot_eq, hprojs_helper] using hnd_reg
      ihave Hproj_mut' : ([∗list] p ∈ (τ.distinctRegions.filterMap fun r =>
          match giveBackDataTy? [r] τ with
          | some dty => some (r, lookupSlotDataVal (A_helper.inSlotData.zip loanHVs) (.symProj σ [r], dty))
          | none => none), ProjResMut (GF := GF) γt [p.1] τ u_llbc p.2) $$ [Hproj_mut]
      · rw [h_inSlot_eq, hprojs_helper]; iexact Hproj_mut
      icases projResMut_collectHelperOutTable hmove hmutPlain heq_vty hflat hnr hm_u hbm_u
        hnd_reg' hsub_all $$ Hproj_mut' with ⟨%outTable, ⟨%hcol, %hk_out, %hlen_out⟩, Hout_mut⟩
      have hout_eq : A_helper.outSlotData = outTable.map Prod.fst := by
        have hpb_nil : A_helper.projBorrowsData = [] := by
          suffices hs : ∀ ps : List AbsProj,
              (∀ σ' τ' R', AbsProj.projBorrows σ' τ' R' ∈ ps → False) →
              ps.filterMap AbsProj.projBorrowsSlotData? = [] from
            hs A_helper.projs hnoPB
          intro ps hps
          induction ps with
          | nil => rfl
          | cons p ps ih =>
            cases p with
            | projBorrows s t r => exact False.elim (hps s t r List.mem_cons_self)
            | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
              exact ih fun s t r hm => hps s t r (List.mem_cons_of_mem _ hm)
        rw [RegionAbs.outSlotData, hbor_data_helper, hpb_nil, List.append_nil, ← hk_out]
      have hout_nodup : (outTable.map Prod.fst).Nodup := by
        rw [hk_out]
        have hnd_pair : v.activeBorrowsMutData.Nodup := by
          suffices hs : ∀ xs : List (Loan × DataTy), (xs.map Prod.fst).Nodup → xs.Nodup from
            hs v.activeBorrowsMutData hbm_nodup
          intro xs
          induction xs with
          | nil => intro _; exact List.nodup_nil
          | cons x xs ih =>
            rw [List.map_cons, List.nodup_cons]
            rintro ⟨h1, h2⟩
            exact List.nodup_cons.mpr ⟨fun hm => h1 (List.mem_map_of_mem hm), ih h2⟩
        have hinj : Function.Injective (fun x : Loan × DataTy => (SlotKey.loan x.1, x.2)) := by
          intro a b h; cases a; cases b; cases h; rfl
        exact List.Pairwise.map (S := (· ≠ ·)) (fun x => (SlotKey.loan x.1, x.2))
          (fun _ _ hne heq => hne (hinj heq)) hnd_pair
      let retHVs := outTable.map Prod.snd
      have hback_eq : backHelper loanHVs = LeanDev.ITree.ITree.ret retHVs := by
        dsimp only [backHelper]
        rw [hcol]
        dsimp only
        rw [hout_eq, map_lookupSlotDataVal_of_nodup hout_nodup]
      ihave Hwp_ret : LeanDev.ITree.Iris.wpMWith (E := Eff) E Φ_panic (LeanDev.ITree.ITree.ret retHVs) Ψ $$ [Hwp_back]
      · rw [← hback_eq]; iexact Hwp_back
      have hret_fupd : LeanDev.ITree.Iris.wpMWith (E := Eff) E Φ_panic (LeanDev.ITree.ITree.ret retHVs) Ψ ⊢ |={E}=> Ψ retHVs := by
        dsimp only [LeanDev.ITree.Iris.wpMWith]; rw [LeanDev.ITree.Iris.wpWith_ret]
      ihave HΨ' := hret_fupd $$ Hwp_ret
      imod HΨ' with HΨ_ret
      ihave Hprs := absProjShrInputs_projLoans_regions hS_sym'_σ τ.distinctRegions $$ Hpsi'
      ihave Hbag_out := projResShr_distinctRegions_to_symRawShrTokBag
        (Ty.distinctRegions_nodup τ) (fun ρ hρ => (Ty.mem_distinctRegions τ ρ).mpr hρ) hm_u htok_u $$ Hprs
      icases symRawShrTokBag_to_shrTokBag (L := L) (S := S) hxs $$ Hbag_out with ⟨%ls_out, %hls_out, Htok_out⟩
      imodintro
      iexists retHVs, ls_out
      have hret_len : retHVs.length = A_helper.numOutSlots := by
        dsimp only [retHVs, RegionAbs.numOutSlots]
        rw [hout_eq, List.length_map, List.length_map]
      have hret_take : retHVs.take A_helper.numBorrowsMut = retHVs := by
        apply List.take_of_length_le
        dsimp only [retHVs]
        rw [List.length_map, ← hlen_out, hnb]; exact Nat.le_refl _
      have hret_drop : retHVs.drop A_helper.numBorrowsMut = [] := by
        apply List.drop_eq_nil_of_le
        dsimp only [retHVs]
        rw [List.length_map, ← hlen_out, hnb]; exact Nat.le_refl _
      isplitl []
      · ipureintro; refine ⟨hret_len, ?_⟩
        rw [← hfb_u] at hls_out; exact hls_out
      isplitl [HΨ_ret]; · iexact HΨ_ret
      isplitl [Hout_mut]
      · rw [hbor_mut_helper, hret_take,
          absMutBorrowOutputsWithKP_eq_of_noKeyPres (S_sym := S_sym') fun p _ =>
            absProjKeyPresFor?_eq_none_of_noKeyPres fun _ _ _ hm => False.elim (hnoKP _ _ _ hm)]
        iexact Hout_mut
      isplitl []
      · rw [hret_drop, absProjMutOutputs_emp_of_noProjBorrows_proj hnoPB]; ipureintro; trivial
      isplitl [Htok_out]
      · rw [← hfb_u]; iexact Htok_out
      · iapply (absProjShrOutputs_emp_of_noProjBorrows hnoPB); ipureintro; trivial
  -- Reconstruct OwnAbsList (Ω_l.abs ++ [A_helper])
  ihave Habs_new : OwnAbsList (GF := GF) γt E L S S_sym' ρ' fracsReq' fracsOut' (Ω_l.abs ++ [A_helper]) $$ [Habs_old Hhelper_abs]
  · dsimp only [OwnAbsList]
    iapply BI.BigSepL.bigSepL_append.mpr
    isplitl [Habs_old]; · iexact Habs_old
    · iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hhelper_abs]
      · dsimp only [A_helper, fracsReq', fracsOut']; simp only [beq_self_eq_true, ↓reduceIte]
        iexact Hhelper_abs
      · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  -- Reconstruct symRawShrBagOf
  have hperm_all : (stateValSymBs (Ω_mid.pushAbs A_helper)).Perm
      (σ :: (valAllSymBs v_r ++ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) ++
        Ω_l.abs.flatMap (fun A => A.vals.flatMap valAllSymBs)))) := by
    have hsb_push : stateValSymBs (Ω_mid.pushAbs A_helper) = stateValSymBs Ω_mid ++ A_helper.vals.flatMap valAllSymBs := by
      simp only [State.pushAbs, stateValSymBs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    rw [hsb_push, hno_abs_symBs, List.append_nil, heq_mid]
    dsimp only [State.set, stateValSymBs]
    have hp1 := (stateEnvSymBs_insert_delete (env := Ω_l.env) (id := id_r) (w := v_r')).append_right
      (Ω_l.abs.flatMap (fun A => A.vals.flatMap valAllSymBs))
    rw [List.append_assoc] at hp1
    exact hp1.trans (hperm_vr'.append_right _)
  have hperm_old : (stateValSymBs Ω_l).Perm
      (valAllSymBs v_r ++ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) ++
        Ω_l.abs.flatMap (fun A => A.vals.flatMap valAllSymBs))) := by
    dsimp only [stateValSymBs]
    rw [← List.append_assoc]
    exact (stateEnvSymBs_delete hget_r).append_right _
  icases (symRawShrBagOf_perm hperm_old |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb with ⟨Hsb_vr, Hsb_rem⟩
  ihave Hsb_vr' := (symRawShrBagOf_put_ne hσ_not_vr).mp $$ Hsb_vr
  ihave Hsb_rem' := (symRawShrBagOf_put_ne hσ_not_rem).mp $$ Hsb_rem
  ihave Hsb_new : symRawShrBagOf (GF := GF) γt S_sym' (stateValSymBs (Ω_mid.pushAbs A_helper)) $$ [Hbag Hsb_vr' Hsb_rem']
  · iapply (symRawShrBagOf_perm hperm_all).mpr
    dsimp only [symRawShrBagOf]
    rw [hS_sym'_σ]
    simp only [SymReal.shrOrig]
    isplitl [Hbag]; · iexact Hbag
    · iapply (symRawShrBagOf_append (valAllSymBs v_r) _).mpr; iframe Hsb_vr' Hsb_rem'
  -- Pure invariants of OwnStateWith on Ω_new := Ω_mid.pushAbs A_helper
  let Ω_new := Ω_mid.pushAbs A_helper
  have habs_new : Ω_new.abs = Ω_l.abs ++ [A_helper] := by
    dsimp only [Ω_new, State.pushAbs]; rw [heq_mid]; rfl
  have hget_new_eq : Ω_new id_r = some v_r' := by
    change Ω_mid id_r = some v_r'
    rw [heq_mid, State.set_apply]; simp
  have hget_new_ne : ∀ {id'}, id' ≠ id_r → Ω_new id' = Ω_l id' := fun {id'} hne => by
    change Ω_mid id' = Ω_l id'
    rw [heq_mid, State.set_apply, beq_false_of_ne hne]; rfl
  have hrel_itree : StateRelITree (E := Eff) Ω_l Ω_new
      (fun _ => LeanDev.ITree.ITree.ret ())
      (synthesizeToAbsWithBorrowsITree σ τ absId v As f_v (fun _ => LeanDev.ITree.ITree.ret ()) regions) :=
    .toSymbolicWithBorrows hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs hfreshSym hfreshAbs
      hupd hto he hsize hty huniq hnoRefInRef hnoSymB haddr hnr
  have hwf_new : ReorgWF Ω_new ρ' :=
    hwf.preserves_toSymbolicWithBorrows (_R := Unit) hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs
      hfreshSym hfreshAbs hupd hto he hsize hty huniq hnoRefInRef hnoSymB haddr hnr
      hm_u.valHasType backHelper
  have h_env_same_ls : ∀ ℓ id' w, Ω_new id' = some w → w.containsLoanShr ℓ = Bool.true →
      ∃ u, Ω_l id' = some u ∧ u.containsLoanShr ℓ = Bool.true := by
    intro ℓ id' w hg hcs
    have hg_mid : Ω_mid id' = some w := hg
    rw [heq_mid, State.set_apply] at hg_mid
    by_cases heq : id' = id_r
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg_mid
      subst hg_mid; exact ⟨v_r, hget_r, by rwa [← hupd_props.1 ℓ]⟩
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hg_mid
      exact ⟨w, hg_mid, hcs⟩
  have h_ls_iff : ∀ ℓ, Ω_new.containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := by
    intro ℓ; constructor
    · rintro (⟨id', w, hg, hcs⟩ | ⟨B, hB, hcs⟩)
      · obtain ⟨u, hgu, hcu⟩ := h_env_same_ls ℓ id' w hg hcs
        exact Or.inl ⟨id', u, hgu, hcu⟩
      · rw [habs_new] at hB
        rcases List.mem_append.mp hB with hB' | hB'
        · exact Or.inr ⟨B, hB', hcs⟩
        · rcases List.mem_singleton.mp hB' with rfl
          rw [hno_abs_loansShr ℓ] at hcs; cases hcs
    · rintro (⟨id', u, hgu, hcu⟩ | ⟨B, hB, hcu⟩)
      · by_cases he : id' = id_r
        · subst id'; rw [hget_r] at hgu; cases hgu
          exact Or.inl ⟨id_r, v_r', hget_new_eq, by rw [hupd_props.1 ℓ]; exact hcu⟩
        · exact Or.inl ⟨id', u, (hget_new_ne he).trans hgu, hcu⟩
      · exact Or.inr ⟨B, by rw [habs_new]; exact List.mem_append_left _ hB, hcu⟩
  have h_br_fwd : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → Ω_new.containsBorrowShrRes ℓ := by
    intro ℓ hbr
    rcases hbr with ⟨id', u, hgu, hcu⟩ | ⟨B, hB, hcu⟩
    · by_cases he : id' = id_r
      · subst id'; rw [hget_r] at hgu; cases hgu
        rcases hupd_props.2.2.2.1 ℓ hcu with hvr' | hv'
        · exact Or.inl ⟨id_r, v_r', hget_new_eq, hvr'⟩
        · exact Or.inr ⟨A_helper, by rw [habs_new]; exact List.mem_append_right _ List.mem_cons_self,
            (h_helper_br ℓ).trans hv'⟩
      · exact Or.inl ⟨id', u, (hget_new_ne he).trans hgu, hcu⟩
    · exact Or.inr ⟨B, by rw [habs_new]; exact List.mem_append_left _ hB, hcu⟩
  have hfold_eq : FracMap.add (foldEnvFrac Ω_new.env fracsEnv') (foldAbsFrac Ω_new.abs fracsOut') =
      FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) := by
    have he_l : foldEnvFrac Ω_l.env fracsEnv = FracMap.add (FracMap.add fb_u fb_ctx)
        (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) fracsEnv) := by
      rw [foldEnvFrac_delete fracsEnv hget_r, hfb_split]
    have he_r : foldEnvFrac Ω_new.env fracsEnv' = FracMap.add fb_ctx
        (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) fracsEnv) := by
      dsimp only [Ω_new, State.pushAbs]; rw [heq_mid]; dsimp only [State.set]
      exact foldEnvFrac_set_of_some fracsEnv fb_ctx hget_r
    have ha_r : foldAbsFrac Ω_new.abs fracsOut' = FracMap.add (foldAbsFrac Ω_l.abs fracsOut) fb_u := by
      rw [habs_new, foldAbsFrac_append, foldAbsFrac_congr (f₂ := fracsOut) fun B hB => by
          have hne : B.absId ≠ absId := fun he => hfreshAbs ⟨B, hB, he⟩
          simp [fracsOut', hne]]
      dsimp only [A_helper]; simp [fracsOut', FracMap.add_empty]
    have alc : ∀ x y z : FracMap, x.add (y.add z) = y.add (x.add z) := fun x y z => by
      rw [← FracMap.add_assoc, FracMap.add_comm x y, FracMap.add_assoc]
    rw [he_l, he_r, ha_r]
    simp only [FracMap.add_assoc]
    rw [FracMap.add_comm (foldAbsFrac Ω_l.abs fracsOut) fb_u,
      alc (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) fracsEnv) fb_u _,
      alc fb_ctx fb_u _]
  have hfold_loan_eq : foldEnvFrac Ω_new.env loanFracsEnv' = foldEnvFrac Ω_l.env loanFracsEnv := by
    dsimp only [Ω_new, State.pushAbs]; rw [heq_mid]; dsimp only [State.set]
    rw [foldEnvFrac_set_of_some loanFracsEnv fl_ctx hget_r, hfl_ctx_eq,
      ← foldEnvFrac_delete loanFracsEnv hget_r]
  have hfind_eq : ∀ ℓ, Ω_new.findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := by
    intro ℓ; apply Option.ext; intro w
    rw [State.findSharedLoanVal?_eq_some_iff (hwf_new.uniqueLoanShr ℓ),
        State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)]
    constructor
    · rintro (⟨id', z, hg, hz⟩ | ⟨B, hB, z, hz_mem, hz⟩)
      · have hg_mid : Ω_mid id' = some z := hg
        rw [heq_mid, State.set_apply] at hg_mid
        by_cases heq : id' = id_r
        · subst id'; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg_mid
          subst hg_mid; exact .inl ⟨id_r, v_r, hget_r, by rwa [← hupd_props.2.2.1 ℓ]⟩
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hg_mid
          exact .inl ⟨id', z, hg_mid, hz⟩
      · rw [habs_new] at hB
        rcases List.mem_append.mp hB with hB' | hB'
        · exact .inr ⟨B, hB', z, hz_mem, hz⟩
        · rcases List.mem_singleton.mp hB' with rfl
          exfalso
          have hcz : z.containsLoanShr ℓ = Bool.true :=
            Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hz)
          have hca : A_helper.containsLoanShr ℓ = Bool.true :=
            List.any_eq_true.mpr ⟨z, hz_mem, hcz⟩
          rw [hno_abs_loansShr ℓ] at hca; cases hca
    · rintro (⟨id', z, hg, hz⟩ | ⟨B, hB, z, hz_mem, hz⟩)
      · by_cases he : id' = id_r
        · subst id'; rw [hget_r] at hg; cases hg
          exact .inl ⟨id_r, v_r', hget_new_eq, by rw [hupd_props.2.2.1 ℓ]; exact hz⟩
        · exact .inl ⟨id', z, (hget_new_ne he).trans hg, hz⟩
      · exact .inr ⟨B, by rw [habs_new]; exact List.mem_append_left _ hB, z, hz_mem, hz⟩
  have hnd_new : (Ω_new.abs.map RegionAbs.absId).Nodup := by
    rw [habs_new, List.map_append, List.nodup_append]
    refine ⟨hnd_abs, by simp, fun a ha b hb => ?_⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    rw [hb]; exact fun he => hfreshAbs ⟨B, hB, he⟩
  have hsb_nd_new : (stateValSymBs Ω_new).Nodup := by
    rw [hperm_all.nodup_iff, List.nodup_cons]
    refine ⟨fun hm => ?_, ?_⟩
    · rcases List.mem_append.mp hm with h1 | h2
      · exact hσ_not_vr h1
      · exact hσ_not_rem h2
    · exact hperm_old.nodup_iff.mp hsb_nd
  -- Rewrite WP via wpWith_synthesizeToAbsWithBorrowsITree_of_holeOrVal
  obtain ⟨f_h, hstate_ne⟩ := holeToITreeState_ne_none_of_canMove hnotInAbs hlook hmove hnoSymB
  have h_read_match : (match holeToITreeState (E := Eff) Ω_l h with
      | some _ => readHoleStateData? Ω_l ρ.vars h = some hu
      | none => EvalValDefaultData Ω_l ρ.vars v (some hu)) := by
    rw [hstate_ne]; exact hread_hu
  irevert Hwp
  dsimp only [LeanDev.ITree.Iris.wpMWith]
  rw [wpWith_synthesizeToAbsWithBorrowsITree_of_holeOrVal _ E Φ_panic σ τ absId v As
    Φ he h_read_match regions]
  have hwp_k_eq :
      LeanDev.ITree.Iris.wpWith (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff)) E Φ_panic
        (k_r ((ρ.setVar (.sym σ) hu).setBack absId fun inVals =>
          let inTable := A_helper.inSlotData.zip inVals
          let regVals := τ.distinctRegions.filterMap fun r =>
            match giveBackDataTy? [r] τ with
            | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
            | none => none
          match collectHelperOutTable regVals v τ with
          | some outTable => .ret (A_helper.outSlotData.map (lookupSlotDataVal outTable))
          | none => LeanDev.ITree.ITree.panic))
        Φ =
      LeanDev.ITree.Iris.wpMWith (E := Eff) E Φ_panic (k_r ρ') Φ := rfl
  erw [hwp_k_eq]
  iintro Hwp
  have hpin_new : ExtSymCtxPin S_sym_ext S_sym' Ω_new := by
    intro σ_ext sr hs
    obtain ⟨⟨A, hA, τ_A, R_A, hp⟩, hnl, hnv, hss⟩ := hpin σ_ext sr hs
    have hne_ext : σ_ext ≠ σ := fun he => by
      subst he
      exact hfreshSym (.inr ⟨A, hA, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨.projBorrows σ_ext τ_A R_A, hp, by simp [AbsProj.containsSym]⟩⟩)
    refine ⟨⟨A, by rw [habs_new]; exact List.mem_append_left _ hA, τ_A, R_A, hp⟩, ?_, ?_, ?_⟩
    · intro B hB p hpB hpl heq
      rw [habs_new] at hB
      rcases List.mem_append.mp hB with hB' | hB'
      · exact hnl B hB' p hpB hpl heq
      · rcases List.mem_singleton.mp hB' with rfl
        rw [hprojs_helper, List.mem_map] at hpB
        obtain ⟨r, _, rfl⟩ := hpB
        exact hne_ext heq.symm
    · rintro (⟨id', w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · have hc_mid : Ω_mid.containsValsSym σ_ext := .inl ⟨id', w, hg, hc⟩
        rcases EnvStateITree.containsValsSym_of_update hupd hc_mid with hwc | hΩc
        · simp [Val.containsSym, beq_false_of_ne hne_ext] at hwc
        · exact hnv hΩc
      · rw [habs_new] at hB
        rcases List.mem_append.mp hB with hB' | hB'
        · exact hnv (.inr ⟨B, hB', hc⟩)
        · rcases List.mem_singleton.mp hB' with rfl
          simp only [A_helper, RegionAbs.containsValsSym, List.any_eq_true, List.mem_flatMap] at hc
          rcases hc with ⟨w, ⟨C, hC, hwC⟩, hcw⟩
          have hcv := (toAbs_sym_props hto).2.2.2.2.2 C hC w hwC σ_ext hcw
          exact hnv (.inl ⟨id_r, v_r, hget_r, val_containsSym_of_valHole_lookup hvl_r hcv⟩)
    · rw [hS_sym'_ne σ_ext hne_ext]; exact hss
  iexists ρ'
  isplitl []; · ipureintro; exact hwf_new
  isplitl [Henv_new Habs_new Hpool Hsb_new]
  · iexists L, S, S_sym', uMap, fracsEnv', loanFracsEnv', fracsReq', fracsOut', f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin_new
    isplitl []
    · ipureintro
      refine ⟨hnd_new, hsb_nd_new, ?_, ?_, hls, hcov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext⟩
      · intro s hs
        rcases List.mem_cons.mp (hperm_all.subset hs) with rfl | hrest
        · simp [hS_sym'_σ]
        · have hs_old : s ∈ stateValSymBs Ω_l := hperm_old.symm.subset hrest
          have hne : s ≠ σ := fun he => hσ_not_sb (he ▸ hs_old)
          rw [hS_sym'_ne s hne]; exact hsb_some s hs_old
      · intro B hB p hp
        rw [habs_new] at hB
        rcases List.mem_append.mp hB with hB' | hB'
        · by_cases he : p.symId = σ
          · simp [he, hS_sym'_σ]
          · rw [hS_sym'_ne p.symId he]; exact hproj_some B hB' p hp
        · rcases List.mem_singleton.mp hB' with rfl
          rw [hprojs_helper, List.mem_map] at hp
          obtain ⟨r, _, rfl⟩ := hp; simp [AbsProj.symId, hS_sym'_σ]
      · intro ℓ hc; exact hpool_res ℓ ((h_ls_iff ℓ).mp hc)
      · intro ℓ ⟨id', w, hg, hcs⟩
        obtain ⟨u, hgu, hcu⟩ := h_env_same_ls ℓ id' w hg hcs
        change FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_new.env fracsEnv') (foldAbsFrac Ω_new.abs fracsOut')) ℓ =
          foldEnvFrac Ω_new.env loanFracsEnv' ℓ
        rw [hfold_eq, hfold_loan_eq]
        exact hshr_e ℓ ⟨id', u, hgu, hcu⟩
      · intro ℓ B hB hcs
        rw [habs_new] at hB
        rcases List.mem_append.mp hB with hB' | hB'
        · have hne : B.absId ≠ absId := fun he => hfreshAbs ⟨B, hB', he⟩
          change optQpLe (fracsReq' B.absId ℓ) (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_new.env fracsEnv') (foldAbsFrac Ω_new.abs fracsOut')) ℓ)
          rw [hfold_eq]; simp only [fracsReq', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          exact hshr_a ℓ B hB' hcs
        · rcases List.mem_singleton.mp hB' with rfl
          rw [hno_abs_loansShr ℓ] at hcs; cases hcs
      · intro ℓ q hqf
        obtain ⟨hbr, hnoc, hft⟩ := hqt ℓ q hqf
        change Ω_new.containsBorrowShrRes ℓ ∧ ¬ Ω_new.containsLoanShr ℓ ∧
          FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_new.env fracsEnv') (foldAbsFrac Ω_new.abs fracsOut')) ℓ = some q
        rw [hfold_eq]
        exact ⟨h_br_fwd ℓ hbr, fun hc => hnoc ((h_ls_iff ℓ).mp hc), hft⟩
      · intro ℓ hs
        change (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_new.env fracsEnv') (foldAbsFrac Ω_new.abs fracsOut')) ℓ).isSome = Bool.true at hs
        rw [hfold_eq] at hs; exact hS ℓ hs
      · intro ℓ v_shr hf
        rw [hfind_eq ℓ] at hf
        obtain ⟨u_pl, hv_s, hS_l, hno_pl, hvm⟩ := hval ℓ v_shr hf
        refine ⟨u_pl, hv_s, hS_l, hno_pl, valMatchesLLBCShr_congr_sym (fun s hs => ?_) hvm⟩
        have hnot_f : ¬ Ω_l.FreshSym s := by
          have hspec := (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)).mp hf
          have hcs_find : ∀ {z w : Val}, z.findSharedLoan? ℓ = some w →
              w.containsSym s = Bool.true → z.containsSym s = Bool.true := by
            intro z
            induction z with
            | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
            | sym _ _ | symB _ _ | ignored _ => intro _ h; cases h
            | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
            | pair a b iha ihb =>
              intro w h hw; simp only [Val.findSharedLoan?] at h
              cases ha : a.findSharedLoan? ℓ with
              | some wa => rw [ha] at h; cases h; simp [Val.containsSym, iha ha hw]
              | none => rw [ha] at h; simp [Val.containsSym, ihb h hw]
            | loanShr ℓ' a ih =>
              intro w h hw; dsimp only [Val.findSharedLoan?] at h
              by_cases he : ℓ' = ℓ
              · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; exact hw
              · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at h; exact ih h hw
          intro hf_s
          rcases hspec with ⟨id', z, hget', hz⟩ | ⟨B, hB, z, hz_mem, hz⟩
          · exact hf_s (.inl ⟨id', z, hget', hcs_find hz hs⟩)
          · exact hf_s (.inr ⟨B, hB, (Bool.or_eq_true _ _).mpr
              (.inl (List.any_eq_true.mpr ⟨z, hz_mem, hcs_find hz hs⟩))⟩)
        have hne : s ≠ σ := hnot_fresh_neq s hnot_f
        exact ⟨hρ'_sym_ne s hne, hS_sym'_ne s hne⟩
      · refine ShrCtxLocalEvalAgree.congr_state
          (ShrCtxLocalEvalAgree.congr_env hagree fun s hs =>
            (hρ'_sym_ne s (hnot_fresh_neq s hs)).symm)
          (fun ℓ _ _ => hfind_eq ℓ) (fun ℓ _ => hfind_eq ℓ)
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnls, hnlm, heqL⟩ := hL_ext ℓ ℓ_pl hLe
        have hnls' : ¬ Ω_new.containsLoanShr ℓ := fun hc => hnls ((h_ls_iff ℓ).mp hc)
        have hnlm' : ¬ Ω_new.containsLoanMut ℓ := by
          rintro (⟨id', w, hg, hcm⟩ | ⟨B, hB, hcm⟩)
          · have hg_mid : Ω_mid id' = some w := hg
            rw [heq_mid, State.set_apply] at hg_mid
            by_cases heq : id' = id_r
            · subst id'; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg_mid
              subst hg_mid; rw [hupd_props.2.1 ℓ] at hcm
              exact hnlm (.inl ⟨id_r, v_r, hget_r, hcm⟩)
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hg_mid
              exact hnlm (.inl ⟨id', w, hg_mid, hcm⟩)
          · rw [habs_new] at hB
            rcases List.mem_append.mp hB with hB' | hB'
            · exact hnlm (.inr ⟨B, hB', hcm⟩)
            · rcases List.mem_singleton.mp hB' with rfl
              rw [hno_abs_loansMut ℓ] at hcm; cases hcm
        have hcl' : Ω_new.containsLoan ℓ := by
          rcases hcl with ⟨id', u, hgu, hcu⟩ | ⟨B, hB, hcu⟩
          · by_cases he : id' = id_r
            · subst id'; rw [hget_r] at hgu; cases hgu
              rcases hupd_props.2.2.2.2 ℓ hcu with hvr' | hv'
              · exact .inl ⟨id_r, v_r', hget_new_eq, hvr'⟩
              · exact .inr ⟨A_helper, by rw [habs_new]; exact List.mem_append_right _ List.mem_cons_self,
                  by simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true]
                     exact Or.inl (hto_cl ℓ hv')⟩
            · exact .inl ⟨id', u, (hget_new_ne he).trans hgu, hcu⟩
          · exact .inr ⟨B, by rw [habs_new]; exact List.mem_append_left _ hB, hcu⟩
        exact ⟨hcl', hnls', hnlm', heqL⟩
    · have habs_mid : Ω_mid.abs = Ω_l.abs := by rw [heq_mid]; rfl
      dsimp only [Ω_new, State.pushAbs]
      rw [habs_mid]
      iframe Henv_new Habs_new Hpool Hsb_new
  · iexact Hwp

end StateRelToSymbolicWithBorrows

end LeanDev.LLBCSharp.IrisWP




