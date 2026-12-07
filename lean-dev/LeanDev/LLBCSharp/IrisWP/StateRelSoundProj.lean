import LeanDev.LLBCSharp.IrisWP.ReorgSound

/-!
# Symbolic Projector Helpers (`StateRelSoundProj`)

Live `StateProjWF.preserves_*`, `ToAbs.symB`, and `MergeAbs` projector-cancellation helpers.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

/-! ## Section 1: `StateProjWF` Preservation Across `StateRelITree` -/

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
  refine ⟨fun B hB => hproj.inSlotNodup B (hmem_rem hB),
    fun B hB => hproj.outSlotNodup B (hmem_rem hB), ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB σ τ R hpb hm
    exact hproj.noProjBorrowsInValSymBs B (hmem_rem hB) σ τ R hpb (hsb_sub σ hm)
  · intro B hB σ τ hst τ' R hpl
    exact hproj.projLoansEqUpToRegions B (hmem_rem hB) σ τ ((hsymB_iff σ τ).mp hst) τ' R hpl
  · intro B hB σ τ hst τ' R hpl
    exact hproj.projLoansRefRegionMatch B (hmem_rem hB) σ τ ((hsymB_iff σ τ).mp hst) τ' R hpl
  · intro σ τ hst
    exact hproj.noRefInRef σ τ ((hsymB_iff σ τ).mp hst)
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
    (hsymB_iff : ∀ σ τ, (∃ v ∈ vals', valContainsSymBWithTy v σ τ = Bool.true) ↔
      (∃ v ∈ A.vals, valContainsSymBWithTy v σ τ = Bool.true)) :
    StateProjWF (Ω.updateAbsVals A.absId vals') := by
  have hmemA := List.mem_of_find?_eq_some hA
  refine hproj.of_projs_preserved (state_updateAbsVals_map_id_projs Ω A.absId vals') ?_ ?_ ?_ ?_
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
    (fun σ τ => ⟨fun ⟨u, hu, hcu⟩ => ⟨u, hperm.mem_iff.mpr hu, hcu⟩,
      fun ⟨u, hu, hcu⟩ => ⟨u, hperm.mem_iff.mp hu, hcu⟩⟩)

theorem StateProjWF.preserves_anonValue {Ω : State} {u : Unnamed} {v : Val}
    (hproj : StateProjWF Ω) (hfresh : Ω (.unnamed u) = none)
    (hclear : v.isAnonClearable = Bool.true) :
    StateProjWF (Ω.set (.unnamed u) v) := by
  refine hproj.of_projs_preserved rfl hproj.inSlotNodup hproj.outSlotNodup ?_ ?_
  · intro σ hm
    rw [mem_stateValSymBs_iff] at hm ⊢
    rcases hm with ⟨id, w, hg, hc⟩ | hA
    · simp only [State.set_apply] at hg; split at hg
      · cases hg
        rw [← mem_valAllSymBs_iff, valAllSymBs_eq_nil_of_isAnonClearable hclear] at hc
        cases hc
      · exact .inl ⟨id, w, hg, hc⟩
    · exact .inr hA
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
    (_hfresh : Ω.FreshSym σ₀) (hupd : Ω.update h (.sym σ₀ τ) = some Ω') (hty : v.ty = τ) :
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
  refine hproj.of_projs_preserved rfl hproj.inSlotNodup hproj.outSlotNodup ?_ ?_
  · intro σ hm
    rw [mem_stateValSymBs_iff] at hm ⊢
    rcases hm with ⟨id, w, hg, hc⟩ | hA
    · simp only [State.set_apply] at hg; split at hg
      · cases hg; simp [valContainsSymB] at hc
      · exact .inl ⟨id, w, hg, hc⟩
    · exact .inr hA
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
     | .childOut p c i => .childOut p c i, d)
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
      | symProj _ _ | pending _ _ | childOut _ _ _ => cases hk
    | symProj σ₁ R₁ =>
      cases k₂ with
      | symProj σ₂ R₂ => simp only [SlotKey.symProj.injEq] at hk; simp [hk]
      | loan _ | pending _ _ | childOut _ _ _ => cases hk
    | pending ℓ₁ R₁ =>
      cases k₂ with
      | pending ℓ₂ R₂ => simp only [SlotKey.pending.injEq] at hk; simp [hk]
      | loan _ | symProj _ _ | childOut _ _ _ => cases hk
    | childOut p₁ c₁ i₁ =>
      cases k₂ with
      | childOut p₂ c₂ i₂ => simp only [SlotKey.childOut.injEq] at hk; simp [hk]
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
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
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
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
  · intro B hB σ τ hst τ' R hpl
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hpl
    cases p with
    | projLoans σ₀ τ₀ R₀ =>
      simp only [AbsProj.substLoan, AbsProj.projLoans.injEq] at hpeq
      rcases hpeq with ⟨hσ, hτ, hR⟩; rw [hσ, hτ, hR] at hp
      exact hproj.projLoansEqUpToRegions A hA σ τ ((hsymB_iff σ τ).mp hst) τ' R hp
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
  · intro B hB σ τ hst τ' R hpl
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hpl
    cases p with
    | projLoans σ₀ τ₀ R₀ =>
      simp only [AbsProj.substLoan, AbsProj.projLoans.injEq] at hpeq
      rcases hpeq with ⟨hσ, hτ, hR⟩; rw [hσ, hτ, hR] at hp
      exact hproj.projLoansRefRegionMatch A hA σ τ ((hsymB_iff σ τ).mp hst) τ' R hp
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
  · intro σ τ hst; exact hproj.noRefInRef σ τ ((hsymB_iff σ τ).mp hst)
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

private theorem toAbs_no_projLoans {v : Val} {As : List RegionAbs}
    (h : ToAbs v As) :
    ∀ A ∈ As, ∀ p ∈ A.projs, ¬ p.isProjLoans := by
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
    simp [AbsProj.isProjLoans]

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
  have hno_pl := toAbs_no_projLoans hto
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
  have hsum_le_abs : ∀ {α : Type} (f : α → Nat) {x : α} {xs : List α}, x ∈ xs → f x ≤ (xs.map f).sum := by
    intro α f x xs hx; induction xs with
    | nil => cases hx
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := ih hx'; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              simp only [List.filterMap_cons, AbsProj.projLoansSlotData?]
              exact ih (fun q hq => hps q (.tail _ hq))
        exact haux A.projs (fun p hp => hno_pl A hAn p hp)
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
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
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
    · exact hproj.projLoansEqUpToRegions A hA₀ σ τ (hsymB_sub σ τ hst) τ' R hpl
    · exact False.elim (hno_pl A hAn (.projLoans σ τ' R) hpl rfl)
  · intro A hA σ τ hst τ' R hpl
    rcases List.mem_append.mp hA with hA₀ | hAn
    · exact hproj.projLoansRefRegionMatch A hA₀ σ τ (hsymB_sub σ τ hst) τ' R hpl
    · exact False.elim (hno_pl A hAn (.projLoans σ τ' R) hpl rfl)
  · intro σ τ hst; exact hproj.noRefInRef σ τ (hsymB_sub σ τ hst)
  · intro σ
    have heq_as : (As.flatMap fun A => (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro A hA
      rw [List.flatMap_eq_nil_iff]
      intro p hp
      rw [List.mem_filter] at hp
      exact False.elim (hno_pl A hA p hp.1 (by simpa using (Bool.and_eq_true _ _ |>.mp hp.2).1))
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
  have hsymB_sub : ∀ σ τ, stateContainsSymBWithTy Ω' σ τ → stateContainsSymBWithTy Ω σ τ := by
    intro σ τ hc
    rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
    · exact .inl ⟨id, w, hg, hcw⟩
    · simp only [Ω', State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact .inr ⟨B, (hmem_old_of_mem hB).1, w, hw, hcw⟩
      · rcases hvals_mem w hw with hw₀ | hw₁
        · exact .inr ⟨A₀, hm₀, w, hw₀, hcw⟩
        · exact .inr ⟨A₁, hm₁, w, hw₁, hcw⟩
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
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hpl₀
      cases p with
      | projLoans σ τ R =>
        simp only [AbsProj.projLoansSlotData?] at hp
        cases hgb : giveBackDataTy? R τ with
        | none => rw [hgb] at hp; cases hp
        | some _ => rw [hgb] at hp; cases hp; cases heq'
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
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
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hfp₁
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hfp₀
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
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
    · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hpb₀
      cases p with
      | projBorrows σ τ R =>
        simp only [AbsProj.projBorrowsSlotData?] at hp
        cases hgb : giveBackDataTy? R τ with
        | none => rw [hgb] at hp; cases hp
        | some _ => rw [hgb] at hp; cases hp; cases heq'
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
    · exact hdisjProjBorrows x hpb₀ x hpb₁ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · exact hproj.projLoansEqUpToRegions B (hmem_old_of_mem hB).1 σ τ (hsymB_sub σ τ hst) τ' R hpl
    · rcases hprojs_mem _ hpl with hp₀ | hp₁
      · exact hproj.projLoansEqUpToRegions A₀ hm₀ σ τ (hsymB_sub σ τ hst) τ' R hp₀
      · exact hproj.projLoansEqUpToRegions A₁ hm₁ σ τ (hsymB_sub σ τ hst) τ' R hp₁
  · intro B hB σ τ hst τ' R hpl
    simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hproj.projLoansRefRegionMatch B (hmem_old_of_mem hB).1 σ τ (hsymB_sub σ τ hst) τ' R hpl
    · rcases hprojs_mem _ hpl with hp₀ | hp₁
      · exact hproj.projLoansRefRegionMatch A₀ hm₀ σ τ (hsymB_sub σ τ hst) τ' R hp₀
      · exact hproj.projLoansRefRegionMatch A₁ hm₁ σ τ (hsymB_sub σ τ hst) τ' R hp₁
  · intro σ τ hst; exact hproj.noRefInRef σ τ (hsymB_sub σ τ hst)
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
  have hno_pl := toAbs_no_projLoans hto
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
    rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
    · rcases hmid_env id w hg with ⟨rfl, rfl⟩ | ⟨_, hg₀⟩
      · exact .inl ⟨id, v_r, hget_r, hvr'_symB_ne σ' hne τ' hcw⟩
      · exact .inl ⟨id, w, hg₀, hcw⟩
    · simp only [Ω', State.pushAbs, hmid_abs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact .inr ⟨B, hB₀, w, hw, hcw⟩
      · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hw
        exact stateContainsSymBWithTy_of_lookup hlook (hsym_p.2.2.1 B hB w hwB σ' τ' hcw)
  have hsbType_self : ∀ τ', StateSymBType Ω' σ τ' → τ' = τ := by
    intro τ' hc
    rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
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
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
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
      · obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hpl_a; exact False.elim (hno_pl C hC (.projLoans σ' τ' R) hpC rfl)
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
      · obtain ⟨C, hC, hpC⟩ := List.mem_flatMap.mp hpl_a; exact False.elim (hno_pl C hC (.projLoans σ' τ' R) hpC rfl)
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
     | .childOut p c i => .childOut p c i, d)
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
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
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
    rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
    · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
      obtain ⟨v, hv, rfl⟩ := hg
      obtain ⟨s₀, rfl, hs₀⟩ := hval_symB_ty v s τ hcw
      have hne : s₀ ≠ σ_new := fun he => by
        subst he; exact hfresh (.inl ⟨id, v, hv, hval_sym_of_sbTy hs₀⟩)
      have hinv : invS (subS s₀) = s₀ := by
        by_cases hso : s₀ = σ_old <;> simp [invS, subS, hso, hne]
      rw [hinv]
      exact .inl ⟨id, v, hv, hs₀⟩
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
      exact .inr ⟨A, hA, v, hv, hs₀⟩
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      | symProj _ _ | pending _ _ | childOut _ _ _ => cases hk
    | pending ℓ₁ R₁ =>
      cases k₂ with
      | pending ℓ₂ R₂ => cases hk; rfl
      | loan _ | symProj _ _ | childOut _ _ _ => cases hk
    | childOut p₁ c₁ i₁ =>
      cases k₂ with
      | childOut p₂ c₂ i₂ => cases hk; rfl
      | loan _ | symProj _ _ | pending _ _ => cases hk
    | symProj s₁ R₁ =>
      cases k₂ with
      | loan _ | pending _ _ | childOut _ _ _ => cases hk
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
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hfp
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
            | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hfp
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
      | symProj _ _ | pending _ _ | childOut _ _ _ => cases hk
    | pending ℓ₁ R₁ =>
      cases k₂ with
      | pending ℓ₂ R₂ => cases hk; rfl
      | loan _ | symProj _ _ | childOut _ _ _ => cases hk
    | childOut p₁ c₁ i₁ =>
      cases k₂ with
      | childOut p₂ c₂ i₂ => cases hk; rfl
      | loan _ | symProj _ _ | pending _ _ => cases hk
    | symProj s₁ R₁ =>
      cases k₂ with
      | loan _ | pending _ _ | childOut _ _ _ => cases hk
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
            | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hfp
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
            | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hfp
        cases hinj s₁ s₂ hne1 hne2 hs; rfl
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
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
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
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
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
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hpeq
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
        | projLoans s₀ _ _ | projBorrows s₀ _ _ =>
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
              | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
            have hp_r : (AbsProj.substSymB σ_new σ_old p).regions = p.regions := by
              cases p <;> rfl
            rw [hp_f]
            cases p.isProjLoans && (p.symId == invS s)
            · simp [ih (fun q hq => hps q (.tail _ hq))]
            · simp [List.flatMap_cons, hp_r, ih (fun q hq => hps q (.tail _ hq))]
        exact haux A.projs (hmem_sym_abs hA)
      rw [heq]; exact hproj.projLoanRegionsNodup (invS s)

end StateRelProjWFPreservation

/-! ## Section 2: `ToAbs.symB` Soundness Helpers -/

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
        entry.adtProj idx γt (entry.projKeyOf mv ownAux) (LLBC.adtForgetBackVal s_llbc idx mv))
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

private theorem projResShrCore_false_split_cons {γt : LLBC.ThreadId}
    {r : RegionVar} {rs : List RegionVar} (hnin : r ∉ rs) :
    ∀ (shr : ShrList) (τ : Ty) (v_llbc : LLBC.Val),
      ProjResShrCore (GF := GF) Bool.false γt (r :: rs) shr τ v_llbc ⊢
        ProjResShrCore Bool.false γt [r] shr τ v_llbc ∗
        ProjResShrCore Bool.false γt rs shr τ v_llbc
  | _, .bool, _ => by
      rw [ProjResShrCore_bool, ProjResShrCore_bool, ProjResShrCore_bool]
      exact BI.sep_emp.mpr
  | _, .int, _ => by
      rw [ProjResShrCore_int, ProjResShrCore_int, ProjResShrCore_int]
      exact BI.sep_emp.mpr
  | _, .unit, _ => by
      rw [ProjResShrCore_unit, ProjResShrCore_unit, ProjResShrCore_unit]
      exact BI.sep_emp.mpr
  | _, .rawPtr _, _ => by
      rw [ProjResShrCore_rawPtr, ProjResShrCore_rawPtr, ProjResShrCore_rawPtr]
      exact BI.sep_emp.mpr
  | _, .unsafeCell _, _ => by
      rw [ProjResShrCore_unsafeCell, ProjResShrCore_unsafeCell, ProjResShrCore_unsafeCell]
      exact BI.sep_emp.mpr
  | _, .adt _, _ => by
      simp only [ProjResShrCore_adt, Bool.not_false, Bool.true_or, ↓reduceIte]
      exact BI.sep_emp.mpr
  | shr, .pair τ₀ τ₁, v => by
      cases v with
      | pair v₀ v₁ =>
          rw [ProjResShrCore_pair, ProjResShrCore_pair, ProjResShrCore_pair]
          cases hsp : splitShrFor τ₀ v₀ shr with
          | none => exact BI.false_elim
          | some pair =>
              rcases pair with ⟨shr₀, shr₁⟩
              dsimp only
              iintro ⟨H₀, H₁⟩
              icases projResShrCore_false_split_cons hnin shr₀ τ₀ v₀ $$ H₀ with ⟨H₀r, H₀s⟩
              icases projResShrCore_false_split_cons hnin shr₁ τ₁ v₁ $$ H₁ with ⟨H₁r, H₁s⟩
              isplitl [H₀r H₁r]
              · iframe H₀r H₁r
              · iframe H₀s H₁s
      | _ => all_goals (try (rw [ProjResShrCore]; exact BI.false_elim); all_goals (intro _ _ h; cases h))
  | shr, .sum τ₀ τ₁, v => by
      cases v with
      | left v₀ t =>
          rw [ProjResShrCore_sum_left, ProjResShrCore_sum_left, ProjResShrCore_sum_left]
          exact projResShrCore_false_split_cons hnin shr τ₀ v₀
      | right v₁ t =>
          rw [ProjResShrCore_sum_right, ProjResShrCore_sum_right, ProjResShrCore_sum_right]
          exact projResShrCore_false_split_cons hnin shr τ₁ v₁
      | _ => all_goals (try (rw [ProjResShrCore]; exact BI.false_elim); all_goals (intro _ _ h; cases h))
  | shr, .refMut _ τ_in, v => by
      rw [ProjResShrCore_refMut, ProjResShrCore_refMut, ProjResShrCore_refMut]
      cases hhs : τ_in.hasRef
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact BI.sep_emp.mpr
      · simp only [↓reduceIte]
        cases v with
        | borrowMut _ v_in => exact projResShrCore_false_split_cons hnin shr τ_in v_in
        | _ => exact BI.false_elim
  | shr, .ref ρ τ', v => by
      rw [ProjResShrCore_ref, ProjResShrCore_ref, ProjResShrCore_ref]
      have hne_rs : r = ρ → rs.contains ρ = Bool.false := fun heq => by
        subst heq; exact Bool.eq_false_iff.mpr fun hc => hnin (List.contains_iff_mem.mp hc)
      cases hhs : τ'.hasRef
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hrr : r = ρ
        · subst hrr
          rw [show ((r :: rs).contains r) = Bool.true from by simp,
              show ([r].contains r) = Bool.true from by simp, hne_rs rfl]
          simp only [↓reduceIte, Bool.false_eq_true]
          iintro H
          isplitl [H]; · iexact H
          · ipureintro; trivial
        · rw [show ([r].contains ρ) = Bool.false from by simp [Ne.symm hrr],
              show ((r :: rs).contains ρ) = rs.contains ρ from by simp [Ne.symm hrr]]
          simp only [Bool.false_eq_true, ↓reduceIte]
          iintro H
          isplitl []; · ipureintro; trivial
          · iexact H
      · simp only [↓reduceIte]
        cases shr with
        | nil => exact BI.false_elim
        | cons x shr_rest =>
            rcases x with ⟨ℓ_pl, q, u_pl⟩
            cases v with
            | borrowShr ℓ_pl' =>
                dsimp only
                by_cases hrr : r = ρ
                · subst hrr
                  rw [show ((r :: rs).contains r) = Bool.true from by simp,
                      show ([r].contains r) = Bool.true from by simp, hne_rs rfl]
                  simp only [↓reduceIte, Bool.false_eq_true]
                  iintro ⟨Hhead, Htail⟩
                  icases projResShrCore_false_split_cons hnin shr_rest τ' u_pl $$ Htail with ⟨Htr, Hts⟩
                  isplitl [Hhead Htr]
                  · iframe Hhead Htr
                  · isplitl []; · ipureintro; trivial
                    · iexact Hts
                · rw [show ([r].contains ρ) = Bool.false from by simp [Ne.symm hrr],
                      show ((r :: rs).contains ρ) = rs.contains ρ from by simp [Ne.symm hrr]]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  iintro ⟨Hhead, Htail⟩
                  icases projResShrCore_false_split_cons hnin shr_rest τ' u_pl $$ Htail with ⟨Htr, Hts⟩
                  isplitl [Htr]
                  · isplitl []; · ipureintro; trivial
                    · iexact Htr
                  · isplitl [Hhead]; · iexact Hhead
                    · iexact Hts
            | _ => exact BI.false_elim
termination_by shr τ _ => (shr.length, sizeOf τ)
decreasing_by
  all_goals simp_wf
  · have hsp' := splitShrListFor_eq_some_append _ hsp
    have hle₀ : shr₀.length ≤ shr.length := by rw [← hsp'.1]; simp
    rcases Nat.lt_or_eq_of_le hle₀ with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · have hsp' := splitShrListFor_eq_some_append _ hsp
    rcases Nat.lt_or_eq_of_le hsp'.2 with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.right _ (by simp [sizeOf]; omega)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

private theorem projResShrCore_false_split_list {γt : LLBC.ThreadId}
    {rs : List RegionVar} (hrs : rs.Nodup)
    (shr : ShrList) (τ : Ty) (v_llbc : LLBC.Val) :
    ProjResShrCore (GF := GF) Bool.false γt rs shr τ v_llbc ⊢
      [∗list] r ∈ rs, ProjResShrCore Bool.false γt [r] shr τ v_llbc := by
  induction rs with
  | nil => iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | cons r rs ih =>
    rw [List.nodup_cons] at hrs
    iintro H
    icases projResShrCore_false_split_cons hrs.1 shr τ v_llbc $$ H with ⟨Hr, Hrs⟩
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hr]; · iexact Hr
    · iapply ih hrs.2 $$ Hrs

private theorem symRawShrTokBag_to_projResShrCore_false_list {γt : LLBC.ThreadId}
    {rs : List RegionVar} (hrs : rs.Nodup)
    {shr : ShrList} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal}
    (hm : SymTyMatchesShr τ v_llbc hv) (htok : SymShrTokMatch shr (symShrLeaves τ v_llbc hv)) :
    symRawShrTokBag (GF := GF) γt shr ⊢
      [∗list] r ∈ rs, ProjResShrCore Bool.false γt [r] shr τ v_llbc := by
  iintro Hraw
  icases (symRawShrTokBag_to_projResShr_partition_of_shr (allowAdt := Bool.false) (R₀ := rs) (R₁ := [])
    hm htok (fun _ _ => rfl) (fun h => by cases h) (fun h => by cases h)) $$ Hraw with ⟨Hrs, _⟩
  iapply projResShrCore_false_split_list hrs shr τ v_llbc $$ Hrs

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
    (mv : LLBC.ModelVal) (hnb : s.typeArgs.hasBorrows = Bool.false) :
    (symAdtBackVal? [r] s (.adt s.name mv) = none ∧ adtMutBackIdxs [r] s = []) ∨
    (∃ gb, symAdtBackVal? [r] s (.adt s.name mv) = some gb ∧
      (adtMutBackIdxs [r] s).isEmpty = Bool.false ∧
      peelAdtGB (adtMutBackIdxs [r] s) gb =
        some ((adtMutBackIdxs [r] s).map fun idx => (idx, LLBC.adtForgetBackVal s idx mv))) := by
  cases s with | mk name args szm1 model flags rs bms =>
  have hargs : giveBackDataTyList? [r] args = none :=
    (giveBackDataTyList?_none_of_noBorrows [r]).1 args hnb
  dsimp only [symAdtBackVal?, LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.regionArgs,
    LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.name, LLBC.AdtSpec.model]
  rw [hargs]
  simp only [Option.map_none, beq_self_eq_true, Bool.true_and]
  have hcomb_none : ∀ o : Option DataVal, combinePairBackVal o none = o := fun o => by cases o <;> rfl
  let f : Nat → Option (Nat × DataVal) := fun idx =>
    match rs[idx]?, bms[idx]? with
    | some ρ, some (some m) =>
      if [r].contains ρ then
        some (idx, if m == model then LLBC.modelValToBackDataVal name mv
          else defaultValOfDataTy (LLBC.modelTyToBackDataTy name m))
      else none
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
      | some m => if [r].contains x.fst then
          combinePairBackVal acc (some (if m == model then LLBC.modelValToBackDataVal name mv
            else defaultValOfDataTy (LLBC.modelTyToBackDataTy name m)))
        else acc
      | none => acc) none =
      items.foldl (fun acc p => combinePairBackVal acc (some p.2)) none := by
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
    have hgen : ∀ (n : Nat) (acc : Option DataVal), n ≤ rs.length →
        ((rs.take n).zip (bms.take n)).foldl (fun acc x =>
          match x.snd with
          | some m => if [r].contains x.fst then
              combinePairBackVal acc (some (if m == model then LLBC.modelValToBackDataVal name mv
                else defaultValOfDataTy (LLBC.modelTyToBackDataTy name m)))
            else acc
          | none => acc) acc =
        ((List.range n).filterMap f).foldl (fun acc p => combinePairBackVal acc (some p.2)) acc := by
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
  have hitems_val : ∀ p ∈ items, p.2 =
      LLBC.adtForgetBackVal (.mk name args szm1 model flags rs bms) p.1 mv := by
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
            simp [LLBC.adtForgetBackVal, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.name,
              LLBC.AdtSpec.model, hb]
          · simp [hc] at hf
  cases h_empty : items.isEmpty with
  | true =>
    have hnil : items = [] := List.isEmpty_iff.mp h_empty
    rw [← hitems_fst, hnil]
    exact .inl ⟨rfl, rfl⟩
  | false =>
    have hne : items ≠ [] := fun he => by rw [he] at h_empty; cases h_empty
    have hpeel_rev : ∀ (rev : List (Nat × DataVal)), rev ≠ [] →
        ∃ gb, rev.reverse.foldl (fun acc p => combinePairBackVal acc (some p.2)) none = some gb ∧
          peelAdtGB (rev.reverse.map Prod.fst) gb =
            some (rev.reverse.map fun p => (p.1, p.2)) := fun rev hrev => by
      induction rev with
      | nil => contradiction
      | cons p qs ih =>
        rw [List.reverse_cons, List.foldl_append]
        by_cases hq : qs = []
        · subst hq
          dsimp only [List.reverse_nil, List.nil_append, List.foldl, List.map_cons,
            List.map_nil, combinePairBackVal]
          exact ⟨p.2, rfl, rfl⟩
        · obtain ⟨gy, hgy, hpy⟩ := ih hq
          rw [hgy]
          dsimp only [List.foldl, combinePairBackVal]
          refine ⟨.pair gy p.2, rfl, ?_⟩
          rw [List.map_append, List.map_cons, List.map_nil]
          have hne_fst : qs.reverse.map Prod.fst ≠ [] := fun he => hq (by
            have := List.map_eq_nil_iff.mp he; exact List.reverse_eq_nil_iff.mp this)
          change peelAdtGB (List.map Prod.fst qs.reverse ++ [p.fst]) (gy.pair p.2) = _
          rw [peelAdtGB_append_snoc (qs.reverse.map Prod.fst) p.1 gy p.2 hne_fst, hpy]
          simp [List.map_append]
    have hpeel := hpeel_rev items.reverse (fun he => hne (List.reverse_eq_nil_iff.mp he))
    rw [List.reverse_reverse] at hpeel
    obtain ⟨gb, hgb, hpeel_eq⟩ := hpeel
    rw [hgb, hcomb_none]
    refine .inr ⟨gb, rfl, by rw [← hitems_fst]; simp [hne], ?_⟩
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
    simp only [hR, Bool.false_eq_true, ↓reduceIte] at h
    dsimp only [ProjResMut]; simp only [hR, Bool.false_eq_true, ↓reduceIte, h]; iintro _; ipureintro; trivial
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
      rcases adt_combineAdtBackTys_peel r s .unit hnb with ⟨_, hnil⟩ | ⟨gb, hsome, _⟩
      · simp [hnil]
      · have h1 := symAdtBackVal?_isSome [r] s (.adt s.name .unit)
        rw [hsome] at h1
        dsimp only [giveBackDataTy?] at h
        rw [h] at h1
        cases h1
    dsimp only [ProjResMut]; simp only [hmut_empty, hargs, Option.isNone_none, Bool.and_self, ↓reduceIte]
    iintro _; ipureintro; trivial

private theorem symGiveBackData?_eq_none_of_hasBorrows_false (R : List RegionVar) :
    ∀ {τ : Ty} {dv : DataVal}, τ.hasBorrows = Bool.false → symGiveBackData? R τ dv = none
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .unsafeCell _, _, _ => rfl
  | .ref _ _, _, h | .refMut _ _, _, h => by simp [Ty.hasBorrows] at h
  | .pair τ₀ τ₁, dv, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases dv with
    | pair dv₀ dv₁ =>
      simp [symGiveBackData?, symGiveBackData?_eq_none_of_hasBorrows_false R h.1,
        symGiveBackData?_eq_none_of_hasBorrows_false R h.2, combinePairBackVal]
    | _ =>
      have hg : giveBackDataTy? R (.pair τ₀ τ₁) = none := by
        have h0 := symGiveBackData?_isSome R τ₀ (.lit .unit)
        have h1 := symGiveBackData?_isSome R τ₁ (.lit .unit)
        rw [symGiveBackData?_eq_none_of_hasBorrows_false R h.1] at h0
        rw [symGiveBackData?_eq_none_of_hasBorrows_false R h.2] at h1
        cases g₀ : giveBackDataTy? R τ₀ <;> cases g₁ : giveBackDataTy? R τ₁ <;>
          simp_all [giveBackDataTy?, combinePairBackTy]
      simp [symGiveBackData?, hg]
  | .sum τ₀ τ₁, dv, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    have h0 := symGiveBackData?_isSome R τ₀ (.lit .unit)
    have h1 := symGiveBackData?_isSome R τ₁ (.lit .unit)
    rw [symGiveBackData?_eq_none_of_hasBorrows_false R h.1] at h0
    rw [symGiveBackData?_eq_none_of_hasBorrows_false R h.2] at h1
    cases g₀ : giveBackDataTy? R τ₀ <;> cases g₁ : giveBackDataTy? R τ₁ <;>
      simp_all [symGiveBackData?, giveBackDataTy?]
  | .adt s, dv, h => by
    simp only [Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff,
      Bool.not_eq_false', List.isEmpty_iff] at h
    have hcomb := (giveBackDataTyList?_none_of_noBorrows R).2.1 s (by
      simp [LLBC.AdtSpec.hasBorrows_eq, h.1, h.2])
    have his := symAdtBackVal?_isSome R s dv
    rw [hcomb] at his
    cases hs : symAdtBackVal? R s dv with
    | none => simpa [symGiveBackData?] using hs
    | some _ => rw [hs] at his; cases his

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
      · first | rw [ProjResShr_bool] | rw [ProjResShr_int] | rw [ProjResShr_unit] | rw [ProjResShr_rawPtr]
        dsimp only [symGiveBackData?]
        isplitl [] <;> (ipureintro; trivial)
      · exact ih hrs.of_cons
  | unsafeCell _ _ _ => simp [Ty.isFlatSymForget] at hfor
  | @ref ρ τ₀ ℓ_pl hv₀ _ =>
    simp only [symShrLeaves] at htok
    cases shr with
    | nil => simp at htok
    | cons p rest =>
      rcases p with ⟨ℓ_pl', q, u_pl⟩
      simp only [SymShrTokMatch_cons_cons] at htok
      rcases htok with ⟨rfl, hshr_u, hsz_u, htail⟩
      have h_head : ∀ {rs : List RegionVar}, rs.Nodup →
          symRawShrTok (GF := GF) γt ℓ_pl' q u_pl ⊢
            [∗list] r ∈ rs,
              if [r].contains ρ then iprop(True ∗ symRawShrTok γt ℓ_pl' q u_pl)
              else iprop(emp) := by
        intro rs hrs
        induction rs with
        | nil => iintro _; iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
        | cons r rs ih =>
          rw [List.nodup_cons] at hrs
          iintro Hraw
          iapply BI.BigSepL.bigSepL_cons.mpr
          by_cases hrr : r = ρ
          · subst hrr
            rw [show ([r].contains r) = Bool.true from by simp]
            simp only [↓reduceIte]
            isplitl [Hraw]
            · isplitl []; · ipureintro; trivial
              · iexact Hraw
            · iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ _ => emp) fun {_ r'} hr' => ?_)
              · have hne : r' ≠ r := fun he => hrs.1 (he ▸ List.mem_of_getElem? hr')
                rw [show ([r'].contains r) = Bool.false from by simp [Ne.symm hne]]
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact .rfl
              · iapply (bigSepL_emp_intro rs); ipureintro; trivial
          · rw [show ([r].contains ρ) = Bool.false from by simp [Ne.symm hrr]]
            simp only [Bool.false_eq_true, ↓reduceIte]
            isplitl []; · ipureintro; trivial
            · iapply (ih hrs.2); iexact Hraw
      dsimp only [symRawShrTokBag, symBForgetRes]
      cases hhs : τ₀.hasRef
      · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail
        subst htail
        iintro ⟨⟨Hraw, _⟩, _⟩
        ihave Hhd := h_head hrs $$ Hraw
        iapply (BI.BigSepL.bigSepL_mono fun {_ r} _ => ?_) $$ Hhd
        rw [ProjResShr_ref]; simp only [hhs, Bool.false_eq_true, ↓reduceIte]; dsimp only [symGiveBackData?]
        iintro Hr
        isplitl [Hr]; · iexact Hr
        · ipureintro; trivial
      · simp only [hhs, ↓reduceIte] at htail
        cases hsp : splitShrFor τ₀ u_pl rest with
        | none => rw [hsp] at htail; cases htail
        | some pair =>
          rcases pair with ⟨shr_sub, shr_after⟩
          rw [hsp] at htail; dsimp only at htail
          rcases htail with ⟨htok_sub, hafter⟩
          rw [SymShrTokMatch.nil_iff] at hafter
          subst hafter
          have happ := (splitShrListFor_eq_some_append _ hsp).1
          rw [List.append_nil] at happ
          subst happ
          iintro ⟨⟨Hraw, Hrest⟩, _⟩
          ihave Hhd := h_head hrs $$ Hraw
          ihave Htl := symRawShrTokBag_to_projResShrCore_false_list hrs hshr_u htok_sub $$ Hrest
          ihave Hmerged := bigSepL_sep_merge rs $$ [Hhd Htl]
          · iframe Hhd Htl
          iapply (BI.BigSepL.bigSepL_mono fun {_ r} _ => ?_) $$ Hmerged
          rw [ProjResShr_ref]; simp only [hhs, ↓reduceIte]; dsimp only [symGiveBackData?]
          iintro ⟨H0, H1⟩
          isplitl [H0 H1]; · iframe H0 H1
          · ipureintro; trivial
  | @refMut ρ τ₀ ℓ_pl v_in hv₀ _ _ _ _ _ hplain _ =>
    dsimp only [Ty.flatMut] at hflat
    have hnb0 : τ₀.hasBorrows = Bool.false := by simpa using hflat
    have hhref0 : τ₀.hasRef = Bool.false := Ty.hasRef_eq_false_of_hasBorrows_false hnb0
    simp only [symShrLeaves, hhref0, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htok
    subst htok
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
          · rw [ProjResShr_refMut]; simp only [hhref0, Bool.false_eq_true, ↓reduceIte]
            dsimp only [symGiveBackData?, ProjResMut]
            simp only [List.contains_cons, beq_self_eq_true, hnb0, Bool.false_eq_true, ↓reduceIte]
            isplitl []; · ipureintro; trivial
            · iexists v_in; isplitl []; · ipureintro; exact ⟨trivial, hpl⟩
              · iexact Hmut
          · iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ _ => emp) fun {_ r'} hr' => ?_)
            · have hne : r' ≠ r := fun he => hrs.1 (he ▸ List.mem_of_getElem? hr')
              rw [ProjResShr_refMut]; simp only [hhref0, Bool.false_eq_true, ↓reduceIte]
              dsimp only [symGiveBackData?]
              simp [hne.symm, symGiveBackData?_eq_none_of_hasBorrows_false [r'] hnb0]
              iintro _; isplitl [] <;> (ipureintro; trivial)
            · iapply (bigSepL_emp_intro rs); ipureintro; trivial
        · isplitl []
          · rw [ProjResShr_refMut]; simp only [hhref0, Bool.false_eq_true, ↓reduceIte]
            dsimp only [symGiveBackData?]
            simp [Ne.symm hrr, symGiveBackData?_eq_none_of_hasBorrows_false [r] hnb0]
            isplitl [] <;> (ipureintro; trivial)
          · iapply (ih hrs.2); iexact Hmut
    iintro ⟨_, Hmut⟩
    iapply (h_rs hrs); iexact Hmut
  | @adt s s_llbc mv ownAux vs heq _ _ _ =>
    simp only [Ty.isFlatSymForget] at hfor
    have hnb_args : s.typeArgs.hasBorrows = Bool.false := by simpa using hfor
    have hfields : s_llbc.name = s.name ∧ s_llbc.model = s.model ∧ s_llbc.flags = s.flags ∧
        s_llbc.regionBackModels = s.regionBackModels ∧ s_llbc.regionArgs.length = s.regionArgs.length := by
      cases heq; exact ⟨rfl, rfl, rfl, rfl, ‹_›⟩
    have hadt_id := adtBackIdxs_nodup_and_mem hrs s
    let entry := LLBC.Iris.evalAdtSpecSem (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) s_llbc
    let key := entry.projKeyOf mv ownAux
    have hsub_idx : ∀ idx ∈ rs.flatMap (fun r => adtShrBackIdxs [r] s ++ adtMutBackIdxs [r] s),
        idx ∈ List.range s_llbc.regionArgs.length := by
      intro idx hm; rw [hfields.2.2.2.2]; exact hadt_id.2 idx hm
    have h_rs : ∀ {rs : List RegionVar}, rs.Nodup →
        ([∗list] idx ∈ rs.flatMap (fun r => adtShrBackIdxs [r] s ++ adtMutBackIdxs [r] s),
          entry.adtProj idx γt key (LLBC.adtForgetBackVal s_llbc idx mv)) ⊢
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
          · rw [ProjResShr_adt]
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
                  rw [hfields.2.2.2.1]
                  cases hr : s.regionArgs[idx]? <;> cases hb : s.regionBackModels[idx]?
                  · simp_all
                  · simp_all
                  · simp_all
                  case some.some ρ o => cases o with | none => rfl | some _ => simp_all
                have hfval : LLBC.adtForgetBackVal s_llbc idx mv = .lit .unit := by
                  simp [LLBC.adtForgetBackVal, hbm]
                rw [hfval]
          · rcases adt_combineAdtBackTys_peel r s mv hnb_args with ⟨hnone, hmut_nil⟩ | ⟨gb, hsome, hne, hpeel⟩
            · dsimp only [symGiveBackData?]; rw [hnone]; ipureintro; trivial
            · dsimp only [symGiveBackData?]; rw [hsome]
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
                have hf_eq : LLBC.adtForgetBackVal s idx mv = LLBC.adtForgetBackVal s_llbc idx mv := by
                  simp [LLBC.adtForgetBackVal, hfields.1, hfields.2.1, hfields.2.2.2.1]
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
    obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := symShrTokMatch_append_iff.mp htok
    have hsp₀ := SymShrTokMatch_splitShrFor_eq_some hm₀ htok₀
    have hsp_app : splitShrFor τ₀ v₀ (shr₀ ++ shr₁) = some (shr₀, shr₁) := by
      dsimp only [splitShrFor] at hsp₀ ⊢
      exact splitShrListFor_append_right _ hsp₀
    dsimp only [symBForgetRes]
    iintro ⟨Hraw, ⟨Hf₀, Hf₁⟩⟩
    ihave Hraw_sp : (symRawShrTokBag (GF := GF) γt shr₀ ∗ symRawShrTokBag γt shr₁) $$ [Hraw]
    · iapply (symRawShrTokBag_append γt _ _).mp; iexact Hraw
    icases Hraw_sp with ⟨Hr₀, Hr₁⟩
    ihave Hp₀ : ([∗list] r ∈ rs,
        ProjResShr (GF := GF) γt [r] shr₀ τ₀ v₀ ∗
          (match symGiveBackData? [r] τ₀ hv₀ with
           | some gb => ProjResMut γt [r] τ₀ v₀ gb
           | none => emp)) $$ [Hr₀ Hf₀]
    · iapply (ih₀ hrs hfor.1 hflat.1 htok₀); iframe Hr₀ Hf₀
    ihave Hp₁ : ([∗list] r ∈ rs,
        ProjResShr (GF := GF) γt [r] shr₁ τ₁ v₁ ∗
          (match symGiveBackData? [r] τ₁ hv₁ with
           | some gb => ProjResMut γt [r] τ₁ v₁ gb
           | none => emp)) $$ [Hr₁ Hf₁]
    · iapply (ih₁ hrs hfor.2 hflat.2 htok₁); iframe Hr₁ Hf₁
    ihave Hmerged : ([∗list] r ∈ rs,
        (ProjResShr (GF := GF) γt [r] shr₀ τ₀ v₀ ∗
          (match symGiveBackData? [r] τ₀ hv₀ with
           | some gb => ProjResMut γt [r] τ₀ v₀ gb
           | none => emp)) ∗
        (ProjResShr (GF := GF) γt [r] shr₁ τ₁ v₁ ∗
          (match symGiveBackData? [r] τ₁ hv₁ with
           | some gb => ProjResMut γt [r] τ₁ v₁ gb
           | none => emp))) $$ [Hp₀ Hp₁]
    · iapply (bigSepL_sep_merge rs); iframe Hp₀ Hp₁
    iapply (BI.BigSepL.bigSepL_mono fun {_ r} _ => ?_) $$ Hmerged
    rw [ProjResShr_pair, hsp_app]; dsimp only [symGiveBackData?]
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
    rw [ProjResShr_sum_left]; dsimp only [symGiveBackData?, ProjResMut]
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
    rw [ProjResShr_sum_right]; dsimp only [symGiveBackData?, ProjResMut]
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
  · ipureintro; intro ℓ; simp [FracMap.empty, RegionAbs.containsTopBorrowShrRes]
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
    · rw [hnil_bor, hret_take]; dsimp only [absMutBorrowOutputs]; ipureintro; trivial
    isplitl [Hpmh']
    · rw [hret_drop]; iexact Hpmh'
    isplitl []
    · dsimp only [shrTokBag]; itrivial
    · iexact Hpsh'

end StateRelToAbsSymB

/-! ## Section 3: `MergeAbs` Projector Cancellation Helpers -/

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
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hfp₀
  | projLoans σ₀ τ₀ R₀ =>
    cases p₁ with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hfp₁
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
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, _root_.or_false,
              List.nodup_nil, not_false_eq_true, _root_.and_true]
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
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih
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
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih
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
  | .pendingProjBorrows _ _ _ :: ps, hvs =>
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
  | .pendingProjBorrows _ _ _ :: ps, hvs =>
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
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih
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
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih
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
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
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
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
  have hno_pA : ∀ q ∈ A.projLoansData.zip (inHVs.drop A.numLoansMut), q.1 ≠ (SlotKey.loan ℓ, d) := by
    intro q hq heq
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp (List.of_mem_zip hq).1
    cases p with
    | projLoans σ τ R =>
      simp only [AbsProj.projLoansSlotData?] at hp
      cases hg : giveBackDataTy? R τ with
      | none => simp [hg] at hp
      | some _ => simp [hg] at hp; rw [← hp] at heq; cases heq
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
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
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
  have hno_p1 : ∀ q ∈ A₁.projBorrowsData.zip (outHVs₁.drop A₁.numBorrowsMut), q.1 ≠ (SlotKey.loan ℓ, d) := by
    intro q hq heq
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp (List.of_mem_zip hq).1
    cases p with
    | projBorrows σ τ R =>
      simp only [AbsProj.projBorrowsSlotData?] at hp
      cases hg : giveBackDataTy? R τ with
      | none => simp [hg] at hp
      | some _ => simp [hg] at hp; rw [← hp] at heq; cases heq
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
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
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [f₁] at hfy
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
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp_f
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
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih hnd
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
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hfp
        | projBorrows σ' τ₁ R₁ =>
          simp only [AbsProj.projBorrowsSlotData?] at hfp
          cases hg : giveBackDataTy? R₁ τ₁ with
          | none => simp [hg] at hfp
          | some _ => simp [hg] at hfp; rw [← hfp] at heq; cases heq; exact hno_b1 τ₁ _ hp
  · intro q hq heq
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hq
    cases p with
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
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
          | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hfp₁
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
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hfp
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

end StateRelMergeAbsProj

end LeanDev.LLBCSharp.IrisWP
