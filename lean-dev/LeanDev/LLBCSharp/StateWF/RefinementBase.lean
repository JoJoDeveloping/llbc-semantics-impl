/-
  Preservation of `State.WF` Across Refinement (`StateRel`).
-/
import LeanDev.LLBCSharp.StateWF.BasicBase
import LeanDev.LLBCSharp.StateWF.StaticWFBase
import LeanDev.LLBCSharp.Basic.Refinement

namespace LeanDev.LLBCSharp

private theorem val_containsLoan_false_of_isAnonClearable {v : Val}
    (h : v.isAnonClearable = Bool.true) (ℓ : Loan) : v.containsLoan ℓ = Bool.false := by
  induction v <;> simp_all [Val.isAnonClearable, Val.containsLoan]

private theorem val_containsLoanShr_false_of_isAnonClearable {v : Val}
    (h : v.isAnonClearable = Bool.true) (ℓ : Loan) : v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [Val.isAnonClearable, Val.containsLoanShr]

private theorem val_containsSym_false_of_isAnonClearable {v : Val}
    (h : v.isAnonClearable = Bool.true) (σ : SymId) : v.containsSym σ = Bool.false := by
  induction v <;> simp_all [Val.isAnonClearable, Val.containsSym]

private theorem listSumCnt_flatMap_eq (cnt : Val → Nat) (Xs : List RegionAbs) :
    listSumCnt cnt (Xs.flatMap RegionAbs.vals) = absSumCnt cnt Xs := by
  induction Xs with
  | nil => simp [listSumCnt, absSumCnt]
  | cons B Bs ih => simp [List.flatMap_cons, listSumCnt_append, absSumCnt_cons, ih]

private theorem atMostOneOf_mergeAbsWaits {cnt : Val → Nat} {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hamo : AtMostOneOf cnt Ω_l)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A) :
    AtMostOneOf cnt (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
      A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId).pushAbs A) := by
  have h_orig := atMostOneOf_mergeAbs hamo hA₀ hA₁ hne hmerge
  rcases h_orig with ⟨hcnt, hpair, habs, hcross⟩
  have henv_eq : ∀ id : Ident,
      (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
        A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId).pushAbs A) id =
      (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) id := fun _ => rfl
  have habs_eq :
      absSumCnt cnt (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
        A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId).pushAbs A).abs =
      absSumCnt cnt (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).abs := by
    simp only [State.pushAbs, absSumCnt_append, absSumCnt_state_rewriteWaitsOnAll]
  exact ⟨fun id v hg => hcnt id v (by simpa [henv_eq] using hg),
    fun id₁ id₂ v₁ v₂ hne' h₁ h₂ => hpair id₁ id₂ v₁ v₂ hne' (by simpa [henv_eq] using h₁) (by simpa [henv_eq] using h₂),
    by rw [habs_eq]; exact habs,
    fun ⟨⟨id, v, hg, hp⟩, ha⟩ => hcross ⟨⟨id, v, by simpa [henv_eq] using hg, hp⟩, by rw [← habs_eq]; exact ha⟩⟩

private theorem isZeroOf_mergeAbsWaits {cnt : Val → Nat} {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hz : IsZeroOf cnt Ω_l)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A) :
    IsZeroOf cnt (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
      A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId).pushAbs A) := by
  have h_orig := hz.of_mergeAbs hA₀ hA₁ hne hmerge
  refine ⟨fun id v hg => h_orig.1 id v hg, ?_⟩
  have habs_eq :
      absSumCnt cnt (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
        A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId).pushAbs A).abs =
      absSumCnt cnt (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).abs := by
    simp only [State.pushAbs, absSumCnt_append, absSumCnt_state_rewriteWaitsOnAll]
  rw [habs_eq]; exact h_orig.2

private theorem anyValTree_mergeAbsWaits {f : Val → Nat} {Ω_l : State} {A₀ A₁ A : RegionAbs}
    (hany : (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
      A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId).pushAbs A).AnyValTree f) :
    (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).AnyValTree f := by
  rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
  · exact Or.inl hE
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB'
    rcases hB' with hB_rem | rfl
    · simp only [State.rewriteWaitsOnAll, List.mem_map] at hB_rem
      obtain ⟨B₁, hB₁, hB₁_eq⟩ := hB_rem
      obtain ⟨B₀, hB₀, hB₀_eq⟩ := hB₁
      subst hB₁_eq; subst hB₀_eq
      exact Or.inr ⟨B₀, by simp [State.pushAbs, hB₀], u, hu, hpos⟩
    · exact Or.inr ⟨B', by simp [State.pushAbs], u, hu, hpos⟩

theorem atMostOneOf_mergeParentChildWaits {cnt : Val → Nat} {Ω_l : State} {A₀ A₁ A' : RegionAbs}
    (hamo : AtMostOneOf cnt Ω_l)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A') :
    AtMostOneOf cnt
      (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
        A'.absId A₁.absId).pushAbs { A' with edgeOutTys := A₀.edgeOutTys }) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have hA₁_rem : (Ω_l.removeAbs A₀.absId).findAbs? A₁.absId = some A₁ := by
    rw [State.findAbs?_removeAbs_ne Ω_l hne.symm, hA₁]
  have hb₀ := absSumCnt_removeAbs_add_of_find cnt hA₀
  have hb₁ := absSumCnt_removeAbs_add_of_find cnt (As := (Ω_l.removeAbs A₀.absId).abs) hA₁_rem
  have hm := mergeAbs_listSumCnt_le cnt hmerge
  change listSumCnt cnt A'.vals ≤ listSumCnt cnt A₀.vals + listSumCnt cnt A₁.vals at hm
  have hsingle : absSumCnt cnt [{ A' with edgeOutTys := A₀.edgeOutTys }] = listSumCnt cnt A'.vals := by
    simp [absSumCnt]
  have habs_le :
      absSumCnt cnt
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
          A'.absId A₁.absId).pushAbs { A' with edgeOutTys := A₀.edgeOutTys }).abs ≤
        absSumCnt cnt Ω_l.abs := by
    simp only [State.pushAbs, absSumCnt_append, absSumCnt_state_rewriteWaitsOnAll, hsingle]
    simp only [State.removeAbs] at hb₀ hb₁ ⊢
    omega
  refine ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩

theorem isZeroOf_mergeParentChildWaits {cnt : Val → Nat} {Ω_l : State} {A₀ A₁ A' : RegionAbs}
    (hz : IsZeroOf cnt Ω_l)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A') :
    IsZeroOf cnt
      (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
        A'.absId A₁.absId).pushAbs { A' with edgeOutTys := A₀.edgeOutTys }) := by
  have hA₁_rem : (Ω_l.removeAbs A₀.absId).findAbs? A₁.absId = some A₁ := by
    rw [State.findAbs?_removeAbs_ne Ω_l hne.symm, hA₁]
  have hb₀ := absSumCnt_removeAbs_add_of_find cnt hA₀
  have hb₁ := absSumCnt_removeAbs_add_of_find cnt (As := (Ω_l.removeAbs A₀.absId).abs) hA₁_rem
  have hm := mergeAbs_listSumCnt_le cnt hmerge
  change listSumCnt cnt A'.vals ≤ listSumCnt cnt A₀.vals + listSumCnt cnt A₁.vals at hm
  have hsingle : absSumCnt cnt [{ A' with edgeOutTys := A₀.edgeOutTys }] = listSumCnt cnt A'.vals := by
    simp [absSumCnt]
  have habs_z := hz.2
  refine ⟨hz.1, ?_⟩
  simp only [State.pushAbs, absSumCnt_append, absSumCnt_state_rewriteWaitsOnAll, hsingle]
  simp only [State.removeAbs] at hb₀ hb₁ ⊢
  omega

private theorem anyValTree_mergeParentChildWaits_imp {f : Val → Nat} {Ω_l : State}
    {A₀ A₁ A' : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hmerge : MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
    (hany : (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll
      A'.absId A₀.absId).rewriteWaitsOnAll A'.absId A₁.absId).pushAbs
      { A' with edgeOutTys := A₀.edgeOutTys }).AnyValTree f) :
    Ω_l.AnyValTree f := by
  rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
  · exact Or.inl hE
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB'
    rcases hB' with hB_rw | rfl
    · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hB_rw
      obtain ⟨B₁, ⟨B₀, ⟨⟨hB₀, _⟩, _⟩, rfl⟩, rfl⟩ := hB_rw
      exact Or.inr ⟨B₀, hB₀, u, hu, hpos⟩
    · rcases MergeAbs.vals_subset hmerge hu with hw₀ | hw₁
      · exact Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, u, hw₀, hpos⟩
      · exact Or.inr ⟨A₁, List.mem_of_find?_eq_some hA₁, u, hw₁, hpos⟩

private theorem absSumCnt_updateAbsNoPureShr (cnt : Val → Nat) (Ω : State) (absId : AbsId) (b : Bool) :
    absSumCnt cnt (Ω.updateAbsNoPureShr absId b).abs = absSumCnt cnt Ω.abs := by
  simp only [State.updateAbsNoPureShr]
  generalize Ω.abs = As
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    cases hB : B.absId == absId <;>
      simp only [List.map_cons, hB, Bool.false_eq_true, ↓reduceIte, absSumCnt_cons, ih]

private theorem atMostOneOf_updateAbsNoPureShr {cnt : Val → Nat} {Ω : State}
    (hamo : AtMostOneOf cnt Ω) (absId : AbsId) (b : Bool) :
    AtMostOneOf cnt (Ω.updateAbsNoPureShr absId b) :=
  ⟨hamo.1, hamo.2.1, by simpa [absSumCnt_updateAbsNoPureShr] using hamo.2.2.1,
    fun h => hamo.2.2.2 ⟨h.1, by simpa [absSumCnt_updateAbsNoPureShr] using h.2⟩⟩

private theorem isZeroOf_updateAbsNoPureShr {cnt : Val → Nat} {Ω : State}
    (hz : IsZeroOf cnt Ω) (absId : AbsId) (b : Bool) :
    IsZeroOf cnt (Ω.updateAbsNoPureShr absId b) :=
  ⟨hz.1, by simpa [absSumCnt_updateAbsNoPureShr] using hz.2⟩

private theorem anyValTree_updateAbsNoPureShr_imp {f : Val → Nat} {Ω : State}
    {absId : AbsId} {b : Bool} (hany : (Ω.updateAbsNoPureShr absId b).AnyValTree f) :
    Ω.AnyValTree f := by
  rcases hany with hE | ⟨B', hB', u, hu, hpos⟩
  · exact Or.inl hE
  · simp only [State.updateAbsNoPureShr, List.mem_map] at hB'
    obtain ⟨B₀, hB₀, hEq⟩ := hB'
    split at hEq <;> subst hEq <;> exact Or.inr ⟨B₀, hB₀, u, hu, hpos⟩

/-! ## 5. Preservation Across Refinement (`StateRel`) -/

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

/-- `StateRelCore` preserves `State.AllUniqueAbs`. -/
theorem StateRelCoreI.preserves_allUniqueAbs {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (h : Ω_l.AllUniqueAbs) : Ω_r.AllUniqueAbs := by
  induction hrel with
  | refl => exact h
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | toSymbolic _ _ _ hupd _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | moveValue _ _ _ _ hupd _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | @toAbs Ω₀ u _ _ _ hto hnodup hfresh =>
    exact (show (Ω₀.erase (.unnamed u)).AllUniqueAbs from h).pushAbsList hnodup (fun A hA => hfresh A hA)
  | mergeAbs _ _ _ _ _ _ hfreshAbs _ _ =>
    exact ((h.removeAbs _).removeAbs _).pushAbs hfreshAbs
  | @mergeAbsWaits Ω₀ A₀ A₁ A _ _ _ _ _ _ hfreshAbs _ _ _ _ =>
    have heq :
        ((((Ω₀.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
          A.absId A₁.absId).abs.map RegionAbs.absId =
        ((Ω₀.removeAbs A₀.absId).removeAbs A₁.absId).abs.map RegionAbs.absId := by
      simp
    have hrem := (h.removeAbs A₀.absId).removeAbs A₁.absId
    exact State.AllUniqueAbs.pushAbs
      (by unfold State.AllUniqueAbs at hrem ⊢; rw [heq]; exact hrem)
      (State.FreshAbsId.of_abs_map_eq heq hfreshAbs)
  | @mergeParentChildWaits Ω₀ A₀ A₁ A' _ _ _ _ _ _ _ _ _ _ hfreshAbs _ _ _ _ _ _ _ _ _ =>
    have heq :
        ((((Ω₀.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
          A'.absId A₁.absId).abs.map RegionAbs.absId =
        ((Ω₀.removeAbs A₀.absId).removeAbs A₁.absId).abs.map RegionAbs.absId := by
      simp
    have hrem := (h.removeAbs A₀.absId).removeAbs A₁.absId
    exact State.AllUniqueAbs.pushAbs
      (by unfold State.AllUniqueAbs at hrem ⊢; rw [heq]; exact hrem)
      (State.FreshAbsId.of_abs_map_eq heq hfreshAbs)
  | absTaintNoPureShr _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsNoPureShr]
  | clearAbs _ _ _ =>
    exact h.removeAbs _
  | freshMutLoan _ _ hupd _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | freshSharedLoan _ _ hupd _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | reborrowMutBorrow _ _ hupd _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; simpa [State.set] using (State.abs_map_absId_update hupd).symm ▸ h
  | freshSharedBorrow _ _ _ =>
    exact h
  | reborrowSharedLoan _ _ _ hfreshAbs hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have heq := (hrewSplits.abs_map_absId_eq).trans ((hrew.abs_map_absId_eq).trans (State.abs_map_absId_update hupd))
    exact State.AllUniqueAbs.pushAbs (by unfold State.AllUniqueAbs at h ⊢; rwa [heq])
      (State.FreshAbsId.of_abs_map_eq heq hfreshAbs)
  | absEndSharedLoan _ _ _ hupd _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | absEndSharedLoanDrop _ _ _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | absEndDupSharedBorrow _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | reborrowSharedBorrow _ _ _ hfreshAbs hupd hrew _ _ _ _ _ _ hrewSplits =>
    have heq := (hrewSplits.abs_map_absId_eq).trans ((hrew.abs_map_absId_eq).trans (State.abs_map_absId_update hupd))
    exact State.AllUniqueAbs.pushAbs (by unfold State.AllUniqueAbs at h ⊢; rwa [heq])
      (State.FreshAbsId.of_abs_map_eq heq hfreshAbs)
  | absClearValue _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | absClearSymB _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | absDeconstructPair _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | absDeconstructSum _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | anonValue _ _ =>
    exact h
  | absPerm _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsVals]
  | absPermProjs _ _ _ _ | splitProjLoans _ _ _ _ _ _ _ _ _ _ _ | splitProjBorrows _ _ _ _ _ _ _ _ _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_updateAbsProjs]
  | @substLoan Ω₀ ℓ_new ℓ_old _ _ =>
    unfold State.AllUniqueAbs at h ⊢
    have heq : (Ω₀.substLoan ℓ_new ℓ_old).abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
      simp only [State.substLoan, List.map_map]
      congr 1
    rwa [heq]
  | botCongr _ hupd _ _ | borrowCongr _ _ hupd _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | toSymbolicWithBorrows _ _ _ _ _ _ _ _ hfreshAbs hupd _ _ _ _ =>
    have heq := State.abs_map_absId_update hupd
    exact State.AllUniqueAbs.pushAbs (by unfold State.AllUniqueAbs at h ⊢; rwa [heq])
      (State.FreshAbsId.of_abs_map_eq heq hfreshAbs)
  | @substSymB Ω₀ σ_new σ_old _ _ =>
    unfold State.AllUniqueAbs at h ⊢
    have heq : (Ω₀.substSymB σ_new σ_old).abs.map RegionAbs.absId = Ω₀.abs.map RegionAbs.absId := by
      simp only [State.substSymB, List.map_map]
      congr 1
    rwa [heq]
  | @joinNestedMutBor _ Ω_mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hupd _ hfreshOuter hfreshPipe hfreshMain hne_op hne_om hne_pm _ _ _ _ _ _ _ =>
    have heq := State.abs_map_absId_update hupd
    have hmid : Ω_mid.AllUniqueAbs := by unfold State.AllUniqueAbs at h ⊢; rwa [heq]
    refine (((hmid.pushAbs hfreshOuter).pushAbs ?_).pushAbs ?_)
    · rintro ⟨B, hB, hBid⟩
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hold | rfl
      · exact hfreshPipe ⟨B, hold, hBid⟩
      · exact hne_op hBid
    · rintro ⟨B, hB, hBid⟩
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hold | rfl
      · rcases hold with hold' | rfl
        · exact hfreshMain ⟨B, hold', hBid⟩
        · exact hne_om hBid
      · exact hne_pm hBid
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd | dropStaticShr hlook hnb hna _ _ _ hupd =>
    exact (dropStaticBor_preserves_baseWF hlook hnb hna hupd).1 h
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact (dropStaticLoanMut_preserves_baseWF hA hvals huniq).1 h
  | introEmptyAbs hfresh _ =>
    exact (introEmptyAbs_preserves_baseWF hfresh).1 h

/-- `StateRelCore` preserves `State.NoMixedLoans`. -/
theorem StateRelCoreI.preserves_noMixedLoans {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (hno : Ω_l.NoMixedLoans) :
    Ω_r.NoMixedLoans := by
  have hf_shr : ∀ ℓ, (∀ l, fLoanShr ℓ (.lit l) = 0) ∧ (∀ τ, fLoanShr ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fLoanShr ℓ (.sym σ τ) = 0) ∧ (∀ τ, fLoanShr ℓ (.ignored τ) = 0) ∧
      (∀ ℓ' τ, fLoanShr ℓ (.borrowShr ℓ' τ) = 0) ∧ (∀ ℓ' τ, fLoanShr ℓ (.borrowRes ℓ' τ) = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hf_lm : ∀ ℓ, (∀ l, fLoanMut ℓ (.lit l) = 0) ∧ (∀ τ, fLoanMut ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fLoanMut ℓ (.sym σ τ) = 0) ∧ (∀ τ, fLoanMut ℓ (.ignored τ) = 0) ∧
      (∀ ℓ' τ, fLoanMut ℓ (.borrowShr ℓ' τ) = 0) ∧ (∀ ℓ' τ, fLoanMut ℓ (.borrowRes ℓ' τ) = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hf_bm : ∀ ℓ, (∀ l, fBorMut ℓ (.lit l) = 0) ∧ (∀ τ, fBorMut ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fBorMut ℓ (.sym σ τ) = 0) ∧ (∀ τ, fBorMut ℓ (.ignored τ) = 0) ∧
      (∀ ℓ' τ, fBorMut ℓ (.borrowShr ℓ' τ) = 0) ∧ (∀ ℓ' τ, fBorMut ℓ (.borrowRes ℓ' τ) = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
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
  | @moveValue Ω₀ Ω₁ _ _ _ _ hlook _ _ _ hupd _ _ _ _ =>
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
  | @mergeAbsWaits Ω₀ _ _ _ hA₀ hA₁ _ hmerge _ _ _ _ _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_shr ℓ)
        (anyValTree_mergeAbsWaits ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hA₀, hA₁, hmerge, rfl⟩)))))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_lm ℓ)
          (anyValTree_mergeAbsWaits ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hA₀, hA₁, hmerge, rfl⟩)))))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step (hf_bm ℓ)
          (anyValTree_mergeAbsWaits ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hA₀, hA₁, hmerge, rfl⟩))))))⟩
  | @mergeParentChildWaits Ω₀ _ _ _ hA₀ hA₁ _ _ _ _ _ hmerge _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (anyValTree_mergeParentChildWaits_imp hA₀ hA₁ hmerge
        ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (anyValTree_mergeParentChildWaits_imp hA₀ hA₁ hmerge
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (anyValTree_mergeParentChildWaits_imp hA₀ hA₁ hmerge
          ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | absTaintNoPureShr _ _ _ _ =>
    intro ℓ hshr
    have hshr_l : _ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (anyValTree_updateAbsNoPureShr_imp ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (anyValTree_updateAbsNoPureShr_imp ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (anyValTree_updateAbsNoPureShr_imp ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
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
  | @freshMutLoan Ω₀ Ω₁ h v ℓ₀ τ u hlook hfreshLoan hupd _ _ _ _ _ =>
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
  | @reborrowMutBorrow Ω₀ Ω₁ h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd _ _ _ _ =>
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
  | @freshSharedBorrow Ω₀ _ ℓ₀ _ u _ _ hfreshAnon _ =>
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
  | @reborrowSharedLoan Ω₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hlook hpart hfreshLoan _ hupd _ hrew _ _ _ _ hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro ℓ hshr
    have hpull_mut : ∀ f, (∀ σ τ, f (.sym σ τ) = 0) →
        (∀ ℓ' τ, f (.borrowShr ℓ' τ) = 0) → (∀ ℓ' τ, f (.borrowRes ℓ' τ) = 0) →
        (∀ ℓ', f (.loanShr ℓ' .unit) = 0) →
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).AnyValTree f →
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
        (hpull_mut (fLoanMut ℓ) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))
    have hbm_imp : (Ω₃.pushAbs _).containsBorrowMut ℓ → Ω₀.containsBorrowMut ℓ := fun h =>
      (State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull_mut (fBorMut ℓ) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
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
          · have h₂ := hrewSplits.anyValTree_imp (fun _ _ => rfl) (Or.inl hE)
            rcases State.AnyValTree.of_update hupd
                (hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) h₂) with hΩ | hvf
            · exact hΩ
            · simp only [Val.treeSum, fLoanShr, hbeq₁, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hvf
              exact State.AnyValTree.of_lookup hlook (by
                have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inr hvf) hsplit_zero
                simp only [Val.treeSum]; omega)
          · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
            rcases hB with hold | rfl
            · have h₂ := hrewSplits.anyValTree_imp (fun _ _ => rfl) (Or.inr ⟨B, hold, w, hw, hpos⟩)
              rcases State.AnyValTree.of_update hupd
                  (hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) h₂) with hΩ | hvf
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
  | @absEndSharedLoan Ω₀ Ω₁ h ℓ₀ v _ hlook _ hupd _ _ _ =>
    intro ℓ hshr
    have hp : ∀ f, Ω₁.AnyValTree f → Ω₀.AnyValTree f := by
      intro f hany
      rcases State.AnyValTree.of_update hupd hany with hΩ | hv
      · exact hΩ
      · exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum]; omega)
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @absEndDupSharedBorrow Ω₀ A ℓ₀ τ₁ τ₂ pre suf hA hvals _ _ =>
    intro ℓ hshr
    have hp : ∀ f, (∀ ℓ' τ, f (.borrowShr ℓ' τ) = 0) →
        (Ω₀.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)).AnyValTree f → Ω₀.AnyValTree f := by
      intro f hbs
      refine State.AnyValTree.of_updateAbsVals hA ?_
      intro u hu hpos
      rw [hvals]
      rcases List.mem_append.mp hu with hps | hs
      · rcases List.mem_append.mp hps with hp' | hb
        · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp'), hpos⟩
        · simp only [List.mem_singleton] at hb; subst hb; simp [Val.treeSum, hbs] at hpos
      · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ (fun _ _ => rfl) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ (fun _ _ => rfl) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ (fun _ _ => rfl) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @reborrowSharedBorrow Ω₀ Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hlook hpart hfreshLoan _ hupd hrew _ _ _ hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro ℓ hshr
    have hpull_mut : ∀ f, (∀ σ τ, f (.sym σ τ) = 0) →
        (∀ ℓ' τ, f (.borrowShr ℓ' τ) = 0) → (∀ ℓ', f (.loanShr ℓ' .unit) = 0) →
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).AnyValTree f →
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
        (hpull_mut (fLoanMut ℓ) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))
    have hbm_imp : (Ω_r.pushAbs _).containsBorrowMut ℓ → Ω₀.containsBorrowMut ℓ := fun h =>
      (State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull_mut (fBorMut ℓ) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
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
          · have h₂ := hrewSplits.anyValTree_imp (fun _ _ => rfl) (Or.inl hE)
            rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp (fun _ _ => rfl) h₂) with hΩ | hvk
            · exact hΩ
            · simp only [Val.treeSum] at hvk
              rcases (show 1 ≤ fLoanShr ℓ (.loanShr ℓ₀ .unit) ∨ 1 ≤ v_keep.treeSum (fLoanShr ℓ) by omega) with h₀ | hvk'
              · exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum]; omega)
              · exact State.AnyValTree.of_lookup hlook (by
                  have := hpart.treeSum_pos_imp (fun _ _ => rfl) (Or.inl hvk') hsplit_zero
                  simp only [Val.treeSum]; omega)
          · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
            rcases hB with hold | rfl
            · have h₂ := hrewSplits.anyValTree_imp (fun _ _ => rfl) (Or.inr ⟨B, hold, w, hw, hpos⟩)
              rcases State.AnyValTree.of_update hupd
                  (hrew.anyValTree_imp (fun _ _ => rfl) h₂) with hΩ | hvk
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
  | @absEndSharedLoanDrop Ω₀ A _ _ pre suf hA hvals _ _ _ _ _ =>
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
  | @absClearSymB Ω₀ A σ τ pre suf hA hvals _ =>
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
          rw [val_containsLoanShr_false_of_isAnonClearable hclear ℓ] at hc; cases hc
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          have h0 := val_containsLoan_false_of_isAnonClearable hclear ℓ
          rw [Val.containsLoan_of_containsLoanMut hc] at h0; cases h0
        · rw [State.set_ne _ _ heq] at hid'; exact Or.inl ⟨id', w, hid', hc⟩
      · exact Or.inr hA
    · rcases h with ⟨id', w, hid', hc⟩ | hA
      · by_cases heq : id' = .unnamed u
        · subst heq; rw [State.set_self] at hid'; cases hid'
          have h0 := val_containsLoan_false_of_isAnonClearable hclear ℓ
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
  | @absPermProjs Ω₀ A projs' _ _ _ _ =>
    intro ℓ hshr
    have hp : ∀ f, (Ω₀.updateAbsProjs A.absId projs').AnyValTree f → Ω₀.AnyValTree f := fun _ =>
      State.AnyValTree.of_updateAbsProjs _ _
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hp _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | splitProjLoans _ _ _ _ _ _ _ _ _ _ _ | splitProjBorrows _ _ _ _ _ _ _ _ _ _ =>
    intro ℓ hshr
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (State.AnyValTree.of_updateAbsProjs _ _ ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.AnyValTree.of_updateAbsProjs _ _ ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.AnyValTree.of_updateAbsProjs _ _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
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
  | @botCongr Ω₀ Ω₁ _ _ _ _ hupd _ _ =>
    intro ℓ hshr
    have hp : ∀ f, (∀ τ, f (.bot τ) = 0) → Ω₁.AnyValTree f → Ω₀.AnyValTree f := by
      intro f hbot hany
      rcases State.AnyValTree.of_update hupd hany with hΩ | hv
      · exact hΩ
      · simp [Val.treeSum, hbot] at hv
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (hp _ (fun _ => rfl) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hp _ (fun _ => rfl) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hp _ (fun _ => rfl) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @borrowCongr Ω₀ Ω₁ _ ℓ₀ τ₁ τ₂ v₁ v₂ hv _ hupd _ _ =>
    intro ℓ hshr
    have hp : ∀ f, (∀ ℓ' τ, f (.borrowShr ℓ' τ) = 0) → (∀ ℓ' τ, f (.borrowRes ℓ' τ) = 0) →
        Ω₁.AnyValTree f → Ω₀.AnyValTree f := by
      intro f hbs hbr hany
      rcases State.AnyValTree.of_update hupd hany with hΩ | hpos
      · exact hΩ
      · rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.treeSum, hbs, hbr] at hpos
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (hp _ (fun _ _ => rfl) (fun _ _ => rfl) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    exact ⟨fun h => (hno ℓ hshr_l).1 ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hp _ (fun _ _ => rfl) (fun _ _ => rfl) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => (hno ℓ hshr_l).2 ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hp _ (fun _ _ => rfl) (fun _ _ => rfl) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @toSymbolicWithBorrows Ω₀ Ω_mid h v σ τ absId regions As hlook _ _ _ _ _ _ _ _ hupd htoAbs _ _ _ =>
    intro ℓ hshr
    let A_helper : RegionAbs :=
      { absId := absId
        regions := regions
        vals := As.flatMap RegionAbs.vals
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }
    have hpull : ∀ (f : Val → Nat), (∀ σ τ, f (.symB σ τ) = 0) → (∀ τ, f (.ignored τ) = 0) →
        (Ω_mid.pushAbs A_helper).AnyValTree f → Ω₀.AnyValTree f := by
      intro f hsymB hign hany
      rcases hany with hE | ⟨B, hB, w, hw, hpos⟩
      · rcases State.AnyValTree.of_update hupd (Or.inl hE) with hΩ | hsym
        · exact hΩ
        · simp [Val.treeSum, hsymB] at hsym
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hold | rfl
        · rcases State.AnyValTree.of_update hupd (Or.inr ⟨B, hold, w, hw, hpos⟩) with hΩ | hsym
          · exact hΩ
          · simp [Val.treeSum, hsymB] at hsym
        · simp only [A_helper, List.mem_flatMap] at hw
          obtain ⟨A', hA', hw'⟩ := hw
          exact State.AnyValTree.of_lookup hlook (ToAbs.treeSum_pos_imp hign htoAbs hA' hw' hpos)
    have hshr_l : Ω₀.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (hpull (fLoanShr ℓ) (fun _ _ => rfl) (fun _ => rfl)
          ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun h => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpull (fLoanMut ℓ) (fun _ _ => rfl) (fun _ => rfl)
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp h))),
      fun h => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull (fBorMut ℓ) (fun _ _ => rfl) (fun _ => rfl)
          ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp h)))⟩
  | @substSymB Ω₀ σ_new σ_old _ _ =>
    intro ℓ hshr
    have hshr_eq : ∀ u : Val, (u.substSymB σ_new σ_old).containsLoanShr ℓ = u.containsLoanShr ℓ :=
      fun u => by induction u <;> simp_all [Val.substSymB, Val.containsLoanShr]
    have hlm_eq : ∀ u : Val, (u.substSymB σ_new σ_old).containsLoanMut ℓ = u.containsLoanMut ℓ :=
      fun u => by induction u <;> simp_all [Val.substSymB, Val.containsLoanMut]
    have hbm_eq : ∀ u : Val, (u.substSymB σ_new σ_old).containsBorrowMut ℓ = u.containsBorrowMut ℓ :=
      fun u => by induction u <;> simp_all [Val.substSymB, Val.containsBorrowMut]
    have hshr_l : Ω₀.containsLoanShr ℓ := by
      rcases hshr with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
      · simp only [State.substSymB_apply, Option.map_eq_some_iff] at hid
        obtain ⟨v, hv, rfl⟩ := hid
        exact Or.inl ⟨id, v, hv, (hshr_eq v).symm.trans hu⟩
      · simp only [State.substSymB, List.mem_map] at hA'
        obtain ⟨A, hA, rfl⟩ := hA'
        simp only [RegionAbs.substSymB, RegionAbs.containsLoanShr, List.any_map, List.any_eq_true, Function.comp_def] at hu
        obtain ⟨v, hv, hu⟩ := hu
        exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, (hshr_eq v).symm.trans hu⟩⟩
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rcases h with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
      · simp only [State.substSymB_apply, Option.map_eq_some_iff] at hid
        obtain ⟨v, hv, rfl⟩ := hid
        exact Or.inl ⟨id, v, hv, (hlm_eq v).symm.trans hu⟩
      · simp only [State.substSymB, List.mem_map] at hA'
        obtain ⟨A, hA, rfl⟩ := hA'
        simp only [RegionAbs.substSymB, RegionAbs.containsLoanMut, List.any_map, List.any_eq_true, Function.comp_def] at hu
        obtain ⟨v, hv, hu⟩ := hu
        exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, (hlm_eq v).symm.trans hu⟩⟩
    · rcases h with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
      · simp only [State.substSymB_apply, Option.map_eq_some_iff] at hid
        obtain ⟨v, hv, rfl⟩ := hid
        exact Or.inl ⟨id, v, hv, (hbm_eq v).symm.trans hu⟩
      · simp only [State.substSymB, List.mem_map] at hA'
        obtain ⟨A, hA, rfl⟩ := hA'
        simp only [RegionAbs.substSymB, RegionAbs.containsBorrowMut, List.any_map, List.any_eq_true, Function.comp_def] at hu
        obtain ⟨v, hv, hu⟩ := hu
        exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, (hbm_eq v).symm.trans hu⟩⟩
  | @joinNestedMutBor Ω₀ Ω_mid h ℓ₀ ℓ_pp v₀ σ_pp τ_in id_outer id_pipe id_main regions_outer As
      hlook _ _ _ _ _ hfreshLoan _ hupd htoAbs _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro ℓ hshr
    have hshr_l : Ω₀.containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      rcases hshr with hE | ⟨B, hB, w, hw, hpos⟩
      · rcases State.AnyValTree.of_update hupd (Or.inl hE) with hΩ | hsym
        · exact hΩ
        · simp [Val.treeSum, fLoanShr] at hsym
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with ((hold | rfl) | rfl) | rfl
        · rcases State.AnyValTree.of_update hupd (Or.inr ⟨B, hold, w, hw, hpos⟩) with hΩ | hsym
          · exact hΩ
          · simp [Val.treeSum, fLoanShr] at hsym
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> simp [Val.treeSum, fLoanShr] at hpos
        · simp at hw
        · simp only [List.mem_flatMap] at hw
          obtain ⟨A', hA', hw'⟩ := hw
          exact State.AnyValTree.of_lookup hlook (by
            have hp := ToAbs.treeSum_pos_imp (fun _ => rfl) htoAbs hA' hw' hpos
            simp only [Val.treeSum] at ⊢; omega)
    have hne : ℓ ≠ ℓ_pp := fun heq => hfreshLoan (heq ▸ State.containsLoan_of_containsLoanShr hshr_l)
    have hbeq : (ℓ == ℓ_pp) = Bool.false := beq_false_of_ne hne
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
      rcases h with hE | ⟨B, hB, w, hw, hpos⟩
      · rcases State.AnyValTree.of_update hupd (Or.inl hE) with hΩ | hsym
        · exact hΩ
        · simp [Val.treeSum, fLoanMut] at hsym
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with ((hold | rfl) | rfl) | rfl
        · rcases State.AnyValTree.of_update hupd (Or.inr ⟨B, hold, w, hw, hpos⟩) with hΩ | hsym
          · exact hΩ
          · simp [Val.treeSum, fLoanMut] at hsym
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl <;> simp [Val.treeSum, fLoanMut, hbeq] at hpos
        · simp at hw
        · simp only [List.mem_flatMap] at hw
          obtain ⟨A', hA', hw'⟩ := hw
          exact State.AnyValTree.of_lookup hlook (by
            have hp := ToAbs.treeSum_pos_imp (fun _ => rfl) htoAbs hA' hw' hpos
            simp only [Val.treeSum] at ⊢; omega)
    · rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
      rcases h with hE | ⟨B, hB, w, hw, hpos⟩
      · rcases State.AnyValTree.of_update hupd (Or.inl hE) with hΩ | hsym
        · exact hΩ
        · simp [Val.treeSum, fBorMut, hbeq] at hsym
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with ((hold | rfl) | rfl) | rfl
        · rcases State.AnyValTree.of_update hupd (Or.inr ⟨B, hold, w, hw, hpos⟩) with hΩ | hsym
          · exact hΩ
          · simp [Val.treeSum, fBorMut, hbeq] at hsym
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · simp only [Val.treeSum, fBorMut, Nat.add_zero] at hpos
            exact State.AnyValTree.of_lookup hlook (by simp only [Val.treeSum, fBorMut]; omega)
          · simp [Val.treeSum, fBorMut] at hpos
        · simp at hw
        · simp only [List.mem_flatMap] at hw
          obtain ⟨A', hA', hw'⟩ := hw
          exact State.AnyValTree.of_lookup hlook (by
            have hp := ToAbs.treeSum_pos_imp (fun _ => rfl) htoAbs hA' hw' hpos
            simp only [Val.treeSum] at ⊢; omega)
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd | dropStaticShr hlook hnb hna _ _ _ hupd =>
    exact (dropStaticBor_preserves_baseWF hlook hnb hna hupd).2.1 hno
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact (dropStaticLoanMut_preserves_baseWF hA hvals huniq).2.1 hno
  | introEmptyAbs hfresh _ =>
    exact (introEmptyAbs_preserves_baseWF hfresh).2.1 hno

private theorem atMostOneOf_of_substSymB_le {cnt₁ cnt₂ : Val → Nat} {Ω : State}
    {σ_new σ_old : SymId}
    (hamo : AtMostOneOf cnt₂ Ω)
    (henv_le : ∀ id v, Ω id = some v → cnt₁ (v.substSymB σ_new σ_old) ≤ cnt₂ v)
    (habs_le : ∀ A ∈ Ω.abs, ∀ v ∈ A.vals, cnt₁ (v.substSymB σ_new σ_old) ≤ cnt₂ v) :
    AtMostOneOf cnt₁ (Ω.substSymB σ_new σ_old) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have hsum_le : absSumCnt cnt₁ (Ω.substSymB σ_new σ_old).abs ≤ absSumCnt cnt₂ Ω.abs := by
    change absSumCnt cnt₁ (Ω.abs.map (RegionAbs.substSymB σ_new σ_old)) ≤ absSumCnt cnt₂ Ω.abs
    generalize Ω.abs = As at habs_le ⊢
    induction As with
    | nil => simp [absSumCnt]
    | cons A As ih =>
      simp only [List.map_cons, absSumCnt_cons]
      have hA : listSumCnt cnt₁ (A.substSymB σ_new σ_old).vals ≤ listSumCnt cnt₂ A.vals := by
        change listSumCnt cnt₁ (A.vals.map (Val.substSymB σ_new σ_old)) ≤ listSumCnt cnt₂ A.vals
        have hmem := habs_le A (List.mem_cons_self ..)
        generalize A.vals = vs at hmem ⊢
        induction vs with
        | nil => simp [listSumCnt]
        | cons u us ihu =>
          simp only [List.map_cons, listSumCnt_cons]
          have h1 := hmem u (List.mem_cons_self ..)
          have h2 := ihu (fun w hw => hmem w (List.mem_cons_of_mem _ hw))
          omega
      have hAs := ih (fun B hB => habs_le B (List.mem_cons_of_mem _ hB))
      omega
  refine ⟨?_, ?_, Nat.le_trans hsum_le habs, ?_⟩
  · intro id v hg
    rw [State.substSymB_apply] at hg
    obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.mp hg
    exact Nat.le_trans (henv_le id v₀ hv₀) (hcnt id v₀ hv₀)
  · intro id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁
    rw [State.substSymB_apply] at h₁ h₂
    obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
    have hle₁ := henv_le id₁ u₁ hu₁
    have hle₂ := henv_le id₂ u₂ hu₂
    have hz₂ := hpair id₁ id₂ u₁ u₂ hne hu₁ hu₂ (by omega)
    omega
  · rintro ⟨⟨id, v, hg, hp⟩, ha⟩
    rw [State.substSymB_apply] at hg
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
    have hle := henv_le id u hu
    exact hcross ⟨⟨id, u, hu, by omega⟩, by omega⟩

/-- `StateRelCore` preserves `State.UniqueSym` across all constructors. -/
theorem StateRelCoreI.preserves_uniqueSym {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (huniqSym : Ω_l.UniqueSym) : Ω_r.UniqueSym := by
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
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ _ _ =>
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
  | mergeAbsWaits hA₀ hA₁ hne hmerge _ _ _ _ _ _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact atMostOneOf_mergeAbsWaits ((atMostOneSym_iff).mp (huniqSym σ')) hA₀ hA₁ hne hmerge
  | mergeParentChildWaits hA₀ hA₁ hne _ _ _ _ hmerge _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact atMostOneOf_mergeParentChildWaits ((atMostOneSym_iff).mp (huniqSym σ')) hA₀ hA₁ hne hmerge
  | absTaintNoPureShr _ _ _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact atMostOneOf_updateAbsNoPureShr ((atMostOneSym_iff).mp (huniqSym σ')) _ _
  | @clearAbs Ω_l A _ _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    have hle := absSumCnt_removeAbs_le (Val.countSym σ') Ω_l.abs A.absId
    exact ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
  | freshMutLoan hlook _ hupd hfreshAnon _ _ hnotInAbs _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_move_to_set (valStepAdditive_countSym σ')
      hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl hfreshAnon (Nat.le_refl _)
  | freshSharedLoan hlook _ hupd _ huniq _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le (valStepAdditive_countSym σ')
      hlook hupd huniq (Nat.le_refl _)
  | reborrowMutBorrow hlook _ hupd hfreshAnon _ huniq _ =>
    intro σ'
    rw [atMostOneSym_iff]
    have h₁ := ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le (valStepAdditive_countSym σ')
      hlook hupd huniq (Nat.le_refl _)
    exact h₁.of_set_zero hfreshAnon rfl
  | freshSharedBorrow _ hfreshAnon _ =>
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
  | absEndSharedLoan _ hlook _ hupd _ huniq _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le (valStepAdditive_countSym σ')
      hlook hupd huniq (Nat.le_refl _)
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf hA hvals _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ')
      (pre ++ [.borrowShr ℓ τ₁] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countSym σ') A.vals =
        listSumCnt (Val.countSym σ') pre + listSumCnt (Val.countSym σ') suf := by
      simp [hvals, listSumCnt, Val.countSym]
    have hnew_sum : listSumCnt (Val.countSym σ') (pre ++ [.borrowShr ℓ τ₁] ++ suf) =
        listSumCnt (Val.countSym σ') pre + listSumCnt (Val.countSym σ') suf := by
      simp [listSumCnt, Val.countSym]
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).abs ≤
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
  | @absEndSharedLoanDrop Ω_l A ℓ v pre suf hA hvals _ _ _ huniq _ =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ') (pre ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countSym σ') A.vals =
        listSumCnt (Val.countSym σ') pre + (Val.loanShr ℓ v).countSym σ' + listSumCnt (Val.countSym σ') suf := by
      simp [hvals, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countSym σ') (pre ++ suf) =
        listSumCnt (Val.countSym σ') pre + listSumCnt (Val.countSym σ') suf :=
      listSumCnt_append _ _ _
    have hle : absSumCnt (Val.countSym σ') (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs ≤
        absSumCnt (Val.countSym σ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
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
  | @absClearSymB Ω_l A σ τ pre suf hA hvals huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    rcases (atMostOneSym_iff).mp (huniqSym σ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countSym σ') (pre ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countSym σ') A.vals =
        listSumCnt (Val.countSym σ') pre + (Val.symB σ τ).countSym σ' + listSumCnt (Val.countSym σ') suf := by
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
      have hf := val_containsSym_false_of_isAnonClearable hclear σ'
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
  | @absPermProjs Ω_l A projs' _ _ _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_updateAbsProjs _ _
  | splitProjLoans _ _ _ _ _ _ _ _ _ _ _ | splitProjBorrows _ _ _ _ _ _ _ _ _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_updateAbsProjs _ _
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
  | botCongr hlook hupd _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le (valStepAdditive_countSym σ')
      hlook hupd huniq (Nat.zero_le _)
  | borrowCongr hv hlook hupd _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff).mp (huniqSym σ')).of_update_le (valStepAdditive_countSym σ')
      hlook hupd huniq (by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Nat.zero_le _)
  | @toSymbolicWithBorrows Ω_l Ω_mid h v σ τ absId _ As hlook _ _ _ _ _ _ hfreshSym _ hupd htoAbs _ _ huniq =>
    intro σ'
    rw [atMostOneSym_iff]
    have hadd := valStepAdditive_countSym σ'
    have hA_le : listSumCnt (Val.countSym σ') (As.flatMap RegionAbs.vals) ≤ v.countSym σ' := by
      have hflat : ∀ Xs : List RegionAbs,
          listSumCnt (Val.countSym σ') (Xs.flatMap RegionAbs.vals) = absSumCnt (Val.countSym σ') Xs := by
        intro Xs; induction Xs with
        | nil => simp [listSumCnt, absSumCnt]
        | cons B Bs ihB => simp [List.flatMap_cons, listSumCnt_append, absSumCnt_cons, ihB]
      rw [hflat]
      exact toAbs_absSumCnt_le hadd (fun _ _ => Nat.le_refl _) htoAbs (fun _ _ => Nat.zero_le _)
    by_cases hEq : σ' = σ
    · subst hEq
      have hz := isZeroOf_countSym_of_freshSym hfreshSym
      have hv_z : v.countSym σ' = 0 := Classical.byContradiction fun hnz =>
        IsZeroOf.not_of_lookup_pos hadd.toHoleAdditive hlook huniq (Nat.pos_of_ne_zero hnz) hz
      have h₁ := AtMostOneOf.of_zero_update hadd hz hlook hupd huniq (by simp [Val.countSym])
      exact h₁.of_pushAbs_zero (by change listSumCnt (Val.countSym σ') (As.flatMap RegionAbs.vals) = 0; omega)
    · have hamo := (atMostOneSym_iff).mp (huniqSym σ')
      have hzero : (Val.symB σ τ).countSym σ' = 0 := by simp [Val.countSym, hEq]
      cases hcv : v.countSym σ' with
      | zero =>
        have h₁ := hamo.of_update_le hadd hlook hupd huniq (by omega)
        exact h₁.of_pushAbs_zero (by change listSumCnt (Val.countSym σ') (As.flatMap RegionAbs.vals) = 0; omega)
      | succ n =>
        obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq (by omega) hzero
        exact AtMostOneOf.of_zero_pushAbs hz₁ (by change listSumCnt (Val.countSym σ') (As.flatMap RegionAbs.vals) ≤ 1; omega)
  | @substSymB Ω_l σ_new σ_old _ hfresh =>
    intro σ'
    rw [atMostOneSym_iff]
    by_cases hEq : σ' = σ_new
    · subst hEq
      have hz := isZeroOf_countSym_of_freshSym hfresh
      have hle : ∀ u : Val, u.countSym σ' = 0 →
          (u.substSymB σ' σ_old).countSym σ' ≤ u.countSym σ_old := by
        intro u hu
        induction u with
        | sym σ'' _ =>
          simp only [Val.substSymB, Val.countSym] at hu ⊢
          split at hu <;> simp_all
        | symB σ'' _ =>
          simp only [Val.substSymB, Val.countSym] at hu ⊢
          by_cases h₁ : σ'' = σ_old
          · subst h₁; simp
          · have hb : (σ'' == σ_old) = Bool.false := beq_false_of_ne h₁
            by_cases h₂ : σ' = σ''
            · subst h₂; simp at hu
            · simp [hb, beq_false_of_ne h₂]
        | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
          simp [Val.substSymB, Val.countSym]
        | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
          exact ih hu
        | pair _ _ ih₀ ih₁ =>
          simp only [Val.countSym, Val.substSymB] at hu ⊢
          have := ih₀ (by omega); have := ih₁ (by omega); omega
      refine atMostOneOf_of_substSymB_le ((atMostOneSym_iff).mp (huniqSym σ_old))
        (fun id v hg => hle v (hz.1 id v hg))
        (fun A hA v hv => ?_)
      have hAs : ∀ Xs : List RegionAbs, absSumCnt (Val.countSym σ') Xs = 0 →
          ∀ B ∈ Xs, ∀ w ∈ B.vals, w.countSym σ' = 0 := by
        intro Xs h0 B hB w hw; induction Xs with
        | nil => cases hB
        | cons C Cs ih =>
          simp only [absSumCnt_cons] at h0
          rcases List.mem_cons.mp hB with rfl | hB'
          · have hvs : ∀ vs, listSumCnt (Val.countSym σ') vs = 0 → ∀ z ∈ vs, z.countSym σ' = 0 := by
              intro vs hv0 z hz_m; induction vs with
              | nil => cases hz_m
              | cons x xs ihx =>
                simp only [listSumCnt_cons] at hv0
                rcases List.mem_cons.mp hz_m with rfl | hxm
                · omega
                · exact ihx (by omega) hxm
            exact hvs B.vals (by omega) w hw
          · exact ih (by omega) hB'
      exact hle v (hAs Ω_l.abs hz.2 A hA v hv)
    · have hle : ∀ u : Val, (u.substSymB σ_new σ_old).countSym σ' ≤ u.countSym σ' := by
        intro u
        induction u with
        | symB σ'' _ =>
          simp only [Val.substSymB, Val.countSym]
          split <;> simp [beq_false_of_ne hEq]
        | _ => simp_all [Val.substSymB, Val.countSym]; try omega
      exact atMostOneOf_of_substSymB_le ((atMostOneSym_iff).mp (huniqSym σ'))
        (fun _ v _ => hle v) (fun _ _ v _ => hle v)
  | @joinNestedMutBor Ω_l Ω_mid h ℓ₀ ℓ_pp v₀ σ_pp τ_in _ _ _ _ As
      hlook _ _ _ _ _ _ hfreshSym hupd htoAbs _ _ _ _ _ _ _ _ huniq _ _ _ _ =>
    intro σ'
    rw [atMostOneSym_iff]
    have hadd := valStepAdditive_countSym σ'
    have hA_le : listSumCnt (Val.countSym σ') (As.flatMap RegionAbs.vals) ≤ v₀.countSym σ' := by
      rw [listSumCnt_flatMap_eq]
      exact toAbs_absSumCnt_le hadd (fun _ _ => Nat.le_refl _) htoAbs (fun _ _ => Nat.zero_le _)
    have hv₀_eq : (Val.borrowMut ℓ₀ v₀).countSym σ' = v₀.countSym σ' := rfl
    have hw_eq : (Val.borrowMut ℓ_pp (.symB σ_pp τ_in)).countSym σ' = if σ' == σ_pp then 1 else 0 := by
      simp [Val.countSym]
    by_cases hEq : σ' = σ_pp
    · subst hEq
      have hz := isZeroOf_countSym_of_freshSym hfreshSym
      have hu_z : (Val.borrowMut ℓ₀ v₀).countSym σ' = 0 := Classical.byContradiction fun hnz =>
        IsZeroOf.not_of_lookup_pos hadd.toHoleAdditive hlook huniq (Nat.pos_of_ne_zero hnz) hz
      have h₁ := AtMostOneOf.of_zero_update hadd hz hlook hupd huniq (by simp [Val.countSym])
      exact ((h₁.of_pushAbs_zero (by simp [listSumCnt, Val.countSym])).of_pushAbs_zero
        (by simp [listSumCnt])).of_pushAbs_zero (by change listSumCnt (Val.countSym σ') (As.flatMap RegionAbs.vals) = 0; omega)
    · have hamo := (atMostOneSym_iff).mp (huniqSym σ')
      have hzero : (Val.borrowMut ℓ_pp (.symB σ_pp τ_in)).countSym σ' = 0 := by
        simp [Val.countSym, hEq]
      cases hcv : v₀.countSym σ' with
      | zero =>
        have h₁ := hamo.of_update_le hadd hlook hupd huniq (by omega)
        exact ((h₁.of_pushAbs_zero (by simp [listSumCnt, Val.countSym])).of_pushAbs_zero
          (by simp [listSumCnt])).of_pushAbs_zero (by change listSumCnt (Val.countSym σ') (As.flatMap RegionAbs.vals) = 0; omega)
      | succ n =>
        obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq (by omega) hzero
        exact AtMostOneOf.of_zero_pushAbs
          ((hz₁.of_pushAbs_zero (by simp [listSumCnt, Val.countSym])).of_pushAbs_zero (by simp [listSumCnt]))
          (by change listSumCnt (Val.countSym σ') (As.flatMap RegionAbs.vals) ≤ 1; omega)
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd | dropStaticShr hlook hnb hna _ _ _ hupd =>
    exact (dropStaticBor_preserves_baseWF hlook hnb hna hupd).2.2.1 huniqSym
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact (dropStaticLoanMut_preserves_baseWF hA hvals huniq).2.2.1 huniqSym
  | introEmptyAbs hfresh _ =>
    exact (introEmptyAbs_preserves_baseWF hfresh).2.2.1 huniqSym

/-- `StateRelCore` preserves `State.UniqueLoanMut` across all constructors. -/
theorem StateRelCoreI.preserves_uniqueLoanMut {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (huniqMut : Ω_l.UniqueLoanMut) : Ω_r.UniqueLoanMut := by
  induction hrel with
  | refl _ => exact huniqMut
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ huniqMut)
  | toSymbolic hlook _ _ hupd _ _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (Nat.zero_le _)
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ _ _ =>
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
  | mergeAbsWaits hA₀ hA₁ hne hmerge _ _ _ _ _ _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact atMostOneOf_mergeAbsWaits ((atMostOneLoanMut_iff).mp (huniqMut ℓ')) hA₀ hA₁ hne hmerge
  | mergeParentChildWaits hA₀ hA₁ hne _ _ _ _ hmerge _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact atMostOneOf_mergeParentChildWaits ((atMostOneLoanMut_iff).mp (huniqMut ℓ')) hA₀ hA₁ hne hmerge
  | absTaintNoPureShr _ _ _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact atMostOneOf_updateAbsNoPureShr ((atMostOneLoanMut_iff).mp (huniqMut ℓ')) _ _
  | @clearAbs Ω_l A _ _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    have hle := absSumCnt_removeAbs_le (Val.countLoanMut ℓ') Ω_l.abs A.absId
    exact ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u hlook hfreshLoan hupd hfreshAnon _ _ hnotInAbs _ =>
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
  | freshSharedLoan hlook _ hupd _ huniq _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (Nat.le_refl _)
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon _ huniq _ =>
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
  | freshSharedBorrow _ hfreshAnon _ =>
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
  | absEndSharedLoan _ hlook _ hupd _ huniq _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (Nat.le_refl _)
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf hA hvals _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ')
      (pre ++ [.borrowShr ℓ τ₁] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countLoanMut ℓ') A.vals =
        listSumCnt (Val.countLoanMut ℓ') pre + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [hvals, listSumCnt, Val.countLoanMut]
    have hnew_sum : listSumCnt (Val.countLoanMut ℓ') (pre ++ [.borrowShr ℓ τ₁] ++ suf) =
        listSumCnt (Val.countLoanMut ℓ') pre + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [listSumCnt, Val.countLoanMut]
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).abs ≤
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
  | @absEndSharedLoanDrop Ω_l A ℓ v pre suf hA hvals _ _ _ huniq _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ') (pre ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countLoanMut ℓ') A.vals =
        listSumCnt (Val.countLoanMut ℓ') pre + (Val.loanShr ℓ v).countLoanMut ℓ' + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [hvals, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countLoanMut ℓ') (pre ++ suf) =
        listSumCnt (Val.countLoanMut ℓ') pre + listSumCnt (Val.countLoanMut ℓ') suf :=
      listSumCnt_append _ _ _
    have hle : absSumCnt (Val.countLoanMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs ≤
        absSumCnt (Val.countLoanMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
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
  | @absClearSymB Ω_l A σ τ pre suf hA hvals huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    rcases (atMostOneLoanMut_iff).mp (huniqMut ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countLoanMut ℓ') (pre ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countLoanMut ℓ') A.vals =
        listSumCnt (Val.countLoanMut ℓ') pre + listSumCnt (Val.countLoanMut ℓ') suf := by
      simp [hvals, listSumCnt, Val.countLoanMut]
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
      have hf := val_containsLoan_false_of_isAnonClearable hclear ℓ'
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
  | @absPermProjs Ω_l A projs' _ _ _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_updateAbsProjs _ _
  | splitProjLoans _ _ _ _ _ _ _ _ _ _ _ | splitProjBorrows _ _ _ _ _ _ _ _ _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_updateAbsProjs _ _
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
  | botCongr hlook hupd _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (Nat.zero_le _)
  | borrowCongr hv hlook hupd _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (huniqMut ℓ')).of_update_le (valStepAdditive_countLoanMut ℓ')
      hlook hupd huniq (by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Nat.zero_le _)
  | @toSymbolicWithBorrows Ω_l Ω_mid h v σ τ absId _ As hlook _ _ _ _ _ _ _ _ hupd htoAbs _ _ huniq =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hadd := valStepAdditive_countLoanMut ℓ'
    have hA_le : listSumCnt (Val.countLoanMut ℓ') (As.flatMap RegionAbs.vals) ≤ v.countLoanMut ℓ' := by
      have hflat : ∀ Xs : List RegionAbs,
          listSumCnt (Val.countLoanMut ℓ') (Xs.flatMap RegionAbs.vals) = absSumCnt (Val.countLoanMut ℓ') Xs := by
        intro Xs; induction Xs with
        | nil => simp [listSumCnt, absSumCnt]
        | cons B Bs ihB => simp [List.flatMap_cons, listSumCnt_append, absSumCnt_cons, ihB]
      rw [hflat]
      exact toAbs_absSumCnt_le hadd (fun _ _ => Nat.le_refl _) htoAbs (fun _ _ => Nat.zero_le _)
    have hamo := (atMostOneLoanMut_iff).mp (huniqMut ℓ')
    cases hcv : v.countLoanMut ℓ' with
    | zero =>
      have h₁ := hamo.of_update_le hadd hlook hupd huniq (by simp [Val.countLoanMut, hcv])
      exact h₁.of_pushAbs_zero (by change listSumCnt (Val.countLoanMut ℓ') (As.flatMap RegionAbs.vals) = 0; omega)
    | succ n =>
      obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq (by omega) rfl
      exact AtMostOneOf.of_zero_pushAbs hz₁ (by change listSumCnt (Val.countLoanMut ℓ') (As.flatMap RegionAbs.vals) ≤ 1; omega)
  | @substSymB Ω_l σ_new σ_old _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have heq : ∀ u : Val, (u.substSymB σ_new σ_old).countLoanMut ℓ' = u.countLoanMut ℓ' :=
      fun u => by induction u <;> simp_all [Val.substSymB, Val.countLoanMut]
    exact atMostOneOf_of_substSymB_le ((atMostOneLoanMut_iff).mp (huniqMut ℓ'))
      (fun _ v _ => Nat.le_of_eq (heq v)) (fun _ _ v _ => Nat.le_of_eq (heq v))
  | @joinNestedMutBor Ω_l Ω_mid h ℓ₀ ℓ_pp v₀ σ_pp τ_in _ _ _ _ As
      hlook _ _ _ _ _ hfreshLoan _ hupd htoAbs _ _ _ _ _ _ _ _ huniq _ _ _ _ =>
    intro ℓ'
    rw [atMostOneLoanMut_iff]
    have hadd := valStepAdditive_countLoanMut ℓ'
    have hA_le : listSumCnt (Val.countLoanMut ℓ') (As.flatMap RegionAbs.vals) ≤ v₀.countLoanMut ℓ' := by
      rw [listSumCnt_flatMap_eq]
      exact toAbs_absSumCnt_le hadd (fun _ _ => Nat.le_refl _) htoAbs (fun _ _ => Nat.zero_le _)
    have hv₀_eq : (Val.borrowMut ℓ₀ v₀).countLoanMut ℓ' = v₀.countLoanMut ℓ' := rfl
    have hw_zero : (Val.borrowMut ℓ_pp (.symB σ_pp τ_in)).countLoanMut ℓ' = 0 := rfl
    by_cases hEq : ℓ' = ℓ_pp
    · subst hEq
      have hz := isZeroOf_countLoanMut_of_freshLoan hfreshLoan
      have hu_z : (Val.borrowMut ℓ₀ v₀).countLoanMut ℓ' = 0 := Classical.byContradiction fun hnz =>
        IsZeroOf.not_of_lookup_pos hadd.toHoleAdditive hlook huniq (Nat.pos_of_ne_zero hnz) hz
      have h₁ := hz.of_update_zero hadd hlook hupd huniq hw_zero
      refine ((AtMostOneOf.of_zero_pushAbs h₁ ?_).of_pushAbs_zero ?_).of_pushAbs_zero ?_
      · simp [listSumCnt, Val.countLoanMut]
      · simp [listSumCnt]
      · change listSumCnt (Val.countLoanMut ℓ') (As.flatMap RegionAbs.vals) = 0; omega
    · have hamo := (atMostOneLoanMut_iff).mp (huniqMut ℓ')
      have houter_z : listSumCnt (Val.countLoanMut ℓ') [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in] = 0 := by
        simp [listSumCnt, Val.countLoanMut, beq_false_of_ne hEq]
      cases hcv : v₀.countLoanMut ℓ' with
      | zero =>
        have h₁ := hamo.of_update_le hadd hlook hupd huniq (by omega)
        exact ((h₁.of_pushAbs_zero houter_z).of_pushAbs_zero (by simp [listSumCnt])).of_pushAbs_zero
          (by change listSumCnt (Val.countLoanMut ℓ') (As.flatMap RegionAbs.vals) = 0; omega)
      | succ n =>
        obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq (by omega) hw_zero
        exact AtMostOneOf.of_zero_pushAbs
          ((hz₁.of_pushAbs_zero houter_z).of_pushAbs_zero (by simp [listSumCnt]))
          (by change listSumCnt (Val.countLoanMut ℓ') (As.flatMap RegionAbs.vals) ≤ 1; omega)
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd | dropStaticShr hlook hnb hna _ _ _ hupd =>
    exact (dropStaticBor_preserves_baseWF hlook hnb hna hupd).2.2.2.1 huniqMut
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact (dropStaticLoanMut_preserves_baseWF hA hvals huniq).2.2.2.1 huniqMut
  | introEmptyAbs hfresh _ =>
    exact (introEmptyAbs_preserves_baseWF hfresh).2.2.2.1 huniqMut

/-- `StateRelCore` preserves `State.UniqueBorrowMut` across all constructors. -/
theorem StateRelCoreI.preserves_uniqueBorrowMut {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (huniqBorrow : Ω_l.UniqueBorrowMut) : Ω_r.UniqueBorrowMut := by
  induction hrel with
  | refl _ => exact huniqBorrow
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ huniqBorrow)
  | toSymbolic hlook _ _ hupd _ _ huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_update_le (valStepAdditive_countBorrowMut ℓ')
      hlook hupd huniq (Nat.zero_le _)
  | moveValue hlook _ _ hnotInAbs hupd hfresh _ _ _ =>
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
  | mergeAbsWaits hA₀ hA₁ hne hmerge _ _ _ _ _ _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact atMostOneOf_mergeAbsWaits ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')) hA₀ hA₁ hne hmerge
  | mergeParentChildWaits hA₀ hA₁ hne _ _ _ _ hmerge _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact atMostOneOf_mergeParentChildWaits ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')) hA₀ hA₁ hne hmerge
  | absTaintNoPureShr _ _ _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact atMostOneOf_updateAbsNoPureShr ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')) _ _
  | @clearAbs Ω_l A _ _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    have hle := absSumCnt_removeAbs_le (Val.countBorrowMut ℓ') Ω_l.abs A.absId
    exact ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
  | @freshMutLoan Ω_l Ω₁ h v ℓ τ u hlook hfreshLoan hupd hfreshAnon _ _ hnotInAbs _ =>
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
  | freshSharedLoan hlook _ hupd _ huniq _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_update_le (valStepAdditive_countBorrowMut ℓ')
      hlook hupd huniq (Nat.le_refl _)
  | @reborrowMutBorrow Ω_l Ω₁ h ℓ₀ ℓ₁ v τ u hlook hfreshLoan hupd hfreshAnon _ huniq _ =>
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
  | freshSharedBorrow _ hfreshAnon _ =>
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
  | absEndSharedLoan _ hlook _ hupd _ huniq _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_update_le (valStepAdditive_countBorrowMut ℓ')
      hlook hupd huniq (Nat.le_refl _)
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf hA hvals _ huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countBorrowMut ℓ')
      (pre ++ [.borrowShr ℓ τ₁] ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countBorrowMut ℓ') A.vals =
        listSumCnt (Val.countBorrowMut ℓ') pre + listSumCnt (Val.countBorrowMut ℓ') suf := by
      simp [hvals, listSumCnt, Val.countBorrowMut]
    have hnew_sum : listSumCnt (Val.countBorrowMut ℓ') (pre ++ [.borrowShr ℓ τ₁] ++ suf) =
        listSumCnt (Val.countBorrowMut ℓ') pre + listSumCnt (Val.countBorrowMut ℓ') suf := by
      simp [listSumCnt, Val.countBorrowMut]
    have hle : absSumCnt (Val.countBorrowMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)).abs ≤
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
  | @absEndSharedLoanDrop Ω_l A ℓ v pre suf hA hvals _ _ _ huniq _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countBorrowMut ℓ') (pre ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countBorrowMut ℓ') A.vals =
        listSumCnt (Val.countBorrowMut ℓ') pre + (Val.loanShr ℓ v).countBorrowMut ℓ' + listSumCnt (Val.countBorrowMut ℓ') suf := by
      simp [hvals, listSumCnt, Nat.add_assoc]
    have hnew_sum : listSumCnt (Val.countBorrowMut ℓ') (pre ++ suf) =
        listSumCnt (Val.countBorrowMut ℓ') pre + listSumCnt (Val.countBorrowMut ℓ') suf :=
      listSumCnt_append _ _ _
    have hle : absSumCnt (Val.countBorrowMut ℓ') (Ω_l.updateAbsVals A.absId (pre ++ suf)).abs ≤
        absSumCnt (Val.countBorrowMut ℓ') Ω_l.abs := by
      simp only [State.updateAbsVals]; omega
    exact ⟨hcnt, hpair, by omega, fun ⟨he, ha⟩ => hcross ⟨he, by omega⟩⟩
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
  | @absClearSymB Ω_l A σ τ pre suf hA hvals huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    rcases (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ') with ⟨hcnt, hpair, habs, hcross⟩
    obtain ⟨_, heq⟩ := absSumCnt_updateAbsVals_eq (Val.countBorrowMut ℓ') (pre ++ suf) hA huniq
    have hA_sum : listSumCnt (Val.countBorrowMut ℓ') A.vals =
        listSumCnt (Val.countBorrowMut ℓ') pre + listSumCnt (Val.countBorrowMut ℓ') suf := by
      simp [hvals, listSumCnt, Val.countBorrowMut]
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
      have hf := val_containsLoan_false_of_isAnonClearable hclear ℓ'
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
  | @absPermProjs Ω_l A projs' _ _ _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_updateAbsProjs _ _
  | splitProjLoans _ _ _ _ _ _ _ _ _ _ _ | splitProjBorrows _ _ _ _ _ _ _ _ _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_updateAbsProjs _ _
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
  | botCongr hlook hupd _ huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_update_le (valStepAdditive_countBorrowMut ℓ')
      hlook hupd huniq (Nat.zero_le _)
  | borrowCongr hv hlook hupd _ huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')).of_update_le (valStepAdditive_countBorrowMut ℓ')
      hlook hupd huniq (by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Nat.zero_le _)
  | @toSymbolicWithBorrows Ω_l Ω_mid h v σ τ absId _ As hlook _ _ _ _ _ _ _ _ hupd htoAbs _ _ huniq =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    have hadd := valStepAdditive_countBorrowMut ℓ'
    have hA_le : listSumCnt (Val.countBorrowMut ℓ') (As.flatMap RegionAbs.vals) ≤ v.countBorrowMut ℓ' := by
      have hflat : ∀ Xs : List RegionAbs,
          listSumCnt (Val.countBorrowMut ℓ') (Xs.flatMap RegionAbs.vals) = absSumCnt (Val.countBorrowMut ℓ') Xs := by
        intro Xs; induction Xs with
        | nil => simp [listSumCnt, absSumCnt]
        | cons B Bs ihB => simp [List.flatMap_cons, listSumCnt_append, absSumCnt_cons, ihB]
      rw [hflat]
      exact toAbs_absSumCnt_le hadd (fun _ _ => Nat.le_refl _) htoAbs (fun _ _ => Nat.zero_le _)
    have hamo := (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')
    cases hcv : v.countBorrowMut ℓ' with
    | zero =>
      have h₁ := hamo.of_update_le hadd hlook hupd huniq (by simp [Val.countBorrowMut, hcv])
      exact h₁.of_pushAbs_zero (by change listSumCnt (Val.countBorrowMut ℓ') (As.flatMap RegionAbs.vals) = 0; omega)
    | succ n =>
      obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq (by omega) rfl
      exact AtMostOneOf.of_zero_pushAbs hz₁ (by change listSumCnt (Val.countBorrowMut ℓ') (As.flatMap RegionAbs.vals) ≤ 1; omega)
  | @substSymB Ω_l σ_new σ_old _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    have heq : ∀ u : Val, (u.substSymB σ_new σ_old).countBorrowMut ℓ' = u.countBorrowMut ℓ' :=
      fun u => by induction u <;> simp_all [Val.substSymB, Val.countBorrowMut]
    exact atMostOneOf_of_substSymB_le ((atMostOneBorrowMut_iff).mp (huniqBorrow ℓ'))
      (fun _ v _ => Nat.le_of_eq (heq v)) (fun _ _ v _ => Nat.le_of_eq (heq v))
  | @joinNestedMutBor Ω_l Ω_mid h ℓ₀ ℓ_pp v₀ σ_pp τ_in _ _ _ _ As
      hlook _ _ _ _ _ hfreshLoan _ hupd htoAbs _ _ _ _ _ _ _ _ huniq _ _ _ _ =>
    intro ℓ'
    rw [atMostOneBorrowMut_iff]
    have hadd := valStepAdditive_countBorrowMut ℓ'
    have hA_le : listSumCnt (Val.countBorrowMut ℓ') (As.flatMap RegionAbs.vals) ≤ v₀.countBorrowMut ℓ' := by
      rw [listSumCnt_flatMap_eq]
      exact toAbs_absSumCnt_le hadd (fun _ _ => Nat.le_refl _) htoAbs (fun _ _ => Nat.zero_le _)
    have hne_pp0 : ℓ_pp ≠ ℓ₀ := fun heq => hfreshLoan (by
      subst heq; exact State.containsLoan_of_containsBorrowMut ((State.containsBorrowMut_iff_anyValTree _ _).mpr
        (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fBorMut]))))
    by_cases hEq : ℓ' = ℓ_pp
    · subst hEq
      have hz := isZeroOf_countBorrowMut_of_freshLoan hfreshLoan
      have hu_z : (Val.borrowMut ℓ₀ v₀).countBorrowMut ℓ' = 0 := Classical.byContradiction fun hnz =>
        IsZeroOf.not_of_lookup_pos hadd.toHoleAdditive hlook huniq (Nat.pos_of_ne_zero hnz) hz
      have hv_z : v₀.countBorrowMut ℓ' = 0 := by
        simp only [Val.countBorrowMut, beq_false_of_ne hne_pp0] at hu_z; omega
      have h₁ := AtMostOneOf.of_zero_update hadd hz hlook hupd huniq (by simp [Val.countBorrowMut])
      have houter_z : listSumCnt (Val.countBorrowMut ℓ') [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ' τ_in] = 0 := by
        simp [listSumCnt, Val.countBorrowMut, beq_false_of_ne hne_pp0]
      exact ((h₁.of_pushAbs_zero houter_z).of_pushAbs_zero (by simp [listSumCnt])).of_pushAbs_zero
        (by change listSumCnt (Val.countBorrowMut ℓ') (As.flatMap RegionAbs.vals) = 0; omega)
    · have hamo := (atMostOneBorrowMut_iff).mp (huniqBorrow ℓ')
      have hw_zero : (Val.borrowMut ℓ_pp (.symB σ_pp τ_in)).countBorrowMut ℓ' = 0 := by
        simp [Val.countBorrowMut, beq_false_of_ne hEq]
      by_cases hEq₀ : ℓ' = ℓ₀
      · subst hEq₀
        obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq
          (by simp [Val.countBorrowMut]) hw_zero
        have hv_z : v₀.countBorrowMut ℓ' = 0 := by
          simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte] at hu1; omega
        refine ((AtMostOneOf.of_zero_pushAbs hz₁ ?_).of_pushAbs_zero ?_).of_pushAbs_zero ?_
        · simp [listSumCnt, Val.countBorrowMut]
        · simp [listSumCnt]
        · change listSumCnt (Val.countBorrowMut ℓ') (As.flatMap RegionAbs.vals) = 0; omega
      · have houter_z : listSumCnt (Val.countBorrowMut ℓ') [.borrowMut ℓ₀ (.ignored τ_in), .loanMut ℓ_pp τ_in] = 0 := by
          simp [listSumCnt, Val.countBorrowMut, beq_false_of_ne hEq₀]
        have hu_eq : (Val.borrowMut ℓ₀ v₀).countBorrowMut ℓ' = v₀.countBorrowMut ℓ' := by
          simp [Val.countBorrowMut, beq_false_of_ne hEq₀]
        cases hcv : v₀.countBorrowMut ℓ' with
        | zero =>
          have h₁ := hamo.of_update_le hadd hlook hupd huniq (by omega)
          exact ((h₁.of_pushAbs_zero houter_z).of_pushAbs_zero (by simp [listSumCnt])).of_pushAbs_zero
            (by change listSumCnt (Val.countBorrowMut ℓ') (As.flatMap RegionAbs.vals) = 0; omega)
        | succ n =>
          obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hlook hupd huniq (by omega) hw_zero
          exact AtMostOneOf.of_zero_pushAbs
            ((hz₁.of_pushAbs_zero houter_z).of_pushAbs_zero (by simp [listSumCnt]))
            (by change listSumCnt (Val.countBorrowMut ℓ') (As.flatMap RegionAbs.vals) ≤ 1; omega)
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd | dropStaticShr hlook hnb hna _ _ _ hupd =>
    exact (dropStaticBor_preserves_baseWF hlook hnb hna hupd).2.2.2.2.1 huniqBorrow
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact (dropStaticLoanMut_preserves_baseWF hA hvals huniq).2.2.2.2.1 huniqBorrow
  | introEmptyAbs hfresh _ =>
    exact (introEmptyAbs_preserves_baseWF hfresh).2.2.2.2.1 huniqBorrow

theorem eq_of_find?_of_countP_le_one {As : List RegionAbs} {absId : AbsId} {A B : RegionAbs}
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

theorem State.AnyValTree.to_update {f : Val → Nat} {Ω Ω' : State} {h : Hole} {u w : Val}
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

theorem State.AnyValTree.to_update_le {f : Val → Nat} {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hle : u.treeSum f ≤ w.treeSum f)
    (hany : Ω.AnyValTree f) :
    Ω'.AnyValTree f := by
  rcases State.AnyValTree.to_update hlook hupd huniq hany with h' | hpos
  · exact h'
  · exact State.AnyValTree.of_lookup (State.lookup_of_update hupd) (by omega)

theorem StateRelCoreI.preserves_noStackedLoanShr {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (h : Ω_l.NoStackedLoanShr) : Ω_r.NoStackedLoanShr := by
  induction hrel with
  | refl => exact h
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | toSymbolic _ _ _ hupd _ _ _ =>
    exact h.of_update hupd rfl (Or.inl rfl)
  | moveValue hlook _ _ _ hupd _ _ _ _ =>
    exact (h.of_update hupd rfl (Or.inl rfl)).set _ (h.of_lookup hlook)
  | toAbs hlook hto _ _ =>
    exact (h.erase _).pushAbsList (hto.noStackedLoanShr (h.1 (.unnamed _) _ hlook))
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ _ hmerge _ _ _ _ _ =>
    exact ((h.removeAbs _).removeAbs _).pushAbs A
      (hmerge.noStackedLoanShr (h.2 A₀ (List.mem_of_find?_eq_some hA₀))
        (h.2 A₁ (List.mem_of_find?_eq_some hA₁)))
  | @mergeAbsWaits Ω_l A₀ A₁ A hA₀ hA₁ _ hmerge _ _ _ _ _ _ _ =>
    exact ((((h.removeAbs _).removeAbs _).rewriteWaitsOnAll _ _).rewriteWaitsOnAll _ _).pushAbs A
      (hmerge.noStackedLoanShr (h.2 A₀ (List.mem_of_find?_eq_some hA₀))
        (h.2 A₁ (List.mem_of_find?_eq_some hA₁)))
  | @mergeParentChildWaits Ω_l A₀ A₁ A' hA₀ hA₁ _ _ _ _ _ hmerge _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact (((((h.removeAbs _).removeAbs _).rewriteWaitsOnAll _ _).rewriteWaitsOnAll _ _).pushAbs
      { A' with edgeOutTys := A₀.edgeOutTys }
      (hmerge.noStackedLoanShr (h.2 A₀ (List.mem_of_find?_eq_some hA₀))
        (h.2 A₁ (List.mem_of_find?_eq_some hA₁))))
  | absTaintNoPureShr _ _ _ _ =>
    refine ⟨h.1, fun B hB v hv => ?_⟩
    obtain ⟨B₀, hB₀, hEq⟩ := List.mem_map.mp hB
    split at hEq <;> subst hEq <;> exact h.2 B₀ hB₀ v hv
  | clearAbs _ _ _ =>
    exact h.removeAbs _
  | freshMutLoan hlook _ hupd _ _ _ _ _ =>
    exact (h.of_update hupd rfl (Or.inl rfl)).set _ (by simpa [Val.noStackedLoanShr] using h.of_lookup hlook)
  | @freshSharedLoan Ω_l Ω_r h_l v ℓ hlook _ hupd hnotLoanShr _ hnotStepShr =>
    have hv_ns : v.noStackedLoanShr = Bool.true := h.of_lookup hlook
    have hv_out : v.outerLoanShr?.isNone = Bool.true :=
      Val.outerLoanShr?_isNone_iff.mpr hnotLoanShr
    exact h.of_update hupd (by simp [Val.noStackedLoanShr, hv_out, hv_ns]) (Or.inr hnotStepShr)
  | reborrowMutBorrow hlook _ hupd _ _ _ _ =>
    have hv_ns : (Val.borrowMut _ _).noStackedLoanShr = Bool.true := h.of_lookup hlook
    exact (h.of_update hupd hv_ns (Or.inl rfl)).set _ rfl
  | freshSharedBorrow _ _ _ =>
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
  | absEndSharedLoan _ hlook _ hupd _ _ _ =>
    have hl_ns := h.of_lookup hlook
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hl_ns
    exact h.of_update hupd hl_ns.2 (Or.inr (h.ne_step_loanShr_of_lookup_loanShr hlook))
  | @absEndDupSharedBorrow Ω_l A ℓ τ₁ τ₂ pre suf hA hvals _ _ =>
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
  | @absEndSharedLoanDrop Ω_l A _ _ pre suf hA hvals _ _ _ _ _ =>
    have hA_ns := h.2 A (List.mem_of_find?_eq_some hA)
    refine h.updateAbsVals A.absId _ ?_
    intro u hu
    rcases List.mem_append.mp hu with hp | hs
    · exact hA_ns u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp))
    · exact hA_ns u (by rw [hvals]; exact List.mem_append_right _ hs)
  | @absClearValue Ω_l A v pre suf hA _ hvals _ =>
    have hA_ns := h.2 A (List.mem_of_find?_eq_some hA)
    refine h.updateAbsVals A.absId _ ?_
    intro u hu
    rcases List.mem_append.mp hu with hp | hs
    · exact hA_ns u (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp))
    · exact hA_ns u (by rw [hvals]; exact List.mem_append_right _ hs)
  | @absClearSymB Ω_l A σ τ pre suf hA hvals _ =>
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
  | @anonValue Ω_l u v hfreshAnon hclear =>
    have hz_shr : ∀ ℓ, v.treeSum (fLoanShr ℓ) = 0 := by
      intro ℓ
      have hf := val_containsLoan_false_of_isAnonClearable hclear ℓ
      cases hs : v.containsLoanShr ℓ
      · cases ht : v.treeSum (fLoanShr ℓ) with
        | zero => rfl
        | succ _ => rw [(Val.containsLoanShr_iff_treeSum_pos ℓ v).mpr (by omega)] at hs; cases hs
      · rw [Val.containsLoan_of_containsLoanShr hs] at hf; cases hf
    exact h.set _ (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero hz_shr).2
  | @absPerm Ω_l A vals' hA hperm _ =>
    have hA_ns := h.2 A (List.mem_of_find?_eq_some hA)
    exact h.updateAbsVals A.absId vals' (fun u hu => hA_ns u (hperm.symm.subset hu))
  | @absPermProjs Ω_l A projs' _ _ _ _ =>
    exact h.updateAbsProjs A.absId projs'
  | splitProjLoans _ _ _ _ _ _ _ _ _ _ _ | splitProjBorrows _ _ _ _ _ _ _ _ _ _ =>
    exact h.updateAbsProjs _ _
  | substLoan _ _ =>
    exact h.substLoan _ _
  | botCongr _ hupd _ _ =>
    exact h.of_update hupd rfl (Or.inl rfl)
  | borrowCongr hv _ hupd _ _ =>
    exact h.of_update hupd (by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
      (Or.inl (by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl))
  | toSymbolicWithBorrows hlook _ _ _ _ _ _ _ _ hupd htoAbs _ _ _ =>
    refine (h.of_update hupd rfl (Or.inl rfl)).pushAbs _ ?_
    intro u hu
    simp only [List.mem_flatMap] at hu
    obtain ⟨A, hA, hu'⟩ := hu
    exact htoAbs.noStackedLoanShr (h.of_lookup hlook) A hA u hu'
  | substSymB _ _ =>
    exact h.substSymB _ _
  | joinNestedMutBor hlook _ _ _ _ _ _ _ hupd htoAbs _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have h₁ := h.of_update hupd rfl (Or.inl rfl)
    refine ((h₁.pushAbs _ ?_).pushAbs _ ?_).pushAbs _ ?_
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> rfl
    · intro _ hu; cases hu
    · intro u hu
      simp only [List.mem_flatMap] at hu
      obtain ⟨A, hA, hu'⟩ := hu
      have hns : (Val.borrowMut _ _).noStackedLoanShr = Bool.true := h.of_lookup hlook
      exact htoAbs.noStackedLoanShr hns A hA u hu'
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd | dropStaticShr hlook hnb hna _ _ _ hupd =>
    exact (dropStaticBor_preserves_baseWF hlook hnb hna hupd).2.2.2.2.2.1 h
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact (dropStaticLoanMut_preserves_baseWF hA hvals huniq).2.2.2.2.2.1 h
  | introEmptyAbs hfresh _ =>
    exact (introEmptyAbs_preserves_baseWF hfresh).2.2.2.2.2.1 h

theorem StateRelCoreI.preserves_envIsEnvVal {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (h : Ω_l.EnvIsEnvVal) : Ω_r.EnvIsEnvVal := by
  induction hrel with
  | refl => exact h
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)
  | toSymbolic _ _ _ hupd _ _ _ =>
    exact h.of_update hupd (fun _ => rfl)
  | moveValue hlook _ _ hnotInAbs hupd _ _ _ _ =>
    exact (h.of_update hupd (fun _ => rfl)).set _ (h.of_lookup hlook hnotInAbs)
  | toAbs =>
    exact (h.erase _).pushAbsList _
  | mergeAbs =>
    exact ((h.removeAbs _).removeAbs _).pushAbs _
  | mergeAbsWaits =>
    exact ((((h.removeAbs _).removeAbs _).rewriteWaitsOnAll _ _).rewriteWaitsOnAll _ _).pushAbs _
  | mergeParentChildWaits =>
    exact ((((h.removeAbs _).removeAbs _).rewriteWaitsOnAll _ _).rewriteWaitsOnAll _ _).pushAbs _
  | absTaintNoPureShr =>
    exact h
  | clearAbs =>
    exact h.removeAbs _
  | freshMutLoan hlook _ hupd _ _ _ hnotInAbs _ =>
    exact (h.of_update hupd (fun _ => rfl)).set _ (by simpa [Val.isEnvVal] using h.of_lookup hlook hnotInAbs)
  | freshSharedLoan hlook _ hupd _ _ _ _ =>
    exact h.of_update hupd (fun hna => by simpa [Val.isEnvVal] using h.of_lookup hlook hna)
  | reborrowMutBorrow hlook _ hupd _ _ _ _ =>
    exact (h.of_update hupd (fun hna => by simpa [Val.isEnvVal] using h.of_lookup hlook hna)).set _ rfl
  | freshSharedBorrow =>
    exact h.set _ rfl
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have h₁ := h.of_update hupd (fun _ => by simp [Val.isEnvVal, hpart.isEnvVal.2])
    exact (hrewSplits.preserves_envIsEnvVal (hrew.preserves_envIsEnvVal h₁)).pushAbs _
  | absEndSharedLoan hinAbs _ _ hupd _ _ _ =>
    exact h.of_update hupd (fun hna => by rw [hinAbs] at hna; cases hna)
  | absEndSharedLoanDrop =>
    exact h.updateAbsVals _ _
  | absEndDupSharedBorrow =>
    exact h.updateAbsVals _ _
  | reborrowSharedBorrow hlook hpart _ _ hupd hrew _ _ _ _ _ _ hrewSplits =>
    have h₁ := h.of_update hupd (fun _ => by simp [Val.isEnvVal, hpart.isEnvVal.1])
    exact (hrewSplits.preserves_envIsEnvVal (hrew.preserves_envIsEnvVal h₁)).pushAbs _
  | absClearValue =>
    exact h.updateAbsVals _ _
  | absClearSymB =>
    exact h.updateAbsVals _ _
  | absDeconstructPair =>
    exact h.updateAbsVals _ _
  | absDeconstructSum =>
    exact h.updateAbsVals _ _
  | anonValue _ hclear =>
    exact h.set _ (Val.isEnvVal_of_isAnonClearable hclear)
  | absPerm =>
    exact h.updateAbsVals _ _
  | absPermProjs | splitProjLoans | splitProjBorrows =>
    exact h.updateAbsProjs _ _
  | substLoan _ _ =>
    exact h.substLoan _ _
  | botCongr _ hupd _ _ =>
    exact h.of_update hupd (fun _ => rfl)
  | borrowCongr hv _ hupd _ _ =>
    exact h.of_update hupd (fun _ => by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
  | toSymbolicWithBorrows _ _ _ _ _ _ _ _ _ hupd _ _ _ _ =>
    exact (h.of_update hupd (fun _ => rfl)).pushAbs _
  | substSymB _ _ =>
    exact h.substSymB _ _
  | joinNestedMutBor _ _ _ _ _ _ _ _ hupd _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact (((h.of_update hupd (fun _ => rfl)).pushAbs _).pushAbs _).pushAbs _
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd | dropStaticShr hlook hnb hna _ _ _ hupd =>
    exact (dropStaticBor_preserves_baseWF hlook hnb hna hupd).2.2.2.2.2.2.1 h
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact (dropStaticLoanMut_preserves_baseWF hA hvals huniq).2.2.2.2.2.2.1 h
  | introEmptyAbs hfresh _ =>
    exact (introEmptyAbs_preserves_baseWF hfresh).2.2.2.2.2.2.1 h

private theorem toAbs_badShr_le (ℓ : Loan) (τ_ref : Ty) {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) :
    absSumCnt (Val.badLoanShrTy ℓ τ_ref) As ≤ v.badLoanShrTy ℓ τ_ref ∧
    absSumCnt (Val.badBorrowShrResTy ℓ τ_ref) As ≤ v.badBorrowShrResTy ℓ τ_ref := by
  have hflat : ∀ cnt (Xs : List RegionAbs), listSumCnt cnt (Xs.flatMap RegionAbs.vals) = absSumCnt cnt Xs := by
    intro cnt Xs; induction Xs with
    | nil => simp [listSumCnt, absSumCnt]
    | cons B Bs ihB => simp [List.flatMap_cons, listSumCnt_append, absSumCnt_cons, ihB]
  induction hto with
  | empty _ => simp [absSumCnt]
  | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    simp [absSumCnt, listSumCnt]
  | sumLeft _ ih | sumRight _ ih => simpa [Val.badLoanShrTy, Val.badBorrowShrResTy] using ih
  | pair _ _ _ ih_l ih_r =>
    simp only [absSumCnt_append, Val.badLoanShrTy, Val.badBorrowShrResTy]; omega
  | @mutBorrow ℓ' w As_in absId regions τ _ _ _ _ _ ih =>
    have h₁ := hflat (Val.badLoanShrTy ℓ τ_ref) As_in
    have h₂ := hflat (Val.badBorrowShrResTy ℓ τ_ref) As_in
    refine ⟨?_, ?_⟩
    · change 0 + listSumCnt _ _ + 0 ≤ w.badLoanShrTy ℓ τ_ref; rw [h₁]; omega
    · change 0 + listSumCnt _ _ + 0 ≤ w.badBorrowShrResTy ℓ τ_ref; rw [h₂]; omega
  | symB _ _ _ _ _ _ => simp [absSumCnt, listSumCnt]

private theorem sharedReborrowVal_badBorrowShrResTy_zero {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    {ℓ : Loan} {τ : Ty} (hz : v.badBorrowShrResTy ℓ τ = 0) :
    v_k.badBorrowShrResTy ℓ τ = 0 ∧ v_f.badBorrowShrResTy ℓ τ = 0 := by
  induction h with
  | lit _ | rawPtr _ _ _ => exact ⟨rfl, rfl⟩
  | borrowShr _ _ => exact ⟨hz, hz⟩
  | sym _ _ _ _ => exact ⟨hz, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    exact ih (by simpa [Val.badBorrowShrResTy] using hz)
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.badBorrowShrResTy] at hz ⊢
    obtain ⟨h₁, h₂⟩ := ih₁ (by omega); obtain ⟨h₃, h₄⟩ := ih₂ (by omega); omega

private theorem sharedReborrowVal_countLoanShr_split_fst_pos {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    {p : Loan × Loan} (hp : p ∈ splits) : 1 ≤ v.countLoanShr p.1 := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ _ _ => cases hp
  | left _ _ ih | right _ _ ih => simpa [Val.countLoanShr] using ih hp
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.countLoanShr]
    rcases List.mem_append.mp hp with h₁ | h₂
    · have := ih₁ h₁; omega
    · have := ih₂ h₂; omega
  | loanShr_keep _ ih | loanShr_fresh _ ih =>
    have := ih hp; simp only [Val.countLoanShr]; omega
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp [Val.countLoanShr]
    · have := ih hp'; simp only [Val.countLoanShr]; omega

private theorem sharedReborrowVal_countLoanShr_zero_of_not_mem {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    {ℓ : Loan} (hz : v.countLoanShr ℓ = 0) (hnot : ℓ ∉ splits.map Prod.snd) :
    v_k.countLoanShr ℓ = 0 ∧ v_f.countLoanShr ℓ = 0 := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨rfl, rfl⟩
  | sym _ _ _ _ => exact ⟨hz, rfl⟩
  | left _ _ ih | right _ _ ih => exact ih hz hnot
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.countLoanShr, List.map_append, List.mem_append, not_or] at hz hnot ⊢
    obtain ⟨h₁, h₂⟩ := ih₁ (by omega) hnot.1; obtain ⟨h₃, h₄⟩ := ih₂ (by omega) hnot.2; omega
  | @loanShr_keep ℓ' _ _ _ _ _ ih | @loanShr_fresh ℓ' _ _ _ _ _ ih =>
    simp only [Val.countLoanShr] at hz ⊢
    have hbeq : (ℓ == ℓ') = Bool.false := by cases h : ℓ == ℓ' <;> simp_all
    obtain ⟨h₁, h₂⟩ := ih (by omega) hnot; simp [hbeq, h₁, h₂]
  | @loanShr_split_keep ℓ_a' ℓ_r' _ _ _ _ _ ih | @loanShr_split_fresh ℓ_a' ℓ_r' _ _ _ _ _ ih =>
    simp only [Val.countLoanShr, List.map_cons, List.mem_cons, not_or] at hz hnot ⊢
    have hbeq_a : (ℓ == ℓ_a') = Bool.false := by cases h : ℓ == ℓ_a' <;> simp_all
    have hbeq_r : (ℓ == ℓ_r') = Bool.false := beq_false_of_ne hnot.1
    obtain ⟨h₁, h₂⟩ := ih (by omega) hnot.2; simp [hbeq_a, hbeq_r, h₁, h₂]

private theorem sharedReborrowVal_badLoanShrTy_zero_of_not_mem {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    {ℓ : Loan} {τ : Ty} (hz : v.badLoanShrTy ℓ τ = 0) (hnot : ℓ ∉ splits.map Prod.snd) :
    v_k.badLoanShrTy ℓ τ = 0 ∧ v_f.badLoanShrTy ℓ τ = 0 := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨rfl, rfl⟩
  | sym _ _ _ _ => exact ⟨hz, rfl⟩
  | left _ _ ih | right _ _ ih => exact ih hz hnot
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.badLoanShrTy, List.map_append, List.mem_append, not_or] at hz hnot ⊢
    obtain ⟨h₁, h₂⟩ := ih₁ (by omega) hnot.1; obtain ⟨h₃, h₄⟩ := ih₂ (by omega) hnot.2; omega
  | loanShr_keep h_in ih =>
    have ⟨hty_k, _⟩ := h_in.ty_eq
    simp only [Val.badLoanShrTy] at hz ⊢
    obtain ⟨h₁, h₂⟩ := ih (by omega) hnot
    exact ⟨by rw [hty_k, h₁]; omega, h₂⟩
  | loanShr_fresh h_in ih =>
    have ⟨_, hty_f⟩ := h_in.ty_eq
    simp only [Val.badLoanShrTy] at hz ⊢
    obtain ⟨h₁, h₂⟩ := ih (by omega) hnot
    exact ⟨h₁, by rw [hty_f, h₂]; omega⟩
  | @loanShr_split_keep ℓ_a' ℓ_r' _ _ _ _ h_in ih =>
    have ⟨hty_k, _⟩ := h_in.ty_eq
    simp only [Val.badLoanShrTy, List.map_cons, List.mem_cons, not_or] at hz hnot ⊢
    have hbeq_r : (ℓ == ℓ_r') = Bool.false := beq_false_of_ne hnot.1
    obtain ⟨h₁, h₂⟩ := ih (by omega) hnot.2
    exact ⟨by rw [hty_k, h₁]; omega, by simp [hbeq_r, h₂]⟩
  | @loanShr_split_fresh ℓ_a' ℓ_r' _ _ _ _ h_in ih =>
    have ⟨_, hty_f⟩ := h_in.ty_eq
    simp only [Val.badLoanShrTy, List.map_cons, List.mem_cons, not_or] at hz hnot ⊢
    have hbeq_r : (ℓ == ℓ_r') = Bool.false := beq_false_of_ne hnot.1
    obtain ⟨h₁, h₂⟩ := ih (by omega) hnot.2
    exact ⟨by simp [hbeq_r, h₁], by rw [hty_f, h₂]; omega⟩

private theorem sharedReborrowVal_badLoanShrTy_zero_of_mem {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    {ℓ_a ℓ_r : Loan} {τ : Ty} (hmem : (ℓ_a, ℓ_r) ∈ splits) (hnodup : (splits.map Prod.snd).Nodup)
    (hz_r : v.countLoanShr ℓ_r = 0) (hz_a : v.badLoanShrTy ℓ_a τ = 0) :
    v_k.badLoanShrTy ℓ_r τ = 0 ∧ v_f.badLoanShrTy ℓ_r τ = 0 := by
  induction h with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ _ _ => cases hmem
  | left _ _ ih | right _ _ ih => exact ih hmem hnodup hz_r hz_a
  | @pair a a_k a_f b b_k b_f sp_a sp_b ha hb _ iha ihb =>
    simp only [List.map_append, List.nodup_append] at hnodup
    simp only [Val.countLoanShr, Val.badLoanShrTy] at hz_r hz_a ⊢
    rcases List.mem_append.mp hmem with hma | hmb
    · have hnot_b : ℓ_r ∉ sp_b.map Prod.snd := fun hb_m =>
        hnodup.2.2 ℓ_r (List.mem_map_of_mem hma) ℓ_r hb_m rfl
      obtain ⟨hb₁, hb₂⟩ := sharedReborrowVal_countLoanShr_zero_of_not_mem hb (by omega) hnot_b
      have := Val.badLoanShrTy_le_countLoanShr ℓ_r τ b_k
      have := Val.badLoanShrTy_le_countLoanShr ℓ_r τ b_f
      obtain ⟨ha₁, ha₂⟩ := iha hma hnodup.1 (by omega) (by omega)
      omega
    · have hnot_a : ℓ_r ∉ sp_a.map Prod.snd := fun ha_m =>
        hnodup.2.2 ℓ_r ha_m ℓ_r (List.mem_map_of_mem hmb) rfl
      obtain ⟨ha₁, ha₂⟩ := sharedReborrowVal_countLoanShr_zero_of_not_mem ha (by omega) hnot_a
      have := Val.badLoanShrTy_le_countLoanShr ℓ_r τ a_k
      have := Val.badLoanShrTy_le_countLoanShr ℓ_r τ a_f
      obtain ⟨hb₁, hb₂⟩ := ihb hmb hnodup.2.1 (by omega) (by omega)
      omega
  | @loanShr_keep ℓ' _ _ _ _ _ ih | @loanShr_fresh ℓ' _ _ _ _ _ ih =>
    simp only [Val.countLoanShr, Val.badLoanShrTy] at hz_r hz_a ⊢
    have hbeq : (ℓ_r == ℓ') = Bool.false := by cases h : ℓ_r == ℓ' <;> simp_all
    obtain ⟨h₁, h₂⟩ := ih hmem hnodup (by omega) (by omega)
    simp [hbeq, h₁, h₂]
  | @loanShr_split_keep ℓ_a' ℓ_r' u u_k u_f sp' h_in ih | @loanShr_split_fresh ℓ_a' ℓ_r' u u_k u_f sp' h_in ih =>
    have ⟨hty_k, hty_f⟩ := h_in.ty_eq
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [Val.countLoanShr, Val.badLoanShrTy] at hz_r hz_a ⊢
    have hbeq_ra' : (ℓ_r == ℓ_a') = Bool.false := by cases h : ℓ_r == ℓ_a' <;> simp_all
    rcases List.mem_cons.mp hmem with hEq | hmem'
    · injection hEq with ha_eq hr_eq; subst ha_eq hr_eq
      obtain ⟨hu₁, hu₂⟩ := sharedReborrowVal_countLoanShr_zero_of_not_mem h_in (by omega) hnodup.1
      have := Val.badLoanShrTy_le_countLoanShr ℓ_r τ u_k
      have := Val.badLoanShrTy_le_countLoanShr ℓ_r τ u_f
      simp only [beq_self_eq_true, Bool.true_and, hty_k, hty_f, hbeq_ra', Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hz_a ⊢
      omega
    · have hne_r : ℓ_r ≠ ℓ_r' := fun e => hnodup.1 (e ▸ List.mem_map_of_mem hmem')
      obtain ⟨h₁, h₂⟩ := ih hmem' hnodup.2 (by omega) (by omega)
      simp [hbeq_ra', beq_false_of_ne hne_r, h₁, h₂]

private theorem rewriteBorrowShrRes_preserves_badShr {ℓ₀ ℓ₁ : Loan} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω_a Ω_b) :
    (∀ ℓ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω_a → IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω_b) ∧
    (∀ ℓ τ_ref, ℓ ≠ ℓ₁ → IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_a →
      IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_b) ∧
    (∀ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ₀ τ_ref) Ω_a →
      IsZeroOf (Val.badBorrowShrResTy ℓ₁ τ_ref) Ω_a →
      IsZeroOf (Val.badBorrowShrResTy ℓ₀ τ_ref) Ω_b ∧ IsZeroOf (Val.badBorrowShrResTy ℓ₁ τ_ref) Ω_b) := by
  induction hrew with
  | refl => exact ⟨fun _ _ h => h, fun _ _ _ h => h, fun _ h₀ h₁ => ⟨h₀, h₁⟩⟩
  | stepShr _ hlook hupd huniq ih =>
    refine ⟨fun ℓ τ_r hz => isZeroOf_badLoanShrTy_of_update_le (ih.1 ℓ τ_r hz) hlook hupd huniq
        (Or.inr (.refl _)) (Nat.le_refl 0),
      fun ℓ τ_r hne hz => (ih.2.1 ℓ τ_r hne hz).of_hole_update_le
        (valHoleAdditive_badBorrowShrResTy ℓ τ_r) hlook hupd huniq
        (by simp [Val.badBorrowShrResTy, beq_false_of_ne hne]),
      fun τ_r hz₀ hz₁ => ?_⟩
    obtain ⟨hm₀, hm₁⟩ := ih.2.2 τ_r hz₀ hz₁
    have hty := eqUpToRegions_of_isZeroOf_badBorrowShrResTy hm₀ huniq (Or.inl hlook)
    exact ⟨hm₀.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ₀ τ_r) hlook hupd huniq
        (by simp [Val.badBorrowShrResTy, hty]),
      hm₁.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ₁ τ_r) hlook hupd huniq
        (by simp [Val.badBorrowShrResTy, hty])⟩
  | stepRes _ hlook hupd huniq ih =>
    refine ⟨fun ℓ τ_r hz => isZeroOf_badLoanShrTy_of_update_le (ih.1 ℓ τ_r hz) hlook hupd huniq
        (Or.inr (.refl _)) (Nat.le_refl 0),
      fun ℓ τ_r hne hz => (ih.2.1 ℓ τ_r hne hz).of_hole_update_le
        (valHoleAdditive_badBorrowShrResTy ℓ τ_r) hlook hupd huniq
        (by simp [Val.badBorrowShrResTy, beq_false_of_ne hne]),
      fun τ_r hz₀ hz₁ => ?_⟩
    obtain ⟨hm₀, hm₁⟩ := ih.2.2 τ_r hz₀ hz₁
    have hty := eqUpToRegions_of_isZeroOf_badBorrowShrResTy hm₀ huniq (Or.inr hlook)
    exact ⟨hm₀.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ₀ τ_r) hlook hupd huniq
        (by simp [Val.badBorrowShrResTy, hty]),
      hm₁.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ₁ τ_r) hlook hupd huniq
        (by simp [Val.badBorrowShrResTy, hty])⟩

private theorem rewriteBorrowShr_preserves_badShr {ℓ₀ ℓ₁ : Loan} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω_a Ω_b) :
    (∀ ℓ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω_a → IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω_b) ∧
    (∀ ℓ τ_ref, ℓ ≠ ℓ₁ → IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_a →
      IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_b) ∧
    (∀ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ₀ τ_ref) Ω_a →
      IsZeroOf (Val.badBorrowShrResTy ℓ₁ τ_ref) Ω_a →
      IsZeroOf (Val.badBorrowShrResTy ℓ₀ τ_ref) Ω_b ∧ IsZeroOf (Val.badBorrowShrResTy ℓ₁ τ_ref) Ω_b) := by
  have hres : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω_a Ω_b := by
    induction hrew with
    | refl => exact .refl _
    | step _ hlook hupd huniq ih => exact .stepShr ih hlook hupd huniq
  exact rewriteBorrowShrRes_preserves_badShr hres

private theorem rewriteBorrowShrList_preserves_badShr {splits : List (Loan × Loan)} {Ω_a Ω_b : State}
    (hrew : RewriteBorrowShrList splits Ω_a Ω_b) (τ_map : Loan → Ty)
    (hpair : ∀ p ∈ splits, τ_map p.2 = τ_map p.1)
    (hinit : ∀ ℓ, IsZeroOf (Val.badLoanShrTy ℓ (τ_map ℓ)) Ω_a ∧
      IsZeroOf (Val.badBorrowShrResTy ℓ (τ_map ℓ)) Ω_a) :
    ∀ ℓ, IsZeroOf (Val.badLoanShrTy ℓ (τ_map ℓ)) Ω_b ∧
      IsZeroOf (Val.badBorrowShrResTy ℓ (τ_map ℓ)) Ω_b := by
  induction hrew with
  | nil _ => exact hinit
  | @cons ℓ₀ ℓ₁ rest _ Ω_m _ hstep _ ih =>
    obtain ⟨hl_step, hb_ne, hb_eq⟩ := rewriteBorrowShr_preserves_badShr hstep
    apply ih (fun p hp => hpair p (List.mem_cons_of_mem _ hp))
    intro ℓ
    refine ⟨hl_step ℓ _ (hinit ℓ).1, ?_⟩
    by_cases hEq : ℓ = ℓ₁
    · subst hEq
      have hτ := hpair (ℓ₀, ℓ) (List.mem_cons_self ..)
      rw [hτ]
      exact (hb_eq (τ_map ℓ₀) (hinit ℓ₀).2 (hτ ▸ (hinit ℓ).2)).2
    · exact hb_ne ℓ _ hEq (hinit ℓ).2

private theorem val_substLoan_ty (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).ty = v.ty := by
  induction v <;> simp_all [Val.substLoan, Val.ty]

private theorem val_badShr_substLoan_zero (ℓ_new ℓ_old : Loan) (v : Val)
    {ℓ : Loan} {τ_ref : Ty}
    (hz_l : (ℓ = ℓ_new → v.badLoanShrTy ℓ_new τ_ref = 0 ∧ v.badLoanShrTy ℓ_old τ_ref = 0) ∧
      (ℓ ≠ ℓ_new → v.badLoanShrTy ℓ τ_ref = 0))
    (hz_b : (ℓ = ℓ_new → v.badBorrowShrResTy ℓ_new τ_ref = 0 ∧ v.badBorrowShrResTy ℓ_old τ_ref = 0) ∧
      (ℓ ≠ ℓ_new → v.badBorrowShrResTy ℓ τ_ref = 0)) :
    (v.substLoan ℓ_new ℓ_old).badLoanShrTy ℓ τ_ref = 0 ∧
    (v.substLoan ℓ_new ℓ_old).badBorrowShrResTy ℓ τ_ref = 0 := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ => exact ⟨rfl, rfl⟩
  | borrowShr ℓ' τ | borrowRes ℓ' τ =>
    refine ⟨rfl, ?_⟩
    simp only [Val.substLoan, Val.badBorrowShrResTy] at hz_b ⊢
    by_cases h₁ : ℓ = ℓ_new
    · subst h₁; obtain ⟨h_n, h_o⟩ := hz_b.1 rfl
      by_cases h₂ : ℓ' = ℓ_old <;> simp_all
    · have h_z := hz_b.2 h₁
      by_cases h₂ : ℓ' = ℓ_old
      · subst h₂; simp [beq_false_of_ne h₁]
      · simp_all
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih hz_l hz_b
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.badLoanShrTy, Val.badBorrowShrResTy] at hz_l hz_b
    obtain ⟨l₀, b₀⟩ := ih₀ ⟨fun e => ⟨by have := (hz_l.1 e).1; omega, by have := (hz_l.1 e).2; omega⟩, fun ne => by have := hz_l.2 ne; omega⟩
      ⟨fun e => ⟨by have := (hz_b.1 e).1; omega, by have := (hz_b.1 e).2; omega⟩, fun ne => by have := hz_b.2 ne; omega⟩
    obtain ⟨l₁, b₁⟩ := ih₁ ⟨fun e => ⟨by have := (hz_l.1 e).1; omega, by have := (hz_l.1 e).2; omega⟩, fun ne => by have := hz_l.2 ne; omega⟩
      ⟨fun e => ⟨by have := (hz_b.1 e).1; omega, by have := (hz_b.1 e).2; omega⟩, fun ne => by have := hz_b.2 ne; omega⟩
    simp [Val.substLoan, Val.badLoanShrTy, Val.badBorrowShrResTy, l₀, l₁, b₀, b₁]
  | loanShr ℓ' u ih =>
    simp only [Val.badLoanShrTy, Val.badBorrowShrResTy] at hz_l hz_b
    obtain ⟨lu, bu⟩ := ih ⟨fun e => ⟨by have := (hz_l.1 e).1; omega, by have := (hz_l.1 e).2; omega⟩, fun ne => by have := hz_l.2 ne; omega⟩ hz_b
    refine ⟨?_, by simpa [Val.substLoan, Val.badBorrowShrResTy] using bu⟩
    simp only [Val.substLoan, Val.badLoanShrTy, val_substLoan_ty, lu, Nat.add_zero]
    by_cases h₁ : ℓ = ℓ_new
    · subst h₁; obtain ⟨h_n, h_o⟩ := hz_l.1 rfl
      by_cases h₂ : ℓ' = ℓ_old
      · subst h₂; simp only [beq_self_eq_true, ↓reduceIte] at h_o ⊢; omega
      · simp only [beq_false_of_ne h₂, Bool.false_eq_true, ↓reduceIte]; omega
    · have h_z := hz_l.2 h₁
      by_cases h₂ : ℓ' = ℓ_old
      · subst h₂; simp [beq_false_of_ne h₁]
      · simp only [beq_false_of_ne h₂, Bool.false_eq_true, ↓reduceIte]; omega

private theorem hole_uniqueAbsIn_of_allUniqueAbs' {Ω : State} (hall : Ω.AllUniqueAbs) (h : Hole) :
    h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn; cases h.absId? with
  | none => trivial
  | some a =>
    unfold State.AllUniqueAbs at hall; unfold State.UniqueAbsAt
    generalize Ω.abs = As at hall ⊢
    induction As with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hall
      simp only [List.countP_cons]
      by_cases hB : (B.absId == a) = Bool.true
      · have hz0 : Bs.countP (fun C => C.absId == a) = 0 :=
          List.countP_eq_zero.mpr fun C hC hCa => hall.1 ⟨C, hC, (eq_of_beq hCa).trans (eq_of_beq hB).symm⟩
        simp [hB, hz0]
      · simp only [Bool.not_eq_true] at hB; simpa [hB] using ih hall.2

private theorem splits_find_snd_self {splits : List (Loan × Loan)}
    (hnodup : (splits.map Prod.snd).Nodup) {p : Loan × Loan} (hp : p ∈ splits) :
    splits.find? (fun q => q.2 == p.2) = some p := by
  induction splits with
  | nil => cases hp
  | cons q qs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp [List.find?]
    · have hne : (q.2 == p.2) = Bool.false := beq_false_of_ne fun e =>
        hnodup.1 (e ▸ List.mem_map_of_mem hp')
      simp [List.find?, hne, ih hnodup.2 hp']

private theorem reborrow_shared_badShr_setup {Ω₀ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
    {v v_keep v_fresh : Val} {splits : List (Loan × Loan)}
    (hlook : Ω₀.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω₀ v v_keep v_fresh splits)
    (hfreshLoan : Ω₀.FreshLoan ℓ₁) (huniq : h_loan.UniqueAbsIn Ω₀)
    (hfreshSplits : ∀ p ∈ splits, Ω₀.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hslt : Ω₀.SharedLoansTyped) :
    ∃ τ_map : Loan → Ty,
      τ_map ℓ₁ = τ_map ℓ₀ ∧ EqUpToRegions v.ty (τ_map ℓ₀) ∧
      (∀ p ∈ splits, τ_map p.2 = τ_map p.1) ∧
      (∀ ℓ, IsZeroOf (Val.badLoanShrTy ℓ (τ_map ℓ)) Ω₀ ∧
        IsZeroOf (Val.badBorrowShrResTy ℓ (τ_map ℓ)) Ω₀ ∧
        v_keep.badLoanShrTy ℓ (τ_map ℓ) = 0 ∧ v_fresh.badLoanShrTy ℓ (τ_map ℓ) = 0 ∧
        v_keep.badBorrowShrResTy ℓ (τ_map ℓ) = 0 ∧ v_fresh.badBorrowShrResTy ℓ (τ_map ℓ) = 0) := by
  let τ₀ : Loan → Ty := fun ℓ => Classical.choose (hslt ℓ)
  have hτ₀ : ∀ ℓ, IsZeroOf (Val.badLoanShrTy ℓ (τ₀ ℓ)) Ω₀ ∧
      IsZeroOf (Val.badBorrowShrResTy ℓ (τ₀ ℓ)) Ω₀ := fun ℓ => Classical.choose_spec (hslt ℓ)
  have hfresh_cnt : ∀ {ℓ'}, Ω₀.FreshLoan ℓ' → ℓ' ≠ ℓ₀ ∧ v.countLoanShr ℓ' = 0 := fun {ℓ'} hf => by
    have hz := isZeroOf_countLoanShr_iff.mpr (fun h => hf (State.containsLoan_of_containsLoanShr h))
    have hc0 : (Val.loanShr ℓ₀ v).countLoanShr ℓ' = 0 := Classical.byContradiction fun hnz =>
      IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ') hlook huniq (by omega) hz
    simp only [Val.countLoanShr] at hc0
    exact ⟨fun e => by subst e; simp at hc0, by omega⟩
  have hv_l0 : ∀ ℓ' τ', IsZeroOf (Val.badLoanShrTy ℓ' τ') Ω₀ → v.badLoanShrTy ℓ' τ' = 0 :=
    fun ℓ' τ' hz => Classical.byContradiction fun hnz =>
      not_isZeroOf_badLoanShrTy_of_lookup_pos hlook huniq (by simp only [Val.badLoanShrTy]; omega) hz
  have hv_b0 : ∀ ℓ' τ', IsZeroOf (Val.badBorrowShrResTy ℓ' τ') Ω₀ → v.badBorrowShrResTy ℓ' τ' = 0 :=
    fun ℓ' τ' hz => Classical.byContradiction fun hnz =>
      IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ' τ') hlook huniq
        (by simp only [Val.badBorrowShrResTy]; omega) hz
  let τ_map : Loan → Ty := fun ℓ =>
    if ℓ = ℓ₁ then τ₀ ℓ₀
    else match splits.find? (fun q => q.2 == ℓ) with
      | some q => τ₀ q.1
      | none => τ₀ ℓ
  have hτ_ℓ₀ : τ_map ℓ₀ = τ₀ ℓ₀ := by
    have hne₁ : ℓ₀ ≠ ℓ₁ := (hfresh_cnt hfreshLoan).1.symm
    have hfind : splits.find? (fun q => q.2 == ℓ₀) = none :=
      List.find?_eq_none.mpr fun q hq => by simp [beq_false_of_ne (hfresh_cnt (hfreshSplits q hq)).1]
    simp [τ_map, hne₁, hfind]
  refine ⟨τ_map, by simp [τ_map, hτ_ℓ₀], hτ_ℓ₀ ▸ eqUpToRegions_of_isZeroOf_badLoanShrTy (hτ₀ ℓ₀).1 huniq hlook, ?_, ?_⟩
  · intro p hp
    have hp_pos := sharedReborrowVal_countLoanShr_split_fst_pos hpart hp
    have hp1_ne₁ : p.1 ≠ ℓ₁ := fun e => by rw [e, (hfresh_cnt hfreshLoan).2] at hp_pos; omega
    have hp1_find : splits.find? (fun q => q.2 == p.1) = none :=
      List.find?_eq_none.mpr fun q hq => by
        have hne_qp : q.2 ≠ p.1 := fun e => by rw [← e, (hfresh_cnt (hfreshSplits q hq)).2] at hp_pos; omega
        simp [beq_false_of_ne hne_qp]
    simp [τ_map, hneSplits p hp, splits_find_snd_self hnodupSplits hp, hp1_ne₁, hp1_find]
  · intro ℓ
    by_cases h₁ : ℓ = ℓ₁
    · subst h₁
      obtain ⟨hz_l, hz_b⟩ := isZeroOf_badShr_of_freshLoan hfreshLoan (τ_map ℓ)
      have hnot_sp : ℓ ∉ splits.map Prod.snd := fun hmem => by
        obtain ⟨p, hp, heq⟩ := List.mem_map.mp hmem; exact hneSplits p hp heq
      obtain ⟨hck, hcf⟩ := sharedReborrowVal_countLoanShr_zero_of_not_mem hpart (hfresh_cnt hfreshLoan).2 hnot_sp
      have := Val.badLoanShrTy_le_countLoanShr ℓ (τ_map ℓ) v_keep
      have := Val.badLoanShrTy_le_countLoanShr ℓ (τ_map ℓ) v_fresh
      obtain ⟨hbk, hbf⟩ := sharedReborrowVal_badBorrowShrResTy_zero hpart (hv_b0 ℓ _ hz_b)
      exact ⟨hz_l, hz_b, by omega, by omega, hbk, hbf⟩
    · cases hfind : splits.find? (fun q => q.2 == ℓ) with
      | some p =>
        have hτ : τ_map ℓ = τ₀ p.1 := by simp [τ_map, h₁, hfind]
        have hp_mem : p ∈ splits := List.mem_of_find?_eq_some hfind
        have hp_b : (p.2 == ℓ) = Bool.true := List.find?_some (p := fun (q : Loan × Loan) => q.2 == ℓ) hfind
        have hp_eq : p.2 = ℓ := eq_of_beq hp_b
        obtain ⟨hz_l, hz_b⟩ := isZeroOf_badShr_of_freshLoan (hp_eq ▸ hfreshSplits p hp_mem) (τ_map ℓ)
        obtain ⟨hlk, hlf⟩ := hp_eq ▸ hτ ▸ sharedReborrowVal_badLoanShrTy_zero_of_mem hpart hp_mem hnodupSplits
          (hfresh_cnt (hfreshSplits p hp_mem)).2 (hv_l0 p.1 (τ₀ p.1) (hτ₀ p.1).1)
        obtain ⟨hbk, hbf⟩ := sharedReborrowVal_badBorrowShrResTy_zero hpart (hv_b0 ℓ _ hz_b)
        exact ⟨hz_l, hz_b, hlk, hlf, hbk, hbf⟩
      | none =>
        have hτ : τ_map ℓ = τ₀ ℓ := by simp [τ_map, h₁, hfind]
        obtain ⟨hz_l, hz_b⟩ := hτ ▸ hτ₀ ℓ
        have hnot_sp : ℓ ∉ splits.map Prod.snd := fun hmem => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
          rw [splits_find_snd_self hnodupSplits hp] at hfind; cases hfind
        obtain ⟨hlk, hlf⟩ := sharedReborrowVal_badLoanShrTy_zero_of_not_mem hpart (hv_l0 ℓ _ hz_l) hnot_sp
        obtain ⟨hbk, hbf⟩ := sharedReborrowVal_badBorrowShrResTy_zero hpart (hv_b0 ℓ _ hz_b)
        exact ⟨hz_l, hz_b, hlk, hlf, hbk, hbf⟩

theorem StateRelCoreI.preserves_sharedLoansTyped {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (hall : Ω_l.AllUniqueAbs) (hslt : Ω_l.SharedLoansTyped) :
    Ω_r.SharedLoansTyped := by
  induction hrel with
  | refl => exact hslt
  | trans h₁ _ ih₁ ih₂ => exact ih₂ (h₁.preserves_allUniqueAbs hall) (ih₁ hall hslt)
  | @toSymbolic Ω₀ Ω₁ h v σ τ hlook _ _ hupd _ hty huniq =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq
        (Or.inr (by simp [Val.ty, hty, EqUpToRegions.refl])) (Nat.zero_le _),
      hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (Nat.zero_le _)⟩
  | @moveValue Ω₀ Ω₁ h v u τ hlook _ _ hnotInAbs hupd _ _ _ hty =>
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω₀) hnotInAbs
    have hty_v : EqUpToRegions v.ty τ := eqUpToRegions_eraseRegions_left_iff.mp hty
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    have hvl : v.badLoanShrTy ℓ τ_ref = 0 := Classical.byContradiction fun hnz =>
      not_isZeroOf_badLoanShrTy_of_lookup_pos hlook huniq (by omega) hzl
    have hvb : v.badBorrowShrResTy ℓ τ_ref = 0 := Classical.byContradiction fun hnz =>
      IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq (by omega) hzb
    exact ⟨τ_ref, (isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr hty_v) (Nat.zero_le _)).of_set_zero_general _ hvl,
      (hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (Nat.zero_le _)).of_set_zero_general _ hvb⟩
  | @toAbs Ω₀ u v As hlook hto _ _ =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    obtain ⟨hl_le, hb_le⟩ := toAbs_badShr_le ℓ τ_ref hto
    have hvl := hzl.1 (.unnamed u) v hlook; have hvb := hzb.1 (.unnamed u) v hlook
    exact ⟨τ_ref, (hzl.of_erase _).of_pushAbsList_zero (by omega),
      (hzb.of_erase _).of_pushAbsList_zero (by omega)⟩
  | mergeAbs hA₀ hA₁ hne hmerge =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, hzl.of_mergeAbs hA₀ hA₁ hne hmerge, hzb.of_mergeAbs hA₀ hA₁ hne hmerge⟩
  | mergeAbsWaits hA₀ hA₁ hne hmerge =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, isZeroOf_mergeAbsWaits hzl hA₀ hA₁ hne hmerge, isZeroOf_mergeAbsWaits hzb hA₀ hA₁ hne hmerge⟩
  | mergeParentChildWaits hA₀ hA₁ hne _ _ _ _ hmerge =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, isZeroOf_mergeParentChildWaits hzl hA₀ hA₁ hne hmerge,
      isZeroOf_mergeParentChildWaits hzb hA₀ hA₁ hne hmerge⟩
  | absTaintNoPureShr _ _ _ _ =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, isZeroOf_updateAbsNoPureShr hzl _ _, isZeroOf_updateAbsNoPureShr hzb _ _⟩
  | @clearAbs _ A =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, hzl.of_removeAbs A.absId, hzb.of_removeAbs A.absId⟩
  | @freshMutLoan Ω₀ Ω₁ h v ℓ₀ τ u hlook _ hupd _ _ hnotInShr hnotInAbs =>
    have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω₀) hnotInAbs
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    have hvl : v.badLoanShrTy ℓ τ_ref = 0 := Classical.byContradiction fun hnz =>
      not_isZeroOf_badLoanShrTy_of_lookup_pos hlook huniq (by omega) hzl
    have hvb : v.badBorrowShrResTy ℓ τ_ref = 0 := Classical.byContradiction fun hnz =>
      IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq (by omega) hzb
    exact ⟨τ_ref, (isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inl hnotInShr) (Nat.zero_le _)).of_set_zero_general _ hvl,
      (hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (Nat.zero_le _)).of_set_zero_general _ hvb⟩
  | @freshSharedLoan Ω₀ Ω₁ h v ℓ₀ hlook hfreshLoan hupd _ huniq =>
    intro ℓ; by_cases hEq : ℓ = ℓ₀
    · subst hEq; obtain ⟨hzl, hzb⟩ := isZeroOf_badShr_of_freshLoan hfreshLoan v.ty
      exact ⟨v.ty, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _))
          (by simp [Val.badLoanShrTy, EqUpToRegions.refl]),
        hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ v.ty) hlook hupd huniq (Nat.le_refl _)⟩
    · obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
      exact ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _))
          (by simp [Val.badLoanShrTy, beq_false_of_ne hEq]),
        hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (Nat.le_refl _)⟩
  | reborrowMutBorrow hlook _ hupd _ _ huniq _ =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, (isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _)) (Nat.le_refl _)).of_set_zero_general _ rfl,
      (hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (Nat.le_refl _)).of_set_zero_general _ rfl⟩
  | @freshSharedBorrow Ω₀ h ℓ₀ v u τ hlook _ hty =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    refine ⟨τ_ref, hzl.of_set_zero_general _ rfl, hzb.of_set_zero_general _ ?_⟩
    by_cases hEq : ℓ = ℓ₀
    · subst hEq
      have hty_ref := hty.symm.trans (eqUpToRegions_of_isZeroOf_badLoanShrTy hzl (hole_uniqueAbsIn_of_allUniqueAbs' hall h) hlook)
      simp [Val.badBorrowShrResTy, hty_ref]
    · simp [Val.badBorrowShrResTy, beq_false_of_ne hEq]
  | @reborrowSharedLoan Ω₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hlook hpart hfreshLoan _ hupd _ hrew _ _ _ huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    obtain ⟨τ_map, hτ₁₀, hty₀, hpair, hsetup⟩ :=
      reborrow_shared_badShr_setup hlook hpart hfreshLoan huniq hfreshSplits hneSplits hnodupSplits hslt
    have h₁ : ∀ ℓ, IsZeroOf (Val.badLoanShrTy ℓ (τ_map ℓ)) Ω₁ ∧ IsZeroOf (Val.badBorrowShrResTy ℓ (τ_map ℓ)) Ω₁ := by
      intro ℓ; obtain ⟨hzl, hzb, _, hlf, _, hbf⟩ := hsetup ℓ
      refine ⟨isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq
          (Or.inr (by simp [Val.ty, hpart.ty_eq.2, EqUpToRegions.refl])) ?_,
        hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ (τ_map ℓ)) hlook hupd huniq
          (by simp [Val.badBorrowShrResTy, hbf])⟩
      by_cases hEq : ℓ = ℓ₁
      · subst hEq; have ht : EqUpToRegions v_fresh.ty (τ_map ℓ) := hpart.ty_eq.2 ▸ hτ₁₀.symm ▸ hty₀
        simp [Val.badLoanShrTy, ht, hlf]
      · simp [Val.badLoanShrTy, beq_false_of_ne hEq, hlf]
    obtain ⟨hl_rew, hb_ne, hb_eq⟩ := rewriteBorrowShrRes_preserves_badShr hrew
    have h₂ : ∀ ℓ, IsZeroOf (Val.badLoanShrTy ℓ (τ_map ℓ)) Ω₂ ∧ IsZeroOf (Val.badBorrowShrResTy ℓ (τ_map ℓ)) Ω₂ := by
      intro ℓ; refine ⟨hl_rew ℓ _ (h₁ ℓ).1, ?_⟩
      by_cases hEq : ℓ = ℓ₁
      · subst hEq; exact hτ₁₀.symm ▸ (hb_eq (τ_map ℓ₀) (h₁ ℓ₀).2 (hτ₁₀ ▸ (h₁ ℓ).2)).2
      · exact hb_ne ℓ _ hEq (h₁ ℓ).2
    have h₃ := rewriteBorrowShrList_preserves_badShr hrewSplits τ_map hpair h₂
    intro ℓ; refine ⟨τ_map ℓ, (h₃ ℓ).1.of_pushAbs_zero ?_, (h₃ ℓ).2.of_pushAbs_zero ?_⟩
    · obtain ⟨_, _, hlk, _, _, _⟩ := hsetup ℓ
      by_cases hEq : ℓ = ℓ₀
      · subst hEq; have ht : EqUpToRegions v_keep.ty (τ_map ℓ) := hpart.ty_eq.1 ▸ hty₀
        simp [listSumCnt, Val.badLoanShrTy, ht, hlk]
      · simp [listSumCnt, Val.badLoanShrTy, beq_false_of_ne hEq, hlk]
    · obtain ⟨_, _, _, _, hbk, _⟩ := hsetup ℓ
      by_cases hEq : ℓ = ℓ₁
      · subst hEq; have ht : EqUpToRegions v_fresh.ty (τ_map ℓ) := hpart.ty_eq.2 ▸ hτ₁₀.symm ▸ hty₀
        simp [listSumCnt, Val.badBorrowShrResTy, ht, hbk]
      · simp [listSumCnt, Val.badBorrowShrResTy, beq_false_of_ne hEq, hbk]
  | absEndSharedLoan _ hlook _ hupd _ huniq _ =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _))
        (by simp only [Val.badLoanShrTy]; omega),
      hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (Nat.le_refl _)⟩
  | @absEndDupSharedBorrow Ω₀ A ℓ₀ τ₁ τ₂ pre suf hA hvals _ huniq =>
    have hnil : ∀ f, listSumCnt f [] = 0 := fun _ => rfl
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, hzl.of_updateAbsVals_le hA huniq (by rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil]; omega),
      hzb.of_updateAbsVals_le hA huniq (by rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil]; omega)⟩
  | @reborrowSharedBorrow Ω₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hlook hpart hfreshLoan _ hupd hrew _ _ huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    obtain ⟨τ_map, hτ₁₀, hty₀, hpair, hsetup⟩ :=
      reborrow_shared_badShr_setup hlook hpart hfreshLoan huniq hfreshSplits hneSplits hnodupSplits hslt
    have h₁ : ∀ ℓ, IsZeroOf (Val.badLoanShrTy ℓ (τ_map ℓ)) Ω₁ ∧ IsZeroOf (Val.badBorrowShrResTy ℓ (τ_map ℓ)) Ω₁ := by
      intro ℓ; obtain ⟨hzl, hzb, hlk, _, hbk, _⟩ := hsetup ℓ
      refine ⟨isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq
          (Or.inr (by simp [Val.ty, hpart.ty_eq.1, EqUpToRegions.refl])) ?_,
        hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ (τ_map ℓ)) hlook hupd huniq
          (by simp [Val.badBorrowShrResTy, hbk])⟩
      by_cases hEq : ℓ = ℓ₀
      · subst hEq; have ht : EqUpToRegions v_keep.ty (τ_map ℓ) := hpart.ty_eq.1 ▸ hty₀
        simp [Val.badLoanShrTy, ht, hlk]
      · simp [Val.badLoanShrTy, beq_false_of_ne hEq, hlk]
    obtain ⟨hl_rew, hb_ne, hb_eq⟩ := rewriteBorrowShr_preserves_badShr hrew
    have h₂ : ∀ ℓ, IsZeroOf (Val.badLoanShrTy ℓ (τ_map ℓ)) Ω₂ ∧ IsZeroOf (Val.badBorrowShrResTy ℓ (τ_map ℓ)) Ω₂ := by
      intro ℓ; refine ⟨hl_rew ℓ _ (h₁ ℓ).1, ?_⟩
      by_cases hEq : ℓ = ℓ₁
      · subst hEq; exact hτ₁₀.symm ▸ (hb_eq (τ_map ℓ₀) (h₁ ℓ₀).2 (hτ₁₀ ▸ (h₁ ℓ).2)).2
      · exact hb_ne ℓ _ hEq (h₁ ℓ).2
    have h₃ := rewriteBorrowShrList_preserves_badShr hrewSplits τ_map hpair h₂
    intro ℓ; refine ⟨τ_map ℓ, (h₃ ℓ).1.of_pushAbs_zero ?_, (h₃ ℓ).2.of_pushAbs_zero ?_⟩
    · obtain ⟨_, _, _, hlf, _, _⟩ := hsetup ℓ
      by_cases hEq : ℓ = ℓ₁
      · subst hEq; have ht : EqUpToRegions v_fresh.ty (τ_map ℓ) := hpart.ty_eq.2 ▸ hτ₁₀.symm ▸ hty₀
        simp [listSumCnt, Val.badLoanShrTy, ht, hlf]
      · simp [listSumCnt, Val.badLoanShrTy, beq_false_of_ne hEq, hlf]
    · obtain ⟨_, _, _, _, _, hbf⟩ := hsetup ℓ
      by_cases hEq : ℓ = ℓ₀
      · subst hEq; have ht : EqUpToRegions v_keep.ty (τ_map ℓ) := hpart.ty_eq.1 ▸ hty₀
        simp [listSumCnt, Val.badBorrowShrResTy, ht, hbf]
      · simp [listSumCnt, Val.badBorrowShrResTy, beq_false_of_ne hEq, hbf]
  | absEndSharedLoanDrop hA hvals _ _ _ huniq _ =>
    have hnil : ∀ f, listSumCnt f [] = 0 := fun _ => rfl
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, hzl.of_updateAbsVals_le hA huniq (by rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil]; omega),
      hzb.of_updateAbsVals_le hA huniq (by rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil]; omega)⟩
  | absClearValue hA _ hvals huniq =>
    have hnil : ∀ f, listSumCnt f [] = 0 := fun _ => rfl
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, hzl.of_updateAbsVals_le hA huniq (by rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil]; omega),
      hzb.of_updateAbsVals_le hA huniq (by rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil]; omega)⟩
  | absClearSymB hA hvals huniq =>
    have hnil : ∀ f, listSumCnt f [] = 0 := fun _ => rfl
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, hzl.of_updateAbsVals_le hA huniq (by rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil]; omega),
      hzb.of_updateAbsVals_le hA huniq (by rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil]; omega)⟩
  | absDeconstructPair hA hvals _ _ huniq =>
    have hnil : ∀ f, listSumCnt f [] = 0 := fun _ => rfl
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, hzl.of_updateAbsVals_le hA huniq (by rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil, Val.badLoanShrTy]; omega),
      hzb.of_updateAbsVals_le hA huniq (by rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil, Val.badBorrowShrResTy]; omega)⟩
  | absDeconstructSum hA hw hvals _ huniq =>
    have hnil : ∀ f, listSumCnt f [] = 0 := fun _ => rfl
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    refine ⟨τ_ref, hzl.of_updateAbsVals_le hA huniq ?_, hzb.of_updateAbsVals_le hA huniq ?_⟩
    · rcases hw with rfl | rfl <;> (rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil, Val.badLoanShrTy]; omega)
    · rcases hw with rfl | rfl <;> (rw [hvals]; simp only [listSumCnt_append, listSumCnt_cons, hnil, Val.badBorrowShrResTy]; omega)
  | @anonValue _ u v hfreshAnon hclear =>
    have hzero : ∀ ℓ, v.countLoanShr ℓ = 0 ∧ v.countBorrowShrRes ℓ = 0 := fun ℓ => by
      have hf := val_containsLoan_false_of_isAnonClearable hclear ℓ
      refine ⟨?_, ?_⟩
      · cases hs : v.containsLoanShr ℓ
        · cases hc : v.countLoanShr ℓ with
          | zero => rfl
          | succ _ => rw [(Val.containsLoanShr_iff_countLoanShr_pos).mpr (by omega)] at hs; cases hs
        · rw [Val.containsLoan_of_containsLoanShr hs] at hf; cases hf
      · cases hb : v.containsBorrowShrRes ℓ
        · cases hc : v.countBorrowShrRes ℓ with
          | zero => rfl
          | succ _ => rw [(Val.containsBorrowShrRes_iff_countBorrowShrRes_pos).mpr (by omega)] at hb; cases hb
        · rw [Val.containsBorrowShrRes_imp_containsLoan hb] at hf; cases hf
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    have := Val.badLoanShrTy_le_countLoanShr ℓ τ_ref v
    have := Val.badBorrowShrResTy_le_countBorrowShrRes ℓ τ_ref v
    have ⟨h₁, h₂⟩ := hzero ℓ
    exact ⟨τ_ref, hzl.of_set_zero_general _ (by omega), hzb.of_set_zero_general _ (by omega)⟩
  | absPerm hA hperm huniq =>
    have hperm_le : ∀ cnt {xs ys : List Val}, xs.Perm ys → listSumCnt cnt ys ≤ listSumCnt cnt xs := by
      intro cnt xs ys hp; induction hp with
      | nil => exact Nat.le_refl _
      | cons _ _ ih => simp only [listSumCnt_cons]; omega
      | swap _ _ _ => simp only [listSumCnt_cons]; omega
      | trans _ _ ih₁ ih₂ => exact Nat.le_trans ih₂ ih₁
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, hzl.of_updateAbsVals_le hA huniq (hperm_le _ hperm),
      hzb.of_updateAbsVals_le hA huniq (hperm_le _ hperm)⟩
  | absPermProjs | splitProjLoans | splitProjBorrows =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, hzl.of_updateAbsProjs _ _, hzb.of_updateAbsProjs _ _⟩
  | @substLoan Ω₀ ℓ_new ℓ_old hfresh _ =>
    have hmem_z : ∀ (cnt : Val → Nat), IsZeroOf cnt Ω₀ → ∀ A ∈ Ω₀.abs, ∀ w ∈ A.vals, cnt w = 0 := by
      intro cnt hz A hA w hw
      have hAs : ∀ As, absSumCnt cnt As = 0 → ∀ B ∈ As, ∀ u ∈ B.vals, cnt u = 0 := by
        intro As h0 B hB u hu; induction As with
        | nil => cases hB
        | cons C Cs ih =>
          simp only [absSumCnt_cons] at h0
          rcases List.mem_cons.mp hB with rfl | hB'
          · have hvs : ∀ vs, listSumCnt cnt vs = 0 → ∀ z ∈ vs, cnt z = 0 := by
              intro vs hv0 z hz_m; induction vs with
              | nil => cases hz_m
              | cons x xs ihx =>
                simp only [listSumCnt_cons] at hv0
                rcases List.mem_cons.mp hz_m with rfl | hxm
                · omega
                · exact ihx (by omega) hxm
            exact hvs B.vals (by omega) u hu
          · exact ih (by omega) hB'
      exact hAs Ω₀.abs hz.2 A hA w hw
    have habs_mk : ∀ (cnt : Val → Nat),
        (∀ A ∈ Ω₀.abs, ∀ w ∈ A.vals, cnt (w.substLoan ℓ_new ℓ_old) = 0) →
        absSumCnt cnt (Ω₀.substLoan ℓ_new ℓ_old).abs = 0 := by
      intro cnt hall_z; change absSumCnt cnt (Ω₀.abs.map _) = 0
      generalize Ω₀.abs = As at hall_z ⊢
      induction As with
      | nil => rfl
      | cons B Bs ih =>
        simp only [List.map_cons, absSumCnt_cons, ih (fun A hA => hall_z A (List.mem_cons_of_mem _ hA)), Nat.add_zero]
        have hB := hall_z B (List.mem_cons_self ..)
        change listSumCnt cnt (B.vals.map _) = 0
        generalize B.vals = vs at hB ⊢
        induction vs with
        | nil => rfl
        | cons x xs ihx =>
          simp [List.map_cons, listSumCnt_cons, hB x (List.mem_cons_self ..),
            ihx (fun y hy => hB y (List.mem_cons_of_mem _ hy))]
    intro ℓ; by_cases hEq : ℓ = ℓ_new
    · subst hEq
      obtain ⟨τ_ref, hzl_o, hzb_o⟩ := hslt ℓ_old
      obtain ⟨hzl_n, hzb_n⟩ := isZeroOf_badShr_of_freshLoan hfresh τ_ref
      refine ⟨τ_ref, ⟨fun id u hg => ?_, habs_mk _ fun A hA w hw => ?_⟩,
        ⟨fun id u hg => ?_, habs_mk _ fun A hA w hw => ?_⟩⟩
      · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hg; obtain ⟨w, hw, rfl⟩ := hg
        exact (val_badShr_substLoan_zero ℓ ℓ_old w ⟨fun _ => ⟨hzl_n.1 id w hw, hzl_o.1 id w hw⟩, fun ne => False.elim (ne rfl)⟩
          ⟨fun _ => ⟨hzb_n.1 id w hw, hzb_o.1 id w hw⟩, fun ne => False.elim (ne rfl)⟩).1
      · exact (val_badShr_substLoan_zero ℓ ℓ_old w ⟨fun _ => ⟨hmem_z _ hzl_n A hA w hw, hmem_z _ hzl_o A hA w hw⟩, fun ne => False.elim (ne rfl)⟩
          ⟨fun _ => ⟨hmem_z _ hzb_n A hA w hw, hmem_z _ hzb_o A hA w hw⟩, fun ne => False.elim (ne rfl)⟩).1
      · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hg; obtain ⟨w, hw, rfl⟩ := hg
        exact (val_badShr_substLoan_zero ℓ ℓ_old w ⟨fun _ => ⟨hzl_n.1 id w hw, hzl_o.1 id w hw⟩, fun ne => False.elim (ne rfl)⟩
          ⟨fun _ => ⟨hzb_n.1 id w hw, hzb_o.1 id w hw⟩, fun ne => False.elim (ne rfl)⟩).2
      · exact (val_badShr_substLoan_zero ℓ ℓ_old w ⟨fun _ => ⟨hmem_z _ hzl_n A hA w hw, hmem_z _ hzl_o A hA w hw⟩, fun ne => False.elim (ne rfl)⟩
          ⟨fun _ => ⟨hmem_z _ hzb_n A hA w hw, hmem_z _ hzb_o A hA w hw⟩, fun ne => False.elim (ne rfl)⟩).2
    · obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
      refine ⟨τ_ref, ⟨fun id u hg => ?_, habs_mk _ fun A hA w hw => ?_⟩,
        ⟨fun id u hg => ?_, habs_mk _ fun A hA w hw => ?_⟩⟩
      · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hg; obtain ⟨w, hw, rfl⟩ := hg
        exact (val_badShr_substLoan_zero ℓ_new ℓ_old w ⟨fun e => False.elim (hEq e), fun _ => hzl.1 id w hw⟩
          ⟨fun e => False.elim (hEq e), fun _ => hzb.1 id w hw⟩).1
      · exact (val_badShr_substLoan_zero ℓ_new ℓ_old w ⟨fun e => False.elim (hEq e), fun _ => hmem_z _ hzl A hA w hw⟩
          ⟨fun e => False.elim (hEq e), fun _ => hmem_z _ hzb A hA w hw⟩).1
      · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hg; obtain ⟨w, hw, rfl⟩ := hg
        exact (val_badShr_substLoan_zero ℓ_new ℓ_old w ⟨fun e => False.elim (hEq e), fun _ => hzl.1 id w hw⟩
          ⟨fun e => False.elim (hEq e), fun _ => hzb.1 id w hw⟩).2
      · exact (val_badShr_substLoan_zero ℓ_new ℓ_old w ⟨fun e => False.elim (hEq e), fun _ => hmem_z _ hzl A hA w hw⟩
          ⟨fun e => False.elim (hEq e), fun _ => hmem_z _ hzb A hA w hw⟩).2
  | botCongr hlook hupd hty huniq =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr hty) (Nat.le_refl _),
      hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (Nat.le_refl _)⟩
  | borrowCongr hv hlook hupd hty huniq =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    have hdec := decide_eqUpToRegions_congr (τ_ref := τ_ref) hty
    refine ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq
        (Or.inr (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact .ref 0 0 hty; exact .refMut 0 0 hty))
        (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Nat.le_refl _),
      hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq
        (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.badBorrowShrResTy, hdec])⟩
  | @toSymbolicWithBorrows Ω₀ Ω_mid h v σ τ absId _ As hlook _ _ _ _ _ _ _ _ hupd htoAbs _ hty huniq =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    have hflat : ∀ cnt (Xs : List RegionAbs), listSumCnt cnt (Xs.flatMap RegionAbs.vals) = absSumCnt cnt Xs := by
      intro cnt Xs; induction Xs with
      | nil => simp [listSumCnt, absSumCnt]
      | cons B Bs ihB => simp [List.flatMap_cons, listSumCnt_append, absSumCnt_cons, ihB]
    obtain ⟨hl_le, hb_le⟩ := toAbs_badShr_le ℓ τ_ref htoAbs
    have hvl : v.badLoanShrTy ℓ τ_ref = 0 := Classical.byContradiction fun hnz =>
      not_isZeroOf_badLoanShrTy_of_lookup_pos hlook huniq (Nat.pos_of_ne_zero hnz) hzl
    have hvb : v.badBorrowShrResTy ℓ τ_ref = 0 := Classical.byContradiction fun hnz =>
      IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq (Nat.pos_of_ne_zero hnz) hzb
    have hzl_mid := isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq
      (Or.inr (eqUpToRegions_stateValTy_iff.mp hty)) (Nat.zero_le _)
    have hzb_mid := hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (Nat.zero_le _)
    refine ⟨τ_ref, hzl_mid.of_pushAbs_zero ?_, hzb_mid.of_pushAbs_zero ?_⟩
    · change listSumCnt (Val.badLoanShrTy ℓ τ_ref) (As.flatMap RegionAbs.vals) = 0
      rw [hflat]; omega
    · change listSumCnt (Val.badBorrowShrResTy ℓ τ_ref) (As.flatMap RegionAbs.vals) = 0
      rw [hflat]; omega
  | @substSymB Ω₀ σ_new σ_old _ _ =>
    have hl_eq : ∀ (ℓ : Loan) (τ_ref : Ty) (u : Val),
        (u.substSymB σ_new σ_old).badLoanShrTy ℓ τ_ref = u.badLoanShrTy ℓ τ_ref := by
      intro ℓ τ_ref u
      induction u <;> simp_all [Val.substSymB, Val.badLoanShrTy, Val.ty_substSymB]
    have hb_eq : ∀ (ℓ : Loan) (τ_ref : Ty) (u : Val),
        (u.substSymB σ_new σ_old).badBorrowShrResTy ℓ τ_ref = u.badBorrowShrResTy ℓ τ_ref := by
      intro ℓ τ_ref u
      induction u <;> simp_all [Val.substSymB, Val.badBorrowShrResTy]
    have habs_mk : ∀ (cnt : Val → Nat),
        (∀ A ∈ Ω₀.abs, ∀ w ∈ A.vals, cnt (w.substSymB σ_new σ_old) = 0) →
        absSumCnt cnt (Ω₀.substSymB σ_new σ_old).abs = 0 := by
      intro cnt hall_z; change absSumCnt cnt (Ω₀.abs.map _) = 0
      generalize Ω₀.abs = As at hall_z ⊢
      induction As with
      | nil => rfl
      | cons B Bs ih =>
        simp only [List.map_cons, absSumCnt_cons, ih (fun A hA => hall_z A (List.mem_cons_of_mem _ hA)), Nat.add_zero]
        have hB := hall_z B (List.mem_cons_self ..)
        change listSumCnt cnt (B.vals.map _) = 0
        generalize B.vals = vs at hB ⊢
        induction vs with
        | nil => rfl
        | cons x xs ihx =>
          simp [List.map_cons, listSumCnt_cons, hB x (List.mem_cons_self ..),
            ihx (fun y hy => hB y (List.mem_cons_of_mem _ hy))]
    have hmem_z : ∀ (cnt : Val → Nat), IsZeroOf cnt Ω₀ → ∀ A ∈ Ω₀.abs, ∀ w ∈ A.vals, cnt w = 0 := by
      intro cnt hz A hA w hw
      have hAs : ∀ As, absSumCnt cnt As = 0 → ∀ B ∈ As, ∀ u ∈ B.vals, cnt u = 0 := by
        intro As h0 B hB u hu; induction As with
        | nil => cases hB
        | cons C Cs ih =>
          simp only [absSumCnt_cons] at h0
          rcases List.mem_cons.mp hB with rfl | hB'
          · have hvs : ∀ vs, listSumCnt cnt vs = 0 → ∀ z ∈ vs, cnt z = 0 := by
              intro vs hv0 z hz_m; induction vs with
              | nil => cases hz_m
              | cons x xs ihx =>
                simp only [listSumCnt_cons] at hv0
                rcases List.mem_cons.mp hz_m with rfl | hxm
                · omega
                · exact ihx (by omega) hxm
            exact hvs B.vals (by omega) u hu
          · exact ih (by omega) hB'
      exact hAs Ω₀.abs hz.2 A hA w hw
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    refine ⟨τ_ref, ⟨fun id u hg => ?_, habs_mk _ fun A hA w hw => ?_⟩,
      ⟨fun id u hg => ?_, habs_mk _ fun A hA w hw => ?_⟩⟩
    · simp only [State.substSymB_apply, Option.map_eq_some_iff] at hg; obtain ⟨w, hw, rfl⟩ := hg
      rw [hl_eq]; exact hzl.1 id w hw
    · rw [hl_eq]; exact hmem_z _ hzl A hA w hw
    · simp only [State.substSymB_apply, Option.map_eq_some_iff] at hg; obtain ⟨w, hw, rfl⟩ := hg
      rw [hb_eq]; exact hzb.1 id w hw
    · rw [hb_eq]; exact hmem_z _ hzb A hA w hw
  | @joinNestedMutBor Ω₀ Ω_mid h ℓ₀ ℓ_pp v₀ σ_pp τ_in _ _ _ _ As
      hlook _ _ _ _ _ _ _ hupd htoAbs _ _ _ _ _ _ _ hty huniq _ _ _ _ =>
    intro ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    obtain ⟨hl_le, hb_le⟩ := toAbs_badShr_le ℓ τ_ref htoAbs
    have hvl : v₀.badLoanShrTy ℓ τ_ref = 0 := by
      have hbm : (Val.borrowMut ℓ₀ v₀).badLoanShrTy ℓ τ_ref = 0 :=
        Classical.byContradiction fun hnz =>
          not_isZeroOf_badLoanShrTy_of_lookup_pos hlook huniq (Nat.pos_of_ne_zero hnz) hzl
      simpa [Val.badLoanShrTy] using hbm
    have hvb : v₀.badBorrowShrResTy ℓ τ_ref = 0 := by
      have hbm : (Val.borrowMut ℓ₀ v₀).badBorrowShrResTy ℓ τ_ref = 0 :=
        Classical.byContradiction fun hnz =>
          IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq (Nat.pos_of_ne_zero hnz) hzb
      simpa [Val.badBorrowShrResTy] using hbm
    have hty_w : EqUpToRegions (Val.borrowMut ℓ₀ v₀).ty (Val.borrowMut ℓ_pp (.symB σ_pp τ_in)).ty :=
      .refMut 0 0 (eqUpToRegions_stateValTy_iff.mp hty)
    have hzl_mid := isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr hty_w) (Nat.zero_le _)
    have hzb_mid := hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (Nat.zero_le _)
    refine ⟨τ_ref, IsZeroOf.of_pushAbs_zero (IsZeroOf.of_pushAbs_zero (IsZeroOf.of_pushAbs_zero hzl_mid ?_) ?_) ?_,
      IsZeroOf.of_pushAbs_zero (IsZeroOf.of_pushAbs_zero (IsZeroOf.of_pushAbs_zero hzb_mid ?_) ?_) ?_⟩
    · rfl
    · rfl
    · change listSumCnt (Val.badLoanShrTy ℓ τ_ref) (As.flatMap RegionAbs.vals) = 0
      rw [listSumCnt_flatMap_eq]; omega
    · rfl
    · rfl
    · change listSumCnt (Val.badBorrowShrResTy ℓ τ_ref) (As.flatMap RegionAbs.vals) = 0
      rw [listSumCnt_flatMap_eq]; omega
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd | dropStaticShr hlook hnb hna _ _ _ hupd =>
    exact (dropStaticBor_preserves_baseWF hlook hnb hna hupd).2.2.2.2.2.2.2.1 hslt
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact (dropStaticLoanMut_preserves_baseWF hA hvals huniq).2.2.2.2.2.2.2.1 hslt
  | introEmptyAbs hfresh _ =>
    exact (introEmptyAbs_preserves_baseWF hfresh).2.2.2.2.2.2.2.1 hslt

theorem StateRelITree.preserves_allUniqueAbs {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (h : Ω_l.AllUniqueAbs) : Ω_r.AllUniqueAbs :=
  hrel.toCoreI.preserves_allUniqueAbs h

theorem StateRelITree.preserves_noMixedLoans {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (hno : Ω_l.NoMixedLoans) : Ω_r.NoMixedLoans :=
  hrel.toCoreI.preserves_noMixedLoans hno

theorem StateRelITree.preserves_uniqueSym {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (huniqSym : Ω_l.UniqueSym) : Ω_r.UniqueSym :=
  hrel.toCoreI.preserves_uniqueSym huniqSym

theorem StateRelITree.preserves_uniqueLoanMut {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (huniqMut : Ω_l.UniqueLoanMut) : Ω_r.UniqueLoanMut :=
  hrel.toCoreI.preserves_uniqueLoanMut huniqMut

theorem StateRelITree.preserves_uniqueBorrowMut {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (huniqBorrow : Ω_l.UniqueBorrowMut) :
    Ω_r.UniqueBorrowMut :=
  hrel.toCoreI.preserves_uniqueBorrowMut huniqBorrow

theorem StateRelITree.preserves_noStackedLoanShr {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (h : Ω_l.NoStackedLoanShr) : Ω_r.NoStackedLoanShr :=
  hrel.toCoreI.preserves_noStackedLoanShr h

theorem StateRelITree.preserves_envIsEnvVal {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (h : Ω_l.EnvIsEnvVal) : Ω_r.EnvIsEnvVal :=
  hrel.toCoreI.preserves_envIsEnvVal h

theorem StateRelITree.preserves_sharedLoansTyped {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (hall : Ω_l.AllUniqueAbs) (hslt : Ω_l.SharedLoansTyped) :
    Ω_r.SharedLoansTyped :=
  hrel.toCoreI.preserves_sharedLoansTyped hall hslt

end LeanDev.LLBCSharp
