/-
  Preservation of `State.WF` Across Refinement (`StateRel`).
-/
import LeanDev.LLBCSharp.StateWF.BasicBase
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

/-- `StateRelCore` preserves `State.AllUniqueAbs`. -/
theorem StateRelCore.preserves_allUniqueAbs {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (h : Ω_l.AllUniqueAbs) : Ω_r.AllUniqueAbs := by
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
  | botCongr _ hupd _ _ | borrowCongr _ _ hupd _ _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]

/-- `StateRelCore` preserves `State.NoMixedLoans`. -/
theorem StateRelCore.preserves_noMixedLoans {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (hno : Ω_l.NoMixedLoans) :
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

/-- `StateRelCore` preserves `State.UniqueSym` across all constructors. -/
theorem StateRelCore.preserves_uniqueSym {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (huniqSym : Ω_l.UniqueSym) : Ω_r.UniqueSym := by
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
  | absEndSharedLoan _ hlook _ hupd _ huniq =>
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

/-- `StateRelCore` preserves `State.UniqueLoanMut` across all constructors. -/
theorem StateRelCore.preserves_uniqueLoanMut {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (huniqMut : Ω_l.UniqueLoanMut) : Ω_r.UniqueLoanMut := by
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
  | absEndSharedLoan _ hlook _ hupd _ huniq =>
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

/-- `StateRelCore` preserves `State.UniqueBorrowMut` across all constructors. -/
theorem StateRelCore.preserves_uniqueBorrowMut {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (huniqBorrow : Ω_l.UniqueBorrowMut) : Ω_r.UniqueBorrowMut := by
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
  | absEndSharedLoan _ hlook _ hupd _ huniq =>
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

theorem State.AnyValTree.to_removeAbs {f : Val → Nat} {Ω : State} {A : RegionAbs}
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

theorem State.AnyValTree.to_updateAbsVals {f : Val → Nat} {Ω : State} {A : RegionAbs}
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

theorem State.AnyValTree.of_set_or {f : Val → Nat} {Ω : State} {id : Ident} {w : Val}
    (hany : (Ω.set id w).AnyValTree f) :
    Ω.AnyValTree f ∨ 1 ≤ w.treeSum f := by
  rcases hany with ⟨id', u, hid', hpos⟩ | hA
  · by_cases heq : id' = id
    · subst heq; rw [State.set_self] at hid'; cases hid'; exact Or.inr hpos
    · rw [State.set_ne _ _ heq] at hid'; exact Or.inl (Or.inl ⟨id', u, hid', hpos⟩)
  · exact Or.inl (Or.inr hA)

theorem State.AnyValTree.to_set_of_none {f : Val → Nat} {Ω : State} {id : Ident} (w : Val)
    (hnone : Ω id = none) (hany : Ω.AnyValTree f) :
    (Ω.set id w).AnyValTree f := by
  rcases hany with ⟨id', u, hid', hpos⟩ | hA
  · have hne : id' ≠ id := fun e => by subst e; rw [hnone] at hid'; cases hid'
    exact Or.inl ⟨id', u, by rw [State.set_ne _ _ hne, hid'], hpos⟩
  · exact Or.inr hA

theorem State.AnyValTree.to_pushAbs {f : Val → Nat} {Ω : State} (A : RegionAbs)
    (hany : Ω.AnyValTree f) : (Ω.pushAbs A).AnyValTree f := by
  rcases hany with hE | ⟨B, hB, u, hu, hpos⟩
  · exact Or.inl hE
  · exact Or.inr ⟨B, List.mem_append_left _ hB, u, hu, hpos⟩

theorem State.AnyValTree.of_pushAbs_or {f : Val → Nat} {Ω : State} {A : RegionAbs}
    (hany : (Ω.pushAbs A).AnyValTree f) :
    Ω.AnyValTree f ∨ ∃ u ∈ A.vals, 1 ≤ u.treeSum f := by
  rcases hany with hE | ⟨B, hB, u, hu, hpos⟩
  · exact Or.inl (Or.inl hE)
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hold | rfl
    · exact Or.inl (Or.inr ⟨B, hold, u, hu, hpos⟩)
    · exact Or.inr ⟨u, hu, hpos⟩

private theorem RewriteBorrowShr.to_anyValTree {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf : ∀ ℓ τ, f (.borrowShr ℓ τ) = 0)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hany : Ω₁.AnyValTree f) : Ω₂.AnyValTree f := by
  induction hrew with
  | refl => exact hany
  | step _ hlook hupd huniq ih =>
    exact State.AnyValTree.to_update_le hlook hupd huniq (by simp [Val.treeSum, hf]) ih

private theorem RewriteBorrowShrRes.to_anyValTree {f : Val → Nat} {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hf_s : ∀ ℓ τ, f (.borrowShr ℓ τ) = 0)
    (hf_r : ∀ ℓ τ, f (.borrowRes ℓ τ) = 0)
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
    (hf : ∀ ℓ τ, f (.borrowShr ℓ τ) = 0)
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
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ _ _ => omega
  | left _ _ ih | right _ _ ih => simpa [Val.treeSum] using ih
  | pair _ _ _ ih₁ ih₂ => simp only [Val.treeSum]; omega
  | loanShr_keep _ ih | loanShr_fresh _ ih | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => simp only [Val.treeSum]; omega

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
  | @sharedCancel B₀ B₁ B ℓ' τ v pre₁ suf₁ _ hvals₁ _ ih =>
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
  | @sharedCancel B₀ B₁ B ℓ' τ v pre₁ suf₁ _ hvals₁ _ ih =>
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsBorrowShrRes] at hc
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

theorem StateRelCore.preserves_noStackedLoanShr {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (h : Ω_l.NoStackedLoanShr) : Ω_r.NoStackedLoanShr := by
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
  | absEndSharedLoan _ hlook _ hupd _ _ =>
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
  | substLoan _ _ =>
    exact h.substLoan _ _
  | botCongr _ hupd _ _ =>
    exact h.of_update hupd rfl (Or.inl rfl)
  | borrowCongr hv _ hupd _ _ =>
    exact h.of_update hupd (by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)
      (Or.inl (by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl))

theorem StateRelCore.preserves_envIsEnvVal {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (h : Ω_l.EnvIsEnvVal) : Ω_r.EnvIsEnvVal := by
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
  | botCongr _ hupd _ _ =>
    exact h.of_update hupd (fun _ => rfl)
  | borrowCongr hv _ hupd _ _ =>
    exact h.of_update hupd (fun _ => by rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ => exact ⟨rfl, rfl⟩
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

theorem StateRelCore.preserves_sharedLoansTyped {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (hall : Ω_l.AllUniqueAbs) (hslt : Ω_l.SharedLoansTyped) :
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
  | absEndSharedLoan _ hlook _ hupd _ huniq =>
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
  | absClearValue hA _ hvals huniq =>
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

private theorem StateRelCore.preserves_borrowHasLoan {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (hΩ : Ω_l.WF) :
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
      h₁.preserves_envIsEnvVal hΩ.envIsEnvVal,
      h₁.preserves_sharedLoansTyped hΩ.allUniqueAbs hΩ.sharedLoansTyped⟩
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
  | @moveValue Ω₀ Ω₁ h v u τ hlook _ _ hnotInAbs hupd hfresh _ _ _ =>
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
  | @freshMutLoan Ω₀ Ω₁ h v ℓ₀ τ u hlook _ hupd hfreshAnon _ _ hnotInAbs _ =>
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
  | @freshSharedLoan Ω₀ Ω₁ h v ℓ₀ hlook _ hupd _ huniq _ _ =>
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
  | @reborrowMutBorrow Ω₀ Ω₁ h ℓ₀ ℓ₁ v τ u hlook _ hupd hfreshAnon _ huniq _ =>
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
  | @freshSharedBorrow Ω₀ h ℓ₀ v u τ hlook hfreshAnon hty =>
    have hloan₀ : Ω₀.containsLoanShr ℓ₀ :=
      (State.containsLoanShr_iff_anyValTree _ ℓ₀).mpr
        (State.AnyValTree.of_lookup hlook (by simp [Val.treeSum, fLoanShr]))
    have hwf_r : (Ω₀.set (.unnamed u) (.borrowShr ℓ₀ τ)).WF := by
      refine hΩ.set_of_zero_counts (.unnamed u) (fun _ hw => by rw [hfreshAnon] at hw; cases hw)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (h_bsr_ty := fun ℓ' τ_ref hzl _ => by
          by_cases hEq : ℓ' = ℓ₀
          · subst hEq
            have ht := hty.symm.trans (eqUpToRegions_of_isZeroOf_badLoanShrTy hzl (hole_uniqueAbsIn_of_allUniqueAbs' hΩ.allUniqueAbs h) hlook)
            simp [Val.badBorrowShrResTy, ht]
          · simp [Val.badBorrowShrResTy, beq_false_of_ne hEq])
      intro ℓ' hpos
      simp only [Val.treeSum, fBorShrRes] at hpos
      split at hpos
      · rename_i hEq; exact eq_of_beq hEq ▸ hloan₀
      · omega
    exact ⟨hwf_r.borrowShrResHasLoan, hwf_r.borrowMutHasLoan⟩
  | @reborrowSharedLoan Ω₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hlook hpart _ _ hupd _ hrew _ _ _ huniq hfreshSplits _ _ hrewSplits =>
    let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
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
          have h₂ := hrewSplits.to_anyValTree (fun _ _ => rfl) (hrew.to_anyValTree (fun _ _ => rfl) (fun _ _ => rfl) h₁)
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
              have h₃ := hrewSplits.to_anyValTree (fun _ _ => rfl)
                (hrew.to_anyValTree (fun _ _ => rfl) (fun _ _ => rfl) h₁)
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
                (hrewSplits.to_anyValTree (fun _ _ => rfl) (hrew.to_anyValTree (fun _ _ => rfl) (fun _ _ => rfl) h₁))
            · simp only [Val.treeSum, fLoanShr, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
              have hle := hpart.treeSum_le_add (fLoanShr ℓ)
              rcases (show 1 ≤ v_keep.treeSum (fLoanShr ℓ) ∨ 1 ≤ v_fresh.treeSum (fLoanShr ℓ) by omega) with hvk | hvf
              · exact Or.inr ⟨A_new, hA_mem, .loanShr ℓ₀ v_keep, by simp [A_new],
                  by simp only [Val.treeSum]; omega⟩
              · have h₁ : Ω₁.AnyValTree (fLoanShr ℓ) :=
                  State.AnyValTree.of_lookup (State.lookup_of_update hupd)
                    (by simp only [Val.treeSum]; omega)
                exact State.AnyValTree.to_pushAbs A_new
                  (hrewSplits.to_anyValTree (fun _ _ => rfl) (hrew.to_anyValTree (fun _ _ => rfl) (fun _ _ => rfl) h₁))
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      have hbm₀ : Ω₀.AnyValTree (fBorMut ℓ) := by
        rcases State.AnyValTree.of_pushAbs_or hbm with h₃ | ⟨w, hw, hpos⟩
        · have h₂ := hrewSplits.anyValTree_imp (fun _ _ => rfl) h₃
          rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp (fun _ _ => rfl) (fun _ _ => rfl) h₂) with h₀ | hvf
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
          (hrewSplits.to_anyValTree (fun _ _ => rfl) (hrew.to_anyValTree (fun _ _ => rfl) (fun _ _ => rfl) h₁)))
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
  | @absEndDupSharedBorrow Ω₀ A ℓ₀ τ₁ τ₂ pre suf hA hvals _ huniq =>
    have hpull : ∀ f, (Ω₀.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)).AnyValTree f → Ω₀.AnyValTree f :=
      fun _ => State.AnyValTree.of_updateAbsVals hA fun u hu hpos => by
        rw [hvals]
        rcases List.mem_append.mp hu with hps | hs
        · rcases List.mem_append.mp hps with hp | hb
          · exact ⟨u, List.mem_append_left _ (List.mem_append_left _ hp), hpos⟩
          · simp only [List.mem_singleton] at hb; subst hb
            exact ⟨.borrowShr ℓ₀ τ₁, List.mem_append_left _ (List.mem_append_right _ (by simp)), hpos⟩
        · exact ⟨u, List.mem_append_right _ hs, hpos⟩
    have hpush : ∀ f, (∀ ℓ' τ, f (.borrowShr ℓ' τ) = 0) →
        Ω₀.AnyValTree f → (Ω₀.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)).AnyValTree f :=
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
        (hpush _ (fun _ _ => rfl) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hls₀))
    · have hlm₀ := hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hpull _ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm)))
      exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hpush _ (fun _ _ => rfl) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hlm₀))
  | @reborrowSharedBorrow Ω₀ Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hlook hpart _ _ hupd hrew _ _ huniq hfreshSplits _ _ hrewSplits =>
    let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
    have hA_mem : A_new ∈ (Ω₃.pushAbs A_new).abs :=
      List.mem_append_right _ (List.mem_singleton.mpr rfl)
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · by_cases h0 : ℓ = ℓ₀
      · subst h0
        have h₁ : Ω₁.AnyValTree (fLoanShr ℓ) :=
          State.AnyValTree.of_lookup (State.lookup_of_update hupd) (by simp [Val.treeSum, fLoanShr])
        have h₂ := hrewSplits.to_anyValTree (fun _ _ => rfl) (hrew.to_anyValTree (fun _ _ => rfl) h₁)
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
              have h₃ := hrewSplits.to_anyValTree (fun _ _ => rfl) (hrew.to_anyValTree (fun _ _ => rfl) h₁)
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
                (hrewSplits.to_anyValTree (fun _ _ => rfl) (hrew.to_anyValTree (fun _ _ => rfl) h₁))
            · simp only [Val.treeSum, fLoanShr, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv
              have hle := hpart.treeSum_le_add (fLoanShr ℓ)
              rcases (show 1 ≤ v_keep.treeSum (fLoanShr ℓ) ∨ 1 ≤ v_fresh.treeSum (fLoanShr ℓ) by omega) with hvk | hvf
              · have h₁ : Ω₁.AnyValTree (fLoanShr ℓ) :=
                  State.AnyValTree.of_lookup (State.lookup_of_update hupd)
                    (by simp only [Val.treeSum]; omega)
                exact State.AnyValTree.to_pushAbs A_new
                  (hrewSplits.to_anyValTree (fun _ _ => rfl) (hrew.to_anyValTree (fun _ _ => rfl) h₁))
              · exact Or.inr ⟨A_new, hA_mem, .loanShr ℓ₁ v_fresh, by simp [A_new],
                  by simp only [Val.treeSum]; omega⟩
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      have hbm₀ : Ω₀.AnyValTree (fBorMut ℓ) := by
        rcases State.AnyValTree.of_pushAbs_or hbm with h₃ | ⟨w, hw, hpos⟩
        · have h₂ := hrewSplits.anyValTree_imp (fun _ _ => rfl) h₃
          rcases State.AnyValTree.of_update hupd (hrew.anyValTree_imp (fun _ _ => rfl) h₂) with h₀ | hvk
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
          (hrewSplits.to_anyValTree (fun _ _ => rfl) (hrew.to_anyValTree (fun _ _ => rfl) h₁)))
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
            have h0 := val_containsLoan_false_of_isAnonClearable hclear ℓ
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
            have h0 := val_containsLoan_false_of_isAnonClearable hclear ℓ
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
  | botCongr hlook hupd _ huniq =>
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
      rcases State.AnyValTree.of_update hupd hbsr with hbsr₀ | hpos
      · exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_update_le hlook hupd huniq (Nat.le_refl _)
            ((State.containsLoanShr_iff_anyValTree _ ℓ).mp
              (hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₀))))
      · simp [Val.treeSum, fBorShrRes] at hpos
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      rcases State.AnyValTree.of_update hupd hbm with hbm₀ | hpos
      · exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_update_le hlook hupd huniq (Nat.le_refl _)
            ((State.containsLoanMut_iff_anyValTree _ ℓ).mp
              (hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₀))))
      · simp [Val.treeSum, fBorMut] at hpos
  | @borrowCongr Ω₀ _ _ _ _ _ _ _ hv hlook hupd _ huniq =>
    refine ⟨fun ℓ hbsr => ?_, fun ℓ hbm => ?_⟩
    · rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
      have hbsr₀ : Ω₀.AnyValTree (fBorShrRes ℓ) := by
        rcases State.AnyValTree.of_update hupd hbsr with h₀ | hpos
        · exact h₀
        · exact State.AnyValTree.of_lookup hlook (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hpos)
      exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
        (State.AnyValTree.to_update_le hlook hupd huniq
          (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Nat.le_refl _)
          ((State.containsLoanShr_iff_anyValTree _ ℓ).mp
            (hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₀))))
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm
      rcases State.AnyValTree.of_update hupd hbm with hbm₀ | hpos
      · exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_update_le hlook hupd huniq
            (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Nat.le_refl _)
            ((State.containsLoanMut_iff_anyValTree _ ℓ).mp
              (hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₀))))
      · rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.treeSum, fBorMut] at hpos

theorem StateRelCore.preserves_borrowShrResHasLoan {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (hΩ : Ω_l.WF) : Ω_r.BorrowShrResHasLoan :=
  (hrel.preserves_borrowHasLoan hΩ).1

theorem StateRelCore.preserves_borrowMutHasLoan {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (hΩ : Ω_l.WF) : Ω_r.BorrowMutHasLoan :=
  (hrel.preserves_borrowHasLoan hΩ).2

/-- Forward preservation of `State.WF` under unguarded refinement `StateRelCore`. -/
theorem StateRelCore.preserves_wf {Ω_l Ω_r : State}
    (hrel : StateRelCore Ω_l Ω_r) (hΩ : Ω_l.WF) : Ω_r.WF :=
  ⟨hrel.preserves_allUniqueAbs hΩ.allUniqueAbs,
   hrel.preserves_noMixedLoans hΩ.noMixedLoans,
   hrel.preserves_uniqueSym hΩ.uniqueSym,
   hrel.preserves_uniqueLoanMut hΩ.uniqueLoanMut,
   hrel.preserves_uniqueBorrowMut hΩ.uniqueBorrowMut,
   hrel.preserves_borrowShrResHasLoan hΩ,
   hrel.preserves_borrowMutHasLoan hΩ,
   hrel.preserves_noStackedLoanShr hΩ.noStackedLoanShr,
   hrel.preserves_envIsEnvVal hΩ.envIsEnvVal,
   hrel.preserves_sharedLoansTyped hΩ.allUniqueAbs hΩ.sharedLoansTyped⟩

theorem StateRelHLLC.preserves_allUniqueAbs {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (h : Ω_l.AllUniqueAbs) : Ω_r.AllUniqueAbs :=
  hrel.toCore.preserves_allUniqueAbs h

theorem StateRelHLLC.preserves_noMixedLoans {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (hno : Ω_l.NoMixedLoans) : Ω_r.NoMixedLoans :=
  hrel.toCore.preserves_noMixedLoans hno

theorem StateRelHLLC.preserves_uniqueSym {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (huniqSym : Ω_l.UniqueSym) : Ω_r.UniqueSym :=
  hrel.toCore.preserves_uniqueSym huniqSym

theorem StateRelHLLC.preserves_uniqueLoanMut {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (huniqMut : Ω_l.UniqueLoanMut) : Ω_r.UniqueLoanMut :=
  hrel.toCore.preserves_uniqueLoanMut huniqMut

theorem StateRelHLLC.preserves_uniqueBorrowMut {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (huniqBorrow : Ω_l.UniqueBorrowMut) : Ω_r.UniqueBorrowMut :=
  hrel.toCore.preserves_uniqueBorrowMut huniqBorrow

theorem StateRelHLLC.preserves_noStackedLoanShr {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (h : Ω_l.NoStackedLoanShr) : Ω_r.NoStackedLoanShr :=
  hrel.toCore.preserves_noStackedLoanShr h

theorem StateRelHLLC.preserves_envIsEnvVal {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (h : Ω_l.EnvIsEnvVal) : Ω_r.EnvIsEnvVal :=
  hrel.toCore.preserves_envIsEnvVal h

theorem StateRelHLLC.preserves_sharedLoansTyped {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (hall : Ω_l.AllUniqueAbs) (hslt : Ω_l.SharedLoansTyped) :
    Ω_r.SharedLoansTyped :=
  hrel.toCore.preserves_sharedLoansTyped hall hslt

theorem StateRelHLLC.preserves_borrowShrResHasLoan {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (hΩ : Ω_l.WF) : Ω_r.BorrowShrResHasLoan :=
  hrel.toCore.preserves_borrowShrResHasLoan hΩ

theorem StateRelHLLC.preserves_borrowMutHasLoan {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (hΩ : Ω_l.WF) : Ω_r.BorrowMutHasLoan :=
  hrel.toCore.preserves_borrowMutHasLoan hΩ

/-- Forward preservation of `State.WF` under refinement `StateRelHLLC`. -/
theorem StateRelHLLC.preserves_wf {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (hΩ : Ω_l.WF) : Ω_r.WF :=
  hrel.toCore.preserves_wf hΩ

/-- `StateRelEnv` preserves `State.AllUniqueAbs` on the underlying `State`. -/
theorem StateRelEnv.preserves_allUniqueAbs {S_l S_r : EnvState}
    (hrel : StateRelEnv S_l S_r) (h : S_l.Ω.AllUniqueAbs) : S_r.Ω.AllUniqueAbs :=
  hrel.toCore.preserves_allUniqueAbs h

/-- Forward preservation of underlying `State.WF` under bundled refinement `StateRelEnv`. -/
theorem StateRelEnv.preserves_stateWF {S_l S_r : EnvState}
    (hrel : StateRelEnv S_l S_r) (hΩ : S_l.Ω.WF) : S_r.Ω.WF :=
  hrel.toCore.preserves_wf hΩ

end LeanDev.LLBCSharp
