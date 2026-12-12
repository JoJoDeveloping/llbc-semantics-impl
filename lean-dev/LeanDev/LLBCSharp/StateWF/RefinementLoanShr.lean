/-
  Preservation of `State.UniqueLoanShr`, `State.LoanShrClean`, and Shared-Loan
  Lookups Across Refinement (`StateRel`).
-/
import LeanDev.LLBCSharp.StateWF.RefinementBase
import LeanDev.LLBCSharp.StateWF.EvalCoherent

namespace LeanDev.LLBCSharp

theorem isZeroOf_countLoanShr_of_freshLoan {Ω : State} {ℓ : Loan} (hf : Ω.FreshLoan ℓ) :
    IsZeroOf (Val.countLoanShr ℓ) Ω := by
  refine ⟨fun id v hv => ?_, ?_⟩
  · apply Val.countLoanShr_eq_zero_of_containsLoanShr_false
    cases hc : v.containsLoanShr ℓ with
    | false => rfl
    | true => exact False.elim (hf (.inl ⟨id, v, hv, Val.containsLoan_of_containsLoanShr hc⟩))
  · simp only [absSumCnt]; rw [list_sum_eq_zero_iff]
    intro x hx; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
    simp only [listSumCnt]; rw [list_sum_eq_zero_iff]
    intro y hy; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    apply Val.countLoanShr_eq_zero_of_containsLoanShr_false
    cases hc : v.containsLoanShr ℓ with
    | false => rfl
    | true =>
      exact False.elim (hf (.inr ⟨A, hA, RegionAbs.containsLoan_of_containsLoanShr
        (List.any_eq_true.mpr ⟨v, hv, hc⟩)⟩))

theorem IsZeroOf.of_hole_update_zero {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω) (hw : cnt w = 0) :
    IsZeroOf cnt Ω' := by
  obtain ⟨hf, ht⟩ := state_update_hole_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, _, hv₀, rfl, hle, heq⟩ := hf hin
    have := hz.1 id v₀ hv₀
    refine ⟨fun id' z hg => ?_, hz.2⟩
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hg; injection hg with hz'; subst hz'; omega
    · rw [State.set_ne _ _ he] at hg; exact hz.1 id' z hg
  | true =>
    obtain ⟨henv, hle, heq⟩ := ht hin
    have := hz.2
    exact ⟨fun id' z hg => hz.1 id' z (by simpa [State.get?, henv] using hg), by omega⟩

theorem rewriteBorrowShr_preserves_isZeroOf_countLoanShr (ℓ : Loan)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hz : IsZeroOf (Val.countLoanShr ℓ) Ω₀) : IsZeroOf (Val.countLoanShr ℓ) Ω₁ := by
  induction hrew with
  | refl => exact hz
  | step _ hlook hupd huniq ih =>
    exact ih.of_hole_update_zero (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl

theorem rewriteBorrowShrRes_preserves_isZeroOf_countLoanShr (ℓ : Loan)
    {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁)
    (hz : IsZeroOf (Val.countLoanShr ℓ) Ω₀) : IsZeroOf (Val.countLoanShr ℓ) Ω₁ := by
  induction hrew with
  | refl => exact hz
  | stepShr _ hlook hupd huniq ih | stepRes _ hlook hupd huniq ih =>
    exact ih.of_hole_update_zero (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl

theorem rewriteBorrowShrList_preserves_isZeroOf_countLoanShr (ℓ : Loan)
    {splits : List (Loan × Loan)} {Ω₀ Ω₁ : State} (hrew : RewriteBorrowShrList splits Ω₀ Ω₁)
    (hz : IsZeroOf (Val.countLoanShr ℓ) Ω₀) : IsZeroOf (Val.countLoanShr ℓ) Ω₁ := by
  induction hrew with
  | nil _ => exact hz
  | cons hs _ ih => exact ih (rewriteBorrowShr_preserves_isZeroOf_countLoanShr ℓ hs hz)

theorem val_countLoanShr_substLoan (ℓ_new ℓ_old : Loan) (v : Val) (ℓ : Loan) :
    (v.substLoan ℓ_new ℓ_old).countLoanShr ℓ =
      if ℓ == ℓ_new then
        if ℓ_old == ℓ_new then v.countLoanShr ℓ_new
        else v.countLoanShr ℓ_old + v.countLoanShr ℓ_new
      else if ℓ == ℓ_old then 0
      else v.countLoanShr ℓ := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.substLoan, Val.countLoanShr]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.substLoan, Val.countLoanShr] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.countLoanShr, ih₀, ih₁]
    split <;> try split <;> omega
  | loanShr ℓ₀ w ih =>
    simp only [Val.substLoan, Val.countLoanShr, ih, beq_iff_eq]
    repeat' split
    all_goals (subst_vars; simp_all; try omega)

theorem val_badInShared_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).badInShared = v.badInShared := by
  induction v <;> simp_all [Val.substLoan, Val.badInShared]

theorem val_badLoanShrClean_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).badLoanShrClean = v.badLoanShrClean := by
  induction v <;> simp_all [Val.substLoan, Val.badLoanShrClean, val_badInShared_substLoan]

theorem val_countLoanShr_substSymB (σ_new σ_old : SymId) (v : Val) (ℓ : Loan) :
    (v.substSymB σ_new σ_old).countLoanShr ℓ = v.countLoanShr ℓ := by
  induction v <;> simp_all [Val.substSymB, Val.countLoanShr]

theorem val_badInShared_substSymB (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).badInShared = v.badInShared := by
  induction v <;> simp_all [Val.substSymB, Val.badInShared]

theorem val_badLoanShrClean_substSymB (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).badLoanShrClean = v.badLoanShrClean := by
  induction v <;> simp_all [Val.substSymB, Val.badLoanShrClean, val_badInShared_substSymB]

theorem val_countLoanShr_of_isAnonClearable {v : Val} (h : v.isAnonClearable = Bool.true) (ℓ : Loan) :
    v.countLoanShr ℓ = 0 := by
  induction v <;> simp_all [Val.isAnonClearable, Val.countLoanShr]

theorem val_badInShared_and_clean_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.badInShared = 0 ∧ v.badLoanShrClean = 0 := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => exact ⟨rfl, rfl⟩
  | left _ _ ih | right _ _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.badInShared, Val.badLoanShrClean, (ih₀ h.1).1, (ih₀ h.1).2, (ih₁ h.2).1, (ih₁ h.2).2]
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | loanShr _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at h

theorem val_badLoanShrClean_of_isAnonClearable {v : Val} (h : v.isAnonClearable = Bool.true) :
    v.badLoanShrClean = 0 := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at h
    simp [Val.badLoanShrClean, ih₀ h.1, ih₁ h.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.isAnonClearable] at h

theorem sharedReborrowVal_countLoanShr {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan) :
    v_k.countLoanShr ℓ + v_f.countLoanShr ℓ =
      v.countLoanShr ℓ + (splits.map Prod.snd).count ℓ := by
  induction hpart with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => simp [Val.countLoanShr]
  | sym _ _ _ _ => simp [Val.countLoanShr]
  | left _ _ ih | right _ _ ih => simpa [Val.countLoanShr] using ih
  | pair _ _ _ iha ihb =>
    simp only [Val.countLoanShr, List.map_append, List.count_append]
    omega
  | loanShr_keep _ ih | loanShr_fresh _ ih =>
    simp only [Val.countLoanShr]; omega
  | @loanShr_split_keep ℓ_a ℓ_r _ _ _ _ _ ih | @loanShr_split_fresh ℓ_a ℓ_r _ _ _ _ _ ih =>
    simp only [Val.countLoanShr, List.map_cons, List.count_cons, beq_iff_eq]
    repeat' split
    all_goals (subst_vars; simp_all; try omega)

theorem sharedReborrowVal_clean {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.badInShared = 0 ∧ v_k.badLoanShrClean = 0 ∧
    v_f.badInShared = 0 ∧ v_f.badLoanShrClean = 0 := by
  induction hpart with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | sym hplain _ _ _ =>
    have hc := val_badInShared_and_clean_of_isPlainVal hplain
    exact ⟨hc.1, hc.2, rfl, rfl⟩
  | left _ _ ih | right _ _ ih => exact ih
  | pair _ _ _ iha ihb =>
    simp [Val.badInShared, Val.badLoanShrClean, iha.1, iha.2.1, iha.2.2.1, iha.2.2.2,
      ihb.1, ihb.2.1, ihb.2.2.1, ihb.2.2.2]
  | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simp [Val.badInShared, Val.badLoanShrClean, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]

theorem insideSharedValue_of_insideBorrowedValue_false {h : Hole}
    (hb : h.insideBorrowedValue = Bool.false) : h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hb
    cases δ <;> simp [Hole.insideSharedValue, ValStep.isShared, ValStep.isBorrowed, ih hb.2] at hb ⊢

private theorem absSumCnt_updateAbsNoPureShr (cnt : Val → Nat) (Ω : State) (absId : AbsId) (b : Bool) :
    absSumCnt cnt (Ω.updateAbsNoPureShr absId b).abs = absSumCnt cnt Ω.abs := by
  simp only [State.updateAbsNoPureShr]
  generalize Ω.abs = As
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    cases hB : B.absId == absId <;>
      simp only [List.map_cons, hB, Bool.false_eq_true, ↓reduceIte, absSumCnt_cons, ih]

theorem StateRelCoreI.preserves_loanShrClean {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (hall : Ω_l.AllUniqueAbs) (hz : Ω_l.LoanShrClean) :
    Ω_r.LoanShrClean := by
  induction hrel with
  | refl => exact hz
  | trans h₁ _ ih₁ ih₂ => exact ih₂ (h₁.preserves_allUniqueAbs hall) (ih₁ hall hz)
  | toSymbolic hlook _ _ hupd _ _ huniq =>
    exact isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inr (Nat.zero_le _)) (Nat.zero_le _)
  | moveValue hlook _ hnotInBor _ hupd _ _ _ _ =>
    have hv := lookup_badLoanShrClean_zero hz hlook (hall.uniqueAbsIn _)
    exact (isZeroOf_badLoanShrClean_of_update_le hz hlook hupd (hall.uniqueAbsIn _)
      (Or.inl (insideSharedValue_of_insideBorrowedValue_false hnotInBor)) (Nat.zero_le _)).of_set_zero_general _ hv
  | toAbs hlook htoAbs _ _ =>
    have hv := hz.1 _ _ hlook
    have hAs := toAbs_badLoanShrClean_le htoAbs
    exact (hz.of_erase _).of_pushAbsList_zero (by omega)
  | mergeAbs hA₀ hA₁ hne hmerge _ _ _ _ _ => exact hz.of_mergeAbs hA₀ hA₁ hne hmerge
  | mergeAbsWaits hA₀ hA₁ hne hmerge _ _ _ _ _ _ _ =>
    have h0 := hz.of_mergeAbs hA₀ hA₁ hne hmerge
    have h2 := h0.2
    simp only [State.pushAbs, absSumCnt_append] at h2
    refine ⟨h0.1, ?_⟩
    simp only [State.pushAbs, absSumCnt_append, absSumCnt_state_rewriteWaitsOnAll]
    exact h2
  | mergeParentChildWaits hA₀ hA₁ hne _ _ _ _ hmerge _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact isZeroOf_mergeParentChildWaits hz hA₀ hA₁ hne hmerge
  | absTaintNoPureShr _ _ _ _ =>
    exact ⟨hz.1, by simpa [absSumCnt_updateAbsNoPureShr] using hz.2⟩
  | clearAbs _ _ _ => exact hz.of_removeAbs _
  | freshMutLoan hlook _ hupd _ _ hnotInShr _ _ =>
    have hv := lookup_badLoanShrClean_zero hz hlook (hall.uniqueAbsIn _)
    exact (isZeroOf_badLoanShrClean_of_update_le hz hlook hupd (hall.uniqueAbsIn _) (Or.inl hnotInShr)
      (Nat.zero_le _)).of_set_zero_general _ hv
  | freshSharedLoan hlook _ hupd _ huniq _ hcan =>
    exact isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inr (Nat.le_refl _))
      (by simp [Val.badLoanShrClean, Val.badInShared_eq_zero_iff_canTakeImmBor.mpr hcan])
  | reborrowMutBorrow hlook _ hupd _ _ huniq _ =>
    have hv := lookup_badLoanShrClean_zero hz hlook huniq
    exact (isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inr (Nat.le_refl _))
      (Nat.le_refl _)).of_set_zero_general _ rfl
  | freshSharedBorrow _ _ _ => exact hz.of_set_zero_general _ rfl
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ huniq _ _ _ hrewSplits =>
    obtain ⟨hkb, hkc, hfb, hfc⟩ := sharedReborrowVal_clean hpart
    have hz₁ := isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq
      (Or.inr (by simp [Val.badInShared, hfb])) (by simp [Val.badLoanShrClean, hfb, hfc])
    have hz₃ := rewriteBorrowShrList_preserves_loanShrClean hrewSplits (rewriteBorrowShrRes_preserves_loanShrClean hrew hz₁)
    exact hz₃.of_pushAbs_zero (by simp [listSumCnt, Val.badLoanShrClean, hkb, hkc])
  | absEndSharedLoan _ hlook _ hupd _ huniq _ =>
    exact isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inr (Nat.le_refl _)) (by simp [Val.badLoanShrClean])
  | absEndDupSharedBorrow hA hvals _ huniq =>
    exact hz.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt, Val.badLoanShrClean])
  | reborrowSharedBorrow hlook hpart _ _ hupd hrew _ _ huniq _ _ _ hrewSplits =>
    obtain ⟨hkb, hkc, hfb, hfc⟩ := sharedReborrowVal_clean hpart
    have hz₁ := isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq
      (Or.inr (by simp [Val.badInShared, hkb])) (by simp [Val.badLoanShrClean, hkb, hkc])
    have hz₃ := rewriteBorrowShrList_preserves_loanShrClean hrewSplits (rewriteBorrowShr_preserves_loanShrClean hrew hz₁)
    exact hz₃.of_pushAbs_zero (by simp [listSumCnt, Val.badLoanShrClean, hfb, hfc])
  | absEndSharedLoanDrop hA hvals _ _ _ huniq _ =>
    exact hz.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])
  | absClearValue hA _ hvals huniq =>
    exact hz.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])
  | absClearSymB hA hvals huniq =>
    exact hz.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])
  | absDeconstructPair hA hvals _ _ huniq =>
    exact hz.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt, Val.badLoanShrClean]; omega)
  | absDeconstructSum hA hw hvals _ huniq =>
    exact hz.of_updateAbsVals_le hA huniq (by rcases hw with rfl | rfl <;> simp [hvals, listSumCnt, Val.badLoanShrClean])
  | anonValue _ hclear => exact hz.of_set_zero_general _ (val_badLoanShrClean_of_isAnonClearable hclear)
  | absPerm hA hperm huniq =>
    exact hz.of_updateAbsVals_le hA huniq (by simp [listSumCnt, list_perm_sum_eq (hperm.map _)])
  | absPermProjs | splitProjLoans | splitProjBorrows =>
    exact hz.of_updateAbsProjs _ _
  | @substLoan Ω₀ ℓ_new ℓ_old _ _ =>
    refine ⟨fun id w hg => ?_, ?_⟩
    · rw [State.substLoan_apply] at hg; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
      rw [val_badLoanShrClean_substLoan]; exact hz.1 id u hu
    · have heq : absSumCnt Val.badLoanShrClean (Ω₀.substLoan ℓ_new ℓ_old).abs =
          absSumCnt Val.badLoanShrClean Ω₀.abs := by
        simp only [State.substLoan, absSumCnt, List.map_map]; congr 1
        apply List.map_congr_left; intro A _
        simp only [RegionAbs.substLoan, listSumCnt, List.map_map, Function.comp_def]; congr 1
        apply List.map_congr_left; intro u _; exact val_badLoanShrClean_substLoan ℓ_new ℓ_old u
      rw [heq]; exact hz.2
  | botCongr hlook hupd _ huniq =>
    exact isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inr (Nat.le_refl _)) (Nat.le_refl 0)
  | borrowCongr hv hlook hupd _ huniq =>
    exact isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq
      (Or.inr (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Nat.le_refl _))
      (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Nat.le_refl 0)
  | @toSymbolicWithBorrows _ _ _ v _ _ _ _ As hlook _ _ _ _ _ _ _ _ hupd htoAbs _ _ huniq =>
    have hv := lookup_badLoanShrClean_zero hz hlook huniq
    have hAs := toAbs_badLoanShrClean_le htoAbs
    have hz_mid := isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq
      (Or.inr (Nat.zero_le _)) (Nat.zero_le _)
    exact hz_mid.of_pushAbs_zero (by
      change listSumCnt Val.badLoanShrClean (As.flatMap RegionAbs.vals) = 0
      rw [listSumCnt_flatMap_vals]; omega)
  | @substSymB Ω₀ σ_new σ_old _ _ =>
    refine ⟨fun id w hg => ?_, ?_⟩
    · rw [State.substSymB_apply] at hg; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
      rw [val_badLoanShrClean_substSymB]; exact hz.1 id u hu
    · have heq : absSumCnt Val.badLoanShrClean (Ω₀.substSymB σ_new σ_old).abs =
          absSumCnt Val.badLoanShrClean Ω₀.abs := by
        simp only [State.substSymB, absSumCnt, List.map_map]; congr 1
        apply List.map_congr_left; intro A _
        simp only [RegionAbs.substSymB, listSumCnt, List.map_map, Function.comp_def]; congr 1
        apply List.map_congr_left; intro u _; exact val_badLoanShrClean_substSymB σ_new σ_old u
      rw [heq]; exact hz.2
  | @joinNestedMutBor _ _ _ _ _ v₀ _ _ _ _ _ _ As hlook _ _ _ _ _ _ _ hupd htoAbs _ _ _ _ _ _ _ _ huniq _ _ _ _ =>
    have hv := lookup_badLoanShrClean_zero hz hlook huniq
    have hAs := toAbs_badLoanShrClean_le htoAbs
    have hz_mid := isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq
      (Or.inr (Nat.zero_le _)) (Nat.zero_le _)
    refine ((hz_mid.of_pushAbs_zero ?_).of_pushAbs_zero ?_).of_pushAbs_zero ?_
    · rfl
    · rfl
    · change listSumCnt Val.badLoanShrClean (As.flatMap RegionAbs.vals) = 0
      rw [listSumCnt_flatMap_vals]
      change Val.badLoanShrClean v₀ = 0 at hv; omega
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd | dropStaticShr hlook hnb hna _ _ _ hupd =>
    exact (dropStaticBor_preserves_baseWF hlook hnb hna hupd).2.2.2.2.2.2.2.2.1 hz
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact (dropStaticLoanMut_preserves_baseWF hA hvals huniq).2.2.2.2.2.2.2.2.1 hz
  | introEmptyAbs hfresh _ =>
    exact (introEmptyAbs_preserves_baseWF hfresh).2.2.2.2.2.2.2.2.1 hz

private theorem list_count_le_one_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} (hn : xs.Nodup) (x : α) : xs.count x ≤ 1 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.nodup_cons, List.count_cons, beq_iff_eq] at hn ⊢
    by_cases he : y = x
    · subst he; have : ys.count y = 0 := List.count_eq_zero.mpr hn.1; simp [this]
    · have := ih hn.2; simp [he]; omega

private theorem atMostOneOf_reborrow_core {Ω_l Ω₁ Ω₃ : State} {h_loan : Hole} {u w_h : Val}
    {A : RegionAbs} {ℓ : Loan}
    (hrew_z : IsZeroOf (Val.countLoanShr ℓ) Ω₁ → IsZeroOf (Val.countLoanShr ℓ) Ω₃)
    (hrew_a : AtMostOneOf (Val.countLoanShr ℓ) Ω₁ → AtMostOneOf (Val.countLoanShr ℓ) Ω₃)
    (hlook : Ω_l.lookup h_loan = some u) (hupd : Ω_l.update h_loan w_h = some Ω₁)
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hc : (IsZeroOf (Val.countLoanShr ℓ) Ω_l ∧
            w_h.countLoanShr ℓ + listSumCnt (Val.countLoanShr ℓ) A.vals ≤ 1) ∨
          (AtMostOneOf (Val.countLoanShr ℓ) Ω_l ∧
            w_h.countLoanShr ℓ + listSumCnt (Val.countLoanShr ℓ) A.vals ≤ u.countLoanShr ℓ)) :
    AtMostOneOf (Val.countLoanShr ℓ) (Ω₃.pushAbs A) := by
  have hadd := valHoleAdditive_countLoanShr ℓ
  rcases hc with ⟨hz, hsum⟩ | ⟨hamo, hsum⟩
  · by_cases hA : listSumCnt (Val.countLoanShr ℓ) A.vals = 0
    · exact (hrew_a (AtMostOneOf.of_zero_hole_update hadd hz hlook hupd huniq (by omega))).of_pushAbs_zero hA
    · exact AtMostOneOf.of_zero_pushAbs (hrew_z (hz.of_hole_update_zero hadd hlook hupd huniq (by omega))) (by omega)
  · have hle1 := lookup_countLoanShr_le_one hamo hlook huniq
    by_cases hA : listSumCnt (Val.countLoanShr ℓ) A.vals = 0
    · exact (hrew_a (hamo.of_hole_update_le hadd hlook hupd huniq (by omega))).of_pushAbs_zero hA
    · obtain ⟨_, hz₁⟩ := hamo.zero_of_hole_update_pos hadd hlook hupd huniq (by omega) (by omega)
      exact AtMostOneOf.of_zero_pushAbs (hrew_z hz₁) (by omega)

private theorem reborrow_loanShr_bound {Ω_l : State} {h_loan : Hole} {ℓ₀ ℓ₁ ℓ : Loan}
    {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hu : Ω_l.UniqueLoanShr) (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (huniq : h_loan.UniqueAbsIn Ω_l) (hpart : SharedReborrowVal Ω_l v v_k v_f splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁) (hnodupSplits : (splits.map Prod.snd).Nodup) :
    (IsZeroOf (Val.countLoanShr ℓ) Ω_l ∧
      (Val.loanShr ℓ₁ v_f).countLoanShr ℓ + (Val.loanShr ℓ₀ v_k).countLoanShr ℓ ≤ 1) ∨
    (AtMostOneOf (Val.countLoanShr ℓ) Ω_l ∧
      (Val.loanShr ℓ₁ v_f).countLoanShr ℓ + (Val.loanShr ℓ₀ v_k).countLoanShr ℓ ≤
        (Val.loanShr ℓ₀ v).countLoanShr ℓ) := by
  have hid := sharedReborrowVal_countLoanShr hpart ℓ
  have hS : (Val.loanShr ℓ₁ v_f).countLoanShr ℓ + (Val.loanShr ℓ₀ v_k).countLoanShr ℓ =
      (Val.loanShr ℓ₀ v).countLoanShr ℓ + (if ℓ == ℓ₁ then 1 else 0) + (splits.map Prod.snd).count ℓ := by
    simp only [Val.countLoanShr]; omega
  by_cases he₁ : ℓ = ℓ₁
  · subst he₁
    have hz := isZeroOf_countLoanShr_of_freshLoan hfreshLoan
    have hu0 : (Val.loanShr ℓ₀ v).countLoanShr ℓ = 0 := by
      cases hc : (Val.loanShr ℓ₀ v).countLoanShr ℓ with
      | zero => rfl
      | succ _ => exact False.elim (IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ) hlook huniq (by omega) hz)
    have hsp0 : (splits.map Prod.snd).count ℓ = 0 :=
      List.count_eq_zero.mpr fun hm => by obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm; exact hneSplits p hp heq
    exact .inl ⟨hz, by simp only [hS, hu0, hsp0, beq_self_eq_true, ↓reduceIte]; omega⟩
  · by_cases hmem : ℓ ∈ splits.map Prod.snd
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
      have hz := isZeroOf_countLoanShr_of_freshLoan (hfreshSplits p hp)
      have hu0 : (Val.loanShr ℓ₀ v).countLoanShr p.2 = 0 := by
        cases hc : (Val.loanShr ℓ₀ v).countLoanShr p.2 with
        | zero => rfl
        | succ _ => exact False.elim (IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr p.2) hlook huniq (by omega) hz)
      have hcnt1 := list_count_le_one_of_nodup hnodupSplits p.2
      exact .inl ⟨hz, by simp only [hS, hu0, beq_false_of_ne he₁, Bool.false_eq_true, ↓reduceIte]; omega⟩
    · have hsp0 : (splits.map Prod.snd).count ℓ = 0 := List.count_eq_zero.mpr hmem
      exact .inr ⟨hu ℓ, by simp only [hS, hsp0, beq_false_of_ne he₁, Bool.false_eq_true, ↓reduceIte]; omega⟩

private theorem atMostOneOf_substLoan_of_eq {Ω : State} {ℓ_new ℓ_old ℓ ℓ_src : Loan}
    (hamo : AtMostOneOf (Val.countLoanShr ℓ_src) Ω)
    (henv : ∀ id u, Ω id = some u → (u.substLoan ℓ_new ℓ_old).countLoanShr ℓ = u.countLoanShr ℓ_src)
    (habs_v : ∀ A ∈ Ω.abs, ∀ u ∈ A.vals, (u.substLoan ℓ_new ℓ_old).countLoanShr ℓ = u.countLoanShr ℓ_src) :
    AtMostOneOf (Val.countLoanShr ℓ) (Ω.substLoan ℓ_new ℓ_old) := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have habs_eq : absSumCnt (Val.countLoanShr ℓ) (Ω.substLoan ℓ_new ℓ_old).abs =
      absSumCnt (Val.countLoanShr ℓ_src) Ω.abs := by
    simp only [State.substLoan, absSumCnt, List.map_map]; congr 1
    apply List.map_congr_left; intro A hA
    simp only [RegionAbs.substLoan, listSumCnt, List.map_map, Function.comp_def]; congr 1
    apply List.map_congr_left; intro u hu; exact habs_v A hA u hu
  refine ⟨?_, ?_, by omega, ?_⟩
  · intro id w hg; rw [State.substLoan_apply] at hg; obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
    rw [henv id u hu]; exact hcnt id u hu
  · intro id₁ id₂ w₁ w₂ hne h₁ h₂ hp₁; rw [State.substLoan_apply] at h₁ h₂
    obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
    rw [henv id₁ u₁ hu₁] at hp₁; rw [henv id₂ u₂ hu₂]
    exact hpair id₁ id₂ u₁ u₂ hne hu₁ hu₂ hp₁
  · rintro ⟨⟨id, w, hg, hp⟩, ha⟩; rw [State.substLoan_apply] at hg
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hg
    rw [henv id u hu] at hp; exact hcross ⟨⟨id, u, hu, hp⟩, by omega⟩

theorem StateRelCoreI.preserves_uniqueLoanShr {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (hall : Ω_l.AllUniqueAbs) (hu : Ω_l.UniqueLoanShr) :
    Ω_r.UniqueLoanShr := by
  induction hrel with
  | refl => exact hu
  | trans h₁ _ ih₁ ih₂ => exact ih₂ (h₁.preserves_allUniqueAbs hall) (ih₁ hall hu)
  | toSymbolic hlook _ _ hupd _ _ huniq =>
    exact fun ℓ => (hu ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq (Nat.zero_le _)
  | moveValue hlook _ _ _ hupd hfresh _ _ _ =>
    exact fun ℓ => (hu ℓ).of_hole_move_to_set (valHoleAdditive_countLoanShr ℓ)
      hlook hupd (hall.uniqueAbsIn _) rfl hfresh (Nat.le_refl _)
  | toAbs hlook htoAbs _ _ =>
    exact fun ℓ => (hu ℓ).of_erase_pushAbsList hlook (toAbs_countLoanShr_le ℓ htoAbs)
  | mergeAbs hA₀ hA₁ hne hmerge _ _ _ _ _ =>
    exact fun ℓ => atMostOneOf_mergeAbs (hu ℓ) hA₀ hA₁ hne hmerge
  | mergeAbsWaits hA₀ hA₁ hne hmerge _ _ _ _ _ _ _ =>
    intro ℓ
    obtain ⟨hc, hp, ha, hcr⟩ := atMostOneOf_mergeAbs (hu ℓ) hA₀ hA₁ hne hmerge
    refine ⟨hc, hp, ?_, fun ⟨he, ha'⟩ => hcr ⟨he, ?_⟩⟩
    · simp only [State.pushAbs, absSumCnt_append, absSumCnt_state_rewriteWaitsOnAll] at ha ⊢; exact ha
    · simp only [State.pushAbs, absSumCnt_append, absSumCnt_state_rewriteWaitsOnAll] at ha' ⊢; exact ha'
  | mergeParentChildWaits hA₀ hA₁ hne _ _ _ _ hmerge _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact fun ℓ => atMostOneOf_mergeParentChildWaits (hu ℓ) hA₀ hA₁ hne hmerge
  | absTaintNoPureShr _ _ _ _ =>
    intro ℓ
    have hℓ := hu ℓ
    exact ⟨hℓ.1, hℓ.2.1, by simpa [absSumCnt_updateAbsNoPureShr] using hℓ.2.2.1,
      fun h => hℓ.2.2.2 ⟨h.1, by simpa [absSumCnt_updateAbsNoPureShr] using h.2⟩⟩
  | clearAbs _ _ _ => exact fun ℓ => (hu ℓ).of_removeAbs _
  | freshMutLoan hlook _ hupd hfreshAnon _ _ _ _ =>
    exact fun ℓ => (hu ℓ).of_hole_move_to_set (valHoleAdditive_countLoanShr ℓ)
      hlook hupd (hall.uniqueAbsIn _) rfl hfreshAnon (Nat.le_refl _)
  | @freshSharedLoan _ _ _ v ℓ₀ hlook hfreshLoan hupd _ huniq _ _ =>
    intro ℓ
    by_cases he : ℓ = ℓ₀
    · subst he
      have hz := isZeroOf_countLoanShr_of_freshLoan hfreshLoan
      have hvz : v.countLoanShr ℓ = 0 := by
        cases hc : v.countLoanShr ℓ with
        | zero => rfl
        | succ _ => exact False.elim (IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ) hlook huniq (by omega) hz)
      exact AtMostOneOf.of_zero_hole_update (valHoleAdditive_countLoanShr ℓ) hz hlook hupd huniq
        (by simp [Val.countLoanShr, hvz])
    · exact (hu ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
        (by simp [Val.countLoanShr, beq_false_of_ne he])
  | reborrowMutBorrow hlook _ hupd hfreshAnon _ huniq _ =>
    exact fun ℓ => ((hu ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
      (Nat.le_refl _)).of_set_zero hfreshAnon rfl
  | freshSharedBorrow _ hfreshAnon _ => exact fun ℓ => (hu ℓ).of_set_zero hfreshAnon rfl
  | reborrowSharedLoan hlook hpart hfreshLoan _ hupd _ hrew _ _ _ huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro ℓ
    have hb := reborrow_loanShr_bound hu hlook huniq hpart hfreshLoan hfreshSplits hneSplits hnodupSplits (ℓ := ℓ)
    exact atMostOneOf_reborrow_core
      (fun hz => rewriteBorrowShrList_preserves_isZeroOf_countLoanShr ℓ hrewSplits
        (rewriteBorrowShrRes_preserves_isZeroOf_countLoanShr ℓ hrew hz))
      (fun ha => rewriteBorrowShrList_preserves_atMostOneOf_countLoanShr ℓ hrewSplits
        (rewriteBorrowShrRes_preserves_atMostOneOf_countLoanShr ℓ hrew ha))
      hlook hupd huniq (by simpa [listSumCnt, Val.countLoanShr] using hb)
  | absEndSharedLoan _ hlook _ hupd _ huniq _ =>
    exact fun ℓ => (hu ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
      (by simp [Val.countLoanShr])
  | absEndDupSharedBorrow hA hvals _ huniq =>
    exact fun ℓ => (hu ℓ).of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt, Val.countLoanShr])
  | reborrowSharedBorrow hlook hpart hfreshLoan _ hupd hrew _ _ huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    intro ℓ
    have hb := reborrow_loanShr_bound hu hlook huniq hpart hfreshLoan hfreshSplits hneSplits hnodupSplits (ℓ := ℓ)
    exact atMostOneOf_reborrow_core
      (fun hz => rewriteBorrowShrList_preserves_isZeroOf_countLoanShr ℓ hrewSplits
        (rewriteBorrowShr_preserves_isZeroOf_countLoanShr ℓ hrew hz))
      (fun ha => rewriteBorrowShrList_preserves_atMostOneOf_countLoanShr ℓ hrewSplits
        (rewriteBorrowShr_preserves_atMostOneOf_countLoanShr ℓ hrew ha))
      hlook hupd huniq (by
        rcases hb with ⟨hz, hs⟩ | ⟨ha, hs⟩
        · exact .inl ⟨hz, by simp [listSumCnt, Val.countLoanShr] at *; omega⟩
        · exact .inr ⟨ha, by simp [listSumCnt, Val.countLoanShr] at *; omega⟩)
  | absEndSharedLoanDrop hA hvals _ _ _ huniq _ =>
    exact fun ℓ => (hu ℓ).of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])
  | absClearValue hA _ hvals huniq =>
    exact fun ℓ => (hu ℓ).of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])
  | absClearSymB hA hvals huniq =>
    exact fun ℓ => (hu ℓ).of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])
  | absDeconstructPair hA hvals _ _ huniq =>
    exact fun ℓ => (hu ℓ).of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt, Val.countLoanShr]; omega)
  | absDeconstructSum hA hw hvals _ huniq =>
    exact fun ℓ => (hu ℓ).of_updateAbsVals_le hA huniq
      (by rcases hw with rfl | rfl <;> simp [hvals, listSumCnt, Val.countLoanShr])
  | anonValue hfreshAnon hclear =>
    exact fun ℓ => (hu ℓ).of_set_zero hfreshAnon (val_countLoanShr_of_isAnonClearable hclear ℓ)
  | absPerm hA hperm huniq =>
    exact fun ℓ => (hu ℓ).of_updateAbsVals_le hA huniq (by simp [listSumCnt, list_perm_sum_eq (hperm.map _)])
  | absPermProjs | splitProjLoans | splitProjBorrows =>
    exact fun ℓ => (hu ℓ).of_updateAbsProjs _ _
  | @substLoan Ω₀ ℓ_new ℓ_old hfresh _ =>
    intro ℓ
    by_cases hnew : ℓ = ℓ_new
    · subst hnew
      have hz := isZeroOf_countLoanShr_of_freshLoan hfresh
      have heq : ∀ u : Val, u.countLoanShr ℓ = 0 → (u.substLoan ℓ ℓ_old).countLoanShr ℓ = u.countLoanShr ℓ_old := by
        intro u hu0; rw [val_countLoanShr_substLoan]; by_cases ho : ℓ_old = ℓ <;> subst_vars <;> simp_all
      exact atMostOneOf_substLoan_of_eq (hu ℓ_old)
        (fun id u hg => heq u (hz.1 id u hg))
        (fun A hA u hu_m => heq u (list_sum_eq_zero_iff.mp
          (list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map_of_mem hA)) _ (List.mem_map_of_mem hu_m)))
    · by_cases hold : ℓ = ℓ_old
      · subst hold
        refine AtMostOneOf.of_zero ⟨fun id w hg => ?_, list_sum_eq_zero_iff.mpr fun x hx => ?_⟩
        · rw [State.substLoan_apply] at hg; obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.mp hg
          rw [val_countLoanShr_substLoan]; simp [beq_false_of_ne hnew]
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx; obtain ⟨A, _, rfl⟩ := List.mem_map.mp hB
          refine list_sum_eq_zero_iff.mpr fun y hy => ?_
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
          rw [val_countLoanShr_substLoan]; simp [beq_false_of_ne hnew]
      · exact atMostOneOf_substLoan_of_eq (hu ℓ)
          (fun _ u _ => by rw [val_countLoanShr_substLoan]; simp [beq_false_of_ne hnew, beq_false_of_ne hold])
          (fun _ _ u _ => by rw [val_countLoanShr_substLoan]; simp [beq_false_of_ne hnew, beq_false_of_ne hold])
  | botCongr hlook hupd _ huniq =>
    exact fun ℓ => (hu ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq (Nat.le_refl 0)
  | borrowCongr hv hlook hupd _ huniq =>
    exact fun ℓ => (hu ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
      (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Nat.le_refl 0)
  | @toSymbolicWithBorrows _ _ _ v _ _ _ _ As hlook _ _ _ _ _ _ _ _ hupd htoAbs _ _ huniq =>
    intro ℓ
    exact atMostOneOf_reborrow_core (fun h => h) (fun h => h) hlook hupd huniq (.inr ⟨hu ℓ, by
      change (Val.symB _ _).countLoanShr ℓ + listSumCnt (Val.countLoanShr ℓ) (As.flatMap RegionAbs.vals) ≤ v.countLoanShr ℓ
      simp only [Val.countLoanShr, Nat.zero_add, listSumCnt_flatMap_vals]
      exact toAbs_countLoanShr_le ℓ htoAbs⟩)
  | @substSymB Ω₀ σ_new σ_old _ _ =>
    intro ℓ
    rcases hu ℓ with ⟨hcnt, hpair, habs, hcross⟩
    have habs_eq : absSumCnt (Val.countLoanShr ℓ) (Ω₀.substSymB σ_new σ_old).abs =
        absSumCnt (Val.countLoanShr ℓ) Ω₀.abs := by
      simp only [State.substSymB, absSumCnt, List.map_map]; congr 1
      apply List.map_congr_left; intro A _
      simp only [RegionAbs.substSymB, listSumCnt, List.map_map, Function.comp_def]; congr 1
      apply List.map_congr_left; intro u _; exact val_countLoanShr_substSymB σ_new σ_old u ℓ
    refine ⟨?_, ?_, by omega, ?_⟩
    · intro id w hg; rw [State.substSymB_apply] at hg; obtain ⟨u, hu_m, rfl⟩ := Option.map_eq_some_iff.mp hg
      rw [val_countLoanShr_substSymB]; exact hcnt id u hu_m
    · intro id₁ id₂ w₁ w₂ hne h₁ h₂ hp₁; rw [State.substSymB_apply] at h₁ h₂
      obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp h₁
      obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp h₂
      rw [val_countLoanShr_substSymB] at hp₁ ⊢
      exact hpair id₁ id₂ u₁ u₂ hne hu₁ hu₂ hp₁
    · rintro ⟨⟨id, w, hg, hp⟩, ha⟩; rw [State.substSymB_apply] at hg
      obtain ⟨u, hu_m, rfl⟩ := Option.map_eq_some_iff.mp hg
      rw [val_countLoanShr_substSymB] at hp; exact hcross ⟨⟨id, u, hu_m, hp⟩, by omega⟩
  | @joinNestedMutBor _ _ _ _ _ v₀ _ _ _ _ _ _ As hlook _ _ _ _ _ _ _ hupd htoAbs _ _ _ _ _ _ _ _ huniq _ _ _ _ =>
    intro ℓ
    refine atMostOneOf_reborrow_core
      (fun hz => (hz.of_pushAbs_zero (by rfl)).of_pushAbs_zero (by rfl))
      (fun ha => (ha.of_pushAbs_zero (by rfl)).of_pushAbs_zero (by rfl))
      hlook hupd huniq (.inr ⟨hu ℓ, ?_⟩)
    change (Val.borrowMut _ (Val.symB _ _)).countLoanShr ℓ +
      listSumCnt (Val.countLoanShr ℓ) (As.flatMap RegionAbs.vals) ≤ (Val.borrowMut _ v₀).countLoanShr ℓ
    simp only [Val.countLoanShr, Nat.zero_add, listSumCnt_flatMap_vals]
    exact toAbs_countLoanShr_le ℓ htoAbs
  | dropStaticMut hlook hnb hna _ _ _ _ _ _ hupd | dropStaticShr hlook hnb hna _ _ _ hupd =>
    exact (dropStaticBor_preserves_baseWF hlook hnb hna hupd).2.2.2.2.2.2.2.2.2 hu
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact (dropStaticLoanMut_preserves_baseWF hA hvals huniq).2.2.2.2.2.2.2.2.2 hu
  | introEmptyAbs hfresh _ =>
    exact (introEmptyAbs_preserves_baseWF hfresh).2.2.2.2.2.2.2.2.2 hu

/-! ## `findSharedLoanVal?` Preservation Helpers Across `StateRel` -/

theorem toAbs_findSharedLoan_iff {v : Val} {As : List RegionAbs} (hto : ToAbs v As)
    {ℓ : Loan} (hle : v.countLoanShr ℓ ≤ 1) (w : Val) :
    v.findSharedLoan? ℓ = some w ↔ ∃ A ∈ As, ∃ z ∈ A.vals, z.findSharedLoan? ℓ = some w := by
  induction hto with
  | empty hp =>
    have hz := Val.findSharedLoan?_eq_none_iff.mpr
      (Val.countLoanShr_eq_zero_of_containsLoanShr_false (Val.containsLoanShr_false_of_hasNoLoansOrBorrows ℓ hp))
    simp [hz]
  | plain _ _ _ | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ => simp
  | symB _ _ _ _ _ _ => simp [Val.findSharedLoan?]
  | sumLeft _ ih | sumRight _ ih => simpa [Val.findSharedLoan?, Val.countLoanShr] using ih hle
  | @pair v₀ v₁ As₀ As₁ _ _ _ ih₀ ih₁ =>
    simp only [Val.countLoanShr] at hle
    have h₀ := ih₀ (by omega); have h₁ := ih₁ (by omega)
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse, List.mem_append]
    constructor
    · intro hf
      cases hf₀ : v₀.findSharedLoan? ℓ with
      | some w₀ => rw [hf₀] at hf; injection hf with hw; subst hw; obtain ⟨A, hA, z, hz, hfz⟩ := h₀.mp hf₀; exact ⟨A, .inl hA, z, hz, hfz⟩
      | none => rw [hf₀] at hf; obtain ⟨A, hA, z, hz, hfz⟩ := h₁.mp hf; exact ⟨A, .inr hA, z, hz, hfz⟩
    · rintro ⟨A, hA | hA, z, hz, hfz⟩
      · rw [h₀.mpr ⟨A, hA, z, hz, hfz⟩]; rfl
      · have hf₁ := h₁.mpr ⟨A, hA, z, hz, hfz⟩
        have hp₁ := Val.countLoanShr_pos_of_findSharedLoan? hf₁
        have hz₀ := Val.findSharedLoan?_eq_none_iff.mpr (show v₀.countLoanShr ℓ = 0 by omega)
        simp [hz₀, hf₁]
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    rw [Val.findSharedLoan?, ih (by simpa [Val.countLoanShr] using hle)]
    constructor
    · rintro ⟨B, hB, z, hz, hfz⟩
      exact ⟨_, List.mem_singleton_self _, z, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hz⟩), hfz⟩
    · rintro ⟨A, hA, z, hz, hfz⟩
      rw [List.mem_singleton.mp hA] at hz
      rcases List.mem_cons.mp hz with rfl | hflat
      · simp [Val.findSharedLoan?] at hfz
      · obtain ⟨B, hB, hzB⟩ := List.mem_flatMap.mp hflat
        exact ⟨B, hB, z, hzB, hfz⟩

theorem findSharedLoanVal?_toAbs {Ω : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    (hu : Ω.UniqueLoanShr) (hlook : Ω (.unnamed u) = some v) (hto : ToAbs v As) (ℓ : Loan) :
    ((Ω.erase (.unnamed u)).pushAbsList As).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hamo := hu ℓ
  have hamo' := hamo.of_erase_pushAbsList hlook (toAbs_countLoanShr_le ℓ hto)
  have hiff := toAbs_findSharedLoan_iff hto (hamo.1 _ _ hlook)
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff hamo', State.findSharedLoanVal?_eq_some_iff hamo]
  constructor
  · rintro (⟨id, z, hg, hf⟩ | ⟨A, hA, z, hz, hf⟩)
    · simp only [State.pushAbsList_apply, State.erase_apply] at hg
      split at hg <;> try contradiction
      exact .inl ⟨id, z, hg, hf⟩
    · rcases List.mem_append.mp hA with hAo | hAn
      · exact .inr ⟨A, hAo, z, hz, hf⟩
      · exact .inl ⟨.unnamed u, v, hlook, (hiff w).mpr ⟨A, hAn, z, hz, hf⟩⟩
  · rintro (⟨id, z, hg, hf⟩ | ⟨A, hA, z, hz, hf⟩)
    · by_cases he : id == .unnamed u
      · rw [eq_of_beq he, hlook] at hg; injection hg with hv; subst hv
        obtain ⟨A, hA, z', hz', hfz'⟩ := (hiff w).mp hf
        exact .inr ⟨A, List.mem_append_right _ hA, z', hz', hfz'⟩
      · exact .inl ⟨id, z, by simp [State.pushAbsList_apply, State.erase_apply, he, hg], hf⟩
    · exact .inr ⟨A, List.mem_append_left _ hA, z, hz, hf⟩

theorem mergeAbs_findSharedLoan_iff {A₀ A₁ A : RegionAbs} (hmerge : MergeAbs A₀ A₁ A)
    (ℓ : Loan) (w : Val) :
    (∃ z ∈ A.vals, z.findSharedLoan? ℓ = some w) ↔
      (∃ z ∈ A₀.vals, z.findSharedLoan? ℓ = some w) ∨
      (∃ z ∈ A₁.vals, z.findSharedLoan? ℓ = some w) := by
  induction hmerge with
  | union B₀ B₁ _ =>
    simp only [List.mem_append]
    exact ⟨by rintro ⟨z, h₀ | h₁, hf⟩; exact .inl ⟨z, h₀, hf⟩; exact .inr ⟨z, h₁, hf⟩,
      by rintro (⟨z, h₀, hf⟩ | ⟨z, h₁, hf⟩); exact ⟨z, .inl h₀, hf⟩; exact ⟨z, .inr h₁, hf⟩⟩
  | mutCancel h₀ h₁ _ ih =>
    rw [ih]; simp only [h₀, h₁, List.mem_append, List.mem_singleton]
    constructor
    · rintro (⟨z, h | h, hf⟩ | ⟨z, h | h, hf⟩)
      · exact .inl ⟨z, .inl (.inl h), hf⟩
      · exact .inl ⟨z, .inr h, hf⟩
      · exact .inr ⟨z, .inl (.inl h), hf⟩
      · exact .inr ⟨z, .inr h, hf⟩
    · rintro (⟨z, (h | rfl) | h, hf⟩ | ⟨z, (h | rfl) | h, hf⟩)
      · exact .inl ⟨z, .inl h, hf⟩
      · simp [Val.findSharedLoan?] at hf
      · exact .inl ⟨z, .inr h, hf⟩
      · exact .inr ⟨z, .inl h, hf⟩
      · simp [Val.findSharedLoan?] at hf
      · exact .inr ⟨z, .inr h, hf⟩
  | sharedCancel _ h₁ _ ih =>
    rw [ih]; simp only [h₁, List.mem_append, List.mem_singleton]
    constructor
    · rintro (h₀ | ⟨z, h | h, hf⟩)
      · exact .inl h₀
      · exact .inr ⟨z, .inl (.inl h), hf⟩
      · exact .inr ⟨z, .inr h, hf⟩
    · rintro (h₀ | ⟨z, (h | rfl) | h, hf⟩)
      · exact .inl h₀
      · exact .inr ⟨z, .inl h, hf⟩
      · simp [Val.findSharedLoan?] at hf
      · exact .inr ⟨z, .inr h, hf⟩
  | projCancel _ _ _ _ _ ih => exact ih

theorem findSharedLoanVal?_mergeAbs {Ω : State} {A₀ A₁ A : RegionAbs}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hA₀ : Ω.findAbs? A₀.absId = some A₀) (hA₁ : Ω.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbs A₀ A₁ A) (ℓ : Loan) :
    (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).findSharedLoanVal? ℓ =
      Ω.findSharedLoanVal? ℓ := by
  have hamo := hu ℓ
  have hamo' := atMostOneOf_mergeAbs hamo hA₀ hA₁ hne hmerge
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff hamo', State.findSharedLoanVal?_eq_some_iff hamo]
  constructor
  · rintro (hE | ⟨B, hB, z, hz, hf⟩)
    · exact .inl hE
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hrem | rfl
      · simp only [State.removeAbs, List.mem_filter] at hrem
        exact .inr ⟨B, hrem.1.1, z, hz, hf⟩
      · rcases (mergeAbs_findSharedLoan_iff hmerge ℓ w).mp ⟨z, hz, hf⟩ with ⟨z₀, hz₀, hf₀⟩ | ⟨z₁, hz₁, hf₁⟩
        · exact .inr ⟨A₀, List.mem_of_find?_eq_some hA₀, z₀, hz₀, hf₀⟩
        · exact .inr ⟨A₁, List.mem_of_find?_eq_some hA₁, z₁, hz₁, hf₁⟩
  · rintro (hE | ⟨B, hB, z, hz, hf⟩)
    · exact .inl hE
    · by_cases he₀ : (B.absId == A₀.absId) = Bool.true
      · have hBA₀ := eq_of_find?_of_countP_le_one hA₀ (hall.uniqueAbsAt A₀.absId) hB he₀
        subst hBA₀
        obtain ⟨z', hz', hf'⟩ := (mergeAbs_findSharedLoan_iff hmerge ℓ w).mpr (.inl ⟨z, hz, hf⟩)
        exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _), z', hz', hf'⟩
      · by_cases he₁ : (B.absId == A₁.absId) = Bool.true
        · have hBA₁ := eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hB he₁
          subst hBA₁
          obtain ⟨z', hz', hf'⟩ := (mergeAbs_findSharedLoan_iff hmerge ℓ w).mpr (.inr ⟨z, hz, hf⟩)
          exact .inr ⟨A, List.mem_append_right _ (List.mem_singleton_self _), z', hz', hf'⟩
        · refine .inr ⟨B, List.mem_append_left _ ?_, z, hz, hf⟩
          simp only [State.removeAbs, List.mem_filter, bne]
          exact ⟨⟨hB, by simp [Bool.eq_false_iff.mpr he₀]⟩, by simp [Bool.eq_false_iff.mpr he₁]⟩

theorem findSharedLoanVal?_mergeParentChildWaits {Ω : State} {A₀ A₁ A' : RegionAbs}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hA₀ : Ω.findAbs? A₀.absId = some A₀) (hA₁ : Ω.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A') (ℓ : Loan) :
    (((((Ω.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
      A'.absId A₁.absId).pushAbs { A' with edgeOutTys := A₀.edgeOutTys }).findSharedLoanVal? ℓ =
      Ω.findSharedLoanVal? ℓ := by
  have hamo := hu ℓ
  have hamo' := atMostOneOf_mergeParentChildWaits hamo hA₀ hA₁ hne hmerge
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff hamo', State.findSharedLoanVal?_eq_some_iff hamo]
  constructor
  · rintro (hE | ⟨B, hB, z, hz, hf⟩)
    · exact .inl hE
    · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB_rw | rfl
      · simp only [State.rewriteWaitsOnAll, State.removeAbs, List.mem_map, List.mem_filter] at hB_rw
        obtain ⟨B₁, ⟨B₀, ⟨⟨hB₀, _⟩, _⟩, rfl⟩, rfl⟩ := hB_rw
        exact .inr ⟨B₀, hB₀, z, hz, hf⟩
      · rcases (mergeAbs_findSharedLoan_iff hmerge ℓ w).mp ⟨z, hz, hf⟩ with
            ⟨z₀, hz₀, hf₀⟩ | ⟨z₁, hz₁, hf₁⟩
        · exact .inr ⟨A₀, List.mem_of_find?_eq_some hA₀, z₀, hz₀, hf₀⟩
        · exact .inr ⟨A₁, List.mem_of_find?_eq_some hA₁, z₁, hz₁, hf₁⟩
  · rintro (hE | ⟨B, hB, z, hz, hf⟩)
    · exact .inl hE
    · by_cases he₀ : (B.absId == A₀.absId) = Bool.true
      · have hBA₀ := eq_of_find?_of_countP_le_one hA₀ (hall.uniqueAbsAt A₀.absId) hB he₀
        rw [hBA₀] at hz
        obtain ⟨z', hz', hf'⟩ := (mergeAbs_findSharedLoan_iff hmerge ℓ w).mpr (.inl ⟨z, hz, hf⟩)
        exact .inr ⟨{ A' with edgeOutTys := A₀.edgeOutTys },
          List.mem_append_right _ (List.mem_singleton_self _), z', hz', hf'⟩
      · by_cases he₁ : (B.absId == A₁.absId) = Bool.true
        · have hBA₁ := eq_of_find?_of_countP_le_one hA₁ (hall.uniqueAbsAt A₁.absId) hB he₁
          rw [hBA₁] at hz
          obtain ⟨z', hz', hf'⟩ := (mergeAbs_findSharedLoan_iff hmerge ℓ w).mpr (.inr ⟨z, hz, hf⟩)
          exact .inr ⟨{ A' with edgeOutTys := A₀.edgeOutTys },
            List.mem_append_right _ (List.mem_singleton_self _), z', hz', hf'⟩
        · refine .inr ⟨(B.rewriteWaitsOn A'.absId A₀.absId).rewriteWaitsOn A'.absId A₁.absId,
            List.mem_append_left _ (List.mem_map.mpr ⟨B.rewriteWaitsOn A'.absId A₀.absId,
              List.mem_map.mpr ⟨B, ?_, rfl⟩, rfl⟩), z, hz, hf⟩
          simp only [State.removeAbs, List.mem_filter, bne]
          exact ⟨⟨hB, by simp [Bool.eq_false_iff.mpr he₀]⟩, by simp [Bool.eq_false_iff.mpr he₁]⟩

theorem findSharedLoanVal?_clearAbs {Ω : State} {A : RegionAbs}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hA : Ω.findAbs? A.absId = some A) (hempty : A.vals = [] ∧ A.projs = []) (ℓ : Loan) :
    (Ω.removeAbs A.absId).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hamo := hu ℓ; have hamo' := hamo.of_removeAbs A.absId
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff hamo', State.findSharedLoanVal?_eq_some_iff hamo]
  refine ⟨fun h => h.imp id fun ⟨B, hB, z, hz, hf⟩ => ⟨B, (List.mem_filter.mp hB).1, z, hz, hf⟩, ?_⟩
  rintro (hE | ⟨B, hB, z, hz, hf⟩)
  · exact .inl hE
  · by_cases he : (B.absId == A.absId) = Bool.true
    · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt A.absId) hB he
      subst hBA; simp [hempty.1] at hz
    · exact .inr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, Bool.eq_false_iff.mpr he]⟩, z, hz, hf⟩

theorem update_preserves_findSharedLoanVal?_of_find_eq {Ω Ω₁ : State} {h : Hole} {u w_h : Val}
    {ℓ : Loan} (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w_h = some Ω₁)
    (hle : w_h.countLoanShr ℓ ≤ u.countLoanShr ℓ)
    (hfeq : w_h.findSharedLoan? ℓ = u.findSharedLoan? ℓ) :
    Ω₁.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hamo := hu ℓ
  have hamo' := hamo.of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd (hall.uniqueAbsIn h) hle
  have hstep : ∀ {h₀ u₀ w₀ Ω'}, h₀.insideSharedValue = Bool.false → Ω.lookup h₀ = some u₀ →
      Ω.update h₀ w₀ = some Ω' → w₀.findSharedLoan? ℓ = u₀.findSharedLoan? ℓ →
      ∀ w, ((∃ id z', Ω' id = some z' ∧ z'.findSharedLoan? ℓ = some w) ∨
            (∃ B' ∈ Ω'.abs, ∃ z' ∈ B'.vals, z'.findSharedLoan? ℓ = some w)) ↔
           ((∃ id z, Ω id = some z ∧ z.findSharedLoan? ℓ = some w) ∨
            (∃ B ∈ Ω.abs, ∃ z ∈ B.vals, z.findSharedLoan? ℓ = some w)) := by
    intro h₀
    induction h₀ with
    | id id₀ =>
      intro u₀ w₀ Ω' _ hl hup hf_eq w
      simp only [State.lookup, State.update, Option.some.injEq] at hl hup; subst hup
      refine ⟨?_, ?_⟩
      · rintro (⟨id, z', hg, hf⟩ | hB)
        · by_cases he : id = id₀
          · subst he; rw [State.set_self] at hg; cases hg; exact .inl ⟨id, u₀, hl, hf_eq ▸ hf⟩
          · rw [State.set_ne _ _ he] at hg; exact .inl ⟨id, z', hg, hf⟩
        · exact .inr hB
      · rintro (⟨id, z, hg, hf⟩ | hB)
        · by_cases he : id = id₀
          · subst he; rw [hl] at hg; cases hg; exact .inl ⟨id, w₀, State.set_self .., hf_eq.symm ▸ hf⟩
          · exact .inl ⟨id, z, by rw [State.set_ne _ _ he, hg], hf⟩
        · exact .inr hB
    | abs absId idx =>
      intro u₀ w₀ Ω' _ hl hup hf_eq w
      simp only [State.lookup, State.update] at hl hup
      cases hA : Ω.findAbs? absId with
      | none => rw [hA] at hl; cases hl
      | some A =>
        simp only [hA] at hl hup
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hup; subst hup
          refine ⟨?_, ?_⟩
          · rintro (hE | ⟨B', hB', z', hz', hf⟩)
            · exact .inl hE
            · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
              by_cases he : (B.absId == absId) = Bool.true
              · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt absId) hB he; subst hBA
                have habsId := eq_of_beq he; subst habsId
                simp only [beq_self_eq_true, ↓reduceIte] at hz'
                rcases List.mem_or_eq_of_mem_set hz' with hm | rfl
                · exact .inr ⟨B, hB, z', hm, hf⟩
                · exact .inr ⟨B, hB, u₀, List.mem_of_getElem? hl, hf_eq ▸ hf⟩
              · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz'
                exact .inr ⟨B, hB, z', hz', hf⟩
          · rintro (hE | ⟨B, hB, z, hz, hf⟩)
            · exact .inl hE
            · by_cases he : (B.absId == absId) = Bool.true
              · have hBA := eq_of_find?_of_countP_le_one hA (hall.uniqueAbsAt absId) hB he; subst hBA
                have habsId := eq_of_beq he; subst habsId
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
                by_cases hi_eq : i = idx
                · subst hi_eq; rw [List.getElem?_eq_getElem hi] at hl; cases hl
                  refine .inr ⟨{ B with vals := B.vals.set i w₀ }, List.mem_map.mpr ⟨B, hB, by simp⟩, w₀, ?_, hf_eq.symm ▸ hf⟩
                  have hi' : i < (B.vals.set i w₀).length := by simp [hi]
                  exact List.mem_of_getElem (List.getElem_set_self hi')
                · refine .inr ⟨{ B with vals := B.vals.set idx w₀ }, List.mem_map.mpr ⟨B, hB, by simp⟩, B.vals[i], ?_, hf⟩
                  have hi' : i < (B.vals.set idx w₀).length := by simp [hi]
                  have hget : (B.vals.set idx w₀)[i]'hi' = B.vals[i] := List.getElem_set_ne (Ne.symm hi_eq) ..
                  exact hget ▸ List.getElem_mem hi'
              · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [Bool.eq_false_iff.mpr he]⟩, z, hz, hf⟩
        · simp [hlt] at hup
    | step h₁ δ ih =>
      intro u₀ w₀ Ω' hns hl hup hf_eq
      simp only [Hole.insideSharedValue, Bool.or_eq_false_iff] at hns
      cases δ <;> simp only [State.lookup, State.update] at hl hup
      · split at hl <;> try contradiction
        rename_i v₀ v₁ hp; cases hl; simp only [hp] at hup
        exact ih hns.2 hp hup (by simp [Val.findSharedLoan?, hf_eq])
      · split at hl <;> try contradiction
        rename_i v₀ v₁ hp; cases hl; simp only [hp] at hup
        exact ih hns.2 hp hup (by simp [Val.findSharedLoan?, hf_eq])
      · split at hl <;> try contradiction
        rename_i v₀ τ₁ hp; cases hl; simp only [hp] at hup
        exact ih hns.2 hp hup (by simpa [Val.findSharedLoan?] using hf_eq)
      · split at hl <;> try contradiction
        rename_i v₀ τ₀ hp; cases hl; simp only [hp] at hup
        exact ih hns.2 hp hup (by simpa [Val.findSharedLoan?] using hf_eq)
      · split at hl <;> try contradiction
        rename_i ℓ' v₀ hp; cases hl; simp only [hp] at hup
        exact ih hns.2 hp hup (by simpa [Val.findSharedLoan?] using hf_eq)
      · simp [ValStep.isShared] at hns
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff hamo', State.findSharedLoanVal?_eq_some_iff hamo]
  exact hstep hnotShr hlook hupd hfeq w

theorem findSharedLoanVal?_hole_relocate {Ω Ω₁ : State} {h : Hole} {u w_h v_new : Val}
    {id : Ident} {ℓ : Loan} (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w_h = some Ω₁)
    (hnone₁ : Ω₁ id = none) (hw_cnt : w_h.countLoanShr ℓ = 0)
    (hv_cnt : v_new.countLoanShr ℓ ≤ u.countLoanShr ℓ)
    (hv_find : v_new.findSharedLoan? ℓ = u.findSharedLoan? ℓ) :
    (Ω₁.set id v_new).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  by_cases hu0 : u.countLoanShr ℓ = 0
  · have h₁ := update_preserves_findSharedLoanVal?_of_find_eq (ℓ := ℓ) hall hu hnotShr hlook hupd
      (by omega) (by rw [Val.findSharedLoan?_eq_none_iff.mpr hw_cnt, Val.findSharedLoan?_eq_none_iff.mpr hu0])
    have hamo₁ := (hu ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd (hall.uniqueAbsIn h) (by omega)
    have hno_new : v_new.containsLoanShr ℓ = Bool.false := by
      cases hc : v_new.containsLoanShr ℓ with
      | false => rfl
      | true => have := (Val.containsLoanShr_iff_countLoanShr_pos).mp hc; omega
    rw [State.findSharedLoanVal?_eq_of_set_no_loanShr hamo₁ (fun w hw => by rw [hnone₁] at hw; cases hw) hno_new, h₁]
  · cases hfu : u.findSharedLoan? ℓ with
    | none => exact False.elim (hu0 (Val.findSharedLoan?_eq_none_iff.mp hfu))
    | some w =>
      have hamo_r := (hu ℓ).of_hole_move_to_set (valHoleAdditive_countLoanShr ℓ) hlook hupd (hall.uniqueAbsIn h) hw_cnt hnone₁ hv_cnt
      rw [State.findSharedLoanVal?_of_lookup (hu ℓ) hlook (hall.uniqueAbsIn h) hfu]
      exact (State.findSharedLoanVal?_eq_some_iff hamo_r).mpr (.inl ⟨id, v_new, State.set_self .., hv_find.trans hfu⟩)


theorem StateRelITree.preserves_loanShrClean {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (hall : Ω_l.AllUniqueAbs) (hz : Ω_l.LoanShrClean) :
    Ω_r.LoanShrClean :=
  hrel.toCoreI.preserves_loanShrClean hall hz

theorem StateRelITree.preserves_uniqueLoanShr {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (hall : Ω_l.AllUniqueAbs) (hu : Ω_l.UniqueLoanShr) :
    Ω_r.UniqueLoanShr :=
  hrel.toCoreI.preserves_uniqueLoanShr hall hu

end LeanDev.LLBCSharp
