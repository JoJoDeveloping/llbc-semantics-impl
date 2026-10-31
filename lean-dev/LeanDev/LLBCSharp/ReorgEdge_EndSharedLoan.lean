import LeanDev.LLBCSharp.ReorgPreservation

namespace LeanDev.LLBCSharp

theorem not_containsBorrowShrRes_of_removeAbs_empty
    {Ω : State} {A : RegionAbs} {ℓ : Loan}
    (hA : Ω.findAbs? A.absId = some A)
    (hempty : A.vals = [])
    (huniq : Ω.UniqueAbsAt A.absId)
    (hno : ¬ (Ω.removeAbs A.absId).containsBorrowShrRes ℓ) :
    ¬ Ω.containsBorrowShrRes ℓ := by
  have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hA
  rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hno (Or.inl ⟨id, z, hg, hc⟩)
  · by_cases hBeq : B.absId = A.absId
    · have hBA : B = A := RegionAbs.eq_of_countP_le_one huniq hA_mem hB hA_id hBeq
      subst hBA; simp [RegionAbs.containsBorrowShrRes, hempty] at hc
    · refine hno (Or.inr ⟨B, by simp [State.removeAbs, List.mem_filter, hB, hBeq], hc⟩)

theorem Val.containsBorrowShrRes_false_of_hasNoBorrowsOrBot {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.false := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ | loanMut _ _ => rfl
  | left v _ ih | right v _ ih | loanShr _ v ih =>
    simp only [hasNoBorrowsOrBot] at h
    simp only [containsBorrowShrRes, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [hasNoBorrowsOrBot, Bool.and_eq_true] at h
    simp only [containsBorrowShrRes, ih₀ h.1, ih₁ h.2, Bool.or_self]
  | borrowMut _ _ | borrowShr _ | borrowRes _ =>
    cases h

theorem SharedReborrowVal.containsBorrowShrRes_eq {Ω : State} {v v_k v_f : Val}
    (hp : SharedReborrowVal Ω v v_k v_f) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = (v_k.containsBorrowShrRes ℓ || v_f.containsBorrowShrRes ℓ) := by
  induction hp with
  | lit _ => rfl
  | borrowShr ℓ' => simp [Val.containsBorrowShrRes]
  | @sym w _ _ hplain _ _ _ =>
    simp [Val.containsBorrowShrRes_false_of_isPlainVal hplain ℓ, Val.containsBorrowShrRes]
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih =>
    simpa [Val.containsBorrowShrRes] using ih
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.containsBorrowShrRes, ih₁, ih₂]
    cases v_k₁ : ‹Val›.containsBorrowShrRes ℓ <;> simp_all [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

theorem endSharedLoan_not_insideAbs_comm_absEndSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_a : Hole} {ℓ₀ : Loan} {v₀ : Val}
    (hinAbs : h_a.insideAbs = Bool.true)
    (hlook_a : Ω_l.lookup h_a = some (.loanShr ℓ₀ v₀))
    (hnoBor_a : ¬ Ω_l.containsBorrowShrRes ℓ₀)
    (hupd_a : Ω_l.update h_a v₀ = some Ω_r)
    (hfresh₀ : Ω_r.FreshLoan ℓ₀)
    (huniq_a : h_a.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.absEndSharedLoan hinAbs hlook_a hnoBor_a hupd_a hfresh₀ huniq_a⟩
  · obtain ⟨_, henv⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_l) rfl hinAbs hupd_a
    have hne₀ : ℓ_s ≠ ℓ₀ := fun heq => by
      subst heq; have hc := hfresh₀.containsLoan_false_of_lookup hlook_s; simp [Val.containsLoan] at hc
    have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotAbs, hlook_s]
    obtain ⟨hupd_sl, habs_u⟩ := State.update_of_env_eq_not_insideAbs henv hnotAbs hupd_s
    have hlook_vs : Ω_r.lookup (.step h_s .loanShr) = some v_s := by simp [State.lookup, hlook_s]
    have hvs_no₀ : v_s.containsLoan ℓ₀ = Bool.false := hfresh₀.containsLoan_false_of_lookup hlook_vs
    have hvs_bs₀ : v_s.containsBorrowShrRes ℓ₀ = Bool.false := by
      cases hc : v_s.containsBorrowShrRes ℓ₀ with
      | false => rfl
      | true =>
        have hcon := Val.containsLoan_of_containsBorrowShrRes hc
        rw [hvs_no₀] at hcon; cases hcon
    have hnoBor'_a : ¬ ({ Ω'_r with abs := Ω_l.abs } : State).containsBorrowShrRes ℓ₀ :=
      State.not_containsBorrowShrRes_of_update_any hupd_sl hnoBor_a
        (by simp [hvs_bs₀])
    have hlook'_a : ({ Ω'_r with abs := Ω_l.abs } : State).lookup h_a = some (.loanShr ℓ₀ v₀) := by
      rw [State.lookup_eq_of_abs_eq_insideAbs (Ω₁ := { Ω'_r with abs := Ω_l.abs }) (Ω₂ := Ω_l) rfl hinAbs, hlook_a]
    have hupd'_a : ({ Ω'_r with abs := Ω_l.abs } : State).update h_a v₀ = some Ω'_r := by
      obtain ⟨hu, _⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := { Ω'_r with abs := Ω_l.abs }) rfl hinAbs hupd_a
      rwa [State.with_abs_eq_self habs_u.symm] at hu
    have hfresh'₀ : Ω'_r.FreshLoan ℓ₀ :=
      State.FreshLoan.of_update hfresh₀ hupd_s (by simp [hvs_no₀])
    have hlook_v0_r : Ω_r.lookup h_a = some v₀ := State.lookup_of_update hupd_a
    have hv0_no_s : v₀.containsBorrowShrRes ℓ_s = Bool.false :=
      State.not_containsBorrowShrRes_of_lookup hnoBor_s hlook_v0_r
    have hu_no_s : (Val.loanShr ℓ₀ v₀).containsBorrowShrRes ℓ_s = Bool.false := by
      simp [Val.containsBorrowShrRes, hv0_no_s]
    have hnoBor_sl : ¬ Ω_l.containsBorrowShrRes ℓ_s :=
      State.not_containsBorrowShrRes_of_lookup_false_update
        hlook_a hupd_a hu_no_s (Hole.uniqueAbsIn_iff_countP.mp huniq_a) hnoBor_s
    exact ⟨{ Ω'_r with abs := Ω_l.abs },
      Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_sl, hnoBor_sl, hupd_sl⟩,
      StateRel.absEndSharedLoan hinAbs hlook'_a hnoBor'_a hupd'_a hfresh'₀ huniq_a⟩

theorem State.exists_loanShr_after_endSharedLoan
    {Ω Ω' : State} {h_s h_l : Hole} {ℓ_s ℓ₀ : Loan} {v_s v_l : Val}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hlook_s : Ω.lookup h_s = some (.loanShr ℓ_s v_s))
    (hupd_s : Ω.update h_s v_s = some Ω')
    (hne : ℓ_s ≠ ℓ₀) :
    ∃ h'_l v'_l, Ω'.lookup h'_l = some (.loanShr ℓ₀ v'_l) := by
  by_cases hp_ls : h_l.IsPrefixOf h_s
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_ls
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at hlook_s
      rw [hlook_l] at hlook_s; injection hlook_s with heq
      injection heq with heq_l
      exact False.elim (hne heq_l.symm)
    · obtain ⟨w_l, hw_upd, hupd_hl⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ vh') hupd_s
      have hl := hlook_s
      rw [State.lookup_append hlook_l, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_l, _, rfl⟩
      exact ⟨h_l, v'_l, State.lookup_of_update hupd_hl⟩
  · by_cases hp_sl : h_s.IsPrefixOf h_l
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_sl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at hlook_l
        rw [hlook_s] at hlook_l; injection hlook_l with heq
        injection heq with heq_l
        exact False.elim (hne heq_l)
      · have hl := hlook_l
        rw [State.lookup_append hlook_s, Val.lookup_prepend] at hl
        cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
        have hlook_s' : Ω'.lookup h_s = some v_s := State.lookup_of_update hupd_s
        refine ⟨h_s.append vh', v_l, ?_⟩
        rw [State.lookup_append hlook_s', hl]
    · have hdisj : h_s.Disjoint h_l := ⟨hp_sl, hp_ls⟩
      refine ⟨h_l, v_l, ?_⟩
      rw [State.lookup_of_update_disjoint hdisj hupd_s, hlook_l]

theorem endSharedLoan_not_insideAbs_comm_absEndDupSharedBorrow
    {Ω_l Ω'_r : State} {A : RegionAbs} {ℓ₀ : Loan} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ₀, .borrowShr ℓ₀] ++ suf)
    (hloan₀ : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ₀ v_loan))
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.absEndDupSharedBorrow hA hvals hloan₀ huniq⟩
  · have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)) (Ω₂ := Ω_l) rfl hnotAbs, hlook_s]
    obtain ⟨hupd_sl, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf)) (Ω₂ := Ω_l) rfl hnotAbs hupd_s
    have hne₀ : ℓ_s ≠ ℓ₀ := by
      have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA
      intro heq; subst heq
      refine hnoBor_s (Or.inr ⟨{ A with vals := pre ++ [.borrowShr ℓ_s] ++ suf }, ?_, ?_⟩)
      · simp only [State.updateAbsVals, List.mem_map]
        exact ⟨A, hA_mem, by simp⟩
      · simp [RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
    have hnoBor_sl := not_containsBorrowShrRes_of_updateAbsVals hA huniq hnoBor_s
      (fun z hz hzc => by
        rw [hvals] at hz; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with (hp | (rfl | rfl)) | hs
        · exact ⟨z, by simp [hp], hzc⟩
        · exact ⟨.borrowShr ℓ₀, by simp, hzc⟩
        · exact ⟨.borrowShr ℓ₀, by simp, hzc⟩
        · exact ⟨z, by simp [hs], hzc⟩)
    obtain ⟨h_l0, v_l0, hl0⟩ := hloan₀
    obtain ⟨h'_l0, v'_l0, hl0'⟩ := State.exists_loanShr_after_endSharedLoan hl0 hlook_sl hupd_sl hne₀
    have hstep_rel := StateRel.absEndDupSharedBorrow (Ω_l := { Ω'_r with abs := Ω_l.abs }) hA hvals ⟨h'_l0, v'_l0, hl0'⟩ huniq
    have hΩ'_eq : ({ Ω'_r with abs := Ω_l.abs } : State).updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀] ++ suf) = Ω'_r := by
      apply State.ext
      · intro _; rfl
      · simp only [State.updateAbsVals]; exact habs_u.symm
    rw [hΩ'_eq] at hstep_rel
    exact ⟨{ Ω'_r with abs := Ω_l.abs },
      Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_sl, hnoBor_sl, hupd_sl⟩,
      hstep_rel⟩

theorem State.containsLoanShr_of_lookup {Ω : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ v))
    (huniq : h.UniqueAbsIn Ω) :
    Ω.containsLoanShr ℓ := by
  apply Classical.byContradiction; intro hno
  exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ)
    hlook huniq (by simp [Val.countLoanShr]) (isZeroOf_countLoanShr_iff.mpr hno)

theorem endSharedLoan_not_insideAbs_comm_mergeAbs
    {Ω_l Ω'_r : State} {A₀ A₁ A : RegionAbs}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs
      (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
  · have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hnotAbs, hlook_s]
    obtain ⟨hupd_sl, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hnotAbs hupd_s
    have hlook_s_rem : Ω_rem.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hnotAbs, hlook_s]
    have hnoBor_sl : ¬ Ω_l.containsBorrowShrRes ℓ_s := by
      have ⟨hA₀_mem, hA₀_id⟩ := State.mem_abs_of_findAbs? hA₀
      have ⟨hA₁_mem, hA₁_id⟩ := State.mem_abs_of_findAbs? hA₁
      rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hnoBor_s (Or.inl ⟨id, z, hg, hc⟩)
      · by_cases hb0 : B.absId = A₀.absId
        · have hBA : B = A₀ := RegionAbs.eq_of_countP_le_one huniq₀ hA₀_mem hB hA₀_id hb0
          subst hBA
          have hA_c := MergeAbs.containsBorrowShrRes_of_left hmerge hc
          exact hnoBor_s (Or.inr ⟨A, by simp [State.pushAbs], hA_c⟩)
        · by_cases hb1 : B.absId = A₁.absId
          · have hBA : B = A₁ := RegionAbs.eq_of_countP_le_one huniq₁ hA₁_mem hB hA₁_id hb1
            subst hBA
            rcases MergeAbs.containsBorrowShrRes_of_right hmerge hc with hA_c | ⟨w, hw⟩
            · exact hnoBor_s (Or.inr ⟨A, by simp [State.pushAbs], hA_c⟩)
            · by_cases hA_br : A.containsBorrowShrRes ℓ_s = Bool.true
              · exact hnoBor_s (Or.inr ⟨A, by simp [State.pushAbs], hA_br⟩)
              · rw [Bool.not_eq_true] at hA_br
                have hno := hnoDupShr ℓ_s hc hA_br
                exact hno (State.containsLoanShr_of_lookup hlook_s_rem (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs))
          · refine hnoBor_s (Or.inr ⟨B, ?_, hc⟩)
            simp only [State.pushAbs, List.mem_append, List.mem_singleton]
            left
            simp [State.removeAbs, List.mem_filter, hB, hb0, hb1]
    obtain ⟨hupd_rem, habs_rem_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hnotAbs hupd_s
    have hnoDupShr' : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).containsLoanShr ℓ := by
      intro ℓ h1 h2
      have hno0 := hnoDupShr ℓ h1 h2
      have hne_ls : ℓ ≠ ℓ_s := fun heq => by
        subst heq
        rcases MergeAbs.containsBorrowShrRes_of_right hmerge h1 with hA_c | ⟨w, hw⟩
        · rw [hA_c] at h2; contradiction
        · by_cases hA_br : A.containsBorrowShrRes ℓ = Bool.true
          · rw [hA_br] at h2; contradiction
          · rw [Bool.not_eq_true] at hA_br
            apply (hnoDupShr ℓ h1 hA_br)
            exact State.containsLoanShr_of_lookup hlook_s_rem (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
      have hrem_eq : (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId) =
          { Ω'_r with abs := Ω_rem.abs } := by
        apply State.ext
        · intro _; rfl
        · rfl
      rw [hrem_eq]
      have hcount_eq : Val.countLoanShr ℓ v_s = Val.countLoanShr ℓ (.loanShr ℓ_s v_s) := by
        dsimp [Val.countLoanShr]; rw [beq_false_of_ne hne_ls]; simp
      have huniq_rem : h_s.UniqueAbsIn Ω_rem := Hole.uniqueAbsIn_of_insideAbs_false hnotAbs
      have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ)
        hlook_s_rem hupd_rem huniq_rem hcount_eq
      rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
      exact hiff.mpr hno0
    have hnoDupMut' : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ ∧
            A.containsLoan ℓ = Bool.false := by
      intro ℓ h1 h2
      obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ h1 h2
      have hc0 := hf0.containsLoan_false_of_lookup hlook_s_rem
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc0
      have hne_ls : ℓ ≠ ℓ_s := fun heq => by subst heq; simp at hc0
      have hvs_no := hc0.2
      have hf' : (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ := by
        have hfresh_rem' : ({ Ω'_r with abs := Ω_rem.abs } : State).FreshLoan ℓ :=
          State.FreshLoan.of_update hf0 hupd_rem (by simp [hvs_no])
        have hrem_eq : (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId) =
            { Ω'_r with abs := Ω_rem.abs } := by
          apply State.ext
          · intro _; rfl
          · rfl
        rwa [hrem_eq]
      exact ⟨hf', hA_c⟩
    have hΩ'_eq : Ω'_r = ((({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A := by
      apply State.ext
      · intro _; rfl
      · change Ω'_r.abs = (Ω_rem.pushAbs A).abs; exact habs_u
    rw [hΩ'_eq]
    exact ⟨{ Ω'_r with abs := Ω_l.abs },
      Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_sl, hnoBor_sl, hupd_sl⟩,
      StateRel.mergeAbs (Ω_l := { Ω'_r with abs := Ω_l.abs }) hA₀ hA₁ hne hmerge huniq₀ huniq₁
        hfreshAbs hnoDupShr' hnoDupMut'⟩

theorem endSharedLoan_not_insideAbs_pullback_pushAbs {Ω Ω'_r : State} {A : RegionAbs}
    (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω.pushAbs A) Ω'_r) :
    ∃ Ω', IsZeroOrOneEndSharedLoanNotAbs Ω Ω' ∧ Ω'_r = Ω'.pushAbs A ∧
      (∀ ℓ_s, ¬ (Ω.pushAbs A).containsBorrowShrRes ℓ_s →
        ¬ Ω.containsBorrowShrRes ℓ_s ∧ A.containsBorrowShrRes ℓ_s = Bool.false) := by
  have hnoBor_imp : ∀ ℓ_s, ¬ (Ω.pushAbs A).containsBorrowShrRes ℓ_s →
      ¬ Ω.containsBorrowShrRes ℓ_s ∧ A.containsBorrowShrRes ℓ_s = Bool.false := by
    intro ℓ_s hno
    refine ⟨fun hc => ?_, ?_⟩
    · rcases hc with ⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact hno (Or.inl ⟨id, z, hg, hc⟩)
      · exact hno (Or.inr ⟨B, by simp [State.pushAbs, hB], hc⟩)
    · cases hc : A.containsBorrowShrRes ℓ_s with
      | false => rfl
      | true => exact False.elim (hno (Or.inr ⟨A, by simp [State.pushAbs], hc⟩))
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω, Or.inl rfl, rfl, hnoBor_imp⟩
  · have hlook_0 : Ω.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hnotAbs, hlook_s]
    obtain ⟨hupd_0, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hnotAbs hupd_s
    have hnoBor_0 := (hnoBor_imp ℓ_s hnoBor_s).1
    have hΩ'_eq : Ω'_r = ({ Ω'_r with abs := Ω.abs } : State).pushAbs A := by
      apply State.ext
      · intro _; rfl
      · simp only [State.pushAbs]; exact habs_u
    exact ⟨{ Ω'_r with abs := Ω.abs }, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_0, hnoBor_0, hupd_0⟩, hΩ'_eq, hnoBor_imp⟩

def IsEndSharedLoanStepOn (ℓ : Loan) (Ω Ω' : State) : Prop :=
  ∃ h v,
    h.insideAbs = Bool.false ∧
    Ω.lookup h = some (.loanShr ℓ v) ∧
    ¬ Ω.containsBorrowShrRes ℓ ∧
    Ω.update h v = some Ω'

theorem IsEndSharedLoanStepOn.toZeroOrOne {ℓ : Loan} {Ω Ω' : State}
    (h : IsEndSharedLoanStepOn ℓ Ω Ω') : IsZeroOrOneEndSharedLoanNotAbs Ω Ω' :=
  let ⟨h, v, hnotAbs, hlook, hnoBor, hupd⟩ := h
  Or.inr ⟨h, ℓ, v, hnotAbs, hlook, hnoBor, hupd⟩

theorem endSharedLoan_comm_borrowShrStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan}
    (hlook_b : Ω_l.lookup h_b = some (.borrowShr ℓ₀))
    (hupd_b : Ω_l.update h_b (.borrowShr ℓ₁) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hne₀ : ℓ ≠ ℓ₀)
    (hstep : IsEndSharedLoanStepOn ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsEndSharedLoanStepOn ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowShr ℓ₀) ∧
        Ω'_l.update h'_b (.borrowShr ℓ₁) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowShr ℓ₁) := State.lookup_of_update hupd_b
  have hupd_inv : Ω_r.update h_b (.borrowShr ℓ₀) = some Ω_l := by
    rw [State.update_idem hupd_b]
    exact State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b
  have hc0 : (Val.borrowShr ℓ₀).containsBorrowShrRes ℓ = Bool.false := by
    simp only [Val.containsBorrowShrRes]; exact beq_false_of_ne hne₀
  have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
    State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_s hc0
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowShr ℓ₁) hlook_s with
    ⟨vh, rfl⟩ | hdisj
  · cases hlook_sl_opt : Ω_l.lookup h_s with
    | none => rw [State.lookup_append_none hlook_sl_opt] at hlook_b; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some (.borrowShr ℓ₀) := by
        rwa [State.lookup_append hlook_sl_opt] at hlook_b
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ :=
        State.update_append_inv hlook_sl_opt vh hupd_b
      have hw_r_eq : w_r = .loanShr ℓ v_s :=
        Option.some.inj ((State.lookup_of_update hupd_loan_r).symm.trans hlook_s)
      subst hw_r_eq
      obtain ⟨v_sl, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
      obtain ⟨Ω'_l, hupd_sl, hlook_l'_s⟩ := State.update_lookup_self hlook_sl_opt v_sl
      have hlook_new : Ω'_l.lookup (h_s.append vh') = some (.borrowShr ℓ₀) := by
        rw [State.lookup_append hlook_l'_s]; exact hv_look
      have hupd_new : Ω'_l.update (h_s.append vh') (.borrowShr ℓ₁) = some Ω'_r := by
        have h1 := State.update_append hlook_l'_s vh' hv_upd
        have h2 := State.update_idem hupd_sl v_s
        have h3 := State.update_idem hupd_loan_r v_s
        rw [h1, h2, ← h3, hupd_s]
      have hnotAbs_new : (h_s.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hnotAbs
      have huniq_new : (h_s.append vh').UniqueAbsIn Ω'_l :=
        Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_new
      exact ⟨Ω'_l, ⟨h_s, v_sl, hnotAbs, hlook_sl_opt, hnoBor_l, hupd_sl⟩,
        h_s.append vh', hlook_new, hupd_new, huniq_new⟩
  · have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ v_s) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_b] at hlook_s
    obtain ⟨Ω'_l, hupd_sl, _⟩ := State.update_lookup_self hlook_sl v_s
    obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_b hupd_sl
    rw [hupd_s] at hc₁; injection hc₁ with heq; subst heq
    have hlook_b' : Ω'_l.lookup h_b = some (.borrowShr ℓ₀) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_sl, hlook_b]
    have huniq_b' : h_b.UniqueAbsIn Ω'_l := huniq_b.of_update hupd_sl
    exact ⟨Ω'_l, ⟨h_s, v_s, hnotAbs, hlook_sl, hnoBor_l, hupd_sl⟩, h_b, hlook_b', hc₂, huniq_b'⟩

theorem endSharedLoan_comm_borrowResStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan}
    (hlook_b : Ω_l.lookup h_b = some (.borrowRes ℓ₀))
    (hupd_b : Ω_l.update h_b (.borrowRes ℓ₁) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hne₀ : ℓ ≠ ℓ₀)
    (hstep : IsEndSharedLoanStepOn ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsEndSharedLoanStepOn ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowRes ℓ₀) ∧
        Ω'_l.update h'_b (.borrowRes ℓ₁) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowRes ℓ₁) := State.lookup_of_update hupd_b
  have hupd_inv : Ω_r.update h_b (.borrowRes ℓ₀) = some Ω_l := by
    rw [State.update_idem hupd_b]
    exact State.update_self_of_lookup_uniqueAbsIn huniq_b hlook_b
  have hc0 : (Val.borrowRes ℓ₀).containsBorrowShrRes ℓ = Bool.false := by
    simp only [Val.containsBorrowShrRes]; exact beq_false_of_ne hne₀
  have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ :=
    State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_s hc0
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowRes ℓ₁) hlook_s with
    ⟨vh, rfl⟩ | hdisj
  · cases hlook_sl_opt : Ω_l.lookup h_s with
    | none => rw [State.lookup_append_none hlook_sl_opt] at hlook_b; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some (.borrowRes ℓ₀) := by
        rwa [State.lookup_append hlook_sl_opt] at hlook_b
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ :=
        State.update_append_inv hlook_sl_opt vh hupd_b
      have hw_r_eq : w_r = .loanShr ℓ v_s :=
        Option.some.inj ((State.lookup_of_update hupd_loan_r).symm.trans hlook_s)
      subst hw_r_eq
      obtain ⟨v_sl, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
      obtain ⟨Ω'_l, hupd_sl, hlook_l'_s⟩ := State.update_lookup_self hlook_sl_opt v_sl
      have hlook_new : Ω'_l.lookup (h_s.append vh') = some (.borrowRes ℓ₀) := by
        rw [State.lookup_append hlook_l'_s]; exact hv_look
      have hupd_new : Ω'_l.update (h_s.append vh') (.borrowRes ℓ₁) = some Ω'_r := by
        have h1 := State.update_append hlook_l'_s vh' hv_upd
        have h2 := State.update_idem hupd_sl v_s
        have h3 := State.update_idem hupd_loan_r v_s
        rw [h1, h2, ← h3, hupd_s]
      have hnotAbs_new : (h_s.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hnotAbs
      have huniq_new : (h_s.append vh').UniqueAbsIn Ω'_l :=
        Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_new
      exact ⟨Ω'_l, ⟨h_s, v_sl, hnotAbs, hlook_sl_opt, hnoBor_l, hupd_sl⟩,
        h_s.append vh', hlook_new, hupd_new, huniq_new⟩
  · have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ v_s) := by
      rwa [State.lookup_of_update_disjoint hdisj hupd_b] at hlook_s
    obtain ⟨Ω'_l, hupd_sl, _⟩ := State.update_lookup_self hlook_sl v_s
    obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_b hupd_sl
    rw [hupd_s] at hc₁; injection hc₁ with heq; subst heq
    have hlook_b' : Ω'_l.lookup h_b = some (.borrowRes ℓ₀) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd_sl, hlook_b]
    have huniq_b' : h_b.UniqueAbsIn Ω'_l := huniq_b.of_update hupd_sl
    exact ⟨Ω'_l, ⟨h_s, v_s, hnotAbs, hlook_sl, hnoBor_l, hupd_sl⟩, h_b, hlook_b', hc₂, huniq_b'⟩

theorem endSharedLoan_comm_rewriteBorrowShr
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hne₀ : ℓ ≠ ℓ₀)
    (hstep : IsEndSharedLoanStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsEndSharedLoanStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShr ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endSharedLoan_comm_borrowShrStep hlook hupd huniq hne₀ hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .step hrew' hlook' hupd' huniq'⟩

theorem endSharedLoan_comm_rewriteBorrowShrRes
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hne₀ : ℓ ≠ ℓ₀)
    (hstep : IsEndSharedLoanStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsEndSharedLoanStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | stepShr _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endSharedLoan_comm_borrowShrStep hlook hupd huniq hne₀ hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepShr hrew' hlook' hupd' huniq'⟩
  | stepRes _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endSharedLoan_comm_borrowResStep hlook hupd huniq hne₀ hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepRes hrew' hlook' hupd' huniq'⟩

theorem RewriteBorrowShrRes.preserves_noLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanShr ℓ) :
    ¬ Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hno
  | stepShr _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact hiff.mpr ih
  | stepRes _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact hiff.mpr ih

theorem RewriteBorrowShr.preserves_noLoanShr {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanShr ℓ) :
    ¬ Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact hno
  | step _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact hiff.mpr ih

def Val.outerLoanShr? : Val → Option Loan
  | .loanShr ℓ _ => some ℓ
  | _ => none

theorem Val.outerLoanShr?_of_update_prepend
    {v u' v' : Val} {δ₀ : ValStep} {vh : ValHole}
    (hupd : v.update (Hole.ValHole.prepend δ₀ vh) u' = some v') :
    v'.outerLoanShr? = v.outerLoanShr? := by
  induction vh generalizing u' v' with
  | here =>
    cases δ₀ <;> simp only [Hole.ValHole.prepend, Val.update, Val.lookup] at hupd <;>
      split at hupd <;> try contradiction
    all_goals rename_i hm; cases hm; simp only [Option.some.injEq] at hupd; subst hupd; rfl
  | step vh δ ih =>
    cases δ <;> simp only [Hole.ValHole.prepend, Val.update] at hupd <;>
      split at hupd <;> try contradiction
    all_goals exact ih hupd

theorem RewriteBorrowShr.exists_loanShr
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {h_loan : Hole} {ℓ : Loan} {w₂ : Val}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hlook : Ω₂.lookup h_loan = some (.loanShr ℓ w₂)) :
    ∃ w₁, Ω₁.lookup h_loan = some (.loanShr ℓ w₁) := by
  induction hrew generalizing w₂ with
  | refl => exact ⟨w₂, hlook⟩
  | @step Ω_a Ω_b h_b _ hlook_b hupd_b _ ih =>
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowShr ℓ₁) := State.lookup_of_update hupd_b
    have hatom₂ : (Val.borrowShr ℓ₁).IsAtomic := Val.isAtomic_borrowShr ℓ₁
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b₂ hatom₂ hlook with ⟨vh, heq⟩ | hdisj
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_tail, rfl⟩
      · have heq' : h_b = h_loan := by rw [heq, Hole.append_here]
        subst heq'
        rw [hlook_b₂] at hlook
        cases hlook
      · have hupd_b' := hupd_b
        rw [heq] at hupd_b'
        have hlook_b' := hlook_b
        rw [heq] at hlook_b'
        cases hlook_a : Ω_a.lookup h_loan with
        | none => rw [State.lookup_append_none hlook_a] at hlook_b'; contradiction
        | some u_a =>
          obtain ⟨u_b, hu_upd, hupd_root⟩ := State.update_append_inv hlook_a (Hole.ValHole.prepend δ vh_tail) hupd_b'
          have hu_b_eq : u_b = .loanShr ℓ w₂ :=
            Option.some.inj ((State.lookup_of_update hupd_root).symm.trans hlook)
          subst hu_b_eq
          have h_outer : u_a.outerLoanShr? = some ℓ := by
            rw [← Val.outerLoanShr?_of_update_prepend hu_upd]; rfl
          cases u_a with
          | loanShr ℓ_orig w_a =>
            simp only [Val.outerLoanShr?, Option.some.injEq] at h_outer; subst h_outer
            exact ih hlook_a
          | _ => cases h_outer
    · rw [State.lookup_of_update_disjoint hdisj hupd_b] at hlook
      exact ih hlook

theorem RewriteBorrowShr.preserves_noLoanMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanMut ℓ) :
    ¬ Ω₂.containsLoanMut ℓ := by
  induction hrew with
  | refl => exact hno
  | step _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ).toHoleAdditive hlook hupd huniq rfl
    rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at hiff
    exact hiff.mpr ih

theorem RewriteBorrowShr.preserves_noBorrowMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsBorrowMut ℓ) :
    ¬ Ω₂.containsBorrowMut ℓ := by
  induction hrew with
  | refl => exact hno
  | step _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ).toHoleAdditive hlook hupd huniq rfl
    rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at hiff
    exact hiff.mpr ih

theorem endSharedLoan_preserve_noLoanShrMut_disjoint
    {Ω_l Ω'_l : State} {h_s h_loan : Hole} {v_l v_s : Val} {ℓ_s ℓ' : Loan}
    (hdisj : h_loan.Disjoint h_s)
    (hnotAbs : h_s.insideAbs = Bool.false)
    (hlook_loan : Ω_l.lookup h_loan = some v_l)
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s))
    (hupd_s : Ω_l.update h_s v_s = some Ω'_l)
    (hne : ℓ' ≠ ℓ_s)
    (hno : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
      ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
  intro Ω'_c hupd_c'
  obtain ⟨Ω_c0, hupd_c0, _⟩ := State.update_lookup_self hlook_loan (.lit .unit)
  obtain ⟨hc0_ls, hc0_lm, hc0_bm⟩ := hno Ω_c0 hupd_c0
  obtain ⟨Ω_ce, hce_1, hce_2⟩ := State.update_comm_of_disjoint hdisj hupd_c0 hupd_s
  rw [hupd_c'] at hce_2; injection hce_2 with e; subst e
  have hlook_s_c0 : Ω_c0.lookup h_s = some (.loanShr ℓ_s v_s) := by
    rw [State.lookup_of_update_disjoint hdisj hupd_c0, hlook_s]
  have huniq_s0 := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c0) hnotAbs
  have hls_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ')
    hlook_s_c0 hce_1 huniq_s0 (by simp [Val.countLoanShr, beq_false_of_ne hne])
  have hlm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ').toHoleAdditive
    hlook_s_c0 hce_1 huniq_s0 (by simp [Val.countLoanMut])
  have hbm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ').toHoleAdditive
    hlook_s_c0 hce_1 huniq_s0 (by simp [Val.countBorrowMut])
  rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hls_iff
  rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at hlm_iff
  rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at hbm_iff
  exact ⟨hls_iff.mpr hc0_ls, hlm_iff.mpr hc0_lm, hbm_iff.mpr hc0_bm⟩

theorem SharedReborrowVal.endSharedLoan_keep {Ω : State} {v v_k v_f v_k' : Val}
    (hpart : SharedReborrowVal Ω v v_k v_f)
    {vh_k : ValHole} {ℓ : Loan} {w_k : Val}
    (hlook_k : v_k.lookup vh_k = some (.loanShr ℓ w_k))
    (hupd_k : v_k.update vh_k w_k = some v_k') :
    ∃ vh_v w v',
      v.lookup vh_v = some (.loanShr ℓ w) ∧
      v.update vh_v w = some v' ∧
      SharedReborrowVal Ω v' v_k' v_f ∧
      v'.allLoansShr.Sublist v.allLoansShr := by
  induction hpart generalizing vh_k v_k' with
  | lit l =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_k; cases heq
  | borrowShr ℓ' =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hlook_k; cases heq
  | sym hplain _ _ _ =>
    have hp := Val.isPlainVal_of_lookup hplain hlook_k; simp [Val.isPlainVal] at hp
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k
      rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k, hv_upd, rfl⟩
      obtain ⟨vh_v, w, v', hlook, hupd, hpart', hsub⟩ := ih hlook_k hv_upd
      refine ⟨Hole.ValHole.prepend .left vh_v, w, .left v' τ, ?_, ?_, .left τ hpart', hsub⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
      · rw [Val.update_prepend]; simp [hupd]
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k
      rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k, hv_upd, rfl⟩
      obtain ⟨vh_v, w, v', hlook, hupd, hpart', hsub⟩ := ih hlook_k hv_upd
      refine ⟨Hole.ValHole.prepend .right vh_v, w, .right v' τ, ?_, ?_, .right τ hpart', hsub⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
      · rw [Val.update_prepend]; simp [hupd]
  | @pair a a_k a_f b b_k b_f ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      · rw [Val.update_prepend] at hupd_k
        rcases Option.map_eq_some_iff.mp hupd_k with ⟨a'_k, ha_upd, rfl⟩
        obtain ⟨vh_v, w, a', hlook, hupd, hpart', hsub⟩ := iha hlook_k ha_upd
        refine ⟨Hole.ValHole.prepend .fst vh_v, w, .pair a' _, ?_, ?_, .pair hpart' hb hdisj, hsub.append (List.Sublist.refl _)⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
      · rw [Val.update_prepend] at hupd_k
        rcases Option.map_eq_some_iff.mp hupd_k with ⟨b'_k, hb_upd, rfl⟩
        obtain ⟨vh_v, w, b', hlook, hupd, hpart', hsub⟩ := ihb hlook_k hb_upd
        refine ⟨Hole.ValHole.prepend .snd vh_v, w, .pair _ b', ?_, ?_, .pair ha hpart' hdisj, (List.Sublist.refl _).append hsub⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
  | @loanShr_keep ℓ₀ v₀ v₀_k _ hinner ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_k
      rcases hlook_k with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd_k
      subst hupd_k
      exact ⟨.here, v₀, v₀, rfl, rfl, hinner, List.Sublist.cons ℓ₀ (List.Sublist.refl _)⟩
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k
      rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k, hv_upd, rfl⟩
      obtain ⟨vh_v, w, v', hlook, hupd, hpart', hsub⟩ := ih hlook_k hv_upd
      refine ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ₀ v', ?_, ?_, .loanShr_keep hpart', List.Sublist.cons_cons ℓ₀ hsub⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
      · rw [Val.update_prepend]; simp [hupd]
  | @loanShr_fresh ℓ₀ _ _ _ _ ih =>
    obtain ⟨vh_v, w, v', hlook, hupd, hpart', hsub⟩ := ih hlook_k hupd_k
    refine ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ₀ v', ?_, ?_, .loanShr_fresh hpart', List.Sublist.cons_cons ℓ₀ hsub⟩
    · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
    · rw [Val.update_prepend]; simp [hupd]

theorem SharedReborrowVal.endSharedLoan_fresh {Ω : State} {v v_k v_f v_f' : Val}
    (hpart : SharedReborrowVal Ω v v_k v_f)
    {vh_f : ValHole} {ℓ : Loan} {w_f : Val}
    (hlook_f : v_f.lookup vh_f = some (.loanShr ℓ w_f))
    (hupd_f : v_f.update vh_f w_f = some v_f') :
    ∃ vh_v w v',
      v.lookup vh_v = some (.loanShr ℓ w) ∧
      v.update vh_v w = some v' ∧
      SharedReborrowVal Ω v' v_k v_f' ∧
      v'.allLoansShr.Sublist v.allLoansShr ∧
      (∀ σ, v_f'.containsSym σ = v_f.containsSym σ) := by
  induction hpart generalizing vh_f v_f' with
  | lit l =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_f; cases heq
  | borrowShr ℓ' =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hlook_f; cases heq
  | sym hplain _ _ _ =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_sym _ _) hlook_f; cases heq
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f
      rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f, hv_upd, rfl⟩
      obtain ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hsym⟩ := ih hlook_f hv_upd
      refine ⟨Hole.ValHole.prepend .left vh_v, w, .left v' τ, ?_, ?_, .left τ hpart', hsub, ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
      · rw [Val.update_prepend]; simp [hupd]
      · intro σ; simp [Val.containsSym, hsym σ]
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f
      rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f, hv_upd, rfl⟩
      obtain ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hsym⟩ := ih hlook_f hv_upd
      refine ⟨Hole.ValHole.prepend .right vh_v, w, .right v' τ, ?_, ?_, .right τ hpart', hsub, ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
      · rw [Val.update_prepend]; simp [hupd]
      · intro σ; simp [Val.containsSym, hsym σ]
  | @pair a a_k a_f b b_k b_f ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_f
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      · rw [Val.update_prepend] at hupd_f
        rcases Option.map_eq_some_iff.mp hupd_f with ⟨a'_f, ha_upd, rfl⟩
        obtain ⟨vh_v, w, a', hlook, hupd, hpart', hsub, hsym⟩ := iha hlook_f ha_upd
        have hdisj' : ∀ σ, a'_f.containsSym σ = Bool.false ∨ b_f.containsSym σ = Bool.false := by
          intro σ
          rw [hsym σ]
          exact hdisj σ
        refine ⟨Hole.ValHole.prepend .fst vh_v, w, .pair a' _, ?_, ?_, .pair hpart' hb hdisj', hsub.append (List.Sublist.refl _), ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
        · intro σ; simp [Val.containsSym, hsym σ]
      · rw [Val.update_prepend] at hupd_f
        rcases Option.map_eq_some_iff.mp hupd_f with ⟨b'_f, hb_upd, rfl⟩
        obtain ⟨vh_v, w, b', hlook, hupd, hpart', hsub, hsym⟩ := ihb hlook_f hb_upd
        have hdisj' : ∀ σ, a_f.containsSym σ = Bool.false ∨ b'_f.containsSym σ = Bool.false := by
          intro σ
          rw [hsym σ]
          exact hdisj σ
        refine ⟨Hole.ValHole.prepend .snd vh_v, w, .pair _ b', ?_, ?_, .pair ha hpart' hdisj', (List.Sublist.refl _).append hsub, ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
        · rw [Val.update_prepend]; simp [hupd]
        · intro σ; simp [Val.containsSym, hsym σ]
  | @loanShr_keep ℓ₀ _ _ _ _ ih =>
    obtain ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hsym⟩ := ih hlook_f hupd_f
    refine ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ₀ v', ?_, ?_, .loanShr_keep hpart', List.Sublist.cons_cons ℓ₀ hsub, ?_⟩
    · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
    · rw [Val.update_prepend]; simp [hupd]
    · intro σ; exact hsym σ
  | @loanShr_fresh ℓ₀ v₀ _ v₀_f hinner ih =>
    rcases Hole.ValHole.cases_head vh_f with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hlook_f
      rcases hlook_f with ⟨rfl, rfl⟩
      simp only [Val.update, Option.some.injEq] at hupd_f
      subst hupd_f
      exact ⟨.here, v₀, v₀, rfl, rfl, hinner, List.Sublist.cons ℓ₀ (List.Sublist.refl _), fun σ => by simp [Val.containsSym]⟩
    · rw [Val.lookup_prepend] at hlook_f
      cases δ₀ <;> simp [Val.lookup] at hlook_f
      rw [Val.update_prepend] at hupd_f
      rcases Option.map_eq_some_iff.mp hupd_f with ⟨v'_f, hv_upd, rfl⟩
      obtain ⟨vh_v, w, v', hlook, hupd, hpart', hsub, hsym⟩ := ih hlook_f hv_upd
      refine ⟨Hole.ValHole.prepend .loanShr vh_v, w, .loanShr ℓ₀ v', ?_, ?_, .loanShr_fresh hpart', List.Sublist.cons_cons ℓ₀ hsub, ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook
      · rw [Val.update_prepend]; simp [hupd]
      · intro σ; simp [Val.containsSym, hsym σ]

theorem ne_of_mem_allLoansShr_disjoint_loanShr
    {Ω_l : State} {h_loan h_s : Hole} {v : Val} {ℓ₀ ℓ_s ℓ' : Loan} {v_s : Val}
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s))
    (hdisj : h_loan.Disjoint h_s)
    (hnotAbs_s : h_s.insideAbs = Bool.false)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ')
    (hmem : ℓ' ∈ v.allLoansShr) :
    ℓ' ≠ ℓ_s := by
  rintro rfl
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook_loan (.lit .unit)
  have hno := huniqInner Ω_c hupd_c ℓ' hmem
  have hlook_s_c : Ω_c.lookup h_s = some (.loanShr ℓ' v_s) := by
    rw [State.lookup_of_update_disjoint hdisj hupd_c, hlook_s]
  have hpos : (Val.loanShr ℓ' v_s).countLoanShr ℓ' > 0 := by simp [Val.countLoanShr]; omega
  exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ')
    hlook_s_c (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_s) hpos
    (isZeroOf_countLoanShr_iff.mpr hno)

theorem endSharedLoan_comm_disjoint_loanShr
    {Ω_l Ω₁ Ω'₁ : State} {h_loan h_s : Hole} {v_l w_l v_s : Val} {ℓ_a ℓ_b ℓ : Loan}
    (hdisj : h_loan.Disjoint h_s)
    (hnotAbs : h_s.insideAbs = Bool.false)
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ_a v_l))
    (hupd_loan : Ω_l.update h_loan (.loanShr ℓ_b w_l) = some Ω₁)
    (huniq_loan : h_loan.UniqueAbsIn Ω_l)
    (hlook_s : Ω₁.lookup h_s = some (.loanShr ℓ v_s))
    (_hnoBor_s : ¬ Ω₁.containsBorrowShrRes ℓ)
    (hupd_s : Ω₁.update h_s v_s = some Ω'₁)
    (hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ) :
    ∃ Ω'_l,
      IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧
      Ω'_l.lookup h_loan = some (.loanShr ℓ_a v_l) ∧
      Ω'_l.update h_loan (.loanShr ℓ_b w_l) = some Ω'₁ ∧
      h_loan.UniqueAbsIn Ω'_l ∧
      Ω_l.lookup h_s = some (.loanShr ℓ v_s) ∧
      Ω_l.update h_s v_s = some Ω'_l := by
  have hlook_s_l : Ω_l.lookup h_s = some (.loanShr ℓ v_s) := by
    rwa [State.lookup_of_update_disjoint hdisj hupd_loan] at hlook_s
  obtain ⟨Ω'_l, hupd_s_l, _⟩ := State.update_lookup_self hlook_s_l v_s
  obtain ⟨Ω'_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj hupd_loan hupd_s_l
  rw [hupd_s] at hc₁; injection hc₁ with heq; subst heq
  have hlook_loan' : Ω'_l.lookup h_loan = some (.loanShr ℓ_a v_l) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd_s_l, hlook_loan]
  have huniq_loan' : h_loan.UniqueAbsIn Ω'_l := huniq_loan.of_update hupd_s_l
  have hstep_l : IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l :=
    Or.inr ⟨h_s, ℓ, v_s, hnotAbs, hlook_s_l, hnoBor_l, hupd_s_l⟩
  exact ⟨Ω'_l, hstep_l, hlook_loan', hc₂, huniq_loan', hlook_s_l, hupd_s_l⟩

theorem endSharedLoan_comm_prefix_loanShr
    {Ω_l Ω₁ Ω'₁ : State} {h_loan h_s : Hole} {v_l w_l v_s : Val} {ℓ_a ℓ_b ℓ : Loan}
    (hp : h_s.IsPrefixOf h_loan)
    (hne : ℓ ≠ ℓ_b)
    (hnotAbs : h_s.insideAbs = Bool.false)
    (hlook_loan : Ω_l.lookup h_loan = some (.loanShr ℓ_a v_l))
    (hupd_loan : Ω_l.update h_loan (.loanShr ℓ_b w_l) = some Ω₁)
    (hlook_s : Ω₁.lookup h_s = some (.loanShr ℓ v_s))
    (hupd_s : Ω₁.update h_s v_s = some Ω'₁)
    (hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ) :
    ∃ Ω'_l h'_loan v_sl vh',
      IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧
      Ω'_l.lookup h'_loan = some (.loanShr ℓ_a v_l) ∧
      Ω'_l.update h'_loan (.loanShr ℓ_b w_l) = some Ω'₁ ∧
      h'_loan.UniqueAbsIn Ω'_l ∧
      Ω_l.lookup h_s = some (.loanShr ℓ v_sl) ∧
      Ω_l.update h_s v_sl = some Ω'_l ∧
      h_loan = h_s.append (Hole.ValHole.prepend .loanShr vh') ∧
      h'_loan = h_s.append vh' ∧
      v_sl.lookup vh' = some (.loanShr ℓ_a v_l) := by
  obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
  cases hloan_l_opt : Ω_l.lookup h_s with
  | none => rw [State.lookup_append_none hloan_l_opt] at hlook_loan; contradiction
  | some u_s =>
    have hw_look : u_s.lookup vh = some (.loanShr ℓ_a v_l) := by
      rwa [State.lookup_append hloan_l_opt] at hlook_loan
    obtain ⟨w_r, hw_upd, hupd_loan_1⟩ := State.update_append_inv hloan_l_opt vh hupd_loan
    have hw_r_eq : w_r = .loanShr ℓ v_s :=
      Option.some.inj ((State.lookup_of_update hupd_loan_1).symm.trans hlook_s)
    subst hw_r_eq
    obtain ⟨v_sl, vh', rfl, rfl, hv_look, hv_upd⟩ :=
      Val.loanShr_of_update_ne_loanShr hw_look hw_upd (fun heq => hne (by injection heq with h; exact h.symm))
    obtain ⟨Ω'_l, hupd_l, hlook_l'_s⟩ := State.update_lookup_self hloan_l_opt v_sl
    have hlook_new : Ω'_l.lookup (h_s.append vh') = some (.loanShr ℓ_a v_l) := by
      rw [State.lookup_append hlook_l'_s]; exact hv_look
    have hupd_new : Ω'_l.update (h_s.append vh') (.loanShr ℓ_b w_l) = some Ω'₁ := by
      have h1 := State.update_append hlook_l'_s vh' hv_upd
      have h2 := State.update_idem hupd_l v_s
      have h3 := State.update_idem hupd_loan_1 v_s
      rw [h1, h2, ← h3, hupd_s]
    have hnotAbs_new : (h_s.append vh').insideAbs = Bool.false := by
      rw [Hole.insideAbs_append]; exact hnotAbs
    have huniq_new : (h_s.append vh').UniqueAbsIn Ω'_l :=
      Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_new
    exact ⟨Ω'_l, h_s.append vh', v_sl, vh',
      (Or.inr ⟨h_s, ℓ, v_sl, hnotAbs, hloan_l_opt, hnoBor_l, hupd_l⟩),
      hlook_new, hupd_new, huniq_new, rfl, hupd_l, rfl, rfl, hv_look⟩

theorem ne_of_mem_allLoansShr_prefix_loanShr
    {Ω_l : State} {h_s h_loan : Hole} {v_sl : Val} {ℓ_s ℓ_a ℓ' : Loan} {v_l : Val} {vh' : ValHole}
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ_s v_sl))
    (h_loan_eq : h_loan = h_s.append (Hole.ValHole.prepend .loanShr vh'))
    (hv_look : v_sl.lookup vh' = some (.loanShr ℓ_a v_l))
    (hnotAbs : h_s.insideAbs = Bool.false)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c → ¬ Ω_c.containsLoanShr ℓ') :
    ℓ' ≠ ℓ_s := by
  rintro rfl
  obtain ⟨v'_sl, hv_upd, _⟩ := Val.update_lookup_self v_sl vh' hv_look (.lit .unit)
  have hw_upd : (Val.loanShr ℓ' v_sl).update (Hole.ValHole.prepend .loanShr vh') (.lit .unit) = some (.loanShr ℓ' v'_sl) := by
    rw [Val.update_prepend]; simp [hv_upd]
  have hupd_c_eq : Ω_l.update h_loan (.lit .unit) = Ω_l.update h_s (.loanShr ℓ' v'_sl) := by
    rw [h_loan_eq]
    exact State.update_append hlook_s _ hw_upd
  obtain ⟨Ω_c, hupd_s_c, hlook_s_c⟩ := State.update_lookup_self hlook_s (.loanShr ℓ' v'_sl)
  have hupd_c : Ω_l.update h_loan (.lit .unit) = some Ω_c := by
    rw [hupd_c_eq, hupd_s_c]
  have hno := huniqInner Ω_c hupd_c
  have huniq_s := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c) hnotAbs
  have hpos : (Val.loanShr ℓ' v'_sl).countLoanShr ℓ' > 0 := by simp [Val.countLoanShr]; omega
  exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ')
    hlook_s_c huniq_s hpos (isZeroOf_countLoanShr_iff.mpr hno)

theorem endSharedLoan_preserve_noLoanShrMut_prefix
    {Ω_l Ω'_l : State} {h_s h_loan h'_loan : Hole} {v_sl : Val} {ℓ_s ℓ_a ℓ' : Loan} {v_l : Val} {vh' : ValHole}
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ_s v_sl))
    (hupd_s : Ω_l.update h_s v_sl = some Ω'_l)
    (hnotAbs : h_s.insideAbs = Bool.false)
    (h_loan_eq : h_loan = h_s.append (Hole.ValHole.prepend .loanShr vh'))
    (h'_loan_eq : h'_loan = h_s.append vh')
    (hv_look : v_sl.lookup vh' = some (.loanShr ℓ_a v_l))
    (hne : ℓ' ≠ ℓ_s)
    (hno : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∀ Ω'_c, Ω'_l.update h'_loan (.lit .unit) = some Ω'_c →
      ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
  intro Ω'_c hupd'_c
  obtain ⟨v'_sl, hv_upd, _⟩ := Val.update_lookup_self v_sl vh' hv_look (.lit .unit)
  have hw_upd : (Val.loanShr ℓ_s v_sl).update (Hole.ValHole.prepend .loanShr vh') (.lit .unit) = some (.loanShr ℓ_s v'_sl) := by
    rw [Val.update_prepend]
    simp [Val.update, hv_upd]
  have hupd_c_eq : Ω_l.update h_loan (.lit .unit) = Ω_l.update h_s (.loanShr ℓ_s v'_sl) := by
    rw [h_loan_eq]
    exact State.update_append hlook_s _ hw_upd
  obtain ⟨Ω_c, hupd_s_c, hlook_s_c⟩ := State.update_lookup_self hlook_s (.loanShr ℓ_s v'_sl)
  have hupd_c : Ω_l.update h_loan (.lit .unit) = some Ω_c := by
    rw [hupd_c_eq, hupd_s_c]
  obtain ⟨hc_ls, hc_lm, hc_bm⟩ := hno Ω_c hupd_c
  have hlook_l'_s : Ω'_l.lookup h_s = some v_sl := State.lookup_of_update hupd_s
  have hupd'_c_eq : Ω'_l.update h'_loan (.lit .unit) = Ω'_l.update h_s v'_sl := by
    rw [h'_loan_eq]
    exact State.update_append hlook_l'_s vh' hv_upd
  have hupd_idem : Ω'_l.update h_s v'_sl = Ω_l.update h_s v'_sl :=
    State.update_idem hupd_s v'_sl
  have hupd_c_idem : Ω_c.update h_s v'_sl = Ω_l.update h_s v'_sl :=
    State.update_idem hupd_s_c v'_sl
  rw [hupd'_c_eq, hupd_idem, ← hupd_c_idem] at hupd'_c
  have huniq_s := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c) hnotAbs
  have hls_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ')
    hlook_s_c hupd'_c huniq_s (by simp [Val.countLoanShr, beq_false_of_ne hne])
  have hlm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ').toHoleAdditive
    hlook_s_c hupd'_c huniq_s (by simp [Val.countLoanMut])
  have hbm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ').toHoleAdditive
    hlook_s_c hupd'_c huniq_s (by simp [Val.countBorrowMut])
  rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hls_iff
  rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at hlm_iff
  rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at hbm_iff
  exact ⟨hls_iff.mpr hc_ls, hlm_iff.mpr hc_lm, hbm_iff.mpr hc_bm⟩

theorem endSharedLoan_step_preserves_freshSym {Ω Ω' : State}
    (hs : IsZeroOrOneEndSharedLoanNotAbs Ω Ω') {σ : SymId} (hf : Ω.FreshSym σ) : Ω'.FreshSym σ := by
  rcases hs with rfl | ⟨h, ℓ, v, _, hlook, _, hupd⟩
  · exact hf
  · have hv_no : v.containsSym σ = Bool.false :=
      hf.containsSym_false_of_lookup (h := .step h .loanShr) (by simp [State.lookup, hlook])
    exact State.FreshSym.of_update hf hupd hv_no

theorem endSharedLoan_step_preserves_freshLoan {Ω Ω' : State} {ℓ' : Loan}
    (hs : IsZeroOrOneEndSharedLoanNotAbs Ω Ω') (hf : Ω.FreshLoan ℓ') : Ω'.FreshLoan ℓ' := by
  rcases hs with rfl | ⟨h, ℓ, v, _, hlook, _, hupd⟩
  · exact hf
  · have hv_no : v.containsLoan ℓ' = Bool.false := by
      have hc := hf.containsLoan_false_of_lookup hlook
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    exact State.FreshLoan.of_update hf hupd hv_no

theorem endSharedLoan_step_preserves_freshAbsId {Ω Ω' : State} {absId : AbsId}
    (hs : IsZeroOrOneEndSharedLoanNotAbs Ω Ω') (hf : Ω.FreshAbsId absId) : Ω'.FreshAbsId absId := by
  rcases hs with rfl | ⟨h, ℓ, v, hnotAbs, _, _, hupd⟩
  · exact hf
  · have habs : Ω'.abs = Ω.abs :=
      (State.update_of_env_eq_not_insideAbs (Ω₁ := Ω) (Ω₂ := Ω) rfl hnotAbs hupd).2
    rintro ⟨A, hA, hid⟩
    rw [habs] at hA
    exact hf ⟨A, hA, hid⟩

theorem endSharedLoan_not_insideAbs_comm_reborrowSharedBorrow
    {Ω_l Ω₁ Ω_r Ω'_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {absId : AbsId} {regions : List RegionVar}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω_r)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq⟩
  · have hlook_s0 : Ω_r.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_r.pushAbs A) (Ω₂ := Ω_r) rfl hnotAbs, hlook_s]
    obtain ⟨hupd_s0, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_r.pushAbs A) (Ω₂ := Ω_r) rfl hnotAbs hupd_s
    have hnoBor_s0 : ¬ Ω_r.containsBorrowShrRes ℓ_s := fun hc => by
      rcases hc with ⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact hnoBor_s (Or.inl ⟨id, z, hg, hc⟩)
      · exact hnoBor_s (Or.inr ⟨B, by simp [State.pushAbs, hB], hc⟩)
    have hstep_on : IsEndSharedLoanStepOn ℓ_s Ω_r { Ω'_r with abs := Ω_r.abs } :=
      ⟨h_s, v_s, hnotAbs, hlook_s0, hnoBor_s0, hupd_s0⟩
    have hA_no : A.containsBorrowShrRes ℓ_s = Bool.false := by
      cases hc : A.containsBorrowShrRes ℓ_s with
      | false => rfl
      | true => exact False.elim (hnoBor_s (Or.inr ⟨A, List.mem_append_right _ (List.mem_singleton_self A), hc⟩))
    have hne₀ : ℓ_s ≠ ℓ₀ := by
      intro heq; subst heq
      have : A.containsBorrowShrRes ℓ_s = Bool.true := by
        simp [A, RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
      rw [this] at hA_no; contradiction
    have hvf_no : v_fresh.containsBorrowShrRes ℓ_s = Bool.false := by
      have : A.containsBorrowShrRes ℓ_s = ((ℓ_s == ℓ₀) || v_fresh.containsBorrowShrRes ℓ_s) := by
        simp [A, RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
      rw [this] at hA_no
      simp only [beq_false_of_ne hne₀, Bool.false_or] at hA_no
      exact hA_no
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := endSharedLoan_comm_rewriteBorrowShr hrew hne₀ hstep_on
    obtain ⟨h_s', v_s', hnotAbs', hlook_s', hnoBor_1, hupd_s'⟩ := hstep₁
    have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l := by
      rw [State.update_idem hupd]
      exact State.update_self_of_lookup_uniqueAbsIn huniq hloan
    have hlook_vk := State.lookup_of_update hupd
    have hvk_no : v_keep.containsBorrowShrRes ℓ_s = Bool.false := by
      have hc := Val.containsBorrowShrRes_false_of_lookup_not hlook_vk hnoBor_1
      simp only [Val.containsBorrowShrRes] at hc
      exact hc
    have hv_no : v.containsBorrowShrRes ℓ_s = Bool.false := by
      rw [SharedReborrowVal.containsBorrowShrRes_eq hpart ℓ_s, hvk_no, hvf_no]; rfl
    have hu_no : (Val.loanShr ℓ₀ v).containsBorrowShrRes ℓ_s = Bool.false := by
      simp only [Val.containsBorrowShrRes]; exact hv_no
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s :=
      State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_1 hu_no
    have hΩ'_eq : Ω'_r = ({ Ω'_r with abs := Ω_r.abs } : State).pushAbs A := by
      apply State.ext
      · intro _; rfl
      · simp only [State.pushAbs, A]; exact habs_u
    by_cases hp_s : h_s'.IsPrefixOf h_loan
    · obtain ⟨Ω'_l, h'_loan, v_sl, vh', hstep_l, hlook'_loan, hupd'_loan, huniq'_loan,
        hlook_s_l, hupd_s_l, hloan_eq, h'_loan_eq, hv_look⟩ :=
        endSharedLoan_comm_prefix_loanShr hp_s hne₀ hnotAbs' hloan hupd hlook_s' hupd_s' hnoBor_l
      have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh :=
        hpart.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
      have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
        endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
      have hfreshAbs' : Ω'_l.FreshAbsId absId :=
        endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
      have huniqInner' : ∀ Ω'_c, Ω'_l.update h'_loan (.lit .unit) = some Ω'_c →
          ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
        intro Ω'_c hupd_c' ℓ' hmem
        have hne' := ne_of_mem_allLoansShr_prefix_loanShr hlook_s_l hloan_eq hv_look hnotAbs'
          (fun Ω_c hc => (huniqInner Ω_c hc ℓ' hmem).1)
        exact endSharedLoan_preserve_noLoanShrMut_prefix
          hlook_s_l hupd_s_l hnotAbs' hloan_eq h'_loan_eq hv_look hne'
          (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
      rw [hΩ'_eq]
      exact ⟨Ω'_l, hstep_l,
        StateRel.reborrowSharedBorrow (hnodupInner := hnodupInner) (huniqInner := huniqInner') (huniq := huniq'_loan)
          hlook'_loan hpart' hfreshLoan' hfreshAbs' hupd'_loan hrew'⟩
    · by_cases hp_ls : h_loan.IsPrefixOf h_s'
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_ls
        have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_rest, rfl⟩
        · simp only [Hole.append] at hlook_s'
          rw [hlook_loan_1] at hlook_s'; injection hlook_s' with heq
          injection heq with heq_l
          exact False.elim (hne₀ heq_l.symm)
        · have hl := hlook_s'
          rw [State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
          have hlook_keep : v_keep.lookup vh_rest = some (.loanShr ℓ_s v_s') := by simpa [Val.lookup] using hl
          obtain ⟨w_keep, hw_upd, hupd_loan_1⟩ :=
            State.update_append_inv hlook_loan_1 (Hole.ValHole.prepend .loanShr vh_rest) hupd_s'
          rw [Val.update_prepend] at hw_upd
          rcases Option.map_eq_some_iff.mp hw_upd with ⟨v_keep', hv_keep_upd, rfl⟩
          obtain ⟨vh_v, w, v', hlook_v, hupd_v, hpart', hsub⟩ :=
            SharedReborrowVal.endSharedLoan_keep hpart hlook_keep hv_keep_upd
          let h_s_l := h_loan.append (Hole.ValHole.prepend .loanShr vh_v)
          have hlook_s_l : Ω_l.lookup h_s_l = some (.loanShr ℓ_s w) := by
            rw [State.lookup_append hloan, Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
          have hw_upd_l : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_v) w = some (.loanShr ℓ₀ v') := by
            rw [Val.update_prepend]; simp [hupd_v]
          have hupd_s_l_eq : Ω_l.update h_s_l w = Ω_l.update h_loan (.loanShr ℓ₀ v') :=
            State.update_append hloan _ hw_upd_l
          obtain ⟨Ω'_l, hupd_loan_l', hlook_loan'_l⟩ := State.update_lookup_self hloan (.loanShr ℓ₀ v')
          have hupd_s_l : Ω_l.update h_s_l w = some Ω'_l := by rw [hupd_s_l_eq, hupd_loan_l']
          have hnotAbs_loan : h_loan.insideAbs = Bool.false := by
            have hnot := hnotAbs'
            rwa [Hole.insideAbs_append] at hnot
          have hnotAbs_s_l : h_s_l.insideAbs = Bool.false := by
            rw [Hole.insideAbs_append]; exact hnotAbs_loan
          have hstep_l : IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l :=
            Or.inr ⟨h_s_l, ℓ_s, w, hnotAbs_s_l, hlook_s_l, hnoBor_l, hupd_s_l⟩
          have hupd'_loan : Ω'_l.update h_loan (.loanShr ℓ₀ v_keep') = some Ω'₁ := by
            have h1 : Ω'_l.update h_loan (.loanShr ℓ₀ v_keep') = Ω_l.update h_loan (.loanShr ℓ₀ v_keep') :=
              State.update_idem hupd_loan_l' _
            have h2 : Ω₁.update h_loan (.loanShr ℓ₀ v_keep') = Ω_l.update h_loan (.loanShr ℓ₀ v_keep') :=
              State.update_idem hupd _
            rw [h1, ← h2, hupd_loan_1]
          have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_loan_l'
          have hpart'' : SharedReborrowVal Ω'_l v' v_keep' v_fresh :=
            hpart'.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
          have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
            endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
          have hfreshAbs' : Ω'_l.FreshAbsId absId :=
            endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
          have hnodupInner' : v'.allLoansShr.Nodup := hsub.nodup hnodupInner
          have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
              ∀ ℓ' ∈ v'.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
            intro Ω'_c hupd_c' ℓ' hmem
            have hupd_c : Ω_l.update h_loan (.lit .unit) = some Ω'_c := by
              rw [← State.update_idem hupd_loan_l' (.lit .unit), hupd_c']
            exact huniqInner Ω'_c hupd_c ℓ' (hsub.subset hmem)
          rw [hΩ'_eq]
          exact ⟨Ω'_l, hstep_l,
            StateRel.reborrowSharedBorrow (hnodupInner := hnodupInner') (huniqInner := huniqInner') (huniq := huniq'_loan)
              hlook_loan'_l hpart'' hfreshLoan' hfreshAbs' hupd'_loan hrew'⟩
      · have hdisj : h_loan.Disjoint h_s' := ⟨hp_ls, hp_s⟩
        obtain ⟨Ω'_l, hstep_l, hlook'_loan, hupd'_loan, huniq'_loan, hlook_s_l, hupd_s_l⟩ :=
          endSharedLoan_comm_disjoint_loanShr hdisj hnotAbs' hloan hupd huniq hlook_s' hnoBor_1 hupd_s' hnoBor_l
        have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh :=
          hpart.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
        have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
          endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
        have hfreshAbs' : Ω'_l.FreshAbsId absId :=
          endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
        have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
            ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
          intro Ω'_c hupd_c' ℓ' hmem
          have hne' := ne_of_mem_allLoansShr_disjoint_loanShr hloan hlook_s_l hdisj hnotAbs'
            (fun Ω_c hc ℓ' hm => (huniqInner Ω_c hc ℓ' hm).1) hmem
          exact endSharedLoan_preserve_noLoanShrMut_disjoint
            hdisj hnotAbs' hloan hlook_s_l hupd_s_l hne'
            (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
        rw [hΩ'_eq]
        exact ⟨Ω'_l, hstep_l,
          StateRel.reborrowSharedBorrow (hnodupInner := hnodupInner) (huniqInner := huniqInner') (huniq := huniq'_loan)
            hlook'_loan hpart' hfreshLoan' hfreshAbs' hupd'_loan hrew'⟩

theorem endSharedLoan_not_insideAbs_comm_reborrowSharedLoan
    {Ω_l Ω₁ Ω₂ Ω'_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq⟩
  · have hlook_s0 : Ω₂.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω₂.pushAbs A) (Ω₂ := Ω₂) rfl hnotAbs, hlook_s]
    obtain ⟨hupd_s0, habs_u⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₂.pushAbs A) (Ω₂ := Ω₂) rfl hnotAbs hupd_s
    have hnoBor_s0 : ¬ Ω₂.containsBorrowShrRes ℓ_s := fun hc => by
      rcases hc with ⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩
      · exact hnoBor_s (Or.inl ⟨id, z, hg, hc⟩)
      · exact hnoBor_s (Or.inr ⟨B, by simp [State.pushAbs, hB], hc⟩)
    let Ω_r_mid : State := { Ω'_r with abs := Ω₂.abs }
    have hstep_on : IsEndSharedLoanStepOn ℓ_s Ω₂ Ω_r_mid :=
      ⟨h_s, v_s, hnotAbs, hlook_s0, hnoBor_s0, hupd_s0⟩
    have hA_no : A.containsBorrowShrRes ℓ_s = Bool.false := by
      cases hc : A.containsBorrowShrRes ℓ_s with
      | false => rfl
      | true => exact False.elim (hnoBor_s (Or.inr ⟨A, List.mem_append_right _ (List.mem_singleton_self A), hc⟩))
    have hne₁ : ℓ_s ≠ ℓ₁ := by
      intro heq; subst heq
      have : A.containsBorrowShrRes ℓ_s = Bool.true := by
        simp [A, RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
      rw [this] at hA_no; contradiction
    have hnoLoanShr₂ := RewriteBorrowShrRes.preserves_noLoanShr hrew hnoLoanShr
    have hne₀ : ℓ_s ≠ ℓ₀ := by
      intro heq; subst heq
      have hpos : (Val.loanShr ℓ_s v_s).countLoanShr ℓ_s > 0 := by simp [Val.countLoanShr]; omega
      exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ_s)
        hlook_s0 (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hpos
        (isZeroOf_countLoanShr_iff.mpr hnoLoanShr₂)
    have hvk_no : v_keep.containsBorrowShrRes ℓ_s = Bool.false := by
      have : A.containsBorrowShrRes ℓ_s = ((ℓ_s == ℓ₁) || v_keep.containsBorrowShrRes ℓ_s) := by
        simp [A, RegionAbs.containsBorrowShrRes, Val.containsBorrowShrRes]
      rw [this] at hA_no
      simp only [beq_false_of_ne hne₁, Bool.false_or] at hA_no
      exact hA_no
    have hex₁ : ∃ Ω'₁, IsEndSharedLoanStepOn ℓ_s Ω₁ Ω'₁ ∧
        RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω_r_mid ∧
        (Ω'₁ = Ω_r_mid ∨
          (¬ Ω_r_mid.containsBorrowShrRes ℓ₀ → Ω_r_mid.FreshLoan ℓ₀)) := by
      rcases hnoMut with rfl | hfresh_imp
      · exact ⟨Ω_r_mid, hstep_on, .refl _, Or.inl rfl⟩
      · obtain ⟨Ω'₁, hstep₁, hrew'⟩ := endSharedLoan_comm_rewriteBorrowShrRes hrew hne₀ hstep_on
        refine ⟨Ω'₁, hstep₁, hrew', Or.inr fun hn' => ?_⟩
        have hbs_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countBorrowShrRes ℓ₀) hlook_s0 hupd_s0
          (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) (by simp [Val.countBorrowShrRes])
        rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at hbs_iff
        exact endSharedLoan_step_preserves_freshLoan (IsEndSharedLoanStepOn.toZeroOrOne hstep_on) (hfresh_imp (hbs_iff.mp hn'))
    obtain ⟨Ω'₁, hstep₁, hrew', hnoMut'⟩ := hex₁
    obtain ⟨h_s', v_s', hnotAbs', hlook_s', hnoBor_1, hupd_s'⟩ := hstep₁
    have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l := by
      rw [State.update_idem hupd]
      exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
    have hlook_vf := State.lookup_of_update hupd
    have hvf_no : v_fresh.containsBorrowShrRes ℓ_s = Bool.false := by
      have hc := Val.containsBorrowShrRes_false_of_lookup_not hlook_vf hnoBor_1
      simp only [Val.containsBorrowShrRes] at hc
      exact hc
    have hv_no : v.containsBorrowShrRes ℓ_s = Bool.false := by
      rw [SharedReborrowVal.containsBorrowShrRes_eq hpart ℓ_s, hvk_no, hvf_no]; rfl
    have hu_no : (Val.loanShr ℓ₀ v).containsBorrowShrRes ℓ_s = Bool.false := by
      simp only [Val.containsBorrowShrRes]; exact hv_no
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s :=
      State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_1 hu_no
    have hΩ'_eq : Ω'_r = ({ Ω'_r with abs := Ω₂.abs } : State).pushAbs A := by
      apply State.ext
      · intro _; rfl
      · simp only [State.pushAbs, A]; exact habs_u
    by_cases hp_s : h_s'.IsPrefixOf h_loan
    · obtain ⟨Ω'_l, h'_loan, v_sl, vh', hstep_l, hlook'_loan, hupd'_loan, huniq'_loan,
        hlook_s_l, hupd_s_l, hloan_eq, h'_loan_eq, hv_look⟩ :=
        endSharedLoan_comm_prefix_loanShr hp_s hne₁ hnotAbs' hlook hupd hlook_s' hupd_s' hnoBor_l
      have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh :=
        hpart.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
      have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
        endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
      have hfreshAbs' : Ω'_l.FreshAbsId absId :=
        endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
      have hnoLoanShr' : ¬ Ω'₁.containsLoanShr ℓ₀ := by
        have hls_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ₀) hlook_s' hupd_s'
          (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs') (by simp [Val.countLoanShr, beq_false_of_ne hne₀.symm])
        rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hls_iff
        exact hls_iff.mpr hnoLoanShr
      have huniqInner' : ∀ Ω'_c, Ω'_l.update h'_loan (.lit .unit) = some Ω'_c →
          ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
        intro Ω'_c hupd_c' ℓ' hmem
        have hne' := ne_of_mem_allLoansShr_prefix_loanShr hlook_s_l hloan_eq hv_look hnotAbs'
          (fun Ω_c hc => (huniqInner Ω_c hc ℓ' hmem).1)
        exact endSharedLoan_preserve_noLoanShrMut_prefix
          hlook_s_l hupd_s_l hnotAbs' hloan_eq h'_loan_eq hv_look hne'
          (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
      rw [hΩ'_eq]
      exact ⟨Ω'_l, hstep_l,
        StateRel.reborrowSharedLoan (hnodupInner := hnodupInner) (huniqInner := huniqInner') (huniq := huniq'_loan) (hnoMut := hnoMut')
          hlook'_loan hpart' hfreshLoan' hfreshAbs' hupd'_loan hnoLoanShr' hrew'⟩
    · by_cases hp_ls : h_loan.IsPrefixOf h_s'
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_ls
        have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_rest, rfl⟩
        · simp only [Hole.append] at hlook_s'
          rw [hlook_loan_1] at hlook_s'; injection hlook_s' with heq
          injection heq with heq_l
          exact False.elim (hne₁ heq_l.symm)
        · have hl := hlook_s'
          rw [State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
          have hlook_fresh : v_fresh.lookup vh_rest = some (.loanShr ℓ_s v_s') := by simpa [Val.lookup] using hl
          obtain ⟨w_fresh, hw_upd, hupd_loan_1⟩ :=
            State.update_append_inv hlook_loan_1 (Hole.ValHole.prepend .loanShr vh_rest) hupd_s'
          rw [Val.update_prepend] at hw_upd
          rcases Option.map_eq_some_iff.mp hw_upd with ⟨v_fresh', hv_fresh_upd, rfl⟩
          obtain ⟨vh_v, w, v', hlook_v, hupd_v, hpart', hsub, _hsym⟩ :=
            SharedReborrowVal.endSharedLoan_fresh hpart hlook_fresh hv_fresh_upd
          let h_s_l := h_loan.append (Hole.ValHole.prepend .loanShr vh_v)
          have hlook_s_l : Ω_l.lookup h_s_l = some (.loanShr ℓ_s w) := by
            rw [State.lookup_append hlook, Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
          have hw_upd_l : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_v) w = some (.loanShr ℓ₀ v') := by
            rw [Val.update_prepend]; simp [hupd_v]
          have hupd_s_l_eq : Ω_l.update h_s_l w = Ω_l.update h_loan (.loanShr ℓ₀ v') :=
            State.update_append hlook _ hw_upd_l
          obtain ⟨Ω'_l, hupd_loan_l', hlook_loan'_l⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
          have hupd_s_l : Ω_l.update h_s_l w = some Ω'_l := by rw [hupd_s_l_eq, hupd_loan_l']
          have hnotAbs_loan : h_loan.insideAbs = Bool.false := by
            have hnot := hnotAbs'
            rwa [Hole.insideAbs_append] at hnot
          have hnotAbs_s_l : h_s_l.insideAbs = Bool.false := by
            rw [Hole.insideAbs_append]; exact hnotAbs_loan
          have hstep_l : IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l :=
            Or.inr ⟨h_s_l, ℓ_s, w, hnotAbs_s_l, hlook_s_l, hnoBor_l, hupd_s_l⟩
          have hupd'_loan : Ω'_l.update h_loan (.loanShr ℓ₁ v_fresh') = some Ω'₁ := by
            have h1 : Ω'_l.update h_loan (.loanShr ℓ₁ v_fresh') = Ω_l.update h_loan (.loanShr ℓ₁ v_fresh') :=
              State.update_idem hupd_loan_l' _
            have h2 : Ω₁.update h_loan (.loanShr ℓ₁ v_fresh') = Ω_l.update h_loan (.loanShr ℓ₁ v_fresh') :=
              State.update_idem hupd _
            rw [h1, ← h2, hupd_loan_1]
          have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_loan_l'
          have hpart'' : SharedReborrowVal Ω'_l v' v_keep v_fresh' :=
            hpart'.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
          have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
            endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
          have hfreshAbs' : Ω'_l.FreshAbsId absId :=
            endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
          have hnodupInner' : v'.allLoansShr.Nodup := hsub.nodup hnodupInner
          have hnoLoanShr' : ¬ Ω'₁.containsLoanShr ℓ₀ := by
            have hls_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ₀) hlook_s' hupd_s'
              (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs') (by simp [Val.countLoanShr, beq_false_of_ne hne₀.symm])
            rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hls_iff
            exact hls_iff.mpr hnoLoanShr
          have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
              ∀ ℓ' ∈ v'.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
            intro Ω'_c hupd_c' ℓ' hmem
            have hupd_c : Ω_l.update h_loan (.lit .unit) = some Ω'_c := by
              rw [← State.update_idem hupd_loan_l' (.lit .unit), hupd_c']
            exact huniqInner Ω'_c hupd_c ℓ' (hsub.subset hmem)
          rw [hΩ'_eq]
          exact ⟨Ω'_l, hstep_l,
            StateRel.reborrowSharedLoan (hnodupInner := hnodupInner') (huniqInner := huniqInner') (huniq := huniq'_loan) (hnoMut := hnoMut')
              hlook_loan'_l hpart'' hfreshLoan' hfreshAbs' hupd'_loan hnoLoanShr' hrew'⟩
      · have hdisj : h_loan.Disjoint h_s' := ⟨hp_ls, hp_s⟩
        obtain ⟨Ω'_l, hstep_l, hlook'_loan, hupd'_loan, huniq'_loan, hlook_s_l, hupd_s_l⟩ :=
          endSharedLoan_comm_disjoint_loanShr hdisj hnotAbs' hlook hupd huniq hlook_s' hnoBor_1 hupd_s' hnoBor_l
        have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh :=
          hpart.mono_freshSym (fun _ hf => endSharedLoan_step_preserves_freshSym hstep_l hf)
        have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
          endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
        have hfreshAbs' : Ω'_l.FreshAbsId absId :=
          endSharedLoan_step_preserves_freshAbsId hstep_l hfreshAbs
        have hnoLoanShr' : ¬ Ω'₁.containsLoanShr ℓ₀ := by
          have hls_iff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ₀) hlook_s' hupd_s'
            (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs') (by simp [Val.countLoanShr, beq_false_of_ne hne₀.symm])
          rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hls_iff
          exact hls_iff.mpr hnoLoanShr
        have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
            ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
          intro Ω'_c hupd_c' ℓ' hmem
          have hne' := ne_of_mem_allLoansShr_disjoint_loanShr hlook hlook_s_l hdisj hnotAbs'
            (fun Ω_c hc ℓ' hm => (huniqInner Ω_c hc ℓ' hm).1) hmem
          exact endSharedLoan_preserve_noLoanShrMut_disjoint
            hdisj hnotAbs' hlook hlook_s_l hupd_s_l hne'
            (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
        rw [hΩ'_eq]
        exact ⟨Ω'_l, hstep_l,
          StateRel.reborrowSharedLoan (hnodupInner := hnodupInner) (huniqInner := huniqInner') (huniq := huniq'_loan) (hnoMut := hnoMut')
            hlook'_loan hpart' hfreshLoan' hfreshAbs' hupd'_loan hnoLoanShr' hrew'⟩

theorem Val.containsLoanShr_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsLoanShr ℓ = Bool.false) :
    u.containsLoanShr ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [containsLoanShr] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2

theorem Val.not_containsLoanShr_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsLoanShr ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsLoanShr ℓ = Bool.false) :
    v'.containsLoanShr ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup hpair hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsLoanShr, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup hpair hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsLoanShr, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanShr, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanShr, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanShr, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanShr_false_of_lookup hloan hno
      simp only [containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsLoanShr, hp.1, hw])

theorem Val.containsLoanMut_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsLoanMut ℓ = Bool.false) :
    u.containsLoanMut ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsLoanMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsLoanMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [containsLoanMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [containsLoanMut] at hp
      cases hlook; exact hp

theorem Val.not_containsLoanMut_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsLoanMut ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsLoanMut ℓ = Bool.false) :
    v'.containsLoanMut ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup hpair hno
      simp only [containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsLoanMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup hpair hno
      simp only [containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsLoanMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsLoanMut, hw])

theorem Val.containsBorrowMut_false_of_lookup {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hno : v.containsBorrowMut ℓ = Bool.false) :
    u.containsBorrowMut ℓ = Bool.false := by
  induction vh generalizing v u with
  | here =>
    simp only [lookup, Option.some.injEq] at hlook; subst hlook; exact hno
  | step vh δ ih =>
    cases δ <;> simp only [lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := ih hpair hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      have hp := ih hleft hno
      simp only [containsBorrowMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      have hp := ih hright hno
      simp only [containsBorrowMut] at hp
      cases hlook; exact hp
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := ih hbor hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      cases hlook; exact hp.2
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := ih hloan hno
      simp only [containsBorrowMut] at hp
      cases hlook; exact hp

theorem Val.not_containsBorrowMut_of_update {v w v' : Val} {vh : ValHole} {ℓ : Loan}
    (hno : v.containsBorrowMut ℓ = Bool.false)
    (hupd : v.update vh w = some v')
    (hw : w.containsBorrowMut ℓ = Bool.false) :
    v'.containsBorrowMut ℓ = Bool.false := by
  induction vh generalizing w v' with
  | here =>
    simp [update] at hupd; subst hupd; exact hw
  | step vh δ ih =>
    cases δ <;> simp only [update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup hpair hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsBorrowMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup hpair hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsBorrowMut, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsBorrowMut, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hbor
      have hp := Val.containsBorrowMut_false_of_lookup hbor hno
      simp only [containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd (by simp [containsBorrowMut, hw])

theorem RewriteBorrowShr.substLoan_eq {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hne : ℓ₁ ≠ ℓ₀) (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    Ω₂.substLoan ℓ₁ ℓ₀ = Ω₁.substLoan ℓ₁ ℓ₀ := by
  induction hrew with
  | refl => rfl
  | step hprev hlook hupd huniq ih =>
    rename_i Ω_prev Ω_curr h
    have hupd_subst := State.update_substLoan Ω_prev h (.borrowShr ℓ₁) ℓ₁ ℓ₀
    have hlook_subst : (Ω_prev.substLoan ℓ₁ ℓ₀).lookup h = some (.borrowShr ℓ₁) := by
      rw [State.lookup_substLoan, hlook]
      simp only [Option.map_some, Val.substLoan, beq_self_eq_true, ite_true]
    have hw_subst : (Val.borrowShr ℓ₁).substLoan ℓ₁ ℓ₀ = .borrowShr ℓ₁ := by
      dsimp [Val.substLoan]
      rw [beq_false_of_ne hne]
      rfl
    rw [hw_subst, hupd, Option.map_some] at hupd_subst
    have huniq_subst : h.UniqueAbsIn (Ω_prev.substLoan ℓ₁ ℓ₀) :=
      (Hole.uniqueAbsIn_substLoan ℓ₁ ℓ₀).mpr huniq
    have hself := State.update_self_of_lookup_uniqueAbsIn huniq_subst hlook_subst
    rw [hself] at hupd_subst
    injection hupd_subst with heq
    rw [← heq, ih]

theorem eq_of_lookup_loanShr_splitSharedLoan
    {Ω_l Ω₁ Ω_r : State} {h_loan h_s : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {v_s : Val}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v)) = some Ω₁)
    (hnoInner : v.containsLoanShr ℓ₀ = Bool.false)
    (hnoOuter : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c → ¬ Ω_c.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω_r)
    (hlook_s : Ω_r.lookup h_s = some (.loanShr ℓ₀ v_s))
    (hnotAbs_s : h_s.insideAbs = Bool.false) :
    h_s = h_loan := by
  have hne_1_0 : ℓ₁ ≠ ℓ₀ := fun heq => by
    subst heq
    have hc := hfreshLoan.containsLoan_false_of_lookup hlook
    simp only [Val.containsLoan, beq_self_eq_true, Bool.true_or] at hc
    cases hc
  obtain ⟨w₁, hlook_1_s⟩ := RewriteBorrowShr.exists_loanShr hrew hlook_s
  have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₀ (.loanShr ℓ₁ v)) := State.lookup_of_update hupd
  by_cases hp_ls : h_loan.IsPrefixOf h_s
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_ls
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_rest, rfl⟩
    · rfl
    · have hl := hlook_1_s
      rw [State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
      cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
      rcases Hole.ValHole.cases_head vh_rest with rfl | ⟨δ', vh_rest', rfl⟩
      · injection hl with heq
        injection heq with heq_l
        exact False.elim (hne_1_0 heq_l)
      · rw [Val.lookup_prepend] at hl
        cases δ' <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
        have hpos := Val.containsLoanShr_false_of_lookup (by simpa [Val.lookup] using hl) hnoInner
        simp [Val.containsLoanShr] at hpos
  · by_cases hp_sl : h_s.IsPrefixOf h_loan
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_sl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_rest, rfl⟩
      · contradiction
      · obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        have hno := hnoOuter Ω_c hupd_c
        cases hlook_s_l : Ω_l.lookup h_s with
        | none => rw [State.lookup_append_none hlook_s_l] at hlook; contradiction
        | some u_s =>
          obtain ⟨u_c, hu_c, hupd_root_c⟩ := State.update_append_inv hlook_s_l (Hole.ValHole.prepend δ vh_rest) hupd_c
          have h_outer_c : u_c.outerLoanShr? = u_s.outerLoanShr? := Val.outerLoanShr?_of_update_prepend hu_c
          obtain ⟨u_r, hu_upd, hupd_root⟩ := State.update_append_inv hlook_s_l (Hole.ValHole.prepend δ vh_rest) hupd
          have hu_r_eq : u_r = .loanShr ℓ₀ w₁ :=
            Option.some.inj ((State.lookup_of_update hupd_root).symm.trans hlook_1_s)
          subst hu_r_eq
          have h_outer_r : u_s.outerLoanShr? = some ℓ₀ := by
            rw [← Val.outerLoanShr?_of_update_prepend hu_upd]; rfl
          rw [h_outer_r] at h_outer_c
          cases u_c with
          | loanShr ℓ_c w_c =>
            have hℓ_eq : ℓ₀ = ℓ_c := (Option.some.inj h_outer_c).symm
            subst hℓ_eq
            have hlook_s_c : Ω_c.lookup h_s = some (.loanShr ℓ₀ w_c) := State.lookup_of_update hupd_root_c
            have huniq_s_c := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c) hnotAbs_s
            have hpos : (Val.loanShr ℓ₀ w_c).countLoanShr ℓ₀ > 0 := by simp [Val.countLoanShr]; omega
            exact False.elim (IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ₀) hlook_s_c huniq_s_c hpos (isZeroOf_countLoanShr_iff.mpr hno))
          | _ => cases h_outer_c
    · have hdisj : h_loan.Disjoint h_s := ⟨hp_ls, hp_sl⟩
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hno := hnoOuter Ω_c hupd_c
      rw [State.lookup_of_update_disjoint hdisj hupd] at hlook_1_s
      have hlook_c_s : Ω_c.lookup h_s = some (.loanShr ℓ₀ w₁) := by
        rw [State.lookup_of_update_disjoint hdisj hupd_c, hlook_1_s]
      have huniq_s_c := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c) hnotAbs_s
      have hpos : (Val.loanShr ℓ₀ w₁).countLoanShr ℓ₀ > 0 := by simp [Val.countLoanShr]; omega
      exact False.elim (IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ₀) hlook_c_s huniq_s_c hpos (isZeroOf_countLoanShr_iff.mpr hno))

theorem Val.exists_lookup_of_containsLoanShr {v : Val} {ℓ : Loan}
    (hc : v.containsLoanShr ℓ = Bool.true) :
    ∃ vh w, v.lookup vh = some (.loanShr ℓ w) := by
  induction v with
  | loanShr ℓ' v ih =>
    simp only [containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with h | h
    · rw [eq_of_beq h]
      exact ⟨.here, v, rfl⟩
    · obtain ⟨vh, w, hlook⟩ := ih h
      refine ⟨Hole.ValHole.prepend .loanShr vh, w, ?_⟩
      rw [Val.lookup_prepend]
      simp [Val.lookup, hlook]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with h | h
    · obtain ⟨vh, w, hlook⟩ := ih₀ h
      refine ⟨Hole.ValHole.prepend .fst vh, w, ?_⟩
      rw [Val.lookup_prepend]
      simp [Val.lookup, hlook]
    · obtain ⟨vh, w, hlook⟩ := ih₁ h
      refine ⟨Hole.ValHole.prepend .snd vh, w, ?_⟩
      rw [Val.lookup_prepend]
      simp [Val.lookup, hlook]
  | left v _ ih =>
    simp only [containsLoanShr] at hc
    obtain ⟨vh, w, hlook⟩ := ih hc
    refine ⟨Hole.ValHole.prepend .left vh, w, ?_⟩
    rw [Val.lookup_prepend]
    simp [Val.lookup, hlook]
  | right v _ ih =>
    simp only [containsLoanShr] at hc
    obtain ⟨vh, w, hlook⟩ := ih hc
    refine ⟨Hole.ValHole.prepend .right vh, w, ?_⟩
    rw [Val.lookup_prepend]
    simp [Val.lookup, hlook]
  | borrowMut ℓ' v ih =>
    simp only [containsLoanShr] at hc
    obtain ⟨vh, w, hlook⟩ := ih hc
    refine ⟨Hole.ValHole.prepend .borrowMut vh, w, ?_⟩
    rw [Val.lookup_prepend]
    simp [Val.lookup, hlook]
  | _ => cases hc

theorem RewriteBorrowShr.absSumCnt_countLoanShr_eq {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) :
    absSumCnt (Val.countLoanShr ℓ) Ω₂.abs = absSumCnt (Val.countLoanShr ℓ) Ω₁.abs := by
  induction hrew with
  | refl => rfl
  | step hprev hlook hupd huniq ih =>
    rename_i Ω_prev Ω_curr h
    obtain ⟨hf, ht⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq
    cases hin : h.insideAbs with
    | false =>
      have habs := State.update_abs_eq_of_not_insideAbs hin hupd
      rw [habs, ih]
    | true =>
      have hbal := (ht hin).2.2
      simp only [Val.countLoanShr] at hbal
      omega

theorem endSharedLoan_not_insideAbs_comm_splitSharedLoan
    {Ω_l Ω₁ Ω_r Ω'_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val}
    (hinShr : True)
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v)) = some Ω₁)
    (hnoInner : v.containsLoanShr ℓ₀ = Bool.false ∧ v.containsLoanMut ℓ₀ = Bool.false ∧ v.containsBorrowMut ℓ₀ = Bool.false)
    (hnoOuter : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ₀ ∧ ¬ Ω_c.containsLoanMut ℓ₀ ∧ ¬ Ω_c.containsBorrowMut ℓ₀)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω_r)
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq⟩
  · by_cases hne₀ : ℓ_s = ℓ₀
    · have hℓ_s_eq : ℓ_s = ℓ₀ := hne₀
      cases hℓ_s_eq
      have hne_1_0 : ℓ₁ ≠ ℓ₀ := fun heq => by
        subst heq
        have hc := hfreshLoan.containsLoan_false_of_lookup hlook
        simp [Val.containsLoan] at hc
      have heq_h : h_s = h_loan :=
        eq_of_lookup_loanShr_splitSharedLoan hlook hfreshLoan hupd hnoInner.1
          (fun Ω_c h => (hnoOuter Ω_c h).1) hrew hlook_s hnotAbs
      cases heq_h
      have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l := by
        rw [State.update_idem hupd]
        exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
      have hupd_s_subst := State.update_substLoan Ω_r h_loan v_s ℓ₁ ℓ₀
      rw [hupd_s, Option.map_some] at hupd_s_subst
      have hupd_inv_subst := State.update_substLoan Ω₁ h_loan (.loanShr ℓ₀ v) ℓ₁ ℓ₀
      rw [hupd_inv, Option.map_some] at hupd_inv_subst
      have hrew_subst := RewriteBorrowShr.substLoan_eq hne_1_0 hrew
      rw [hrew_subst] at hupd_s_subst
      have hlook_r_subst : (Ω_r.substLoan ℓ₁ ℓ₀).lookup h_loan = some ((Val.loanShr ℓ₀ v_s).substLoan ℓ₁ ℓ₀) := by
        rw [State.lookup_substLoan, hlook_s, Option.map_some]
      have hlook_1_subst : (Ω₁.substLoan ℓ₁ ℓ₀).lookup h_loan = some ((Val.loanShr ℓ₀ (.loanShr ℓ₁ v)).substLoan ℓ₁ ℓ₀) := by
        rw [State.lookup_substLoan, State.lookup_of_update hupd, Option.map_some]
      rw [hrew_subst] at hlook_r_subst
      rw [hlook_1_subst] at hlook_r_subst
      injection hlook_r_subst with heq_val
      have heq_subst_v : v_s.substLoan ℓ₁ ℓ₀ = (Val.loanShr ℓ₀ v).substLoan ℓ₁ ℓ₀ := by
        dsimp only [Val.substLoan] at heq_val
        simp only [beq_self_eq_true, ite_true] at heq_val
        injection heq_val with _ heq_inner
        rw [← heq_inner]
        dsimp only [Val.substLoan]
        simp only [beq_self_eq_true, ite_true]
        split <;> rfl
      rw [heq_subst_v] at hupd_s_subst
      rw [hupd_inv_subst] at hupd_s_subst
      injection hupd_s_subst with heq_Ω'_subst
      have hls : Ω_l.containsLoanShr ℓ₀ := State.containsLoanShr_of_lookup hlook huniq
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hno_c := hnoOuter Ω_c hupd_c
      have hv_lm : v.countLoanMut ℓ₀ = 0 := by
        cases hc : v.countLoanMut ℓ₀ with
        | zero => rfl
        | succ n =>
          have ht := Val.containsLoanMut_iff_countLoanMut_pos.mpr (by rw [hc]; exact Nat.succ_pos n)
          rw [hnoInner.2.1] at ht; cases ht
      have hlm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive
        hlook hupd_c huniq (by simp [Val.countLoanMut, hv_lm])
      rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at hlm_iff
      have hno_lm : ¬ Ω_l.containsLoanMut ℓ₀ := hlm_iff.mp hno_c.2.1
      have hv_bm : v.countBorrowMut ℓ₀ = 0 := by
        cases hc : v.countBorrowMut ℓ₀ with
        | zero => rfl
        | succ n =>
          have ht := Val.containsBorrowMut_iff_countBorrowMut_pos.mpr (by rw [hc]; exact Nat.succ_pos n)
          rw [hnoInner.2.2] at ht; cases ht
      have hbm_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive
        hlook hupd_c huniq (by simp [Val.countBorrowMut, hv_bm])
      rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at hbm_iff
      have hno_bm : ¬ Ω_l.containsBorrowMut ℓ₀ := hbm_iff.mp hno_c.2.2
      have hvalid_old : Ω_l.ValidSubstLoan ℓ₀ := Or.inr ⟨hls, hno_lm, hno_bm⟩
      have hc_v_s := Val.containsBorrowShrRes_false_of_lookup_not hlook_s hnoBor_s
      simp only [Val.containsBorrowShrRes] at hc_v_s
      have hbs : ¬ Ω'_r.containsBorrowShrRes ℓ₀ :=
        State.not_containsBorrowShrRes_of_update_any hupd_s hnoBor_s hc_v_s
      have hlm₁_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive
        hlook hupd huniq (by simp [Val.countLoanMut, hv_lm])
      rw [isZeroOf_countLoanMut_iff, isZeroOf_countLoanMut_iff] at hlm₁_iff
      have hno_lm₁ : ¬ Ω₁.containsLoanMut ℓ₀ := hlm₁_iff.mpr hno_lm
      have hno_lm_r : ¬ Ω_r.containsLoanMut ℓ₀ := RewriteBorrowShr.preserves_noLoanMut hrew hno_lm₁
      have huniq_s : h_loan.UniqueAbsIn Ω_r := Hole.uniqueAbsIn_of_insideAbs_false hnotAbs
      have hv_s_lm : v_s.countLoanMut ℓ₀ = 0 := by
        cases hc : v_s.countLoanMut ℓ₀ with
        | zero => rfl
        | succ n =>
          have hpos : 1 ≤ (Val.loanShr ℓ₀ v_s).countLoanMut ℓ₀ := by
            simp only [Val.countLoanMut]; rw [hc]; exact Nat.succ_pos n
          have hnot := IsZeroOf.not_of_lookup_pos (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive
            hlook_s huniq_s hpos
          exact False.elim (hnot (isZeroOf_countLoanMut_iff.mpr hno_lm_r))
      have hz_lm := (isZeroOf_countLoanMut_iff.mpr hno_lm_r).of_update_hole_zero
        (valStepAdditive_countLoanMut ℓ₀).toHoleAdditive hlook_s hupd_s huniq_s hv_s_lm
      have hlm : ¬ Ω'_r.containsLoanMut ℓ₀ := isZeroOf_countLoanMut_iff.mp hz_lm
      have hbm₁_iff := IsZeroOf.iff_of_update_eq (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive
        hlook hupd huniq (by simp [Val.countBorrowMut, hv_bm])
      rw [isZeroOf_countBorrowMut_iff, isZeroOf_countBorrowMut_iff] at hbm₁_iff
      have hno_bm₁ : ¬ Ω₁.containsBorrowMut ℓ₀ := hbm₁_iff.mpr hno_bm
      have hno_bm_r : ¬ Ω_r.containsBorrowMut ℓ₀ := RewriteBorrowShr.preserves_noBorrowMut hrew hno_bm₁
      have hv_s_bm : v_s.countBorrowMut ℓ₀ = 0 := by
        cases hc : v_s.countBorrowMut ℓ₀ with
        | zero => rfl
        | succ n =>
          have hpos : 1 ≤ (Val.loanShr ℓ₀ v_s).countBorrowMut ℓ₀ := by
            simp only [Val.countBorrowMut]; rw [hc]; exact Nat.succ_pos n
          have hnot := IsZeroOf.not_of_lookup_pos (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive
            hlook_s huniq_s hpos
          exact False.elim (hnot (isZeroOf_countBorrowMut_iff.mpr hno_bm_r))
      have hz_bm := (isZeroOf_countBorrowMut_iff.mpr hno_bm_r).of_update_hole_zero
        (valStepAdditive_countBorrowMut ℓ₀).toHoleAdditive hlook_s hupd_s huniq_s hv_s_bm
      have hbm : ¬ Ω'_r.containsBorrowMut ℓ₀ := isZeroOf_countBorrowMut_iff.mp hz_bm
      have habs_c_z : absSumCnt (Val.countLoanShr ℓ₀) Ω_c.abs = 0 :=
        (isZeroOf_countLoanShr_iff.mpr hno_c.1).2
      have habs_c_l : Ω_c.abs = Ω_l.abs :=
        State.update_abs_eq_of_not_insideAbs hnotAbs hupd_c
      have habs_1_l : Ω₁.abs = Ω_l.abs :=
        State.update_abs_eq_of_not_insideAbs hnotAbs hupd
      have habs_rew := RewriteBorrowShr.absSumCnt_countLoanShr_eq (ℓ := ℓ₀) hrew
      have habs_s_r : Ω'_r.abs = Ω_r.abs :=
        State.update_abs_eq_of_not_insideAbs hnotAbs hupd_s
      have habs_r'_z : absSumCnt (Val.countLoanShr ℓ₀) Ω'_r.abs = 0 := by
        rw [habs_s_r, habs_rew, habs_1_l, ← habs_c_l, habs_c_z]
      have henv_r'_z : ∀ id v_id, Ω'_r id = some v_id → Val.countLoanShr ℓ₀ v_id = 0 := by
        intro id v_id hlook_id
        cases hc : Val.countLoanShr ℓ₀ v_id with
        | zero => rfl
        | succ n =>
          have hc_pos : v_id.containsLoanShr ℓ₀ = Bool.true :=
            Val.containsLoanShr_iff_countLoanShr_pos.mpr (by rw [hc]; exact Nat.succ_pos n)
          obtain ⟨vh, w, hlook_v⟩ := Val.exists_lookup_of_containsLoanShr hc_pos
          let h_x := (Hole.id id).append vh
          have hlook_root : Ω'_r.lookup (.id id) = some v_id := hlook_id
          have hlook_x : Ω'_r.lookup h_x = some (.loanShr ℓ₀ w) := by
            change Ω'_r.lookup ((Hole.id id).append vh) = some (.loanShr ℓ₀ w)
            rw [State.lookup_append hlook_root, hlook_v]
          have hnotAbs_x : h_x.insideAbs = Bool.false := by
            simp only [h_x, Hole.insideAbs_append]; rfl
          by_cases hp_ls : h_loan.IsPrefixOf h_x
          · obtain ⟨vh_x, heq_x⟩ := Hole.isPrefixOf_iff_append.mp hp_ls
            have hlook_app : Ω'_r.lookup (h_loan.append vh_x) = some (.loanShr ℓ₀ w) := by
              rw [← heq_x]; exact hlook_x
            have hupd_look := State.lookup_of_update hupd_s
            rw [State.lookup_append hupd_look] at hlook_app
            have hlook_vs_w : v_s.lookup vh_x = some (.loanShr ℓ₀ w) := hlook_app
            have hlook_target : Ω_r.lookup (h_loan.append (Hole.ValHole.prepend .loanShr vh_x)) = some (.loanShr ℓ₀ w) := by
              rw [State.lookup_append hlook_s, Val.lookup_prepend]
              simpa [Val.lookup] using hlook_vs_w
            have hnotAbs_target : (h_loan.append (Hole.ValHole.prepend .loanShr vh_x)).insideAbs = Bool.false := by
              rw [Hole.insideAbs_append]; exact hnotAbs
            have heq_target := eq_of_lookup_loanShr_splitSharedLoan
              hlook hfreshLoan hupd hnoInner.1 (fun Ω_c h => (hnoOuter Ω_c h).1) hrew hlook_target hnotAbs_target
            rw [Hole.append_prepend] at heq_target
            exact False.elim (Hole.step_append_ne_self h_loan .loanShr vh_x heq_target)
          · by_cases hp_sl : h_x.IsPrefixOf h_loan
            · obtain ⟨vh_loan, heq_loan⟩ := Hole.isPrefixOf_iff_append.mp hp_sl
              rcases Hole.ValHole.cases_head vh_loan with rfl | ⟨δ, vh_rest, rfl⟩
              · have heq_x_loan : h_x = h_loan := by rw [heq_loan, Hole.append_here]
                have hlook_loan_w : Ω'_r.lookup h_loan = some (.loanShr ℓ₀ w) := by
                  rw [← heq_x_loan]; exact hlook_x
                have hupd_look := State.lookup_of_update hupd_s
                rw [hupd_look] at hlook_loan_w
                injection hlook_loan_w with heq_vs
                have hlook_target : Ω_r.lookup (h_loan.append (Hole.ValHole.prepend .loanShr .here)) = some (.loanShr ℓ₀ w) := by
                  rw [State.lookup_append hlook_s, Val.lookup_prepend]
                  simp [Val.lookup, heq_vs]
                have hnotAbs_target : (h_loan.append (Hole.ValHole.prepend .loanShr .here)).insideAbs = Bool.false := by
                  rw [Hole.insideAbs_append]; exact hnotAbs
                have heq_target := eq_of_lookup_loanShr_splitSharedLoan
                  hlook hfreshLoan hupd hnoInner.1 (fun Ω_c h => (hnoOuter Ω_c h).1) hrew hlook_target hnotAbs_target
                rw [Hole.append_prepend] at heq_target
                exact False.elim (Hole.step_append_ne_self h_loan .loanShr .here heq_target)
              · cases hlook_x_r : Ω_r.lookup h_x with
                | none => rw [heq_loan, State.lookup_append_none hlook_x_r] at hlook_s; contradiction
                | some u_x_r =>
                  have hupd_s_app : Ω_r.update (h_x.append (Hole.ValHole.prepend δ vh_rest)) v_s = some Ω'_r := by
                    rw [← heq_loan]; exact hupd_s
                  obtain ⟨u_x', hu_upd, hupd_root⟩ := State.update_append_inv hlook_x_r (Hole.ValHole.prepend δ vh_rest) hupd_s_app
                  have hu_x'_eq : u_x' = .loanShr ℓ₀ w :=
                    Option.some.inj ((State.lookup_of_update hupd_root).symm.trans hlook_x)
                  subst hu_x'_eq
                  have h_outer : u_x_r.outerLoanShr? = some ℓ₀ := by
                    rw [← Val.outerLoanShr?_of_update_prepend hu_upd]; rfl
                  cases u_x_r with
                  | loanShr ℓ_orig w_orig =>
                    simp only [Val.outerLoanShr?, Option.some.injEq] at h_outer; subst h_outer
                    have heq_x_loan := eq_of_lookup_loanShr_splitSharedLoan
                      hlook hfreshLoan hupd hnoInner.1 (fun Ω_c h => (hnoOuter Ω_c h).1) hrew hlook_x_r hnotAbs_x
                    rw [heq_x_loan] at heq_loan
                    rw [Hole.append_prepend] at heq_loan
                    exact False.elim (Hole.step_append_ne_self h_loan δ vh_rest heq_loan.symm)
                  | _ => cases h_outer
            · have hdisj : h_loan.Disjoint h_x := ⟨hp_ls, hp_sl⟩
              rw [State.lookup_of_update_disjoint hdisj hupd_s] at hlook_x
              have heq_x_loan := eq_of_lookup_loanShr_splitSharedLoan
                hlook hfreshLoan hupd hnoInner.1 (fun Ω_c h => (hnoOuter Ω_c h).1) hrew hlook_x hnotAbs_x
              exact False.elim (hdisj.1 (heq_x_loan ▸ Hole.isPrefixOf_refl _))
      have hz_ls : IsZeroOf (Val.countLoanShr ℓ₀) Ω'_r := ⟨henv_r'_z, habs_r'_z⟩
      have hls : ¬ Ω'_r.containsLoanShr ℓ₀ := isZeroOf_countLoanShr_iff.mp hz_ls
      have hfresh_Ω'_r : Ω'_r.FreshLoan ℓ₀ := State.freshLoan_of_not_parts hlm hbm hls hbs
      have heq_self := State.substLoan_eq_self_of_freshLoan (ℓ_new := ℓ₁) hfresh_Ω'_r
      rw [heq_self] at heq_Ω'_subst
      have hrel_subst : StateRel Ω_l (Ω_l.substLoan ℓ₁ ℓ₀) := StateRel.substLoan hfreshLoan hvalid_old
      rw [heq_Ω'_subst] at hrel_subst
      exact ⟨Ω_l, Or.inl rfl, hrel_subst⟩
    · have hstep_on : IsEndSharedLoanStepOn ℓ_s Ω_r Ω'_r :=
        ⟨h_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
      obtain ⟨Ω'₁, hstep₁, hrew'⟩ := endSharedLoan_comm_rewriteBorrowShr hrew hne₀ hstep_on
      obtain ⟨h_s', v_s', hnotAbs', hlook_s', hnoBor_1, hupd_s'⟩ := hstep₁
      have hupd_inv : Ω₁.update h_loan (.loanShr ℓ₀ v) = some Ω_l := by
        rw [State.update_idem hupd]
        exact State.update_self_of_lookup_uniqueAbsIn huniq hlook
      have hlook_1 := State.lookup_of_update hupd
      have hu_no : (Val.loanShr ℓ₀ v).containsBorrowShrRes ℓ_s = Bool.false := by
        have hc := Val.containsBorrowShrRes_false_of_lookup_not hlook_1 hnoBor_1
        simp only [Val.containsBorrowShrRes] at hc
        simp only [Val.containsBorrowShrRes]
        exact hc
      have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s :=
        State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_1 hu_no
      by_cases hp_s : h_s'.IsPrefixOf h_loan
      · obtain ⟨Ω'_l, h'_loan, v_sl, vh', hstep_l, hlook'_loan, hupd'_loan, huniq'_loan,
          hlook_s_l, hupd_s_l, hloan_eq, h'_loan_eq, hv_look⟩ :=
          endSharedLoan_comm_prefix_loanShr hp_s hne₀ hnotAbs' hlook hupd hlook_s' hupd_s' hnoBor_l
        have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
          endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
        have hinShr' : True := trivial
        have hnoOuter' : ∀ Ω'_c, Ω'_l.update h'_loan (.lit .unit) = some Ω'_c →
            ¬ Ω'_c.containsLoanShr ℓ₀ ∧ ¬ Ω'_c.containsLoanMut ℓ₀ ∧ ¬ Ω'_c.containsBorrowMut ℓ₀ :=
          endSharedLoan_preserve_noLoanShrMut_prefix
            hlook_s_l hupd_s_l hnotAbs' hloan_eq h'_loan_eq hv_look (Ne.symm hne₀) hnoOuter
        exact ⟨Ω'_l, hstep_l,
          StateRel.splitSharedLoan (hnoInner := hnoInner) (hnoOuter := hnoOuter') (huniq := huniq'_loan)
            hinShr' hlook'_loan hfreshLoan' hupd'_loan hrew'⟩
      · by_cases hp_ls : h_loan.IsPrefixOf h_s'
        · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_ls
          have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₀ (.loanShr ℓ₁ v)) := State.lookup_of_update hupd
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_rest, rfl⟩
          · simp only [Hole.append] at hlook_s'
            rw [hlook_loan_1] at hlook_s'; injection hlook_s' with heq
            injection heq with heq_l
            exact False.elim (hne₀ heq_l.symm)
          · have hl := hlook_s'
            rw [State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
            cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
            rcases Hole.ValHole.cases_head vh_rest with rfl | ⟨δ', vh_rest', rfl⟩
            · injection hl with heq
              injection heq with heq_l heq_v
              have hℓ_eq : ℓ_s = ℓ₁ := heq_l.symm
              have hv_eq : v_s' = v := heq_v.symm
              have hw_upd : (Val.loanShr ℓ₀ (.loanShr ℓ₁ v)).update (Hole.ValHole.prepend .loanShr .here) v = some (.loanShr ℓ₀ v) := by
                rw [Val.update_prepend]
                simp [Val.update]
              have hupd_1_eq : Ω₁.update (h_loan.append (Hole.ValHole.prepend .loanShr .here)) v = Ω₁.update h_loan (.loanShr ℓ₀ v) :=
                State.update_append hlook_loan_1 (Hole.ValHole.prepend .loanShr .here) hw_upd
              rw [hv_eq] at hupd_s'
              rw [hupd_1_eq, hupd_inv] at hupd_s'
              cases hupd_s'
              cases hrew with
              | refl =>
                cases hrew' with
                | refl =>
                  exact ⟨Ω_l, Or.inl rfl, StateRel.refl Ω_l⟩
                | step hprev' hlook_b' hupd_b' huniq_b' =>
                  rename_i h_b'
                  have hc_v_s := Val.containsBorrowShrRes_false_of_lookup_not hlook_s hnoBor_s
                  simp only [Val.containsBorrowShrRes] at hc_v_s
                  have hno_Ω' := State.not_containsBorrowShrRes_of_update_any hupd_s hnoBor_s hc_v_s
                  rw [hℓ_eq] at hno_Ω'
                  have hlook_Ω' : Ω'_r.lookup h_b' = some (.borrowShr ℓ₁) := State.lookup_of_update hupd_b'
                  have hc := State.not_containsBorrowShrRes_of_lookup hno_Ω' hlook_Ω'
                  simp [Val.containsBorrowShrRes] at hc
              | step hprev hlook_b hupd_b huniq_b =>
                rename_i h_b
                rw [hℓ_eq] at hnoBor_s
                have hlook_r_b : Ω_r.lookup h_b = some (.borrowShr ℓ₁) := State.lookup_of_update hupd_b
                have hc := State.not_containsBorrowShrRes_of_lookup hnoBor_s hlook_r_b
                simp [Val.containsBorrowShrRes] at hc
            · rw [Val.lookup_prepend] at hl
              cases δ' <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
              have hlook_v : v.lookup vh_rest' = some (.loanShr ℓ_s v_s') := by
                simpa [Val.lookup] using hl
              obtain ⟨v', hv_upd, hv_look⟩ := Val.update_lookup_self v vh_rest' hlook_v v_s'
              let h_s_l := h_loan.append (Hole.ValHole.prepend .loanShr vh_rest')
              have hlook_s_l : Ω_l.lookup h_s_l = some (.loanShr ℓ_s v_s') := by
                rw [State.lookup_append hlook, Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
              have hw_upd_l : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_rest') v_s' = some (.loanShr ℓ₀ v') := by
                rw [Val.update_prepend]; simp [hv_upd]
              have hupd_s_l_eq : Ω_l.update h_s_l v_s' = Ω_l.update h_loan (.loanShr ℓ₀ v') :=
                State.update_append hlook _ hw_upd_l
              obtain ⟨Ω'_l, hupd_loan_l', hlook_loan'_l⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
              have hupd_s_l : Ω_l.update h_s_l v_s' = some Ω'_l := by rw [hupd_s_l_eq, hupd_loan_l']
              have hnotAbs_loan : h_loan.insideAbs = Bool.false := by
                have hnot := hnotAbs'
                rwa [Hole.insideAbs_append] at hnot
              have hnotAbs_s_l : h_s_l.insideAbs = Bool.false := by
                rw [Hole.insideAbs_append]; exact hnotAbs_loan
              have hstep_l : IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l :=
                Or.inr ⟨h_s_l, ℓ_s, v_s', hnotAbs_s_l, hlook_s_l, hnoBor_l, hupd_s_l⟩
              have hw_upd_1 : (Val.loanShr ℓ₀ (.loanShr ℓ₁ v)).update (Hole.ValHole.prepend .loanShr (Hole.ValHole.prepend .loanShr vh_rest')) v_s' =
                  some (.loanShr ℓ₀ (.loanShr ℓ₁ v')) := by
                rw [Val.update_prepend]
                dsimp only []
                rw [Val.update_prepend]
                simp [hv_upd]
              have hupd_s'_eq : Ω₁.update (h_loan.append (Hole.ValHole.prepend .loanShr (Hole.ValHole.prepend .loanShr vh_rest'))) v_s' =
                  Ω₁.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v')) :=
                State.update_append hlook_loan_1 _ hw_upd_1
              rw [hupd_s'_eq] at hupd_s'
              have hupd'_loan : Ω'_l.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v')) = some Ω'₁ := by
                have h1 : Ω'_l.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v')) = Ω_l.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v')) :=
                  State.update_idem hupd_loan_l' _
                have h2 : Ω₁.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v')) = Ω_l.update h_loan (.loanShr ℓ₀ (.loanShr ℓ₁ v')) :=
                  State.update_idem hupd _
                rw [h1, ← h2, hupd_s']
              have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
                endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
              have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_loan_l'
              have hvs'_no_ls : v_s'.containsLoanShr ℓ₀ = Bool.false := by
                have hc := Val.containsLoanShr_false_of_lookup hlook_v hnoInner.1
                simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hc
                exact hc.2
              have hvs'_no_lm : v_s'.containsLoanMut ℓ₀ = Bool.false := by
                have hc := Val.containsLoanMut_false_of_lookup hlook_v hnoInner.2.1
                simp only [Val.containsLoanMut] at hc
                exact hc
              have hvs'_no_bm : v_s'.containsBorrowMut ℓ₀ = Bool.false := by
                have hc := Val.containsBorrowMut_false_of_lookup hlook_v hnoInner.2.2
                simp only [Val.containsBorrowMut] at hc
                exact hc
              have hnoInner' : v'.containsLoanShr ℓ₀ = Bool.false ∧ v'.containsLoanMut ℓ₀ = Bool.false ∧ v'.containsBorrowMut ℓ₀ = Bool.false :=
                ⟨Val.not_containsLoanShr_of_update hnoInner.1 hv_upd hvs'_no_ls,
                 Val.not_containsLoanMut_of_update hnoInner.2.1 hv_upd hvs'_no_lm,
                 Val.not_containsBorrowMut_of_update hnoInner.2.2 hv_upd hvs'_no_bm⟩
              have hnoOuter' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
                  ¬ Ω'_c.containsLoanShr ℓ₀ ∧ ¬ Ω'_c.containsLoanMut ℓ₀ ∧ ¬ Ω'_c.containsBorrowMut ℓ₀ := by
                intro Ω'_c hupd_c'
                have hsame : Ω'_l.update h_loan (.lit .unit) = Ω_l.update h_loan (.lit .unit) :=
                  State.update_idem hupd_loan_l' _
                rw [hsame] at hupd_c'
                exact hnoOuter Ω'_c hupd_c'
              exact ⟨Ω'_l, hstep_l,
                StateRel.splitSharedLoan hinShr hlook_loan'_l hfreshLoan' hupd'_loan hnoInner' hnoOuter' hrew' huniq'_loan⟩
        · have hdisj : h_loan.Disjoint h_s' := ⟨hp_ls, hp_s⟩
          obtain ⟨Ω'_l, hstep_l, hlook'_loan, hupd'_loan, huniq'_loan, hlook_s_l, hupd_s_l⟩ :=
            endSharedLoan_comm_disjoint_loanShr hdisj hnotAbs' hlook hupd huniq hlook_s' hnoBor_1 hupd_s' hnoBor_l
          have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
            endSharedLoan_step_preserves_freshLoan hstep_l hfreshLoan
          have hinShr' : True := trivial
          have hnoOuter' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
              ¬ Ω'_c.containsLoanShr ℓ₀ ∧ ¬ Ω'_c.containsLoanMut ℓ₀ ∧ ¬ Ω'_c.containsBorrowMut ℓ₀ :=
            endSharedLoan_preserve_noLoanShrMut_disjoint
              hdisj hnotAbs' hlook hlook_s_l hupd_s_l (Ne.symm hne₀) hnoOuter
          exact ⟨Ω'_l, hstep_l,
            StateRel.splitSharedLoan (hnoInner := hnoInner) (hnoOuter := hnoOuter') (huniq := huniq'_loan)
              hinShr' hlook'_loan hfreshLoan' hupd'_loan hrew'⟩

theorem endSharedLoan_not_insideAbs_comm_reborrowMutBorrow
    {Ω_l Ω₁ Ω'_r : State} {h_m : Hole} {ℓ₀ ℓ₁ : Loan} {v_m : Val} {τ_m : Ty} {u : Unnamed}
    (hlook_m : Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hfresh₁ : Ω_l.FreshLoan ℓ₁)
    (hupd_m : Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize_m : v_m.sizeof = τ_m.sizeof)
    (huniq_m : h_m.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ_m))) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let w_u : Val := .borrowMut ℓ₀ (.loanMut ℓ₁ τ_m)
  rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor_s, hupd_s⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowMutBorrow hlook_m hfresh₁ hupd_m hfreshAnon hsize_m huniq_m⟩
  · have hlook_wu : (Ω₁.set (.unnamed u) w_u).lookup (.id (.unnamed u)) = some w_u :=
      State.set_self Ω₁ (.unnamed u) w_u
    have hroot_s : h_s.root ≠ .id (.unnamed u) := by
      intro hr
      obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_s
      rw [hr, Hole.ofRoot] at h_eq
      have hl := hlook_s
      rw [h_eq, State.lookup_append hlook_wu] at hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup, w_u] at hl
      · rw [Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup, w_u] at hl
        rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', _, rfl⟩
        · simp [Val.lookup] at hl
        · rw [Val.lookup_prepend] at hl; cases δ' <;> simp [Val.lookup] at hl
    have hlook_s1 : Ω₁.lookup h_s = some (.loanShr ℓ_s v_s) := by
      rwa [State.lookup_set_ne_root Ω₁ w_u hroot_s] at hlook_s
    rw [State.update_set_ne_root Ω₁ w_u v_s hroot_s] at hupd_s
    rcases Option.map_eq_some_iff.mp hupd_s with ⟨Ω'₁, hupd_s1, rfl⟩
    have hfreshAnon' : Ω'₁ (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd_s1 hroot_s, hfreshAnon]
    have hnoBor_1 : ¬ Ω₁.containsBorrowShrRes ℓ_s := by
      rintro (⟨id', z, hg, hc⟩ | hA)
      · by_cases hid : id' = .unnamed u
        · subst hid; rw [hfreshAnon] at hg; cases hg
        · exact hnoBor_s (Or.inl ⟨id', z, by rw [State.set_ne Ω₁ w_u hid, hg], hc⟩)
      · exact hnoBor_s (Or.inr hA)
    have hupd_inv : Ω₁.update h_m (.borrowMut ℓ₀ v_m) = some Ω_l := by
      rw [State.update_idem hupd_m]
      exact State.update_self_of_lookup_uniqueAbsIn huniq_m hlook_m
    have hc_bm : (Val.borrowMut ℓ₁ v_m).containsBorrowShrRes ℓ_s = Bool.false :=
      Val.containsBorrowShrRes_false_of_lookup_not (State.lookup_of_update hupd_m) hnoBor_1
    have hc_bm0 : (Val.borrowMut ℓ₀ v_m).containsBorrowShrRes ℓ_s = Bool.false := by
      simpa [Val.containsBorrowShrRes] using hc_bm
    have hnoBor_l : ¬ Ω_l.containsBorrowShrRes ℓ_s :=
      State.not_containsBorrowShrRes_of_update_any hupd_inv hnoBor_1 hc_bm0
    have hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁ :=
      ⟨huniq_m, hfresh₁, v_m, hlook_m, hupd_m, hsize_m⟩
    by_cases hp_m : h_s.IsPrefixOf h_m
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_m
      cases hloan_l_opt : Ω_l.lookup h_s with
      | none => rw [State.lookup_append_none hloan_l_opt] at hlook_m; contradiction
      | some w_l =>
        have hw_look : w_l.lookup vh = some (.borrowMut ℓ₀ v_m) := by
          rwa [State.lookup_append hloan_l_opt] at hlook_m
        obtain ⟨w_r, hw_upd, hupd_loan_1⟩ := State.update_append_inv hloan_l_opt vh hupd_m
        have hw_r_eq : w_r = .loanShr ℓ_s v_s :=
          Option.some.inj ((State.lookup_of_update hupd_loan_1).symm.trans hlook_s1)
        subst hw_r_eq
        obtain ⟨v_sl, vh', rfl, rfl, hv_look, hv_upd⟩ :=
          Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
        obtain ⟨Ω'_l, hupd_l, hlook_l'_s⟩ := State.update_lookup_self hloan_l_opt v_sl
        have hlook_new : Ω'_l.lookup (h_s.append vh') = some (.borrowMut ℓ₀ v_m) := by
          rw [State.lookup_append hlook_l'_s]; exact hv_look
        have hupd_new : Ω'_l.update (h_s.append vh') (.borrowMut ℓ₁ v_m) = some Ω'₁ := by
          have h1 := State.update_append hlook_l'_s vh' hv_upd
          have h2 := State.update_idem hupd_l v_s
          have h3 := State.update_idem hupd_loan_1 v_s
          rw [h1, h2, ← h3, hupd_s1]
        have hnotAbs_new : (h_s.append vh').insideAbs = Bool.false := by
          rw [Hole.insideAbs_append]; exact hnotAbs
        have huniq_new : (h_s.append vh').UniqueAbsIn Ω'_l :=
          Hole.uniqueAbsIn_of_insideAbs_false hnotAbs_new
        have hvs_no : v_sl.containsLoan ℓ₁ = Bool.false := by
          have hc := hfresh₁.containsLoan_false_of_lookup hloan_l_opt
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
        have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
          State.FreshLoan.of_update hfresh₁ hupd_l hvs_no
        exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_sl, hnotAbs, hloan_l_opt, hnoBor_l, hupd_l⟩,
          StateRel.reborrowMutBorrow hlook_new hfreshLoan' hupd_new hfreshAnon' hsize_m huniq_new⟩
    · have hvs_no_1 : v_s.containsLoan ℓ₁ = Bool.false := by
        by_cases hp : h_m.IsPrefixOf h_s
        · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · exact False.elim (hp_m (Hole.isPrefixOf_refl h_m))
          · have hl := hlook_s1
            rw [State.lookup_append (State.lookup_of_update hupd_m), Val.lookup_prepend] at hl
            cases δ <;> simp [Val.lookup] at hl
            have hl' : Ω_l.lookup (h_m.append (Hole.ValHole.prepend .borrowMut vh')) = some (.loanShr ℓ_s v_s) := by
              rw [State.lookup_append hlook_m, Val.lookup_prepend]; simpa [Val.lookup] using hl
            have hc := hfresh₁.containsLoan_false_of_lookup hl'
            simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
        · have hdisj : h_m.Disjoint h_s := ⟨hp, hp_m⟩
          have hlook_sl : Ω_l.lookup h_s = some (.loanShr ℓ_s v_s) := by
            rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hlook_s1
          have hc := hfresh₁.containsLoan_false_of_lookup hlook_sl
          simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      obtain ⟨Ω'_l, hlook_l, hupd_l, hm'⟩ :=
        hm.step_pullback hlook_s1 hupd_s1 hp_m rfl hvs_no_1
      obtain ⟨huniq'_m, hfresh'₁, v'_m, hlook'_m, hupd'_m, hsize'_m⟩ := hm'
      exact ⟨Ω'_l, Or.inr ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_l, hnoBor_l, hupd_l⟩,
        StateRel.reborrowMutBorrow hlook'_m hfresh'₁ hupd'_m hfreshAnon' hsize'_m huniq'_m⟩

theorem endSharedLoan_not_insideAbs_edge_step {Ω_l Ω_r Ω'_r : State}
    (hrel : StateRel Ω_l Ω_r)
    (hstep : IsZeroOrOneEndSharedLoanNotAbs Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndSharedLoanNotAbs Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  induction hrel generalizing Ω'_r with
  | refl _ => exact ⟨Ω'_r, hstep, .refl Ω'_r⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨Ω'_mid, hs_mid, hr₂⟩ := ih₂ hstep
    obtain ⟨Ω'_l, hs_l, hr₁⟩ := ih₁ hs_mid
    exact ⟨Ω'_l, hs_l, .trans hr₁ hr₂⟩
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    rcases hstep with rfl | ⟨h_s, ℓ_s, v_s, hnotAbs, hlook_s, hnoBor, hupd_s⟩
    · exact ⟨_, Or.inl rfl, StateRel.toSymbolic hlook hplain hfresh hupd hsize hty huniq⟩
    · exact Reorg.endSharedLoan_not_insideAbs_comm_toSymbolic
        hlook hplain hfresh hupd hsize hty (Hole.uniqueAbsIn_iff_countP.mp huniq) hnotAbs hlook_s hnoBor hupd_s
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    exact endSharedLoan_not_insideAbs_comm_moveValue
      ⟨hnotInBor, hnotInAbs, _, _, hlook, hnoOuter, hupd, hfresh, hsize, rfl⟩ hstep
  | toAbs hlook htoAbs hnodup hfresh =>
    exact endSharedLoan_not_insideAbs_comm_toAbs hlook htoAbs hnodup hfresh hstep
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact endSharedLoan_not_insideAbs_comm_mergeAbs
      hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hstep
  | @clearAbs Ω_l A hA hempty huniq =>
    rcases hstep with rfl | ⟨h, ℓ, v, hnotAbs, hlook, hnoBor, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.clearAbs hA hempty huniq⟩
    · have hnoBor_l := not_containsBorrowShrRes_of_removeAbs_empty hA hempty huniq hnoBor
      exact Reorg.endSharedLoan_not_insideAbs_comm_abs_only
        hnotAbs hlook hnoBor_l hupd rfl (fun x => StateRel.clearAbs hA hempty huniq)
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact endSharedLoan_not_insideAbs_comm_freshMutLoan
      ⟨hnotInShr, hnotInAbs, hfreshLoan, _, _, hlook, hupd, hfreshAnon, hsize, rfl⟩ hstep
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq =>
    exact endSharedLoan_not_insideAbs_comm_freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hstep
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact endSharedLoan_not_insideAbs_comm_reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hstep
  | freshSharedBorrow hlook hfreshAnon =>
    exact endSharedLoan_not_insideAbs_comm_freshSharedBorrow hlook hfreshAnon hstep
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq =>
    exact endSharedLoan_not_insideAbs_comm_reborrowSharedLoan
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hstep
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact endSharedLoan_not_insideAbs_comm_absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq hstep
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    exact endSharedLoan_not_insideAbs_comm_absEndDupSharedBorrow hA hvals hloan huniq hstep
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq =>
    exact endSharedLoan_not_insideAbs_comm_reborrowSharedBorrow
      hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hstep
  | splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    exact endSharedLoan_not_insideAbs_comm_splitSharedLoan
      hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq hstep
  | @absClearValue Ω_l A v pre suf hA hplain hvals huniq =>
    rcases hstep with rfl | ⟨h, ℓ, w, hnotAbs, hlook, hnoBor, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absClearValue hA hplain hvals huniq⟩
    · have hnoBor_l := not_containsBorrowShrRes_of_updateAbsVals hA huniq hnoBor
        (fun z hz hzc => by
          rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with (hp | rfl) | hs
          · exact ⟨z, List.mem_append_left _ hp, hzc⟩
          · rw [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows hplain ℓ] at hzc; cases hzc
          · exact ⟨z, List.mem_append_right _ hs, hzc⟩)
      exact Reorg.endSharedLoan_not_insideAbs_comm_abs_only
        hnotAbs hlook hnoBor_l hupd rfl (fun x => StateRel.absClearValue hA hplain hvals huniq)
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    rcases hstep with rfl | ⟨h, ℓ, w, hnotAbs, hlook, hnoBor, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
    · have hnoBor_l := not_containsBorrowShrRes_of_updateAbsVals hA huniq hnoBor
        (fun z hz hzc => by
          rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with (hp | rfl) | hs
          · exact ⟨z, by simp [hp], hzc⟩
          · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hzc
            rcases hzc with h0 | h1
            · rw [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows hplain₀ ℓ] at h0; cases h0
            · rw [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows hplain₁ ℓ] at h1; cases h1
          · exact ⟨z, by simp [hs], hzc⟩)
      exact Reorg.endSharedLoan_not_insideAbs_comm_abs_only
        hnotAbs hlook hnoBor_l hupd rfl (fun x => StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq)
  | @absDeconstructSum Ω_l A w v τ_s pre suf hA hw hvals hplain huniq =>
    rcases hstep with rfl | ⟨h, ℓ, w', hnotAbs, hlook, hnoBor, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absDeconstructSum hA hw hvals hplain huniq⟩
    · have hnoBor_l := not_containsBorrowShrRes_of_updateAbsVals hA huniq hnoBor
        (fun z hz hzc => by
          rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with (hp | rfl) | hs
          · exact ⟨z, by simp [hp], hzc⟩
          · rcases hw with rfl | rfl <;> simp only [Val.containsBorrowShrRes] at hzc <;>
            rw [Val.containsBorrowShrRes_false_of_hasNoLoansOrBorrows hplain ℓ] at hzc <;> cases hzc
          · exact ⟨z, by simp [hs], hzc⟩)
      exact Reorg.endSharedLoan_not_insideAbs_comm_abs_only
        hnotAbs hlook hnoBor_l hupd rfl (fun x => StateRel.absDeconstructSum hA hw hvals hplain huniq)
  | anonValue hfreshAnon hclear =>
    exact endSharedLoan_not_insideAbs_comm_anonValue hfreshAnon hclear hstep
  | @absPerm Ω_l A vals' hA hperm huniq =>
    rcases hstep with rfl | ⟨h, ℓ, w, hnotAbs, hlook, hnoBor, hupd⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absPerm hA hperm huniq⟩
    · have hnoBor_l := not_containsBorrowShrRes_of_updateAbsVals hA huniq hnoBor
        (fun z hz hzc => ⟨z, hperm.subset hz, hzc⟩)
      exact Reorg.endSharedLoan_not_insideAbs_comm_abs_only
        hnotAbs hlook hnoBor_l hupd rfl (fun x => StateRel.absPerm hA hperm huniq)
  | substLoan hfresh hvalid =>
    exact endSharedLoan_not_insideAbs_comm_substLoan hfresh hvalid hstep

/-- Unconditional preservation of `StateRel` across `Reorg.endSharedLoan` (outside abstractions)
    (discharging `ReorgEdgeCaseHyp.endSharedLoan_not_insideAbs_edge`). -/
theorem Reorg.endSharedLoan_not_insideAbs_edge_holds
    {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan} {v : Val}
    (hrel : StateRel Ω_l Ω_r)
    (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_r.lookup h = some (.loanShr ℓ v))
    (hnoBor : ¬ Ω_r.containsBorrowShrRes ℓ)
    (hupd : Ω_r.update h v = some Ω'_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨Ω'_l, hstep_l, hrel'⟩ := endSharedLoan_not_insideAbs_edge_step hrel
    (Or.inr ⟨h, ℓ, v, hnotAbs, hlook, hnoBor, hupd⟩)
  exact ⟨Ω'_l, hstep_l.toReorg, hrel'⟩

end LeanDev.LLBCSharp
