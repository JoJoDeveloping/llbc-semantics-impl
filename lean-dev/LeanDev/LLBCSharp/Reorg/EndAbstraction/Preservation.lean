import LeanDev.LLBCSharp.Reorg.EndAbstraction.StripAbs

namespace LeanDev.LLBCSharp

/-! ## Step B: Unifying Helpers for `stripAbs` Freshness -/

theorem State.freshLoan_stripAbs_iff {Ω : State} {a : AbsId} {A : RegionAbs} {ℓ : Loan}
    (huniq : Ω.UniqueAbsAt a) (hA : Ω.findAbs? a = some A) :
    (Ω.stripAbs a).FreshLoan ℓ ↔
      (Ω.removeAbs a).FreshLoan ℓ ∧
      ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false := by
  have hId : A.absId = a :=
    eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · rintro (⟨id, v, hget, hc⟩ | ⟨B, hB, hc⟩)
      · exact hf (Or.inl ⟨id, v, hget, hc⟩)
      · obtain ⟨hB_mem, hBa⟩ := List.mem_filter.mp hB
        have hne : (B.absId == a) = Bool.false := by simpa [bne] using hBa
        refine hf (Or.inr ⟨B, List.mem_map.mpr ⟨B, hB_mem, ?_⟩, hc⟩)
        simp [RegionAbs.stripAt, hne]
    · intro w hw
      cases hc : w.containsLoan ℓ with
      | false => rfl
      | true =>
        exfalso
        have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
        refine hf (Or.inr ⟨A.stripAt a, List.mem_map_of_mem hA_mem, ?_⟩)
        simp only [RegionAbs.stripAt, hId, beq_self_eq_true, ↓reduceIte, RegionAbs.containsLoan]
        exact List.any_eq_true.mpr ⟨w, hw, hc⟩
  · rintro ⟨hrem, hvals⟩ (⟨id, v, hget, hc⟩ | ⟨B, hB, hc⟩)
    · exact hrem (Or.inl ⟨id, v, hget, hc⟩)
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBa : B₀.absId = a
      · have hEq := eq_of_findAbs?_local huniq hA B₀ hB₀ hBa
        subst hEq
        simp only [RegionAbs.stripAt, hBa, beq_self_eq_true, ↓reduceIte, RegionAbs.containsLoan] at hc
        obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
        rw [hvals w hw] at hwc; cases hwc
      · have hBa' : (B₀.absId == a) = Bool.false := beq_false_of_ne hBa
        simp only [RegionAbs.stripAt, hBa', Bool.false_eq_true, ↓reduceIte] at hc
        exact hrem (Or.inr ⟨B₀, List.mem_filter.mpr ⟨hB₀, by simpa [bne] using hBa'⟩, hc⟩)

/-- Transfer `stripAbs`-freshness backwards across a single hole update. -/
theorem State.FreshLoan.stripAbs_of_update {Ω Ω' : State} {a : AbsId} {h : Hole} {u w : Val}
    {ℓ : Loan}
    (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hu : h.root.absId? = some a → u.stripLoansShr.containsLoan ℓ = Bool.false)
    (hu' : h.root.absId? ≠ some a → u.containsLoan ℓ = Bool.false)
    (hf : (Ω'.stripAbs a).FreshLoan ℓ) :
    (Ω.stripAbs a).FreshLoan ℓ := by
  by_cases heq : h.root.absId? = some a
  · have hlook_st := State.lookup_stripAbs_eq heq hlook
    have hupd_st := State.update_stripAbs_eq heq hupd
    have huniq_st : (h.stripLoansShr a).UniqueAbsIn (Ω.stripAbs a) :=
      (Hole.uniqueAbsIn_stripAbs Ω a h).mpr huniq
    have hinv : (Ω'.stripAbs a).update (h.stripLoansShr a) u.stripLoansShr = some (Ω.stripAbs a) :=
      (State.update_idem hupd_st _).trans (State.update_self_of_lookup_uniqueAbsIn huniq_st hlook_st)
    exact State.FreshLoan.of_update hf hinv (hu heq)
  · have hlook_st : (Ω.stripAbs a).lookup h = some u := by
      rw [State.lookup_stripAbs_ne Ω heq, hlook]
    have hupd_st := State.update_stripAbs_ne heq hupd
    have hinv : (Ω'.stripAbs a).update h u = some (Ω.stripAbs a) :=
      (State.update_idem hupd_st _).trans
        (State.update_self_of_lookup_uniqueAbsIn (huniq.stripAbs_ne heq) hlook_st)
    exact State.FreshLoan.of_update hf hinv (hu' heq)

/-! ## Step 8b: `updateAbsVals` Steps (`absClearValue`, `absPerm`, `absDeconstruct*`) -/

private theorem freshLoan_removeAbs_of_updateAbsVals {Ω : State} {a b : AbsId} {B : RegionAbs}
    {vals' : List Val} {ℓ : Loan}
    (hB : Ω.findAbs? b = some B) (huniq : Ω.UniqueAbsAt b)
    (hsub : ∀ w ∈ B.vals, w.containsLoan ℓ = Bool.true → ∃ w' ∈ vals', w'.containsLoan ℓ = Bool.true)
    (hf : ((Ω.updateAbsVals b vals').removeAbs a).FreshLoan ℓ) :
    (Ω.removeAbs a).FreshLoan ℓ := by
  have hBid : B.absId = b :=
    eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == b) hB)
  rintro (h | ⟨C, hC, hc⟩)
  · exact hf (Or.inl h)
  · obtain ⟨hC_mem, hCa⟩ := List.mem_filter.mp hC
    by_cases hCb : C.absId = b
    · have hCeq := eq_of_findAbs?_local huniq hB C hC_mem hCb
      rw [hCeq] at hc hCa hC_mem
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      obtain ⟨w', hw', hw'c⟩ := hsub w hw hwc
      have hmem : { B with vals := vals' } ∈ ((Ω.updateAbsVals b vals').removeAbs a).abs := by
        refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨B, hC_mem, by simp [hBid]⟩, by simpa using hCa⟩
      exact hf (Or.inr ⟨_, hmem, List.any_eq_true.mpr ⟨w', hw', hw'c⟩⟩)
    · have hmem : C ∈ ((Ω.updateAbsVals b vals').removeAbs a).abs :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨C, hC_mem, by simp [beq_false_of_ne hCb]⟩, hCa⟩
      exact hf (Or.inr ⟨C, hmem, hc⟩)

theorem EnvState.SemWF.stripAbs_of_extra {prog_hllc : HLLC.Prog} {a : AbsId} {S : EnvState}
    (hS : S.SemWF prog_hllc) (hextra : S.Ω.StripAbsExtra a) : (S.stripAbs a).SemWF prog_hllc :=
  (EnvState.stripAbs_reorg_of_extra hS.wf.wf_Ω.allUniqueAbs hextra).preserves_semWF hS

private theorem flatMap_map_stripLoansShr_activeLoansMutTyped (vs : List Val) :
    (vs.map Val.stripLoansShr).flatMap Val.activeLoansMutTyped = vs.flatMap Val.activeLoansMutTyped := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

private theorem applyAbsPermHLLC_stripLoansShr (A : RegionAbs) (vals' : List Val) (ρ : HLLCEnv) :
    applyAbsPermHLLC { A with vals := A.vals.map Val.stripLoansShr } (vals'.map Val.stripLoansShr) ρ =
      applyAbsPermHLLC A vals' ρ := by
  simp only [applyAbsPermHLLC, RegionAbs.loansMutTyped, RegionAbs.borrowsMutTyped,
    flatMap_map_stripLoansShr_activeLoansMutTyped, flatMap_map_stripLoansShr_activeBorrowsMutTyped]

private theorem stripAbs_extra_updateAbsVals_self {a : AbsId} {S_r S'_r : EnvState} {Ω_l : State}
    {B : RegionAbs} {vals' : List Val}
    (hB : Ω_l.findAbs? a = some B)
    (hΩ_r : S_r.Ω = Ω_l.updateAbsVals a vals')
    (hstep : IsEndAbsWithLoans a S_r S'_r)
    (hperm : (B.vals.flatMap Val.allLoansShr).Perm (vals'.flatMap Val.allLoansShr))
    (hsub : ∀ ℓ, ∀ w ∈ B.vals, w.stripLoansShr.containsLoan ℓ = Bool.true →
      ∃ w' ∈ vals', w'.stripLoansShr.containsLoan ℓ = Bool.true) :
    Ω_l.StripAbsExtra a := fun A hA => by
  rw [hB] at hA; injection hA with hEq; subst hEq
  cases hstep.to_canEndAbsWithLoans with
  | @mk _ A_r _ _ _ hA_r _ _ _ hnodup hfresh =>
    dsimp only [EnvState.findAbs?] at hA_r
    rw [hΩ_r, State.findAbs?_updateAbsVals_self hB] at hA_r
    injection hA_r with hEq; subst hEq
    refine ⟨hperm.nodup_iff.mpr hnodup, fun ℓ hℓ => ?_⟩
    obtain ⟨hf, hstr⟩ := hfresh ℓ (hperm.mem_iff.mp hℓ)
    rw [hΩ_r, State.removeAbs_updateAbsVals_self] at hf
    refine ⟨hf, fun w hw => ?_⟩
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    cases hc : w₀.stripLoansShr.containsLoan ℓ with
    | false => rfl
    | true =>
      obtain ⟨w', hw', hw'c⟩ := hsub ℓ w₀ hw₀ hc
      rw [hstr _ (List.mem_map_of_mem hw')] at hw'c; cases hw'c

theorem endAbsWithLoans_comm_absPerm {S_l S'_r : EnvState} {A_perm : RegionAbs} {vals' : List Val}
    {a : AbsId}
    (hS_l : S_l.SemWF [])
    (hA_perm : S_l.findAbs? A_perm.absId = some A_perm)
    (hperm : A_perm.vals.Perm vals')
    (huniq_perm : S_l.UniqueAbsAt A_perm.absId)
    (hstep : IsEndAbsWithLoans a (S_l.permAbsVals A_perm vals') S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
    hstep.stripAbs_step
  by_cases hEq : A_perm.absId = a
  · subst hEq
    have hextra_l : S_l.Ω.StripAbsExtra A_perm.absId :=
      stripAbs_extra_updateAbsVals_self hA_perm rfl hstep (hperm.flatMap_right _)
        (fun _ w hw hc => ⟨w, hperm.mem_iff.mp hw, hc⟩)
    let A_perm_st : RegionAbs := { A_perm with vals := A_perm.vals.map Val.stripLoansShr }
    have hst_eq : (S_l.permAbsVals A_perm vals').stripAbs A_perm.absId =
        (S_l.stripAbs A_perm.absId).permAbsVals A_perm_st (vals'.map Val.stripLoansShr) := by
      simp [EnvState.permAbsVals, EnvState.stripAbs, EnvState.stepTo, A_perm_st,
        State.stripAbs_updateAbsVals_self, applyAbsPermHLLC_stripLoansShr]
    rw [hst_eq] at hA_st hrel_st happly_st huniq_st
    have hA_perm' : (S_l.stripAbs A_perm.absId).findAbs? A_perm_st.absId = some A_perm_st := by
      simp [EnvState.findAbs?, EnvState.stripAbs, A_perm_st, State.findAbs?_stripAbs_self,
        show S_l.Ω.findAbs? A_perm.absId = some A_perm from hA_perm]
    obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_absPerm (hS_l.stripAbs_of_extra hextra_l)
      hA_perm' (hperm.map _) ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq_perm)
      hA_st hrel_st happly_st huniq_st
    rw [hId_st] at hs_l
    exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩
  · have hne : a ≠ A_perm.absId := Ne.symm hEq
    have hextra_l : S_l.Ω.StripAbsExtra a :=
      State.StripAbsExtra.of_unchanged hstep (State.findAbs?_updateAbsVals_ne S_l.Ω hne vals')
        (fun _ _ _ _ hf => freshLoan_removeAbs_of_updateAbsVals hA_perm huniq_perm
          (fun w hw hc => ⟨w, hperm.mem_iff.mp hw, hc⟩) hf)
    have hst_eq : (S_l.permAbsVals A_perm vals').stripAbs a =
        (S_l.stripAbs a).permAbsVals A_perm vals' := by
      simp [EnvState.permAbsVals, EnvState.stripAbs, EnvState.stepTo,
        State.stripAbs_updateAbsVals_ne S_l.Ω hEq]
    rw [hst_eq] at hA_st hrel_st happly_st huniq_st
    have hA_perm_st : (S_l.stripAbs a).findAbs? A_perm.absId = some A_perm := by
      simpa [EnvState.findAbs?, EnvState.stripAbs, State.findAbs?_stripAbs_ne S_l.Ω hEq] using hA_perm
    obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_absPerm (hS_l.stripAbs_of_extra hextra_l)
      hA_perm_st hperm ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq_perm)
      hA_st hrel_st happly_st huniq_st
    rw [hId_st] at hs_l
    exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

private theorem Val.allLoansShr_eq_nil_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.allLoansShr = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.allLoansShr]

theorem endAbsWithLoans_comm_absClearValue {S_l S'_r : EnvState} {A_clear : RegionAbs} {v : Val}
    {pre suf : List Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hA_clear : S_l.findAbs? A_clear.absId = some A_clear)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A_clear.vals = pre ++ [v] ++ suf)
    (huniq_clear : S_l.UniqueAbsAt A_clear.absId)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)) S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hv_nil := Val.allLoansShr_eq_nil_of_hasNoLoansOrBorrows hplain
  have hv_strip : v.stripLoansShr = v := Val.stripLoansShr_eq_self_of_allLoansShr_nil hv_nil
  have hmem_of : ∀ w ∈ A_clear.vals, w ≠ v → w ∈ pre ++ suf := by
    intro w hw hne
    rw [hvals] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with (hw | rfl) | hw
    · exact Or.inl hw
    · exact absurd rfl hne
    · exact Or.inr hw
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
    hstep.stripAbs_step
  by_cases hEq : A_clear.absId = a
  · subst hEq
    have hextra_l : S_l.Ω.StripAbsExtra A_clear.absId :=
      stripAbs_extra_updateAbsVals_self hA_clear rfl hstep
        (by rw [hvals]; simp [List.flatMap_append, hv_nil])
        (fun ℓ w hw hc => ⟨w, hmem_of w hw (fun e => by
          subst e; rw [hv_strip, Val.containsLoan_false_of_hasNoLoansOrBorrows hplain ℓ] at hc; cases hc), hc⟩)
    let A_st₀ : RegionAbs := { A_clear with vals := A_clear.vals.map Val.stripLoansShr }
    have hst_eq : (S_l.stepTo (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)) S_l.ρ).stripAbs A_clear.absId =
        (S_l.stripAbs A_clear.absId).stepTo
          ((S_l.stripAbs A_clear.absId).Ω.updateAbsVals A_st₀.absId (pre.map Val.stripLoansShr ++ suf.map Val.stripLoansShr))
          (S_l.stripAbs A_clear.absId).ρ := by
      simp [EnvState.stripAbs, EnvState.stepTo, A_st₀, State.stripAbs_updateAbsVals_self, List.map_append]
    rw [hst_eq] at hA_st hrel_st happly_st huniq_st
    have hA' : (S_l.stripAbs A_clear.absId).findAbs? A_st₀.absId = some A_st₀ := by
      simp [EnvState.findAbs?, EnvState.stripAbs, A_st₀, State.findAbs?_stripAbs_self,
        show S_l.Ω.findAbs? A_clear.absId = some A_clear from hA_clear]
    have hvals' : A_st₀.vals = pre.map Val.stripLoansShr ++ [v.stripLoansShr] ++ suf.map Val.stripLoansShr := by
      simp [A_st₀, hvals]
    obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_absClearValue (hS_l.stripAbs_of_extra hextra_l)
      hA' (by rw [hv_strip]; exact hplain) hvals' ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq_clear)
      hA_st hrel_st happly_st huniq_st
    rw [hId_st] at hs_l
    exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩
  · have hne : a ≠ A_clear.absId := Ne.symm hEq
    have hextra_l : S_l.Ω.StripAbsExtra a :=
      State.StripAbsExtra.of_unchanged hstep (State.findAbs?_updateAbsVals_ne S_l.Ω hne (pre ++ suf))
        (fun _ _ ℓ' _ hf => freshLoan_removeAbs_of_updateAbsVals hA_clear huniq_clear
          (fun w hw hc => ⟨w, hmem_of w hw (fun e => by
            subst e; rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hplain ℓ'] at hc; cases hc), hc⟩) hf)
    have hst_eq : (S_l.stepTo (S_l.Ω.updateAbsVals A_clear.absId (pre ++ suf)) S_l.ρ).stripAbs a =
        (S_l.stripAbs a).stepTo ((S_l.stripAbs a).Ω.updateAbsVals A_clear.absId (pre ++ suf)) (S_l.stripAbs a).ρ := by
      simp [EnvState.stripAbs, EnvState.stepTo, State.stripAbs_updateAbsVals_ne S_l.Ω hEq]
    rw [hst_eq] at hA_st hrel_st happly_st huniq_st
    have hA_st' : (S_l.stripAbs a).findAbs? A_clear.absId = some A_clear := by
      simpa [EnvState.findAbs?, EnvState.stripAbs, State.findAbs?_stripAbs_ne S_l.Ω hEq] using hA_clear
    obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_absClearValue (hS_l.stripAbs_of_extra hextra_l)
      hA_st' hplain hvals ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq_clear)
      hA_st hrel_st happly_st huniq_st
    rw [hId_st] at hs_l
    exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_absDeconstructPair {S_l S'_r : EnvState} {A_dec : RegionAbs}
    {v₀ v₁ : Val} {pre suf : List Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hA_dec : S_l.findAbs? A_dec.absId = some A_dec)
    (hvals : A_dec.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hplain₀ : v₀.hasNoBorrows = Bool.true)
    (hplain₁ : v₁.hasNoBorrows = Bool.true)
    (huniq_dec : S_l.UniqueAbsAt A_dec.absId)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hsub_gen : ∀ (f : Val → Val) (ℓ : Loan),
      (∀ x y, (f (.pair x y)).containsLoan ℓ = ((f x).containsLoan ℓ || (f y).containsLoan ℓ)) →
      ∀ w ∈ A_dec.vals, (f w).containsLoan ℓ = Bool.true →
        ∃ w' ∈ pre ++ [v₀, v₁] ++ suf, (f w').containsLoan ℓ = Bool.true := by
    intro f ℓ hf w hw hc
    rw [hvals] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hw | rfl) | hw
    · exact ⟨w, by simp [hw], hc⟩
    · rw [hf] at hc
      rcases Bool.or_eq_true_iff.mp hc with h | h
      · exact ⟨v₀, by simp, h⟩
      · exact ⟨v₁, by simp, h⟩
    · exact ⟨w, by simp [hw], hc⟩
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
    hstep.stripAbs_step
  by_cases hEq : A_dec.absId = a
  · subst hEq
    have hextra_l : S_l.Ω.StripAbsExtra A_dec.absId :=
      stripAbs_extra_updateAbsVals_self hA_dec rfl hstep
        (by rw [hvals]; simp [List.flatMap_append, Val.allLoansShr])
        (fun ℓ => hsub_gen Val.stripLoansShr ℓ (fun x y => by simp [Val.stripLoansShr, Val.containsLoan]))
    let A_st₀ : RegionAbs := { A_dec with vals := A_dec.vals.map Val.stripLoansShr }
    have hst_eq : (S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ).stripAbs A_dec.absId =
        (S_l.stripAbs A_dec.absId).stepTo
          ((S_l.stripAbs A_dec.absId).Ω.updateAbsVals A_st₀.absId
            (pre.map Val.stripLoansShr ++ [v₀.stripLoansShr, v₁.stripLoansShr] ++ suf.map Val.stripLoansShr))
          (S_l.stripAbs A_dec.absId).ρ := by
      simp [EnvState.stripAbs, EnvState.stepTo, A_st₀, State.stripAbs_updateAbsVals_self]
    rw [hst_eq] at hA_st hrel_st happly_st huniq_st
    have hA' : (S_l.stripAbs A_dec.absId).findAbs? A_st₀.absId = some A_st₀ := by
      simp [EnvState.findAbs?, EnvState.stripAbs, A_st₀, State.findAbs?_stripAbs_self,
        show S_l.Ω.findAbs? A_dec.absId = some A_dec from hA_dec]
    have hvals' : A_st₀.vals = pre.map Val.stripLoansShr ++ [.pair v₀.stripLoansShr v₁.stripLoansShr] ++
        suf.map Val.stripLoansShr := by
      simp [A_st₀, hvals, Val.stripLoansShr]
    obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructPair (hS_l.stripAbs_of_extra hextra_l)
      hA' hvals' (by simpa using hplain₀) (by simpa using hplain₁)
      ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq_dec) hA_st hrel_st happly_st huniq_st
    rw [hId_st] at hs_l
    exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩
  · have hne : a ≠ A_dec.absId := Ne.symm hEq
    have hextra_l : S_l.Ω.StripAbsExtra a :=
      State.StripAbsExtra.of_unchanged hstep
        (State.findAbs?_updateAbsVals_ne S_l.Ω hne (pre ++ [v₀, v₁] ++ suf))
        (fun _ _ ℓ' _ hf => freshLoan_removeAbs_of_updateAbsVals hA_dec huniq_dec
          (hsub_gen id ℓ' (fun x y => by simp [Val.containsLoan])) hf)
    have hst_eq : (S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ).stripAbs a =
        (S_l.stripAbs a).stepTo
          ((S_l.stripAbs a).Ω.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf))
          (S_l.stripAbs a).ρ := by
      simp [EnvState.stripAbs, EnvState.stepTo, State.stripAbs_updateAbsVals_ne S_l.Ω hEq]
    rw [hst_eq] at hA_st hrel_st happly_st huniq_st
    have hA_st' : (S_l.stripAbs a).findAbs? A_dec.absId = some A_dec := by
      simpa [EnvState.findAbs?, EnvState.stripAbs, State.findAbs?_stripAbs_ne S_l.Ω hEq] using hA_dec
    obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructPair (hS_l.stripAbs_of_extra hextra_l)
      hA_st' hvals hplain₀ hplain₁ ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq_dec)
      hA_st hrel_st happly_st huniq_st
    rw [hId_st] at hs_l
    exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_absDeconstructSum {S_l S'_r : EnvState} {A_dec : RegionAbs}
    {w v : Val} {τ : Ty} {pre suf : List Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hA_dec : S_l.findAbs? A_dec.absId = some A_dec)
    (hw : w = .left v τ ∨ w = .right v τ)
    (hvals : A_dec.vals = pre ++ [w] ++ suf)
    (hplain : v.hasNoBorrows = Bool.true)
    (huniq_dec : S_l.UniqueAbsAt A_dec.absId)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)) S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hsub_gen : ∀ (f : Val → Val) (ℓ : Loan), (f w).containsLoan ℓ = (f v).containsLoan ℓ →
      ∀ w₀ ∈ A_dec.vals, (f w₀).containsLoan ℓ = Bool.true →
        ∃ w' ∈ pre ++ [v] ++ suf, (f w').containsLoan ℓ = Bool.true := by
    intro f ℓ hf w₀ hw₀ hc
    rw [hvals] at hw₀
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw₀
    rcases hw₀ with (hw₀ | rfl) | hw₀
    · exact ⟨w₀, by simp [hw₀], hc⟩
    · exact ⟨v, by simp, hf ▸ hc⟩
    · exact ⟨w₀, by simp [hw₀], hc⟩
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
    hstep.stripAbs_step
  by_cases hEq : A_dec.absId = a
  · subst hEq
    have hextra_l : S_l.Ω.StripAbsExtra A_dec.absId :=
      stripAbs_extra_updateAbsVals_self hA_dec rfl hstep
        (by rw [hvals]; rcases hw with rfl | rfl <;> simp [List.flatMap_append, Val.allLoansShr])
        (fun ℓ => hsub_gen Val.stripLoansShr ℓ
          (by rcases hw with rfl | rfl <;> simp [Val.stripLoansShr, Val.containsLoan]))
    let A_st₀ : RegionAbs := { A_dec with vals := A_dec.vals.map Val.stripLoansShr }
    have hst_eq : (S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)) S_l.ρ).stripAbs A_dec.absId =
        (S_l.stripAbs A_dec.absId).stepTo
          ((S_l.stripAbs A_dec.absId).Ω.updateAbsVals A_st₀.absId
            (pre.map Val.stripLoansShr ++ [v.stripLoansShr] ++ suf.map Val.stripLoansShr))
          (S_l.stripAbs A_dec.absId).ρ := by
      simp [EnvState.stripAbs, EnvState.stepTo, A_st₀, State.stripAbs_updateAbsVals_self]
    rw [hst_eq] at hA_st hrel_st happly_st huniq_st
    have hA' : (S_l.stripAbs A_dec.absId).findAbs? A_st₀.absId = some A_st₀ := by
      simp [EnvState.findAbs?, EnvState.stripAbs, A_st₀, State.findAbs?_stripAbs_self,
        show S_l.Ω.findAbs? A_dec.absId = some A_dec from hA_dec]
    have hvals' : A_st₀.vals = pre.map Val.stripLoansShr ++ [w.stripLoansShr] ++ suf.map Val.stripLoansShr := by
      simp [A_st₀, hvals]
    have hw' : w.stripLoansShr = .left v.stripLoansShr τ ∨ w.stripLoansShr = .right v.stripLoansShr τ := by
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructSum (hS_l.stripAbs_of_extra hextra_l)
      hA' hw' hvals' (by simpa using hplain)
      ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq_dec) hA_st hrel_st happly_st huniq_st
    rw [hId_st] at hs_l
    exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩
  · have hne : a ≠ A_dec.absId := Ne.symm hEq
    have hextra_l : S_l.Ω.StripAbsExtra a :=
      State.StripAbsExtra.of_unchanged hstep
        (State.findAbs?_updateAbsVals_ne S_l.Ω hne (pre ++ [v] ++ suf))
        (fun _ _ ℓ' _ hf => freshLoan_removeAbs_of_updateAbsVals hA_dec huniq_dec
          (hsub_gen id ℓ' (by rcases hw with rfl | rfl <;> simp [Val.containsLoan])) hf)
    have hst_eq : (S_l.stepTo (S_l.Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)) S_l.ρ).stripAbs a =
        (S_l.stripAbs a).stepTo
          ((S_l.stripAbs a).Ω.updateAbsVals A_dec.absId (pre ++ [v] ++ suf))
          (S_l.stripAbs a).ρ := by
      simp [EnvState.stripAbs, EnvState.stepTo, State.stripAbs_updateAbsVals_ne S_l.Ω hEq]
    rw [hst_eq] at hA_st hrel_st happly_st huniq_st
    have hA_st' : (S_l.stripAbs a).findAbs? A_dec.absId = some A_dec := by
      simpa [EnvState.findAbs?, EnvState.stripAbs, State.findAbs?_stripAbs_ne S_l.Ω hEq] using hA_dec
    obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructSum (hS_l.stripAbs_of_extra hextra_l)
      hA_st' hw hvals hplain ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq_dec)
      hA_st hrel_st happly_st huniq_st
    rw [hId_st] at hs_l
    exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

/-! ## Step B (cont.): `allLoansShr` Bookkeeping Under Updates Inside an Abstraction -/

theorem Val.update_allLoansShr_perm {v : Val} {vh : ValHole} {u u' v' : Val}
    (hlook : v.lookup vh = some u) (hupd : v.update vh u' = some v') :
    (v.allLoansShr ++ u'.allLoansShr).Perm (v'.allLoansShr ++ u.allLoansShr) := by
  induction vh generalizing u u' v' with
  | here =>
    simp only [Val.lookup, Option.some.injEq] at hlook
    simp only [Val.update, Option.some.injEq] at hupd
    subst hlook hupd
    exact List.perm_append_comm
  | step vh δ ih =>
    cases hp : v.lookup vh with
    | none => cases δ <;> simp [Val.lookup, hp] at hlook
    | some p =>
      cases δ <;> cases p <;> simp [Val.lookup, Val.update, hp] at hlook hupd <;>
      (subst hlook
       have h := ih hp hupd
       rw [List.perm_iff_count] at h ⊢
       intro x; have := h x
       simp only [Val.allLoansShr, List.count_append, List.count_cons] at this ⊢
       omega)

theorem List.flatMap_set_perm_append {l : List Val} {idx : Nat} {x x' : Val} {L L' : List Loan}
    (hget : l[idx]? = some x)
    (hp : (x.allLoansShr ++ L).Perm (x'.allLoansShr ++ L')) :
    (l.flatMap Val.allLoansShr ++ L).Perm ((l.set idx x').flatMap Val.allLoansShr ++ L') := by
  induction l generalizing idx with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      rw [List.perm_iff_count] at hp ⊢
      intro y; have := hp y
      simp only [List.set_cons_zero, List.flatMap_cons, List.count_append] at this ⊢
      omega
    | succ n =>
      simp only [List.getElem?_cons_succ] at hget
      have h := ih hget
      rw [List.perm_iff_count] at h ⊢
      intro y; have := h y
      simp only [List.set_cons_succ, List.flatMap_cons, List.count_append] at this ⊢
      omega

theorem State.findAbs?_update_in_abs_perm {Ω Ω' : State} {a : AbsId} {h : Hole} {u w : Val}
    {A : RegionAbs}
    (heq : h.root.absId? = some a) (hlook : Ω.lookup h = some u)
    (hupd : Ω.update h w = some Ω') (hA : Ω.findAbs? a = some A) :
    ∃ A', Ω'.findAbs? a = some A' ∧
      (A.vals.flatMap Val.allLoansShr ++ w.allLoansShr).Perm
        (A'.vals.flatMap Val.allLoansShr ++ u.allLoansShr) := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs absId₀ idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    rw [heq] at h_eq
    simp only [Hole.ofRoot] at h_eq
    rw [h_eq] at hlook hupd
    cases hlook₀ : Ω.lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hlook; cases hlook
    | some x =>
      rw [State.lookup_append hlook₀] at hlook
      obtain ⟨x', hx_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd
      simp only [State.lookup, hA] at hlook₀
      simp only [State.update, hA] at hupd₀
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
      subst hupd₀
      have hId : A.absId = a :=
        eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == a) hA)
      refine ⟨{ A with vals := A.vals.set idx x' }, ?_, ?_⟩
      · simpa [hId] using State.findAbs?_updateAbsVals_self hA (A.vals.set idx x')
      · exact List.flatMap_set_perm_append hlook₀ (Val.update_allLoansShr_perm hlook hx_upd)

private theorem IsEndAbsWithLoans.stripFresh {a : AbsId} {S S' : EnvState}
    (h : IsEndAbsWithLoans a S S') :
    ∀ A, S.Ω.findAbs? a = some A →
      (A.vals.flatMap Val.allLoansShr).Nodup ∧
      ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr, (S.Ω.stripAbs a).FreshLoan ℓ := by
  intro A hA
  cases h.to_canEndAbsWithLoans with
  | @mk _ A_r _ _ _ hA_r huniq_r _ _ hnodup hfresh =>
    dsimp only [EnvState.findAbs?] at hA_r
    rw [hA] at hA_r; injection hA_r with hEq; subst hEq
    exact ⟨hnodup, fun ℓ hℓ => (State.freshLoan_stripAbs_iff huniq_r hA).mpr (hfresh ℓ hℓ)⟩

private theorem Hole.UniqueAbsIn.uniqueAbsAt_of_root {Ω : State} {h : Hole} {a : AbsId}
    (huniq : h.UniqueAbsIn Ω) (heq : h.root.absId? = some a) : Ω.UniqueAbsAt a := by
  simp only [Hole.UniqueAbsIn, Hole.absId?_eq_root_absId?, heq] at huniq
  exact huniq

/-- Generic `StripAbsExtra` transfer for steps updating a hole inside the ended abstraction `a`. -/
private theorem stripAbs_extra_update_in_abs {a : AbsId} {Ω_l Ω_r : State}
    {h : Hole} {u w : Val} {ext : List Loan}
    (hlook : Ω_l.lookup h = some u) (hupd : Ω_l.update h w = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l) (heq : h.root.absId? = some a)
    (hR : ∀ A, Ω_r.findAbs? a = some A →
      (A.vals.flatMap Val.allLoansShr).Nodup ∧
      ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr, (Ω_r.stripAbs a).FreshLoan ℓ ∧
        (w.stripLoansShr.containsLoan ℓ = Bool.false → u.stripLoansShr.containsLoan ℓ = Bool.false))
    (hw : w.allLoansShr.Perm (ext ++ u.allLoansShr)) :
    Ω_l.StripAbsExtra a := fun A hA => by
  have huniqA := huniq.uniqueAbsAt_of_root heq
  obtain ⟨A', hA', hperm⟩ := State.findAbs?_update_in_abs_perm heq hlook hupd hA
  obtain ⟨hnodup, hfresh⟩ := hR A' hA'
  have hp : (A.vals.flatMap Val.allLoansShr ++ ext).Perm (A'.vals.flatMap Val.allLoansShr) := by
    have h1 := (List.Perm.append_left (A.vals.flatMap Val.allLoansShr) hw).symm.trans hperm
    rw [← List.append_assoc] at h1
    exact List.perm_append_right_iff _ |>.mp h1
  refine ⟨List.Nodup.sublist (List.sublist_append_left _ _) (hp.nodup_iff.mpr hnodup),
    fun ℓ hℓ => ?_⟩
  obtain ⟨hf_r, hstrip⟩ := hfresh ℓ (hp.subset (List.mem_append_left _ hℓ))
  have hw_false : w.stripLoansShr.containsLoan ℓ = Bool.false :=
    hf_r.containsLoan_false_of_lookup (State.lookup_stripAbs_eq heq (State.lookup_of_update hupd))
  have hf_l := State.FreshLoan.stripAbs_of_update hlook hupd huniq (fun _ => hstrip hw_false)
    (fun hne => absurd heq hne) hf_r
  exact (State.freshLoan_stripAbs_iff huniqA hA).mp hf_l

theorem endAbsWithLoans_comm_toSymbolic_in_abs {S_l S'_r : EnvState} {Ω_r : State} {h : Hole}
    {v : Val} {σ : SymId} {τ : Ty} {hv : HLLC.Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : S_l.FreshSym σ)
    (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
    (heval : EvalVal S_l.Ω S_l.ρ v (some hv))
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (huniq_sym : h.UniqueAbsIn S_l.Ω)
    (heq : h.root.absId? = some a)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv)) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hv_nil := Val.allLoansShr_eq_nil_of_isPlainVal hplain
  have hv_strip : v.stripLoansShr = v := Val.stripLoansShr_eq_self_of_allLoansShr_nil hv_nil
  have hextra_l : S_l.Ω.StripAbsExtra a :=
    stripAbs_extra_update_in_abs (ext := []) hlook hupd huniq_sym heq (fun A hA => by
      obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
      exact ⟨hn, fun ℓ hℓ => ⟨hf ℓ hℓ, fun _ => by
        rw [hv_strip]; exact Val.containsLoan_false_of_isPlainVal hplain ℓ⟩⟩)
      (by simp [Val.allLoansShr, hv_nil])
  have hlook_st := State.lookup_stripAbs_eq heq hlook
  rw [hv_strip] at hlook_st
  have hupd_st := State.update_stripAbs_eq heq hupd
  simp only [Val.stripLoansShr] at hupd_st
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
    hstep.stripAbs_step
  subst hId_st
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_toSymbolic_in_abs
    (hS_l.stripAbs_of_extra hextra_l) hlook_st hplain
    ((State.freshSym_stripAbs S_l.Ω _ σ).mpr hfresh) hupd_st
    (heval.stripAbs_of_extra hS_l.wf_Ω hS_l.uniqueLoanShr hextra_l
      (fun _ hc => containsBorrowShrRes_of_lookup hlook hc))
    hsize hty ((Hole.uniqueAbsIn_stripAbs S_l.Ω _ h).mpr huniq_sym)
    (by rw [Hole.root_stripLoansShr]; exact heq) hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem endAbsWithLoans_comm_freshSharedLoan_eq {S_l S'_r : EnvState} {Ω_r : State} {h : Hole}
    {v : Val} {ℓ : Loan} {a : AbsId}
    (hlook : S_l.lookup h = some v)
    (hupd : S_l.Ω.update h (.loanShr ℓ v) = some Ω_r)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (heq : h.root.absId? = some a)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hlook_st := State.lookup_stripAbs_eq heq hlook
  have hupd_st := State.update_stripAbs_eq heq hupd
  simp only [Val.stripLoansShr] at hupd_st
  have hself := State.update_self_of_lookup_uniqueAbsIn
    ((Hole.uniqueAbsIn_stripAbs S_l.Ω a h).mpr huniq) hlook_st
  rw [hself] at hupd_st
  injection hupd_st with hst_eq
  have hextra_l : S_l.Ω.StripAbsExtra a :=
    stripAbs_extra_update_in_abs (ext := [ℓ]) hlook hupd huniq heq (fun A hA => by
      obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
      exact ⟨hn, fun ℓ' hℓ' => ⟨hf ℓ' hℓ', fun hc => by simpa [Val.stripLoansShr] using hc⟩⟩)
      (by simp [Val.allLoansShr])
  have hs_r := hstep.to_canEndAbsWithLoans.to_isEndAbstractionAt_stripAbs
  have hst_env : (S_l.stepTo Ω_r S_l.ρ).stripAbs a = S_l.stripAbs a := by
    simp [EnvState.stripAbs, EnvState.stepTo, ← hst_eq]
  rw [hst_env] at hs_r
  exact ⟨S'_r, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_r hextra_l), .refl S'_r⟩

private theorem EvalValDefault.stripLoansShr_iff {Ω : State} {ρ : HLLCEnv} {v : Val}
    {hv? : Option HLLC.Val} :
    EvalValDefault Ω ρ v.stripLoansShr hv? ↔ EvalValDefault Ω ρ v hv? := by
  induction v generalizing hv? with
  | lit _ | sym _ _ | bot _ | loanMut _ _ | ignored _ | borrowShr _ _ | borrowRes _ _ =>
    exact Iff.rfl
  | pair _ _ ih₀ ih₁ =>
    exact ⟨fun | .pair h₀ h₁ => .pair (ih₀.mp h₀) (ih₁.mp h₁),
           fun | .pair h₀ h₁ => .pair (ih₀.mpr h₀) (ih₁.mpr h₁)⟩
  | left _ τ ih =>
    exact ⟨fun | .left _ hv => .left τ (ih.mp hv), fun | .left _ hv => .left τ (ih.mpr hv)⟩
  | right _ τ ih =>
    exact ⟨fun | .right _ hv => .right τ (ih.mp hv), fun | .right _ hv => .right τ (ih.mpr hv)⟩
  | borrowMut ℓ _ ih =>
    exact ⟨fun | .borrowMut _ hv => .borrowMut ℓ (ih.mp hv),
           fun | .borrowMut _ hv => .borrowMut ℓ (ih.mpr hv)⟩
  | loanShr ℓ _ ih =>
    exact ⟨fun h => .loanShr ℓ (ih.mp h), fun | .loanShr _ hv => ih.mpr hv⟩

private theorem holeToExprHLLC_eq_none_of_absId? {h : Hole} {a : AbsId}
    (heq : h.root.absId? = some a) : holeToExprHLLC h = none := by
  induction h with
  | id _ => simp [Hole.root, HoleRoot.absId?] at heq
  | abs _ _ => rfl
  | step h₀ δ ih =>
    have ih₀ := ih (by simpa [Hole.root] using heq)
    cases δ <;> simp [holeToExprHLLC, ih₀]

private theorem evalHoleOrVal_stripAbs_borrowMut_in_abs {a : AbsId} {Ω : State} {ρ : HLLCEnv}
    {h : Hole} {ℓ₀ : Loan} {v : Val} {hv? : Option HLLC.Val}
    (hΩ : Ω.WF) (hu : Ω.UniqueLoanShr) (hextra : Ω.StripAbsExtra a)
    (heq : h.root.absId? = some a)
    (hlook : Ω.lookup h = some (.borrowMut ℓ₀ v))
    (heval : EvalHoleOrVal Ω ρ h v hv?) :
    EvalHoleOrVal (Ω.stripAbs a) ρ (h.stripLoansShr a) v.stripLoansShr hv? := by
  have hevd : EvalValDefault Ω ρ v hv? := by
    cases heval with
    | noneHole _ hev => exact hev
    | someHole hs hevp =>
      unfold holeToExprStateHLLC at hs
      rw [hlook] at hs
      cases v with
      | sym σ₀ τ₀ => cases hevp; exact .sym σ₀ τ₀
      | _ =>
        simp only [Option.map_some, Val.stripLoans, holeToExprHLLC_eq_none_of_absId? heq] at hs
        cases hs
  have hevd_st : EvalValDefault (Ω.stripAbs a) ρ v.stripLoansShr hv? :=
    (EvalValDefault.stripLoansShr_iff.mpr hevd).stripAbs_of_extra hΩ hu hextra (fun ℓ hc =>
      containsBorrowShrRes_of_lookup hlook
        (by simpa [Val.containsBorrowShrRes, Val.stripLoansShr_containsBorrowShrRes] using hc))
  have hlook_st : (Ω.stripAbs a).lookup (h.stripLoansShr a) = some (.borrowMut ℓ₀ v.stripLoansShr) := by
    simpa [Val.stripLoansShr] using State.lookup_stripAbs_eq heq hlook
  have heq_st : (h.stripLoansShr a).root.absId? = some a := by
    rw [Hole.root_stripLoansShr]; exact heq
  cases hs_st : holeToExprStateHLLC (Ω.stripAbs a) (h.stripLoansShr a) with
  | none => exact .noneHole hs_st hevd_st
  | some e_st =>
    have hsym : ∃ σ₁ τ₁, v.stripLoansShr = .sym σ₁ τ₁ := by
      unfold holeToExprStateHLLC at hs_st
      rw [hlook_st] at hs_st
      cases hvs : v.stripLoansShr with
      | sym σ₁ τ₁ => exact ⟨σ₁, τ₁, rfl⟩
      | _ =>
        rw [hvs] at hs_st
        simp only [Option.map_some, Val.stripLoans, holeToExprHLLC_eq_none_of_absId? heq_st] at hs_st
        cases hs_st
    obtain ⟨σ₁, τ₁, hvs⟩ := hsym
    rw [hvs] at hevd_st ⊢
    cases hevd_st
    exact .someHole hs_st (.sym σ₁ τ₁ _)

theorem endAbsWithLoans_comm_reborrowMutBorrow_in_abs {S_l S'_r : EnvState} {Ω₁ : State}
    {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed} {hv? : Option HLLC.Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ)
    (huniq : h.UniqueAbsIn S_l.Ω)
    (heq : h.root.absId? = some a)
    (hstep : IsEndAbsWithLoans a
      (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (S_l.ρ.setOpt (anonVar u) hv?)) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hextra_l : S_l.Ω.StripAbsExtra a :=
    stripAbs_extra_update_in_abs (ext := []) hlook hupd huniq heq (fun A hA => by
      obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
      refine ⟨hn, fun ℓ hℓ => ?_⟩
      have hf' := hf ℓ hℓ
      dsimp only [EnvState.stepTo] at hf'
      rw [State.stripAbs_set] at hf'
      obtain ⟨hf₁, hbm⟩ := State.FreshLoan.of_set_none_local (Ω := Ω₁.stripAbs a) hfreshAnon hf'
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hbm
      refine ⟨hf₁, fun hc => ?_⟩
      simp only [Val.stripLoansShr, Val.containsLoan, Bool.or_eq_false_iff] at hc ⊢
      exact ⟨hbm.1, hc.2⟩) (by simp [Val.allLoansShr])
  have hlook_st := State.lookup_stripAbs_eq heq hlook
  simp only [Val.stripLoansShr] at hlook_st
  have hupd_st := State.update_stripAbs_eq heq hupd
  simp only [Val.stripLoansShr] at hupd_st
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
    hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_set] at hA_st hrel_st happly_st huniq_st
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_reborrowMutBorrow_in_abs
    (hS_l.stripAbs_of_extra hextra_l) hlook_st (hfreshLoan.stripAbs _) hupd_st hfreshAnon
    (evalHoleOrVal_stripAbs_borrowMut_in_abs hS_l.wf_Ω hS_l.uniqueLoanShr hextra_l heq hlook heval)
    (by rw [Val.stripLoansShr_sizeof]; exact hsize) (by simpa [stateValTy_eq] using hty)
    (by rw [Hole.root_stripLoansShr]; exact heq) hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

/-! ## Step 8b (cont.): `substLoan` -/

theorem Val.stripLoansShr_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).stripLoansShr = v.stripLoansShr.substLoan ℓ_new ℓ_old := by
  induction v <;> simp_all [Val.substLoan, Val.stripLoansShr]

private theorem flatMap_allLoansShr_substLoan (ℓ_new ℓ_old : Loan) (vs : List Val) :
    (vs.map (Val.substLoan ℓ_new ℓ_old)).flatMap Val.allLoansShr =
      (vs.flatMap Val.allLoansShr).map (fun l => if l == ℓ_old then ℓ_new else l) := by
  induction vs <;> simp_all [Val.allLoansShr_substLoan]

theorem State.stripAbs_substLoan (Ω : State) (a : AbsId) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).stripAbs a = (Ω.stripAbs a).substLoan ℓ_new ℓ_old := by
  refine State.ext (fun _ => rfl) ?_
  simp only [State.stripAbs, State.substLoan, List.map_map]
  refine List.map_congr_left (fun B _ => ?_)
  simp only [Function.comp_apply, RegionAbs.stripAt, RegionAbs.substLoan]
  by_cases h : B.absId == a <;> simp [h, Val.stripLoansShr_substLoan, Function.comp_def]

private theorem RegionAbs.stripAt_any {g : Val → Bool} (hg : ∀ v, g v.stripLoansShr = g v)
    (a : AbsId) (B : RegionAbs) : (B.stripAt a).vals.any g = B.vals.any g := by
  unfold RegionAbs.stripAt
  split
  · simp [List.any_map, Function.comp_def, hg]
  · rfl

private theorem Val.stripLoansShr_countBorrowMut (v : Val) (ℓ : Loan) :
    v.stripLoansShr.countBorrowMut ℓ = v.countBorrowMut ℓ := by
  induction v <;> simp_all [Val.stripLoansShr, Val.countBorrowMut]

theorem State.containsLoanMut_stripAbs (Ω : State) (a : AbsId) (ℓ : Loan) :
    (Ω.stripAbs a).containsLoanMut ℓ ↔ Ω.containsLoanMut ℓ := by
  have hg := RegionAbs.stripAt_any (g := fun v => v.containsLoanMut ℓ)
    (fun v => Val.stripLoansShr_containsLoanMut v ℓ) a
  constructor
  · rintro (h | ⟨B, hB, hc⟩)
    · exact Or.inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact Or.inr ⟨B₀, hB₀, by simpa [RegionAbs.containsLoanMut, hg] using hc⟩
  · rintro (h | ⟨B, hB, hc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨B.stripAt a, List.mem_map_of_mem hB,
        by simpa [RegionAbs.containsLoanMut, hg] using hc⟩

theorem State.containsBorrowMut_stripAbs (Ω : State) (a : AbsId) (ℓ : Loan) :
    (Ω.stripAbs a).containsBorrowMut ℓ ↔ Ω.containsBorrowMut ℓ := by
  have hg := RegionAbs.stripAt_any (g := fun v => v.containsBorrowMut ℓ)
    (fun v => Val.stripLoansShr_containsBorrowMut v ℓ) a
  constructor
  · rintro (h | ⟨B, hB, hc⟩)
    · exact Or.inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact Or.inr ⟨B₀, hB₀, by simpa [RegionAbs.containsBorrowMut, hg] using hc⟩
  · rintro (h | ⟨B, hB, hc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨B.stripAt a, List.mem_map_of_mem hB,
        by simpa [RegionAbs.containsBorrowMut, hg] using hc⟩

theorem State.absCountBorrowMut_stripAbs (Ω : State) (a : AbsId) (ℓ : Loan) :
    (Ω.stripAbs a).absCountBorrowMut ℓ = Ω.absCountBorrowMut ℓ := by
  simp only [State.absCountBorrowMut, State.stripAbs, List.map_map]
  congr 1
  refine List.map_congr_left (fun B _ => ?_)
  simp only [Function.comp_apply, RegionAbs.countBorrowMut, RegionAbs.stripAt]
  split
  · simp [List.map_map, Function.comp_def, Val.stripLoansShr_countBorrowMut]
  · rfl

theorem State.atMostOneBorrowMut_stripAbs (Ω : State) (a : AbsId) (ℓ : Loan) :
    (Ω.stripAbs a).AtMostOneBorrowMut ℓ ↔ Ω.AtMostOneBorrowMut ℓ := by
  simp only [State.AtMostOneBorrowMut, State.stripAbs_apply, State.absCountBorrowMut_stripAbs]

theorem State.containsLoanShr_of_stripAbs {Ω : State} {a : AbsId} {ℓ : Loan}
    (h : (Ω.stripAbs a).containsLoanShr ℓ) : Ω.containsLoanShr ℓ := by
  rcases h with h | ⟨B, hB, hc⟩
  · exact Or.inl h
  · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    refine Or.inr ⟨B₀, hB₀, ?_⟩
    simp only [RegionAbs.stripAt] at hc
    split at hc
    · obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      obtain ⟨w₀, _, rfl⟩ := List.mem_map.mp hw
      rw [Val.stripLoansShr_containsLoanShr] at hwc; cases hwc
    · exact hc

theorem State.containsLoanShr_stripAbs_of_not_mem {Ω : State} {a : AbsId} {A : RegionAbs}
    {ℓ : Loan} (huniq : Ω.UniqueAbsAt a) (hA : Ω.findAbs? a = some A)
    (hnot : ℓ ∉ A.vals.flatMap Val.allLoansShr)
    (h : Ω.containsLoanShr ℓ) : (Ω.stripAbs a).containsLoanShr ℓ := by
  rcases h with h | ⟨B, hB, hc⟩
  · exact Or.inl h
  · by_cases hBa : B.absId = a
    · have hEq := eq_of_findAbs?_local huniq hA B hB hBa
      subst hEq
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      exact absurd (List.mem_flatMap.mpr ⟨w, hw, Val.mem_allLoansShr_iff.mpr hwc⟩) hnot
    · refine Or.inr ⟨B, List.mem_map.mpr ⟨B, hB, ?_⟩, hc⟩
      simp [RegionAbs.stripAt, beq_false_of_ne hBa]

theorem State.validSubstLoan_stripAbs {Ω : State} {a : AbsId} {A : RegionAbs} {ℓ : Loan}
    (huniq : Ω.UniqueAbsAt a) (hA : Ω.findAbs? a = some A)
    (hnot : ℓ ∉ A.vals.flatMap Val.allLoansShr)
    (hvalid : Ω.ValidSubstLoan ℓ) : (Ω.stripAbs a).ValidSubstLoan ℓ := by
  rcases hvalid with ⟨hm, hamo, hns, hnb⟩ | ⟨hs, hnm, hnbm⟩
  · exact Or.inl ⟨(State.containsLoanMut_stripAbs Ω a ℓ).mpr hm,
      (State.atMostOneBorrowMut_stripAbs Ω a ℓ).mpr hamo,
      fun h => hns (State.containsLoanShr_of_stripAbs h),
      fun h => hnb ((State.containsBorrowShrRes_stripAbs Ω a ℓ).mp h)⟩
  · exact Or.inr ⟨State.containsLoanShr_stripAbs_of_not_mem huniq hA hnot hs,
      fun h => hnm ((State.containsLoanMut_stripAbs Ω a ℓ).mp h),
      fun h => hnbm ((State.containsBorrowMut_stripAbs Ω a ℓ).mp h)⟩

theorem endAbsWithLoans_comm_substLoan {S_l S'_r : EnvState} {ℓ_new ℓ_old : Loan} {a : AbsId}
    (hS_l : S_l.WF)
    (hfresh : S_l.FreshLoan ℓ_new)
    (hvalid : S_l.Ω.ValidSubstLoan ℓ_old)
    (hstep : IsEndAbsWithLoans a (S_l.substLoan ℓ_new ℓ_old) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  obtain ⟨A_l, hA_l, huniq_l⟩ : ∃ A_l, S_l.Ω.findAbs? a = some A_l ∧ S_l.Ω.UniqueAbsAt a := by
    cases hstep.to_canEndAbsWithLoans with
    | @mk _ A_r _ _ _ hA_r huniq_r _ _ _ _ =>
      dsimp only [EnvState.findAbs?, EnvState.substLoan, EnvState.stepTo] at hA_r
      rw [State.findAbs?_substLoan] at hA_r
      cases hAl : S_l.Ω.findAbs? a with
      | none => simp [hAl] at hA_r
      | some A_l => exact ⟨A_l, rfl, (State.uniqueAbsAt_substLoan ℓ_new ℓ_old a).mp huniq_r⟩
  have hA_r : (S_l.Ω.substLoan ℓ_new ℓ_old).findAbs? a = some (A_l.substLoan ℓ_new ℓ_old) := by
    rw [State.findAbs?_substLoan, hA_l]; rfl
  obtain ⟨hnodup_r, hfresh_r⟩ := hstep.stripFresh _ hA_r
  dsimp only [EnvState.substLoan, EnvState.stepTo] at hfresh_r
  have hfm : (A_l.substLoan ℓ_new ℓ_old).vals.flatMap Val.allLoansShr =
      (A_l.vals.flatMap Val.allLoansShr).map (fun l => if l == ℓ_old then ℓ_new else l) :=
    flatMap_allLoansShr_substLoan ℓ_new ℓ_old A_l.vals
  rw [hfm] at hnodup_r hfresh_r
  have hA_mem : A_l ∈ S_l.Ω.abs := List.mem_of_find?_eq_some hA_l
  have hnew_not : ℓ_new ∉ A_l.vals.flatMap Val.allLoansShr := by
    intro hmem
    obtain ⟨w, hw, hwl⟩ := List.mem_flatMap.mp hmem
    have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hwl)
    rw [hfresh.containsLoan_false_of_mem_abs hA_mem hw] at hc; cases hc
  have hfresh_l : ∀ ℓ ∈ A_l.vals.flatMap Val.allLoansShr, (S_l.Ω.stripAbs a).FreshLoan ℓ := by
    intro ℓ hℓ
    have hf := hfresh_r _ (List.mem_map_of_mem hℓ)
    rw [State.stripAbs_substLoan] at hf
    by_cases hℓo : ℓ = ℓ_old
    · subst hℓo
      simp only [beq_self_eq_true, ↓reduceIte] at hf
      exact State.FreshLoan.of_substLoan_new hf
    · have hne_new : ℓ ≠ ℓ_new := fun e => hnew_not (e ▸ hℓ)
      simp only [beq_false_of_ne hℓo, Bool.false_eq_true, ↓reduceIte] at hf
      exact State.FreshLoan.of_substLoan_other hne_new hℓo hf
  have hextra : S_l.Ω.StripAbsExtra a := fun A hA => by
    rw [hA_l] at hA; injection hA with hEq; subst hEq
    exact ⟨FromMathlib.List.Nodup.of_map _ hnodup_r,
      fun ℓ hℓ => (State.freshLoan_stripAbs_iff huniq_l hA_l).mp (hfresh_l ℓ hℓ)⟩
  by_cases hmem_old : ℓ_old ∈ A_l.vals.flatMap Val.allLoansShr
  · have hself : (S_l.Ω.stripAbs a).substLoan ℓ_new ℓ_old = S_l.Ω.stripAbs a :=
      State.substLoan_eq_self_of_freshLoan (hfresh_l ℓ_old hmem_old)
    have hs := hstep.to_canEndAbsWithLoans.to_isEndAbstractionAt_stripAbs
    have hst_env : (S_l.substLoan ℓ_new ℓ_old).stripAbs a = S_l.stripAbs a := by
      simp [EnvState.substLoan, EnvState.stripAbs, EnvState.stepTo, State.stripAbs_substLoan, hself]
    rw [hst_env] at hs
    exact ⟨S'_r, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs hextra), .refl S'_r⟩
  · have hvalid' := State.validSubstLoan_stripAbs huniq_l hA_l hmem_old hvalid
    obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
      hstep.stripAbs_step
    have hst_env : (S_l.substLoan ℓ_new ℓ_old).stripAbs a = (S_l.stripAbs a).substLoan ℓ_new ℓ_old := by
      simp [EnvState.substLoan, EnvState.stripAbs, EnvState.stepTo, State.stripAbs_substLoan]
    rw [hst_env] at hA_st hrel_st happly_st huniq_st
    obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_substLoan (hS_l.stripAbs_of_extra hextra)
      (hfresh.stripAbs a) hvalid' hA_st hrel_st happly_st huniq_st
    rw [hId_st] at hs_l
    exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra), hrel'⟩

/-! ## Step C: `RewriteBorrowShr` Across `stripAbs` and `splitSharedLoan` -/

private theorem IsEndAbstractionAt.uniqueAbsAt {a : AbsId} {S S' : EnvState}
    (h : IsEndAbstractionAt a S S') : S.UniqueAbsAt a := by
  cases h with
  | step _ _ _ huniq hId => exact hId ▸ huniq

private theorem hnoOuter_stripAbs_ne {Ω : State} {a : AbsId} {h : Hole} {ℓ : Loan} {v : Val}
    (hlook : Ω.lookup h = some v) (hne : h.root.absId? ≠ some a)
    (hnoOuter : ∀ Ω_c, Ω.update h (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ ∧ ¬ Ω_c.containsLoanMut ℓ ∧ ¬ Ω_c.containsBorrowMut ℓ) :
    ∀ Ω_c, (Ω.stripAbs a).update h (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ ∧ ¬ Ω_c.containsLoanMut ℓ ∧ ¬ Ω_c.containsBorrowMut ℓ := by
  intro Ω_c hc
  obtain ⟨Ω_c0, hc0, -⟩ := State.update_lookup_self hlook (.lit .unit)
  rw [State.update_stripAbs_ne hne hc0] at hc
  injection hc with hEq; subst hEq
  obtain ⟨h₁, h₂, h₃⟩ := hnoOuter _ hc0
  exact ⟨fun hc => h₁ (State.containsLoanShr_of_stripAbs hc),
    fun hc => h₂ ((State.containsLoanMut_stripAbs _ _ _).mp hc),
    fun hc => h₃ ((State.containsBorrowMut_stripAbs _ _ _).mp hc)⟩

theorem RewriteBorrowShr.stripAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (a : AbsId) :
    RewriteBorrowShr ℓ₀ ℓ₁ (Ω₁.stripAbs a) (Ω₂.stripAbs a) := by
  induction hrew with
  | refl => exact .refl _
  | @step Ωm Ω₂' h _ _ hlook hupd huniq ih =>
    by_cases heq : h.root.absId? = some a
    · exact .step ih (by simpa [Val.stripLoansShr] using State.lookup_stripAbs_eq heq hlook)
        (by simpa [Val.stripLoansShr] using State.update_stripAbs_eq heq hupd)
        ((Hole.uniqueAbsIn_stripAbs _ a h).mpr huniq)
    · exact .step ih (by rw [State.lookup_stripAbs_ne _ heq, hlook]) (State.update_stripAbs_ne heq hupd)
        (huniq.stripAbs_ne heq)

theorem RewriteBorrowShr.freshLoan_stripAbs_back {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {ℓ : Loan} (hne : ℓ ≠ ℓ₀)
    (hf : (Ω₂.stripAbs a).FreshLoan ℓ) : (Ω₁.stripAbs a).FreshLoan ℓ := by
  induction hrew with
  | refl => exact hf
  | step _ hlook hupd huniq ih =>
    exact ih (State.FreshLoan.stripAbs_of_update hlook hupd huniq
      (fun _ => by simp [Val.stripLoansShr, Val.containsLoan, hne])
      (fun _ => by simp [Val.containsLoan, hne]) hf)

theorem RewriteBorrowShr.containsLoanShr_of {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {ℓ : Loan} (h : Ω₁.containsLoanShr ℓ) :
    Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact h
  | step _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact Classical.byContradiction fun hn => (hiff.mp hn) ih

theorem RewriteBorrowShr.findAbs?_perm {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (a : AbsId) {A₁ : RegionAbs}
    (hA₁ : Ω₁.findAbs? a = some A₁) :
    ∃ A₂, Ω₂.findAbs? a = some A₂ ∧
      (A₁.vals.flatMap Val.allLoansShr).Perm (A₂.vals.flatMap Val.allLoansShr) := by
  induction hrew with
  | refl => exact ⟨A₁, hA₁, .refl _⟩
  | @step Ωm Ω₂' h _ _ hlook hupd huniq ih =>
    obtain ⟨Am, hAm, hpm⟩ := ih
    by_cases heq : h.root.absId? = some a
    · obtain ⟨A', hA', hp'⟩ := State.findAbs?_update_in_abs_perm heq hlook hupd hAm
      exact ⟨A', hA', hpm.trans (by simpa [Val.allLoansShr] using hp')⟩
    · exact ⟨Am, (State.findAbs?_of_update_ne_root_absId heq hupd).trans hAm, hpm⟩

theorem RewriteBorrowShrList.stripAbs {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (a : AbsId) :
    RewriteBorrowShrList splits (Ω₁.stripAbs a) (Ω₂.stripAbs a) := by
  induction hrew with
  | nil => exact .nil _
  | cons hstep _ ih => exact .cons (hstep.stripAbs a) ih

theorem RewriteBorrowShrList.freshLoan_stripAbs_back {splits : List (Loan × Loan)}
    {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {ℓ : Loan} (hne : ∀ p ∈ splits, ℓ ≠ p.1)
    (hf : (Ω₂.stripAbs a).FreshLoan ℓ) : (Ω₁.stripAbs a).FreshLoan ℓ := by
  induction hrew with
  | nil => exact hf
  | @cons ℓ₀ ℓ₁ _ _ _ _ hstep _ ih =>
    exact hstep.freshLoan_stripAbs_back (hne (ℓ₀, ℓ₁) (.head _))
      (ih (fun p hp => hne p (.tail _ hp)) hf)

theorem RewriteBorrowShrList.containsLoanShr_of {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {ℓ : Loan} (h : Ω₁.containsLoanShr ℓ) :
    Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | nil => exact h
  | cons hstep _ ih => exact ih (hstep.containsLoanShr_of h)

theorem RewriteBorrowShrList.findAbs?_perm {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (a : AbsId) {A₁ : RegionAbs}
    (hA₁ : Ω₁.findAbs? a = some A₁) :
    ∃ A₂, Ω₂.findAbs? a = some A₂ ∧
      (A₁.vals.flatMap Val.allLoansShr).Perm (A₂.vals.flatMap Val.allLoansShr) := by
  induction hrew generalizing A₁ with
  | nil => exact ⟨A₁, hA₁, .refl _⟩
  | cons hstep _ ih =>
    obtain ⟨Am, hAm, hpm⟩ := hstep.findAbs?_perm a hA₁
    obtain ⟨A₂, hA₂, hp₂⟩ := ih hAm
    exact ⟨A₂, hA₂, hpm.trans hp₂⟩

/-! ## Step C (cont.): `reborrowSharedBorrow` / `reborrowSharedLoan` with `a ≠ absId` -/

private theorem exists_findAbs?_of_lookup {Ω : State} {h : Hole} {a : AbsId} {w : Val}
    (heq : h.root.absId? = some a) (hlook : Ω.lookup h = some w) :
    ∃ A, Ω.findAbs? a = some A := by
  cases hf : Ω.findAbs? a with
  | some A => exact ⟨A, rfl⟩
  | none =>
    exfalso
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    cases hr : h.root with
    | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
    | abs absId idx =>
      rw [hr] at heq h_eq; simp only [HoleRoot.absId?, Option.some.injEq] at heq
      rw [heq, Hole.ofRoot] at h_eq; rw [h_eq] at hlook
      rw [State.lookup_append_none (by simp [State.lookup, hf])] at hlook; cases hlook

private theorem State.FreshLoan.of_pushAbs {Ω : State} {B : RegionAbs} {ℓ : Loan}
    (hf : (Ω.pushAbs B).FreshLoan ℓ) :
    Ω.FreshLoan ℓ ∧ ∀ w ∈ B.vals, w.containsLoan ℓ = Bool.false := by
  refine ⟨fun hc => hf ?_, fun w hw => ?_⟩
  · rcases hc with h | ⟨C, hC, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨C, List.mem_append_left _ hC, hc⟩
  · cases hc : w.containsLoan ℓ with
    | false => rfl
    | true =>
      exact absurd (Or.inr ⟨B, List.mem_append_right _ (List.mem_singleton_self B),
        List.any_eq_true.mpr ⟨w, hw, hc⟩⟩) hf

private theorem SharedReborrowVal.containsLoan_split {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} {ℓ : Loan}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (hc : v.containsLoan ℓ = Bool.true) :
    v_k.containsLoan ℓ = Bool.true ∨ v_f.containsLoan ℓ = Bool.true := by
  induction hpart with
  | lit _ | borrowShr _ => exact Or.inl hc
  | sym _ _ _ _ => exact Or.inl hc
  | left _ _ ih | right _ _ ih => exact ih hc
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
    rcases hc with h | h
    · rcases ih₀ h with h' | h' <;> simp [h']
    · rcases ih₁ h with h' | h' <;> simp [h']
  | loanShr_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · rcases ih h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
  | loanShr_fresh _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
    rcases hc with h | h
    · exact Or.inr (Or.inl h)
    · rcases ih h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
  | loanShr_split_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · rcases ih h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')
  | loanShr_split_fresh _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
    rcases hc with h | h
    · exact Or.inr (Or.inl h)
    · rcases ih h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')

private theorem SharedReborrowVal.split_fst_containsLoanShr {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (hpart : SharedReborrowVal Ω v v_k v_f splits)
    {p : Loan × Loan} (hp : p ∈ splits) :
    v_k.containsLoanShr p.1 = Bool.true ∨ v_f.containsLoanShr p.1 = Bool.true := by
  induction hpart with
  | lit _ | borrowShr _ | sym _ _ _ _ => nomatch hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsLoanShr, Bool.or_eq_true]
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · rcases ih₀ hp₀ with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases ih₁ hp₁ with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | loanShr_keep _ ih =>
    rcases ih hp with h | h
    · exact Or.inl (by simp [Val.containsLoanShr, h])
    · exact Or.inr h
  | loanShr_fresh _ ih =>
    rcases ih hp with h | h
    · exact Or.inl h
    · exact Or.inr (by simp [Val.containsLoanShr, h])
  | loanShr_split_keep _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inl (by simp [Val.containsLoanShr])
    · rcases ih hp' with h | h
      · exact Or.inl (by simp [Val.containsLoanShr, h])
      · exact Or.inr (by simp [Val.containsLoanShr, h])
  | loanShr_split_fresh _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inr (by simp [Val.containsLoanShr])
    · rcases ih hp' with h | h
      · exact Or.inl (by simp [Val.containsLoanShr, h])
      · exact Or.inr (by simp [Val.containsLoanShr, h])

theorem endAbsWithLoans_comm_reborrowSharedBorrow_ne {S_l S'_r : EnvState} {Ω₁ Ω₂ Ω_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hloan : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hne : a ≠ absId)
    (hstep : IsEndAbsWithLoans a
      (S_l.stepTo (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
      S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hextract : ∀ ℓ,
      ((Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).stripAbs a).FreshLoan ℓ →
      (Ω_r.stripAbs a).FreshLoan ℓ ∧ ℓ ≠ ℓ₀ ∧ v_fresh.containsLoan ℓ = Bool.false := by
    intro ℓ hf
    rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne)] at hf
    obtain ⟨hf1, hB⟩ := hf.of_pushAbs
    have h0 := hB _ (.head _)
    have h1 := hB _ (.tail _ (.head _))
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h0 h1
    refine ⟨hf1, fun e => ?_, h1.2⟩
    subst e; simp at h0
  have hfind_push : ∀ A, Ω_r.findAbs? a = some A →
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }).findAbs? a = some A := by
    intro A hA; rw [State.findAbs?_pushAbs_ne Ω_r hne]; exact hA
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
  have hne_root : h_loan.root.absId? ≠ some a := by
    intro heq
    obtain ⟨A₁, hA₁⟩ := exists_findAbs?_of_lookup heq hlook₁
    have hmem := mem_flatMap_allLoansShr_of_lookup hA₁ heq hlook₁
    obtain ⟨A₂, hA₂, hperm₁⟩ := hrew.findAbs?_perm a hA₁
    obtain ⟨A_r, hA_r, hperm₂⟩ := hrewSplits.findAbs?_perm a hA₂
    have hf := (hstep.stripFresh A_r (hfind_push A_r hA_r)).2 ℓ₀ (hperm₂.subset (hperm₁.subset hmem))
    exact (hextract ℓ₀ hf).2.1 rfl
  have hfind_eq : Ω₁.findAbs? a = S_l.Ω.findAbs? a := State.findAbs?_of_update_ne_root_absId hne_root hupd
  have hlook₁_st : (Ω₁.stripAbs a).lookup h_loan = some (.loanShr ℓ₀ v_keep) := by
    rw [State.lookup_stripAbs_ne Ω₁ hne_root, hlook₁]
  have hextra_l : S_l.Ω.StripAbsExtra a := fun A hA => by
    obtain ⟨A_m, hA_m, hperm₁⟩ := hrew.findAbs?_perm _ (hfind_eq.trans hA)
    obtain ⟨A₂, hA₂, hperm₂⟩ := hrewSplits.findAbs?_perm _ hA_m
    have hperm := hperm₁.trans hperm₂
    obtain ⟨hn, hf⟩ := hstep.stripFresh A₂ (hfind_push A₂ hA₂)
    refine ⟨hperm.nodup_iff.mpr hn, fun ℓ hℓ => ?_⟩
    obtain ⟨hfr, hne0, hvf⟩ := hextract ℓ (hf ℓ (hperm.subset hℓ))
    have hne_splits : ∀ p ∈ splits, ℓ ≠ p.1 := fun p hp heq => by
      subst heq
      rcases hpart.split_fst_containsLoanShr hp with hvk_c | hvf_c
      · exact hfr (State.containsLoan_of_containsLoanShr
          ((hrewSplits.stripAbs _).containsLoanShr_of ((hrew.stripAbs _).containsLoanShr_of
            (State.containsLoanShr_of_lookup_val hlook₁_st (by simp [Val.containsLoanShr, hvk_c])))))
      · have hc_f := Val.containsLoan_of_containsLoanShr hvf_c; rw [hvf] at hc_f; cases hc_f
    have hf₁ := hrew.freshLoan_stripAbs_back hne0 (hrewSplits.freshLoan_stripAbs_back hne_splits hfr)
    have hvk := hf₁.containsLoan_false_of_lookup hlook₁_st
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hvk
    have hv : v.containsLoan ℓ = Bool.false := by
      cases hc : v.containsLoan ℓ with
      | false => rfl
      | true => rcases hpart.containsLoan_split hc with h | h; (rw [hvk.2] at h; cases h); (rw [hvf] at h; cases h)
    have hf_l := State.FreshLoan.stripAbs_of_update hloan hupd huniq (fun h => absurd h hne_root)
      (fun _ => by simp only [Val.containsLoan, Bool.or_eq_false_iff]; exact ⟨hvk.1, hv⟩) hf₁
    exact (State.freshLoan_stripAbs_iff (hS_l.wf_Ω.allUniqueAbs.uniqueAbsAt a) hA).mp hf_l
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
    hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne)] at hA_st hrel_st happly_st huniq_st
  have hloan_st : (S_l.stripAbs A_st.absId).lookup h_loan = some (.loanShr ℓ₀ v) := by
    change (S_l.Ω.stripAbs A_st.absId).lookup h_loan = _
    rw [State.lookup_stripAbs_ne S_l.Ω hne_root]; exact hloan
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_reborrowSharedBorrow
    (hS_l.stripAbs_of_extra hextra_l) hloan_st
    (hpart.mono_freshSym (fun σ hσ => (State.freshSym_stripAbs _ _ σ).mpr hσ))
    (hfreshLoan.stripAbs _) ((State.freshAbsId_stripAbs _ _ _).mpr hfreshAbs)
    (State.update_stripAbs_ne hne_root hupd) (hrew.stripAbs _)
    (heval.stripAbs_ne hS_l.wf_Ω hS_l.uniqueLoanShr hextra_l hne_root
      (fun _ hc => containsBorrowShrRes_of_lookup hloan (by simpa [Val.containsBorrowShrRes] using hc)))
    hnodupInner
    (fun Ω_c hc ℓ' hℓ' => hnoOuter_stripAbs_ne hloan hne_root
      (fun Ω_c' hc' => huniqInner Ω_c' hc' ℓ' hℓ') Ω_c hc)
    (huniq.stripAbs_ne hne_root)
    (fun p hp => (hfreshSplits p hp).stripAbs _) hneSplits hnodupSplits (hrewSplits.stripAbs _)
    hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

theorem RewriteBorrowShrRes.stripAbs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (a : AbsId) :
    RewriteBorrowShrRes ℓ₀ ℓ₁ (Ω₁.stripAbs a) (Ω₂.stripAbs a) := by
  induction hrew with
  | refl => exact .refl _
  | @stepShr Ωm Ω₂' h _ _ hlook hupd huniq ih =>
    by_cases heq : h.root.absId? = some a
    · exact .stepShr ih (by simpa [Val.stripLoansShr] using State.lookup_stripAbs_eq heq hlook)
        (by simpa [Val.stripLoansShr] using State.update_stripAbs_eq heq hupd)
        ((Hole.uniqueAbsIn_stripAbs _ a h).mpr huniq)
    · exact .stepShr ih (by rw [State.lookup_stripAbs_ne _ heq, hlook])
        (State.update_stripAbs_ne heq hupd) (huniq.stripAbs_ne heq)
  | @stepRes Ωm Ω₂' h _ _ hlook hupd huniq ih =>
    by_cases heq : h.root.absId? = some a
    · exact .stepRes ih (by simpa [Val.stripLoansShr] using State.lookup_stripAbs_eq heq hlook)
        (by simpa [Val.stripLoansShr] using State.update_stripAbs_eq heq hupd)
        ((Hole.uniqueAbsIn_stripAbs _ a h).mpr huniq)
    · exact .stepRes ih (by rw [State.lookup_stripAbs_ne _ heq, hlook])
        (State.update_stripAbs_ne heq hupd) (huniq.stripAbs_ne heq)

theorem RewriteBorrowShrRes.freshLoan_stripAbs_back {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State} {a : AbsId}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {ℓ : Loan} (hne : ℓ ≠ ℓ₀)
    (hf : (Ω₂.stripAbs a).FreshLoan ℓ) : (Ω₁.stripAbs a).FreshLoan ℓ := by
  induction hrew with
  | refl => exact hf
  | stepShr _ hlook hupd huniq ih =>
    exact ih (State.FreshLoan.stripAbs_of_update hlook hupd huniq
      (fun _ => by simp [Val.stripLoansShr, Val.containsLoan, hne])
      (fun _ => by simp [Val.containsLoan, hne]) hf)
  | stepRes _ hlook hupd huniq ih =>
    exact ih (State.FreshLoan.stripAbs_of_update hlook hupd huniq
      (fun _ => by simp [Val.stripLoansShr, Val.containsLoan, hne])
      (fun _ => by simp [Val.containsLoan, hne]) hf)

theorem RewriteBorrowShrRes.containsLoanShr_of {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {ℓ : Loan} (h : Ω₁.containsLoanShr ℓ) :
    Ω₂.containsLoanShr ℓ := by
  induction hrew with
  | refl => exact h
  | stepShr _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact Classical.byContradiction fun hn => (hiff.mp hn) ih
  | stepRes _ hlook hupd huniq ih =>
    have hiff := IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq rfl
    rw [isZeroOf_countLoanShr_iff, isZeroOf_countLoanShr_iff] at hiff
    exact Classical.byContradiction fun hn => (hiff.mp hn) ih

theorem RewriteBorrowShrRes.findAbs?_perm {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (a : AbsId) {A₁ : RegionAbs}
    (hA₁ : Ω₁.findAbs? a = some A₁) :
    ∃ A₂, Ω₂.findAbs? a = some A₂ ∧
      (A₁.vals.flatMap Val.allLoansShr).Perm (A₂.vals.flatMap Val.allLoansShr) := by
  induction hrew with
  | refl => exact ⟨A₁, hA₁, .refl _⟩
  | @stepShr Ωm Ω₂' h _ _ hlook hupd huniq ih =>
    obtain ⟨Am, hAm, hpm⟩ := ih
    by_cases heq : h.root.absId? = some a
    · obtain ⟨A', hA', hp'⟩ := State.findAbs?_update_in_abs_perm heq hlook hupd hAm
      exact ⟨A', hA', hpm.trans (by simpa [Val.allLoansShr] using hp')⟩
    · exact ⟨Am, (State.findAbs?_of_update_ne_root_absId heq hupd).trans hAm, hpm⟩
  | @stepRes Ωm Ω₂' h _ _ hlook hupd huniq ih =>
    obtain ⟨Am, hAm, hpm⟩ := ih
    by_cases heq : h.root.absId? = some a
    · obtain ⟨A', hA', hp'⟩ := State.findAbs?_update_in_abs_perm heq hlook hupd hAm
      exact ⟨A', hA', hpm.trans (by simpa [Val.allLoansShr] using hp')⟩
    · exact ⟨Am, (State.findAbs?_of_update_ne_root_absId heq hupd).trans hAm, hpm⟩

theorem endAbsWithLoans_comm_reborrowSharedLoan_ne {S_l S'_r : EnvState} {Ω₁ Ω₂ Ω₃ : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hfreshAbs : S_l.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hne : a ≠ absId)
    (hstep : IsEndAbsWithLoans a
      (S_l.stepTo (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
      S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  have hextract : ∀ ℓ,
      ((Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).stripAbs a).FreshLoan ℓ →
      (Ω₃.stripAbs a).FreshLoan ℓ ∧ ℓ ≠ ℓ₁ ∧ ℓ ≠ ℓ₀ ∧ v_keep.containsLoan ℓ = Bool.false := by
    intro ℓ hf
    rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne)] at hf
    obtain ⟨hf1, hB⟩ := hf.of_pushAbs
    have h0 := hB _ (.head _)
    have h1 := hB _ (.tail _ (.head _))
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at h0 h1
    refine ⟨hf1, fun e => ?_, fun e => ?_, h1.2⟩
    · subst e; simp at h0
    · subst e; simp at h1
  have hfind_push : ∀ A, Ω₃.findAbs? a = some A →
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).findAbs? a = some A := by
    intro A hA; rw [State.findAbs?_pushAbs_ne Ω₃ hne]; exact hA
  have hlook₁ : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
  have hne_root : h_loan.root.absId? ≠ some a := by
    intro heq
    obtain ⟨A₁, hA₁⟩ := exists_findAbs?_of_lookup heq hlook₁
    have hmem := mem_flatMap_allLoansShr_of_lookup hA₁ heq hlook₁
    obtain ⟨A₂, hA₂, hperm₁⟩ := hrew.findAbs?_perm a hA₁
    obtain ⟨A_r, hA_r, hperm₂⟩ := hrewSplits.findAbs?_perm a hA₂
    have hf := (hstep.stripFresh A_r (hfind_push A_r hA_r)).2 ℓ₁ (hperm₂.subset (hperm₁.subset hmem))
    exact (hextract ℓ₁ hf).2.1 rfl
  have hfind_eq : Ω₁.findAbs? a = S_l.Ω.findAbs? a := State.findAbs?_of_update_ne_root_absId hne_root hupd
  have hlook₁_st : (Ω₁.stripAbs a).lookup h_loan = some (.loanShr ℓ₁ v_fresh) := by
    rw [State.lookup_stripAbs_ne Ω₁ hne_root, hlook₁]
  have hextra_l : S_l.Ω.StripAbsExtra a := fun A hA => by
    obtain ⟨A_m, hA_m, hperm₁⟩ := hrew.findAbs?_perm _ (hfind_eq.trans hA)
    obtain ⟨A₃, hA₃, hperm₂⟩ := hrewSplits.findAbs?_perm _ hA_m
    have hperm := hperm₁.trans hperm₂
    obtain ⟨hn, hf⟩ := hstep.stripFresh A₃ (hfind_push A₃ hA₃)
    refine ⟨hperm.nodup_iff.mpr hn, fun ℓ hℓ => ?_⟩
    obtain ⟨hfr, _, hne0, hvk⟩ := hextract ℓ (hf ℓ (hperm.subset hℓ))
    have hne_splits : ∀ p ∈ splits, ℓ ≠ p.1 := fun p hp heq => by
      subst heq
      rcases hpart.split_fst_containsLoanShr hp with hvk_c | hvf_c
      · have hc_k := Val.containsLoan_of_containsLoanShr hvk_c; rw [hvk] at hc_k; cases hc_k
      · exact hfr (State.containsLoan_of_containsLoanShr
          ((hrewSplits.stripAbs _).containsLoanShr_of ((hrew.stripAbs _).containsLoanShr_of
            (State.containsLoanShr_of_lookup_val hlook₁_st (by simp [Val.containsLoanShr, hvf_c])))))
    have hf₁ := hrew.freshLoan_stripAbs_back hne0 (hrewSplits.freshLoan_stripAbs_back hne_splits hfr)
    have hvf := hf₁.containsLoan_false_of_lookup hlook₁_st
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hvf
    have hv : v.containsLoan ℓ = Bool.false := by
      cases hc : v.containsLoan ℓ with
      | false => rfl
      | true => rcases hpart.containsLoan_split hc with h | h; (rw [hvk] at h; cases h); (rw [hvf.2] at h; cases h)
    have hf_l := State.FreshLoan.stripAbs_of_update hlook hupd huniq (fun h => absurd h hne_root)
      (fun _ => by simp only [Val.containsLoan, Bool.or_eq_false_iff]; exact ⟨by simpa using hne0, hv⟩) hf₁
    exact (State.freshLoan_stripAbs_iff (hS_l.wf_Ω.allUniqueAbs.uniqueAbsAt a) hA).mp hf_l
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
    hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne)] at hA_st hrel_st happly_st huniq_st
  have hlook_st : (S_l.stripAbs A_st.absId).lookup h_loan = some (.loanShr ℓ₀ v) := by
    change (S_l.Ω.stripAbs A_st.absId).lookup h_loan = _
    rw [State.lookup_stripAbs_ne S_l.Ω hne_root]; exact hlook
  have hnoMut_st : Ω₁.stripAbs A_st.absId = Ω₂.stripAbs A_st.absId ∨
      (¬ (Ω₂.stripAbs A_st.absId).containsBorrowShrRes ℓ₀ →
        (Ω₂.stripAbs A_st.absId).FreshLoan ℓ₀) := by
    rcases hnoMut with hEq | himp
    · exact Or.inl (hEq ▸ rfl)
    · exact Or.inr fun hnb =>
        (himp (fun hb => hnb ((State.containsBorrowShrRes_stripAbs _ _ _).mpr hb))).stripAbs _
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_reborrowSharedLoan
    (hS_l.stripAbs_of_extra hextra_l) hlook_st
    (hpart.mono_freshSym (fun σ hσ => (State.freshSym_stripAbs _ _ σ).mpr hσ))
    (hfreshLoan.stripAbs _) ((State.freshAbsId_stripAbs _ _ _).mpr hfreshAbs)
    (State.update_stripAbs_ne hne_root hupd)
    (fun hc => hnoLoanShr (State.containsLoanShr_of_stripAbs hc))
    (hrew.stripAbs _)
    (heval.stripAbs_ne hS_l.wf_Ω hS_l.uniqueLoanShr hextra_l hne_root
      (fun _ hc => containsBorrowShrRes_of_lookup hlook (by simpa [Val.containsBorrowShrRes] using hc)))
    hnoMut_st hnodupInner
    (fun Ω_c hc ℓ' hℓ' => hnoOuter_stripAbs_ne hlook hne_root
      (fun Ω_c' hc' => huniqInner Ω_c' hc' ℓ' hℓ') Ω_c hc)
    (huniq.stripAbs_ne hne_root)
    (fun p hp => (hfreshSplits p hp).stripAbs _) hneSplits hnodupSplits (hrewSplits.stripAbs _)
    hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), hrel'⟩

/-! ## Step C (cont.): `mergeAbs` with `a ≠ A_m.absId` -/

private theorem MergeAbs.containsLoan_cases {A₀ A₁ A : RegionAbs} (hmerge : MergeAbs A₀ A₁ A)
    {ℓ : Loan} :
    ∀ w ∈ A₀.vals ++ A₁.vals, w.containsLoan ℓ = Bool.true →
      A.containsLoan ℓ = Bool.true ∨ A₀.containsLoanMut ℓ = Bool.true := by
  induction hmerge with
  | union A₀ A₁ absId =>
    intro w hw hc
    exact Or.inl (List.any_eq_true.mpr ⟨w, hw, hc⟩)
  | @mutCancel A₀ A₁ A ℓ' τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    intro w hw hc
    have hlm : A₀.containsLoanMut ℓ' = Bool.true :=
      List.any_eq_true.mpr ⟨.loanMut ℓ' τ, by rw [hvals₀]; simp, by simp [Val.containsLoanMut]⟩
    have hsub : ({ A₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoanMut ℓ = Bool.true →
        A₀.containsLoanMut ℓ = Bool.true := by
      intro h
      obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp h
      refine List.any_eq_true.mpr ⟨x, ?_, hxc⟩
      rw [hvals₀]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inr hx
    rw [hvals₀, hvals₁] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((h | rfl) | h) | ((h | rfl) | h)
    · rcases ih w (by simp [h]) hc with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hsub h')
    · simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc; exact Or.inr hlm
    · rcases ih w (by simp [h]) hc with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hsub h')
    · rcases ih w (by simp [h]) hc with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hsub h')
    · simp only [Val.containsLoan, Bool.or_false, beq_iff_eq] at hc; subst hc; exact Or.inr hlm
    · rcases ih w (by simp [h]) hc with h' | h'
      · exact Or.inl h'
      · exact Or.inr (hsub h')
  | @sharedCancel A₀ A₁ A ℓ' _ v pre₁ suf₁ hloan hvals₁ _ ih =>
    intro w hw hc
    rw [List.mem_append, hvals₁] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | (h | rfl) | h
    · exact ih w (List.mem_append_left _ h) hc
    · exact ih w (List.mem_append_right _ (by simp [h])) hc
    · simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc
      exact ih _ (List.mem_append_left _ hloan) (by simp [Val.containsLoan])
    · exact ih w (List.mem_append_right _ (by simp [h])) hc

theorem endAbsWithLoans_comm_mergeAbs_ne {S_l S'_r : EnvState} {A₀ A₁ A_m : RegionAbs}
    {ρ_out : HLLCEnv} {a : AbsId}
    (hS_l : S_l.WF)
    (hA₀ : S_l.findAbs? A₀.absId = some A₀)
    (hA₁ : S_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbsEnv A₀ A₁ A_m S_l.ρ ρ_out)
    (huniq₀ : S_l.UniqueAbsAt A₀.absId)
    (huniq₁ : S_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hne_m : a ≠ A_m.absId)
    (hstep : IsEndAbsWithLoans a
      (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m) ρ_out) S'_r) :
    ∃ S'_l, IsEndAbsWithLoans a S_l S'_l ∧ StateRelMEnv 1 S'_l S'_r := by
  cases hmerge with
  | mk hmerge₀ =>
  have hfind_push : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).findAbs? a =
      ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).findAbs? a :=
    State.findAbs?_pushAbs_ne _ hne_m
  obtain ⟨A, hA_r⟩ : ∃ A, (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).findAbs? a = some A := by
    cases hstep.to_canEndAbsWithLoans with
    | @mk _ A _ _ _ hA _ _ _ _ _ => exact ⟨A, hA⟩
  have hA_rem : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).findAbs? a = some A := hfind_push ▸ hA_r
  have hne₁ : a ≠ A₁.absId := fun hEq => by
    rw [hEq, State.findAbs?_removeAbs_self] at hA_rem; cases hA_rem
  have hne₀ : a ≠ A₀.absId := fun hEq => by
    rw [State.findAbs?_removeAbs_ne _ hne₁, hEq, State.findAbs?_removeAbs_self] at hA_rem
    cases hA_rem
  have hA_l : S_l.Ω.findAbs? a = some A := by
    rwa [State.findAbs?_removeAbs_ne _ hne₁, State.findAbs?_removeAbs_ne _ hne₀] at hA_rem
  have hextra_l : S_l.Ω.StripAbsExtra a :=
    State.StripAbsExtra.of_unchanged hstep
      (hfind_push.trans (by rw [State.findAbs?_removeAbs_ne _ hne₁, State.findAbs?_removeAbs_ne _ hne₀]))
      (fun A' hA' ℓ hℓ hf => by
        rw [hA_l] at hA'; injection hA' with hEq; subst hEq
        have hA_rem_mem : A ∈ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).abs :=
          List.mem_of_find?_eq_some hA_rem
        have hnotFresh_rem : ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ := fun hfr => by
          obtain ⟨w, hw, hwl⟩ := List.mem_flatMap.mp hℓ
          have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hwl)
          rw [hfr.containsLoan_false_of_mem_abs hA_rem_mem hw] at hc; cases hc
        have hAm_mem : A_m ∈ ((((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs a).abs := by
          rw [State.removeAbs_pushAbs_ne _ (Ne.symm hne_m)]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hAm_false : A_m.containsLoan ℓ = Bool.false := by
          cases hc : A_m.containsLoan ℓ with
          | false => rfl
          | true => exact absurd (Or.inr ⟨A_m, hAm_mem, hc⟩) hf
        have hlost : ∀ w ∈ A₀.vals ++ A₁.vals, w.containsLoan ℓ = Bool.false := fun w hw => by
          cases hc : w.containsLoan ℓ with
          | false => rfl
          | true =>
            exfalso
            rcases hmerge₀.containsLoan_cases w hw hc with h | h
            · rw [hAm_false] at h; cases h
            · cases hm : A_m.containsLoanMut ℓ with
              | true => have := RegionAbs.containsLoan_of_containsLoanMut hm; rw [hAm_false] at this; cases this
              | false => exact hnotFresh_rem (hnoDupMut ℓ h hm).1
        rintro (h | ⟨B, hB, hc⟩)
        · exact hf (Or.inl h)
        · obtain ⟨hB_mem, hBa⟩ := List.mem_filter.mp hB
          by_cases hB0 : B.absId = A₀.absId
          · have hEq := eq_of_findAbs?_local huniq₀ hA₀ B hB_mem hB0; subst hEq
            obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
            rw [hlost w (List.mem_append_left _ hw)] at hwc; cases hwc
          · by_cases hB1 : B.absId = A₁.absId
            · have hEq := eq_of_findAbs?_local huniq₁ hA₁ B hB_mem hB1; subst hEq
              obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
              rw [hlost w (List.mem_append_right _ hw)] at hwc; cases hwc
            · refine hf (Or.inr ⟨B, ?_, hc⟩)
              show B ∈ ((((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs a).abs
              rw [State.removeAbs_pushAbs_ne _ (Ne.symm hne_m)]
              refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, hBa⟩)
              exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB_mem, bne_iff_ne.mpr hB0⟩,
                bne_iff_ne.mpr hB1⟩)
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
    hstep.stripAbs_step
  subst hId_st
  dsimp only [EnvState.stripAbs, EnvState.stepTo] at hA_st hrel_st happly_st huniq_st
  rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne_m), State.stripAbs_removeAbs_comm,
    State.stripAbs_removeAbs_comm] at hA_st hrel_st happly_st huniq_st
  have hcomm : ((S_l.Ω.stripAbs A_st.absId).removeAbs A₀.absId).removeAbs A₁.absId =
      ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).stripAbs A_st.absId := by
    rw [State.stripAbs_removeAbs_comm, State.stripAbs_removeAbs_comm]
  obtain ⟨S'_l, hs_l, hrel'⟩ := endAbstraction_comm_mergeAbs_ne
    (hS_l.stripAbs_of_extra hextra_l)
    (by change (S_l.Ω.stripAbs A_st.absId).findAbs? A₀.absId = _
        rw [State.findAbs?_stripAbs_ne S_l.Ω (Ne.symm hne₀)]; exact hA₀)
    (by change (S_l.Ω.stripAbs A_st.absId).findAbs? A₁.absId = _
        rw [State.findAbs?_stripAbs_ne S_l.Ω (Ne.symm hne₁)]; exact hA₁)
    hne (.mk hmerge₀)
    ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq₀)
    ((State.uniqueAbsAt_stripAbs S_l.Ω _ _).mpr huniq₁)
    (by change (((S_l.Ω.stripAbs A_st.absId).removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId
        rw [hcomm]; exact (State.freshAbsId_stripAbs _ _ _).mpr hfreshAbs)
    (fun ℓ h₁ h₂ hc => hnoDupShr ℓ h₁ h₂ (State.containsLoanShr_of_stripAbs (hcomm ▸ hc)))
    (fun ℓ h₁ h₂ => by
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ h₁ h₂
      exact ⟨hcomm ▸ hf.stripAbs _, hc⟩)
    hne_m hA_st hrel_st happly_st huniq_st
  exact ⟨S'_l, isEndAbsWithLoans_of_stripAbs hs_l hextra_l, hrel'⟩

/-! ## Step E: Main Induction and `Reorg.endAbstraction_r2l` -/

private theorem State.containsBorrowShrRes_of_lookup_val' {Ω : State} {h : Hole} {v : Val}
    {ℓ : Loan} (hlook : Ω.lookup h = some v) (hcon : v.containsBorrowShrRes ℓ = Bool.true) :
    Ω.containsBorrowShrRes ℓ := by
  induction h generalizing v with
  | id i => exact Or.inl ⟨i, v, hlook, hcon⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      exact Or.inr ⟨A, List.mem_of_find?_eq_some hfind,
        List.any_eq_true.mpr ⟨v, List.mem_of_getElem? hlook, hcon⟩⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ u₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₁ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i u₀ τ₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])
    · split at hlook <;> try contradiction
      rename_i ℓ₀ u₀ hp; cases hlook; exact ih hp (by simp [Val.containsBorrowShrRes, hcon])

private theorem borrowShr_lookup_hasLoan {Ω : State} (hΩ : Ω.WF) (ℓ : Loan)
    (hex : ∃ h τ, Ω.lookup h = some (.borrowShr ℓ τ)) : Ω.containsLoanShr ℓ := by
  obtain ⟨h, τ, hlook⟩ := hex
  exact hΩ.borrowShrResHasLoan ℓ
    (State.containsBorrowShrRes_of_lookup_val' hlook (by simp [Val.containsBorrowShrRes]))

theorem AtMostOneEndAbsSeq.toReorg {S S' : EnvState}
    (h : AtMostOneEndAbsSeq S S') : ReorgEnv .llbcPlus S S' :=
  h.toEndAbsOrLoanSeq.toReorg

private theorem endAbsWithLoans_comm_update_ne_congr {S_l S'_r : EnvState} {Ω_r : State}
    {h : Hole} {u w : Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some u) (hupd : S_l.Ω.update h w = some Ω_r)
    (huniq : h.UniqueAbsIn S_l.Ω) (hne : h.root.absId? ≠ some a)
    (hloan_eq : ∀ ℓ, u.containsLoan ℓ = w.containsLoan ℓ)
    (hstep_rel : ∀ {S : EnvState} {Ω'_min : State},
      S.lookup h = some u → S.Ω.update h w = some Ω'_min → h.UniqueAbsIn S.Ω →
      StateRelMEnv 0 S (S.stepTo Ω'_min S.ρ))
    (hstep : IsEndAbsWithLoans a (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let S_r := S_l.stepTo Ω_r S_l.ρ
  have hS_r : S_r.WF := (hstep_rel hlook hupd huniq).preserves_wf hS_l
  have hfind_eq := State.findAbs?_of_update_ne_root_absId hne hupd
  have hextra_l : S_l.Ω.StripAbsExtra a :=
    State.StripAbsExtra.of_unchanged hstep hfind_eq (fun _ _ ℓ' _ hf => by
      have hlook_r_rem : (Ω_r.removeAbs a).lookup h = some w := by
        rw [State.lookup_removeAbs_ne_root Ω_r hne, State.lookup_of_update hupd]
      exact State.FreshLoan.of_update_removeAbs_ne hlook hupd huniq hne
        (hloan_eq ℓ' ▸ hf.containsLoan_false_of_lookup hlook_r_rem) hf)
  have hlook_st : (S_l.Ω.stripAbs a).lookup h = some u := by
    rw [State.lookup_stripAbs_ne S_l.Ω hne]; exact hlook
  have hupd_st : (S_l.Ω.stripAbs a).update h w = some (Ω_r.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
    hstep.stripAbs_step
  subst hId_st
  have hS_r_st : (S_r.stripAbs A_st.absId).WF := hS_r.stripAbs_of_extra hstep.stripAbs_extra
  have hS_l_st : (S_l.stripAbs A_st.absId).WF := hS_l.stripAbs_of_extra hextra_l
  have hA_l : (S_l.stripAbs A_st.absId).findAbs? A_st.absId = some A_st := by
    change (S_l.Ω.stripAbs A_st.absId).findAbs? A_st.absId = some A_st
    change (Ω_r.stripAbs A_st.absId).findAbs? A_st.absId = some A_st at hA_st
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd_st] at hA_st
  have huniqA_l : (S_l.stripAbs A_st.absId).UniqueAbsAt A_st.absId :=
    State.uniqueAbsAt_of_update_inv hupd_st huniq_st
  let bound := ((S_l.Ω.stripAbs A_st.absId).removeAbs A_st.absId).maxSym
  obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
    ReleaseAbsValsHLLC.exists_min_rel hS_r_st hA_st huniq_st hrel_st happly_st bound
  have hS'_min : ((S_r.stripAbs A_st.absId).stepTo Ω'_min ρ'_min).WF :=
    (IsEndAbstractionAt.step hA_st hmin.to_releaseAbsValsHLLC ha_min huniq_st).toReorg.preserves_wf hS_r_st
  have hlook_rem : ((S_l.Ω.stripAbs A_st.absId).removeAbs A_st.absId).lookup h = some u := by
    rw [State.lookup_removeAbs_ne_root _ hne, hlook_st]
  have hupd_rem : ((S_l.Ω.stripAbs A_st.absId).removeAbs A_st.absId).update h w =
      some ((Ω_r.stripAbs A_st.absId).removeAbs A_st.absId) :=
    State.update_removeAbs_ne_root hne hupd_st
  obtain ⟨Ω'_l, hmin_l, hlook_l', hupd_l'⟩ :=
    hmin.pullback_update_borrow hlook_rem hupd_rem (fun _ hgt _ => State.freshSym_of_maxSym_lt hgt)
  have huniq_l' : h.UniqueAbsIn Ω'_l :=
    (hmin_l.uniqueAbsIn_iff h).mpr ((huniq.stripAbs_ne hne).removeAbs A_st.absId)
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l_st hA_l hmin_l.to_releaseAbsValsHLLC
  have hs_l : IsEndAbstractionAt A_st.absId (S_l.stripAbs A_st.absId) ((S_l.stripAbs A_st.absId).stepTo Ω'_l ρ'_l) :=
    .step hA_l hmin_l.to_releaseAbsValsHLLC ha_l huniqA_l
  have hS'_l : ((S_l.stripAbs A_st.absId).stepTo Ω'_l ρ'_l).WF := hs_l.toReorg.preserves_wf hS_l_st
  have hstep_mid := hstep_rel (S := (S_l.stripAbs A_st.absId).stepTo Ω'_l ρ'_l) hlook_l' hupd_l' huniq_l'
  obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l_st.abs_bound A_st (List.mem_of_find?_eq_some hA_l)
  obtain ⟨hback_eq, hsym_eq⟩ := ha_l.sym_back_eq_of_backVar_eq₂ ha_min ⟨x₀, b₀, hA_ρ, hA_ρ⟩
  have heq_mid : StateRelMEnv 0
      (((S_l.stripAbs A_st.absId).stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l)
      ((S_r.stripAbs A_st.absId).stepTo Ω'_min ρ'_min) :=
    StateRelMEnv.of_wf_sym_abs rfl (hstep_mid.preserves_wf hS'_l) hS'_min
      (fun σ₀ _ => by
        rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
        · exact h₁₂
        · exact h₁.trans h₂.symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [S_r, EnvState.stripAbs, EnvState.stepTo] at hf₀ hf₁
        rw [(hback_eq B.absId).1] at hf₀; rw [(hback_eq B.absId).2] at hf₁
        dsimp [S_r, EnvState.stripAbs, EnvState.stepTo] at hf₀ hf₁
        rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
  exact ⟨_, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l),
    (hstep_mid.trans₀ heq_mid).trans₀ hrel_min⟩

private theorem not_lookup_bot_of_isPlainOrIgnored {v : Val} {vh : ValHole} {τ : Ty}
    (hp : v.isPlainOrIgnored = Bool.true) (hlook : v.lookup vh = some (.bot τ)) : False := by
  have hplain : ∀ {u : Val} {vh : ValHole}, u.isPlainVal = Bool.true →
      u.lookup vh = some (.bot τ) → False := by
    intro u vh hu hl
    induction u generalizing vh with
    | lit _ | sym _ _ =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup] at hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
    | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
      simp [Val.isPlainVal] at hu
    | left v₀ _ ih | right v₀ _ ih =>
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup] at hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl; exact ih hu hl
    | pair v₀ v₁ ih₀ ih₁ =>
      simp only [Val.isPlainVal, Bool.and_eq_true] at hu
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup] at hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
        · exact ih₀ hu.1 hl
        · exact ih₁ hu.2 hl
  cases v with
  | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hlook
    · rw [Val.lookup_prepend] at hlook; cases δ <;> simp [Val.lookup] at hlook
  | _ => exact hplain hp hlook

private theorem releaseAbsValsHLLC_of_set_update_bot {Ω₀ Ω' : State} {vals : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {idx : Nat}
    {w_l w_r : Val} {vh : ValHole} {τ₁ τ₂ : Ty}
    (hget : vals[idx]? = some w_l)
    (hlook : w_l.lookup vh = some (.bot τ₁))
    (hupd : w_l.update vh (.bot τ₂) = some w_r)
    (hrel : ReleaseAbsValsHLLC Ω₀ (vals.set idx w_r) Ω' pairs shrPairs) :
    ReleaseAbsValsHLLC Ω₀ vals Ω' pairs shrPairs := by
  induction vals generalizing Ω₀ idx pairs shrPairs with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ] at hrel
      cases hrel with
      | plain hhd hrest => exact .plain hhd (ih hget hrest)
      | sharedBorrow hfresh hrest => exact .sharedBorrow hfresh (ih hget hrest)
      | mutBorrow hfreshAnon hfreshSym hrest hsize' hty' hv' =>
        exact .mutBorrow hfreshAnon hfreshSym (ih hget hrest) hsize' hty' hv'
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.set_cons_zero] at hrel
      have hlook_wr := Val.lookup_of_update hupd
      cases hrel with
      | plain hw_r_plain hrest =>
        exact .plain (Val.hasNoLoansOrBorrows_of_lookup_update hlook rfl hupd hw_r_plain) hrest
      | sharedBorrow _ _ =>
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr _) hlook_wr
        cases hEq
      | mutBorrow _ _ _ _ _ hv'_r =>
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Val.lookup] at hlook_wr
        · rw [Val.lookup_prepend] at hlook_wr
          cases δ <;> simp [Val.lookup] at hlook_wr
          exact False.elim (not_lookup_bot_of_isPlainOrIgnored hv'_r hlook_wr)

private theorem endAbsWithLoans_comm_botCongr {S_l S'_r : EnvState} {Ω_r : State} {h : Hole}
    {τ₁ τ₂ : Ty} {a : AbsId}
    (hS_l : S_l.WF)
    (hlook : S_l.lookup h = some (.bot τ₁)) (hupd : S_l.Ω.update h (.bot τ₂) = some Ω_r)
    (hty : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn S_l.Ω)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  by_cases heq : h.root.absId? = some a
  · have hextra_l : S_l.Ω.StripAbsExtra a :=
      stripAbs_extra_update_in_abs (ext := []) hlook hupd huniq heq
        (fun A hA => by
          obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
          exact ⟨hn, fun ℓ hℓ => ⟨hf ℓ hℓ, fun _ => rfl⟩⟩)
        (by simp [Val.allLoansShr])
    have hlook_st := State.lookup_stripAbs_eq heq hlook
    have hupd_st := State.update_stripAbs_eq heq hupd
    simp only [Val.stripLoansShr] at hlook_st hupd_st
    obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
      hstep.stripAbs_step
    subst hId_st
    have heq_st : (h.stripLoansShr A_st.absId).root.absId? = some A_st.absId := by
      rw [Hole.root_stripLoansShr]; exact heq
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append (h.stripLoansShr A_st.absId)
    cases hr : (h.stripLoansShr A_st.absId).root with
    | id i => rw [hr] at heq_st; simp [HoleRoot.absId?] at heq_st
    | abs absId₀ idx =>
      rw [hr] at heq_st h_eq
      simp only [HoleRoot.absId?, Option.some.injEq] at heq_st
      rw [heq_st, Hole.ofRoot] at h_eq; rw [h_eq] at hlook_st hupd_st
      cases hlook₀ : (S_l.Ω.stripAbs A_st.absId).lookup (.abs A_st.absId idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook_st; contradiction
      | some w_l =>
        rw [State.lookup_append hlook₀] at hlook_st
        obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd_st
        simp only [State.lookup] at hlook₀; simp only [State.update] at hupd₀
        cases hA_l : (S_l.Ω.stripAbs A_st.absId).findAbs? A_st.absId with
        | none => simp [hA_l] at hlook₀
        | some A_l =>
          simp only [hA_l] at hlook₀ hupd₀
          have hlt : idx < A_l.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          dsimp only [EnvState.findAbs?, EnvState.stripAbs, EnvState.stepTo] at hA_st hrel_st happly_st
          rw [← hupd₀] at hA_st hrel_st happly_st
          have hId_l : A_l.absId = A_st.absId :=
            eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A_st.absId) hA_l)
          have hA_eq : A_st = { A_l with vals := A_l.vals.set idx w_r } := by
            rw [findAbs?_updateAbsVals_eq hA_l (A_l.vals.set idx w_r)] at hA_st
            exact (Option.some.inj hA_st).symm
          have hvals_eq : A_st.vals = A_l.vals.set idx w_r := congrArg RegionAbs.vals hA_eq
          rw [State.removeAbs_updateAbsVals_self, hvals_eq] at hrel_st
          rw [State.removeAbs_updateAbsVals_self] at happly_st
          have huniqA_l : (S_l.Ω.stripAbs A_st.absId).UniqueAbsAt A_st.absId :=
            State.uniqueAbsAt_of_update_inv (h_eq ▸ hupd_st) huniq_st
          have hs_l : IsEndAbstractionAt A_st.absId (S_l.stripAbs A_st.absId)
              ((S_l.stripAbs A_st.absId).stepTo Ω'_r ρ'_r) :=
            .step (S := S_l.stripAbs A_st.absId) (A := A_l)
              (by change (S_l.Ω.stripAbs A_st.absId).findAbs? A_l.absId = some A_l; rw [hId_l, hA_l])
              (by dsimp only [EnvState.stripAbs]; rw [hId_l]; exact releaseAbsValsHLLC_of_set_update_bot hlook₀ hlook_st hw_upd hrel_st)
              (by dsimp only [EnvState.stripAbs]; rw [hId_l]; exact happly_st)
              (by change (S_l.Ω.stripAbs A_st.absId).UniqueAbsAt A_l.absId; rwa [hId_l])
              hId_l
          exact ⟨_, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l), .refl _⟩
  · exact endAbsWithLoans_comm_update_ne_congr hS_l hlook hupd huniq heq (fun _ => rfl)
      (fun hl hu hq => .botCongr hl hu hty hq) hstep

private theorem releaseAbsValsMin_of_set_borrowShr_ty {bound : Nat} {Ω₀ Ω₁' : State}
    {vals : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {idx : Nat} {ℓ : Loan} {τ₁ τ₂ : Ty}
    (hget : vals[idx]? = some (.borrowShr ℓ τ₁))
    (hmin : ReleaseAbsValsMin bound Ω₀ (vals.set idx (.borrowShr ℓ τ₂)) Ω₁' pairs shrPairs) :
    ∃ Ω₀' u' shrPairs₀,
      ReleaseAbsValsMin bound Ω₀ vals Ω₀' pairs shrPairs₀ ∧
      Ω₀'.lookup (.id (.unnamed u')) = some (.borrowShr ℓ τ₁) ∧
      Ω₀'.update (.id (.unnamed u')) (.borrowShr ℓ τ₂) = some Ω₁' := by
  induction vals generalizing idx Ω₀ pairs shrPairs with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.set_cons_zero] at hmin
      cases hmin with
      | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
      | @sharedBorrow _ _ _ _ _ u' _ _ hgt hfresh hrest =>
        obtain ⟨hrest₀, hget₁'⟩ := hrest.set_some_comm (w₂ := .borrowShr ℓ τ₁) (fun _ => rfl)
        refine ⟨Ω₁'.set (.unnamed u') (.borrowShr ℓ τ₁), u', _,
          .sharedBorrow hgt hfresh hrest₀, State.set_self _ _ _, ?_⟩
        simp only [State.update, State.set_set_self, Option.some.injEq]
        refine State.ext (fun id' => ?_) rfl
        by_cases h : id' = .unnamed u'
        · subst h; rw [State.set_self, hget₁']
        · rw [State.set_ne _ _ h]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ] at hmin
      cases hmin with
      | plain hp hrest =>
        obtain ⟨Ω₀', u', sp₀, hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', sp₀, .plain hp hrel₀, hlook', hupd'⟩
      | sharedBorrow hgt hfresh hrest =>
        obtain ⟨Ω₀', u', sp₀, hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', _, .sharedBorrow hgt hfresh hrel₀, hlook', hupd'⟩
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω₀', u', sp₀, hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', sp₀, .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrel₀ hsize hty hv', hlook', hupd'⟩

private theorem endAbsWithLoans_comm_borrowCongr {S_l S'_r : EnvState} {Ω_r : State} {h : Hole}
    {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val} {a : AbsId}
    (hS_l : S_l.WF)
    (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
          (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
    (hlook : S_l.lookup h = some v₁) (hupd : S_l.Ω.update h v₂ = some Ω_r)
    (hty : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn S_l.Ω)
    (hstep : IsEndAbsWithLoans a (S_l.stepTo Ω_r S_l.ρ) S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let S_r := S_l.stepTo Ω_r S_l.ρ
  have hS_r : S_r.WF := (StateRelMEnv.borrowCongr hv hlook hupd hty huniq).preserves_wf hS_l
  have hloan_eq : ∀ ℓ', v₁.containsLoan ℓ' = v₂.containsLoan ℓ' := by
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact fun _ => rfl
  by_cases heq : h.root.absId? = some a
  · have hextra_l : S_l.Ω.StripAbsExtra a :=
      stripAbs_extra_update_in_abs (ext := []) hlook hupd huniq heq
        (fun A hA => by
          obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
          exact ⟨hn, fun ℓ' hℓ' => ⟨hf ℓ' hℓ', by
            rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact fun hc => hc⟩⟩)
        (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Val.allLoansShr])
    have hlook_st := State.lookup_stripAbs_eq heq hlook
    have hupd_st := State.update_stripAbs_eq heq hupd
    obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
      hstep.stripAbs_step
    subst hId_st
    have hS_r_st : (S_r.stripAbs A_st.absId).WF := hS_r.stripAbs_of_extra hstep.stripAbs_extra
    have hS_l_st : (S_l.stripAbs A_st.absId).WF := hS_l.stripAbs_of_extra hextra_l
    have heq_st : (h.stripLoansShr A_st.absId).root.absId? = some A_st.absId := by
      rw [Hole.root_stripLoansShr]; exact heq
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append (h.stripLoansShr A_st.absId)
    cases hr : (h.stripLoansShr A_st.absId).root with
    | id i => rw [hr] at heq_st; simp [HoleRoot.absId?] at heq_st
    | abs absId₀ idx =>
      rw [hr] at heq_st h_eq
      simp only [HoleRoot.absId?, Option.some.injEq] at heq_st
      rw [heq_st, Hole.ofRoot] at h_eq; rw [h_eq] at hlook_st hupd_st
      cases hlook₀ : (S_l.Ω.stripAbs A_st.absId).lookup (.abs A_st.absId idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook_st; contradiction
      | some w_l =>
        rw [State.lookup_append hlook₀] at hlook_st
        obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd_st
        have hlook_wr := Val.lookup_of_update hw_upd
        simp only [State.lookup] at hlook₀; simp only [State.update] at hupd₀
        cases hA_l : (S_l.Ω.stripAbs A_st.absId).findAbs? A_st.absId with
        | none => simp [hA_l] at hlook₀
        | some A_l =>
          simp only [hA_l] at hlook₀ hupd₀
          have hlt : idx < A_l.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          have hA_st₀ := hA_st
          dsimp only [EnvState.findAbs?, EnvState.stripAbs, EnvState.stepTo] at hA_st₀
          rw [← hupd₀] at hA_st₀
          have hId_l : A_l.absId = A_st.absId :=
            eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A_st.absId) hA_l)
          have hA_eq : A_st = { A_l with vals := A_l.vals.set idx w_r } := by
            rw [findAbs?_updateAbsVals_eq hA_l (A_l.vals.set idx w_r)] at hA_st₀
            exact (Option.some.inj hA_st₀).symm
          have hvals_eq : A_st.vals = A_l.vals.set idx w_r := congrArg RegionAbs.vals hA_eq
          have hwr_mem : w_r ∈ A_st.vals := by
            rw [hvals_eq]; exact List.mem_of_getElem? (by rw [List.getElem?_set_self hlt])
          rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [Val.stripLoansShr] at hlook_st hw_upd hlook_wr
            have hvh_here := ReleaseAbsValsHLLC.valHole_eq_here_of_lookup_borrowShr hrel_st hwr_mem hlook_wr
            subst hvh_here
            simp only [Val.lookup, Option.some.injEq] at hlook_st
            simp only [Val.update, Option.some.injEq] at hw_upd
            subst hlook_st; subst hw_upd
            obtain ⟨Ω'_min, p_min, sp_min, ρ'_min, hmin, ha_min, hrel_min⟩ :=
              ReleaseAbsValsHLLC.exists_min_rel hS_r_st hA_st huniq_st hrel_st happly_st 0
            have hS'_min : ((S_r.stripAbs A_st.absId).stepTo Ω'_min ρ'_min).WF :=
              (IsEndAbstractionAt.step hA_st hmin.to_releaseAbsValsHLLC ha_min huniq_st).toReorg.preserves_wf hS_r_st
            dsimp only [S_r, EnvState.stripAbs, EnvState.stepTo] at hmin
            rw [← hupd₀, State.removeAbs_updateAbsVals_self, hvals_eq] at hmin
            obtain ⟨Ω'_l, u', sp_l, hmin_l, hlook_u', hupd_u'⟩ :=
              releaseAbsValsMin_of_set_borrowShr_ty hlook₀ hmin
            have hA_l' : (S_l.stripAbs A_st.absId).findAbs? A_l.absId = some A_l := by
              change (S_l.Ω.stripAbs A_st.absId).findAbs? A_l.absId = some A_l; rw [hId_l, hA_l]
            have hrel_l : ReleaseAbsValsHLLC ((S_l.stripAbs A_st.absId).Ω.removeAbs A_l.absId)
                A_l.vals Ω'_l p_min sp_l := by
              dsimp only [EnvState.stripAbs]; rw [hId_l]; exact hmin_l.to_releaseAbsValsHLLC
            obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l_st hA_l' hrel_l
            have huniqA_l : (S_l.stripAbs A_st.absId).UniqueAbsAt A_l.absId := by
              change (S_l.Ω.stripAbs A_st.absId).UniqueAbsAt A_l.absId
              rw [hId_l]; exact State.uniqueAbsAt_of_update_inv (h_eq ▸ hupd_st) huniq_st
            have hs_l : IsEndAbstractionAt A_st.absId (S_l.stripAbs A_st.absId)
                ((S_l.stripAbs A_st.absId).stepTo Ω'_l ρ'_l) :=
              .step hA_l' hrel_l ha_l huniqA_l hId_l
            have hS'_l : ((S_l.stripAbs A_st.absId).stepTo Ω'_l ρ'_l).WF := hs_l.toReorg.preserves_wf hS_l_st
            have hstep_mid := StateRelMEnv.borrowCongr
              (S_l := (S_l.stripAbs A_st.absId).stepTo Ω'_l ρ'_l)
              (Or.inl ⟨rfl, rfl⟩) hlook_u' hupd_u' hty trivial
            obtain ⟨x₀, b₀, hA_ρ⟩ := hS_l_st.abs_bound A_l (List.mem_of_find?_eq_some hA_l)
            have ha_l' : ApplyReleaseAbsValsEnv ((S_l.stripAbs A_st.absId).Ω.removeAbs A_st.absId)
                A_st.absId (S_l.stripAbs A_st.absId).ρ p_min sp_l ρ'_l := hId_l ▸ ha_l
            obtain ⟨hback_eq, hsym_eq⟩ := ha_l'.sym_back_eq_of_backVar_eq₂ ha_min
              ⟨x₀, b₀, hId_l ▸ hA_ρ, hId_l ▸ hA_ρ⟩
            have heq_mid : StateRelMEnv 0
                (((S_l.stripAbs A_st.absId).stepTo Ω'_l ρ'_l).stepTo Ω'_min ρ'_l)
                ((S_r.stripAbs A_st.absId).stepTo Ω'_min ρ'_min) :=
              StateRelMEnv.of_wf_sym_abs rfl (hstep_mid.preserves_wf hS'_l) hS'_min
                (fun σ₀ _ => by
                  rcases hsym_eq σ₀ with ⟨_, h₁₂⟩ | ⟨_, h₁, h₂⟩
                  · exact h₁₂
                  · exact h₁.trans h₂.symm)
                (fun B _ f₀ f₁ hf₀ hf₁ => by
                  dsimp [S_r, EnvState.stripAbs, EnvState.stepTo] at hf₀ hf₁
                  rw [(hback_eq B.absId).1] at hf₀; rw [(hback_eq B.absId).2] at hf₁
                  dsimp [S_r, EnvState.stripAbs, EnvState.stepTo] at hf₀ hf₁
                  rw [hf₁] at hf₀; injection hf₀ with hEq; subst hEq; exact .refl _)
            exact ⟨_, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra_l),
              (hstep_mid.trans₀ heq_mid).trans₀ hrel_min⟩
          · simp only [Val.stripLoansShr] at hlook_wr
            exact False.elim (ReleaseAbsValsHLLC.not_lookup_borrowRes hrel_st hwr_mem hlook_wr)
  · exact endAbsWithLoans_comm_update_ne_congr hS_l hlook hupd huniq heq hloan_eq
      (fun hl hu hq => .borrowCongr hv hl hu hty hq) hstep

private theorem freshSym_of_set_local {Ω₀ : State} {id : Ident} {w : Val} {σ : SymId}
    (hf₀ : Ω₀.FreshSym σ) (hw : w.containsSym σ = Bool.false) : (Ω₀.set id w).FreshSym σ := by
  rintro (⟨id', z, hget, hz⟩ | hB)
  · by_cases h : id' = id
    · subst h; rw [State.set_self] at hget; injection hget with e; rw [← e, hw] at hz; cases hz
    · rw [State.set_ne _ _ h] at hget; exact hf₀ (.inl ⟨id', z, hget, hz⟩)
  · exact hf₀ (.inr hB)

private theorem releaseAbsValsHLLC_freshSym_of_not_mem_local {Ω₀ Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {σ : SymId}
    (hrel : ReleaseAbsValsHLLC Ω₀ vs Ω' pairs shrPairs)
    (hf₀ : Ω₀.FreshSym σ)
    (hnp : ∀ u τ, (u, σ, τ) ∉ pairs) :
    Ω'.FreshSym σ := by
  induction hrel with
  | nil _ => exact hf₀
  | plain _ _ ih => exact ih hf₀ hnp
  | sharedBorrow _ _ ih => exact ih (freshSym_of_set_local hf₀ rfl) hnp
  | @mutBorrow _ _ _ _ _ u' σ' τ' _ _ _ _ _ _ _ _ ih =>
    have hne : σ' ≠ σ := fun e => hnp u' τ' (e ▸ List.mem_cons_self)
    exact ih (freshSym_of_set_local hf₀ (by simp [Val.containsSym, Ne.symm hne]))
      (fun u τ hm => hnp u τ (List.mem_cons_of_mem _ hm))

private theorem endAbsWithLoans_comm_envEquiv {Ω : State} {ρ₀ ρ₁ : HLLCEnv} {S'_r : EnvState}
    {a : AbsId}
    (hS_l : ({ Ω := Ω, ρ := ρ₀ } : EnvState).WF)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ∃ hv, ρ₀.lookup? (symVar σ) = some hv ∧ ρ₁.lookup? (symVar σ) = some hv)
    (habs : ∀ A ∈ Ω.abs, ∃ x₀ b₀ x₁ b₁,
      ρ₀.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
      ρ₁.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧
      ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁))
    (hlive : ∀ id w, Ω id = some w → w.isBot = Bool.false →
      ∃ hv₀ hv₁, ρ₀.lookup? (identToHLLC id) = some hv₀ ∧
        ρ₁.lookup? (identToHLLC id) = some hv₁ ∧ ValLiveAgree w hv₀ hv₁)
    (htmp : ∀ idx, ρ₀.lookup? (tmpVar idx) = ρ₁.lookup? (tmpVar idx))
    (hstep : IsEndAbsWithLoans a { Ω := Ω, ρ := ρ₁ } S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq { Ω := Ω, ρ := ρ₀ } S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  let S_l : EnvState := { Ω := Ω, ρ := ρ₀ }
  let S_r : EnvState := { Ω := Ω, ρ := ρ₁ }
  have hS_r : S_r.WF := (StateRelMEnv.envEquiv hsym habs hlive htmp).preserves_wf hS_l
  have hextra : Ω.StripAbsExtra a := hstep.stripAbs_extra
  obtain ⟨Ω'_r, A_st, pairs, shrPairs, ρ'_r, rfl, hA_st, hrel_st, happly_st, huniq_st, hId_st⟩ :=
    hstep.stripAbs_step
  subst hId_st
  have hS_l_st : (S_l.stripAbs A_st.absId).WF := hS_l.stripAbs_of_extra hextra
  have hS_r_st : (S_r.stripAbs A_st.absId).WF := hS_r.stripAbs_of_extra hextra
  obtain ⟨ρ'_l, ha_l⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS_l_st hA_st hrel_st
  have hs_l : IsEndAbstractionAt A_st.absId (S_l.stripAbs A_st.absId)
      ((S_l.stripAbs A_st.absId).stepTo Ω'_r ρ'_l) :=
    .step hA_st hrel_st ha_l huniq_st
  have hS'_l : ((S_l.stripAbs A_st.absId).stepTo Ω'_r ρ'_l).WF := hs_l.toReorg.preserves_wf hS_l_st
  have hS'_r : ((S_r.stripAbs A_st.absId).stepTo Ω'_r ρ'_r).WF :=
    (IsEndAbstractionAt.step hA_st hrel_st happly_st huniq_st).toReorg.preserves_wf hS_r_st
  have hA_st₀ : (Ω.stripAbs A_st.absId).findAbs? A_st.absId = some A_st := hA_st
  rw [State.findAbs?_stripAbs_self] at hA_st₀
  cases hA_orig : Ω.findAbs? A_st.absId with
  | none => simp [hA_orig] at hA_st₀
  | some A_orig =>
    have hId_orig : A_orig.absId = A_st.absId :=
      eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A_st.absId) hA_orig)
    obtain ⟨x₀, b₀, x₁, b₁, hb₀, hb₁, hcl⟩ := habs A_orig (List.mem_of_find?_eq_some hA_orig)
    rw [hId_orig] at hb₀ hb₁
    cases ha_l with
    | @mk hv_out₀? _ hev₀ hshr₀ =>
    cases happly_st with
    | @mk hv_out₁? _ hev₁ hshr₁ =>
    dsimp only [S_l, S_r, EnvState.stripAbs, EnvState.stepTo] at hev₀ hev₁ hshr₀ hshr₁
    simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hb₀,
      HLLC.Expr.substMany_val] at hev₀
    simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, hb₁,
      HLLC.Expr.substMany_val] at hev₁
    have hout_eq : hv_out₀? = hv_out₁? := ((hcl (.lit .unit) hv_out₀?).mp hev₀).det hev₁
    subst hout_eq
    have heq_end : StateRelMEnv 0
        ((S_l.stripAbs A_st.absId).stepTo Ω'_r ρ'_l)
        ((S_r.stripAbs A_st.absId).stepTo Ω'_r ρ'_r) :=
      StateRelMEnv.of_wf_sym_abs rfl hS'_l hS'_r
        (fun σ₀ hnot => by
          dsimp only [EnvState.stepTo] at hnot ⊢
          by_cases hm : ∃ u τ, (u, σ₀, τ) ∈ pairs
          · exact (hshr₀.lookup?_symVar σ₀).trans
              ((lookup?_symVar_bindReleaseTupleEnv_of_mem _ _ _ _ hm).trans (hshr₁.lookup?_symVar σ₀).symm)
          · have hnp : ∀ u τ, (u, σ₀, τ) ∉ pairs := fun u τ h => hm ⟨u, τ, h⟩
            have hnot_orig : ¬ Ω.FreshSym σ₀ := fun hf =>
              hnot (releaseAbsValsHLLC_freshSym_of_not_mem_local hrel_st
                (((State.freshSym_stripAbs Ω A_st.absId σ₀).mpr hf).of_removeAbs A_st.absId) hnp)
            obtain ⟨hv, h₀, h₁⟩ := hsym σ₀ hnot_orig
            rw [hshr₀.lookup?_symVar, lookup?_symVar_bindReleaseTupleEnv_of_not_mem _ _ _ hnp,
                hshr₁.lookup?_symVar, lookup?_symVar_bindReleaseTupleEnv_of_not_mem _ _ _ hnp]
            simp [HLLCEnv.lookup?_erase, symVar_ne_backVar σ₀ A_st.absId, h₀, h₁])
        (fun B hB f₀ f₁ hf₀ hf₁ => by
          dsimp only [EnvState.stepTo] at hB hf₀ hf₁
          rw [hrel_st.abs_eq] at hB
          dsimp only [S_r, EnvState.stripAbs, EnvState.stepTo] at hB
          obtain ⟨hB_st, hB_ne⟩ := List.mem_filter.mp hB
          obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB_st
          have hBid : (B₀.stripAt A_st.absId).absId = B₀.absId := by simp [RegionAbs.stripAt]; split <;> rfl
          have hne_B : B₀.absId ≠ A_st.absId := bne_iff_ne.mp (hBid ▸ hB_ne)
          obtain ⟨x₀', b₀', x₁', b₁', hf₀', hf₁', hcl_B⟩ := habs B₀ hB₀
          have hne_back : backVar B₀.absId ≠ backVar A_st.absId := mt backVar_inj.mp hne_B
          rw [hshr₀.lookup?_backVar, lookup?_backVar_bindReleaseTupleEnv, hBid,
              HLLCEnv.lookup?_erase, ite_eq_right hne_back, hf₀'] at hf₀
          rw [hshr₁.lookup?_backVar, lookup?_backVar_bindReleaseTupleEnv, hBid,
              HLLCEnv.lookup?_erase, ite_eq_right hne_back, hf₁'] at hf₁
          injection hf₀ with e₀; injection hf₁ with e₁; subst e₀ e₁
          exact hcl_B)
    exact ⟨_, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra), heq_end⟩

/-- Commute a single `IsEndAbsWithLoans` step across a `mergeAbs`-free `StateRelMEnv 0`. -/
theorem endAbsWithLoans_comm_stateRelMEnv_zero {m : Nat} {S_l S_r : EnvState}
    (hrel : StateRelMEnv m S_l S_r) (hm : m = 0) (hS_l : S_l.SemWF []) {a : AbsId} {S'_r : EnvState}
    (hstep : IsEndAbsWithLoans a S_r S'_r) :
    ∃ S'_l, AtMostOneEndAbsSeq S_l S'_l ∧ StateRelMEnv 0 S'_l S'_r := by
  induction hrel generalizing a S'_r with
  | refl S => exact ⟨S'_r, .ofEndAbs hstep, .refl _⟩
  | envEquiv hsym habs hlive htmp =>
    exact endAbsWithLoans_comm_envEquiv hS_l.wf hsym habs hlive htmp hstep
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hm
    have hS₁ : EnvState.SemWF [] _ := h₁.preserves_semWF hS_l
    obtain ⟨X, hx, hrelX⟩ := ih₂ rfl hS₁ hstep
    cases hx with
    | post hp =>
      obtain ⟨Y, hp', hrelY⟩ := PostEndAbsSeq.comm_stateRelMEnv hS_l.wf h₁ hp
      exact ⟨Y, .post hp', StateRelMEnv.trans₀ hrelY hrelX⟩
    | oneAbs hb hp =>
      obtain ⟨Z, hz, hrelZ⟩ := ih₁ rfl hS_l hb
      have hSZ : Z.WF := ReorgEnv.preserves_wf hS_l.wf hz.toReorg
      obtain ⟨W, hpW, hrelW⟩ := PostEndAbsSeq.comm_stateRelMEnv hSZ hrelZ hp
      exact ⟨W, hz.appendPost hpW, StateRelMEnv.trans₀ hrelW hrelX⟩
  | @toSymbolic _ _ h _ _ _ _ hlook hplain hfresh hupd heval hsize hty huniq =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_toSymbolic_in_abs hS_l.wf hlook hplain hfresh hupd heval hsize hty huniq heq hstep
    · exact endAbsWithLoans_comm_toSymbolic_ne hS_l.wf hlook hplain hfresh hupd heval hsize hty huniq heq hstep
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    exact endAbsWithLoans_comm_moveValue hS_l.wf hlook hnoOuter hnotInBor hnotInAbs hupd hfresh
      heval href hsize hnotBot hty hstep
  | @toAbs _ _ _ As _ _ hlook hsrc htoAbs hnodup hfresh =>
    by_cases hne : ∀ B ∈ As, B.absId ≠ a
    · exact endAbsWithLoans_comm_toAbs_not_mem hS_l.wf hlook hsrc htoAbs hnodup hfresh hne hstep
    · exact endAbsWithLoans_comm_toAbs_mem hS_l.wf hlook hsrc htoAbs hnodup hfresh hne hstep
  | mergeAbs => exact absurd hm (by decide)
  | clearAbs hA hempty huniq => exact endAbsWithLoans_comm_clearAbs hS_l.wf hA hempty huniq hstep
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    exact endAbsWithLoans_comm_freshMutLoan hS_l.wf hlook hfreshLoan hupd hfreshAnon heval href
      hsize hnotInShr hnotInAbs hty hstep
  | @freshSharedLoan _ _ h _ _ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_freshSharedLoan_eq hlook hupd huniq heq hstep
    · exact endAbsWithLoans_comm_freshSharedLoan_ne hS_l.wf hlook hfreshLoan hupd hnotLoanShr huniq
        hnotStepShr hcan heq hstep
  | @reborrowMutBorrow _ _ h _ _ _ _ _ _ hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_reborrowMutBorrow_in_abs hS_l.wf hlook hfreshLoan hupd hfreshAnon
        heval hsize hty huniq heq hstep
    · exact endAbsWithLoans_comm_reborrowMutBorrow_ne hS_l.wf hlook hfreshLoan hupd hfreshAnon
        heval hsize huniq hty heq hstep
  | freshSharedBorrow hlook hfreshAnon heval hty =>
    exact endAbsWithLoans_comm_freshSharedBorrow hS_l.wf hlook hfreshAnon heval hty hstep
  | @reborrowSharedLoan _ _ _ _ _ _ _ _ _ _ _ absId _ _ hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr
      hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    by_cases hEq : a = absId
    · obtain ⟨Ω'_l, hseq, hrel'⟩ := endAbsWithLoans_comm_reborrowSharedLoan_eq hS_l.wf
        (borrowShr_lookup_hasLoan hS_l.wf.wf_Ω) hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr
        hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
      exact ⟨_, .post hseq.toPostEndAbsSeq, hrel'⟩
    · exact endAbsWithLoans_comm_reborrowSharedLoan_ne hS_l.wf hlook hpart hfreshLoan hfreshAbs hupd
        hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
        hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
  | @absEndSharedLoan _ _ h _ _ hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_absEndSharedLoan_eq heq hlook hnoBor hupd hfreshLoan huniq hstep
    · exact endAbsWithLoans_comm_absEndSharedLoan_ne hS_l.wf hinAbs hlook hnoBor hupd hfreshLoan huniq heq
        hstep
  | @absEndDupSharedBorrow _ A _ _ _ _ _ hA hvals hloan huniq =>
    by_cases hEq : a = A.absId
    · exact endAbsWithLoans_comm_absEndDupSharedBorrow_eq hS_l.wf hA hvals hloan huniq hEq hstep
    · exact endAbsWithLoans_comm_absEndDupSharedBorrow_ne hS_l.wf hA hvals hloan huniq hEq hstep
  | @reborrowSharedBorrow _ _ _ _ _ _ _ _ _ _ _ absId _ _ hloan hpart hfreshLoan hfreshAbs hupd hrew heval
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    by_cases hEq : a = absId
    · obtain ⟨Ω'_l, hseq, hrel'⟩ := endAbsWithLoans_comm_reborrowSharedBorrow_eq hS_l.wf
        (borrowShr_lookup_hasLoan hS_l.wf.wf_Ω) hloan hpart hfreshLoan hfreshAbs hupd hrew heval
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
      exact ⟨_, .post hseq.toPostEndAbsSeq, hrel'⟩
    · exact endAbsWithLoans_comm_reborrowSharedBorrow_ne hS_l.wf hloan hpart hfreshLoan hfreshAbs hupd
        hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
  | absClearValue hA hplain hvals huniq =>
    exact endAbsWithLoans_comm_absClearValue hS_l.wf hA hplain hvals huniq hstep
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact endAbsWithLoans_comm_absDeconstructPair hS_l.wf hA hvals hplain₀ hplain₁ huniq hstep
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact endAbsWithLoans_comm_absDeconstructSum hS_l.wf hA hw hvals hplain huniq hstep
  | anonValue hfreshAnon hclear heval =>
    exact endAbsWithLoans_comm_anonValue hS_l.wf hfreshAnon hclear heval hstep
  | absPerm hA hperm huniq => exact endAbsWithLoans_comm_absPerm hS_l hA hperm huniq hstep
  | substLoan hfresh hvalid => exact endAbsWithLoans_comm_substLoan hS_l.wf hfresh hvalid hstep
  | botCongr hlook hupd hty huniq => exact endAbsWithLoans_comm_botCongr hS_l.wf hlook hupd hty huniq hstep
  | borrowCongr hv hlook hupd hty huniq =>
    exact endAbsWithLoans_comm_borrowCongr hS_l.wf hv hlook hupd hty huniq hstep

/-- A single `Le-MergeAbs` step on bundled states. -/
inductive MergeAbsStepEnv : EnvState → EnvState → Prop where
  | mk {S_l : EnvState} {A₀ A₁ A : RegionAbs}
      (hA₀ : S_l.findAbs? A₀.absId = some A₀) (hA₁ : S_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbs A₀ A₁ A)
      (huniq₀ : S_l.UniqueAbsAt A₀.absId)
      (huniq₁ : S_l.UniqueAbsAt A₁.absId)
      (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false) :
      MergeAbsStepEnv S_l
        (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
          (applyMergeAbsHLLC A₀ A₁ A S_l.ρ))

theorem MergeAbsStepEnv.toStateRelMEnv {S S' : EnvState} (h : MergeAbsStepEnv S S') :
    StateRelMEnv 1 S S' := by
  cases h with
  | mk hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne (.mk hmerge) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut

/-- Split off the last `mergeAbs` step of a `StateRelMEnv (m + 1)` derivation. -/
theorem StateRelMEnv.decompose_last_mergeAbs {n : Nat} {S_l S_r : EnvState}
    (hrel : StateRelMEnv n S_l S_r) :
    ∀ m, n = m + 1 →
      ∃ S_a S_b, StateRelMEnv m S_l S_a ∧ MergeAbsStepEnv S_a S_b ∧ StateRelMEnv 0 S_b S_r := by
  induction hrel
  case trans m₁ m₂ S₀ S₁ S₂ h₁ h₂ ih₁ ih₂ =>
    intro m hm
    cases m₂ with
    | zero =>
      obtain ⟨S_a, S_b, hR, hM, hR₀⟩ := ih₁ m (by omega)
      exact ⟨S_a, S_b, hR, hM, StateRelMEnv.trans₀ hR₀ h₂⟩
    | succ k =>
      obtain ⟨S_a, S_b, hR, hM, hR₀⟩ := ih₂ k rfl
      obtain rfl : m = m₁ + k := by omega
      exact ⟨S_a, S_b, h₁.trans hR, hM, hR₀⟩
  case mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    intro m hm
    obtain rfl : m = 0 := by omega
    cases hmerge with
    | mk hmerge₀ =>
      exact ⟨_, _, .refl _, .mk hA₀ hA₁ hne hmerge₀ huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut, .refl _⟩
  all_goals (intro m hm; omega)

/-- Commute a sequence of `endAbstraction`/`endLoan` steps across `StateRelMEnv m`
    (strong induction on the number `m` of `mergeAbs` steps). -/
theorem endAbsOrLoanSeq_comm_stateRelMEnv (m : Nat) :
    ∀ {S_l S_r S'_r : EnvState}, S_l.SemWF [] → StateRelMEnv m S_l S_r → IsEndAbsOrLoanSeq S_r S'_r →
      ∃ S'_l, IsEndAbsOrLoanSeq S_l S'_l ∧ ∃ m' ≤ m, StateRelMEnv m' S'_l S'_r := by
  induction m using Nat.strongRecOn with
  | ind m IH =>
  have hT : ∀ {S_l S_r S'_r : EnvState} {a : AbsId}, S_l.SemWF [] → StateRelMEnv m S_l S_r →
      IsEndAbsWithLoans a S_r S'_r →
      ∃ S'_l, IsEndAbsOrLoanSeq S_l S'_l ∧ ∃ m' ≤ m, StateRelMEnv m' S'_l S'_r := by
    intro S_l S_r S'_r a hS hrel hstep
    cases m with
    | zero =>
      obtain ⟨X, hx, hr⟩ := endAbsWithLoans_comm_stateRelMEnv_zero hrel rfl hS hstep
      exact ⟨X, hx.toEndAbsOrLoanSeq, 0, Nat.le_refl _, hr⟩
    | succ m₁ =>
      obtain ⟨S_a, S_b, hR₁, hM, hR₀⟩ := hrel.decompose_last_mergeAbs m₁ rfl
      have hSa : S_a.SemWF [] := hR₁.preserves_semWF hS
      have hSb : S_b.SemWF [] := hM.toStateRelMEnv.preserves_semWF hSa
      obtain ⟨X, hx, hrelX⟩ := endAbsWithLoans_comm_stateRelMEnv_zero hR₀ rfl hSb hstep
      cases hx with
      | post hp =>
        obtain ⟨Y, hpY, hrelY⟩ :=
          PostEndAbsSeq.comm_stateRelMEnv hS.wf (hR₁.trans hM.toStateRelMEnv) hp
        exact ⟨Y, hpY.toEndAbsOrLoanSeq, m₁ + 1, Nat.le_refl _, hrelY.trans hrelX⟩
      | @oneAbs b _ Z _ hb hp =>
        obtain ⟨Z', hz', δ, hδ, hrelZ'⟩ :
            ∃ Z', IsEndAbsOrLoanSeq S_a Z' ∧ ∃ δ ≤ 1, StateRelMEnv δ Z' Z := by
          cases hM with
          | @mk A₀ A₁ A_m hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
            by_cases hb_eq : b = A_m.absId
            · obtain ⟨Z', hz, hr⟩ := endAbsWithLoans_comm_mergeAbs_same_ty hSa hA₀ hA₁ hne
                hmerge.to_sameTy huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hb_eq hb
              exact ⟨Z', hz, 0, Nat.zero_le _, hr⟩
            · obtain ⟨Z', hz, hr⟩ := endAbsWithLoans_comm_mergeAbs_ne hSa.wf hA₀ hA₁ hne (.mk hmerge)
                huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hb_eq hb
              exact ⟨Z', .endAbs hz, 1, Nat.le_refl _, hr⟩
        obtain ⟨W, hw, k, hk, hrelW⟩ := IH m₁ (Nat.lt_succ_self _) hS hR₁ hz'
        have hSW : W.WF := ReorgEnv.preserves_wf hS.wf hw.toReorg
        obtain ⟨V, hpV, hrelV⟩ := PostEndAbsSeq.comm_stateRelMEnv hSW (hrelW.trans hrelZ') hp
        exact ⟨V, .trans hw hpV.toEndAbsOrLoanSeq, k + δ + 0, by omega, hrelV.trans hrelX⟩
  suffices H : ∀ {S_r S'_r : EnvState}, IsEndAbsOrLoanSeq S_r S'_r →
      ∀ {S_l : EnvState} {m₀ : Nat}, m₀ ≤ m → S_l.SemWF [] → StateRelMEnv m₀ S_l S_r →
        ∃ S'_l, IsEndAbsOrLoanSeq S_l S'_l ∧ ∃ m' ≤ m₀, StateRelMEnv m' S'_l S'_r by
    intro S_l S_r S'_r hS hrel hseq
    exact H hseq (Nat.le_refl m) hS hrel
  intro S_r S'_r hseq
  induction hseq with
  | refl S =>
    intro S_l m₀ _ _ hrel
    exact ⟨S_l, .refl _, m₀, Nat.le_refl _, hrel⟩
  | trans _ _ ih₁ ih₂ =>
    intro S_l m₀ hle hS hrel
    obtain ⟨X, hx, m₁, hm₁, hrelX⟩ := ih₁ hle hS hrel
    have hSX : X.SemWF [] := hx.toReorg.preserves_semWF hS
    obtain ⟨Y, hy, m₂, hm₂, hrelY⟩ := ih₂ (Nat.le_trans hm₁ hle) hSX hrelX
    exact ⟨Y, .trans hx hy, m₂, Nat.le_trans hm₂ hm₁, hrelY⟩
  | endAbs hb =>
    intro S_l m₀ hle hS hrel
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact IH m₀ hlt hS hrel (.endAbs hb)
    · exact hT hS hrel hb
  | shrResBor h =>
    intro S_l m₀ _ hS hrel
    obtain ⟨Y, hp, hr⟩ := PostEndAbsSeq.comm_stateRelMEnv hS.wf hrel (.shrResBor h)
    exact ⟨Y, hp.toEndAbsOrLoanSeq, m₀, Nat.le_refl _, hr⟩
  | mutBor h =>
    intro S_l m₀ _ hS hrel
    obtain ⟨Y, hp, hr⟩ := PostEndAbsSeq.comm_stateRelMEnv hS.wf hrel (.mutBor h)
    exact ⟨Y, hp.toEndAbsOrLoanSeq, m₀, Nat.le_refl _, hr⟩
  | shrLoanNotAbs h =>
    intro S_l m₀ _ hS hrel
    obtain ⟨Y, hp, hr⟩ := PostEndAbsSeq.comm_stateRelMEnv hS.wf hrel (.shrLoanNotAbs h)
    exact ⟨Y, hp.toEndAbsOrLoanSeq, m₀, Nat.le_refl _, hr⟩

/-- Right-to-left commutation of `ReorgEnv.endAbstraction` across `StateRelEnv`
    (the `endAbstraction` case of Lemma C.3 of arXiv:2404.02680 on bundled states). -/
theorem ReorgEnv.endAbstraction_r2l {prog_hllc : HLLC.Prog}
    {S_l S_r : EnvState} {Ω'_r : State} {A : RegionAbs}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ'_r : HLLCEnv}
    (hS_l : S_l.SemWF prog_hllc)
    (hrel : StateRelEnv S_l S_r)
    (hA : S_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsValsHLLC (S_r.Ω.removeAbs A.absId) A.vals Ω'_r pairs shrPairs)
    (happly : ApplyReleaseAbsValsEnv (S_r.Ω.removeAbs A.absId) A.absId S_r.ρ pairs shrPairs ρ'_r)
    (huniqA : S_r.UniqueAbsAt A.absId) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r ρ'_r) := by
  have hS_l' : S_l.SemWF [] := ⟨hS_l.wf, hS_l.sym_wt, hS_l.abs_wt⟩
  obtain ⟨m, hrel_m⟩ := hrel.to_stateRelMEnv
  obtain ⟨S'_l, hseq, _, _, hrel'⟩ := endAbsOrLoanSeq_comm_stateRelMEnv m hS_l' hrel_m
    (.endAbs (.endAbs hA hrel_vals happly huniqA))
  exact ⟨S'_l, hseq.toReorg, hrel'.to_stateRelEnv⟩

end LeanDev.LLBCSharp
