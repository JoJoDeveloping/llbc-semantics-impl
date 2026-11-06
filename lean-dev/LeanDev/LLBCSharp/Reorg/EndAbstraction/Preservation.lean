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

private theorem lift_isEndAbsWithLoans_updateAbsVals_self {a : AbsId} {Ω_l Ω'_l Ω'_r : State}
    {B : RegionAbs} {vals' : List Val}
    (hB : Ω_l.findAbs? a = some B)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals a vals') Ω'_r)
    (hs_l : IsEndAbstractionAt a (Ω_l.stripAbs a) Ω'_l)
    (hperm : (B.vals.flatMap Val.allLoansShr).Perm (vals'.flatMap Val.allLoansShr))
    (hsub : ∀ ℓ, ∀ w ∈ B.vals, w.stripLoansShr.containsLoan ℓ = Bool.true →
      ∃ w' ∈ vals', w'.stripLoansShr.containsLoan ℓ = Bool.true) :
    IsEndAbsWithLoans a Ω_l Ω'_l := by
  refine isEndAbsWithLoans_of_stripAbs hs_l (fun A hA => ?_)
  rw [hB] at hA; injection hA with hEq; subst hEq
  cases hstep.to_canEndAbsWithLoans with
  | @mk A_r hA_r _ _ hnodup hfresh =>
    rw [State.findAbs?_updateAbsVals_self hB] at hA_r
    injection hA_r with hEq; subst hEq
    refine ⟨hperm.nodup_iff.mpr hnodup, fun ℓ hℓ => ?_⟩
    obtain ⟨hf, hstr⟩ := hfresh ℓ (hperm.mem_iff.mp hℓ)
    rw [State.removeAbs_updateAbsVals_self] at hf
    refine ⟨hf, fun w hw => ?_⟩
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    cases hc : w₀.stripLoansShr.containsLoan ℓ with
    | false => rfl
    | true =>
      obtain ⟨w', hw', hw'c⟩ := hsub ℓ w₀ hw₀ hc
      rw [hstr _ (List.mem_map_of_mem hw')] at hw'c; cases hw'c

theorem endAbsWithLoans_comm_absPerm {Ω_l Ω'_r : State} {A_perm : RegionAbs} {vals' : List Val}
    {a : AbsId}
    (hA_perm : Ω_l.findAbs? A_perm.absId = some A_perm)
    (hperm : A_perm.vals.Perm vals')
    (huniq_perm : Ω_l.UniqueAbsAt A_perm.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_perm.absId vals') Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  by_cases hEq : A_perm.absId = a
  · subst hEq
    rw [State.stripAbs_updateAbsVals_self] at hA_st hrel_st huniq_st
    have hA_perm' : (Ω_l.stripAbs A_perm.absId).findAbs?
        ({ A_perm with vals := A_perm.vals.map Val.stripLoansShr } : RegionAbs).absId =
        some { A_perm with vals := A_perm.vals.map Val.stripLoansShr } := by
      simp [State.findAbs?_stripAbs_self, hA_perm]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absPerm hA_perm' (hperm.map _)
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_perm) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_updateAbsVals_self hA_perm hstep hs_l
      (hperm.flatMap_right _) (fun ℓ w hw hc => ⟨w, hperm.mem_iff.mp hw, hc⟩)), hrel'⟩
  · have hne : a ≠ A_perm.absId := Ne.symm hEq
    rw [State.stripAbs_updateAbsVals_ne Ω_l hEq] at hA_st hrel_st huniq_st
    have hA_perm_st : (Ω_l.stripAbs a).findAbs? A_perm.absId = some A_perm := by
      rw [State.findAbs?_stripAbs_ne Ω_l hEq, hA_perm]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absPerm hA_perm_st hperm
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_perm) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    have hfind_eq := State.findAbs?_updateAbsVals_ne Ω_l hne (vals' := vals')
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq
      (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
    exact freshLoan_removeAbs_of_updateAbsVals hA_perm huniq_perm
      (fun w hw hc => ⟨w, hperm.mem_iff.mp hw, hc⟩) hf

private theorem Val.allLoansShr_eq_nil_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.allLoansShr = [] := by
  induction v <;> simp_all [Val.hasNoLoansOrBorrows, Val.allLoansShr]

theorem endAbsWithLoans_comm_absClearValue {Ω_l Ω'_r : State} {A_clear : RegionAbs} {v : Val}
    {pre suf : List Val} {a : AbsId}
    (hA_clear : Ω_l.findAbs? A_clear.absId = some A_clear)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (hvals : A_clear.vals = pre ++ [v] ++ suf)
    (huniq_clear : Ω_l.UniqueAbsAt A_clear.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_clear.absId (pre ++ suf)) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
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
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  by_cases hEq : A_clear.absId = a
  · subst hEq
    rw [State.stripAbs_updateAbsVals_self, List.map_append] at hA_st hrel_st huniq_st
    have hA' : (Ω_l.stripAbs A_clear.absId).findAbs?
        ({ A_clear with vals := A_clear.vals.map Val.stripLoansShr } : RegionAbs).absId =
        some { A_clear with vals := A_clear.vals.map Val.stripLoansShr } := by
      simp [State.findAbs?_stripAbs_self, hA_clear]
    have hvals' : ({ A_clear with vals := A_clear.vals.map Val.stripLoansShr } : RegionAbs).vals =
        pre.map Val.stripLoansShr ++ [v.stripLoansShr] ++ suf.map Val.stripLoansShr := by
      simp [hvals]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absClearValue hA' (by rw [hv_strip]; exact hplain)
      hvals' ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_clear) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_updateAbsVals_self hA_clear hstep hs_l ?_ ?_), hrel'⟩
    · rw [hvals]; simp [List.flatMap_append, hv_nil]
    · intro ℓ w hw hc
      refine ⟨w, hmem_of w hw (fun e => ?_), hc⟩
      subst e
      rw [hv_strip, Val.containsLoan_false_of_hasNoLoansOrBorrows hplain ℓ] at hc; cases hc
  · have hne : a ≠ A_clear.absId := Ne.symm hEq
    rw [State.stripAbs_updateAbsVals_ne Ω_l hEq] at hA_st hrel_st huniq_st
    have hA_st' : (Ω_l.stripAbs a).findAbs? A_clear.absId = some A_clear := by
      rw [State.findAbs?_stripAbs_ne Ω_l hEq, hA_clear]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absClearValue hA_st' hplain hvals
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_clear) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    have hfind_eq := State.findAbs?_updateAbsVals_ne Ω_l hne (vals' := pre ++ suf)
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq
      (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
    refine freshLoan_removeAbs_of_updateAbsVals hA_clear huniq_clear (fun w hw hc => ?_) hf
    refine ⟨w, hmem_of w hw (fun e => ?_), hc⟩
    subst e
    rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hplain ℓ'] at hc; cases hc

theorem endAbsWithLoans_comm_absDeconstructPair {Ω_l Ω'_r : State} {A_dec : RegionAbs}
    {v₀ v₁ : Val} {pre suf : List Val} {a : AbsId}
    (hA_dec : Ω_l.findAbs? A_dec.absId = some A_dec)
    (hvals : A_dec.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hplain₀ : v₀.hasNoBorrows = Bool.true)
    (hplain₁ : v₁.hasNoBorrows = Bool.true)
    (huniq_dec : Ω_l.UniqueAbsAt A_dec.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_dec.absId (pre ++ [v₀, v₁] ++ suf)) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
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
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  by_cases hEq : A_dec.absId = a
  · subst hEq
    rw [State.stripAbs_updateAbsVals_self] at hA_st hrel_st huniq_st
    have hmap : (pre ++ [v₀, v₁] ++ suf).map Val.stripLoansShr =
        pre.map Val.stripLoansShr ++ [v₀.stripLoansShr, v₁.stripLoansShr] ++ suf.map Val.stripLoansShr := by
      simp
    rw [hmap] at hA_st hrel_st huniq_st
    have hA' : (Ω_l.stripAbs A_dec.absId).findAbs?
        ({ A_dec with vals := A_dec.vals.map Val.stripLoansShr } : RegionAbs).absId =
        some { A_dec with vals := A_dec.vals.map Val.stripLoansShr } := by
      simp [State.findAbs?_stripAbs_self, hA_dec]
    have hvals' : ({ A_dec with vals := A_dec.vals.map Val.stripLoansShr } : RegionAbs).vals =
        pre.map Val.stripLoansShr ++ [.pair v₀.stripLoansShr v₁.stripLoansShr] ++
          suf.map Val.stripLoansShr := by
      simp [hvals, Val.stripLoansShr]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructPair hA' hvals'
      (by simpa using hplain₀) (by simpa using hplain₁)
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_dec) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_updateAbsVals_self hA_dec hstep hs_l ?_ ?_), hrel'⟩
    · rw [hvals]; simp [List.flatMap_append, Val.allLoansShr]
    · exact fun ℓ => hsub_gen Val.stripLoansShr ℓ
        (fun x y => by simp [Val.stripLoansShr, Val.containsLoan])
  · have hne : a ≠ A_dec.absId := Ne.symm hEq
    rw [State.stripAbs_updateAbsVals_ne Ω_l hEq] at hA_st hrel_st huniq_st
    have hA_st' : (Ω_l.stripAbs a).findAbs? A_dec.absId = some A_dec := by
      rw [State.findAbs?_stripAbs_ne Ω_l hEq, hA_dec]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructPair hA_st' hvals hplain₀ hplain₁
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_dec) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    have hfind_eq := State.findAbs?_updateAbsVals_ne Ω_l hne (vals' := pre ++ [v₀, v₁] ++ suf)
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq
      (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
    exact freshLoan_removeAbs_of_updateAbsVals hA_dec huniq_dec
      (hsub_gen id ℓ' (fun x y => by simp [Val.containsLoan])) hf

theorem endAbsWithLoans_comm_absDeconstructSum {Ω_l Ω'_r : State} {A_dec : RegionAbs}
    {w v : Val} {τ : Ty} {pre suf : List Val} {a : AbsId}
    (hA_dec : Ω_l.findAbs? A_dec.absId = some A_dec)
    (hw : w = .left v τ ∨ w = .right v τ)
    (hvals : A_dec.vals = pre ++ [w] ++ suf)
    (hplain : v.hasNoBorrows = Bool.true)
    (huniq_dec : Ω_l.UniqueAbsAt A_dec.absId)
    (hstep : IsEndAbsWithLoans a (Ω_l.updateAbsVals A_dec.absId (pre ++ [v] ++ suf)) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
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
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  by_cases hEq : A_dec.absId = a
  · subst hEq
    rw [State.stripAbs_updateAbsVals_self] at hA_st hrel_st huniq_st
    have hmap : (pre ++ [v] ++ suf).map Val.stripLoansShr =
        pre.map Val.stripLoansShr ++ [v.stripLoansShr] ++ suf.map Val.stripLoansShr := by
      simp
    rw [hmap] at hA_st hrel_st huniq_st
    have hA' : (Ω_l.stripAbs A_dec.absId).findAbs?
        ({ A_dec with vals := A_dec.vals.map Val.stripLoansShr } : RegionAbs).absId =
        some { A_dec with vals := A_dec.vals.map Val.stripLoansShr } := by
      simp [State.findAbs?_stripAbs_self, hA_dec]
    have hvals' : ({ A_dec with vals := A_dec.vals.map Val.stripLoansShr } : RegionAbs).vals =
        pre.map Val.stripLoansShr ++ [w.stripLoansShr] ++ suf.map Val.stripLoansShr := by
      simp [hvals]
    have hw' : w.stripLoansShr = .left v.stripLoansShr τ ∨ w.stripLoansShr = .right v.stripLoansShr τ := by
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructSum hA' hw' hvals'
      (by simpa using hplain)
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_dec) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_updateAbsVals_self hA_dec hstep hs_l ?_ ?_), hrel'⟩
    · rw [hvals]; rcases hw with rfl | rfl <;> simp [List.flatMap_append, Val.allLoansShr]
    · exact fun ℓ => hsub_gen Val.stripLoansShr ℓ
        (by rcases hw with rfl | rfl <;> simp [Val.stripLoansShr, Val.containsLoan])
  · have hne : a ≠ A_dec.absId := Ne.symm hEq
    rw [State.stripAbs_updateAbsVals_ne Ω_l hEq] at hA_st hrel_st huniq_st
    have hA_st' : (Ω_l.stripAbs a).findAbs? A_dec.absId = some A_dec := by
      rw [State.findAbs?_stripAbs_ne Ω_l hEq, hA_dec]
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_absDeconstructSum hA_st' hw hvals hplain
      ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq_dec) hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    have hfind_eq := State.findAbs?_updateAbsVals_ne Ω_l hne (vals' := pre ++ [v] ++ suf)
    refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq
      (fun _ _ ℓ' _ hf => ?_)), hrel'⟩
    exact freshLoan_removeAbs_of_updateAbsVals hA_dec huniq_dec
      (hsub_gen id ℓ' (by rcases hw with rfl | rfl <;> simp [Val.containsLoan])) hf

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

private theorem IsEndAbsWithLoans.stripFresh {a : AbsId} {Ω Ω' : State}
    (h : IsEndAbsWithLoans a Ω Ω') :
    ∀ A, Ω.findAbs? a = some A →
      (A.vals.flatMap Val.allLoansShr).Nodup ∧
      ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr, (Ω.stripAbs a).FreshLoan ℓ := by
  intro A hA
  cases h.to_canEndAbsWithLoans with
  | @mk A_r hA_r huniq_r _ hnodup hfresh =>
    rw [hA] at hA_r; injection hA_r with hEq; subst hEq
    exact ⟨hnodup, fun ℓ hℓ => (State.freshLoan_stripAbs_iff huniq_r hA).mpr (hfresh ℓ hℓ)⟩

private theorem Hole.UniqueAbsIn.uniqueAbsAt_of_root {Ω : State} {h : Hole} {a : AbsId}
    (huniq : h.UniqueAbsIn Ω) (heq : h.root.absId? = some a) : Ω.UniqueAbsAt a := by
  simp only [Hole.UniqueAbsIn, Hole.absId?_eq_root_absId?, heq] at huniq
  exact huniq

/-- Generic lift for steps updating a hole inside the ended abstraction `a`. -/
private theorem lift_isEndAbsWithLoans_update_in_abs {a : AbsId} {Ω_l Ω_r Ω'_l : State}
    {h : Hole} {u w : Val} {ext : List Loan}
    (hlook : Ω_l.lookup h = some u) (hupd : Ω_l.update h w = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l) (heq : h.root.absId? = some a)
    (hR : ∀ A, Ω_r.findAbs? a = some A →
      (A.vals.flatMap Val.allLoansShr).Nodup ∧
      ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr, (Ω_r.stripAbs a).FreshLoan ℓ ∧
        (w.stripLoansShr.containsLoan ℓ = Bool.false → u.stripLoansShr.containsLoan ℓ = Bool.false))
    (hs_l : IsEndAbstractionAt a (Ω_l.stripAbs a) Ω'_l)
    (hw : w.allLoansShr.Perm (ext ++ u.allLoansShr)) :
    IsEndAbsWithLoans a Ω_l Ω'_l := by
  refine isEndAbsWithLoans_of_stripAbs hs_l (fun A hA => ?_)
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

theorem endAbsWithLoans_comm_toSymbolic_in_abs {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {σ : SymId} {τ : Ty} {a : AbsId}
    (hlook : Ω_l.lookup h = some v)
    (hplain : v.isPlainVal = Bool.true)
    (hfresh : Ω_l.FreshSym σ)
    (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : v.ty = τ)
    (huniq_sym : h.UniqueAbsIn Ω_l)
    (heq : h.root.absId? = some a)
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hv_nil := Val.allLoansShr_eq_nil_of_isPlainVal hplain
  have hv_strip : v.stripLoansShr = v := Val.stripLoansShr_eq_self_of_allLoansShr_nil hv_nil
  have hlook_st := State.lookup_stripAbs_eq heq hlook
  rw [hv_strip] at hlook_st
  have hupd_st := State.update_stripAbs_eq heq hupd
  simp only [Val.stripLoansShr] at hupd_st
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_toSymbolic_in_abs hlook_st hplain
    ((State.freshSym_stripAbs Ω_l _ σ).mpr hfresh) hupd_st hsize hty
    ((Hole.uniqueAbsIn_stripAbs Ω_l _ h).mpr huniq_sym)
    (by rw [Hole.root_stripLoansShr]; exact heq) hA_st hrel_st huniq_st
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_update_in_abs (ext := []) hlook hupd huniq_sym
    heq (fun A hA => ?_) hs_l (by simp [Val.allLoansShr, hv_nil])), hrel'⟩
  obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
  refine ⟨hn, fun ℓ hℓ => ⟨hf ℓ hℓ, fun _ => ?_⟩⟩
  rw [hv_strip]; exact Val.containsLoan_false_of_isPlainVal hplain ℓ

theorem endAbsWithLoans_comm_freshSharedLoan_eq {Ω_l Ω_r Ω'_r : State} {h : Hole} {v : Val}
    {ℓ : Loan} {a : AbsId}
    (hlook : Ω_l.lookup h = some v)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l)
    (heq : h.root.absId? = some a)
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hlook_st := State.lookup_stripAbs_eq heq hlook
  have hupd_st := State.update_stripAbs_eq heq hupd
  simp only [Val.stripLoansShr] at hupd_st
  have hself := State.update_self_of_lookup_uniqueAbsIn
    ((Hole.uniqueAbsIn_stripAbs Ω_l a h).mpr huniq) hlook_st
  rw [hself] at hupd_st
  injection hupd_st with hst_eq
  have hs_r := hstep.to_canEndAbsWithLoans.to_isEndAbstractionAt_stripAbs
  rw [← hst_eq] at hs_r
  refine ⟨Ω'_r, .ofEndAbs (lift_isEndAbsWithLoans_update_in_abs (ext := [ℓ]) hlook hupd huniq
    heq (fun A hA => ?_) hs_r (by simp [Val.allLoansShr])), .refl Ω'_r⟩
  obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
  exact ⟨hn, fun ℓ' hℓ' => ⟨hf ℓ' hℓ', fun hc => by simpa [Val.stripLoansShr] using hc⟩⟩

theorem endAbsWithLoans_comm_reborrowMutBorrow_in_abs {Ω_l Ω₁ Ω'_r : State} {h : Hole}
    {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed} {a : AbsId}
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (huniq : h.UniqueAbsIn Ω_l)
    (heq : h.root.absId? = some a)
    (hstep : IsEndAbsWithLoans a (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hlook_st := State.lookup_stripAbs_eq heq hlook
  simp only [Val.stripLoansShr] at hlook_st
  have hupd_st := State.update_stripAbs_eq heq hupd
  simp only [Val.stripLoansShr] at hupd_st
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_set] at hA_st hrel_st huniq_st
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_reborrowMutBorrow_in_abs hlook_st
    (hfreshLoan.stripAbs _) hupd_st hfreshAnon (by rw [Val.stripLoansShr_sizeof]; exact hsize)
    (by simpa [stateValTy_eq] using hty)
    (by rw [Hole.root_stripLoansShr]; exact heq) hA_st hrel_st huniq_st
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_update_in_abs (ext := []) hlook hupd huniq
    heq (fun A hA => ?_) hs_l (by simp [Val.allLoansShr])), hrel'⟩
  obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
  refine ⟨hn, fun ℓ hℓ => ?_⟩
  have hf' := hf ℓ hℓ
  rw [State.stripAbs_set] at hf'
  obtain ⟨hf₁, hbm⟩ := State.FreshLoan.of_set_none_local (Ω := Ω₁.stripAbs A_st.absId) hfreshAnon hf'
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hbm
  refine ⟨hf₁, fun hc => ?_⟩
  simp only [Val.stripLoansShr, Val.containsLoan, Bool.or_eq_false_iff] at hc ⊢
  exact ⟨hbm.1, hc.2⟩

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

theorem endAbsWithLoans_comm_substLoan {Ω_l Ω'_r : State} {ℓ_new ℓ_old : Loan} {a : AbsId}
    (hfresh : Ω_l.FreshLoan ℓ_new)
    (hvalid : Ω_l.ValidSubstLoan ℓ_old)
    (hstep : IsEndAbsWithLoans a (Ω_l.substLoan ℓ_new ℓ_old) Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  obtain ⟨A_l, hA_l, huniq_l⟩ : ∃ A_l, Ω_l.findAbs? a = some A_l ∧ Ω_l.UniqueAbsAt a := by
    cases hstep.to_canEndAbsWithLoans with
    | @mk A_r hA_r huniq_r _ _ _ =>
      rw [State.findAbs?_substLoan] at hA_r
      cases hAl : Ω_l.findAbs? a with
      | none => simp [hAl] at hA_r
      | some A_l => exact ⟨A_l, rfl, (State.uniqueAbsAt_substLoan ℓ_new ℓ_old a).mp huniq_r⟩
  have hA_r : (Ω_l.substLoan ℓ_new ℓ_old).findAbs? a = some (A_l.substLoan ℓ_new ℓ_old) := by
    rw [State.findAbs?_substLoan, hA_l]; rfl
  obtain ⟨hnodup_r, hfresh_r⟩ := hstep.stripFresh _ hA_r
  have hfm : (A_l.substLoan ℓ_new ℓ_old).vals.flatMap Val.allLoansShr =
      (A_l.vals.flatMap Val.allLoansShr).map (fun l => if l == ℓ_old then ℓ_new else l) :=
    flatMap_allLoansShr_substLoan ℓ_new ℓ_old A_l.vals
  rw [hfm] at hnodup_r hfresh_r
  have hA_mem : A_l ∈ Ω_l.abs := List.mem_of_find?_eq_some hA_l
  have hnew_not : ℓ_new ∉ A_l.vals.flatMap Val.allLoansShr := by
    intro hmem
    obtain ⟨w, hw, hwl⟩ := List.mem_flatMap.mp hmem
    have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hwl)
    rw [hfresh.containsLoan_false_of_mem_abs hA_mem hw] at hc; cases hc
  have hfresh_l : ∀ ℓ ∈ A_l.vals.flatMap Val.allLoansShr, (Ω_l.stripAbs a).FreshLoan ℓ := by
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
  have hextra : ∀ A, Ω_l.findAbs? a = some A →
      (A.vals.flatMap Val.allLoansShr).Nodup ∧
      ∀ ℓ ∈ A.vals.flatMap Val.allLoansShr,
        (Ω_l.removeAbs a).FreshLoan ℓ ∧
        ∀ w ∈ A.vals.map Val.stripLoansShr, w.containsLoan ℓ = Bool.false := by
    intro A hA
    rw [hA_l] at hA; injection hA with hEq; subst hEq
    exact ⟨FromMathlib.List.Nodup.of_map _ hnodup_r,
      fun ℓ hℓ => (State.freshLoan_stripAbs_iff huniq_l hA_l).mp (hfresh_l ℓ hℓ)⟩
  by_cases hmem_old : ℓ_old ∈ A_l.vals.flatMap Val.allLoansShr
  · have hself : (Ω_l.stripAbs a).substLoan ℓ_new ℓ_old = Ω_l.stripAbs a :=
      State.substLoan_eq_self_of_freshLoan (hfresh_l ℓ_old hmem_old)
    have hs := hstep.to_canEndAbsWithLoans.to_isEndAbstractionAt_stripAbs
    rw [State.stripAbs_substLoan, hself] at hs
    exact ⟨Ω'_r, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs hextra), .refl Ω'_r⟩
  · have hvalid' := State.validSubstLoan_stripAbs huniq_l hA_l hmem_old hvalid
    obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
    rw [State.stripAbs_substLoan] at hA_st hrel_st huniq_st
    obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_substLoan (hfresh.stripAbs a) hvalid'
      hA_st hrel_st huniq_st
    rw [hId_st] at hs_l
    exact ⟨Ω'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l hextra), hrel'⟩

/-! ## Step C: `RewriteBorrowShr` Across `stripAbs` and `splitSharedLoan` -/

private theorem IsEndAbstractionAt.uniqueAbsAt {a : AbsId} {Ω Ω' : State}
    (h : IsEndAbstractionAt a Ω Ω') : Ω.UniqueAbsAt a := by
  cases h with
  | step _ _ huniq hId => exact hId ▸ huniq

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

theorem endAbsWithLoans_comm_reborrowSharedBorrow_ne {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar}
    (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hne : a ≠ absId)
    (hstep : IsEndAbsWithLoans a
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
      Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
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
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne)] at hA_st hrel_st huniq_st
  have hloan_st : (Ω_l.stripAbs A_st.absId).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_stripAbs_ne Ω_l hne_root, hloan]
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_reborrowSharedBorrow hloan_st
    (hpart.mono_freshSym (fun σ hσ => (State.freshSym_stripAbs _ _ σ).mpr hσ))
    (hfreshLoan.stripAbs _) ((State.freshAbsId_stripAbs _ _ _).mpr hfreshAbs)
    (State.update_stripAbs_ne hne_root hupd) (hrew.stripAbs _) hnodupInner
    (fun Ω_c hc ℓ' hℓ' => hnoOuter_stripAbs_ne hloan hne_root
      (fun Ω_c' hc' => huniqInner Ω_c' hc' ℓ' hℓ') Ω_c hc)
    (huniq.stripAbs_ne hne_root)
    (fun p hp => (hfreshSplits p hp).stripAbs _) hneSplits hnodupSplits (hrewSplits.stripAbs _)
    hA_st hrel_st huniq_st
  have hfind_eq : Ω₁.findAbs? A_st.absId = Ω_l.findAbs? A_st.absId :=
    State.findAbs?_of_update_ne_root_absId hne_root hupd
  have huniqA_l : Ω_l.UniqueAbsAt A_st.absId :=
    (State.uniqueAbsAt_stripAbs Ω_l _ _).mp hs_l.uniqueAbsAt
  have hlook₁_st : (Ω₁.stripAbs A_st.absId).lookup h_loan = some (.loanShr ℓ₀ v_keep) := by
    rw [State.lookup_stripAbs_ne Ω₁ hne_root, hlook₁]
  refine ⟨Ω'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l (fun A hA => ?_)), hrel'⟩
  obtain ⟨A_m, hA_m, hperm₁⟩ := hrew.findAbs?_perm _ (hfind_eq.trans hA)
  obtain ⟨A₂, hA₂, hperm₂⟩ := hrewSplits.findAbs?_perm _ hA_m
  have hperm := hperm₁.trans hperm₂
  obtain ⟨hn, hf⟩ := hstep.stripFresh A₂ (hfind_push A₂ hA₂)
  refine ⟨hperm.nodup_iff.mpr hn, fun ℓ hℓ => ?_⟩
  obtain ⟨hfr, hne0, hvf⟩ := hextract ℓ (hf ℓ (hperm.subset hℓ))
  have hne_splits : ∀ p ∈ splits, ℓ ≠ p.1 := by
    intro p hp heq
    subst heq
    rcases hpart.split_fst_containsLoanShr hp with hvk_c | hvf_c
    · have hc₁ : (Ω₁.stripAbs A_st.absId).containsLoanShr p.1 :=
        State.containsLoanShr_of_lookup_val hlook₁_st (by simp [Val.containsLoanShr, hvk_c])
      have hc_r : (Ω_r.stripAbs A_st.absId).containsLoanShr p.1 :=
        (hrewSplits.stripAbs _).containsLoanShr_of ((hrew.stripAbs _).containsLoanShr_of hc₁)
      exact hfr (State.containsLoan_of_containsLoanShr hc_r)
    · have hc_f := Val.containsLoan_of_containsLoanShr hvf_c
      rw [hvf] at hc_f; cases hc_f
  have hf₂ := hrewSplits.freshLoan_stripAbs_back hne_splits hfr
  have hf₁ := hrew.freshLoan_stripAbs_back hne0 hf₂
  have hvk := hf₁.containsLoan_false_of_lookup hlook₁_st
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hvk
  have hv : v.containsLoan ℓ = Bool.false := by
    cases hc : v.containsLoan ℓ with
    | false => rfl
    | true =>
      rcases hpart.containsLoan_split hc with h | h
      · rw [hvk.2] at h; cases h
      · rw [hvf] at h; cases h
  have hf_l := State.FreshLoan.stripAbs_of_update hloan hupd huniq (fun h => absurd h hne_root)
    (fun _ => by simp only [Val.containsLoan, Bool.or_eq_false_iff]; exact ⟨hvk.1, hv⟩) hf₁
  exact (State.freshLoan_stripAbs_iff huniqA_l hA).mp hf_l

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

theorem endAbsWithLoans_comm_reborrowSharedLoan_ne {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State}
    {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId a : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr,
        ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hne : a ≠ absId)
    (hstep : IsEndAbsWithLoans a
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
      Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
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
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne)] at hA_st hrel_st huniq_st
  have hlook_st : (Ω_l.stripAbs A_st.absId).lookup h_loan = some (.loanShr ℓ₀ v) := by
    rw [State.lookup_stripAbs_ne Ω_l hne_root, hlook]
  have hnoMut_st : Ω₁.stripAbs A_st.absId = Ω₂.stripAbs A_st.absId ∨
      (¬ (Ω₂.stripAbs A_st.absId).containsBorrowShrRes ℓ₀ →
        (Ω₂.stripAbs A_st.absId).FreshLoan ℓ₀) := by
    rcases hnoMut with hEq | himp
    · exact Or.inl (hEq ▸ rfl)
    · exact Or.inr fun hnb =>
        (himp (fun hb => hnb ((State.containsBorrowShrRes_stripAbs _ _ _).mpr hb))).stripAbs _
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_reborrowSharedLoan hlook_st
    (hpart.mono_freshSym (fun σ hσ => (State.freshSym_stripAbs _ _ σ).mpr hσ))
    (hfreshLoan.stripAbs _) ((State.freshAbsId_stripAbs _ _ _).mpr hfreshAbs)
    (State.update_stripAbs_ne hne_root hupd)
    (fun hc => hnoLoanShr (State.containsLoanShr_of_stripAbs hc))
    (hrew.stripAbs _) hnoMut_st hnodupInner
    (fun Ω_c hc ℓ' hℓ' => hnoOuter_stripAbs_ne hlook hne_root
      (fun Ω_c' hc' => huniqInner Ω_c' hc' ℓ' hℓ') Ω_c hc)
    (huniq.stripAbs_ne hne_root)
    (fun p hp => (hfreshSplits p hp).stripAbs _) hneSplits hnodupSplits (hrewSplits.stripAbs _)
    hA_st hrel_st huniq_st
  have hfind_eq : Ω₁.findAbs? A_st.absId = Ω_l.findAbs? A_st.absId :=
    State.findAbs?_of_update_ne_root_absId hne_root hupd
  have huniqA_l : Ω_l.UniqueAbsAt A_st.absId :=
    (State.uniqueAbsAt_stripAbs Ω_l _ _).mp hs_l.uniqueAbsAt
  have hlook₁_st : (Ω₁.stripAbs A_st.absId).lookup h_loan = some (.loanShr ℓ₁ v_fresh) := by
    rw [State.lookup_stripAbs_ne Ω₁ hne_root, hlook₁]
  refine ⟨Ω'_l, .ofEndAbs (isEndAbsWithLoans_of_stripAbs hs_l (fun A hA => ?_)), hrel'⟩
  obtain ⟨A_m, hA_m, hperm₁⟩ := hrew.findAbs?_perm _ (hfind_eq.trans hA)
  obtain ⟨A₃, hA₃, hperm₂⟩ := hrewSplits.findAbs?_perm _ hA_m
  have hperm := hperm₁.trans hperm₂
  obtain ⟨hn, hf⟩ := hstep.stripFresh A₃ (hfind_push A₃ hA₃)
  refine ⟨hperm.nodup_iff.mpr hn, fun ℓ hℓ => ?_⟩
  obtain ⟨hfr, _, hne0, hvk⟩ := hextract ℓ (hf ℓ (hperm.subset hℓ))
  have hne_splits : ∀ p ∈ splits, ℓ ≠ p.1 := by
    intro p hp heq
    subst heq
    rcases hpart.split_fst_containsLoanShr hp with hvk_c | hvf_c
    · have hc_k := Val.containsLoan_of_containsLoanShr hvk_c
      rw [hvk] at hc_k; cases hc_k
    · have hc₁ : (Ω₁.stripAbs A_st.absId).containsLoanShr p.1 :=
        State.containsLoanShr_of_lookup_val hlook₁_st (by simp [Val.containsLoanShr, hvf_c])
      have hc_r : (Ω₃.stripAbs A_st.absId).containsLoanShr p.1 :=
        (hrewSplits.stripAbs _).containsLoanShr_of ((hrew.stripAbs _).containsLoanShr_of hc₁)
      exact hfr (State.containsLoan_of_containsLoanShr hc_r)
  have hf₂ := hrewSplits.freshLoan_stripAbs_back hne_splits hfr
  have hf₁ := hrew.freshLoan_stripAbs_back hne0 hf₂
  have hvf := hf₁.containsLoan_false_of_lookup hlook₁_st
  simp only [Val.containsLoan, Bool.or_eq_false_iff] at hvf
  have hv : v.containsLoan ℓ = Bool.false := by
    cases hc : v.containsLoan ℓ with
    | false => rfl
    | true =>
      rcases hpart.containsLoan_split hc with h | h
      · rw [hvk] at h; cases h
      · rw [hvf.2] at h; cases h
  have hf_l := State.FreshLoan.stripAbs_of_update hlook hupd huniq (fun h => absurd h hne_root)
    (fun _ => by
      simp only [Val.containsLoan, Bool.or_eq_false_iff]
      exact ⟨by simpa using hne0, hv⟩) hf₁
  exact (State.freshLoan_stripAbs_iff huniqA_l hA).mp hf_l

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

theorem endAbsWithLoans_comm_mergeAbs_ne {Ω_l Ω'_r : State} {A₀ A₁ A_m : RegionAbs} {a : AbsId}
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A_m)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_m.absId)
    (hnoDupShr : ∀ ℓ : Loan,
      A₁.containsBorrowShrRes ℓ = Bool.true → A_m.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan,
      A₀.containsLoanMut ℓ = Bool.true → A_m.containsLoanMut ℓ = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A_m.containsLoan ℓ = Bool.false)
    (hne_m : a ≠ A_m.absId)
    (hstep : IsEndAbsWithLoans a (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m) Ω'_r) :
    ∃ Ω'_l, IsEndAbsWithLoans a Ω_l Ω'_l ∧ StateRelM 1 Ω'_l Ω'_r := by
  have hfind_push : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).findAbs? a =
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).findAbs? a :=
    State.findAbs?_pushAbs_ne _ hne_m
  obtain ⟨A, hA_r⟩ : ∃ A, (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).findAbs? a = some A := by
    cases hstep.to_canEndAbsWithLoans with
    | @mk A hA _ _ _ _ => exact ⟨A, hA⟩
  have hA_rem : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).findAbs? a = some A := hfind_push ▸ hA_r
  have hne₁ : a ≠ A₁.absId := fun hEq => by
    rw [hEq, State.findAbs?_removeAbs_self] at hA_rem; cases hA_rem
  have hne₀ : a ≠ A₀.absId := fun hEq => by
    rw [State.findAbs?_removeAbs_ne _ hne₁, hEq, State.findAbs?_removeAbs_self] at hA_rem
    cases hA_rem
  have hA_l : Ω_l.findAbs? a = some A := by
    rwa [State.findAbs?_removeAbs_ne _ hne₁, State.findAbs?_removeAbs_ne _ hne₀] at hA_rem
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  rw [State.stripAbs_pushAbs_ne _ (Ne.symm hne_m), State.stripAbs_removeAbs_comm,
    State.stripAbs_removeAbs_comm] at hA_st hrel_st huniq_st
  have hcomm : ((Ω_l.stripAbs A_st.absId).removeAbs A₀.absId).removeAbs A₁.absId =
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).stripAbs A_st.absId := by
    rw [State.stripAbs_removeAbs_comm, State.stripAbs_removeAbs_comm]
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endAbstraction_comm_mergeAbs_ne
    (by rw [State.findAbs?_stripAbs_ne Ω_l (Ne.symm hne₀), hA₀])
    (by rw [State.findAbs?_stripAbs_ne Ω_l (Ne.symm hne₁), hA₁]) hne hmerge
    ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq₀)
    ((State.uniqueAbsAt_stripAbs Ω_l _ _).mpr huniq₁)
    (by rw [hcomm]; exact (State.freshAbsId_stripAbs _ _ _).mpr hfreshAbs)
    (fun ℓ h₁ h₂ hc => hnoDupShr ℓ h₁ h₂ (State.containsLoanShr_of_stripAbs (hcomm ▸ hc)))
    (fun ℓ h₁ h₂ => by
      obtain ⟨hf, hc⟩ := hnoDupMut ℓ h₁ h₂
      exact ⟨hcomm ▸ hf.stripAbs _, hc⟩)
    hne_m hA_st hrel_st huniq_st
  refine ⟨Ω'_l, lift_isEndAbsWithLoans_unchanged hstep hs_l (hfind_push.trans
    (by rw [State.findAbs?_removeAbs_ne _ hne₁, State.findAbs?_removeAbs_ne _ hne₀]))
    (fun A' hA' ℓ hℓ hf => ?_), hrel'⟩
  rw [hA_l] at hA'; injection hA' with hEq; subst hEq
  have hA_rem_mem : A ∈ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs :=
    List.mem_of_find?_eq_some hA_rem
  have hnotFresh_rem : ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ := by
    intro hfr
    obtain ⟨w, hw, hwl⟩ := List.mem_flatMap.mp hℓ
    have hc := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hwl)
    rw [hfr.containsLoan_false_of_mem_abs hA_rem_mem hw] at hc; cases hc
  have hAm_mem : A_m ∈ ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_m).removeAbs
      A_st.absId).abs := by
    rw [State.removeAbs_pushAbs_ne _ (Ne.symm hne_m)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hAm_false : A_m.containsLoan ℓ = Bool.false := by
    cases hc : A_m.containsLoan ℓ with
    | false => rfl
    | true => exact absurd (Or.inr ⟨A_m, hAm_mem, hc⟩) hf
  have hlost : ∀ w ∈ A₀.vals ++ A₁.vals, w.containsLoan ℓ = Bool.false := by
    intro w hw
    cases hc : w.containsLoan ℓ with
    | false => rfl
    | true =>
      exfalso
      rcases hmerge.containsLoan_cases w hw hc with h | h
      · rw [hAm_false] at h; cases h
      · cases hm : A_m.containsLoanMut ℓ with
        | true =>
          have := RegionAbs.containsLoan_of_containsLoanMut hm
          rw [hAm_false] at this; cases this
        | false => exact hnotFresh_rem (hnoDupMut ℓ h hm).1
  rintro (h | ⟨B, hB, hc⟩)
  · exact hf (Or.inl h)
  · obtain ⟨hB_mem, hBa⟩ := List.mem_filter.mp hB
    by_cases hB0 : B.absId = A₀.absId
    · have hEq := eq_of_findAbs?_local huniq₀ hA₀ B hB_mem hB0
      subst hEq
      obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
      rw [hlost w (List.mem_append_left _ hw)] at hwc; cases hwc
    · by_cases hB1 : B.absId = A₁.absId
      · have hEq := eq_of_findAbs?_local huniq₁ hA₁ B hB_mem hB1
        subst hEq
        obtain ⟨w, hw, hwc⟩ := List.any_eq_true.mp hc
        rw [hlost w (List.mem_append_right _ hw)] at hwc; cases hwc
      · refine hf (Or.inr ⟨B, ?_, hc⟩)
        rw [State.removeAbs_pushAbs_ne _ (Ne.symm hne_m)]
        refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, hBa⟩)
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB_mem, bne_iff_ne.mpr hB0⟩,
          bne_iff_ne.mpr hB1⟩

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

theorem AtMostOneEndAbsSeq.toReorg {Ω Ω' : State}
    (h : AtMostOneEndAbsSeq Ω Ω') : Reorg .llbcPlus Ω Ω' :=
  h.toEndAbsOrLoanSeq.toReorg

private theorem endAbsWithLoans_comm_update_ne_congr {Ω_l Ω_r Ω'_r : State} {h : Hole} {u w : Val}
    {a : AbsId}
    (hlook : Ω_l.lookup h = some u) (hupd : Ω_l.update h w = some Ω_r)
    (huniq : h.UniqueAbsIn Ω_l) (hne : h.root.absId? ≠ some a)
    (hloan_eq : ∀ ℓ, u.containsLoan ℓ = w.containsLoan ℓ)
    (hstep_rel : ∀ {Ω'_l Ω'_min : State},
      Ω'_l.lookup h = some u → Ω'_l.update h w = some Ω'_min → h.UniqueAbsIn Ω'_l →
      StateRelM 0 Ω'_l Ω'_min)
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hlook_st : (Ω_l.stripAbs a).lookup h = some u := by
    rw [State.lookup_stripAbs_ne Ω_l hne, hlook]
  have hupd_st : (Ω_l.stripAbs a).update h w = some (Ω_r.stripAbs a) :=
    State.update_stripAbs_ne hne hupd
  obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
  subst hId_st
  have hA_l : (Ω_l.stripAbs A_st.absId).findAbs? A_st.absId = some A_st := by
    rwa [State.findAbs?_of_update_ne_root_absId hne hupd_st] at hA_st
  have huniqA_l : (Ω_l.stripAbs A_st.absId).UniqueAbsAt A_st.absId :=
    State.uniqueAbsAt_of_update_inv hupd_st huniq_st
  let bound := ((Ω_l.stripAbs A_st.absId).removeAbs A_st.absId).maxSym
  obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_st bound
  have hlook_rem : ((Ω_l.stripAbs A_st.absId).removeAbs A_st.absId).lookup h = some u := by
    rw [State.lookup_removeAbs_ne_root _ hne, hlook_st]
  have hupd_rem : ((Ω_l.stripAbs A_st.absId).removeAbs A_st.absId).update h w =
      some ((Ω_r.stripAbs A_st.absId).removeAbs A_st.absId) :=
    State.update_removeAbs_ne_root hne hupd_st
  obtain ⟨Ω'_l, hmin_l, hlook_l', hupd_l'⟩ :=
    hmin.pullback_update_borrow hlook_rem hupd_rem (fun _ hgt _ => State.freshSym_of_maxSym_lt hgt)
  have huniq_l' : h.UniqueAbsIn Ω'_l :=
    (hmin_l.uniqueAbsIn_iff h).mpr ((huniq.stripAbs_ne hne).removeAbs A_st.absId)
  have hs_l : IsEndAbstractionAt A_st.absId (Ω_l.stripAbs A_st.absId) Ω'_l :=
    .step hA_l hmin_l.to_releaseAbsVals huniqA_l
  have hfind_eq := State.findAbs?_of_update_ne_root_absId hne hupd
  refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_unchanged hstep hs_l hfind_eq
    (fun _ _ ℓ' _ hf => ?_)), (hstep_rel hlook_l' hupd_l' huniq_l').trans₀ hrel_min⟩
  have hlook_r_rem : (Ω_r.removeAbs A_st.absId).lookup h = some w := by
    rw [State.lookup_removeAbs_ne_root Ω_r hne, State.lookup_of_update hupd]
  exact State.FreshLoan.of_update_removeAbs_ne hlook hupd huniq hne
    (hloan_eq ℓ' ▸ hf.containsLoan_false_of_lookup hlook_r_rem) hf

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

private theorem releaseAbsVals_of_set_update_bot {Ω₀ Ω' : State} {vals : List Val} {idx : Nat}
    {w_l w_r : Val} {vh : ValHole} {τ₁ τ₂ : Ty}
    (hget : vals[idx]? = some w_l)
    (hlook : w_l.lookup vh = some (.bot τ₁))
    (hupd : w_l.update vh (.bot τ₂) = some w_r)
    (hrel : ReleaseAbsVals Ω₀ (vals.set idx w_r) Ω') :
    ReleaseAbsVals Ω₀ vals Ω' := by
  induction vals generalizing Ω₀ idx with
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

private theorem endAbsWithLoans_comm_botCongr {Ω_l Ω_r Ω'_r : State} {h : Hole} {τ₁ τ₂ : Ty}
    {a : AbsId}
    (hlook : Ω_l.lookup h = some (.bot τ₁)) (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
    (hty : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  by_cases heq : h.root.absId? = some a
  · have hlook_st := State.lookup_stripAbs_eq heq hlook
    have hupd_st := State.update_stripAbs_eq heq hupd
    simp only [Val.stripLoansShr] at hlook_st hupd_st
    obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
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
      cases hlook₀ : (Ω_l.stripAbs A_st.absId).lookup (.abs A_st.absId idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook_st; contradiction
      | some w_l =>
        rw [State.lookup_append hlook₀] at hlook_st
        obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd_st
        simp only [State.lookup] at hlook₀; simp only [State.update] at hupd₀
        cases hA_l : (Ω_l.stripAbs A_st.absId).findAbs? A_st.absId with
        | none => simp [hA_l] at hlook₀
        | some A_l =>
          simp only [hA_l] at hlook₀ hupd₀
          have hlt : idx < A_l.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          rw [← hupd₀] at hA_st hrel_st
          have hId_l : A_l.absId = A_st.absId :=
            eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A_st.absId) hA_l)
          have hA_eq : A_st = { A_l with vals := A_l.vals.set idx w_r } := by
            rw [findAbs?_updateAbsVals_eq hA_l (A_l.vals.set idx w_r)] at hA_st
            exact (Option.some.inj hA_st).symm
          rw [State.removeAbs_updateAbsVals_self, hA_eq] at hrel_st
          have huniqA_l := State.uniqueAbsAt_of_update_inv (h_eq ▸ hupd_st) huniq_st
          have hs_l : IsEndAbstractionAt A_st.absId (Ω_l.stripAbs A_st.absId) Ω'_r :=
            hId_l ▸ .step (hId_l ▸ hA_l) (releaseAbsVals_of_set_update_bot hlook₀ hlook_st hw_upd hrel_st)
              (hId_l ▸ huniqA_l)
          refine ⟨Ω'_r, .ofEndAbs (lift_isEndAbsWithLoans_update_in_abs (ext := []) hlook hupd huniq
            heq (fun A hA => ?_) hs_l (by simp [Val.allLoansShr])), .refl Ω'_r⟩
          obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
          exact ⟨hn, fun ℓ hℓ => ⟨hf ℓ hℓ, fun _ => rfl⟩⟩
  · exact endAbsWithLoans_comm_update_ne_congr hlook hupd huniq heq (fun _ => rfl)
      (fun hl hu hq => .botCongr hl hu hty hq) hstep

private theorem releaseAbsValsMin_of_set_borrowShr_ty {bound : Nat} {Ω₀ Ω₁' : State}
    {vals : List Val} {idx : Nat} {ℓ : Loan} {τ₁ τ₂ : Ty}
    (hget : vals[idx]? = some (.borrowShr ℓ τ₁))
    (hmin : ReleaseAbsValsMin bound Ω₀ (vals.set idx (.borrowShr ℓ τ₂)) Ω₁') :
    ∃ Ω₀' u',
      ReleaseAbsValsMin bound Ω₀ vals Ω₀' ∧
      Ω₀'.lookup (.id (.unnamed u')) = some (.borrowShr ℓ τ₁) ∧
      Ω₀'.update (.id (.unnamed u')) (.borrowShr ℓ τ₂) = some Ω₁' := by
  induction vals generalizing idx Ω₀ with
  | nil => simp at hget
  | cons hd tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.set_cons_zero] at hmin
      cases hmin with
      | plain hp _ => simp [Val.hasNoLoansOrBorrows] at hp
      | @sharedBorrow _ _ _ _ _ u' hgt hfresh hrest =>
        obtain ⟨hrest₀, hget₁'⟩ := hrest.set_some_comm (w₂ := .borrowShr ℓ τ₁) (fun _ => rfl)
        refine ⟨Ω₁'.set (.unnamed u') (.borrowShr ℓ τ₁), u',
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
        obtain ⟨Ω₀', u', hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', .plain hp hrel₀, hlook', hupd'⟩
      | sharedBorrow hgt hfresh hrest =>
        obtain ⟨Ω₀', u', hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', .sharedBorrow hgt hfresh hrel₀, hlook', hupd'⟩
      | mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrest hsize hty hv' =>
        obtain ⟨Ω₀', u', hrel₀, hlook', hupd'⟩ := ih hget hrest
        exact ⟨Ω₀', u', .mutBorrow hgtAnon hgtSym hfreshAnon hfreshSym hrel₀ hsize hty hv', hlook', hupd'⟩

private theorem endAbsWithLoans_comm_borrowCongr {Ω_l Ω_r Ω'_r : State} {h : Hole} {ℓ : Loan}
    {τ₁ τ₂ : Ty} {v₁ v₂ : Val} {a : AbsId}
    (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
          (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
    (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
    (hty : EqUpToRegions τ₁ τ₂) (huniq : h.UniqueAbsIn Ω_l)
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hloan_eq : ∀ ℓ', v₁.containsLoan ℓ' = v₂.containsLoan ℓ' := by
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact fun _ => rfl
  by_cases heq : h.root.absId? = some a
  · have hlook_st := State.lookup_stripAbs_eq heq hlook
    have hupd_st := State.update_stripAbs_eq heq hupd
    obtain ⟨A_st, hA_st, hrel_st, huniq_st, hId_st⟩ := hstep.stripAbs_step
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
      cases hlook₀ : (Ω_l.stripAbs A_st.absId).lookup (.abs A_st.absId idx) with
      | none => rw [State.lookup_append_none hlook₀] at hlook_st; contradiction
      | some w_l =>
        rw [State.lookup_append hlook₀] at hlook_st
        obtain ⟨w_r, hw_upd, hupd₀⟩ := State.update_append_inv hlook₀ vh hupd_st
        have hlook_wr := Val.lookup_of_update hw_upd
        simp only [State.lookup] at hlook₀; simp only [State.update] at hupd₀
        cases hA_l : (Ω_l.stripAbs A_st.absId).findAbs? A_st.absId with
        | none => simp [hA_l] at hlook₀
        | some A_l =>
          simp only [hA_l] at hlook₀ hupd₀
          have hlt : idx < A_l.vals.length := (List.getElem?_eq_some_iff.mp hlook₀).1
          simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd₀
          rw [← hupd₀] at hA_st hrel_st
          have hId_l : A_l.absId = A_st.absId :=
            eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A_st.absId) hA_l)
          have hA_eq : A_st = { A_l with vals := A_l.vals.set idx w_r } := by
            rw [findAbs?_updateAbsVals_eq hA_l (A_l.vals.set idx w_r)] at hA_st
            exact (Option.some.inj hA_st).symm
          have hwr_mem : w_r ∈ A_st.vals := by
            rw [hA_eq]; exact List.mem_of_getElem? (by rw [List.getElem?_set_self hlt])
          rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [Val.stripLoansShr] at hlook_st hw_upd hlook_wr
            have hvh_here := ReleaseAbsVals.valHole_eq_here_of_lookup_borrowShr hrel_st hwr_mem hlook_wr
            subst hvh_here
            simp only [Val.lookup, Option.some.injEq] at hlook_st
            simp only [Val.update, Option.some.injEq] at hw_upd
            subst hlook_st; subst hw_upd
            rw [State.removeAbs_updateAbsVals_self, hA_eq] at hrel_st
            obtain ⟨Ω'_min, hmin, hrel_min⟩ := ReleaseAbsVals.exists_min_rel_m hrel_st 0
            obtain ⟨Ω'_l, u', hmin_l, hlook_u', hupd_u'⟩ :=
              releaseAbsValsMin_of_set_borrowShr_ty hlook₀ hmin
            have huniqA_l := State.uniqueAbsAt_of_update_inv (h_eq ▸ hupd_st) huniq_st
            have hs_l : IsEndAbstractionAt A_st.absId (Ω_l.stripAbs A_st.absId) Ω'_l :=
              hId_l ▸ .step (hId_l ▸ hA_l) hmin_l.to_releaseAbsVals (hId_l ▸ huniqA_l)
            refine ⟨Ω'_l, .ofEndAbs (lift_isEndAbsWithLoans_update_in_abs (ext := []) hlook hupd huniq
              heq (fun A hA => ?_) hs_l (by simp [Val.allLoansShr])),
              (StateRelM.borrowCongr (Or.inl ⟨rfl, rfl⟩) hlook_u' hupd_u' hty trivial).trans₀ hrel_min⟩
            obtain ⟨hn, hf⟩ := hstep.stripFresh A hA
            exact ⟨hn, fun ℓ' hℓ' => ⟨hf ℓ' hℓ', fun hc => hc⟩⟩
          · simp only [Val.stripLoansShr] at hlook_wr
            exact False.elim (ReleaseAbsVals.not_lookup_borrowRes hrel_st hwr_mem hlook_wr)
  · exact endAbsWithLoans_comm_update_ne_congr hlook hupd huniq heq hloan_eq
      (fun hl hu hq => .borrowCongr hv hl hu hty hq) hstep

/-- Commute a single `IsEndAbsWithLoans` step across a `mergeAbs`-free `StateRelM 0`. -/
theorem endAbsWithLoans_comm_stateRelM_zero {m : Nat} {Ω_l Ω_r : State}
    (hrel : StateRelM m Ω_l Ω_r) (hm : m = 0) (hΩ_l : Ω_l.WF) {a : AbsId} {Ω'_r : State}
    (hstep : IsEndAbsWithLoans a Ω_r Ω'_r) :
    ∃ Ω'_l, AtMostOneEndAbsSeq Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  induction hrel generalizing a Ω'_r with
  | refl Ω => exact ⟨Ω'_r, .ofEndAbs hstep, .refl _⟩
  | @trans m₁ m₂ Ω₀ Ω₁ Ω₂ h₁ h₂ ih₁ ih₂ =>
    have hm₁ : m₁ = 0 := by omega
    have hm₂ : m₂ = 0 := by omega
    subst hm₁ hm₂
    have hΩ₁ : Ω₁.WF := h₁.preserves_wf hΩ_l
    obtain ⟨X, hx, hrelX⟩ := ih₂ rfl hΩ₁ hstep
    cases hx with
    | post hp =>
      obtain ⟨Y, hp', hrelY⟩ := PostEndAbsSeq.comm_stateRelM hΩ_l h₁ hp
      exact ⟨Y, .post hp', StateRelM.trans₀ hrelY hrelX⟩
    | oneAbs hb hp =>
      obtain ⟨Z, hz, hrelZ⟩ := ih₁ rfl hΩ_l hb
      have hΩZ : Z.WF := Reorg.preserves_wf hΩ_l hz.toReorg
      obtain ⟨W, hpW, hrelW⟩ := PostEndAbsSeq.comm_stateRelM hΩZ hrelZ hp
      exact ⟨W, hz.appendPost hpW, StateRelM.trans₀ hrelW hrelX⟩
  | @toSymbolic _ _ h _ _ _ hlook hplain hfresh hupd hsize hty huniq =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_toSymbolic_in_abs hlook hplain hfresh hupd hsize hty huniq heq hstep
    · exact endAbsWithLoans_comm_toSymbolic_ne hlook hplain hfresh hupd hsize hty huniq heq hstep
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty =>
    exact endAbsWithLoans_comm_moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize
      hnotBot hty hstep
  | @toAbs _ _ _ As hlook htoAbs hnodup hfresh =>
    by_cases hne : ∀ B ∈ As, B.absId ≠ a
    · exact endAbsWithLoans_comm_toAbs_not_mem hlook htoAbs hnodup hfresh hne hstep
    · exact endAbsWithLoans_comm_toAbs_mem hlook htoAbs hnodup hfresh hne (hΩ_l.envIsEnvVal _ _ hlook) hstep
  | mergeAbs => exact absurd hm (by decide)
  | clearAbs hA hempty huniq => exact endAbsWithLoans_comm_clearAbs hA hempty huniq hstep
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty =>
    exact endAbsWithLoans_comm_freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr
      hnotInAbs hty hstep
  | @freshSharedLoan _ _ h _ _ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_freshSharedLoan_eq hlook hupd huniq heq hstep
    · exact endAbsWithLoans_comm_freshSharedLoan_ne hlook hfreshLoan hupd hnotLoanShr huniq
        hnotStepShr hcan heq hstep
  | @reborrowMutBorrow _ _ h _ _ _ _ _ hlook hfreshLoan hupd hfreshAnon hsize huniq hty =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_reborrowMutBorrow_in_abs hlook hfreshLoan hupd hfreshAnon hsize
        hty huniq heq hstep
    · exact endAbsWithLoans_comm_reborrowMutBorrow_ne hlook hfreshLoan hupd hfreshAnon hsize huniq
        hty heq hstep
  | freshSharedBorrow hlook hfreshAnon hty =>
    exact endAbsWithLoans_comm_freshSharedBorrow hlook hfreshAnon hty hstep
  | @reborrowSharedLoan _ _ _ _ _ _ _ _ _ _ _ absId _ hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr
      hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    by_cases hEq : a = absId
    · obtain ⟨Ω'_l, hseq, hrel'⟩ := endAbsWithLoans_comm_reborrowSharedLoan_eq hΩ_l
        (borrowShr_lookup_hasLoan hΩ_l) hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
      exact ⟨Ω'_l, .post hseq.toPostEndAbsSeq, hrel'⟩
    · exact endAbsWithLoans_comm_reborrowSharedLoan_ne hlook hpart hfreshLoan hfreshAbs hupd
        hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq
        hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
  | @absEndSharedLoan _ _ h _ _ hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    by_cases heq : h.root.absId? = some a
    · exact endAbsWithLoans_comm_absEndSharedLoan_eq heq hlook hnoBor hupd hfreshLoan huniq hstep
    · exact endAbsWithLoans_comm_absEndSharedLoan_ne hinAbs hlook hnoBor hupd hfreshLoan huniq heq
        hstep
  | @absEndDupSharedBorrow _ A _ _ _ _ _ hA hvals hloan huniq =>
    by_cases hEq : a = A.absId
    · exact endAbsWithLoans_comm_absEndDupSharedBorrow_eq hA hvals hloan huniq hEq hstep
    · exact endAbsWithLoans_comm_absEndDupSharedBorrow_ne hA hvals hloan huniq hEq hstep
  | @reborrowSharedBorrow _ _ _ _ _ _ _ _ _ _ _ absId _ hloan hpart hfreshLoan hfreshAbs hupd hrew
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    by_cases hEq : a = absId
    · obtain ⟨Ω'_l, hseq, hrel'⟩ := endAbsWithLoans_comm_reborrowSharedBorrow_eq hΩ_l
        (borrowShr_lookup_hasLoan hΩ_l) hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner
        huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
      exact ⟨Ω'_l, .post hseq.toPostEndAbsSeq, hrel'⟩
    · exact endAbsWithLoans_comm_reborrowSharedBorrow_ne hloan hpart hfreshLoan hfreshAbs hupd hrew
        hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hEq hstep
  | absClearValue hA hplain hvals huniq =>
    exact endAbsWithLoans_comm_absClearValue hA hplain hvals huniq hstep
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact endAbsWithLoans_comm_absDeconstructPair hA hvals hplain₀ hplain₁ huniq hstep
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact endAbsWithLoans_comm_absDeconstructSum hA hw hvals hplain huniq hstep
  | anonValue hfreshAnon hclear => exact endAbsWithLoans_comm_anonValue hfreshAnon hclear hstep
  | absPerm hA hperm huniq => exact endAbsWithLoans_comm_absPerm hA hperm huniq hstep
  | substLoan hfresh hvalid => exact endAbsWithLoans_comm_substLoan hfresh hvalid hstep
  | botCongr hlook hupd hty huniq => exact endAbsWithLoans_comm_botCongr hlook hupd hty huniq hstep
  | borrowCongr hv hlook hupd hty huniq =>
    exact endAbsWithLoans_comm_borrowCongr hv hlook hupd hty huniq hstep

/-- A single `Le-MergeAbs` step. -/
inductive MergeAbsStep : State → State → Prop where
  | mk {Ω_l : State} {A₀ A₁ A : RegionAbs}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbs A₀ A₁ A)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false) :
      MergeAbsStep Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)

theorem MergeAbsStep.toStateRelM {Ω Ω' : State} (h : MergeAbsStep Ω Ω') : StateRelM 1 Ω Ω' := by
  cases h with
  | mk hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut

/-- Split off the last `mergeAbs` step of a `StateRelM (m + 1)` derivation. -/
theorem StateRelM.decompose_last_mergeAbs {n : Nat} {Ω_l Ω_r : State}
    (hrel : StateRelM n Ω_l Ω_r) :
    ∀ m, n = m + 1 → ∃ Ω_a Ω_b, StateRelM m Ω_l Ω_a ∧ MergeAbsStep Ω_a Ω_b ∧ StateRelM 0 Ω_b Ω_r := by
  induction hrel
  case trans m₁ m₂ Ω₀ Ω₁ Ω₂ h₁ h₂ ih₁ ih₂ =>
    intro m hm
    cases m₂ with
    | zero =>
      obtain ⟨Ω_a, Ω_b, hR, hM, hR₀⟩ := ih₁ m (by omega)
      exact ⟨Ω_a, Ω_b, hR, hM, StateRelM.trans₀ hR₀ h₂⟩
    | succ k =>
      obtain ⟨Ω_a, Ω_b, hR, hM, hR₀⟩ := ih₂ k rfl
      obtain rfl : m = m₁ + k := by omega
      exact ⟨Ω_a, Ω_b, h₁.trans hR, hM, hR₀⟩
  case mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    intro m hm
    obtain rfl : m = 0 := by omega
    exact ⟨_, _, .refl _, .mk hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut, .refl _⟩
  all_goals (intro m hm; omega)

/-- Commute a sequence of `endAbstraction`/`endLoan` steps across `StateRelM m`
    (strong induction on the number `m` of `mergeAbs` steps). -/
theorem endAbsOrLoanSeq_comm_stateRelM (m : Nat) :
    ∀ {Ω_l Ω_r Ω'_r : State}, Ω_l.WF → StateRelM m Ω_l Ω_r → IsEndAbsOrLoanSeq Ω_r Ω'_r →
      ∃ Ω'_l, IsEndAbsOrLoanSeq Ω_l Ω'_l ∧ ∃ m' ≤ m, StateRelM m' Ω'_l Ω'_r := by
  induction m using Nat.strongRecOn with
  | ind m IH =>
  have hT : ∀ {Ω_l Ω_r Ω'_r : State} {a : AbsId}, Ω_l.WF → StateRelM m Ω_l Ω_r →
      IsEndAbsWithLoans a Ω_r Ω'_r →
      ∃ Ω'_l, IsEndAbsOrLoanSeq Ω_l Ω'_l ∧ ∃ m' ≤ m, StateRelM m' Ω'_l Ω'_r := by
    intro Ω_l Ω_r Ω'_r a hΩ hrel hstep
    cases m with
    | zero =>
      obtain ⟨X, hx, hr⟩ := endAbsWithLoans_comm_stateRelM_zero hrel rfl hΩ hstep
      exact ⟨X, hx.toEndAbsOrLoanSeq, 0, Nat.le_refl _, hr⟩
    | succ m₁ =>
      obtain ⟨Ω_a, Ω_b, hR₁, hM, hR₀⟩ := hrel.decompose_last_mergeAbs m₁ rfl
      have hΩa : Ω_a.WF := hR₁.preserves_wf hΩ
      have hΩb : Ω_b.WF := hM.toStateRelM.preserves_wf hΩa
      obtain ⟨X, hx, hrelX⟩ := endAbsWithLoans_comm_stateRelM_zero hR₀ rfl hΩb hstep
      cases hx with
      | post hp =>
        obtain ⟨Y, hpY, hrelY⟩ := PostEndAbsSeq.comm_stateRelM hΩ (hR₁.trans hM.toStateRelM) hp
        exact ⟨Y, hpY.toEndAbsOrLoanSeq, m₁ + 1, Nat.le_refl _, hrelY.trans hrelX⟩
      | @oneAbs b _ Z _ hb hp =>
        obtain ⟨Z', hz', δ, hδ, hrelZ'⟩ :
            ∃ Z', IsEndAbsOrLoanSeq Ω_a Z' ∧ ∃ δ ≤ 1, StateRelM δ Z' Z := by
          cases hM with
          | @mk A₀ A₁ A_m hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
            by_cases hb_eq : b = A_m.absId
            · obtain ⟨Z', hz, hr⟩ := endAbsWithLoans_comm_mergeAbs_same_ty hA₀ hA₁ hne
                hmerge.to_sameTy huniq₀ huniq₁ hfreshAbs hnoDupMut hb_eq hb
              exact ⟨Z', hz, 0, Nat.zero_le _, hr⟩
            · obtain ⟨Z', hz, hr⟩ := endAbsWithLoans_comm_mergeAbs_ne hA₀ hA₁ hne hmerge huniq₀
                huniq₁ hfreshAbs hnoDupShr hnoDupMut hb_eq hb
              exact ⟨Z', .endAbs hz, 1, Nat.le_refl _, hr⟩
        obtain ⟨W, hw, k, hk, hrelW⟩ := IH m₁ (Nat.lt_succ_self _) hΩ hR₁ hz'
        have hΩW : W.WF := Reorg.preserves_wf hΩ hw.toReorg
        obtain ⟨V, hpV, hrelV⟩ := PostEndAbsSeq.comm_stateRelM hΩW (hrelW.trans hrelZ') hp
        exact ⟨V, .trans hw hpV.toEndAbsOrLoanSeq, k + δ + 0, by omega, hrelV.trans hrelX⟩
  suffices H : ∀ {Ω_r Ω'_r : State}, IsEndAbsOrLoanSeq Ω_r Ω'_r →
      ∀ {Ω_l : State} {m₀ : Nat}, m₀ ≤ m → Ω_l.WF → StateRelM m₀ Ω_l Ω_r →
        ∃ Ω'_l, IsEndAbsOrLoanSeq Ω_l Ω'_l ∧ ∃ m' ≤ m₀, StateRelM m' Ω'_l Ω'_r by
    intro Ω_l Ω_r Ω'_r hΩ hrel hseq
    exact H hseq (Nat.le_refl m) hΩ hrel
  intro Ω_r Ω'_r hseq
  induction hseq with
  | refl Ω =>
    intro Ω_l m₀ _ _ hrel
    exact ⟨Ω_l, .refl _, m₀, Nat.le_refl _, hrel⟩
  | trans _ _ ih₁ ih₂ =>
    intro Ω_l m₀ hle hΩ hrel
    obtain ⟨X, hx, m₁, hm₁, hrelX⟩ := ih₁ hle hΩ hrel
    have hΩX : X.WF := Reorg.preserves_wf hΩ hx.toReorg
    obtain ⟨Y, hy, m₂, hm₂, hrelY⟩ := ih₂ (Nat.le_trans hm₁ hle) hΩX hrelX
    exact ⟨Y, .trans hx hy, m₂, Nat.le_trans hm₂ hm₁, hrelY⟩
  | endAbs hb =>
    intro Ω_l m₀ hle hΩ hrel
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact IH m₀ hlt hΩ hrel (.endAbs hb)
    · exact hT hΩ hrel hb
  | shrResBor h =>
    intro Ω_l m₀ _ hΩ hrel
    obtain ⟨Y, hp, hr⟩ := PostEndAbsSeq.comm_stateRelM hΩ hrel (.shrResBor h)
    exact ⟨Y, hp.toEndAbsOrLoanSeq, m₀, Nat.le_refl _, hr⟩
  | mutBor h =>
    intro Ω_l m₀ _ hΩ hrel
    obtain ⟨Y, hp, hr⟩ := PostEndAbsSeq.comm_stateRelM hΩ hrel (.mutBor h)
    exact ⟨Y, hp.toEndAbsOrLoanSeq, m₀, Nat.le_refl _, hr⟩
  | shrLoanNotAbs h =>
    intro Ω_l m₀ _ hΩ hrel
    obtain ⟨Y, hp, hr⟩ := PostEndAbsSeq.comm_stateRelM hΩ hrel (.shrLoanNotAbs h)
    exact ⟨Y, hp.toEndAbsOrLoanSeq, m₀, Nat.le_refl _, hr⟩

theorem Reorg.endAbstraction_r2l
    {Ω_l Ω_r Ω'_r : State} {A : RegionAbs}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hA : Ω_r.findAbs? A.absId = some A)
    (hrel_vals : ReleaseAbsVals (Ω_r.removeAbs A.absId) A.vals Ω'_r)
    (huniqA : Ω_r.UniqueAbsAt A.absId) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨m, hrel_m⟩ := StateRel.to_stateRelM hrel
  obtain ⟨Ω'_l, hseq, _, _, hrel'⟩ := endAbsOrLoanSeq_comm_stateRelM m hΩ_l hrel_m
    (.endAbs (.endAbs hA hrel_vals huniqA))
  exact ⟨Ω'_l, hseq.toReorg, hrel'.to_stateRel⟩

end LeanDev.LLBCSharp
