/-
  LLBC# — State Well-Formedness: Operational Semantics Preservation
  =================================================================

  Preservation of `State.WF` across reorganization (`Reorg`) and operational
  steps (`EvalRvalue`, `StepStmt`, `Step`, `Steps`).
-/
import LeanDev.LLBCSharp.StateWF.Refinement

namespace LeanDev.LLBCSharp

/-! ## 6. Preservation Across Operational Semantics -/


theorem Val.treeSum_fLoanShr_of_canEndMutBor {v : Val} (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanShr ℓ) = 0 := by
  induction v with
  | lit _ | bot _ | borrowShr _ | sym _ _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowRes _ | ignored _ => cases hv
  | left u _ ih | right u _ ih | borrowMut _ u ih =>
    have hcan : u.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
    simp only [treeSum, fLoanShr, Nat.zero_add, ih hcan]
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at hv
    simp only [treeSum, ih₀ hv.1, ih₁ hv.2, Nat.add_zero]

theorem Val.treeSum_fLoanMut_of_canEndMutBor {v : Val} (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanMut ℓ) = 0 := by
  induction v with
  | lit _ | bot _ | borrowShr _ | sym _ _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowRes _ | ignored _ => cases hv
  | left u _ ih | right u _ ih | borrowMut _ u ih =>
    have hcan : u.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
    simp only [treeSum, fLoanMut, Nat.zero_add, ih hcan]
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at hv
    simp only [treeSum, ih₀ hv.1, ih₁ hv.2, Nat.add_zero]

theorem Val.treeSum_loanMut_eq (ℓ : Loan) (u : Val) :
    u.treeSum (fLoanMut ℓ) = u.countLoanMut ℓ := by
  induction u <;> simp_all [Val.treeSum, fLoanMut, Val.countLoanMut]

theorem Val.countLoanMut_of_canEndMutBor {v : Val} (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 :=
  (Val.treeSum_loanMut_eq ℓ v).symm.trans (Val.treeSum_fLoanMut_of_canEndMutBor hv ℓ)

theorem Val.canEndMutBor_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.canEndMutBor = Bool.true := by
  induction v with
  | lit _ | borrowShr _ | sym _ _ => rfl
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ | ignored _ => cases h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canTakeMutBor, Val.canEndMutBor, Bool.and_eq_true] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2⟩

theorem Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor {v : Val}
    (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanShr ℓ) = 0 :=
  Val.treeSum_fLoanShr_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor h) ℓ

theorem Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor {v : Val}
    (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanMut ℓ) = 0 :=
  Val.treeSum_fLoanMut_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor h) ℓ

theorem Val.countLoanMut_eq_zero_of_canTakeMutBor {v : Val}
    (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 :=
  Val.countLoanMut_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor h) ℓ

theorem Val.treeSum_fBorMut_borrowMut (ℓ : Loan) (v : Val) (ℓ' : Loan) :
    v.treeSum (fBorMut ℓ') ≤ (Val.borrowMut ℓ v).treeSum (fBorMut ℓ') := by
  simp only [Val.treeSum]
  exact Nat.le_add_left _ _

theorem Val.treeSum_loanShr_ge (f : Val → Nat) (ℓ : Loan) (v : Val) :
    v.treeSum f ≤ (Val.loanShr ℓ v).treeSum f := by
  simp only [Val.treeSum]
  exact Nat.le_add_left _ _

theorem AtMostOneOf.of_relocate_seq {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω Ω₁ Ω' : State} {h_src h_dst : Hole} {u_src u_dst w_src w_dst : Val}
    (hamo : AtMostOneOf cnt Ω)
    (hlook_src : Ω.lookup h_src = some u_src)
    (hlook_dst₁ : Ω₁.lookup h_dst = some u_dst)
    (hupd₁ : Ω.update h_src w_src = some Ω₁)
    (hupd₂ : Ω₁.update h_dst w_dst = some Ω')
    (huniq_src : h_src.UniqueAbsIn Ω)
    (huniq_dst₁ : h_dst.UniqueAbsIn Ω₁)
    (hw_src : cnt w_src = 0)
    (hu_dst : cnt u_dst = 0)
    (hw_dst : cnt w_dst ≤ cnt u_src) :
    AtMostOneOf cnt Ω' := by
  cases hcu : cnt u_src with
  | zero =>
    have h_s := hamo.of_update_le hadd hlook_src hupd₁ huniq_src (by omega)
    exact h_s.of_update_le hadd hlook_dst₁ hupd₂ huniq_dst₁ (by omega)
  | succ n =>
    obtain ⟨hu1, hz_s⟩ := hamo.zero_of_update_pos hadd hlook_src hupd₁ huniq_src (by omega) hw_src
    exact AtMostOneOf.of_zero_update hadd hz_s hlook_dst₁ hupd₂ huniq_dst₁ (by omega)

theorem ReleaseAbsVals.abs_eq {Ω Ω' : State} {vs : List Val} (hrel : ReleaseAbsVals Ω vs Ω') :
    Ω'.abs = Ω.abs := by
  induction hrel with
  | nil => rfl
  | plain _ _ ih => exact ih
  | sharedBorrow _ _ ih => exact ih
  | mutBorrow _ _ _ _ _ _ ih => exact ih

theorem ReleaseAbsVals.not_containsLoanShr {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan} (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ Ω'.containsLoanShr ℓ := by
  induction hrel with
  | nil => exact hno
  | plain _ _ ih => exact ih hno
  | @sharedBorrow Ω_i _ ℓ₀ _ rest u hfresh _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon _ _ _ _ _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem ReleaseAbsVals.not_containsLoanMut {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan} (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ Ω'.containsLoanMut ℓ := by
  induction hrel with
  | nil => exact hno
  | plain _ _ ih => exact ih hno
  | @sharedBorrow Ω_i _ ℓ₀ _ rest u hfresh _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon _ _ _ _ _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem ReleaseAbsVals.not_containsBorrowMut {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan} (hno : ¬ Ω.containsBorrowMut ℓ)
    (hvs : ∀ w ∈ vs, w.containsBorrowMut ℓ = Bool.false) :
    ¬ Ω'.containsBorrowMut ℓ := by
  induction hrel with
  | nil => exact hno
  | @plain _ _ v rest hplain _ ih =>
    apply ih hno (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
  | @sharedBorrow Ω_i _ ℓ₀ _ rest u hfresh _ ih =>
    apply ih
    · rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
      · by_cases hEq : id' = .unnamed u
        · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
          subst hid'; cases hcon
        · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
      · exact hno (Or.inr ⟨A, hA, hcon⟩)
    · intro w hw
      exact hvs w (List.mem_cons_of_mem _ hw)
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon _ _ _ _ _ ih =>
    have hhead : (Val.borrowMut ℓ₀ v').containsBorrowMut ℓ = Bool.false :=
      hvs _ (by simp)
    have hne : ℓ ≠ ℓ₀ := by
      intro heq
      subst heq
      simp [Val.containsBorrowMut] at hhead
    have hbeq : (ℓ == ℓ₀) = Bool.false := beq_false_of_ne hne
    apply ih
    · rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
      · by_cases hEq : id' = .unnamed u
        · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
          subst hid'
          simp [Val.containsBorrowMut, hbeq] at hcon
        · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
      · exact hno (Or.inr ⟨A, hA, hcon⟩)
    · intro w hw
      exact hvs w (List.mem_cons_of_mem _ hw)

theorem ReleaseAbsVals.preserves_atMostOneSym {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (σ' : SymId) (hamo : AtMostOneOf (Val.countSym σ') Ω) :
    AtMostOneOf (Val.countSym σ') Ω' := by
  induction hrel with
  | nil => exact hamo
  | plain _ _ ih => exact ih hamo
  | @sharedBorrow Ω_i _ ℓ₀ _ rest u hfresh _ ih =>
    apply ih
    exact AtMostOneOf.of_set_zero_general hamo (.unnamed u) (by simp [Val.countSym])
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon hfreshSym _ _ _ _ ih =>
    apply ih
    by_cases hEq : σ' = σ
    · subst hEq
      have hz := isZeroOf_countSym_of_freshSym hfreshSym
      exact AtMostOneOf.of_zero_set hz (.unnamed u) (by simp [Val.countSym])
    · have hzero : (Val.borrowMut ℓ₀ (.sym σ τ)).countSym σ' = 0 := by
        simp [Val.countSym, beq_false_of_ne hEq]
      exact AtMostOneOf.of_set_zero_general hamo (.unnamed u) hzero

theorem Val.containsLoan_eq_false_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false :=
  Val.containsLoan_false_of_hasNoLoansOrBorrows h ℓ

theorem Val.containsBorrowMut_eq_false_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.containsBorrowMut ℓ = Bool.false := by
  cases hb : v.containsBorrowMut ℓ
  · rfl
  · rw [Val.containsLoan_of_containsBorrowMut hb] at h; cases h

theorem Val.countBorrowMut_of_hasNoLoansOrBorrows {v : Val} (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.countBorrowMut ℓ = 0 :=
  Val.countBorrowMut_eq_zero_of_containsBorrowMut_false
    (Val.containsBorrowMut_eq_false_of_containsLoan_false
      (Val.containsLoan_eq_false_of_hasNoLoansOrBorrows h ℓ))

theorem ReleaseAbsVals.preserves_atMostOneBorrowMut_of_zero_sum {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countBorrowMut ℓ) Ω)
    (hzero : listSumCnt (Val.countBorrowMut ℓ) vs = 0) :
    AtMostOneOf (Val.countBorrowMut ℓ) Ω' := by
  induction hrel with
  | nil => exact hamo
  | @plain _ _ v rest hplain _ ih =>
    have hv_z := Val.countBorrowMut_of_hasNoLoansOrBorrows hplain ℓ
    apply ih hamo
    simp [listSumCnt, hv_z] at hzero ⊢
    exact hzero
  | @sharedBorrow Ω_i _ ℓ₀ _ rest u hfresh _ ih =>
    apply ih
    · exact AtMostOneOf.of_set_zero_general hamo (.unnamed u) (by simp [Val.countBorrowMut])
    · simpa [listSumCnt, Val.countBorrowMut] using hzero
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon _ _ _ _ hv' ih =>
    have hv'_z := Val.countBorrowMut_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ
    have hne : ℓ ≠ ℓ₀ := by
      intro heq
      subst heq
      simp [listSumCnt, Val.countBorrowMut] at hzero
    have hzero_w : (Val.borrowMut ℓ₀ (.sym σ τ)).countBorrowMut ℓ = 0 := by
      simp [Val.countBorrowMut, beq_false_of_ne hne]
    apply ih
    · exact AtMostOneOf.of_set_zero_general hamo (.unnamed u) hzero_w
    · simpa [listSumCnt, Val.countBorrowMut, beq_false_of_ne hne, hv'_z] using hzero

theorem ReleaseAbsVals.preserves_atMostOneBorrowMut_of_zero {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan}
    (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω)
    (hsum : listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1) :
    AtMostOneOf (Val.countBorrowMut ℓ) Ω' := by
  induction hrel with
  | nil => exact AtMostOneOf.of_zero hz
  | @plain _ _ v rest hplain _ ih =>
    have hv_z := Val.countBorrowMut_of_hasNoLoansOrBorrows hplain ℓ
    apply ih hz
    simpa [listSumCnt, hv_z] using hsum
  | @sharedBorrow Ω_i _ ℓ₀ τ₀ rest u hfresh _ ih =>
    have hz_set : IsZeroOf (Val.countBorrowMut ℓ) (Ω_i.set (.unnamed u) (.borrowShr ℓ₀ τ₀)) := by
      refine ⟨fun id v hg => ?_, by simp [State.set_abs, hz.2]⟩
      by_cases heq : id = .unnamed u
      · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv
        rfl
      · rw [State.set_ne _ _ heq] at hg; exact hz.1 id v hg
    apply ih hz_set
    simpa [listSumCnt, Val.countBorrowMut] using hsum
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ hfreshAnon _ _ _ _ hv' ih =>
    have hv'_z := Val.countBorrowMut_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ
    by_cases hEq : ℓ = ℓ₀
    · subst hEq
      have hrest_zero : listSumCnt (Val.countBorrowMut ℓ) rest = 0 := by
        unfold listSumCnt at hsum ⊢
        simp [Val.countBorrowMut, hv'_z] at hsum
        omega
      have hw_le : (Val.borrowMut ℓ (.sym σ τ)).countBorrowMut ℓ ≤ 1 := by
        simp [Val.countBorrowMut]
      have hamo_set : AtMostOneOf (Val.countBorrowMut ℓ) (Ω_i.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) :=
        AtMostOneOf.of_zero_set hz (.unnamed u) hw_le
      exact ReleaseAbsVals.preserves_atMostOneBorrowMut_of_zero_sum ‹_› hamo_set hrest_zero
    · have hne : (ℓ == ℓ₀) = Bool.false := beq_false_of_ne hEq
      have hz_set : IsZeroOf (Val.countBorrowMut ℓ) (Ω_i.set (.unnamed u) (.borrowMut ℓ₀ (.sym σ τ))) := by
        refine ⟨fun id v hg => ?_, by simp [State.set_abs, hz.2]⟩
        by_cases heq : id = .unnamed u
        · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv
          simp [Val.countBorrowMut, hne]
        · rw [State.set_ne _ _ heq] at hg; exact hz.1 id v hg
      have hrest_le : listSumCnt (Val.countBorrowMut ℓ) rest ≤ 1 := by
        simp [listSumCnt, Val.countBorrowMut, hne, hv'_z] at hsum
        exact hsum
      exact ih hz_set hrest_le

theorem ReleaseAbsVals.preserves_atMostOneLoanMut {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (ℓ : Loan) (hamo : AtMostOneOf (Val.countLoanMut ℓ) Ω) :
    AtMostOneOf (Val.countLoanMut ℓ) Ω' := by
  induction hrel with
  | nil => exact hamo
  | plain _ _ ih => exact ih hamo
  | sharedBorrow _ _ ih =>
    apply ih
    exact AtMostOneOf.of_set_zero_general hamo (.unnamed _) (by simp [Val.countLoanMut])
  | mutBorrow _ _ _ _ _ _ ih =>
    apply ih
    exact AtMostOneOf.of_set_zero_general hamo (.unnamed _) (by simp [Val.countLoanMut])

private theorem not_containsBorrowMut_of_isZeroOf {Ω : State} {ℓ : Loan}
    (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω) : ¬ Ω.containsBorrowMut ℓ := by
  rintro (⟨id, u, hg, hcon⟩ | ⟨B, hB, hcon⟩)
  · have hp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hcon
    have := hz.1 id u hg
    omega
  · simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hcon
    obtain ⟨u, hu, hcon⟩ := hcon
    have hp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hcon
    have hBz : listSumCnt (Val.countBorrowMut ℓ) B.vals = 0 :=
      list_sum_eq_zero_iff.mp hz.2 _ (List.mem_map_of_mem hB)
    have huz : u.countBorrowMut ℓ = 0 :=
      list_sum_eq_zero_iff.mp hBz _ (List.mem_map_of_mem hu)
    omega

private theorem Val.treeSum_loans_zero_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanShr ℓ) = 0 ∧ v.treeSum (fLoanMut ℓ) = 0 := by
  have hc := Val.containsLoan_false_of_hasNoLoansOrBorrows h ℓ
  refine ⟨?_, ?_⟩
  · cases hs : v.containsLoanShr ℓ
    · cases ht : v.treeSum (fLoanShr ℓ) with
      | zero => rfl
      | succ _ => rw [(Val.containsLoanShr_iff_treeSum_pos ℓ v).mpr (by omega)] at hs; cases hs
    · rw [Val.containsLoan_of_containsLoanShr hs] at hc; cases hc
  · cases hm : v.containsLoanMut ℓ
    · cases ht : v.treeSum (fLoanMut ℓ) with
      | zero => rfl
      | succ _ => rw [(Val.containsLoanMut_iff_treeSum_pos ℓ v).mpr (by omega)] at hm; cases hm
    · rw [Val.containsLoan_of_containsLoanMut hm] at hc; cases hc

private theorem ReleaseAbsVals.to_anyValTree {f : Val → Nat} {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (hany : Ω.AnyValTree f) : Ω'.AnyValTree f := by
  induction hrel with
  | nil => exact hany
  | plain _ _ ih => exact ih hany
  | sharedBorrow hfresh _ ih => exact ih (State.AnyValTree.to_set_of_none _ hfresh hany)
  | mutBorrow hfreshAnon _ _ _ _ _ ih => exact ih (State.AnyValTree.to_set_of_none _ hfreshAnon hany)

private theorem ReleaseAbsVals.vals_treeSum_loans_zero {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (ℓ : Loan) :
    ∀ u ∈ vs, u.treeSum (fLoanShr ℓ) = 0 ∧ u.treeSum (fLoanMut ℓ) = 0 := by
  induction hrel with
  | nil => intro _ h; nomatch h
  | @plain _ _ v _ hplain _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact Val.treeSum_loans_zero_of_hasNoLoansOrBorrows hplain ℓ
    · exact ih u hmem
  | @sharedBorrow _ _ _ _ _ _ _ _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact ⟨rfl, rfl⟩
    · exact ih u hmem
  | @mutBorrow _ _ _ v' _ _ _ _ _ _ _ _ _ hv' ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · obtain ⟨hs, hm⟩ := Val.treeSum_loans_zero_of_hasNoLoansOrBorrows
        (Val.hasNoLoansOrBorrows_of_isPlainOrIgnored hv') ℓ
      exact ⟨by simpa [Val.treeSum, fLoanShr] using hs,
             by simpa [Val.treeSum, fLoanMut] using hm⟩
    · exact ih u hmem

private theorem ReleaseAbsVals.fBorShrRes_imp {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') {ℓ : Loan}
    (hany : Ω'.AnyValTree (fBorShrRes ℓ)) :
    Ω.AnyValTree (fBorShrRes ℓ) ∨ ∃ u ∈ vs, 1 ≤ u.treeSum (fBorShrRes ℓ) := by
  induction hrel with
  | nil => exact Or.inl hany
  | plain _ _ ih =>
    rcases ih hany with h₀ | ⟨u, hu, hp⟩
    · exact Or.inl h₀
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hp⟩
  | @sharedBorrow _ _ ℓ₀ τ₀ _ _ _ _ ih =>
    rcases ih hany with hset | ⟨u, hu, hp⟩
    · rcases State.AnyValTree.of_set_or hset with h₀ | hp
      · exact Or.inl h₀
      · exact Or.inr ⟨.borrowShr ℓ₀ τ₀, by simp, hp⟩
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hp⟩
  | @mutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hany with hset | ⟨u, hu, hp⟩
    · rcases State.AnyValTree.of_set_or hset with h₀ | hp
      · exact Or.inl h₀
      · simp [Val.treeSum, fBorShrRes] at hp
    · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hp⟩

theorem ReleaseAbsVals.preserves_noStackedLoanShr {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (h : Ω.NoStackedLoanShr) : Ω'.NoStackedLoanShr := by
  induction hrel with
  | nil => exact h
  | plain _ _ ih => exact ih h
  | sharedBorrow _ _ ih => exact ih (h.set (.unnamed _) rfl)
  | mutBorrow _ _ _ _ _ _ ih => exact ih (h.set (.unnamed _) rfl)

theorem ReleaseAbsVals.preserves_envIsEnvVal {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω') (h : Ω.EnvIsEnvVal) : Ω'.EnvIsEnvVal := by
  induction hrel with
  | nil => exact h
  | plain _ _ ih => exact ih h
  | sharedBorrow _ _ ih => exact ih (h.set (.unnamed _) rfl)
  | mutBorrow _ _ _ _ _ _ ih => exact ih (h.set (.unnamed _) rfl)

theorem ReleaseAbsVals.preserves_sharedLoansTyped {Ω Ω' : State} {vs : List Val}
    (hrel : ReleaseAbsVals Ω vs Ω')
    (h : ∀ ℓ : Loan, ∃ τ_ref : Ty,
      IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω ∧
      IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω ∧
      listSumCnt (Val.badBorrowShrResTy ℓ τ_ref) vs = 0) :
    Ω'.SharedLoansTyped := by
  induction hrel with
  | nil => intro ℓ; obtain ⟨τ_ref, hl, hb, _⟩ := h ℓ; exact ⟨τ_ref, hl, hb⟩
  | plain _ _ ih =>
    apply ih; intro ℓ; obtain ⟨τ_ref, hl, hb, hvs⟩ := h ℓ
    simp only [listSumCnt_cons] at hvs
    exact ⟨τ_ref, hl, hb, by omega⟩
  | sharedBorrow _ _ ih =>
    apply ih; intro ℓ; obtain ⟨τ_ref, hl, hb, hvs⟩ := h ℓ
    simp only [listSumCnt_cons] at hvs
    exact ⟨τ_ref, hl.of_set_zero_general _ rfl, hb.of_set_zero_general _ (by omega), by omega⟩
  | mutBorrow _ _ _ _ _ _ ih =>
    apply ih; intro ℓ; obtain ⟨τ_ref, hl, hb, hvs⟩ := h ℓ
    simp only [listSumCnt_cons] at hvs
    exact ⟨τ_ref, hl.of_set_zero_general _ rfl, hb.of_set_zero_general _ rfl, by omega⟩

theorem ResolvePlace.insideSharedValue_false_of_ne_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) (hk : k ≠ .imm) : h.insideSharedValue = Bool.false := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => k ≠ .imm → h.insideSharedValue = Bool.false)
    (fun k p h _ => k ≠ .imm → h.insideSharedValue = Bool.false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres hk
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _ _ _ ih hk'; simp [Hole.insideSharedValue, ValStep.isShared, ih hk']
  · intro _ _ _ _ _ _ _ _ ih hk'; simp [Hole.insideSharedValue, ValStep.isShared, ih hk']
  · intro _ _ _ _ _ _ _ ih hk'; simp [Hole.insideSharedValue, ValStep.isShared, ih hk']
  · intro _ _ _ _ _ _ _ ih hk'; simp [Hole.insideSharedValue, ValStep.isShared, ih hk']
  · intro _ _ _ _ _ _ _ _ ih hk'; simp [Hole.insideSharedValue, ValStep.isShared, ih hk']
  · intro _ _ _ _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)
  · intro _ _ _ _ ih hk'; exact ih hk'
  · intro _ _ _ _ _ _ _ hk'; exact False.elim (hk' rfl)

theorem ResolvePlace.ne_step_loanShr_of_mut {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω .mut p h) : ∀ h', h ≠ .step h' .loanShr := by
  rintro h' rfl
  cases hres

/-- State reorganization `Reorg` preserves `State.WF`. -/
theorem Reorg.preserves_wf {m : SymMode} {Ω Ω' : State}
    (hΩ : Ω.WF) (hreorg : Reorg m Ω Ω') : Ω'.WF := by
  induction hreorg with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain huniq hty =>
    rename_i Ω Ω₁ Ω' h_loan h_borrow ℓ τ v
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [State.abs_map_absId_update hupd₂, State.abs_map_absId_update hupd₁]
      exact hΩ.allUniqueAbs
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
        · have hln := hloan
          rw [State.lookup_append hbor, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hv_look : v.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    have hlook_loan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁, hloan]
    have huniq_loan₁ : h_loan.UniqueAbsIn Ω₁ := huniq.of_update hupd₁
    have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ' hshr
      rw [State.containsLoanShr_iff_anyValTree] at hshr
      rcases State.AnyValTree.of_update hupd₂ hshr with hshr₁ | hshr_v
      · rcases State.AnyValTree.of_update hupd₁ hshr₁ with hshr_Ω | hshr_bot
        · obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' ((State.containsLoanShr_iff_anyValTree _ _).mpr hshr_Ω)
          refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
          · rw [State.containsLoanMut_iff_anyValTree] at hlm'
            rcases State.AnyValTree.of_update hupd₂ hlm' with hlm₁ | hlm_v
            · rcases State.AnyValTree.of_update hupd₁ hlm₁ with hlm_Ω | hlm_bot
              · exact hlm ((State.containsLoanMut_iff_anyValTree _ _).mpr hlm_Ω)
              · simp [Val.treeSum, fLoanMut] at hlm_bot
            · rw [Val.treeSum_fLoanMut_of_canEndMutBor hvalid] at hlm_v; omega
          · rw [State.containsBorrowMut_iff_anyValTree] at hbm'
            rcases State.AnyValTree.of_update hupd₂ hbm' with hbm₁ | hbm_v
            · rcases State.AnyValTree.of_update hupd₁ hbm₁ with hbm_Ω | hbm_bot
              · exact hbm ((State.containsBorrowMut_iff_anyValTree _ _).mpr hbm_Ω)
              · simp [Val.treeSum, fBorMut] at hbm_bot
            · apply hbm
              rw [State.containsBorrowMut_iff_anyValTree]
              exact State.AnyValTree.of_lookup hbor (by
                have := Val.treeSum_fBorMut_borrowMut ℓ v ℓ'
                omega)
        · simp [Val.treeSum, fLoanShr] at hshr_bot
      · rw [Val.treeSum_fLoanShr_of_canEndMutBor hvalid] at hshr_v; omega
    have h_sym : Ω'.UniqueSym := by
      intro σ
      rw [atMostOneSym_iff]
      have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
      have hadd := valStepAdditive_countSym σ
      have hu_dst : (Val.loanMut ℓ τ).countSym σ = 0 := rfl
      have hw_dst : v.countSym σ ≤ (Val.borrowMut ℓ v).countSym σ := by simp [Val.countSym]
      exact AtMostOneOf.of_relocate_seq hadd hamo hbor hlook_loan₁ hupd₁ hupd₂ huniq_bor huniq_loan₁ (hadd.bot_zero _) hu_dst hw_dst
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      have hamo := (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')
      have hadd := valStepAdditive_countLoanMut ℓ'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        have hv_z : v.countLoanMut ℓ' = 0 := Val.countLoanMut_of_canEndMutBor hvalid ℓ'
        have h₁ := hamo.of_update_le hadd hbor hupd₁ huniq_bor (by simp [Val.countLoanMut, hv_z])
        have h₂ := h₁.of_update_le hadd hlook_loan₁ hupd₂ huniq_loan₁ (by simp [Val.countLoanMut, hv_z])
        exact h₂
      · have hu_dst : (Val.loanMut ℓ τ).countLoanMut ℓ' = 0 := by
          simp [Val.countLoanMut, beq_false_of_ne hEq]
        have hw_dst : v.countLoanMut ℓ' ≤ (Val.borrowMut ℓ v).countLoanMut ℓ' := by simp [Val.countLoanMut]
        exact AtMostOneOf.of_relocate_seq hadd hamo hbor hlook_loan₁ hupd₁ hupd₂ huniq_bor huniq_loan₁ (hadd.bot_zero _) hu_dst hw_dst
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')
      have hadd := valStepAdditive_countBorrowMut ℓ'
      have hu_dst : (Val.loanMut ℓ τ).countBorrowMut ℓ' = 0 := rfl
      have hw_dst : v.countBorrowMut ℓ' ≤ (Val.borrowMut ℓ v).countBorrowMut ℓ' := by
        simp only [Val.countBorrowMut]
        split <;> omega
      exact AtMostOneOf.of_relocate_seq hadd hamo hbor hlook_loan₁ hupd₁ hupd₂ huniq_bor huniq_loan₁ (hadd.bot_zero _) hu_dst hw_dst
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      have hbsr_Ω : Ω.containsBorrowShrRes ℓ' := by
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
        rcases State.AnyValTree.of_update hupd₂ hbsr' with h₁ | hv
        · rcases State.AnyValTree.of_update hupd₁ h₁ with h₀ | hbot
          · exact h₀
          · simp [Val.treeSum, fBorShrRes] at hbot
        · exact State.AnyValTree.of_lookup hbor
            (by simp only [Val.treeSum, fBorShrRes, Nat.zero_add]; exact hv)
      have hls_Ω := hΩ.borrowShrResHasLoan ℓ' hbsr_Ω
      rw [State.containsLoanShr_iff_anyValTree] at hls_Ω ⊢
      have hls₁ := State.AnyValTree.to_update_le hbor hupd₁ huniq_bor
        (by simp [Val.treeSum, fLoanShr, Val.treeSum_fLoanShr_of_canEndMutBor hvalid ℓ']) hls_Ω
      exact State.AnyValTree.to_update_le hlook_loan₁ hupd₂ huniq_loan₁
        (by simp [Val.treeSum, fLoanShr]) hls₁
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        have hadd := valStepAdditive_countBorrowMut ℓ'
        have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')
        obtain ⟨hu1, hz₁⟩ := hamo.zero_of_update_pos hadd hbor hupd₁ huniq_bor
          (by simp [Val.countBorrowMut]) rfl
        have hv_z : v.countBorrowMut ℓ' = 0 := by
          simp [Val.countBorrowMut] at hu1; omega
        have hz' := hz₁.of_update_zero hadd hlook_loan₁ hupd₂ huniq_loan₁ hv_z
        exact absurd hbm' (not_containsBorrowMut_of_isZeroOf hz')
      · have hbm_Ω : Ω.containsBorrowMut ℓ' := by
          rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
          rcases State.AnyValTree.of_update hupd₂ hbm' with h₁ | hv
          · rcases State.AnyValTree.of_update hupd₁ h₁ with h₀ | hbot
            · exact h₀
            · simp [Val.treeSum, fBorMut] at hbot
          · exact State.AnyValTree.of_lookup hbor (by
              have := Val.treeSum_fBorMut_borrowMut ℓ v ℓ'
              omega)
        have hlm_Ω := hΩ.borrowMutHasLoan ℓ' hbm_Ω
        rw [State.containsLoanMut_iff_anyValTree] at hlm_Ω ⊢
        have hlm₁ := State.AnyValTree.to_update_le hbor hupd₁ huniq_bor
          (by simp [Val.treeSum, fLoanMut, Val.treeSum_fLoanMut_of_canEndMutBor hvalid ℓ']) hlm_Ω
        exact State.AnyValTree.to_update_le hlook_loan₁ hupd₂ huniq_loan₁
          (by simp [Val.treeSum, fLoanMut, beq_false_of_ne hEq]) hlm₁
    obtain ⟨hv_out, hv_ns⟩ := Val.noStackedLoanShr_of_treeSum_fLoanShr_zero (Val.treeSum_fLoanShr_of_canEndMutBor hvalid)
    have h_ns : Ω'.NoStackedLoanShr :=
      (hΩ.noStackedLoanShr.of_update hupd₁ rfl (Or.inl rfl)).of_update hupd₂ hv_ns (Or.inl hv_out)
    have h_env : Ω'.EnvIsEnvVal :=
      (hΩ.envIsEnvVal.of_update hupd₁ (fun _ => rfl)).of_update hupd₂ (fun _ => Val.isEnvVal_of_canEndMutBor hvalid)
    have h_slt : Ω'.SharedLoansTyped := by
      intro ℓ'; obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      have hvl : v.badLoanShrTy ℓ' τ_ref = 0 := Classical.byContradiction fun hnz =>
        not_isZeroOf_badLoanShrTy_of_lookup_pos hbor huniq_bor (by simp only [Val.badLoanShrTy]; omega) hzl
      have hvb : v.badBorrowShrResTy ℓ' τ_ref = 0 := Classical.byContradiction fun hnz =>
        IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hbor huniq_bor (by simp only [Val.badBorrowShrResTy]; omega) hzb
      have hzl₁ := isZeroOf_badLoanShrTy_of_update_le hzl hbor hupd₁ huniq_bor (Or.inr (.refl _)) (Nat.zero_le _)
      have hzb₁ := hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hbor hupd₁ huniq_bor (Nat.zero_le _)
      exact ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl₁ hlook_loan₁ hupd₂ huniq_loan₁ (Or.inr (eqUpToRegions_stateValTy_iff.mp hty).symm) (by rw [hvl]; exact Nat.le_refl 0),
        hzb₁.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook_loan₁ hupd₂ huniq_loan₁ (by rw [hvb]; exact Nat.le_refl 0)⟩
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan, h_ns, h_env, h_slt⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    rename_i Ω Ω' h h_loan ℓ v v'
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [State.abs_map_absId_update hupd]
      exact hΩ.allUniqueAbs
    have huniq : h.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ' hshr
      rw [State.containsLoanShr_iff_anyValTree] at hshr
      rcases State.AnyValTree.of_update hupd hshr with hshr_Ω | hshr_bot
      · obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' ((State.containsLoanShr_iff_anyValTree _ _).mpr hshr_Ω)
        refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
        · rw [State.containsLoanMut_iff_anyValTree] at hlm'
          rcases State.AnyValTree.of_update hupd hlm' with hlm_Ω | hlm_bot
          · exact hlm ((State.containsLoanMut_iff_anyValTree _ _).mpr hlm_Ω)
          · simp [Val.treeSum, fLoanMut] at hlm_bot
        · rw [State.containsBorrowMut_iff_anyValTree] at hbm'
          rcases State.AnyValTree.of_update hupd hbm' with hbm_Ω | hbm_bot
          · exact hbm ((State.containsBorrowMut_iff_anyValTree _ _).mpr hbm_Ω)
          · simp [Val.treeSum, fBorMut] at hbm_bot
      · simp [Val.treeSum, fLoanShr] at hshr_bot
    have h_sym : Ω'.UniqueSym := by
      intro σ
      rw [atMostOneSym_iff]
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_update_le
        (valStepAdditive_countSym σ) hlook hupd huniq (by simp [Val.countSym])
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
        (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut])
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le
        (valStepAdditive_countBorrowMut ℓ') hlook hupd huniq (by simp [Val.countBorrowMut])
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr'
      rcases State.AnyValTree.of_update hupd hbsr' with hbsr_Ω | hbsr_bot
      · have hls_Ω := hΩ.borrowShrResHasLoan ℓ' ((State.containsBorrowShrRes_iff_anyValTree _ _).mpr hbsr_Ω)
        rw [State.containsLoanShr_iff_anyValTree] at hls_Ω ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq
          (by rcases hv with ⟨_, rfl | rfl⟩ <;> simp [Val.treeSum, fLoanShr]) hls_Ω
      · simp [Val.treeSum, fBorShrRes] at hbsr_bot
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      rw [State.containsBorrowMut_iff_anyValTree] at hbm'
      rcases State.AnyValTree.of_update hupd hbm' with hbm_Ω | hbm_bot
      · have hlm_Ω := hΩ.borrowMutHasLoan ℓ' ((State.containsBorrowMut_iff_anyValTree _ _).mpr hbm_Ω)
        rw [State.containsLoanMut_iff_anyValTree] at hlm_Ω ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq
          (by rcases hv with ⟨_, rfl | rfl⟩ <;> simp [Val.treeSum, fLoanMut]) hlm_Ω
      · simp [Val.treeSum, fBorMut] at hbm_bot
    have h_env : Ω'.EnvIsEnvVal :=
      hΩ.envIsEnvVal.of_update hupd (fun _ => by rcases hv with ⟨_, rfl | rfl⟩ <;> rfl)
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan,
      hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl), h_env,
      fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
        ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _)) (Nat.zero_le _),
          hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq (Nat.zero_le _)⟩⟩
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    rename_i Ω Ω' h ℓ v
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [State.abs_map_absId_update hupd]
      exact hΩ.allUniqueAbs
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ' hshr
      have hshr_Ω : Ω.containsLoanShr ℓ' := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd hshr with h | hv
        · exact h
        · exact State.AnyValTree.of_lookup hlook (by
            have := Val.treeSum_loanShr_ge (fLoanShr ℓ') ℓ v
            omega)
      obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
      refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
      · apply hlm
        rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
        rcases State.AnyValTree.of_update hupd hlm' with h | hv
        · exact h
        · exact State.AnyValTree.of_lookup hlook (by
            have := Val.treeSum_loanShr_ge (fLoanMut ℓ') ℓ v
            omega)
      · apply hbm
        rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
        rcases State.AnyValTree.of_update hupd hbm' with h | hv
        · exact h
        · exact State.AnyValTree.of_lookup hlook (by
            have := Val.treeSum_loanShr_ge (fBorMut ℓ') ℓ v
            omega)
    have h_sym : Ω'.UniqueSym := by
      intro σ
      rw [atMostOneSym_iff]
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_update_le
        (valStepAdditive_countSym σ) hlook hupd huniq (by simp [Val.countSym])
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_update_le
        (valStepAdditive_countLoanMut ℓ') hlook hupd huniq (by simp [Val.countLoanMut])
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_update_le
        (valStepAdditive_countBorrowMut ℓ') hlook hupd huniq (by simp [Val.countBorrowMut])
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      have hbsr_Ω : Ω.containsBorrowShrRes ℓ' := by
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
        rcases State.AnyValTree.of_update hupd hbsr' with h₀ | hv
        · exact h₀
        · exact State.AnyValTree.of_lookup hlook (by
            have := Val.treeSum_loanShr_ge (fBorShrRes ℓ') ℓ v
            omega)
      by_cases hEq : ℓ' = ℓ
      · subst hEq; exact absurd hbsr_Ω hnoBor
      · have hls_Ω := hΩ.borrowShrResHasLoan ℓ' hbsr_Ω
        rw [State.containsLoanShr_iff_anyValTree] at hls_Ω ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq
          (by simp [Val.treeSum, fLoanShr, beq_false_of_ne hEq]) hls_Ω
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      have hbm_Ω : Ω.containsBorrowMut ℓ' := by
        rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
        rcases State.AnyValTree.of_update hupd hbm' with h₀ | hv
        · exact h₀
        · exact State.AnyValTree.of_lookup hlook (by
            have := Val.treeSum_loanShr_ge (fBorMut ℓ') ℓ v
            omega)
      have hlm_Ω := hΩ.borrowMutHasLoan ℓ' hbm_Ω
      rw [State.containsLoanMut_iff_anyValTree] at hlm_Ω ⊢
      exact State.AnyValTree.to_update_le hlook hupd huniq
        (by simp [Val.treeSum, fLoanMut]) hlm_Ω
    have hl_ns := hΩ.noStackedLoanShr.of_lookup hlook
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hl_ns
    have h_env : Ω'.EnvIsEnvVal :=
      hΩ.envIsEnvVal.of_update hupd (fun hna => by simpa [Val.isEnvVal] using hΩ.envIsEnvVal.of_lookup hlook hna)
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan,
      hΩ.noStackedLoanShr.of_update hupd hl_ns.2 (Or.inr (hΩ.noStackedLoanShr.ne_step_loanShr_of_lookup_loanShr hlook)),
      h_env, fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
        ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _)) (by simp only [Val.badLoanShrTy]; omega),
          hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq (Nat.le_refl _)⟩⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    rename_i Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [State.abs_map_absId_update hupd₂, State.abs_map_absId_update hupd₁]
      exact hΩ.allUniqueAbs
    have hdisj_bor_loan : h_borrow.Disjoint h_loan := by
      rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hloan with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hbor; rw [hbor] at hloan; cases hloan
        · have hbr := hbor
          rw [State.lookup_append hloan, Val.lookup_prepend] at hbr
          cases δ <;> try (simp [Val.lookup] at hbr)
          have hv_look : v.lookup vh' = some (.borrowRes ℓ τ_b) := by simpa [Val.lookup] using hbr
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    obtain ⟨Ω_mid', hupd_loan, _⟩ := State.update_lookup_self hloan (.loanMut ℓ τ)
    obtain ⟨Ω_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan hupd₁ hupd_loan
    rw [hupd₂] at hc₁; injection hc₁ with hEq; subst hEq
    have hlook_bor_mid' : Ω_mid'.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hupd_loan, hbor]
    have huniq_loan : h_loan.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
    have huniq_bor : h_borrow.UniqueAbsIn Ω := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
    have huniq_bor_mid' : h_borrow.UniqueAbsIn Ω_mid' := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
    have h13 : Ω₁.update h_borrow (.borrowMut ℓ v) = some Ω₃ :=
      (State.update_idem hclear₁ _).trans hupd₁
    obtain ⟨Ω_mid, hm₁, hm₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hclear₂ h13
    have hm_end : Ω_mid.update h_loan (.loanMut ℓ τ) = some Ω' :=
      (State.update_idem hm₂ _).trans hupd₂
    have hlook_2_bor : Ω₂.lookup h_borrow = some (.bot (.refMut 0 τ_b)) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hclear₂]
      exact State.lookup_of_update hclear₁
    have hlook_mid_loan : Ω_mid.lookup h_loan = some v := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hm₁]
      exact State.lookup_of_update hclear₂
    have huniq_bor_2 : h_borrow.UniqueAbsIn Ω₂ := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
    have huniq_loan_mid : h_loan.UniqueAbsIn Ω_mid := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ' hshr
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        exfalso
        rw [State.containsLoanShr_iff_anyValTree] at hshr
        rcases State.AnyValTree.of_update hm_end hshr with hmid | hmut
        · rcases State.AnyValTree.of_update hm₁ hmid with h₂ | hbor_tree
          · exact State.not_containsLoanShr_of_freshLoan hnoLoan ((State.containsLoanShr_iff_anyValTree _ _).mpr h₂)
          · simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hbor_tree
            rw [Val.treeSum_fLoanShr_of_canEndMutBor hvalid] at hbor_tree; omega
        · simp [Val.treeSum, fLoanShr] at hmut
      · have hshr_Ω : Ω.containsLoanShr ℓ' := by
          rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
          rcases State.AnyValTree.of_update hupd₂ hshr with h₃ | hmut
          · rcases State.AnyValTree.of_update hupd₁ h₃ with h | hbor_tree
            · exact h
            · simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hbor_tree
              rw [Val.treeSum_fLoanShr_of_canEndMutBor hvalid] at hbor_tree; omega
          · simp [Val.treeSum, fLoanShr] at hmut
        obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
        refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
        · apply hlm
          rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
          rcases State.AnyValTree.of_update hupd₂ hlm' with h₃ | hmut
          · rcases State.AnyValTree.of_update hupd₁ h₃ with h | hbor_tree
            · exact h
            · simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hbor_tree
              rw [Val.treeSum_fLoanMut_of_canEndMutBor hvalid] at hbor_tree; omega
          · simp only [Val.treeSum, fLoanMut] at hmut
            rw [beq_false_of_ne hEq] at hmut
            simp at hmut
        · apply hbm
          rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
          rcases State.AnyValTree.of_update hupd₂ hbm' with h₃ | hmut
          · rcases State.AnyValTree.of_update hupd₁ h₃ with h | hbor_tree
            · exact h
            · apply State.AnyValTree.of_lookup hloan
              simp only [Val.treeSum, fBorMut] at hbor_tree ⊢
              rw [beq_false_of_ne hEq] at hbor_tree
              simp only [Bool.false_eq_true, ite_false, Nat.zero_add] at hbor_tree
              have := Val.treeSum_loanShr_ge (fBorMut ℓ') ℓ v
              omega
          · simp [Val.treeSum, fBorMut] at hmut
    have h_sym : Ω'.UniqueSym := by
      intro σ
      rw [atMostOneSym_iff]
      have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
      have hadd := valStepAdditive_countSym σ
      have hw_src : (Val.loanMut ℓ τ).countSym σ = 0 := rfl
      have hu_dst : (Val.borrowRes ℓ τ_b).countSym σ = 0 := rfl
      have hw_dst : (Val.borrowMut ℓ v).countSym σ ≤ (Val.loanShr ℓ v).countSym σ := by simp [Val.countSym]
      exact AtMostOneOf.of_relocate_seq hadd hamo hloan hlook_bor_mid' hupd_loan hc₂ huniq_loan huniq_bor_mid' hw_src hu_dst hw_dst
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      have hadd := valStepAdditive_countLoanMut ℓ'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        have hz_lm := isZeroOf_countLoanMut_of_freshLoan hnoLoan
        have hv_z : v.countLoanMut ℓ' = 0 := Val.countLoanMut_of_canEndMutBor hvalid ℓ'
        have hz_mid := hz_lm.of_update_zero hadd hlook_2_bor hm₁ huniq_bor_2 (by simp [Val.countLoanMut, hv_z])
        exact AtMostOneOf.of_zero_update hadd hz_mid hlook_mid_loan hm_end huniq_loan_mid (by simp [Val.countLoanMut])
      · have hamo := (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')
        have hw_src : (Val.loanMut ℓ τ).countLoanMut ℓ' = 0 := by simp [Val.countLoanMut, beq_false_of_ne hEq]
        have hu_dst : (Val.borrowRes ℓ τ_b).countLoanMut ℓ' = 0 := rfl
        have hw_dst : (Val.borrowMut ℓ v).countLoanMut ℓ' ≤ (Val.loanShr ℓ v).countLoanMut ℓ' := by simp [Val.countLoanMut]
        exact AtMostOneOf.of_relocate_seq hadd hamo hloan hlook_bor_mid' hupd_loan hc₂ huniq_loan huniq_bor_mid' hw_src hu_dst hw_dst
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      have hadd := valStepAdditive_countBorrowMut ℓ'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        have hz_bm := isZeroOf_countBorrowMut_of_freshLoan hnoLoan
        have hvl_no : v.containsLoan ℓ' = Bool.false :=
          State.FreshLoan.containsLoan_false_of_lookup hnoLoan (State.lookup_of_update hclear₂)
        have hv_bm : v.countBorrowMut ℓ' = 0 := by
          cases hc : v.countBorrowMut ℓ' with
          | zero => rfl
          | succ _ =>
            have hcon := Val.containsLoan_of_containsBorrowMut
              (Val.containsBorrowMut_iff_countBorrowMut_pos.mpr (by rw [hc]; omega))
            rw [hvl_no] at hcon; cases hcon
        have hamo_mid := AtMostOneOf.of_zero_update hadd hz_bm hlook_2_bor hm₁ huniq_bor_2 (by simp [Val.countBorrowMut, hv_bm])
        exact hamo_mid.of_update_le hadd hlook_mid_loan hm_end huniq_loan_mid (by simp [Val.countBorrowMut])
      · have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')
        have hw_src : (Val.loanMut ℓ τ).countBorrowMut ℓ' = 0 := rfl
        have hu_dst : (Val.borrowRes ℓ τ_b).countBorrowMut ℓ' = 0 := rfl
        have hw_dst : (Val.borrowMut ℓ v).countBorrowMut ℓ' ≤ (Val.loanShr ℓ v).countBorrowMut ℓ' := by
          simp only [Val.countBorrowMut]
          rw [beq_false_of_ne hEq]
          simp
        exact AtMostOneOf.of_relocate_seq hadd hamo hloan hlook_bor_mid' hupd_loan hc₂ huniq_loan huniq_bor_mid' hw_src hu_dst hw_dst
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        exfalso
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr'
        have h₂ : Ω₂.AnyValTree (fBorShrRes ℓ') := by
          rcases State.AnyValTree.of_update hm_end hbsr' with hmid | hmut
          · rcases State.AnyValTree.of_update hm₁ hmid with h₂ | hbor_tree
            · exact h₂
            · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hbor_tree
              exact State.AnyValTree.of_lookup (State.lookup_of_update hclear₂) hbor_tree
          · simp [Val.treeSum, fBorShrRes] at hmut
        have hle : ∀ u : Val, u.treeSum (fBorShrRes ℓ') ≤ u.treeSum (fLoanAny ℓ') := by
          intro u; induction u <;> simp only [Val.treeSum, fBorShrRes, fLoanAny] <;> omega
        apply hnoLoan
        rw [State.containsLoan_iff_anyValTree]
        rcases h₂ with ⟨i, u, hi, hp⟩ | ⟨B, hB, u, hu, hp⟩
        · exact Or.inl ⟨i, u, hi, Nat.le_trans hp (hle u)⟩
        · exact Or.inr ⟨B, hB, u, hu, Nat.le_trans hp (hle u)⟩
      · have hbsr_Ω : Ω.containsBorrowShrRes ℓ' := by
          rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
          rcases State.AnyValTree.of_update hupd₂ hbsr' with h₃ | hmut
          · rcases State.AnyValTree.of_update hupd₁ h₃ with h₀ | hbor_tree
            · exact h₀
            · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hbor_tree
              exact State.AnyValTree.of_lookup hloan (by
                have := Val.treeSum_loanShr_ge (fBorShrRes ℓ') ℓ v
                omega)
          · simp [Val.treeSum, fBorShrRes] at hmut
        have hls_Ω := hΩ.borrowShrResHasLoan ℓ' hbsr_Ω
        rw [State.containsLoanShr_iff_anyValTree] at hls_Ω ⊢
        have hls_mid' := State.AnyValTree.to_update_le hloan hupd_loan huniq_loan
          (by simp [Val.treeSum, fLoanShr, beq_false_of_ne hEq,
                Val.treeSum_fLoanShr_of_canEndMutBor hvalid ℓ']) hls_Ω
        exact State.AnyValTree.to_update_le hlook_bor_mid' hc₂ huniq_bor_mid'
          (by simp [Val.treeSum, fLoanShr]) hls_mid'
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      by_cases hEq : ℓ' = ℓ
      · subst hEq
        rw [State.containsLoanMut_iff_anyValTree]
        exact State.AnyValTree.of_lookup (State.lookup_of_update hupd₂)
          (by simp [Val.treeSum, fLoanMut])
      · have hbm_Ω : Ω.containsBorrowMut ℓ' := by
          rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
          rcases State.AnyValTree.of_update hupd₂ hbm' with h₃ | hmut
          · rcases State.AnyValTree.of_update hupd₁ h₃ with h₀ | hbor_tree
            · exact h₀
            · apply State.AnyValTree.of_lookup hloan
              simp only [Val.treeSum, fBorMut, beq_false_of_ne hEq, Bool.false_eq_true, ite_false, Nat.zero_add] at hbor_tree
              have := Val.treeSum_loanShr_ge (fBorMut ℓ') ℓ v
              omega
          · simp [Val.treeSum, fBorMut] at hmut
        have hlm_Ω := hΩ.borrowMutHasLoan ℓ' hbm_Ω
        rw [State.containsLoanMut_iff_anyValTree] at hlm_Ω ⊢
        have hlm_mid' := State.AnyValTree.to_update_le hloan hupd_loan huniq_loan
          (by simp [Val.treeSum, fLoanMut, Val.treeSum_fLoanMut_of_canEndMutBor hvalid ℓ']) hlm_Ω
        exact State.AnyValTree.to_update_le hlook_bor_mid' hc₂ huniq_bor_mid'
          (by simp [Val.treeSum, fLoanMut]) hlm_mid'
    have hl_ns := hΩ.noStackedLoanShr.of_lookup hloan
    simp only [Val.noStackedLoanShr, Bool.and_eq_true] at hl_ns
    have h_ns : Ω'.NoStackedLoanShr :=
      (hΩ.noStackedLoanShr.of_update hupd_loan rfl (Or.inl rfl)).of_update hc₂ hl_ns.2 (Or.inl rfl)
    have h_env : Ω'.EnvIsEnvVal :=
      (hΩ.envIsEnvVal.of_update hupd_loan (fun _ => rfl)).of_update hc₂ (fun _ => by simpa [Val.isEnvVal] using Val.isEnvVal_of_canEndMutBor hvalid)
    have h_slt : Ω'.SharedLoansTyped := by
      have hty_b : EqUpToRegions v.ty τ_b := hΩ.eqUpToRegions_of_loanShr_borrowShrRes hloan (Or.inr hbor)
      intro ℓ'; obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      have hvl : v.badLoanShrTy ℓ' τ_ref = 0 := Classical.byContradiction fun hnz =>
        not_isZeroOf_badLoanShrTy_of_lookup_pos hloan huniq_loan (by simp only [Val.badLoanShrTy]; omega) hzl
      have hvb : v.badBorrowShrResTy ℓ' τ_ref = 0 := Classical.byContradiction fun hnz =>
        IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hloan huniq_loan (by simp only [Val.badBorrowShrResTy]; omega) hzb
      have hzl_m := isZeroOf_badLoanShrTy_of_update_le hzl hloan hupd_loan huniq_loan (Or.inl hnotInShr) (Nat.zero_le _)
      have hzb_m := hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hloan hupd_loan huniq_loan (Nat.zero_le _)
      exact ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl_m hlook_bor_mid' hc₂ huniq_bor_mid'
          (Or.inr (.refMut 0 0 hty_b.symm)) (by simp [Val.badLoanShrTy, hvl]),
        hzb_m.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook_bor_mid' hc₂ huniq_bor_mid'
          (by simp [Val.badBorrowShrResTy, hvb])⟩
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan, h_ns, h_env, h_slt⟩
  | expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    rename_i Ω Ω' h σ σ₀ σ₁ τ₀ τ₁
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [State.abs_map_absId_update hupd]
      exact hΩ.allUniqueAbs
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ' hshr
      have hshr_Ω : Ω.containsLoanShr ℓ' := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd hshr with h | hpos
        · exact h
        · simp [Val.treeSum, fLoanShr] at hpos
      obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr_Ω
      refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
      · apply hlm
        rw [State.containsLoanMut_iff_anyValTree] at hlm' ⊢
        rcases State.AnyValTree.of_update hupd hlm' with h | hpos
        · exact h
        · simp [Val.treeSum, fLoanMut] at hpos
      · apply hbm
        rw [State.containsBorrowMut_iff_anyValTree] at hbm' ⊢
        rcases State.AnyValTree.of_update hupd hbm' with h | hpos
        · exact h
        · simp [Val.treeSum, fBorMut] at hpos
    have h_sym : Ω'.UniqueSym := by
      intro σ'
      rw [atMostOneSym_iff]
      have hadd := valStepAdditive_countSym σ'
      by_cases h0 : σ' = σ₀
      · have hw : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).countSym σ' ≤ 1 := by
          simp [Val.countSym, h0, beq_false_of_ne hne]
        exact AtMostOneOf.of_zero_update hadd (h0 ▸ isZeroOf_countSym_of_freshSym hfresh₀) hlook hupd huniq hw
      · by_cases h1 : σ' = σ₁
        · have hw : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).countSym σ' ≤ 1 := by
            simp [Val.countSym, h1, beq_false_of_ne (Ne.symm hne)]
          exact AtMostOneOf.of_zero_update hadd (h1 ▸ isZeroOf_countSym_of_freshSym hfresh₁) hlook hupd huniq hw
        · have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ')
          have hw : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).countSym σ' ≤ (Val.sym σ (.pair τ₀ τ₁)).countSym σ' := by
            simp [Val.countSym, beq_false_of_ne h0, beq_false_of_ne h1]
          exact hamo.of_update_le hadd hlook hupd huniq hw
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      have hamo := (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')
      have hadd := valStepAdditive_countLoanMut ℓ'
      have hw : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).countLoanMut ℓ' ≤ (Val.sym σ (.pair τ₀ τ₁)).countLoanMut ℓ' := by
        simp [Val.countLoanMut]
      exact hamo.of_update_le hadd hlook hupd huniq hw
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')
      have hadd := valStepAdditive_countBorrowMut ℓ'
      have hw : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).countBorrowMut ℓ' ≤ (Val.sym σ (.pair τ₀ τ₁)).countBorrowMut ℓ' := by
        simp [Val.countBorrowMut]
      exact hamo.of_update_le hadd hlook hupd huniq hw
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr'
      rcases State.AnyValTree.of_update hupd hbsr' with hbsr_Ω | hpos
      · have hls_Ω := hΩ.borrowShrResHasLoan ℓ' ((State.containsBorrowShrRes_iff_anyValTree _ _).mpr hbsr_Ω)
        rw [State.containsLoanShr_iff_anyValTree] at hls_Ω ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq (by simp [Val.treeSum, fLoanShr]) hls_Ω
      · simp [Val.treeSum, fBorShrRes] at hpos
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      rw [State.containsBorrowMut_iff_anyValTree] at hbm'
      rcases State.AnyValTree.of_update hupd hbm' with hbm_Ω | hpos
      · have hlm_Ω := hΩ.borrowMutHasLoan ℓ' ((State.containsBorrowMut_iff_anyValTree _ _).mpr hbm_Ω)
        rw [State.containsLoanMut_iff_anyValTree] at hlm_Ω ⊢
        exact State.AnyValTree.to_update_le hlook hupd huniq (by simp [Val.treeSum, fLoanMut]) hlm_Ω
      · simp [Val.treeSum, fBorMut] at hpos
    have h_env : Ω'.EnvIsEnvVal :=
      hΩ.envIsEnvVal.of_update hupd (fun _ => rfl)
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan,
      hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl), h_env,
      fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
        ⟨τ_ref, isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inr (.refl _)) (Nat.le_refl 0),
          hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq (Nat.le_refl 0)⟩⟩
  | endAbstraction hm hA hrel huniq =>
    rename_i Ω Ω' A
    have h_all : Ω'.AllUniqueAbs := by
      unfold State.AllUniqueAbs
      rw [hrel.abs_eq]
      exact hΩ.allUniqueAbs.removeAbs A.absId
    have h_noMixed : Ω'.NoMixedLoans := by
      intro ℓ hshr
      have hshr_rem : (Ω.removeAbs A.absId).containsLoanShr ℓ := by
        by_cases h : (Ω.removeAbs A.absId).containsLoanShr ℓ
        · exact h
        · exfalso; exact (hrel.not_containsLoanShr h) hshr
      have hshr_Ω : Ω.containsLoanShr ℓ := by
        rcases hshr_rem with ⟨id, v, hg, hcon⟩ | ⟨B, hB, hcon⟩
        · exact Or.inl ⟨id, v, hg, hcon⟩
        · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩
      obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr_Ω
      refine ⟨fun hlm' => ?_, fun hbm' => ?_⟩
      · apply hlm
        have hlm_rem : (Ω.removeAbs A.absId).containsLoanMut ℓ := by
          by_cases h : (Ω.removeAbs A.absId).containsLoanMut ℓ
          · exact h
          · exfalso; exact (hrel.not_containsLoanMut h) hlm'
        rcases hlm_rem with ⟨id, v, hg, hcon⟩ | ⟨B, hB, hcon⟩
        · exact Or.inl ⟨id, v, hg, hcon⟩
        · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩
      · have hno_rem : ¬ (Ω.removeAbs A.absId).containsBorrowMut ℓ := fun h => by
          rcases h with ⟨id, v, hg, hcon⟩ | ⟨B, hB, hcon⟩
          · exact hbm (Or.inl ⟨id, v, hg, hcon⟩)
          · exact hbm (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
        have hno_vals : ∀ w ∈ A.vals, w.containsBorrowMut ℓ = Bool.false := fun w hw => by
          cases hc : w.containsBorrowMut ℓ
          · rfl
          · exfalso
            have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
            exact hbm (Or.inr ⟨A, hmemA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩)
        exact (hrel.not_containsBorrowMut hno_rem hno_vals) hbm'
    have h_sym : Ω'.UniqueSym := by
      intro σ'
      rw [atMostOneSym_iff]
      have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ')
      rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
      have hle := absSumCnt_removeAbs_le (Val.countSym σ') Ω.abs A.absId
      have hamo_rem : AtMostOneOf (Val.countSym σ') (Ω.removeAbs A.absId) :=
        ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
      exact hrel.preserves_atMostOneSym σ' hamo_rem
    have h_loanMut : Ω'.UniqueLoanMut := by
      intro ℓ'
      rw [atMostOneLoanMut_iff]
      have hamo := (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')
      rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
      have hle := absSumCnt_removeAbs_le (Val.countLoanMut ℓ') Ω.abs A.absId
      have hamo_rem : AtMostOneOf (Val.countLoanMut ℓ') (Ω.removeAbs A.absId) :=
        ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
      exact hrel.preserves_atMostOneLoanMut ℓ' hamo_rem
    have h_borMut : Ω'.UniqueBorrowMut := by
      intro ℓ'
      rw [atMostOneBorrowMut_iff]
      have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')
      rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
      have hfind := absSumCnt_removeAbs_add_of_find (Val.countBorrowMut ℓ') (As := Ω.abs) hA
      by_cases hpos : 1 ≤ listSumCnt (Val.countBorrowMut ℓ') A.vals
      · have habs_rem_z : absSumCnt (Val.countBorrowMut ℓ') (Ω.removeAbs A.absId).abs = 0 := by
          change absSumCnt (Val.countBorrowMut ℓ') (Ω.abs.filter (fun B => B.absId != A.absId)) = 0
          omega
        have henv_z : ∀ id v, (Ω.removeAbs A.absId) id = some v → (Val.countBorrowMut ℓ') v = 0 := by
          intro id v hg
          cases hc : (Val.countBorrowMut ℓ') v with
          | zero => rfl
          | succ n =>
            exfalso
            apply hcross
            refine ⟨⟨id, v, hg, by omega⟩, by omega⟩
        have hz : IsZeroOf (Val.countBorrowMut ℓ') (Ω.removeAbs A.absId) := ⟨henv_z, habs_rem_z⟩
        have hsum_le : listSumCnt (Val.countBorrowMut ℓ') A.vals ≤ 1 := by omega
        exact hrel.preserves_atMostOneBorrowMut_of_zero hz hsum_le
      · have hzero : listSumCnt (Val.countBorrowMut ℓ') A.vals = 0 := by omega
        have hle := absSumCnt_removeAbs_le (Val.countBorrowMut ℓ') Ω.abs A.absId
        have hamo_rem : AtMostOneOf (Val.countBorrowMut ℓ') (Ω.removeAbs A.absId) :=
          ⟨hcnt, hpair, Nat.le_trans hle habs, fun ⟨he, ha⟩ => hcross ⟨he, Nat.le_trans ha hle⟩⟩
        exact hrel.preserves_atMostOneBorrowMut_of_zero_sum hamo_rem hzero
    have h_borShrRes : Ω'.BorrowShrResHasLoan := by
      intro ℓ' hbsr'
      have hbsr_Ω : Ω.containsBorrowShrRes ℓ' := by
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr' ⊢
        rcases hrel.fBorShrRes_imp hbsr' with hrem | ⟨u, hu, hp⟩
        · rcases hrem with hE | ⟨B, hB, u, hu, hp⟩
          · exact Or.inl hE
          · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, u, hu, hp⟩
        · exact Or.inr ⟨A, List.mem_of_find?_eq_some hA, u, hu, hp⟩
      have hls_Ω := (State.containsLoanShr_iff_anyValTree _ _).mp (hΩ.borrowShrResHasLoan ℓ' hbsr_Ω)
      rcases State.AnyValTree.to_removeAbs hA huniq hls_Ω with hls_rem | ⟨u, hu, hp⟩
      · exact (State.containsLoanShr_iff_anyValTree _ _).mpr (hrel.to_anyValTree hls_rem)
      · rw [(hrel.vals_treeSum_loans_zero ℓ' u hu).1] at hp; omega
    have h_borMutLoan : Ω'.BorrowMutHasLoan := by
      intro ℓ' hbm'
      have hbm_Ω : Ω.containsBorrowMut ℓ' := by
        by_cases h : Ω.containsBorrowMut ℓ'
        · exact h
        · exfalso
          have hno_rem : ¬ (Ω.removeAbs A.absId).containsBorrowMut ℓ' := fun hr => by
            rcases hr with ⟨id, v, hg, hcon⟩ | ⟨B, hB, hcon⟩
            · exact h (Or.inl ⟨id, v, hg, hcon⟩)
            · exact h (Or.inr ⟨B, (List.mem_filter.mp hB).1, hcon⟩)
          have hno_vals : ∀ w ∈ A.vals, w.containsBorrowMut ℓ' = Bool.false := fun w hw => by
            cases hc : w.containsBorrowMut ℓ'
            · rfl
            · exfalso
              exact h (Or.inr ⟨A, List.mem_of_find?_eq_some hA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩)
          exact (hrel.not_containsBorrowMut hno_rem hno_vals) hbm'
      have hlm_Ω := (State.containsLoanMut_iff_anyValTree _ _).mp (hΩ.borrowMutHasLoan ℓ' hbm_Ω)
      rcases State.AnyValTree.to_removeAbs hA huniq hlm_Ω with hlm_rem | ⟨u, hu, hp⟩
      · exact (State.containsLoanMut_iff_anyValTree _ _).mpr (hrel.to_anyValTree hlm_rem)
      · rw [(hrel.vals_treeSum_loans_zero ℓ' u hu).2] at hp; omega
    exact ⟨h_all, h_noMixed, h_sym, h_loanMut, h_borMut, h_borShrRes, h_borMutLoan,
      hrel.preserves_noStackedLoanShr (hΩ.noStackedLoanShr.removeAbs A.absId),
      hrel.preserves_envIsEnvVal (hΩ.envIsEnvVal.removeAbs A.absId),
      hrel.preserves_sharedLoansTyped fun ℓ' => by
        obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
        have hfind := absSumCnt_removeAbs_add_of_find (Val.badBorrowShrResTy ℓ' τ_ref) (As := Ω.abs) hA
        have := hzb.2
        exact ⟨τ_ref, hzl.of_removeAbs A.absId, hzb.of_removeAbs A.absId, by omega⟩⟩
  | seq h₁ h₂ ih₁ ih₂ =>
    exact ih₂ (ih₁ hΩ)
  | none =>
    exact hΩ


theorem CopyVal.canTakeMutBor_true {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') : v'.canTakeMutBor = Bool.true := by
  induction hcopy with
  | scalar _ | sharedBorrow _ | sym _ _ => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.canTakeMutBor, ih₀, ih₁]

theorem CopyVal.treeSum_fLoanShr_eq_zero {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (ℓ : Loan) :
    v'.treeSum (fLoanShr ℓ) = 0 :=
  Val.treeSum_fLoanShr_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor hcopy.canTakeMutBor_true) ℓ

theorem CopyVal.treeSum_fLoanMut_eq_zero {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (ℓ : Loan) :
    v'.treeSum (fLoanMut ℓ) = 0 :=
  Val.treeSum_fLoanMut_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor hcopy.canTakeMutBor_true) ℓ

theorem CopyVal.countLoanMut_eq_zero {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (ℓ : Loan) :
    v'.countLoanMut ℓ = 0 :=
  Val.countLoanMut_of_canEndMutBor (Val.canEndMutBor_of_canTakeMutBor hcopy.canTakeMutBor_true) ℓ

theorem CopyVal.countBorrowMut_eq_zero {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (ℓ : Loan) :
    v'.countBorrowMut ℓ = 0 := by
  induction hcopy with
  | scalar l => cases l <;> rfl
  | sharedBorrow | sym => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.countBorrowMut, ih₀, ih₁]

theorem CopyVal.treeSum_fBorMut_eq_zero {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (ℓ : Loan) :
    v'.treeSum (fBorMut ℓ) = 0 :=
  (Val.treeSum_borMut_eq ℓ v').trans (hcopy.countBorrowMut_eq_zero ℓ)

theorem CopyVal.countSym_le_one {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (σ : SymId) :
    v'.countSym σ ≤ 1 := by
  induction hcopy with
  | scalar l => cases l <;> simp [Val.countSym]
  | sharedBorrow => simp [Val.countSym]
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih => exact ih
  | sumRight _ ih => exact ih
  | pair hc₀ hc₁ hdisj ih₀ ih₁ =>
    rename_i v₀ v'₀ v₁ v'₁
    simp only [Val.countSym]
    by_cases hpos₀ : 1 ≤ v'₀.countSym σ
    · have hcon₀ : v'₀.containsSym σ = Bool.true :=
        (Val.containsSym_iff_countSym_pos).mpr hpos₀
      have hcon₁ : v'₁.containsSym σ = Bool.false := hdisj σ hcon₀
      have hz₁ : v'₁.countSym σ = 0 := by
        cases hc : v'₁.countSym σ with
        | zero => rfl
        | succ n =>
          have ht := (Val.containsSym_iff_countSym_pos (v := v'₁) (σ := σ)).mpr (by omega)
          rw [hcon₁] at ht; cases ht
      omega
    · have hz₀ : v'₀.countSym σ = 0 := by omega
      omega
  | sym _ _ =>
    simp only [Val.countSym]
    split <;> omega

theorem CopyVal.freshSym_of_countSym_pos {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (σ : SymId) (hpos : 1 ≤ v'.countSym σ) :
    Ω.FreshSym σ := by
  induction hcopy with
  | scalar l => cases l <;> simp [Val.countSym] at hpos
  | sharedBorrow => simp [Val.countSym] at hpos
  | sharedLoan _ ih => exact ih hpos
  | sumLeft _ ih => exact ih hpos
  | sumRight _ ih => exact ih hpos
  | @pair v₀ v'₀ v₁ v'₁ _ _ _ ih₀ ih₁ =>
    simp only [Val.countSym] at hpos
    by_cases h : 1 ≤ v'₀.countSym σ
    · exact ih₀ h
    · exact ih₁ (by omega)
  | @sym σ_in σ_out τ _ hfresh =>
    simp only [Val.countSym] at hpos
    split at hpos
    · rename_i hEq
      have : σ = σ_out := eq_of_beq hEq
      subst this
      exact hfresh
    · omega

theorem State.anyValTree_set_of_treeSum_zero {f : Val → Nat} {Ω : State} {id : Ident}
    (hnone : Ω id = none) {v : Val} (hz : v.treeSum f = 0) :
    (Ω.set id v).AnyValTree f ↔ Ω.AnyValTree f := by
  simp only [State.AnyValTree, State.set_abs]
  constructor
  · rintro (⟨id', u, hg, hp⟩ | hA)
    · by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hg; injection hg with hu; subst hu; omega
      · rw [State.set_ne Ω v heq] at hg; exact Or.inl ⟨id', u, hg, hp⟩
    · exact Or.inr hA
  · rintro (⟨id', u, hg, hp⟩ | hA)
    · have heq : id' ≠ id := fun h => by subst h; rw [hnone] at hg; cases hg
      refine Or.inl ⟨id', u, ?_, hp⟩
      rw [State.set_ne Ω v heq, hg]
    · exact Or.inr hA

theorem CopyVal.containsBorrowShrRes_imp {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') {ℓ : Loan} (h : v'.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction hcopy with
  | scalar _ | sym _ _ => simp [Val.containsBorrowShrRes] at h
  | sharedBorrow _ => exact h
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih =>
    simpa [Val.containsBorrowShrRes] using ih (by simpa [Val.containsBorrowShrRes] using h)
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h ⊢
    exact h.imp ih₀ ih₁

theorem CopyVal.badBorrowShrResTy_le {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') (ℓ : Loan) (τ_ref : Ty) :
    v'.badBorrowShrResTy ℓ τ_ref ≤ v.badBorrowShrResTy ℓ τ_ref := by
  induction hcopy with
  | scalar _ | sym _ _ => simp [Val.badBorrowShrResTy]
  | sharedBorrow _ _ => exact Nat.le_refl _
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => simpa [Val.badBorrowShrResTy] using ih
  | pair _ _ _ ih₀ ih₁ => simp only [Val.badBorrowShrResTy]; omega

/-- Copying a backed value into a fresh environment binding preserves `State.WF`. -/
theorem CopyVal.preserves_wf {m : SymMode} {Ω : State} {v v' : Val}
    (hΩ : Ω.WF) (hcopy : CopyVal m Ω v v')
    (hbacked : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true → Ω.containsLoanShr ℓ)
    {id : Ident} (hfresh : Ω id = none)
    (hbad_bsr : ∀ ℓ τ_ref, IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω →
      v.badBorrowShrResTy ℓ τ_ref = 0 := by intro _ _ _; rfl) :
    (Ω.set id v').WF := by
  have hz_shr := hcopy.treeSum_fLoanShr_eq_zero
  have hz_mut := hcopy.treeSum_fLoanMut_eq_zero
  have hz_bm := hcopy.treeSum_fBorMut_eq_zero
  have hz_cnt_mut := hcopy.countLoanMut_eq_zero
  have hz_cnt_bm := hcopy.countBorrowMut_eq_zero
  have hsym_le := hcopy.countSym_le_one
  refine ⟨hΩ.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_,
    hΩ.noStackedLoanShr.set id (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero hz_shr).2,
    hΩ.envIsEnvVal.set id (Val.isEnvVal_of_canTakeMutBor hcopy.canTakeMutBor_true), ?_⟩
  · intro ℓ
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_shr ℓ),
        ← State.containsLoanShr_iff_anyValTree]
    intro hshr
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr
    refine ⟨?_, ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_mut ℓ),
          ← State.containsLoanMut_iff_anyValTree]
      exact hlm
    · rw [State.containsBorrowMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_bm ℓ),
          ← State.containsBorrowMut_iff_anyValTree]
      exact hbm
  · intro σ
    rw [atMostOneSym_iff]
    by_cases hpos : 1 ≤ v'.countSym σ
    · have hfr := hcopy.freshSym_of_countSym_pos σ hpos
      have hz := isZeroOf_countSym_of_freshSym hfr
      exact AtMostOneOf.of_zero_set hz id (hsym_le σ)
    · have hz : v'.countSym σ = 0 := by omega
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ)).of_set_zero hfresh hz
  · intro ℓ
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ)).of_set_zero hfresh (hz_cnt_mut ℓ)
  · intro ℓ
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)).of_set_zero hfresh (hz_cnt_bm ℓ)
  · intro ℓ hbsr
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_shr ℓ),
        ← State.containsLoanShr_iff_anyValTree]
    rcases hbsr with ⟨id', w, hid', hc⟩ | hA
    · by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hid'; injection hid' with hw; subst hw
        exact hbacked ℓ (hcopy.containsBorrowShrRes_imp hc)
      · rw [State.set_ne _ _ heq] at hid'
        exact hΩ.borrowShrResHasLoan ℓ (Or.inl ⟨id', w, hid', hc⟩)
    · rw [State.set_abs] at hA
      exact hΩ.borrowShrResHasLoan ℓ (Or.inr hA)
  · intro ℓ hbm
    rw [State.containsBorrowMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_bm ℓ),
        ← State.containsBorrowMut_iff_anyValTree] at hbm
    rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_of_treeSum_zero hfresh (hz_mut ℓ),
        ← State.containsLoanMut_iff_anyValTree]
    exact hΩ.borrowMutHasLoan ℓ hbm
  · intro ℓ
    obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
    have hcnt_eq : ∀ u : Val, u.countLoanShr ℓ = u.treeSum (fLoanShr ℓ) := fun u => by
      induction u <;> simp_all [Val.countLoanShr, Val.treeSum, fLoanShr]
    have hv'_l : v'.badLoanShrTy ℓ τ_ref = 0 := by
      have := Val.badLoanShrTy_le_countLoanShr ℓ τ_ref v'
      rw [hcnt_eq, hz_shr ℓ] at this; omega
    have hv'_b : v'.badBorrowShrResTy ℓ τ_ref = 0 := by
      have := hcopy.badBorrowShrResTy_le ℓ τ_ref
      have := hbad_bsr ℓ τ_ref hzb; omega
    exact ⟨τ_ref, hzl.of_set_zero_general id hv'_l, hzb.of_set_zero_general id hv'_b⟩


theorem AtMostOneOf.of_set_eq {cnt : Val → Nat} {Ω : State} {i : Ident} {v v' : Val}
    (heq : cnt v' = cnt v) (hamo : AtMostOneOf cnt (Ω.set i v)) :
    AtMostOneOf cnt (Ω.set i v') := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨?_, ?_, habs, ?_⟩
  · intro i' w hi'
    by_cases he : i' = i
    · subst he; rw [State.set_self] at hi'; injection hi' with hw; subst hw
      rw [heq]; exact hcnt i' v (State.set_self ..)
    · rw [State.set_ne _ _ he] at hi'
      exact hcnt i' w (by rw [State.set_ne _ _ he]; exact hi')
  · intro i₁ i₂ w₁ w₂ hne h₁ h₂ hp₁
    by_cases he₁ : i₁ = i
    · subst he₁
      rw [State.set_self] at h₁; injection h₁ with hw₁; subst hw₁
      rw [State.set_ne _ _ hne.symm] at h₂
      have hp₁' : 1 ≤ cnt v := by rwa [heq] at hp₁
      have h₂' : (Ω.set i₁ v) i₂ = some w₂ := by rw [State.set_ne _ _ hne.symm]; exact h₂
      exact hpair i₁ i₂ v w₂ hne (State.set_self ..) h₂' hp₁'
    · rw [State.set_ne _ _ he₁] at h₁
      have h₁' : (Ω.set i v) i₁ = some w₁ := by rw [State.set_ne _ _ he₁]; exact h₁
      by_cases he₂ : i₂ = i
      · subst he₂
        rw [State.set_self] at h₂; injection h₂ with hw₂; subst hw₂
        rw [heq]
        exact hpair i₁ i₂ w₁ v hne h₁' (State.set_self ..) hp₁
      · rw [State.set_ne _ _ he₂] at h₂
        have h₂' : (Ω.set i v) i₂ = some w₂ := by rw [State.set_ne _ _ he₂]; exact h₂
        exact hpair i₁ i₂ w₁ w₂ hne h₁' h₂' hp₁
  · rintro ⟨⟨i', w, hi', hp⟩, ha⟩
    by_cases he : i' = i
    · subst he; rw [State.set_self] at hi'; injection hi' with hw; subst hw
      have hp' : 1 ≤ cnt v := by rwa [heq] at hp
      exact hcross ⟨⟨i', v, (State.set_self ..), hp'⟩, ha⟩
    · rw [State.set_ne _ _ he] at hi'
      exact hcross ⟨⟨i', w, by rw [State.set_ne _ _ he]; exact hi', hp⟩, ha⟩

theorem AtMostOneOf.isZeroOf_of_set {cnt : Val → Nat} {Ω : State} {id : Ident} {v : Val}
    (hnone : Ω id = none) (hamo : AtMostOneOf cnt (Ω.set id v)) (hpos : 1 ≤ cnt v) :
    IsZeroOf cnt Ω := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  refine ⟨?_, ?_⟩
  · intro id' w hw
    have hne : id ≠ id' := fun he => by subst he; rw [hnone] at hw; cases hw
    have hget_id : (Ω.set id v) id = some v := State.set_self ..
    have hget_id' : (Ω.set id v) id' = some w := by rw [State.set_ne _ _ hne.symm]; exact hw
    exact hpair id id' v w hne hget_id hget_id' hpos
  · by_cases hc : absSumCnt cnt Ω.abs = 0
    · exact hc
    · have h1 : 1 ≤ absSumCnt cnt Ω.abs := by omega
      have h2 : 1 ≤ absSumCnt cnt (Ω.set id v).abs := by rwa [State.set_abs]
      have hex : ∃ id' v', (Ω.set id v) id' = some v' ∧ 1 ≤ cnt v' :=
        ⟨id, v, State.set_self .., hpos⟩
      exact False.elim (hcross ⟨hex, h2⟩)

theorem State.anyValTree_set_eq {f : Val → Nat} (Ω : State) (i : Ident) {v v' : Val}
    (heq : v'.treeSum f = v.treeSum f) :
    (Ω.set i v').AnyValTree f ↔ (Ω.set i v).AnyValTree f := by
  simp only [State.AnyValTree, State.set_abs]
  have henv : (∃ id w, (Ω.set i v') id = some w ∧ 1 ≤ w.treeSum f) ↔
      (∃ id w, (Ω.set i v) id = some w ∧ 1 ≤ w.treeSum f) := by
    constructor <;> rintro ⟨id, w, hg, hc⟩ <;> by_cases he : id = i
    · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
      exact ⟨id, v, State.set_self .., heq ▸ hc⟩
    · rw [State.set_ne _ _ he] at hg
      exact ⟨id, w, by rw [State.set_ne _ _ he]; exact hg, hc⟩
    · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
      exact ⟨id, v', State.set_self .., heq.symm ▸ hc⟩
    · rw [State.set_ne _ _ he] at hg
      exact ⟨id, w, by rw [State.set_ne _ _ he]; exact hg, hc⟩
  rw [henv]

theorem State.WF.of_set_eq_counts {Ω : State} {i : Ident} {v v' : Val}
    (h : (Ω.set i v).WF)
    (h_shr : ∀ ℓ, v'.treeSum (fLoanShr ℓ) = v.treeSum (fLoanShr ℓ))
    (h_mut : ∀ ℓ, v'.treeSum (fLoanMut ℓ) = v.treeSum (fLoanMut ℓ))
    (h_bm : ∀ ℓ, v'.treeSum (fBorMut ℓ) = v.treeSum (fBorMut ℓ))
    (h_bsr : ∀ ℓ, v'.treeSum (fBorShrRes ℓ) = v.treeSum (fBorShrRes ℓ))
    (h_sym : ∀ σ, v'.countSym σ = v.countSym σ)
    (h_lm : ∀ ℓ, v'.countLoanMut ℓ = v.countLoanMut ℓ)
    (h_lbm : ∀ ℓ, v'.countBorrowMut ℓ = v.countBorrowMut ℓ)
    (h_ns : v'.noStackedLoanShr = v.noStackedLoanShr := by rfl)
    (h_env : v'.isEnvVal = v.isEnvVal := by rfl)
    (h_bad_l : ∀ ℓ τ_ref, v'.badLoanShrTy ℓ τ_ref = v.badLoanShrTy ℓ τ_ref := by intro _ _; rfl)
    (h_bad_b : ∀ ℓ τ_ref, v'.badBorrowShrResTy ℓ τ_ref = v.badBorrowShrResTy ℓ τ_ref := by intro _ _; rfl) :
    (Ω.set i v').WF := by
  refine ⟨h.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hshr
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_eq Ω i (h_shr ℓ),
        ← State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm, hbm⟩ := h.noMixedLoans ℓ hshr
    refine ⟨?_, ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_eq Ω i (h_mut ℓ),
          ← State.containsLoanMut_iff_anyValTree]
      exact hlm
    · rw [State.containsBorrowMut_iff_anyValTree, State.anyValTree_set_eq Ω i (h_bm ℓ),
          ← State.containsBorrowMut_iff_anyValTree]
      exact hbm
  · intro σ; rw [atMostOneSym_iff]
    exact AtMostOneOf.of_set_eq (h_sym σ) ((atMostOneSym_iff).mp (h.uniqueSym σ))
  · intro ℓ; rw [atMostOneLoanMut_iff]
    exact AtMostOneOf.of_set_eq (h_lm ℓ) ((atMostOneLoanMut_iff).mp (h.uniqueLoanMut ℓ))
  · intro ℓ; rw [atMostOneBorrowMut_iff]
    exact AtMostOneOf.of_set_eq (h_lbm ℓ) ((atMostOneBorrowMut_iff).mp (h.uniqueBorrowMut ℓ))
  · intro ℓ hbsr
    rw [State.containsBorrowShrRes_iff_anyValTree, State.anyValTree_set_eq Ω i (h_bsr ℓ),
        ← State.containsBorrowShrRes_iff_anyValTree] at hbsr
    rw [State.containsLoanShr_iff_anyValTree, State.anyValTree_set_eq Ω i (h_shr ℓ),
        ← State.containsLoanShr_iff_anyValTree]
    exact h.borrowShrResHasLoan ℓ hbsr
  · intro ℓ hbm
    rw [State.containsBorrowMut_iff_anyValTree, State.anyValTree_set_eq Ω i (h_bm ℓ),
        ← State.containsBorrowMut_iff_anyValTree] at hbm
    rw [State.containsLoanMut_iff_anyValTree, State.anyValTree_set_eq Ω i (h_mut ℓ),
        ← State.containsLoanMut_iff_anyValTree]
    exact h.borrowMutHasLoan ℓ hbm
  · refine ⟨fun id' w hg => ?_, h.noStackedLoanShr.2⟩
    by_cases he : id' = i
    · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
      rw [h_ns]; exact h.noStackedLoanShr.1 id' v (State.set_self ..)
    · rw [State.set_ne _ _ he] at hg
      exact h.noStackedLoanShr.1 id' w (by rw [State.set_ne _ _ he]; exact hg)
  · intro id' w hg
    by_cases he : id' = i
    · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
      rw [h_env]; exact h.envIsEnvVal id' v (State.set_self ..)
    · rw [State.set_ne _ _ he] at hg
      exact h.envIsEnvVal id' w (by rw [State.set_ne _ _ he]; exact hg)
  · intro ℓ
    obtain ⟨τ_ref, hzl, hzb⟩ := h.sharedLoansTyped ℓ
    refine ⟨τ_ref, ⟨fun id' w hg => ?_, hzl.2⟩, ⟨fun id' w hg => ?_, hzb.2⟩⟩
    · by_cases he : id' = i
      · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
        rw [h_bad_l]; exact hzl.1 id' v (State.set_self ..)
      · rw [State.set_ne _ _ he] at hg
        exact hzl.1 id' w (by rw [State.set_ne _ _ he]; exact hg)
    · by_cases he : id' = i
      · subst he; rw [State.set_self] at hg; injection hg with hw; subst hw
        rw [h_bad_b]; exact hzb.1 id' v (State.set_self ..)
      · rw [State.set_ne _ _ he] at hg
        exact hzb.1 id' w (by rw [State.set_ne _ _ he]; exact hg)

theorem State.WF.set_left {Ω : State} {i : Ident} {v : Val} {τ₁ : Ty}
    (h : (Ω.set i v).WF) : (Ω.set i (v.left τ₁)).WF :=
  h.of_set_eq_counts (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem State.WF.set_right {Ω : State} {i : Ident} {v : Val} {τ₀ : Ty}
    (h : (Ω.set i v).WF) : (Ω.set i (v.right τ₀)).WF :=
  h.of_set_eq_counts (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem EvalOp.preserves_allUniqueAbs {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (h : Ω.AllUniqueAbs) : Ω'.AllUniqueAbs := by
  induction heval with
  | move _ _ _ hupd _ =>
    unfold State.AllUniqueAbs at h ⊢; rwa [State.abs_map_absId_update hupd]
  | copy _ _ | const _ => exact h
  | sumLeft _ ih | sumRight _ ih => exact ih h
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ h)

theorem EvalOp.containsLoanShr_imp {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') {ℓ : Loan} (hshr : Ω'.containsLoanShr ℓ) :
    Ω.containsLoanShr ℓ := by
  induction heval with
  | move _ _ _ hupd _ =>
    rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
    rcases State.AnyValTree.of_update hupd hshr with h | hbot
    · exact h
    · simp [Val.treeSum, fLoanShr] at hbot
  | copy _ _ | const _ => exact hshr
  | sumLeft _ ih | sumRight _ ih => exact ih hshr
  | pair _ _ _ ih₀ ih₁ => exact ih₀ (ih₁ hshr)

private theorem EvalOp.preserves_containsLoanShr {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hΩ : Ω.AllUniqueAbs) {ℓ : Loan}
    (hshr : Ω.containsLoanShr ℓ) : Ω'.containsLoanShr ℓ := by
  induction heval with
  | move _ hlook hvalid hupd _ =>
    rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
    exact State.AnyValTree.to_update_le hlook hupd (hΩ.uniqueAbsIn _)
      (by rw [Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid ℓ]; omega) hshr
  | copy _ _ | const _ => exact hshr
  | sumLeft _ ih | sumRight _ ih => exact ih hΩ hshr
  | @pair _ _ _ _ _ _ _ heval₀ _ _ ih₀ ih₁ =>
    exact ih₁ (heval₀.preserves_allUniqueAbs hΩ) (ih₀ hΩ hshr)

private theorem EvalOp.preserves_containsLoanMut {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hΩ : Ω.AllUniqueAbs) {ℓ : Loan}
    (hlm : Ω.containsLoanMut ℓ) : Ω'.containsLoanMut ℓ := by
  induction heval with
  | move _ hlook hvalid hupd _ =>
    rw [State.containsLoanMut_iff_anyValTree] at hlm ⊢
    exact State.AnyValTree.to_update_le hlook hupd (hΩ.uniqueAbsIn _)
      (by rw [Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hvalid ℓ]; omega) hlm
  | copy _ _ | const _ => exact hlm
  | sumLeft _ ih | sumRight _ ih => exact ih hΩ hlm
  | @pair _ _ _ _ _ _ _ heval₀ _ _ ih₀ ih₁ =>
    exact ih₁ (heval₀.preserves_allUniqueAbs hΩ) (ih₀ hΩ hlm)

theorem EvalOp.canTakeMutBor_true {m : SymMode} {Ω₀ : State} {op : Operand} {v : Val} {Ω₁ : State}
    (heval : EvalOp m Ω₀ op v Ω₁) : v.canTakeMutBor = Bool.true := by
  induction heval with
  | move _ _ hvalid _ _ => exact hvalid
  | copy _ hcopy => exact hcopy.canTakeMutBor_true
  | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.canTakeMutBor, ih₀, ih₁]

theorem EvalOp.isZeroOf_countBorrowMut {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hΩ : Ω.AllUniqueAbs) {ℓ : Loan}
    (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω) :
    v.countBorrowMut ℓ = 0 ∧ IsZeroOf (Val.countBorrowMut ℓ) Ω' := by
  induction heval with
  | @move Ω_st Ω_fin p h v_m hres hlook _ hupd _ =>
    have hadd := valStepAdditive_countBorrowMut ℓ
    have huniq := hΩ.uniqueAbsIn h
    have hin : h.insideAbs = Bool.false := hres.insideAbs_false_of_ne_imm (by decide)
    obtain ⟨hf, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle, heq⟩ := hf hin
    have hv₀_z := hz.1 id v₀ hv₀
    simp only [Val.countBorrowMut] at heq
    have hu_z : v_m.countBorrowMut ℓ = 0 := by omega
    have hv₀'_z : v₀'.countBorrowMut ℓ = 0 := by omega
    have hz' : IsZeroOf (Val.countBorrowMut ℓ) (Ω_st.set id v₀') := by
      refine ⟨?_, by rw [State.set_abs]; exact hz.2⟩
      intro id' w hw
      by_cases he : id' = id
      · subst he; rw [State.set_self] at hw; injection hw with hw; subst hw; exact hv₀'_z
      · rw [State.set_ne _ _ he] at hw; exact hz.1 id' w hw
    exact ⟨hu_z, hz'⟩
  | copy _ hcopy => exact ⟨hcopy.countBorrowMut_eq_zero ℓ, hz⟩
  | const _ => exact ⟨rfl, hz⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hΩ hz
  | @pair _ Ω_mid _ _ _ v_a v_b heval_a _ _ ih₀ ih₁ =>
    have ⟨hv₀_z, hz₁⟩ := ih₀ hΩ hz
    have ⟨hv₁_z, hz₂⟩ := ih₁ (heval_a.preserves_allUniqueAbs hΩ) hz₁
    exact ⟨by simp [Val.countBorrowMut, hv₀_z, hv₁_z], hz₂⟩

theorem EvalOp.isZeroOf_countSym {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hΩ : Ω.AllUniqueAbs) {σ : SymId}
    (hz : IsZeroOf (Val.countSym σ) Ω) :
    IsZeroOf (Val.countSym σ) Ω' := by
  induction heval with
  | @move Ω_st Ω_fin p h v_m hres hlook _ hupd _ =>
    have hadd := valStepAdditive_countSym σ
    have huniq := hΩ.uniqueAbsIn h
    have hin : h.insideAbs = Bool.false := hres.insideAbs_false_of_ne_imm (by decide)
    obtain ⟨hf, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
    obtain ⟨id, v₀, v₀', hv₀, rfl, hle, heq⟩ := hf hin
    have hv₀_z := hz.1 id v₀ hv₀
    simp only [Val.countSym] at heq
    have hv₀'_z : v₀'.countSym σ = 0 := by omega
    refine ⟨?_, by rw [State.set_abs]; exact hz.2⟩
    intro id' w hw
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hw; injection hw with hw; subst hw; exact hv₀'_z
    · rw [State.set_ne _ _ he] at hw; exact hz.1 id' w hw
  | copy _ _ | const _ => exact hz
  | sumLeft _ ih | sumRight _ ih => exact ih hΩ hz
  | @pair _ Ω_mid _ _ _ _ _ heval_a _ _ ih₀ ih₁ =>
    exact ih₁ (heval_a.preserves_allUniqueAbs hΩ) (ih₀ hΩ hz)

theorem EvalOp.preserves_badShr_zero {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hΩ : Ω.AllUniqueAbs) {ℓ : Loan} {τ_ref : Ty}
    (hzl : IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω)
    (hzb : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω) :
    IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω' ∧
    IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω' ∧
    v.badLoanShrTy ℓ τ_ref = 0 ∧ v.badBorrowShrResTy ℓ τ_ref = 0 := by
  induction heval with
  | @move Ω_st Ω_fin p h v_m hres hlook _ hupd _ =>
    have huniq := hΩ.uniqueAbsIn h
    have hin_shr : h.insideSharedValue = Bool.false :=
      hres.insideSharedValue_false_of_ne_imm (by decide)
    have hv_l : v_m.badLoanShrTy ℓ τ_ref = 0 :=
      Classical.byContradiction fun hne =>
        not_isZeroOf_badLoanShrTy_of_lookup_pos hlook huniq (by omega) hzl
    have hv_b : v_m.badBorrowShrResTy ℓ τ_ref = 0 :=
      Classical.byContradiction fun hne =>
        IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq (by omega) hzb
    exact ⟨isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inl hin_shr) (Nat.zero_le _),
      hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (Nat.zero_le _),
      hv_l, hv_b⟩
  | @copy Ω_c _ v_in v_out hread hcopy =>
    rcases hread with ⟨_, hlook, _⟩
    have hv_b : v_in.badBorrowShrResTy ℓ τ_ref = 0 :=
      Classical.byContradiction fun hne =>
        IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook (hΩ.uniqueAbsIn _) (by omega) hzb
    have hcnt_eq : ∀ u : Val, u.countLoanShr ℓ = u.treeSum (fLoanShr ℓ) := fun u => by
      induction u <;> simp_all [Val.countLoanShr, Val.treeSum, fLoanShr]
    have hv_out_l : v_out.badLoanShrTy ℓ τ_ref = 0 := by
      have := Val.badLoanShrTy_le_countLoanShr ℓ τ_ref v_out
      rw [hcnt_eq, hcopy.treeSum_fLoanShr_eq_zero ℓ] at this; omega
    have hv_out_b : v_out.badBorrowShrResTy ℓ τ_ref = 0 := by
      have := hcopy.badBorrowShrResTy_le ℓ τ_ref; omega
    exact ⟨hzl, hzb, hv_out_l, hv_out_b⟩
  | const _ => exact ⟨hzl, hzb, rfl, rfl⟩
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨hzl', hzb', hvl, hvb⟩ := ih hΩ hzl hzb
    exact ⟨hzl', hzb', hvl, hvb⟩
  | @pair _ Ω_mid _ _ _ v_a v_b heval_a _ _ ih₀ ih₁ =>
    obtain ⟨hzl₁, hzb₁, hvl₀, hvb₀⟩ := ih₀ hΩ hzl hzb
    obtain ⟨hzl₂, hzb₂, hvl₁, hvb₁⟩ := ih₁ (heval_a.preserves_allUniqueAbs hΩ) hzl₁ hzb₁
    exact ⟨hzl₂, hzb₂, by simp [Val.badLoanShrTy, hvl₀, hvl₁], by simp [Val.badBorrowShrResTy, hvb₀, hvb₁]⟩

/-- Operand evaluation `EvalOp` preserves `State.WF`, both for the resulting state
    and when the evaluated value is bound at a fresh variable. -/
theorem EvalOp.preserves_wf {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (hΩ : Ω.WF) (heval : EvalOp m Ω op v Ω') :
    Ω'.WF ∧ ∀ id : Ident, Ω' id = none → (Ω'.set id v).WF := by
  induction heval with
  | @move Ω Ω' p h v hres hlook hvalid hupd hsize =>
    have huniq : h.UniqueAbsIn Ω := hΩ.allUniqueAbs.uniqueAbsIn h
    have hz_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid
    have hz_mut := Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hvalid
    have hz_cnt_mut := Val.countLoanMut_eq_zero_of_canTakeMutBor hvalid
    have hbad := fun {ℓ τ_ref} hzl hzb =>
      EvalOp.preserves_badShr_zero (EvalOp.move (m := m) hres hlook hvalid hupd hsize)
        hΩ.allUniqueAbs (ℓ := ℓ) (τ_ref := τ_ref) hzl hzb
    have hΩ' : Ω'.WF := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl),
        hΩ.envIsEnvVal.of_update hupd (fun _ => rfl),
        fun ℓ => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
          let ⟨hzl', hzb', _, _⟩ := hbad hzl hzb; ⟨τ_ref, hzl', hzb'⟩⟩
      · unfold State.AllUniqueAbs
        rw [State.abs_map_absId_update hupd]
        exact hΩ.allUniqueAbs
      · intro ℓ hshr
        have hshr_Ω : Ω.containsLoanShr ℓ := by
          rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
          rcases State.AnyValTree.of_update hupd hshr with h' | hbot
          · exact h'
          · simp [Val.treeSum, fLoanShr] at hbot
        obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ hshr_Ω
        refine ⟨fun h_lm => hlm ?_, fun h_bm => hbm ?_⟩
        · rw [State.containsLoanMut_iff_anyValTree] at h_lm ⊢
          rcases State.AnyValTree.of_update hupd h_lm with h' | hbot
          · exact h'
          · simp [Val.treeSum, fLoanMut] at hbot
        · rw [State.containsBorrowMut_iff_anyValTree] at h_bm ⊢
          rcases State.AnyValTree.of_update hupd h_bm with h' | hbot
          · exact h'
          · simp [Val.treeSum, fBorMut] at hbot
      · intro σ
        rw [atMostOneSym_iff]
        have hadd := valStepAdditive_countSym σ
        have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
        exact hamo.of_update_le hadd hlook hupd huniq (Nat.zero_le _)
      · intro ℓ
        rw [atMostOneLoanMut_iff]
        have hadd := valStepAdditive_countLoanMut ℓ
        have hamo := (atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ)
        exact hamo.of_update_le hadd hlook hupd huniq (Nat.zero_le _)
      · intro ℓ
        rw [atMostOneBorrowMut_iff]
        have hadd := valStepAdditive_countBorrowMut ℓ
        have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)
        exact hamo.of_update_le hadd hlook hupd huniq (Nat.zero_le _)
      · intro ℓ hbsr
        rw [State.containsBorrowShrRes_iff_anyValTree] at hbsr
        rcases State.AnyValTree.of_update hupd hbsr with hbsr₀ | hbot
        · have hls₀ := (State.containsLoanShr_iff_anyValTree _ ℓ).mp
            (hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₀))
          exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.to_update_le hlook hupd huniq (by rw [hz_shr ℓ]; omega) hls₀)
        · simp [Val.treeSum, fBorShrRes] at hbot
      · intro ℓ hbm
        rw [State.containsBorrowMut_iff_anyValTree] at hbm
        rcases State.AnyValTree.of_update hupd hbm with hbm₀ | hbot
        · have hlm₀ := (State.containsLoanMut_iff_anyValTree _ ℓ).mp
            (hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₀))
          exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.to_update_le hlook hupd huniq (by rw [hz_mut ℓ]; omega) hlm₀)
        · simp [Val.treeSum, fBorMut] at hbot
    refine ⟨hΩ', fun id hnone => ?_⟩
    refine ⟨hΩ'.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_,
      hΩ'.noStackedLoanShr.set id (hΩ.noStackedLoanShr.of_lookup hlook),
      hΩ'.envIsEnvVal.set id (Val.isEnvVal_of_canTakeMutBor hvalid),
      fun ℓ => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
        let ⟨hzl', hzb', hvl, hvb⟩ := hbad hzl hzb
        ⟨τ_ref, hzl'.of_set_zero_general id hvl, hzb'.of_set_zero_general id hvb⟩⟩
    · intro ℓ hshr
      rw [State.containsLoanShr_iff_anyValTree,
          State.anyValTree_set_of_treeSum_zero hnone (hz_shr ℓ),
          ← State.containsLoanShr_iff_anyValTree] at hshr
      have hshr_Ω : Ω.containsLoanShr ℓ := by
        rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
        rcases State.AnyValTree.of_update hupd hshr with h' | hbot
        · exact h'
        · simp [Val.treeSum, fLoanShr] at hbot
      obtain ⟨hlm_orig, hbm_orig⟩ := hΩ.noMixedLoans ℓ hshr_Ω
      obtain ⟨hlm', hbm'⟩ := hΩ'.noMixedLoans ℓ hshr
      refine ⟨?_, ?_⟩
      · rw [State.containsLoanMut_iff_anyValTree,
            State.anyValTree_set_of_treeSum_zero hnone (hz_mut ℓ),
            ← State.containsLoanMut_iff_anyValTree]
        exact hlm'
      · intro hbm
        rw [State.containsBorrowMut_iff_anyValTree] at hbm
        rcases hbm with ⟨id', w, hid', hc⟩ | hA
        · by_cases heq : id' = id
          · subst heq; rw [State.set_self] at hid'; injection hid' with hw; subst hw
            have hlook_bm : Ω.AnyValTree (fBorMut ℓ) := State.AnyValTree.of_lookup hlook hc
            rw [← State.containsBorrowMut_iff_anyValTree] at hlook_bm
            exact hbm_orig hlook_bm
          · rw [State.set_ne _ _ heq] at hid'
            have hbm_Ω' : Ω'.containsBorrowMut ℓ := by
              rw [State.containsBorrowMut_iff_anyValTree]
              exact Or.inl ⟨id', w, hid', hc⟩
            exact hbm' hbm_Ω'
        · have hbm_Ω' : Ω'.containsBorrowMut ℓ := by
            rw [State.containsBorrowMut_iff_anyValTree]
            exact Or.inr hA
          exact hbm' hbm_Ω'
    · intro σ
      rw [atMostOneSym_iff]
      have hadd := valStepAdditive_countSym σ
      have hamo := (atMostOneSym_iff).mp (hΩ.uniqueSym σ)
      exact AtMostOneOf.of_move_to_set hadd hamo hlook hupd huniq rfl hnone (Nat.le_refl _)
    · intro ℓ
      rw [atMostOneLoanMut_iff]
      exact ((atMostOneLoanMut_iff).mp (hΩ'.uniqueLoanMut ℓ)).of_set_zero hnone (hz_cnt_mut ℓ)
    · intro ℓ
      rw [atMostOneBorrowMut_iff]
      have hadd := valStepAdditive_countBorrowMut ℓ
      have hamo := (atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ)
      exact AtMostOneOf.of_move_to_set hadd hamo hlook hupd huniq rfl hnone (Nat.le_refl _)
    · intro ℓ hbsr
      rcases State.AnyValTree.of_set_or ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr) with hbsr' | hv
      · exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none v hnone
            ((State.containsLoanShr_iff_anyValTree _ ℓ).mp
              (hΩ'.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr'))))
      · have hls₀ := (State.containsLoanShr_iff_anyValTree _ ℓ).mp
          (hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.of_lookup hlook hv)))
        exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none v hnone
            (State.AnyValTree.to_update_le hlook hupd huniq (by rw [hz_shr ℓ]; omega) hls₀))
    · intro ℓ hbm
      rcases State.AnyValTree.of_set_or ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm) with hbm' | hv
      · exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none v hnone
            ((State.containsLoanMut_iff_anyValTree _ ℓ).mp
              (hΩ'.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm'))))
      · have hlm₀ := (State.containsLoanMut_iff_anyValTree _ ℓ).mp
          (hΩ.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.of_lookup hlook hv)))
        exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none v hnone
            (State.AnyValTree.to_update_le hlook hupd huniq (by rw [hz_mut ℓ]; omega) hlm₀))
  | @copy Ω_c _ v _ hread hcopy =>
    refine ⟨hΩ, fun id hnone => CopyVal.preserves_wf hΩ hcopy ?_ hnone ?_⟩
    · intro ℓ hv
      rcases hread with ⟨_, hlook, _⟩
      exact hΩ.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree Ω_c ℓ).mpr
        (State.AnyValTree.of_lookup hlook ((Val.containsBorrowShrRes_iff_treeSum_pos ℓ v).mp hv)))
    · intro ℓ τ_ref hzb
      rcases hread with ⟨_, hlook, _⟩
      exact Classical.byContradiction fun hne =>
        IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook
          (hΩ.allUniqueAbs.uniqueAbsIn _) (by omega) hzb
  | const l =>
    exact ⟨hΩ, fun id hnone => CopyVal.preserves_wf (m := m) hΩ (CopyVal.scalar (m := m) l)
      (fun _ h => by simp [Val.containsBorrowShrRes] at h) hnone⟩
  | sumLeft heval ih =>
    obtain ⟨hΩ', ih_set⟩ := ih hΩ
    exact ⟨hΩ', fun id hnone => State.WF.set_left (ih_set id hnone)⟩
  | sumRight heval ih =>
    obtain ⟨hΩ', ih_set⟩ := ih hΩ
    exact ⟨hΩ', fun id hnone => State.WF.set_right (ih_set id hnone)⟩
  | @pair Ω₀ Ω₁ Ω₂ op₀ op₁ v₀ v₁ heval₀ heval₁ hdisj ih₀ ih₁ =>
    obtain ⟨hΩ₁, ih₀_set⟩ := ih₀ hΩ
    obtain ⟨hΩ₂, ih₁_set⟩ := ih₁ hΩ₁
    obtain ⟨u, hu⟩ := State.exists_fresh_unnamed Ω₁
    have hwf_u := ih₀_set (.unnamed u) hu
    have hv₀_can := heval₀.canTakeMutBor_true
    have hv₁_can := heval₁.canTakeMutBor_true
    have hpair_can : (Val.pair v₀ v₁).canTakeMutBor = Bool.true := by
      simp [Val.canTakeMutBor, hv₀_can, hv₁_can]
    refine ⟨hΩ₂, fun id hnone => ?_⟩
    refine ⟨hΩ₂.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_,
      hΩ₂.noStackedLoanShr.set id (Val.noStackedLoanShr_of_treeSum_fLoanShr_zero (Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hpair_can)).2,
      hΩ₂.envIsEnvVal.set id (Val.isEnvVal_of_canTakeMutBor hpair_can),
      fun ℓ => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ
        let ⟨hzl₂, hzb₂, hvl, hvb⟩ :=
          EvalOp.preserves_badShr_zero (EvalOp.pair heval₀ heval₁ hdisj) hΩ.allUniqueAbs hzl hzb
        ⟨τ_ref, hzl₂.of_set_zero_general id hvl, hzb₂.of_set_zero_general id hvb⟩⟩
    · -- noMixedLoans
      intro ℓ hshr
      have hz_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hpair_can ℓ
      have hz_mut := Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hpair_can ℓ
      rw [State.containsLoanShr_iff_anyValTree,
          State.anyValTree_set_of_treeSum_zero hnone hz_shr,
          ← State.containsLoanShr_iff_anyValTree] at hshr
      have ⟨hlm_Ω₂, hbm_Ω₂⟩ := hΩ₂.noMixedLoans ℓ hshr
      refine ⟨?_, ?_⟩
      · rw [State.containsLoanMut_iff_anyValTree,
            State.anyValTree_set_of_treeSum_zero hnone hz_mut,
            ← State.containsLoanMut_iff_anyValTree]
        exact hlm_Ω₂
      · intro hbm
        rw [State.containsBorrowMut_iff_anyValTree] at hbm
        rcases hbm with ⟨id', w, hid', hc⟩ | hA
        · by_cases heq : id' = id
          · subst heq
            rw [State.set_self] at hid'; injection hid' with hw; subst hw
            simp only [Val.treeSum] at hc
            have : 1 ≤ v₀.treeSum (fBorMut ℓ) ∨ 1 ≤ v₁.treeSum (fBorMut ℓ) := by omega
            rcases this with hc₀ | hc₁
            · have hshr₁ : Ω₁.containsLoanShr ℓ := heval₁.containsLoanShr_imp hshr
              have hz₀_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hv₀_can ℓ
              have hshr_u : (Ω₁.set (.unnamed u) v₀).containsLoanShr ℓ := by
                rw [State.containsLoanShr_iff_anyValTree,
                    State.anyValTree_set_of_treeSum_zero hu hz₀_shr,
                    ← State.containsLoanShr_iff_anyValTree]
                exact hshr₁
              have ⟨_, hbm_u⟩ := hwf_u.noMixedLoans ℓ hshr_u
              have : (Ω₁.set (.unnamed u) v₀).containsBorrowMut ℓ := by
                rw [State.containsBorrowMut_iff_anyValTree]
                exact Or.inl ⟨.unnamed u, v₀, State.set_self .., hc₀⟩
              exact hbm_u this
            · have hz₁_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hv₁_can ℓ
              have hshr_v₁ : (Ω₂.set id' v₁).containsLoanShr ℓ := by
                rw [State.containsLoanShr_iff_anyValTree,
                    State.anyValTree_set_of_treeSum_zero hnone hz₁_shr,
                    ← State.containsLoanShr_iff_anyValTree]
                exact hshr
              have ⟨_, hbm_v₁⟩ := (ih₁_set id' hnone).noMixedLoans ℓ hshr_v₁
              have : (Ω₂.set id' v₁).containsBorrowMut ℓ := by
                rw [State.containsBorrowMut_iff_anyValTree]
                exact Or.inl ⟨id', v₁, State.set_self .., hc₁⟩
              exact hbm_v₁ this
          · rw [State.set_ne _ _ heq] at hid'
            have : Ω₂.containsBorrowMut ℓ := by
              rw [State.containsBorrowMut_iff_anyValTree]
              exact Or.inl ⟨id', w, hid', hc⟩
            exact hbm_Ω₂ this
        · have : Ω₂.containsBorrowMut ℓ := by
            rw [State.containsBorrowMut_iff_anyValTree]
            exact Or.inr hA
          exact hbm_Ω₂ this
    · -- uniqueSym
      intro σ
      rw [atMostOneSym_iff]
      by_cases hv₀ : v₀.countSym σ = 0
      · have heq : (Val.pair v₀ v₁).countSym σ = v₁.countSym σ := by
          simp [Val.countSym, hv₀]
        have hamo := (atMostOneSym_iff).mp ((ih₁_set id hnone).uniqueSym σ)
        exact AtMostOneOf.of_set_eq heq hamo
      · have hpos : 1 ≤ v₀.countSym σ := by omega
        have hamo_u := (atMostOneSym_iff).mp (hwf_u.uniqueSym σ)
        have hz₁ := AtMostOneOf.isZeroOf_of_set hu hamo_u hpos
        have hv₀_c : v₀.containsSym σ = Bool.true := by
          rwa [Val.containsSym_iff_countSym_pos]
        have hdisj_all : (∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false) := by
          intro id' w hw
          have : w.countSym σ = 0 := hz₁.1 id' w hw
          cases hc : w.containsSym σ with
          | false => rfl
          | true =>
            rw [Val.containsSym_iff_countSym_pos] at hc
            omega
        have hv₁_not_sym := hdisj σ hv₀_c hdisj_all
        have hv₁ : v₁.countSym σ = 0 := by
          by_cases hc : v₁.countSym σ = 0
          · exact hc
          · have : 1 ≤ v₁.countSym σ := by omega
            have : v₁.containsSym σ = Bool.true := Val.containsSym_iff_countSym_pos.mpr this
            rw [this] at hv₁_not_sym
            cases hv₁_not_sym
        have hz₂ := heval₁.isZeroOf_countSym hΩ₁.allUniqueAbs hz₁
        have hv₀_le : v₀.countSym σ ≤ 1 := by
          have hget : (Ω₁.set (.unnamed u) v₀) (.unnamed u) = some v₀ := State.set_self ..
          exact hamo_u.1 (.unnamed u) v₀ hget
        have hle : (Val.pair v₀ v₁).countSym σ ≤ 1 := by
          simp [Val.countSym, hv₁, hv₀_le]
        exact AtMostOneOf.of_zero_set hz₂ id hle
    · -- uniqueLoanMut
      intro ℓ
      rw [atMostOneLoanMut_iff]
      have hz := Val.countLoanMut_eq_zero_of_canTakeMutBor hpair_can ℓ
      exact ((atMostOneLoanMut_iff).mp (hΩ₂.uniqueLoanMut ℓ)).of_set_zero hnone hz
    · -- uniqueBorrowMut
      intro ℓ
      rw [atMostOneBorrowMut_iff]
      by_cases hv₀ : v₀.countBorrowMut ℓ = 0
      · have heq : (Val.pair v₀ v₁).countBorrowMut ℓ = v₁.countBorrowMut ℓ := by
          simp [Val.countBorrowMut, hv₀]
        have hamo := (atMostOneBorrowMut_iff).mp ((ih₁_set id hnone).uniqueBorrowMut ℓ)
        exact AtMostOneOf.of_set_eq heq hamo
      · have hpos : 1 ≤ v₀.countBorrowMut ℓ := by omega
        have hamo_u := (atMostOneBorrowMut_iff).mp (hwf_u.uniqueBorrowMut ℓ)
        have hz₁ := AtMostOneOf.isZeroOf_of_set hu hamo_u hpos
        obtain ⟨hv₁, hz₂⟩ := heval₁.isZeroOf_countBorrowMut hΩ₁.allUniqueAbs hz₁
        have hv₀_le : v₀.countBorrowMut ℓ ≤ 1 := by
          have hget : (Ω₁.set (.unnamed u) v₀) (.unnamed u) = some v₀ := State.set_self ..
          exact hamo_u.1 (.unnamed u) v₀ hget
        have hle : (Val.pair v₀ v₁).countBorrowMut ℓ ≤ 1 := by
          simp [Val.countBorrowMut, hv₁, hv₀_le]
        exact AtMostOneOf.of_zero_set hz₂ id hle
    · intro ℓ hbsr
      rcases State.AnyValTree.of_set_or ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr) with hbsr₂ | hp
      · exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none _ hnone
            ((State.containsLoanShr_iff_anyValTree _ ℓ).mp
              (hΩ₂.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr hbsr₂))))
      · simp only [Val.treeSum] at hp
        rcases (show 1 ≤ v₀.treeSum (fBorShrRes ℓ) ∨ 1 ≤ v₁.treeSum (fBorShrRes ℓ) by omega) with hp₀ | hp₁
        · have hls_u := hwf_u.borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
            (Or.inl ⟨.unnamed u, v₀, State.set_self .., hp₀⟩))
          rw [State.containsLoanShr_iff_anyValTree,
              State.anyValTree_set_of_treeSum_zero hu (Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hv₀_can ℓ),
              ← State.containsLoanShr_iff_anyValTree] at hls_u
          exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.to_set_of_none _ hnone
              ((State.containsLoanShr_iff_anyValTree _ ℓ).mp (heval₁.preserves_containsLoanShr hΩ₁.allUniqueAbs hls_u)))
        · have hls_v₁ := (ih₁_set id hnone).borrowShrResHasLoan ℓ ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
            (Or.inl ⟨id, v₁, State.set_self .., hp₁⟩))
          rw [State.containsLoanShr_iff_anyValTree,
              State.anyValTree_set_of_treeSum_zero hnone (Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hv₁_can ℓ)] at hls_v₁
          exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (State.AnyValTree.to_set_of_none _ hnone hls_v₁)
    · intro ℓ hbm
      rcases State.AnyValTree.of_set_or ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm) with hbm₂ | hp
      · exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.to_set_of_none _ hnone
            ((State.containsLoanMut_iff_anyValTree _ ℓ).mp
              (hΩ₂.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr hbm₂))))
      · simp only [Val.treeSum] at hp
        rcases (show 1 ≤ v₀.treeSum (fBorMut ℓ) ∨ 1 ≤ v₁.treeSum (fBorMut ℓ) by omega) with hp₀ | hp₁
        · have hlm_u := hwf_u.borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
            (Or.inl ⟨.unnamed u, v₀, State.set_self .., hp₀⟩))
          rw [State.containsLoanMut_iff_anyValTree,
              State.anyValTree_set_of_treeSum_zero hu (Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hv₀_can ℓ),
              ← State.containsLoanMut_iff_anyValTree] at hlm_u
          exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
            (State.AnyValTree.to_set_of_none _ hnone
              ((State.containsLoanMut_iff_anyValTree _ ℓ).mp (heval₁.preserves_containsLoanMut hΩ₁.allUniqueAbs hlm_u)))
        · have hlm_v₁ := (ih₁_set id hnone).borrowMutHasLoan ℓ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
            (Or.inl ⟨id, v₁, State.set_self .., hp₁⟩))
          rw [State.containsLoanMut_iff_anyValTree,
              State.anyValTree_set_of_treeSum_zero hnone (Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hv₁_can ℓ)] at hlm_v₁
          exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr (State.AnyValTree.to_set_of_none _ hnone hlm_v₁)


theorem State.WF.set_borrowShr {Ω : State} (hΩ : Ω.WF) {id : Ident} (hnone : Ω id = none)
    {ℓ : Loan} {τ : Ty}
    (hlook_loan : ∃ h₀ w, Ω.lookup h₀ = some (.loanShr ℓ w) ∧ EqUpToRegions w.ty τ) :
    (Ω.set id (.borrowShr ℓ τ)).WF := by
  refine hΩ.set_of_zero_counts id (fun _ hw => by rw [hnone] at hw; cases hw)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl ?_
  · intro ℓ' hpos
    simp only [Val.treeSum, fBorShrRes] at hpos
    split at hpos
    · rename_i hEq
      obtain ⟨h₀, w, hlook₀, _⟩ := hlook_loan
      exact eq_of_beq hEq ▸ (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hlook₀ (by simp [Val.treeSum, fLoanShr]))
    · omega
  · intro ℓ' τ_ref hz_l _
    simp only [Val.badBorrowShrResTy]
    by_cases hEq : ℓ' = ℓ
    · subst hEq
      obtain ⟨h₀, w, hlook₀, hty_w⟩ := hlook_loan
      have hty_ref := eqUpToRegions_of_isZeroOf_badLoanShrTy hz_l (hΩ.allUniqueAbs.uniqueAbsIn h₀) hlook₀
      have hτ : EqUpToRegions τ τ_ref := hty_w.symm.trans hty_ref
      simp [hτ]
    · simp [beq_false_of_ne hEq]

theorem State.WF.set_borrowRes {Ω : State} (hΩ : Ω.WF) {id : Ident} (hnone : Ω id = none)
    {ℓ : Loan} {τ : Ty}
    (hlook_loan : ∃ h₀ w, Ω.lookup h₀ = some (.loanShr ℓ w) ∧ EqUpToRegions w.ty τ) :
    (Ω.set id (.borrowRes ℓ τ)).WF := by
  refine hΩ.set_of_zero_counts id (fun _ hw => by rw [hnone] at hw; cases hw)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl ?_
  · intro ℓ' hpos
    simp only [Val.treeSum, fBorShrRes] at hpos
    split at hpos
    · rename_i hEq
      obtain ⟨h₀, w, hlook₀, _⟩ := hlook_loan
      exact eq_of_beq hEq ▸ (State.containsLoanShr_iff_anyValTree Ω ℓ).mpr
        (State.AnyValTree.of_lookup hlook₀ (by simp [Val.treeSum, fLoanShr]))
    · omega
  · intro ℓ' τ_ref hz_l _
    simp only [Val.badBorrowShrResTy]
    by_cases hEq : ℓ' = ℓ
    · subst hEq
      obtain ⟨h₀, w, hlook₀, hty_w⟩ := hlook_loan
      have hty_ref := eqUpToRegions_of_isZeroOf_badLoanShrTy hz_l (hΩ.allUniqueAbs.uniqueAbsIn h₀) hlook₀
      have hτ : EqUpToRegions τ τ_ref := hty_w.symm.trans hty_ref
      simp [hτ]
    · simp [beq_false_of_ne hEq]

theorem State.WF.set_lit {Ω : State} (hΩ : Ω.WF) {id : Ident} (hnone : Ω id = none) (l : Lit) :
    (Ω.set id (.lit l)).WF := by
  refine hΩ.set_of_zero_counts id (fun _ hw => by rw [hnone] at hw; cases hw)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ h => by simp [Val.treeSum, fBorShrRes] at h)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem State.WF.set_fresh_sym {Ω : State} (hΩ : Ω.WF) {σ : SymId} (hfresh : Ω.FreshSym σ)
    {id : Ident} (hnone : Ω id = none) (τ : Ty) :
    (Ω.set id (.sym σ τ)).WF := by
  refine ⟨hΩ.allUniqueAbs, ?_, ?_, ?_, ?_, ?_, ?_, hΩ.noStackedLoanShr.set id rfl, hΩ.envIsEnvVal.set id rfl,
    fun ℓ' => let ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
      ⟨τ_ref, hzl.of_set_zero_general id rfl, hzb.of_set_zero_general id rfl⟩⟩
  · intro ℓ' hshr
    rw [State.containsLoanShr_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone rfl,
        ← State.containsLoanShr_iff_anyValTree] at hshr
    obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ' hshr
    refine ⟨?_, ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree,
          State.anyValTree_set_of_treeSum_zero hnone rfl,
          ← State.containsLoanMut_iff_anyValTree]
      exact hlm
    · rw [State.containsBorrowMut_iff_anyValTree,
          State.anyValTree_set_of_treeSum_zero hnone rfl,
          ← State.containsBorrowMut_iff_anyValTree]
      exact hbm
  · intro σ'
    rw [atMostOneSym_iff]
    by_cases heq : σ' = σ
    · subst heq
      have hz := isZeroOf_countSym_of_freshSym hfresh
      exact AtMostOneOf.of_zero_set hz id (by simp [Val.countSym])
    · have hz : (Val.sym σ τ).countSym σ' = 0 := by simp [Val.countSym, beq_false_of_ne heq]
      exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_set_zero hnone hz
  · intro ℓ'
    rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_set_zero hnone rfl
  · intro ℓ'
    rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_set_zero hnone rfl
  · intro ℓ' hbsr
    rw [State.containsBorrowShrRes_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone rfl,
        ← State.containsBorrowShrRes_iff_anyValTree] at hbsr
    rw [State.containsLoanShr_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone rfl,
        ← State.containsLoanShr_iff_anyValTree]
    exact hΩ.borrowShrResHasLoan ℓ' hbsr
  · intro ℓ' hbm
    rw [State.containsBorrowMut_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone rfl,
        ← State.containsBorrowMut_iff_anyValTree] at hbm
    rw [State.containsLoanMut_iff_anyValTree,
        State.anyValTree_set_of_treeSum_zero hnone rfl,
        ← State.containsLoanMut_iff_anyValTree]
    exact hΩ.borrowMutHasLoan ℓ' hbm

/-- Assignable rvalue evaluation `EvalRval` preserves `State.WF`. -/
theorem EvalRval.preserves_wf {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hΩ : Ω.WF) (heval : EvalRval m Ω rv v Ω') :
    Ω'.WF ∧ ∀ id : Ident, Ω' id = none → (Ω'.set id v).WF := by
  induction heval with
  | op heval =>
    exact EvalOp.preserves_wf hΩ heval
  | @mutBorrow Ω' p h v ℓ τ hres hlook hvalid hfresh hupd _hsize =>
    have hnotInAbs : h.insideAbs = Bool.false :=
      ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
    have hnotInShr : h.insideSharedValue = Bool.false :=
      ResolvePlace.insideSharedValue_false_of_ne_imm hres (by decide)
    have hset : ∀ id : Ident, Ω' id = none → (Ω'.set id (.borrowMut ℓ v)).WF := by
      intro id hnone
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
        (hΩ.noStackedLoanShr.of_update hupd rfl (Or.inl rfl)).set id (by simpa [Val.noStackedLoanShr] using hΩ.noStackedLoanShr.of_lookup hlook),
        (hΩ.envIsEnvVal.of_update hupd (fun _ => rfl)).set id (by simpa [Val.isEnvVal] using hΩ.envIsEnvVal.of_lookup hlook hnotInAbs), ?_⟩
      · have hall := hΩ.allUniqueAbs
        unfold State.AllUniqueAbs at hall ⊢
        rw [State.set_abs]
        have heq := State.abs_map_absId_update hupd
        rwa [heq]
      · intro ℓ_shr hshr
        have hshr_l : Ω.containsLoanShr ℓ_shr := by
          rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
          rcases hshr with ⟨id', w, hid', hpos⟩ | hA
          · by_cases heq : id' = id
            · subst heq; rw [State.set_self] at hid'; cases hid'
              simp only [Val.treeSum, fLoanShr, Nat.zero_add] at hpos
              exact State.AnyValTree.of_lookup hlook hpos
            · rw [State.set_ne _ _ heq] at hid'
              rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ' | hm
              · exact hΩ'
              · simp [Val.treeSum, fLoanShr] at hm
          · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ' | hm
            · exact hΩ'
            · simp [Val.treeSum, fLoanShr] at hm
        have hne : ℓ_shr ≠ ℓ := fun heq => hfresh (heq ▸ State.containsLoan_of_containsLoanShr hshr_l)
        have hbeq : (ℓ_shr == ℓ) = Bool.false := beq_false_of_ne hne
        obtain ⟨hlm, hbm⟩ := hΩ.noMixedLoans ℓ_shr hshr_l
        refine ⟨fun h => hlm ?_, fun h => hbm ?_⟩
        · rw [State.containsLoanMut_iff_anyValTree] at h ⊢
          rcases h with ⟨id', w, hid', hpos⟩ | hA
          · by_cases heq : id' = id
            · subst heq; rw [State.set_self] at hid'; cases hid'
              simp only [Val.treeSum, fLoanMut, Nat.zero_add] at hpos
              exact State.AnyValTree.of_lookup hlook hpos
            · rw [State.set_ne _ _ heq] at hid'
              rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ' | hm
              · exact hΩ'
              · simp [Val.treeSum, fLoanMut, hbeq] at hm
          · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ' | hm
            · exact hΩ'
            · simp [Val.treeSum, fLoanMut, hbeq] at hm
        · rw [State.containsBorrowMut_iff_anyValTree] at h ⊢
          rcases h with ⟨id', w, hid', hpos⟩ | hA
          · by_cases heq : id' = id
            · subst heq; rw [State.set_self] at hid'; cases hid'
              simp only [Val.treeSum, fBorMut, hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
              exact State.AnyValTree.of_lookup hlook hpos
            · rw [State.set_ne _ _ heq] at hid'
              rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hpos⟩) with hΩ' | hm
              · exact hΩ'
              · simp [Val.treeSum, fBorMut] at hm
          · rcases State.AnyValTree.of_update hupd (Or.inr hA) with hΩ' | hm
            · exact hΩ'
            · simp [Val.treeSum, fBorMut] at hm
      · intro σ'
        rw [atMostOneSym_iff]
        exact ((atMostOneSym_iff).mp (hΩ.uniqueSym σ')).of_move_to_set (valStepAdditive_countSym σ')
          hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) rfl hnone (Nat.le_refl _)
      · intro ℓ'
        rw [atMostOneLoanMut_iff]
        have hadd := valStepAdditive_countLoanMut ℓ'
        have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hnotInAbs
        by_cases hEq : ℓ' = ℓ
        · subst hEq
          have hz := isZeroOf_countLoanMut_of_freshLoan hfresh
          have hv_z : v.countLoanMut ℓ' = 0 := by
            obtain ⟨hfalse, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
            obtain ⟨id₀, v₀, _, hv₀, _, hle, _⟩ := hfalse hnotInAbs
            have := hz.1 id₀ v₀ hv₀; omega
          have h₁ := AtMostOneOf.of_zero_update hadd hz hlook hupd huniq (by simp [Val.countLoanMut])
          exact h₁.of_set_zero hnone (by simp [Val.countLoanMut, hv_z])
        · have hzero : (Val.loanMut ℓ τ).countLoanMut ℓ' = 0 := by simp [Val.countLoanMut, hEq]
          exact ((atMostOneLoanMut_iff).mp (hΩ.uniqueLoanMut ℓ')).of_move_to_set hadd
            hlook hupd huniq hzero hnone (by simp [Val.countLoanMut])
      · intro ℓ'
        rw [atMostOneBorrowMut_iff]
        have hadd := valStepAdditive_countBorrowMut ℓ'
        have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hnotInAbs
        by_cases hEq : ℓ' = ℓ
        · subst hEq
          have hz := isZeroOf_countBorrowMut_of_freshLoan hfresh
          have hv_z : v.countBorrowMut ℓ' = 0 := by
            obtain ⟨hfalse, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
            obtain ⟨id₀, v₀, _, hv₀, _, hle, _⟩ := hfalse hnotInAbs
            have := hz.1 id₀ v₀ hv₀; omega
          have hz₁ := hz.of_update_zero hadd hlook hupd huniq rfl
          exact AtMostOneOf.of_zero_set hz₁ id (by simp [Val.countBorrowMut, hv_z])
        · have hzero : (Val.loanMut ℓ τ).countBorrowMut ℓ' = 0 := rfl
          exact ((atMostOneBorrowMut_iff).mp (hΩ.uniqueBorrowMut ℓ')).of_move_to_set hadd
            hlook hupd huniq hzero hnone (by simp [Val.countBorrowMut, beq_false_of_ne hEq])
      · intro ℓ' hbsr
        have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hnotInAbs
        have hbsr₀ : Ω.AnyValTree (fBorShrRes ℓ') := by
          rcases State.AnyValTree.of_set_or ((State.containsBorrowShrRes_iff_anyValTree _ ℓ').mp hbsr) with h₁ | hpos
          · rcases State.AnyValTree.of_update hupd h₁ with h₀ | hm
            · exact h₀
            · simp [Val.treeSum, fBorShrRes] at hm
          · simp only [Val.treeSum, fBorShrRes, Nat.zero_add] at hpos
            exact State.AnyValTree.of_lookup hlook hpos
        have hls₀ := (State.containsLoanShr_iff_anyValTree _ ℓ').mp
          (hΩ.borrowShrResHasLoan ℓ' ((State.containsBorrowShrRes_iff_anyValTree _ ℓ').mpr hbsr₀))
        have hls₁ := State.AnyValTree.to_update_le hlook hupd huniq
          (by rw [Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid ℓ']; omega) hls₀
        exact (State.containsLoanShr_iff_anyValTree _ ℓ').mpr
          (State.AnyValTree.to_set_of_none _ hnone hls₁)
      · intro ℓ' hbm
        have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hnotInAbs
        by_cases hEq : ℓ' = ℓ
        · subst hEq
          have hlm₁ : Ω'.AnyValTree (fLoanMut ℓ') :=
            State.AnyValTree.of_lookup (State.lookup_of_update hupd) (by simp [Val.treeSum, fLoanMut])
          exact (State.containsLoanMut_iff_anyValTree _ ℓ').mpr
            (State.AnyValTree.to_set_of_none _ hnone hlm₁)
        · have hbm₀ : Ω.AnyValTree (fBorMut ℓ') := by
            rcases State.AnyValTree.of_set_or ((State.containsBorrowMut_iff_anyValTree _ ℓ').mp hbm) with h₁ | hpos
            · rcases State.AnyValTree.of_update hupd h₁ with h₀ | hm
              · exact h₀
              · simp [Val.treeSum, fBorMut] at hm
            · simp only [Val.treeSum, fBorMut, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
              exact State.AnyValTree.of_lookup hlook hpos
          have hlm₀ := (State.containsLoanMut_iff_anyValTree _ ℓ').mp
            (hΩ.borrowMutHasLoan ℓ' ((State.containsBorrowMut_iff_anyValTree _ ℓ').mpr hbm₀))
          have hlm₁ := State.AnyValTree.to_update_le hlook hupd huniq
            (by rw [Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hvalid ℓ']; omega) hlm₀
          exact (State.containsLoanMut_iff_anyValTree _ ℓ').mpr
            (State.AnyValTree.to_set_of_none _ hnone hlm₁)
      · intro ℓ'
        obtain ⟨τ_ref, hzl, hzb⟩ := hΩ.sharedLoansTyped ℓ'
        have huniq := hΩ.allUniqueAbs.uniqueAbsIn h
        have hv_l : v.badLoanShrTy ℓ' τ_ref = 0 :=
          Classical.byContradiction fun hne =>
            not_isZeroOf_badLoanShrTy_of_lookup_pos hlook huniq (by omega) hzl
        have hv_b : v.badBorrowShrResTy ℓ' τ_ref = 0 :=
          Classical.byContradiction fun hne =>
            IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook huniq (by omega) hzb
        exact ⟨τ_ref,
          (isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inl hnotInShr) (Nat.zero_le _)).of_set_zero_general id hv_l,
          (hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ' τ_ref) hlook hupd huniq (Nat.zero_le _)).of_set_zero_general id hv_b⟩
    obtain ⟨u, hu⟩ := Ω'.exists_fresh_unnamed
    have hwf_set := hset (.unnamed u) hu
    have hwf_erase := hwf_set.erase (.unnamed u) (by
      intro w hw ℓ'
      rw [State.set_self] at hw; cases hw
      have hz_shr := Val.treeSum_fLoanShr_eq_zero_of_canTakeMutBor hvalid ℓ'
      have hz_mut := Val.treeSum_fLoanMut_eq_zero_of_canTakeMutBor hvalid ℓ'
      refine ⟨?_, ?_⟩
      · cases hc : (Val.borrowMut ℓ v).containsLoanShr ℓ' with
        | false => rfl
        | true =>
          have hp := (Val.containsLoanShr_iff_treeSum_pos ℓ' v).mp (by simpa [Val.containsLoanShr] using hc)
          omega
      · cases hc : (Val.borrowMut ℓ v).containsLoanMut ℓ' with
        | false => rfl
        | true =>
          have hp := (Val.containsLoanMut_iff_treeSum_pos ℓ' v).mp (by simpa [Val.containsLoanMut] using hc)
          omega)
    rw [State.erase_set_of_none hu] at hwf_erase
    exact ⟨hwf_erase, hset⟩
  | @sharedBorrow Ω' p h v v' ℓ _hres hlook hvalid hloan hupd huniq =>
    have hlook_loan : ∃ h₀ w, Ω'.lookup h₀ = some (.loanShr ℓ w) ∧ EqUpToRegions w.ty v.ty := by
      rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨h, v'', State.lookup_of_update hupd, .refl _⟩
      · exact ⟨h, v, State.lookup_of_update hupd, .refl _⟩
    have hwf : Ω'.WF := by
      rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
      · have hself := State.update_self_of_lookup_uniqueAbsIn huniq hlook
        rw [hself] at hupd
        injection hupd with heq
        subst heq
        exact hΩ
      · have hrel := StateRel.freshSharedLoan hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
          (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ _hres) (heq ▸ hlook) (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl))
          hvalid
        exact hrel.preserves_wf hΩ
    exact ⟨hwf, fun id hnone => hwf.set_borrowShr hnone hlook_loan⟩
  | @reservedBorrow Ω' p h v v' ℓ hres hlook hvalid hloan hupd =>
    have huniq : h.UniqueAbsIn Ω := hΩ.allUniqueAbs.uniqueAbsIn h
    have hlook_loan : ∃ h₀ w, Ω'.lookup h₀ = some (.loanShr ℓ w) ∧ EqUpToRegions w.ty v.ty := by
      rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨h, v'', State.lookup_of_update hupd, .refl _⟩
      · exact ⟨h, v, State.lookup_of_update hupd, .refl _⟩
    have hwf : Ω'.WF := by
      rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
      · have hself := State.update_self_of_lookup_uniqueAbsIn huniq hlook
        rw [hself] at hupd
        injection hupd with heq
        subst heq
        exact hΩ
      · have hrel := StateRel.freshSharedLoan hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
          (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook) (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl))
          hvalid
        exact hrel.preserves_wf hΩ
    exact ⟨hwf, fun id hnone => hwf.set_borrowRes hnone hlook_loan⟩
  | @unOpNeg Ω' o n heval =>
    have hwf := (EvalOp.preserves_wf hΩ heval).1
    exact ⟨hwf, fun id hnone => hwf.set_lit hnone (.int (-n))⟩
  | @unOpNot Ω' o b heval =>
    have hwf := (EvalOp.preserves_wf hΩ heval).1
    exact ⟨hwf, fun id hnone => hwf.set_lit hnone (.bool (!b))⟩
  | @binOpAdd Ω₁ Ω₂ o₀ o₁ n₀ n₁ heval₀ heval₁ =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_lit hnone (.int (n₀ + n₁))⟩
  | @binOpSub Ω₁ Ω₂ o₀ o₁ n₀ n₁ heval₀ heval₁ =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_lit hnone (.int (n₀ - n₁))⟩
  | @binOpMul Ω₁ Ω₂ o₀ o₁ n₀ n₁ heval₀ heval₁ =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_lit hnone (.int (n₀ * n₁))⟩
  | @binOpLe Ω₁ Ω₂ o₀ o₁ n₀ n₁ heval₀ heval₁ =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_lit hnone (.bool (decide (n₀ ≤ n₁)))⟩
  | @binOpEq Ω₁ Ω₂ o₀ o₁ n₀ n₁ heval₀ heval₁ =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_lit hnone (.bool (decide (n₀ = n₁)))⟩
  | @unOpNegSym Ω' o σ σ' _hm heval hfresh =>
    have hwf := (EvalOp.preserves_wf hΩ heval).1
    exact ⟨hwf, fun id hnone => hwf.set_fresh_sym hfresh hnone .int⟩
  | @unOpNotSym Ω' o σ σ' _hm heval hfresh =>
    have hwf := (EvalOp.preserves_wf hΩ heval).1
    exact ⟨hwf, fun id hnone => hwf.set_fresh_sym hfresh hnone .bool⟩
  | @binOpArithSym Ω₁ Ω₂ bop o₀ o₁ v₀ v₁ σ' _hm _hbop heval₀ heval₁ _hv₀ _hv₁ _hsym hfresh =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_fresh_sym hfresh hnone .int⟩
  | @binOpCmpSym Ω₁ Ω₂ bop o₀ o₁ v₀ v₁ σ' _hm _hbop heval₀ heval₁ _hv₀ _hv₁ _hsym hfresh =>
    have hwf₁ := (EvalOp.preserves_wf hΩ heval₀).1
    have hwf₂ := (EvalOp.preserves_wf hwf₁ heval₁).1
    exact ⟨hwf₂, fun id hnone => hwf₂.set_fresh_sym hfresh hnone .bool⟩


/-- Variable initialization `InitVars` preserves `State.WF`. -/
theorem InitVars.preserves_wf {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.WF) (hinit : InitVars Ω xs Ω') : Ω'.WF := by
  induction hinit with
  | nil =>
    exact hΩ
  | cons hfresh _hrest ih =>
    exact ih (hΩ.set_bot (.var _) _ (fun _ hw => by rw [hfresh] at hw; cases hw))


/-- Call argument passing `PassArgs` preserves `State.WF`. -/
theorem PassArgs.preserves_wf {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.WF) (hargs : PassArgs m Ω xs ops Ω') : Ω'.WF := by
  induction hargs with
  | nil =>
    exact hΩ
  | cons hop hfresh hrest hsize _ ih =>
    have ⟨_, hset⟩ := EvalOp.preserves_wf hΩ hop
    exact ih (hset _ hfresh)


theorem AtMostOneOf.of_set_none {cnt : Val → Nat} {Ω : State} {id : Ident} {v : Val}
    (hnone : Ω id = none) (hamo : AtMostOneOf cnt (Ω.set id v)) :
    AtMostOneOf cnt Ω := by
  rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
  have hget : ∀ {id' w}, Ω id' = some w → (Ω.set id v) id' = some w := by
    intro id' w h
    have hne : id' ≠ id := fun e => by subst e; rw [hnone] at h; cases h
    rw [State.set_ne _ _ hne, h]
  exact ⟨fun id' w h => hcnt id' w (hget h),
    fun id₁ id₂ w₁ w₂ hne h₁ h₂ hp₁ => hpair id₁ id₂ w₁ w₂ hne (hget h₁) (hget h₂) hp₁,
    habs,
    fun ⟨⟨id', w, h, hp⟩, ha⟩ => hcross ⟨⟨id', w, hget h, hp⟩, ha⟩⟩

theorem anyValTree_assign {f : Val → Nat}
    {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none)
    (hpos : (Ω''.set (.unnamed u) v_p).AnyValTree f) :
    (Ω'.set (.unnamed u) v).AnyValTree f := by
  have hfresh_orig : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  have h_Ω' : Ω'.AnyValTree f → (Ω'.set (.unnamed u) v).AnyValTree f := by
    intro hA
    rcases hA with ⟨id', w, hid', hp'⟩ | hA'
    · by_cases heq : id' = .unnamed u
      · subst heq; rw [hfresh_orig] at hid'; contradiction
      · exact Or.inl ⟨id', w, by rw [State.set_ne _ _ heq, hid'], hp'⟩
    · exact Or.inr (by rw [State.set_abs]; exact hA')
  have h_v : 1 ≤ v.treeSum f → (Ω'.set (.unnamed u) v).AnyValTree f := by
    intro hp
    exact Or.inl ⟨.unnamed u, v, State.set_self _ _ _, hp⟩
  rcases hpos with ⟨id', w, hid', hp'⟩ | hA
  · by_cases heq : id' = .unnamed u
    · subst heq
      rw [State.set_self] at hid'
      injection hid' with hw; subst hw
      exact h_Ω' (State.AnyValTree.of_lookup hlook hp')
    · rw [State.set_ne _ _ heq] at hid'
      rcases State.AnyValTree.of_update hupd (Or.inl ⟨id', w, hid', hp'⟩) with h₁ | hv
      · exact h_Ω' h₁
      · exact h_v hv
  · simp only [State.set_abs] at hA
    rcases State.AnyValTree.of_update hupd (Or.inr hA) with h₁ | hv
    · exact h_Ω' h₁
    · exact h_v hv

private theorem anyValTree_assign_symm {f : Val → Nat}
    {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none)
    (huniq : h.UniqueAbsIn Ω')
    (hpos : (Ω'.set (.unnamed u) v).AnyValTree f) :
    (Ω''.set (.unnamed u) v_p).AnyValTree f := by
  rcases State.AnyValTree.of_set_or hpos with hΩ' | hv
  · rcases State.AnyValTree.to_update hlook hupd huniq hΩ' with hΩ'' | hv_p
    · exact State.AnyValTree.to_set_of_none v_p hfresh hΩ''
    · exact Or.inl ⟨.unnamed u, v_p, State.set_self .., hv_p⟩
  · exact State.AnyValTree.to_set_of_none v_p hfresh
      (State.AnyValTree.of_lookup (State.lookup_of_update hupd) hv)

theorem atMostOneOf_assign {cnt : Val → Nat} (hadd : ValStepAdditive cnt)
    {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hamo : AtMostOneOf cnt (Ω'.set (.unnamed u) v))
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none)
    (huniq : h.UniqueAbsIn Ω') :
    AtMostOneOf cnt (Ω''.set (.unnamed u) v_p) := by
  have hfresh_orig : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  cases hcv : cnt v with
  | zero =>
    exact AtMostOneOf.of_move_to_set hadd (hamo.of_set_none hfresh_orig)
      hlook hupd huniq hcv hfresh (Nat.le_refl _)
  | succ k =>
    have hpos : 1 ≤ cnt v := by omega
    have hz : IsZeroOf cnt Ω' := AtMostOneOf.isZeroOf_of_set hfresh_orig hamo hpos
    have hv_le : cnt v ≤ 1 := hamo.1 (.unnamed u) v (State.set_self ..)
    have hamo'' : AtMostOneOf cnt Ω'' :=
      AtMostOneOf.of_zero_update hadd hz hlook hupd huniq hv_le
    have hv_p_z : cnt v_p = 0 := by
      obtain ⟨hfalse, htrue⟩ := state_update_cnt_balance hadd hlook hupd huniq
      cases hin : h.insideAbs with
      | false =>
        obtain ⟨id₀, v₀, _, hv₀, _, hle, _⟩ := hfalse hin
        have := hz.1 id₀ v₀ hv₀; omega
      | true =>
        obtain ⟨_, hle, _⟩ := htrue hin
        have := hz.2; omega
    exact hamo''.of_set_zero_general (.unnamed u) hv_p_z

/-- Writing a value `v` (such that `(Ω'.set (.unnamed u) v).WF`) into hole `h` of `Ω'`
    and moving the overwritten value `v_p` into the fresh anonymous binding `.unnamed u`
    preserves `State.WF`. Unifies `DropVars`, `PopReturn`, and `StepEvalStmt.assign`. -/
theorem State.WF.of_assign_write {Ω' Ω'' : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hwf : (Ω'.set (.unnamed u) v).WF)
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none)
    (hnotStepShr : v.outerLoanShr?.isNone = Bool.true ∨ ∀ h', h ≠ .step h' .loanShr := by exact Or.inl rfl)
    (hnotInAbs : h.insideAbs = Bool.false := by rfl)
    (hnotInShr : h.insideSharedValue = Bool.false := by rfl) :
    (Ω''.set (.unnamed u) v_p).WF := by
  have huniq : h.UniqueAbsIn Ω' := hwf.allUniqueAbs.uniqueAbsIn h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold State.AllUniqueAbs
    rw [State.set_abs, State.abs_map_absId_update hupd]
    exact hwf.allUniqueAbs
  · intro ℓ hshr
    have hshr' : (Ω'.set (.unnamed u) v).containsLoanShr ℓ := by
      rw [State.containsLoanShr_iff_anyValTree] at hshr ⊢
      exact anyValTree_assign hlook hupd hfresh hshr
    obtain ⟨hlm, hbm⟩ := hwf.noMixedLoans ℓ hshr'
    refine ⟨fun hlm_res => hlm ?_, fun hbm_res => hbm ?_⟩
    · rw [State.containsLoanMut_iff_anyValTree] at hlm_res ⊢
      exact anyValTree_assign hlook hupd hfresh hlm_res
    · rw [State.containsBorrowMut_iff_anyValTree] at hbm_res ⊢
      exact anyValTree_assign hlook hupd hfresh hbm_res
  · intro σ
    rw [atMostOneSym_iff]
    exact atMostOneOf_assign (valStepAdditive_countSym σ)
      ((atMostOneSym_iff).mp (hwf.uniqueSym σ)) hlook hupd hfresh huniq
  · intro ℓ
    rw [atMostOneLoanMut_iff]
    exact atMostOneOf_assign (valStepAdditive_countLoanMut ℓ)
      ((atMostOneLoanMut_iff).mp (hwf.uniqueLoanMut ℓ)) hlook hupd hfresh huniq
  · intro ℓ
    rw [atMostOneBorrowMut_iff]
    exact atMostOneOf_assign (valStepAdditive_countBorrowMut ℓ)
      ((atMostOneBorrowMut_iff).mp (hwf.uniqueBorrowMut ℓ)) hlook hupd hfresh huniq
  · intro ℓ hbsr
    have hbsr' : (Ω'.set (.unnamed u) v).containsBorrowShrRes ℓ :=
      (State.containsBorrowShrRes_iff_anyValTree _ ℓ).mpr
        (anyValTree_assign hlook hupd hfresh ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr))
    exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (anyValTree_assign_symm hlook hupd hfresh huniq
        ((State.containsLoanShr_iff_anyValTree _ ℓ).mp (hwf.borrowShrResHasLoan ℓ hbsr')))
  · intro ℓ hbm
    have hbm' : (Ω'.set (.unnamed u) v).containsBorrowMut ℓ :=
      (State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (anyValTree_assign hlook hupd hfresh ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hbm))
    exact (State.containsLoanMut_iff_anyValTree _ ℓ).mpr
      (anyValTree_assign_symm hlook hupd hfresh huniq
        ((State.containsLoanMut_iff_anyValTree _ ℓ).mp (hwf.borrowMutHasLoan ℓ hbm')))
  · have hfresh_orig : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
    have hv_ns : v.noStackedLoanShr = Bool.true := hwf.noStackedLoanShr.1 (.unnamed u) v (State.set_self ..)
    have hns_Ω' : Ω'.NoStackedLoanShr :=
      ⟨fun id' w hg => hwf.noStackedLoanShr.1 id' w (by
        rw [State.set_ne _ _ (fun e => by subst e; rw [hfresh_orig] at hg; cases hg)]; exact hg),
       hwf.noStackedLoanShr.2⟩
    have hvp_ns : v_p.noStackedLoanShr = Bool.true := hns_Ω'.of_lookup hlook
    exact (hns_Ω'.of_update hupd hv_ns hnotStepShr).set (.unnamed u) hvp_ns
  · have hfresh_orig : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
    have h_env_Ω' : Ω'.EnvIsEnvVal := fun id' w hg => hwf.envIsEnvVal id' w (by
      rw [State.set_ne _ _ (fun e => by subst e; rw [hfresh_orig] at hg; cases hg)]; exact hg)
    have hv_env : v.isEnvVal = Bool.true := hwf.envIsEnvVal (.unnamed u) v (State.set_self ..)
    have hvp_env : v_p.isEnvVal = Bool.true := h_env_Ω'.of_lookup hlook hnotInAbs
    exact (h_env_Ω'.of_update hupd (fun _ => hv_env)).set (.unnamed u) hvp_env
  · intro ℓ
    have hfresh_orig : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
    obtain ⟨τ_ref, hzl_u, hzb_u⟩ := hwf.sharedLoansTyped ℓ
    have hv_l : v.badLoanShrTy ℓ τ_ref = 0 := hzl_u.1 (.unnamed u) v (State.set_self ..)
    have hv_b : v.badBorrowShrResTy ℓ τ_ref = 0 := hzb_u.1 (.unnamed u) v (State.set_self ..)
    have hzl' : IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω' :=
      ⟨fun id' w hg => hzl_u.1 id' w (by
        rw [State.set_ne _ _ (fun e => by subst e; rw [hfresh_orig] at hg; cases hg)]; exact hg),
       hzl_u.2⟩
    have hzb' : IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω' :=
      ⟨fun id' w hg => hzb_u.1 id' w (by
        rw [State.set_ne _ _ (fun e => by subst e; rw [hfresh_orig] at hg; cases hg)]; exact hg),
       hzb_u.2⟩
    have hvp_l : v_p.badLoanShrTy ℓ τ_ref = 0 :=
      Classical.byContradiction fun hne =>
        not_isZeroOf_badLoanShrTy_of_lookup_pos hlook huniq (by omega) hzl'
    have hvp_b : v_p.badBorrowShrResTy ℓ τ_ref = 0 :=
      Classical.byContradiction fun hne =>
        IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq (by omega) hzb'
    exact ⟨τ_ref,
      (isZeroOf_badLoanShrTy_of_update_le hzl' hlook hupd huniq (Or.inl hnotInShr) (by omega)).of_set_zero_general (.unnamed u) hvp_l,
      (hzb'.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (by omega)).of_set_zero_general (.unnamed u) hvp_b⟩

/-- Frame variable dropping `DropVars` preserves `State.WF`. -/
theorem DropVars.preserves_wf {m : SymMode} {Ω Ω' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.WF) (hdrop : DropVars m Ω xs Ω') : Ω'.WF := by
  induction hdrop with
  | nil =>
    exact hΩ
  | @cons Ω₀ Ω₁ Ω₂ x τ xs h v_p u hres hlook _ hupd hfresh _ _ ih =>
    have hfresh₀ : Ω₀ (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
    have hwf_set := State.WF.of_assign_write
      (hΩ.set_bot (.unnamed u) τ (fun _ hw => by rw [hfresh₀] at hw; cases hw)) hlook hupd hfresh
      (hnotInAbs := by cases hres; rfl) (hnotInShr := by cases hres; rfl)
    have hx_bot : (Ω₁.set (.unnamed u) v_p) (.var x) = some (.bot τ) := by
      cases hres
      simp only [State.update, Option.some.injEq] at hupd
      subst hupd
      rw [State.set_ne _ _ (fun h => Ident.noConfusion h), State.set_self]
    exact ih (hwf_set.erase (.var x) (fun w hw _ => by rw [hx_bot] at hw; cases hw; exact ⟨rfl, rfl⟩))

/-- Returning from a call `PopReturn` preserves `State.WF`. -/
theorem PopReturn.preserves_wf {m : SymMode} {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.WF) (hpop : PopReturn m Ω retVar retTy dest Ω') : Ω'.WF := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v _hty_bor =>
    rename_i Ω₁ Ω₂ h v_ret v_p u
    have hfresh' : (Ω₁.erase (.var retVar)) (.unnamed u) = none :=
      State.update_eq_none_of_eq_none hupd hfresh
    have hfresh₁ : Ω₁ (.unnamed u) = none := by
      simpa [State.erase_apply] using hfresh'
    have hret_bot : (Ω₁.set (.unnamed u) v_ret) (.var retVar) = some (.bot retTy) := by
      rcases hmove with ⟨hres_ret, _, _, hupd_ret, _⟩
      cases hres_ret
      simp only [State.update, Option.some.injEq] at hupd_ret
      subst hupd_ret
      rw [State.set_ne _ _ (fun h => Ident.noConfusion h), State.set_self]
      rfl
    have hwf₁ : ((Ω₁.set (.unnamed u) v_ret).erase (.var retVar)).WF :=
      ((EvalOp.preserves_wf hΩ hmove).2 (.unnamed u) hfresh₁).erase (.var retVar)
        (fun w hw _ => by rw [hret_bot] at hw; cases hw; exact ⟨rfl, rfl⟩)
    have hcomm : (Ω₁.set (.unnamed u) v_ret).erase (.var retVar) =
        (Ω₁.erase (.var retVar)).set (.unnamed u) v_ret := by
      ext id
      · simp only [State.erase_apply, State.set_apply]
        by_cases h₁ : id == .var retVar <;> by_cases h₂ : id == .unnamed u
        · have e₁ := eq_of_beq h₁; have e₂ := eq_of_beq h₂; subst e₁; cases e₂
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
      · rfl
    rw [hcomm] at hwf₁
    exact State.WF.of_assign_write hwf₁ hlook hupd hfresh (Or.inr (ResolvePlace.ne_step_loanShr_of_mut hres))
      (hres.insideAbs_false_of_ne_imm (by decide)) (hres.insideSharedValue_false_of_ne_imm (by decide))

theorem assign_preserves_wf {m : SymMode} {Ω Ω' Ω'' : State} {rv : Rval}
    {p : Place} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hΩ : Ω.WF)
    (hrv : EvalRval m Ω rv v Ω')
    (_hres : ResolvePlace Ω' .mut p h)
    (hlook : Ω'.lookup h = some v_p)
    (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none) :
    (Ω''.set (.unnamed u) v_p).WF := by
  have ⟨_, hset⟩ := EvalRval.preserves_wf hΩ hrv
  have hfresh_orig : Ω' (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  exact State.WF.of_assign_write (hset (.unnamed u) hfresh_orig) hlook hupd hfresh (Or.inr (ResolvePlace.ne_step_loanShr_of_mut _hres))
    (_hres.insideAbs_false_of_ne_imm (by decide)) (_hres.insideSharedValue_false_of_ne_imm (by decide))

theorem StepEvalStmt.preserves_wf_aux {m : SymMode} {prog : Prog} {n : Nat} {Ω : State}
    {s : Stmt} {res : StepResult}
    (heval : StepEvalStmt m prog n Ω s res) :
    ∀ {r : Outcome} {Ω' : State}, res = .done r Ω' → Ω.WF → Ω'.WF := by
  induction heval with
  | zero => intro _ _ hres; contradiction
  | reorg hreorg heval ih =>
    intro r Ω' hres hΩ₀
    have hΩ₁ := Reorg.preserves_wf hΩ₀ hreorg
    exact ih hres hΩ₁
  | postReorg _ hreorg ih =>
    intro r Ω' hres hΩ₀
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact Reorg.preserves_wf (ih rfl hΩ₀) hreorg
  | skip _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | seqUnit _ _ ih₀ ih₁ =>
    intro r Ω' hres hΩ₀
    have hΩ₁ := ih₀ rfl hΩ₀
    exact ih₁ hres hΩ₁
  | seqPropagate _ _ ih₀ =>
    intro r Ω' hres hΩ
    exact ih₀ hres hΩ
  | seqDiv _ _ =>
    intro _ _ hres; contradiction
  | ifTrue hcond _ ih =>
    intro r Ω' hres hΩ
    have hΩ'cond := (EvalOp.preserves_wf hΩ hcond).1
    exact ih hres hΩ'cond
  | ifFalse hcond _ ih =>
    intro r Ω' hres hΩ
    have hΩ'cond := (EvalOp.preserves_wf hΩ hcond).1
    exact ih hres hΩ'cond
  | matchSum _ _ _ ih =>
    intro r Ω' hres hΩ
    exact ih hres hΩ
  | output _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | assign hrv hres hlook _ hupd hfresh _ _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact assign_preserves_wf hΩ hrv hres hlook hupd hfresh
  | ret _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | panic _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | brk _ _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | cont _ _ _ =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq; exact hΩ
  | loopBreakInner _ ih =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact ih rfl hΩ
  | loopBreakOuter _ ih =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact ih rfl hΩ
  | loopContinueInner _ _ ih₁ ih₂ =>
    intro r Ω'' hres hΩ
    have hΩ' := ih₁ rfl hΩ
    exact ih₂ hres hΩ'
  | loopContinueOuter _ ih =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact ih rfl hΩ
  | loopPanic _ ih =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact ih rfl hΩ
  | loopReturn _ ih =>
    intro r Ω' hres hΩ
    injection hres with _ hΩ'eq
    subst hΩ'eq
    exact ih rfl hΩ
  | loopDiv _ _ =>
    intro _ _ hres; contradiction
  | callRet _ hargs hinit _ hdrop hpop ih =>
    intro r Ω' hres hΩ₀
    injection hres with _ hΩ'eq
    subst hΩ'eq
    have hΩ₁ := PassArgs.preserves_wf hΩ₀ hargs
    have hΩ₂ := InitVars.preserves_wf hΩ₁ hinit
    have hΩ₃ := ih rfl hΩ₂
    have hΩ₄ := DropVars.preserves_wf hΩ₃ hdrop
    exact PopReturn.preserves_wf hΩ₄ hpop
  | callPanic _ hargs hinit _ ih =>
    intro r Ω' hres hΩ₀
    injection hres with _ hΩ'eq
    subst hΩ'eq
    have hΩ₁ := PassArgs.preserves_wf hΩ₀ hargs
    have hΩ₂ := InitVars.preserves_wf hΩ₁ hinit
    exact ih rfl hΩ₂
  | callDiv _ _ _ _ _ =>
    intro _ _ hres; contradiction

/-- Step-indexed statement evaluation `StepEvalStmt` preserves `State.WF`. -/
theorem StepEvalStmt.preserves_wf {m : SymMode} {prog : Prog} {n : Nat} {Ω Ω' : State}
    {s : Stmt} {r : Outcome}
    (hΩ : Ω.WF) (heval : StepEvalStmt m prog n Ω s (.done r Ω')) : Ω'.WF :=
  StepEvalStmt.preserves_wf_aux heval rfl hΩ


end LeanDev.LLBCSharp
