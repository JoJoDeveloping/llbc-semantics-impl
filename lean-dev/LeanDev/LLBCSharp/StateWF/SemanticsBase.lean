/-
  LLBC# — State Well-Formedness: Operational Semantics Preservation
  =================================================================

  Preservation of `State.WF` across reorganization (`Reorg`) and operational
  steps (`EvalRvalue`, `StepStmt`, `Step`, `Steps`).
-/
import LeanDev.LLBCSharp.StateWF.RefinementBase
import LeanDev.LLBCSharp.Basic.Semantics

namespace LeanDev.LLBCSharp

/-! ## 6. Preservation Across Operational Semantics -/


theorem Val.treeSum_fLoanShr_of_canEndMutBor {v : Val} (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanShr ℓ) = 0 := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ | sym _ _ => rfl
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
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ | sym _ _ => rfl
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
  | lit _ | rawPtr _ _ _ | borrowShr _ | sym _ _ => rfl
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

theorem ReleaseAbsValsHLLC.not_containsLoanShr {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {ℓ : Loan} (hno : ¬ Ω.containsLoanShr ℓ) :
    ¬ Ω'.containsLoanShr ℓ := by
  induction hrel with
  | nil => exact hno
  | plain _ _ ih => exact ih hno
  | @sharedBorrow Ω_i _ ℓ₀ _ rest u _ _ hfresh _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ _ _ hfreshAnon _ _ _ _ _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem ReleaseAbsValsHLLC.not_containsLoanMut {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {ℓ : Loan} (hno : ¬ Ω.containsLoanMut ℓ) :
    ¬ Ω'.containsLoanMut ℓ := by
  induction hrel with
  | nil => exact hno
  | plain _ _ ih => exact ih hno
  | @sharedBorrow Ω_i _ ℓ₀ _ rest u _ _ hfresh _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ _ _ hfreshAnon _ _ _ _ _ ih =>
    apply ih
    rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · by_cases hEq : id' = .unnamed u
      · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
        subst hid'; cases hcon
      · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)

theorem ReleaseAbsValsHLLC.not_containsBorrowMut {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {ℓ : Loan} (hno : ¬ Ω.containsBorrowMut ℓ)
    (hvs : ∀ w ∈ vs, w.containsBorrowMut ℓ = Bool.false) :
    ¬ Ω'.containsBorrowMut ℓ := by
  induction hrel with
  | nil => exact hno
  | @plain _ _ v rest _ _ hplain _ ih =>
    apply ih hno (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
  | @sharedBorrow Ω_i _ ℓ₀ _ rest u _ _ hfresh _ ih =>
    apply ih
    · rintro (⟨id', w, hid', hcon⟩ | ⟨A, hA, hcon⟩)
      · by_cases hEq : id' = .unnamed u
        · subst hEq; simp only [State.set_apply, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hid'
          subst hid'; cases hcon
        · rw [State.set_ne _ _ hEq] at hid'; exact hno (Or.inl ⟨id', w, hid', hcon⟩)
      · exact hno (Or.inr ⟨A, hA, hcon⟩)
    · intro w hw
      exact hvs w (List.mem_cons_of_mem _ hw)
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ _ _ hfreshAnon _ _ _ _ _ ih =>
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

theorem ReleaseAbsValsHLLC.preserves_atMostOneSym {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) (σ' : SymId) (hamo : AtMostOneOf (Val.countSym σ') Ω) :
    AtMostOneOf (Val.countSym σ') Ω' := by
  induction hrel with
  | nil => exact hamo
  | plain _ _ ih => exact ih hamo
  | @sharedBorrow Ω_i _ ℓ₀ _ rest u _ _ hfresh _ ih =>
    apply ih
    exact AtMostOneOf.of_set_zero_general hamo (.unnamed u) (by simp [Val.countSym])
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ _ _ hfreshAnon hfreshSym _ _ _ _ ih =>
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

theorem ReleaseAbsValsHLLC.preserves_atMostOneBorrowMut_of_zero_sum {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {ℓ : Loan}
    (hamo : AtMostOneOf (Val.countBorrowMut ℓ) Ω)
    (hzero : listSumCnt (Val.countBorrowMut ℓ) vs = 0) :
    AtMostOneOf (Val.countBorrowMut ℓ) Ω' := by
  induction hrel with
  | nil => exact hamo
  | @plain _ _ v rest _ _ hplain _ ih =>
    have hv_z := Val.countBorrowMut_of_hasNoLoansOrBorrows hplain ℓ
    apply ih hamo
    simp [listSumCnt, hv_z] at hzero ⊢
    exact hzero
  | @sharedBorrow Ω_i _ ℓ₀ _ rest u _ _ hfresh _ ih =>
    apply ih
    · exact AtMostOneOf.of_set_zero_general hamo (.unnamed u) (by simp [Val.countBorrowMut])
    · simpa [listSumCnt, Val.countBorrowMut] using hzero
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ _ _ hfreshAnon _ _ _ _ hv' ih =>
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

theorem ReleaseAbsValsHLLC.preserves_atMostOneBorrowMut_of_zero {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {ℓ : Loan}
    (hz : IsZeroOf (Val.countBorrowMut ℓ) Ω)
    (hsum : listSumCnt (Val.countBorrowMut ℓ) vs ≤ 1) :
    AtMostOneOf (Val.countBorrowMut ℓ) Ω' := by
  induction hrel with
  | nil => exact AtMostOneOf.of_zero hz
  | @plain _ _ v rest _ _ hplain _ ih =>
    have hv_z := Val.countBorrowMut_of_hasNoLoansOrBorrows hplain ℓ
    apply ih hz
    simpa [listSumCnt, hv_z] using hsum
  | @sharedBorrow Ω_i _ ℓ₀ τ₀ rest u _ _ hfresh _ ih =>
    have hz_set : IsZeroOf (Val.countBorrowMut ℓ) (Ω_i.set (.unnamed u) (.borrowShr ℓ₀ τ₀)) := by
      refine ⟨fun id v hg => ?_, by simp [State.set_abs, hz.2]⟩
      by_cases heq : id = .unnamed u
      · subst heq; rw [State.set_self] at hg; injection hg with hv; subst hv
        rfl
      · rw [State.set_ne _ _ heq] at hg; exact hz.1 id v hg
    apply ih hz_set
    simpa [listSumCnt, Val.countBorrowMut] using hsum
  | @mutBorrow Ω_i _ ℓ₀ v' rest u σ τ _ _ hfreshAnon _ _ _ _ hv' ih =>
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
      exact ReleaseAbsValsHLLC.preserves_atMostOneBorrowMut_of_zero_sum ‹_› hamo_set hrest_zero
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

theorem ReleaseAbsValsHLLC.preserves_atMostOneLoanMut {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) (ℓ : Loan) (hamo : AtMostOneOf (Val.countLoanMut ℓ) Ω) :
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

theorem ReleaseAbsValsHLLC.preserves_noStackedLoanShr {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) (h : Ω.NoStackedLoanShr) : Ω'.NoStackedLoanShr := by
  induction hrel with
  | nil => exact h
  | plain _ _ ih => exact ih h
  | sharedBorrow _ _ ih => exact ih (h.set (.unnamed _) rfl)
  | mutBorrow _ _ _ _ _ _ ih => exact ih (h.set (.unnamed _) rfl)

theorem ReleaseAbsValsHLLC.preserves_envIsEnvVal {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) (h : Ω.EnvIsEnvVal) : Ω'.EnvIsEnvVal := by
  induction hrel with
  | nil => exact h
  | plain _ _ ih => exact ih h
  | sharedBorrow _ _ ih => exact ih (h.set (.unnamed _) rfl)
  | mutBorrow _ _ _ _ _ _ ih => exact ih (h.set (.unnamed _) rfl)

theorem ReleaseAbsValsHLLC.preserves_sharedLoansTyped {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs)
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


theorem CopyVal.canTakeMutBor_true {m : SymMode} {Ω : State} {v v' : Val}
    (hcopy : CopyVal m Ω v v') : v'.canTakeMutBor = Bool.true := by
  induction hcopy with
  | scalar _ | rawPtr _ _ _ | sharedBorrow _ | sym _ _ => rfl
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
  | rawPtr _ _ _ => rfl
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
  | rawPtr _ _ _ => simp [Val.countSym]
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
  | rawPtr _ _ _ => simp [Val.countSym] at hpos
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
  | scalar _ | rawPtr _ _ _ | sym _ _ => simp [Val.containsBorrowShrRes] at h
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
  | scalar _ | rawPtr _ _ _ | sym _ _ => simp [Val.badBorrowShrResTy]
  | sharedBorrow _ _ => exact Nat.le_refl _
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => simpa [Val.badBorrowShrResTy] using ih
  | pair _ _ _ ih₀ ih₁ => simp only [Val.badBorrowShrResTy]; omega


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


end LeanDev.LLBCSharp
