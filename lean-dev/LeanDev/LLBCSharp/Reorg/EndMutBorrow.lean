import LeanDev.LLBCSharp.Reorg.Pullback
import LeanDev.LLBCSharp.Reorg.EndShrResBorrow

namespace LeanDev.LLBCSharp

private def IsEndMutBorrowStep (ℓ : Loan) (Ω Ω' : State) : Prop :=
  ∃ h_loan h_borrow τ v Ω₁,
    Ω.lookup h_loan = some (.loanMut ℓ τ) ∧
    Ω.lookup h_borrow = some (.borrowMut ℓ v) ∧
    h_borrow.insideBorrowedValue = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω' ∧
    v.sizeof = τ.sizeof ∧
    (h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true) ∧
    h_loan.UniqueAbsIn Ω ∧
    EqUpToRegions (stateValTy Ω v) τ

private theorem Val.containsLoan_iff_or {ℓ : Loan} {v : Val} :
    v.containsLoan ℓ = Bool.true ↔
      v.containsLoanMut ℓ = Bool.true ∨
      v.containsBorrowMut ℓ = Bool.true ∨
      v.containsLoanShr ℓ = Bool.true ∨
      v.containsBorrowShrRes ℓ = Bool.true := by
  induction v with
  | lit _ | bot _ | sym _ _ | ignored _ =>
    simp [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes]
  | loanMut ℓ' _ | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simp [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes]
  | borrowMut ℓ' v ih =>
    simp only [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (rfl | hc)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · rcases ih.mp hc with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl (Or.inr h2))
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr h4))
    · rintro (h1 | (rfl | h2) | h3 | h4)
      · exact Or.inr (ih.mpr (Or.inl h1))
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr (Or.inr (Or.inl h2)))
      · exact Or.inr (ih.mpr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inr (ih.mpr (Or.inr (Or.inr (Or.inr h4))))
  | loanShr ℓ' v ih =>
    simp only [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (rfl | hc)
      · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
      · rcases ih.mp hc with h1 | h2 | h3 | h4
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl (Or.inr h3)))
        · exact Or.inr (Or.inr (Or.inr h4))
    · rintro (h1 | h2 | (rfl | h3) | h4)
      · exact Or.inr (ih.mpr (Or.inl h1))
      · exact Or.inr (ih.mpr (Or.inr (Or.inl h2)))
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inr (ih.mpr (Or.inr (Or.inr (Or.inr h4))))
  | left v _ ih | right v _ ih =>
    simp only [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes]
    exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Val.containsLoanMut, Val.containsBorrowMut,
      Val.containsLoanShr, Val.containsBorrowShrRes, Bool.or_eq_true]
    constructor
    · rintro (hc₀ | hc₁)
      · rcases ih₀.mp hc₀ with h1 | h2 | h3 | h4
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inl (Or.inl h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · rcases ih₁.mp hc₁ with h1 | h2 | h3 | h4
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inl (Or.inr h2))
        · exact Or.inr (Or.inr (Or.inl (Or.inr h3)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    · rintro ((h1 | h1) | (h2 | h2) | (h3 | h3) | (h4 | h4))
      · exact Or.inl (ih₀.mpr (Or.inl h1))
      · exact Or.inr (ih₁.mpr (Or.inl h1))
      · exact Or.inl (ih₀.mpr (Or.inr (Or.inl h2)))
      · exact Or.inr (ih₁.mpr (Or.inr (Or.inl h2)))
      · exact Or.inl (ih₀.mpr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inr (ih₁.mpr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inl (ih₀.mpr (Or.inr (Or.inr (Or.inr h4))))
      · exact Or.inr (ih₁.mpr (Or.inr (Or.inr (Or.inr h4))))

private theorem State.freshLoan_of_not_parts {Ω : State} {ℓ : Loan}
    (hlm : ¬ Ω.containsLoanMut ℓ) (hbm : ¬ Ω.containsBorrowMut ℓ)
    (hls : ¬ Ω.containsLoanShr ℓ) (hbs : ¬ Ω.containsBorrowShrRes ℓ) :
    Ω.FreshLoan ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · rcases Val.containsLoan_iff_or.mp hc with h | h | h | h
    · exact hlm (Or.inl ⟨id, v, hg, h⟩)
    · exact hbm (Or.inl ⟨id, v, hg, h⟩)
    · exact hls (Or.inl ⟨id, v, hg, h⟩)
    · exact hbs (Or.inl ⟨id, v, hg, h⟩)
  · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
    obtain ⟨v, hv, hc⟩ := hc
    rcases Val.containsLoan_iff_or.mp hc with h | h | h | h
    · exact hlm (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩)
    · exact hbm (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩)
    · exact hls (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩)
    · exact hbs (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩)

private theorem IsEndMutBorrowStep.toReorg {ℓ : Loan} {Ω Ω' : State}
    (h : IsEndMutBorrowStep ℓ Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  obtain ⟨h_loan, h_borrow, τ, v, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq, hty⟩ := h
  exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty

theorem endMutBorrow_comm_anonValue {Ω_l Ω₁_r Ω'_r : State}
    {u : Unnamed} {v_anon : Val}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hclear : v_anon.isAnonClearable = Bool.true)
    (hloan : (Ω_l.set (.unnamed u) v_anon).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (Ω_l.set (.unnamed u) v_anon).lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : (Ω_l.set (.unnamed u) v_anon).update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn (Ω_l.set (.unnamed u) v_anon))
    (hty : EqUpToRegions (stateValTy (Ω_l.set (.unnamed u) v_anon) v) τ) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have hne_loan : h_loan.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hloan (by simp [Val.containsLoan])
  have hne_bor : h_borrow.root ≠ .id (.unnamed u) :=
    State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hbor (by simp [Val.containsLoan])
  have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_loan] at hloan
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v) := by
    rwa [State.lookup_set_ne_root Ω_l v_anon hne_bor] at hbor
  have huniq_l : h_loan.UniqueAbsIn Ω_l :=
    (Hole.uniqueAbsIn_set h_loan Ω_l (.unnamed u) v_anon).mp huniq
  rw [State.update_set_ne_root Ω_l v_anon (.bot (.refMut 0 v.ty)) hne_bor] at hupd₁
  cases hupd₁_l : Ω_l.update h_borrow (.bot (.refMut 0 v.ty)) with
  | none => simp [hupd₁_l] at hupd₁
  | some Ω₁_l =>
    simp only [hupd₁_l, Option.map_some, Option.some.injEq] at hupd₁
    subst hupd₁
    rw [State.update_set_ne_root Ω₁_l v_anon v hne_loan] at hupd₂
    cases hupd₂_l : Ω₁_l.update h_loan v with
    | none => simp [hupd₂_l] at hupd₂
    | some Ω'_l =>
      simp only [hupd₂_l, Option.map_some, Option.some.injEq] at hupd₂
      subst hupd₂
      have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd₂_l hne_loan,
            State.update_apply_ne_root hupd₁_l hne_bor, hfreshAnon]
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_l,
          eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
        StateRelM.anonValue hfresh'_l hclear⟩

theorem endMutBorrow_comm_abs_only {m : Nat} {Ω_l Ω_r Ω₁_r Ω'_r : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (hty : EqUpToRegions (stateValTy Ω_r v) τ)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ Ω'_r : State, StateRelM m { Ω'_r with abs := Ω_l.abs } { Ω'_r with abs := Ω_r.abs }) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM m Ω'_l Ω'_r := by
  have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
  obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
  obtain ⟨hupd₂_l, habs₂⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
  have hrel_step := hstep Ω'_r
  rw [State.with_abs_eq_self (habs₂.trans habs₁).symm] at hrel_step
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    Or.inr ⟨{ Ω₁_r with abs := Ω_l.abs }, h_loan, h_borrow, ℓ, τ, v,
      hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs,
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs),
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
    hrel_step⟩

theorem endMutBorrow_comm_moveValue
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r Ω'_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRelM⟩
  · have hty_v : EqUpToRegions v_r.ty τ := eqUpToRegions_stateValTy_iff.mp hty
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
        · have hln := hloan
          rw [State.lookup_append hbor, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    have hbot_bor : ∀ vh, (Val.borrowMut ℓ v_r).lookup vh = some (.bot τ_mv) →
        ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
      intro vh hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
        exact ⟨.borrowMut, vh', rfl, rfl⟩
    have hbot_loan : ∀ vh, (Val.loanMut ℓ τ).lookup vh = some (.bot τ_mv) →
        ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
      intro vh hl; obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hl; cases hEq
    obtain ⟨Ω_tmp, htmp, _⟩ := State.update_lookup_self hloan v_r
    obtain ⟨_, hloan_l, _, _⟩ := hm.step_pullback hloan htmp hbot_loan (by simpa [Val.sizeof] using hsize) (Or.inr rfl) hty_v
    obtain ⟨Ω₁_l, hbor_l, hupd₁_l, hm₁⟩ := hm.step_pullback hbor hupd₁ hbot_bor rfl (Or.inl rfl) (.refl _)
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁, hloan]
    obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ := hm₁.step_pullback hloan_1r hupd₂ hbot_loan hsize (Or.inr rfl) hty_v
    have hbor_notInBor_l : (h_borrow.replaceIdRoot (.unnamed u) h_mv).insideBorrowedValue = Bool.false := by
      rw [Hole.insideBorrowedValue_replaceIdRoot hm.1, hnotInBor]
    have hbor_notInAbs_l : (h_borrow.replaceIdRoot (.unnamed u) h_mv).insideAbs = Bool.false := by
      rw [Hole.insideAbs_replaceIdRoot hm.2.1, hnotInAbs]
    have hloan_notAbs_eq : (h_loan.replaceIdRoot (.unnamed u) h_mv).insideAbs = h_loan.insideAbs := by
      rw [Hole.insideAbs_replaceIdRoot hm.2.1]
    have hplain_abs_l : (h_loan.replaceIdRoot (.unnamed u) h_mv).insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := by
      rw [hloan_notAbs_eq]; exact hplain_abs
    have huniq_l : (h_loan.replaceIdRoot (.unnamed u) h_mv).UniqueAbsIn Ω_l :=
      hm.uniqueAbsIn huniq
    exact ⟨Ω'_l,
      Or.inr ⟨Ω₁_l, h_loan.replaceIdRoot (.unnamed u) h_mv, h_borrow.replaceIdRoot (.unnamed u) h_mv,
        ℓ, τ, v_r, hloan_l, hbor_l, hbor_notInBor_l, hbor_notInAbs_l, hvalid,
        hupd₁_l, hupd₂_l, hsize, hplain_abs_l, huniq_l, eqUpToRegions_stateValTy_iff.mpr hty_v⟩,
      hm'.toStateRelM⟩

private theorem State.exists_loanShr_after_update_ty_priv
    {Ω Ω' : State} {h_u h_l : Hole} {u_val w_val v_l : Val} {ℓ₀ : Loan}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hlook_u : Ω.lookup h_u = some u_val)
    (hupd_u : Ω.update h_u w_val = some Ω')
    (hno_ls : ∀ vh w, u_val.lookup vh ≠ some (.loanShr ℓ₀ w))
    (hty_w : EqUpToRegions w_val.ty u_val.ty) :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) ∧ EqUpToRegions v'_l.ty v_l.ty := by
  by_cases hp : h_l.IsPrefixOf h_u
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append] at hlook_u
      rw [hlook_l] at hlook_u; injection hlook_u with heq
      exact False.elim (hno_ls .here v_l (by simp [Val.lookup, heq]))
    · obtain ⟨w_l, hw_upd, hupd_hl⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ vh') hupd_u
      have hl := hlook_u
      rw [State.lookup_append hlook_l, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      rw [Val.update_prepend] at hw_upd
      rcases Option.map_eq_some_iff.mp hw_upd with ⟨v'_l, hv'_upd, rfl⟩
      exact ⟨v'_l, State.lookup_of_update hupd_hl, Val.eqUpToRegions_ty_of_update hl hv'_upd hty_w⟩
  · have hdisj : h_u.Disjoint h_l := by
      refine ⟨?_, hp⟩
      intro hp_u
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_u
      rw [State.lookup_append hlook_u vh] at hlook_l
      exact hno_ls vh v_l hlook_l
    exact ⟨v_l, by rw [State.lookup_of_update_disjoint hdisj hupd_u, hlook_l], .refl _⟩

theorem endMutBorrow_exists_loanShr_after
    {Ω Ω₁ Ω' : State} {h_l h_loan h_bor : Hole} {v_l v : Val} {ℓ₀ ℓ : Loan} {τ : Ty}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hbor : Ω.lookup h_bor = some (.borrowMut ℓ v))
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_bor (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hloan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₂ : Ω₁.update h_loan v = some Ω') :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) := by
  obtain ⟨v₁, hl₁⟩ := State.exists_loanShr_after_update hlook_l hbor hupd₁
    (fun vh w hl => by
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
        have hc := Val.canEndMutBor_of_lookup hvalid hl; simp [Val.canEndMutBor] at hc)
  exact State.exists_loanShr_after_update hl₁ hloan₁ hupd₂
    (fun vh w hl => by
      obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hl; cases heq)

private theorem endMutBorrow_exists_loanShr_after_ty
    {Ω Ω₁ Ω' : State} {h_l h_loan h_bor : Hole} {v_l v : Val} {ℓ₀ ℓ : Loan} {τ : Ty}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hbor : Ω.lookup h_bor = some (.borrowMut ℓ v))
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_bor (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hloan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ))
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (hty : EqUpToRegions v.ty τ) :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) ∧ EqUpToRegions v'_l.ty v_l.ty := by
  obtain ⟨v₁, hl₁, hty₁⟩ := State.exists_loanShr_after_update_ty_priv hlook_l hbor hupd₁
    (fun vh w hl => by
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · cases hl
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
        have hc := Val.canEndMutBor_of_lookup hvalid hl; simp [Val.canEndMutBor] at hc)
    (.refl _)
  obtain ⟨v₂, hl₂, hty₂⟩ := State.exists_loanShr_after_update_ty_priv hl₁ hloan₁ hupd₂
    (fun vh w hl => by
      obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hl; cases heq)
    hty
  exact ⟨v₂, hl₂, hty₂.trans hty₁⟩

theorem endMutBorrow_comm_clearAbs {Ω_l Ω'_r : State} {A : RegionAbs}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hempty : A.vals = [])
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneEndMutBorrow (Ω_l.removeAbs A.absId) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.clearAbs hA hempty huniq⟩
  · have hne_loan : h_loan.root.absId? ≠ some A.absId :=
      Hole.root_absId?_ne_of_lookup_removeAbs hloan
    have hne_bor : h_borrow.root.absId? ≠ some A.absId := by
      intro hEq
      have hnone := Hole.absId?_eq_none_of_not_insideAbs hnotInAbs
      rw [hnone] at hEq; cases hEq
    have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [← State.lookup_removeAbs_ne_root Ω_l hne_loan]; exact hloan
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v) := by
      rw [← State.lookup_removeAbs_ne_root Ω_l hne_bor]; exact hbor
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan_l (Val.isAtomic_loanMut ℓ) hbor_l with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan_l; rw [hloan_l] at hbor_l; cases hbor_l
        · have hln := hloan_l
          rw [State.lookup_append hbor_l, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hv_look : v.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v.ty))
    have hupd₁_rem := State.update_removeAbs_ne_root hne_bor hupd₁_l
    rw [hupd₁] at hupd₁_rem
    injection hupd₁_rem with hΩ₁_eq
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v
    have hupd₂_rem := State.update_removeAbs_ne_root hne_loan hupd₂_l
    rw [← hΩ₁_eq, hupd₂] at hupd₂_rem
    injection hupd₂_rem with hΩ'_eq
    have hA₁ : Ω₁_l.findAbs? A.absId = some A := by
      rw [State.findAbs?_of_update_ne_root_absId hne_bor hupd₁_l, hA]
    have hA' : Ω'_l.findAbs? A.absId = some A := by
      rw [State.findAbs?_of_update_ne_root_absId hne_loan hupd₂_l, hA₁]
    have huniq' : Ω'_l.UniqueAbsAt A.absId := by
      unfold State.UniqueAbsAt
      rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
          State.countP_absId_eq_of_update A.absId hupd₁_l]
      exact huniq
    have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := by
      unfold Hole.UniqueAbsIn State.UniqueAbsAt
      cases habs : h_loan.absId? with
      | none => trivial
      | some a =>
        have hne_a : a ≠ A.absId := by
          intro heq; subst heq; rw [Hole.absId?_eq_root_absId?] at habs; exact hne_loan habs
        have hq : (Ω_l.removeAbs A.absId).UniqueAbsAt a := by
          unfold Hole.UniqueAbsIn at huniq_loan; rw [habs] at huniq_loan; exact huniq_loan
        exact State.uniqueAbsAt_of_removeAbs_ne hne_a hq
    exact ⟨Ω'_l,
      Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v,
        hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_loan_l,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
      by rw [hΩ'_eq]; exact StateRelM.clearAbs hA' hempty huniq'⟩

theorem endMutBorrow_comm_freshSharedBorrow
    {Ω_l Ω'_r : State} {h₀ : Hole} {ℓ₀ : Loan} {τ_shr : Ty} {v₀ : Val} {u : Unnamed}
    (hlook₀ : Ω_l.lookup h₀ = some (.loanShr ℓ₀ v₀))
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hty_shr : EqUpToRegions v₀.ty τ_shr)
    (hstep : IsZeroOrOneEndMutBorrow (Ω_l.set (.unnamed u) (.borrowShr ℓ₀ τ_shr)) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.freshSharedBorrow hlook₀ hfreshAnon hty_shr⟩
  · have hlook_u : (Ω_l.set (.unnamed u) (.borrowShr ℓ₀ τ_shr)).lookup (.id (.unnamed u)) =
        some (.borrowShr ℓ₀ τ_shr) := State.set_self _ _ _
    have hne_loan : h_loan.root ≠ .id (.unnamed u) := by
      intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan
      rw [heq, hr, Hole.ofRoot, State.lookup_append hlook_u] at hloan
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hloan; cases hEq
    have hne_bor : h_borrow.root ≠ .id (.unnamed u) := by
      intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_borrow
      rw [heq, hr, Hole.ofRoot, State.lookup_append hlook_u] at hbor
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hbor; cases hEq
    have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rwa [State.lookup_set_ne_root Ω_l _ hne_loan] at hloan
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v) := by
      rwa [State.lookup_set_ne_root Ω_l _ hne_bor] at hbor
    have huniq_l : h_loan.UniqueAbsIn Ω_l :=
      (Hole.uniqueAbsIn_set h_loan Ω_l (.unnamed u) (.borrowShr ℓ₀ τ_shr)).mp huniq
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan_l (Val.isAtomic_loanMut ℓ) hbor_l with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan_l; rw [hloan_l] at hbor_l; cases hbor_l
        · have hln := hloan_l
          rw [State.lookup_append hbor_l, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hv_look : v.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    rw [State.update_set_ne_root Ω_l _ (.bot (.refMut 0 v.ty)) hne_bor, Option.map_eq_some_iff] at hupd₁
    obtain ⟨Ω₁_l, hupd₁_l, rfl⟩ := hupd₁
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    rw [State.update_set_ne_root Ω₁_l _ v hne_loan, Option.map_eq_some_iff] at hupd₂
    obtain ⟨Ω'_l, hupd₂_l, rfl⟩ := hupd₂
    have hfresh' : Ω'_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor, hfreshAnon]
    obtain ⟨v'₀, hlook'₀, hty_v0⟩ := endMutBorrow_exists_loanShr_after_ty
      hlook₀ hbor_l hvalid hupd₁_l hloan_1l hupd₂_l (eqUpToRegions_stateValTy_iff.mp hty)
    exact ⟨Ω'_l,
      Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v,
        hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_l,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
      StateRelM.freshSharedBorrow hlook'₀ hfresh' (hty_v0.trans hty_shr)⟩

theorem Val.countLoanShr_of_canEndMutBor {v : Val} (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanShr ℓ = 0 := by
  induction v with
  | lit _ | bot _ | borrowShr _ _ | sym _ _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ => cases hv
  | left u _ ih | right u _ ih | borrowMut _ u ih =>
    have hcan : u.canEndMutBor = Bool.true := by simpa [Val.canEndMutBor] using hv
    exact ih hcan
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.canEndMutBor, Bool.and_eq_true] at hv
    simp only [Val.countLoanShr, ih₀ hv.1, ih₁ hv.2, Nat.add_zero]

theorem endMutBorrow_comm_substLoan
    {Ω_l Ω'_r : State} {ℓ_new ℓ_old : Loan}
    (hfresh_new : Ω_l.FreshLoan ℓ_new)
    (hvalid_old : Ω_l.ValidSubstLoan ℓ_old)
    (hstep : IsZeroOrOneEndMutBorrow (Ω_l.substLoan ℓ_new ℓ_old) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.substLoan hfresh_new hvalid_old⟩
  · rw [State.lookup_substLoan, Option.map_eq_some_iff] at hloan hbor
    obtain ⟨u_loan, hloan_l_raw, hu_loan_eq⟩ := hloan
    obtain ⟨u_bor, hbor_l_raw, hu_bor_eq⟩ := hbor
    cases u_loan <;> simp [Val.substLoan] at hu_loan_eq
    rename_i ℓ_l τ_l
    rcases hu_loan_eq with ⟨hℓ_l, rfl⟩
    cases u_bor <;> simp [Val.substLoan] at hu_bor_eq
    rename_i ℓ_b v_b
    rcases hu_bor_eq with ⟨hℓ_b, rfl⟩
    have hne_l_new : ℓ_l ≠ ℓ_new := fun he => by
      subst he
      have hc := hfresh_new.containsLoan_false_of_lookup hloan_l_raw
      simp [Val.containsLoan] at hc
    have hne_b_new : ℓ_b ≠ ℓ_new := fun he => by
      subst he
      have hc := hfresh_new.containsLoan_false_of_lookup hbor_l_raw
      simp [Val.containsLoan] at hc
    have hℓ_b_eq_l : ℓ_b = ℓ_l := by
      by_cases hl : ℓ_l = ℓ_old <;> by_cases hb : ℓ_b = ℓ_old
      · rw [hl, hb]
      · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hℓ_b
        exact False.elim (hne_b_new (hℓ_b.trans hℓ_l.symm))
      · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hℓ_b
        exact False.elim (hne_l_new (hℓ_l.trans hℓ_b.symm))
      · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hℓ_b
        exact hℓ_b.trans hℓ_l.symm
    cases hℓ_b_eq_l
    have hvalid_l : v_b.canEndMutBor = Bool.true := by
      rwa [Val.canEndMutBor_substLoan] at hvalid
    have hsize_l : v_b.sizeof = τ_l.sizeof := by
      rwa [Val.sizeof_substLoan] at hsize
    have hplain_l : h_loan.insideAbs = Bool.true → v_b.hasPlainTy τ_l = Bool.true := by
      intro hin
      have hp := hplain_abs hin
      rwa [Val.hasPlainTy_substLoan] at hp
    have huniq_l : h_loan.UniqueAbsIn Ω_l :=
      (Hole.uniqueAbsIn_substLoan ℓ_new ℓ_old).mp huniq_loan
    have hty_l : EqUpToRegions (stateValTy Ω_l v_b) τ_l := by
      have ht := eqUpToRegions_stateValTy_iff.mp hty
      rw [Val.ty_substLoan] at ht
      exact eqUpToRegions_stateValTy_iff.mpr ht
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan_l_raw (Val.isAtomic_loanMut ℓ_l) hbor_l_raw with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan_l_raw; rw [hloan_l_raw] at hbor_l_raw; cases hbor_l_raw
        · have hln := hloan_l_raw
          rw [State.lookup_append hbor_l_raw, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hv_look : v_b.lookup vh' = some (.loanMut ℓ_l τ_l) := by simpa [Val.lookup] using hln
          have hc := Val.canEndMutBor_of_lookup hvalid_l hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    rw [Val.ty_substLoan] at hupd₁
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_raw (.bot (.refMut 0 v_b.ty))
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ_l τ_l) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l_raw]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_b
    have h1 := State.update_substLoan Ω_l h_borrow (.bot (.refMut 0 v_b.ty)) ℓ_new ℓ_old
    simp only [Val.substLoan, hupd₁, hupd₁_l, Option.map_some, Option.some.injEq] at h1
    subst h1
    have h2 := State.update_substLoan Ω₁_l h_loan v_b ℓ_new ℓ_old
    simp only [hupd₂, hupd₂_l, Option.map_some, Option.some.injEq] at h2
    subst h2
    have hstep_l : IsZeroOrOneEndMutBorrow Ω_l Ω'_l :=
      Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ_l, τ_l, v_b,
        hloan_l_raw, hbor_l_raw, hnotInBor, hnotInAbs, hvalid_l,
        hupd₁_l, hupd₂_l, hsize_l, hplain_l, huniq_l, hty_l⟩
    have hv_b_no_new : v_b.containsLoan ℓ_new = Bool.false := by
      have hc := hfresh_new.containsLoan_false_of_lookup hbor_l_raw
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    have hfresh_new₁ : Ω₁_l.FreshLoan ℓ_new :=
      State.FreshLoan.of_update hfresh_new hupd₁_l rfl
    have hfresh_new' : Ω'_l.FreshLoan ℓ_new :=
      State.FreshLoan.of_update hfresh_new₁ hupd₂_l hv_b_no_new
    by_cases hEqOld : ℓ_l = ℓ_old
    · subst hEqOld
      have hlm_l : Ω_l.containsLoanMut ℓ_l := by
        apply Classical.byContradiction; intro hno
        exact IsZeroOf.not_of_lookup_pos (valStepAdditive_countLoanMut ℓ_l).toHoleAdditive
          hloan_l_raw huniq_l (by simp [Val.countLoanMut])
          (isZeroOf_countLoanMut_iff.mpr hno)
      rcases hvalid_old with ⟨_, hamo, hn_ls, hn_bs⟩ | ⟨_, hn_lm, _⟩
      · have huniq_bor : h_borrow.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
        have huniq_loan₁ : h_loan.UniqueAbsIn Ω₁_l := huniq_l.of_update hupd₁_l
        have hadd_bm := valStepAdditive_countBorrowMut ℓ_l
        obtain ⟨hu_cnt, hz₁_bm⟩ := AtMostOneOf.zero_of_update_pos hadd_bm
          (atMostOneBorrowMut_iff.mp hamo) hbor_l_raw hupd₁_l huniq_bor
          (by simp [Val.countBorrowMut]) rfl
        have hv_bm : v_b.countBorrowMut ℓ_l = 0 := by
          simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte] at hu_cnt
          omega
        have hz'_bm : IsZeroOf (Val.countBorrowMut ℓ_l) Ω'_l :=
          (IsZeroOf.iff_of_update_eq hadd_bm.toHoleAdditive hloan_1l hupd₂_l huniq_loan₁
            (by simp [Val.countBorrowMut, hv_bm])).mpr hz₁_bm
        have hn_bm' : ¬ Ω'_l.containsBorrowMut ℓ_l := isZeroOf_countBorrowMut_iff.mp hz'_bm
        have hadd_ls := valHoleAdditive_countLoanShr ℓ_l
        have hv_ls : v_b.countLoanShr ℓ_l = 0 :=
          Val.countLoanShr_of_canEndMutBor hvalid_l ℓ_l
        have hz₁_ls : IsZeroOf (Val.countLoanShr ℓ_l) Ω₁_l :=
          (IsZeroOf.iff_of_update_eq hadd_ls hbor_l_raw hupd₁_l huniq_bor
            (by simp [Val.countLoanShr, hv_ls])).mpr (isZeroOf_countLoanShr_iff.mpr hn_ls)
        have hz'_ls : IsZeroOf (Val.countLoanShr ℓ_l) Ω'_l :=
          (IsZeroOf.iff_of_update_eq hadd_ls hloan_1l hupd₂_l huniq_loan₁
            (by simp [Val.countLoanShr, hv_ls])).mpr hz₁_ls
        have hn_ls' : ¬ Ω'_l.containsLoanShr ℓ_l := isZeroOf_countLoanShr_iff.mp hz'_ls
        have hadd_bs := valHoleAdditive_countBorrowShrRes ℓ_l
        have hv_bs_bool : v_b.containsBorrowShrRes ℓ_l = Bool.false := by
          have hcon := Val.containsBorrowShrRes_false_of_lookup_not hbor_l_raw hn_bs
          exact hcon
        have hv_bs : v_b.countBorrowShrRes ℓ_l = 0 := by
          cases hc : v_b.countBorrowShrRes ℓ_l with
          | zero => rfl
          | succ n =>
            have hpos : 1 ≤ v_b.countBorrowShrRes ℓ_l := by rw [hc]; omega
            have := Val.containsBorrowShrRes_iff_countBorrowShrRes_pos.mpr hpos
            rw [hv_bs_bool] at this; cases this
        have hz₁_bs : IsZeroOf (Val.countBorrowShrRes ℓ_l) Ω₁_l :=
          (IsZeroOf.iff_of_update_eq hadd_bs hbor_l_raw hupd₁_l huniq_bor
            (by simp [Val.countBorrowShrRes, hv_bs])).mpr (isZeroOf_countBorrowShrRes_iff.mpr hn_bs)
        have hz'_bs : IsZeroOf (Val.countBorrowShrRes ℓ_l) Ω'_l :=
          (IsZeroOf.iff_of_update_eq hadd_bs hloan_1l hupd₂_l huniq_loan₁
            (by simp [Val.countBorrowShrRes, hv_bs])).mpr hz₁_bs
        have hn_bs' : ¬ Ω'_l.containsBorrowShrRes ℓ_l := isZeroOf_countBorrowShrRes_iff.mp hz'_bs
        by_cases hlm' : Ω'_l.containsLoanMut ℓ_l
        · have hamo' : Ω'_l.AtMostOneBorrowMut ℓ_l :=
            atMostOneBorrowMut_iff.mpr (AtMostOneOf.of_zero hz'_bm)
          have hvalid' : Ω'_l.ValidSubstLoan ℓ_l := Or.inl ⟨hlm', hamo', hn_ls', hn_bs'⟩
          exact ⟨Ω'_l, hstep_l, StateRelM.substLoan hfresh_new' hvalid'⟩
        · have hf_old : Ω'_l.FreshLoan ℓ_l :=
            State.freshLoan_of_not_parts hlm' hn_bm' hn_ls' hn_bs'
          rw [State.substLoan_eq_self_of_freshLoan hf_old]
          exact ⟨Ω'_l, hstep_l, StateRelM.refl Ω'_l⟩
      · exact False.elim (hn_lm hlm_l)
    · have hneq_sym : (ℓ_old == ℓ_l) = Bool.false := beq_false_of_ne (Ne.symm hEqOld)
      have hu_dst : (Val.loanMut ℓ_l τ_l).containsLoan ℓ_old = Bool.false := by
        simp [Val.containsLoan, Ne.symm hEqOld]
      have hw_src : (Val.bot (.refMut 0 v_b.ty)).containsLoan ℓ_old = Bool.false := rfl
      have huniq_bor : h_borrow.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
      obtain ⟨Ω_mid, hupd_loan, _⟩ := State.update_lookup_self hloan_l_raw v_b
      obtain ⟨Ω₁₂, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_loan_bor.symm hupd₁_l hupd_loan
      rw [hupd₂_l] at hc₁; cases hc₁
      have hvalid_old' : Ω'_l.ValidSubstLoan ℓ_old :=
        hvalid_old.of_relocate_disjoint hdisj_loan_bor hbor_l_raw hloan_l_raw hupd_loan hc₂
          huniq_bor huniq_l hw_src hu_dst
          (by simp [Val.countLoanMut])
          (by simp [Val.countBorrowMut, hneq_sym])
          (by simp [Val.countLoanShr])
          (by simp [Val.countBorrowShrRes])
      exact ⟨Ω'_l, hstep_l, StateRelM.substLoan hfresh_new' hvalid_old'⟩

theorem endMutBorrow_comm_freshMutLoan
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r Ω'_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRelM⟩
  · have hty_v : EqUpToRegions v_r.ty τ := eqUpToRegions_stateValTy_iff.mp hty
    have hnotShr := hm.1
    have hnotAbs := hm.2.1
    have hfreshL := hm.2.2.1
    obtain ⟨v_m, Ω₁, hlook_m, hupd_m, hfreshU, hsize_m, hty_m, hΩ_r_eq⟩ := hm.2.2.2
    have hlook_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
        some (.borrowMut ℓ_m v_m) := State.set_self Ω₁ (.unnamed u) _
    by_cases heq_u : h_borrow = .id (.unnamed u)
    · subst heq_u
      rw [hΩ_r_eq, hlook_u] at hbor
      injection hbor with hbor_eq
      injection hbor_eq with hℓ_eq hv_eq
      subst hℓ_eq hv_eq
      have hroot_loan : h_loan.root ≠ .id (.unnamed u) := by
        intro hr
        obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
        rw [hr, Hole.ofRoot] at h_eq
        have hl := hloan
        rw [hΩ_r_eq, h_eq, State.lookup_append hlook_u] at hl
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Val.lookup] at hl
        · rw [Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hc := hfreshL.containsLoan_false_of_lookup (h := h_m.append vh')
            (by rw [State.lookup_append hlook_m vh']; exact hl)
          simp [Val.containsLoan] at hc
      have hloan_1 : Ω₁.lookup h_loan = some (.loanMut ℓ_m τ) := by
        have hl := hloan
        rw [hΩ_r_eq] at hl
        rwa [State.lookup_set_ne_root Ω₁ (.borrowMut ℓ_m v_m) hroot_loan] at hl
      have hloan_eq_m : h_loan = h_m := by
        rcases Hole.trichotomy_of_lookup_isAtomic (State.lookup_of_update hupd_m) (Val.isAtomic_loanMut ℓ_m) hloan_1 with
          ⟨vh, heq⟩ | hd
        · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp [Hole.append] at heq; exact heq.symm
          · have hm_look := State.lookup_of_update hupd_m
            rw [heq, State.lookup_append hloan_1, Val.lookup_prepend] at hm_look
            cases δ <;> simp [Val.lookup] at hm_look
        · have hl : Ω_l.lookup h_loan = some (.loanMut ℓ_m τ) := by
            rwa [State.lookup_of_update_disjoint hd hupd_m] at hloan_1
          have hc := hfreshL.containsLoan_false_of_lookup hl
          simp [Val.containsLoan] at hc
      have hupd₁' : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).update (.id (.unnamed u)) (.bot (.refMut 0 v_m.ty)) =
          some (Ω₁.set (.unnamed u) (.bot (.refMut 0 v_m.ty))) := by simp [State.update, State.set_set_self]
      rw [hΩ_r_eq, hupd₁'] at hupd₁; injection hupd₁ with h1; subst h1
      rw [hloan_eq_m] at hroot_loan hupd₂
      rw [State.update_set_ne_root Ω₁ (.bot (.refMut 0 v_m.ty)) v_m hroot_loan] at hupd₂
      have hupd_m_self : Ω₁.update h_m v_m = some Ω_l := by
        rw [State.update_idem hupd_m]
        exact State.update_self_of_lookup_uniqueAbsIn (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hlook_m
      rw [hupd_m_self] at hupd₂
      injection hupd₂ with h2; subst h2
      have hfreshU_l : Ω_l (.unnamed u) = Option.none := by
        rw [← State.update_apply_ne_root hupd_m hroot_loan]; exact hfreshU
      exact ⟨Ω_l, Or.inl rfl, StateRelM.anonValue hfreshU_l rfl⟩
    · have hne_loan_u : h_loan ≠ .id (.unnamed u) := by
        rintro rfl; rw [hΩ_r_eq] at hloan; simp [State.lookup] at hloan
      have hne_bor_u : h_borrow ≠ .id (.unnamed u) := heq_u
      have hlm_bor : ∀ vh, (Val.borrowMut ℓ v_r).lookup vh = some (.loanMut ℓ_m τ_m) →
          vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
        intro vh hl
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · cases hl
        · rw [Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hc := Val.canEndMutBor_of_lookup hvalid hl
          simp [Val.canEndMutBor] at hc
      have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
        rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with
          ⟨vh, rfl⟩ | hdisj
        · exfalso
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
          · have hln := hloan
            rw [State.lookup_append hbor, Val.lookup_prepend] at hln
            cases δ <;> try (simp [Val.lookup] at hln)
            have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
            have hc := Val.canEndMutBor_of_lookup hvalid hv_look
            simp [Val.canEndMutBor] at hc
        · exact hdisj
      have hroot_bor : h_borrow.root ≠ .id (.unnamed u) := by
        intro hr
        obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_borrow
        rw [hr, Hole.ofRoot] at h_eq
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · exact hne_bor_u h_eq
        · have hl := hbor
          rw [hΩ_r_eq, h_eq, State.lookup_append hlook_u, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          rw [h_eq, Hole.append_prepend, Hole.insideBorrowedValue_step_borrowMut_append] at hnotInBor
          cases hnotInBor
      obtain ⟨Ω₁_l, hbor_l, hupd₁_l, hm₁⟩ := hm.step_pullback hbor hupd₁ hne_bor_u hlm_bor rfl rfl (.refl _)
      have hc := hm.2.2.1.containsLoan_false_of_lookup hbor_l
      have hne_m : ℓ ≠ ℓ_m := by
        intro heq; rw [heq] at hc
        have hcl : (Val.borrowMut ℓ_m v_r).containsLoan ℓ_m = Bool.true := by simp [Val.containsLoan]
        rw [hc] at hcl; cases hcl
      have hvr_no_m : v_r.containsLoan ℓ_m = Bool.false := by
        have hcl : (Val.borrowMut ℓ v_r).containsLoan ℓ_m = ((ℓ_m == ℓ) || v_r.containsLoan ℓ_m) := rfl
        rw [hc] at hcl
        cases h : v_r.containsLoan ℓ_m
        · rfl
        · rw [h, Bool.or_true] at hcl; cases hcl
      have hlm_loan : ∀ vh, (Val.loanMut ℓ τ).lookup vh = some (.loanMut ℓ_m τ_m) →
          vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
        intro vh hl
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hl
        cases hEq; exact False.elim (hne_m rfl)
      have hloan_l := hm.lookup_pullback hloan hne_loan_u hlm_loan
      have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁, hloan]
      have hsize_w : v_r.sizeof = (Val.loanMut ℓ τ).sizeof := hsize
      obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ := hm₁.step_pullback hloan_1r hupd₂ hne_loan_u hlm_loan hsize_w hvr_no_m hty_v
      have hbor_notInBor_l : (h_borrow.unwrapIdBorrowMut (.unnamed u) h_m).insideBorrowedValue = Bool.false := by
        rw [Hole.unwrapIdBorrowMut_eq_self hroot_bor, hnotInBor]
      have hbor_notInAbs_l : (h_borrow.unwrapIdBorrowMut (.unnamed u) h_m).insideAbs = Bool.false := by
        rw [Hole.insideAbs_unwrapIdBorrowMut hm.2.1, hnotInAbs]
      have hloan_notAbs_eq : (h_loan.unwrapIdBorrowMut (.unnamed u) h_m).insideAbs = h_loan.insideAbs := by
        rw [Hole.insideAbs_unwrapIdBorrowMut hm.2.1]
      have hplain_abs_l : (h_loan.unwrapIdBorrowMut (.unnamed u) h_m).insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := by
        rw [hloan_notAbs_eq]; exact hplain_abs
      have huniq_l : (h_loan.unwrapIdBorrowMut (.unnamed u) h_m).UniqueAbsIn Ω_l :=
        hm.uniqueAbsIn huniq
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l,
          h_loan.unwrapIdBorrowMut (.unnamed u) h_m,
          h_borrow.unwrapIdBorrowMut (.unnamed u) h_m,
          ℓ, τ, v_r,
          hloan_l, hbor_l, hbor_notInBor_l, hbor_notInAbs_l, hvalid,
          hupd₁_l, hupd₂_l, hsize, hplain_abs_l, huniq_l, eqUpToRegions_stateValTy_iff.mpr hty_v⟩,
        hm'.toStateRelM⟩

theorem endMutBorrow_comm_freshSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_s : Hole} {v_s : Val} {ℓ_s : Loan}
    (hlook : Ω_l.lookup h_s = some v_s)
    (hfreshLoan : Ω_l.FreshLoan ℓ_s)
    (hupd : Ω_l.update h_s (.loanShr ℓ_s v_s) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v_s ≠ .loanShr ℓ₀ w)
    (huniq : h_s.UniqueAbsIn Ω_l)
    (hnotStepShr : ∀ h', h_s ≠ .step h' .loanShr)
    (hcan : v_s.canTakeImmBor = Bool.true)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan⟩
  · have hlook_s_r : Ω_r.lookup h_s = some (.loanShr ℓ_s v_s) := State.lookup_of_update hupd
    have hdisj_bor : h_s.Disjoint h_borrow := by
      refine ⟨?_, ?_⟩
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_s_r] at hbor; cases hbor
        · have hl := hbor
          rw [heq, State.lookup_append hlook_s_r, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hins := Hole.insideBorrowedValue_step_loanShr_append h_s vh'
          rw [← Hole.append_prepend, ← heq, hnotInBor] at hins
          cases hins
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_s_r] at hbor; cases hbor
        · have hl := hlook_s_r
          rw [heq, State.lookup_append hbor, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hv_look : v_r.lookup vh' = some (.loanShr ℓ_s v_s) := by simpa [Val.lookup] using hl
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
        · have hln := hloan
          rw [State.lookup_append hbor, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_bor hupd, hbor]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd hupd₁_l
    rw [hupd₁] at hc₁; injection hc₁ with heq₁; subst heq₁
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁, hloan]
    have hlook_1s_r : Ω₁_r.lookup h_s = some (.loanShr ℓ_s v_s) := State.lookup_of_update hc₂
    have hatom : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
    rcases Hole.trichotomy_of_lookup_isAtomic hloan_1r hatom hlook_1s_r with ⟨vh, heq_loan⟩ | hdisj_loan_s
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at heq_loan; subst heq_loan
        rw [hlook_1s_r] at hloan_1r; cases hloan_1r
      · rw [heq_loan, State.lookup_append hlook_1s_r, Val.lookup_prepend] at hloan_1r
        cases δ <;> simp [Val.lookup] at hloan_1r
        have hc := Val.canTakeImmBor_of_lookup hcan hloan_1r
        simp [Val.canTakeImmBor] at hc
    · have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj_loan_s.symm hc₂, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_loan_s.symm hc₂ hupd₂_l
      rw [hupd₂] at hd₁; injection hd₁ with heq₂; subst heq₂
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_1l]
      have hplain_abs_l : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := hplain_abs
      have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd huniq_loan
      have hlook_s_1l : Ω₁_l.lookup h_s = some v_s := by
        rw [State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook]
      have hlook'_s : Ω'_l.lookup h_s = some v_s := by
        rw [State.lookup_of_update_disjoint hdisj_loan_s hupd₂_l, hlook_s_1l]
      have hlook_step_bor : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by
        simp [State.lookup, hbor_l]
      have hvr_noLoan : v_r.containsLoan ℓ_s = Bool.false :=
        hfreshLoan.containsLoan_false_of_lookup hlook_step_bor
      have hfreshLoan_1 : Ω₁_l.FreshLoan ℓ_s := State.FreshLoan.of_update hfreshLoan hupd₁_l (by simp [Val.containsLoan])
      have hfreshLoan' : Ω'_l.FreshLoan ℓ_s := State.FreshLoan.of_update hfreshLoan_1 hupd₂_l hvr_noLoan
      have huniq'_s : h_s.UniqueAbsIn Ω'_l := (huniq.of_update hupd₁_l).of_update hupd₂_l
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs_l, huniq_loan_l,
          eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
        StateRelM.freshSharedLoan hlook'_s hfreshLoan' hd₂ hnotLoanShr huniq'_s hnotStepShr hcan⟩

theorem endMutBorrow_comm_reborrowMutBorrow
    {Ω_l Ω₁ Ω'_r : State} {h_m : Hole} {ℓ₀ ℓ₁ : Loan} {v_m : Val} {τ_m : Ty} {u : Unnamed}
    (hlook : Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v_m.sizeof = τ_m.sizeof)
    (huniq : h_m.UniqueAbsIn Ω_l)
    (hty_m : EqUpToRegions (stateValTy Ω_l v_m) τ_m)
    (hstep : IsZeroOrOneEndMutBorrow (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ_m))) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let w_u : Val := .borrowMut ℓ₀ (.loanMut ℓ₁ τ_m)
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty_m⟩
  · have hlook_wu : (Ω₁.set (.unnamed u) w_u).lookup (.id (.unnamed u)) = some w_u :=
      State.set_self Ω₁ (.unnamed u) w_u
    have hne_bor : h_borrow.root ≠ .id (.unnamed u) := by
      intro hr
      obtain ⟨vh, heq⟩ := Hole.exists_root_append h_borrow
      rw [hr, Hole.ofRoot] at heq
      have hl := hbor
      rw [heq, State.lookup_append hlook_wu] at hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup, w_u] at hl
        obtain ⟨rfl, rfl⟩ := hl
        cases hvalid
      · rw [Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup, w_u] at hl
        have hins := Hole.insideBorrowedValue_step_borrowMut_append (.id (.unnamed u)) vh'
        rw [← Hole.append_prepend, ← heq, hnotInBor] at hins
        cases hins
    have hbor_1 : Ω₁.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rwa [State.lookup_set_ne_root Ω₁ w_u hne_bor] at hbor
    rw [State.update_set_ne_root Ω₁ w_u (.bot (.refMut 0 v_r.ty)) hne_bor] at hupd₁
    rcases Option.map_eq_some_iff.mp hupd₁ with ⟨Ω₁_1, hupd₁_1, rfl⟩
    by_cases hroot_loan : h_loan.root = .id (.unnamed u)
    · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
      rw [hroot_loan, Hole.ofRoot] at h_eq
      have hl := hloan
      rw [h_eq, State.lookup_append hlook_wu] at hl
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Val.lookup] at hl
      · rw [Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup] at hl
        dsimp [w_u] at hl
        rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', vh'', rfl⟩
        · simp [Val.lookup] at hl
          obtain ⟨rfl, rfl⟩ := hl
          change h_loan = (Hole.id (.unnamed u)).step .borrowMut at h_eq
          have ⟨heq_m, heq_v⟩ := borrowMut_eq_of_lookup_update_freshLoan hlook hfreshLoan hupd hbor_1 hnotInBor
          have h_borrow_eq : h_borrow = h_m := heq_m
          have hv_r_eq : v_r = v_m := heq_v
          subst h_borrow_eq hv_r_eq
          have hupd_m_bot : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_1 :=
            (State.update_idem hupd (.bot (.refMut 0 v_r.ty))).symm.trans hupd₁_1
          have hnotInBor_l : h_borrow.insideBorrowedValue = Bool.false := hnotInBor
          have hnotInAbs_l : h_borrow.insideAbs = Bool.false := hnotInAbs
          have hnoOuter : (Val.borrowMut ℓ₀ v_r).hasOuterLoan = Bool.false := rfl
          have hfresh_1 : Ω₁_1 (.unnamed u) = none := by
            rw [State.update_apply_ne_root hupd₁_1 (by intro hr; rw [hr] at hne_bor; cases hne_bor rfl)]
            exact hfreshAnon
          have hrel_move := StateRelM.moveValue hlook hnoOuter hnotInBor_l hnotInAbs_l hupd_m_bot hfresh_1
            rfl rfl (eqUpToRegions_stateValTy_iff.mpr (.refl _))
          have hupd_loan_step : (Ω₁_1.set (.unnamed u) w_u).update ((Hole.id (.unnamed u)).step .borrowMut) v_r =
              some (Ω₁_1.set (.unnamed u) (.borrowMut ℓ₀ v_r)) := by
            simp [State.update, State.lookup, w_u, State.set_set_self]
          rw [h_eq, hupd_loan_step] at hupd₂
          injection hupd₂ with hΩ'_eq
          exact ⟨Ω_l, Or.inl rfl, by rw [← hΩ'_eq]; exact hrel_move⟩
        · rw [Val.lookup_prepend] at hl
          cases δ' <;> simp [Val.lookup] at hl
    · have hloan_1 : Ω₁.lookup h_loan = some (.loanMut ℓ τ) := by
        rwa [State.lookup_set_ne_root Ω₁ w_u hroot_loan] at hloan
      rw [State.update_set_ne_root Ω₁_1 w_u v_r hroot_loan] at hupd₂
      rcases Option.map_eq_some_iff.mp hupd₂ with ⟨Ω'_1, hupd₂_1, rfl⟩
      have hfreshAnon' : Ω'_1 (.unnamed u) = Option.none := by
        rw [State.update_apply_ne_root hupd₂_1 hroot_loan,
            State.update_apply_ne_root hupd₁_1 hne_bor, hfreshAnon]
      have hlook_m₁ : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd
      have huniq_loan_1 : h_loan.UniqueAbsIn Ω₁ := (Hole.uniqueAbsIn_set h_loan Ω₁ (.unnamed u) w_u).mp huniq_loan
      have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd huniq_loan_1
      have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
        rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with
          ⟨vh, rfl⟩ | hdisj
        · exfalso
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
          · have hln := hloan
            rw [State.lookup_append hbor, Val.lookup_prepend] at hln
            cases δ <;> try (simp [Val.lookup] at hln)
            have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
            have hc := Val.canEndMutBor_of_lookup hvalid hv_look
            simp [Val.canEndMutBor] at hc
        · exact hdisj
      have hunary : ∀ δ, δ ≠ ValStep.borrowMut → (Val.borrowMut ℓ₁ v_m : Val).lookup (ValHole.step .here δ) = none := by
        rintro (_ | _ | _ | _ | _ | _) h <;> first | contradiction | rfl
      rcases Hole.trichotomy_of_lookup_unary hlook_m₁ hunary hbor_1 with ⟨vh, heq_m⟩ | ⟨vh, heq_b⟩ | hdisj_m_bor
      · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp only [Hole.append_here] at heq_m; subst heq_m
          have heq_val : some (Val.borrowMut ℓ v_r) = some (Val.borrowMut ℓ₁ v_m) := hbor_1.symm.trans hlook_m₁
          injection heq_val with heq_val'
          injection heq_val' with heq_ℓ _
          have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
            rwa [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd] at hloan_1
          have hc := hfreshLoan.containsLoan_false_of_lookup hloan_l
          rw [heq_ℓ] at hc
          simp [Val.containsLoan] at hc
        · cases hbor_l_opt : Ω_l.lookup h_borrow with
          | none =>
            rw [heq_m, State.lookup_append_none hbor_l_opt] at hlook
            cases hlook
          | some w_l =>
            have hupd_app : Ω_l.update (h_borrow.append (Hole.ValHole.prepend δ vh')) (.borrowMut ℓ₁ v_m) = some Ω₁ := by
              rwa [← heq_m]
            obtain ⟨w_1, hw_upd, hupd_bor_r⟩ := State.update_append_inv hbor_l_opt (Hole.ValHole.prepend δ vh') hupd_app
            have hw_1_eq : w_1 = .borrowMut ℓ v_r :=
              Option.some.inj ((State.lookup_of_update hupd_bor_r).symm.trans hbor_1)
            subst hw_1_eq
            rw [Val.update_prepend] at hw_upd
            cases δ <;> cases w_l <;> simp at hw_upd
            rename_i ℓ_b v_l
            obtain ⟨hv_upd, heq_ℓb⟩ := hw_upd
            cases heq_ℓb.symm
            have hv_look : v_l.lookup vh' = some (.borrowMut ℓ₀ v_m) := by
              have hl := hlook; rw [heq_m] at hl; rwa [State.lookup_append hbor_l_opt, Val.lookup_prepend] at hl
            have hvm_can : v_m.canEndMutBor = Bool.true := by
              have hc := Val.canEndMutBor_of_lookup hvalid (Val.lookup_of_update hv_upd)
              simpa [Val.canEndMutBor] using hc
            have hvalid_l := Val.canEndMutBor_of_lookup_update hv_look (by simp [Val.canEndMutBor, hvm_can]) hv_upd hvalid
            have hsize_l : v_l.sizeof = τ.sizeof := by
              have heq := Val.update_sizeof_eq hv_look hv_upd rfl; omega
            have hv_ty_eq : v_r.ty = v_l.ty := Val.update_ty_eq hv_look hv_upd rfl
            have hplain_abs_l : h_loan.insideAbs = Bool.true → v_l.hasPlainTy τ = Bool.true := by
              intro habs
              have hplain_b := Val.isPlainVal_of_lookup (Val.isPlainVal_of_hasPlainTy (hplain_abs habs)) (Val.lookup_of_update hv_upd)
              simp [Val.isPlainVal] at hplain_b
            have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
              rwa [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd_bor_r] at hloan_1
            obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt (.bot (.refMut 0 v_l.ty))
            have hΩ₁_eq : Ω₁_1 = Ω₁_l := by
              rw [hv_ty_eq] at hupd₁_1
              have h1 : Ω₁.update h_borrow (.bot (.refMut 0 v_l.ty)) = Ω_l.update h_borrow (.bot (.refMut 0 v_l.ty)) :=
                State.update_idem hupd_bor_r (.bot (.refMut 0 v_l.ty))
              rw [hupd₁_1, hupd₁_l] at h1; exact Option.some.inj h1
            have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
              rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
            obtain ⟨Ω'_l, hupd₂_l, hlook_loan'_l⟩ := State.update_lookup_self hloan_1l v_l
            have hlook_final_m : Ω'_l.lookup (h_loan.append vh') = some (.borrowMut ℓ₀ v_m) := by
              rw [State.lookup_append hlook_loan'_l]; exact hv_look
            have hupd_final_m : Ω'_l.update (h_loan.append vh') (.borrowMut ℓ₁ v_m) = some Ω'_1 := by
              have h1 : Ω'_l.update (h_loan.append vh') (.borrowMut ℓ₁ v_m) = Ω'_l.update h_loan v_r :=
                State.update_append hlook_loan'_l vh' hv_upd
              rw [h1, State.update_idem hupd₂_l v_r, ← hΩ₁_eq]; exact hupd₂_1
            have hf₁ : Ω₁_l.FreshLoan ℓ₁ := State.FreshLoan.of_update hfreshLoan hupd₁_l rfl
            have hlook_step : Ω_l.lookup (.step h_borrow .borrowMut) = some v_l := by simp [State.lookup, hbor_l_opt]
            have hvl_no_1 : v_l.containsLoan ℓ₁ = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook_step
            have hfresh'₁ : Ω'_l.FreshLoan ℓ₁ := State.FreshLoan.of_update hf₁ hupd₂_l hvl_no_1
            have huniq'_m : (h_loan.append vh').UniqueAbsIn Ω'_l := by
              have habs_eq : (h_loan.append vh').absId? = h_loan.absId? := by
                simp only [Hole.absId?_eq_root_absId?, Hole.root_append]
              unfold Hole.UniqueAbsIn; rw [habs_eq]
              exact (huniq_loan_l.of_update hupd₁_l).of_update hupd₂_l
            have hty_vl : EqUpToRegions (stateValTy Ω_l v_l) τ := by
              have ht := eqUpToRegions_stateValTy_iff.mp hty
              rw [hv_ty_eq] at ht
              exact eqUpToRegions_stateValTy_iff.mpr ht
            exact ⟨Ω'_l,
              Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_l,
                hloan_l, hbor_l_opt, hnotInBor, hnotInAbs, hvalid_l, hupd₁_l, hupd₂_l, hsize_l, hplain_abs_l, huniq_loan_l, hty_vl⟩,
              StateRelM.reborrowMutBorrow hlook_final_m hfresh'₁ hupd_final_m hfreshAnon' hsize huniq'_m
                (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty_m))⟩
      · have hins := Hole.insideBorrowedValue_step_borrowMut_append h_m vh
        rw [← heq_b, hnotInBor] at hins
        cases hins
      · have hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁ :=
          ⟨huniq, hfreshLoan, v_m, hlook, hupd, hsize, eqUpToRegions_stateValTy_iff.mp hty_m⟩
        have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
          rwa [State.lookup_of_update_disjoint hdisj_m_bor hupd] at hbor_1
        obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
        obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_m_bor hupd hupd₁_l
        rw [hupd₁_1] at hc₁; injection hc₁ with e1; subst e1
        have hlook_m₁_l : Ω₁_l.lookup h_m = some (.borrowMut ℓ₀ v_m) := by
          rw [State.lookup_of_update_disjoint hdisj_m_bor.symm hupd₁_l, hlook]
        have hm₁ : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω₁_l Ω₁_1 :=
          ⟨huniq.of_update hupd₁_l, State.FreshLoan.of_update hfreshLoan hupd₁_l rfl,
           v_m, hlook_m₁_l, hc₂, hsize, eqUpToRegions_stateValTy_iff.mp hty_m⟩
        have hloan_1_1 : Ω₁_1.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_1, hloan_1]
        have hp_loan : ¬ h_loan.IsPrefixOf h_m := by
          intro hp
          obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
          rw [heq, State.lookup_append hloan_1 vh] at hlook_m₁
          obtain ⟨_, hc⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_m₁
          cases hc
        have hlook_step : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by simp [State.lookup, hbor_l]
        have hvr_no_1 : v_r.containsLoan ℓ₁ = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook_step
        obtain ⟨Ω'_l, hloan_1l, hupd₂_l, hm'⟩ :=
          hm₁.step_pullback hloan_1_1 hupd₂_1 hp_loan hsize_r hvr_no_1 (eqUpToRegions_stateValTy_iff.mp hty)
        obtain ⟨huniq'_m, hfresh'₁, v'_m, hlook'_m, hupd'_m, hsize'_m, hty'_m⟩ := hm'
        have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [← State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_1l]
        exact ⟨Ω'_l,
          Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
            hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs, huniq_loan_l,
            eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
          StateRelM.reborrowMutBorrow hlook'_m hfresh'₁ hupd'_m hfreshAnon' hsize'_m huniq'_m
            (eqUpToRegions_stateValTy_iff.mpr hty'_m)⟩

private theorem IsEndMutBorrowStep.toZeroOrOne {ℓ : Loan} {Ω Ω' : State}
    (h : IsEndMutBorrowStep ℓ Ω Ω') : IsZeroOrOneEndMutBorrow Ω Ω' := by
  obtain ⟨h_loan, h_borrow, τ, v, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq, hty⟩ := h
  exact Or.inr ⟨Ω₁, h_loan, h_borrow, ℓ, τ, v, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq, hty⟩

private theorem endMutBorrow_comm_borrowShrStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_b : Ty}
    (hlook_b : Ω_l.lookup h_b = some (.borrowShr ℓ₀ τ_b))
    (hupd_b : Ω_l.update h_b (.borrowShr ℓ₁ τ_b) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hstep : IsEndMutBorrowStep ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsEndMutBorrowStep ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowShr ℓ₀ τ_b) ∧
        Ω'_l.update h'_b (.borrowShr ℓ₁ τ_b) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_loan, h_borrow, τ, v_r, Ω₁_r, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan, hty⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowShr ℓ₁ τ_b) := State.lookup_of_update hupd_b
  have hatom_b : (Val.borrowShr ℓ₁ τ_b).IsAtomic := Val.isAtomic_borrowShr ℓ₁
  have hatom_loan : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
  have hdisj_b_loan : h_b.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r hatom_b hloan with ⟨vh, heq⟩ | hdisj
    · rw [heq, State.lookup_append hloan] at hlook_b_r
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic hatom_loan hlook_b_r; cases heq'
    · exact hdisj
  have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan hatom_loan hbor with ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · have hln := hloan
        rw [State.lookup_append hbor, Val.lookup_prepend] at hln
        cases δ <;> try (simp [Val.lookup] at hln)
        have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r hatom_b hbor with ⟨vh, heq_bor⟩ | hdisj_b_bor
  · rw [heq_bor] at hlook_b hupd_b
    cases hbor_l_opt : Ω_l.lookup h_borrow with
    | none => rw [State.lookup_append_none hbor_l_opt] at hlook_b; cases hlook_b
    | some w_l =>
      obtain ⟨w_r, hw_upd, hupd_bor_r⟩ := State.update_append_inv hbor_l_opt vh hupd_b
      have hw_r_eq : w_r = .borrowMut ℓ v_r :=
        Option.some.inj ((State.lookup_of_update hupd_bor_r).symm.trans hbor)
      subst hw_r_eq
      have hw_look : w_l.lookup vh = some (.borrowShr ℓ₀ τ_b) := by
        have hl := hlook_b
        rwa [State.lookup_append hbor_l_opt] at hl
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.borrowMut_of_update_ne_borrowMut hw_look hw_upd (by rintro ⟨⟩)
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look rfl hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd rfl
        omega
      have hv_ty_eq : v_r.ty = v_l.ty := Val.update_ty_eq hv_look hv_upd rfl
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        have hdisj_bor_loan : h_borrow.Disjoint h_loan := hdisj_loan_bor.symm
        rwa [State.lookup_of_update_disjoint hdisj_bor_loan hupd_bor_r] at hloan
      obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt (.bot (.refMut 0 v_l.ty))
      have hΩ₁_eq : Ω₁_r = Ω₁_l := by
        rw [hv_ty_eq] at hupd₁
        have h1 : Ω_r.update h_borrow (.bot (.refMut 0 v_l.ty)) = Ω_l.update h_borrow (.bot (.refMut 0 v_l.ty)) :=
          State.update_idem hupd_bor_r (.bot (.refMut 0 v_l.ty))
        rw [hupd₁, hupd₁_l] at h1
        injection h1
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
      obtain ⟨Ω'_l, hupd₂_l, hlook_loan'_l⟩ := State.update_lookup_self hloan_1l v_l
      have hlook_final_b : Ω'_l.lookup (h_loan.append vh') = some (.borrowShr ℓ₀ τ_b) := by
        rw [State.lookup_append hlook_loan'_l]; exact hv_look
      have hupd_final_b : Ω'_l.update (h_loan.append vh') (.borrowShr ℓ₁ τ_b) = some Ω'_r := by
        have h1 : Ω'_l.update (h_loan.append vh') (.borrowShr ℓ₁ τ_b) = Ω'_l.update h_loan v_r :=
          State.update_append hlook_loan'_l vh' hv_upd
        rw [h1, State.update_idem hupd₂_l v_r]
        rw [← hΩ₁_eq]
        exact hupd₂
      have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_b huniq_loan
      have huniq'_b : (h_loan.append vh').UniqueAbsIn Ω'_l := by
        have habs_eq : (h_loan.append vh').absId? = h_loan.absId? := by
          simp only [Hole.absId?_eq_root_absId?, Hole.root_append]
        unfold Hole.UniqueAbsIn
        rw [habs_eq]
        exact (huniq_loan_l.of_update hupd₁_l).of_update hupd₂_l
      have hplain_abs_l : h_loan.insideAbs = Bool.true → v_l.hasPlainTy τ = Bool.true := by
        intro habs
        have hplain_b := Val.isPlainVal_of_lookup (Val.isPlainVal_of_hasPlainTy (hplain_abs habs)) (Val.lookup_of_update hv_upd)
        simp [Val.isPlainVal] at hplain_b
      have hty_vl : EqUpToRegions (stateValTy Ω_l v_l) τ := by
        have ht := eqUpToRegions_stateValTy_iff.mp hty
        rw [hv_ty_eq] at ht
        exact eqUpToRegions_stateValTy_iff.mpr ht
      exact ⟨Ω'_l,
        ⟨h_loan, h_borrow, τ, v_l, Ω₁_l, hloan_l, hbor_l_opt, hnotInBor, hnotInAbs, hvalid_l, hupd₁_l, hupd₂_l, hsize_l, hplain_abs_l, huniq_loan_l, hty_vl⟩,
        h_loan.append vh', hlook_final_b, hupd_final_b, huniq'_b⟩
  · have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [← State.lookup_of_update_disjoint hdisj_b_loan hupd_b, hloan]
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_b_bor hupd_b, hbor]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_b_bor hupd_b hupd₁_l
    rw [hupd₁] at hc₁; injection hc₁ with e1; subst e1
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_b_loan hc₂ hupd₂_l
    rw [hupd₂] at hd₁; injection hd₁ with e2; subst e2
    have hlook'_b : Ω'_l.lookup h_b = some (.borrowShr ℓ₀ τ_b) := by
      rw [State.lookup_of_update_disjoint hdisj_b_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_b_bor.symm hupd₁_l, hlook_b]
    have huniq'_b : h_b.UniqueAbsIn Ω'_l := (huniq_b.of_update hupd₁_l).of_update hupd₂_l
    have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_b huniq_loan
    exact ⟨Ω'_l,
      ⟨h_loan, h_borrow, τ, v_r, Ω₁_l, hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_loan_l,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
      h_b, hlook'_b, hd₂, huniq'_b⟩

private theorem endMutBorrow_comm_borrowResStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_b : Ty}
    (hlook_b : Ω_l.lookup h_b = some (.borrowRes ℓ₀ τ_b))
    (hupd_b : Ω_l.update h_b (.borrowRes ℓ₁ τ_b) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hstep : IsEndMutBorrowStep ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsEndMutBorrowStep ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowRes ℓ₀ τ_b) ∧
        Ω'_l.update h'_b (.borrowRes ℓ₁ τ_b) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_loan, h_borrow, τ, v_r, Ω₁_r, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan, hty⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowRes ℓ₁ τ_b) := State.lookup_of_update hupd_b
  have hatom_b : (Val.borrowRes ℓ₁ τ_b).IsAtomic := Val.isAtomic_borrowRes ℓ₁
  have hatom_loan : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
  have hdisj_b_loan : h_b.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r hatom_b hloan with ⟨vh, heq⟩ | hdisj
    · rw [heq, State.lookup_append hloan] at hlook_b_r
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic hatom_loan hlook_b_r; cases heq'
    · exact hdisj
  have hdisj_b_bor : h_b.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r hatom_b hbor with ⟨vh, heq⟩ | hdisj
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · rw [Hole.append] at heq; subst heq; rw [hlook_b_r] at hbor; cases hbor
      · rw [heq, State.lookup_append hbor, Val.lookup_prepend] at hlook_b_r
        cases δ <;> simp [Val.lookup] at hlook_b_r
        have hv_look : v_r.lookup vh' = some (.borrowRes ℓ₁ τ_b) := by simpa [Val.lookup] using hlook_b_r
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan hatom_loan hbor with ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · have hln := hloan
        rw [State.lookup_append hbor, Val.lookup_prepend] at hln
        cases δ <;> try (simp [Val.lookup] at hln)
        have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rw [← State.lookup_of_update_disjoint hdisj_b_loan hupd_b, hloan]
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
    rw [← State.lookup_of_update_disjoint hdisj_b_bor hupd_b, hbor]
  obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
  obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_b_bor hupd_b hupd₁_l
  rw [hupd₁] at hc₁; injection hc₁ with e1; subst e1
  have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
  obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
  obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_b_loan hc₂ hupd₂_l
  rw [hupd₂] at hd₁; injection hd₁ with e2; subst e2
  have hlook'_b : Ω'_l.lookup h_b = some (.borrowRes ℓ₀ τ_b) := by
    rw [State.lookup_of_update_disjoint hdisj_b_loan.symm hupd₂_l,
        State.lookup_of_update_disjoint hdisj_b_bor.symm hupd₁_l, hlook_b]
  have huniq'_b : h_b.UniqueAbsIn Ω'_l := (huniq_b.of_update hupd₁_l).of_update hupd₂_l
  have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_b huniq_loan
  exact ⟨Ω'_l,
    ⟨h_loan, h_borrow, τ, v_r, Ω₁_l, hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_loan_l,
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
    h_b, hlook'_b, hd₂, huniq'_b⟩

private theorem endMutBorrow_comm_rewriteBorrowShr
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hstep : IsEndMutBorrowStep ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsEndMutBorrowStep ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShr ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endMutBorrow_comm_borrowShrStep hlook hupd huniq hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .step hrew' hlook' hupd' huniq'⟩

private theorem endMutBorrow_comm_rewriteBorrowShrRes
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hstep : IsEndMutBorrowStep ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsEndMutBorrowStep ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | stepShr _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endMutBorrow_comm_borrowShrStep hlook hupd huniq hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepShr hrew' hlook' hupd' huniq'⟩
  | stepRes _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      endMutBorrow_comm_borrowResStep hlook hupd huniq hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepRes hrew' hlook' hupd' huniq'⟩

private theorem endMutBorrow_comm_rewriteBorrowShrList
    {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hstep : IsEndMutBorrowStep ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsEndMutBorrowStep ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShrList splits Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | nil _ => exact ⟨Ω'₂, hstep, .nil Ω'₂⟩
  | cons hrew_one _ ih =>
    obtain ⟨Ω'_mid, hstep_mid, hrew_rest'⟩ := ih hstep
    obtain ⟨Ω'₁, hstep₁, hrew_one'⟩ := endMutBorrow_comm_rewriteBorrowShr hrew_one hstep_mid
    exact ⟨Ω'₁, hstep₁, .cons hrew_one' hrew_rest'⟩

private theorem RewriteBorrowShrList.preserves_freshAbsId_priv {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {absId : AbsId}
    (hf : Ω₁.FreshAbsId absId) : Ω₂.FreshAbsId absId := by
  induction hrew with
  | nil _ => exact hf
  | cons hrew_one _ ih => exact ih (RewriteBorrowShr.preserves_freshAbsId hrew_one hf)

private theorem endMutBorrow_preserves_freshSym {ℓ : Loan} {Ω Ω' : State}
    (hs : IsEndMutBorrowStep ℓ Ω Ω') {σ : SymId} (hf : Ω.FreshSym σ) : Ω'.FreshSym σ := by
  obtain ⟨h_loan, h_borrow, τ, v_r, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq, _⟩ := hs
  have hlook_step_bor : Ω.lookup (.step h_borrow .borrowMut) = some v_r := by
    simp [State.lookup, hbor]
  have hvr_no : v_r.containsSym σ = Bool.false :=
    hf.containsSym_false_of_lookup hlook_step_bor
  have hf₁ := State.FreshSym.of_update hf hupd₁ (by simp [Val.containsSym])
  exact State.FreshSym.of_update hf₁ hupd₂ hvr_no

private theorem endMutBorrow_preserves_freshLoan {ℓ ℓ' : Loan} {Ω Ω' : State}
    (hs : IsEndMutBorrowStep ℓ Ω Ω') (hf : Ω.FreshLoan ℓ') : Ω'.FreshLoan ℓ' := by
  obtain ⟨h_loan, h_borrow, τ, v_r, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq, _⟩ := hs
  have hlook_step_bor : Ω.lookup (.step h_borrow .borrowMut) = some v_r := by
    simp [State.lookup, hbor]
  have hvr_no : v_r.containsLoan ℓ' = Bool.false :=
    hf.containsLoan_false_of_lookup hlook_step_bor
  have hf₁ := State.FreshLoan.of_update hf hupd₁ (by simp [Val.containsLoan])
  exact State.FreshLoan.of_update hf₁ hupd₂ hvr_no

private theorem endMutBorrow_preserves_freshAbsId {ℓ : Loan} {Ω Ω' : State}
    (hs : IsEndMutBorrowStep ℓ Ω Ω') {absId : AbsId} (hf : Ω.FreshAbsId absId) : Ω'.FreshAbsId absId := by
  obtain ⟨h_loan, h_borrow, τ, v_r, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq, _⟩ := hs
  exact State.freshAbsId_of_update (State.freshAbsId_of_update hf hupd₁) hupd₂

theorem Hole.uniqueAbsIn_pushAbsList_of_ne_absId {Ω : State} {As : List RegionAbs} {h : Hole}
    (hne : ∀ B ∈ As, h.absId? ≠ some B.absId) :
    h.UniqueAbsIn (Ω.pushAbsList As) ↔ h.UniqueAbsIn Ω := by
  unfold Hole.UniqueAbsIn
  cases ha : h.absId? with
  | none => rfl
  | some a =>
    have hne_a : ∀ B ∈ As, a ≠ B.absId := fun B hB e => hne B hB (ha ▸ congrArg some e)
    exact State.uniqueAbsAt_pushAbsList_of_ne hne_a

theorem endMutBorrow_comm_reborrowSharedBorrow
    {Ω_l Ω₁ Ω₂ Ω_r Ω'_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r)
    (hstep : IsZeroOrOneEndMutBorrow
      (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }
  rcases hstep with rfl | ⟨Ω₁_r, h_l, h_b, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.reborrowSharedBorrow hlook hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  · have hfreshAbs₁ : Ω₁.FreshAbsId absId := State.freshAbsId_of_update hfreshAbs hupd
    have hfreshAbs₂ : Ω₂.FreshAbsId absId := RewriteBorrowShr.preserves_freshAbsId hrew hfreshAbs₁
    have hfreshAbs_r : Ω_r.FreshAbsId absId := RewriteBorrowShrList.preserves_freshAbsId_priv hrewSplits hfreshAbs₂
    have hnoA : ∀ (idx : Nat) (v₀ : Val), A.vals[idx]? = some v₀ → v₀.containsLoanMut ℓ = Bool.false := by
      intro idx v₀ hget
      have hmem : v₀ ∈ A.vals := List.mem_of_getElem? hget
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · simp only [Val.containsLoanMut, SharedReborrowVal.containsLoanMut_fresh hpart ℓ]
    have hne_abs_l : h_l.absId? ≠ some A.absId := lookup_loanMut_pushAbs_ne hloan hfreshAbs_r hnoA
    have hne_abs_b : h_b.absId? ≠ some A.absId := by
      have hnone : h_b.absId? = none := Hole.absId?_eq_none_of_insideAbs_false hnotInAbs
      rw [hnone]
      intro h; cases h
    have hlook_b_r : Ω_r.lookup h_b = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_b, hbor]
    have hlook_l_r : Ω_r.lookup h_l = some (.loanMut ℓ τ) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_l, hloan]
    rw [State.update_pushAbs_of_absId?_ne Ω_r A (.bot (.refMut 0 v_r.ty)) hne_abs_b] at hupd₁
    rcases Option.map_eq_some_iff.mp hupd₁ with ⟨Ω₁_mid, hupd₁_r, rfl⟩
    rw [State.update_pushAbs_of_absId?_ne Ω₁_mid A v_r hne_abs_l] at hupd₂
    rcases Option.map_eq_some_iff.mp hupd₂ with ⟨Ω'_r_mid, hupd₂_r, rfl⟩
    have huniq_l_r : h_l.UniqueAbsIn Ω_r := Hole.uniqueAbsIn_of_pushAbs huniq_loan
    have hstep_r : IsEndMutBorrowStep ℓ Ω_r Ω'_r_mid :=
      ⟨h_l, h_b, τ, v_r, Ω₁_mid, hlook_l_r, hlook_b_r, hnotInBor, hnotInAbs, hvalid, hupd₁_r, hupd₂_r, hsize_r, hplain_abs, huniq_l_r,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩
    obtain ⟨Ω'₂, hstep₂, hrewSplits'⟩ := endMutBorrow_comm_rewriteBorrowShrList hrewSplits hstep_r
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := endMutBorrow_comm_rewriteBorrowShr hrew hstep₂
    rcases hstep₁ with ⟨h_l₁, h_b₁, τ₁, v₁_r, Ω₁_mid₁,
      hloan₁, hbor₁, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_1, hupd₂_1, hsize₁, hplain_abs₁, huniq_loan₁, hty₁⟩
    have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
    have hdisj_bor : h_loan.Disjoint h_b₁ := by
      refine ⟨?_, ?_⟩
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hbor₁; cases hbor₁
        · have hl := hbor₁
          rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hins := Hole.insideBorrowedValue_step_loanShr_append h_loan vh'
          rw [← Hole.append_prepend, ← heq, hnotInBor₁] at hins
          cases hins
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hbor₁; cases hbor₁
        · have hl := hlook_loan_1
          rw [heq, State.lookup_append hbor₁, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hv_look : v₁_r.lookup vh' = some (.loanShr ℓ₀ v_keep) := by simpa [Val.lookup] using hl
          have hc := Val.canEndMutBor_of_lookup hvalid₁ hv_look
          simp [Val.canEndMutBor] at hc
    have hatom : (Val.loanMut ℓ τ₁).IsAtomic := Val.isAtomic_loanMut ℓ
    have hdisj_loan : h_loan.Disjoint h_l₁ := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan₁ hatom hlook_loan_1 with ⟨vh, heq⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hloan₁; cases hloan₁
        · have hl := hloan₁
          rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
          have hno := SharedReborrowVal.containsLoanMut_keep hpart ℓ
          have hcon := Val.containsLoanMut_false_of_lookup hl hno
          simp only [Val.containsLoanMut, beq_self_eq_true] at hcon
          cases hcon
      · exact hdisj.symm
    have hdisj_l₁_b₁ : h_l₁.Disjoint h_b₁ := disjoint_loan_bor_of_endMutBorrow hloan₁ hbor₁ hvalid₁
    have hbor_l : Ω_l.lookup h_b₁ = some (.borrowMut ℓ v₁_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_bor hupd, hbor₁]
    have hloan_l : Ω_l.lookup h_l₁ = some (.loanMut ℓ τ₁) := by
      rw [← State.lookup_of_update_disjoint hdisj_loan hupd, hloan₁]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v₁_r.ty))
    obtain ⟨Ω₁_mid'₁, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd hupd₁_l
    rw [hupd₁_1] at hc₁; injection hc₁ with heq₁; subst heq₁
    have hloan_1l : Ω₁_l.lookup h_l₁ = some (.loanMut ℓ τ₁) := by
      rw [State.lookup_of_update_disjoint hdisj_l₁_b₁.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v₁_r
    obtain ⟨Ω'_target, hc₃, hc₄⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hupd₂_l
    rw [hupd₂_1] at hc₃; injection hc₃ with heq₂; subst heq₂
    have huniq_loan_l : h_l₁.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd huniq_loan₁
    have hty_l : EqUpToRegions (stateValTy Ω_l v₁_r) τ₁ :=
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty₁)
    have hstep_l : IsEndMutBorrowStep ℓ Ω_l Ω'_l :=
      ⟨h_l₁, h_b₁, τ₁, v₁_r, Ω₁_l, hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, hsize₁, hplain_abs₁, huniq_loan_l, hty_l⟩
    have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook]
    have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
      hpart.mono_freshSym (fun _ hf => endMutBorrow_preserves_freshSym hstep_l hf)
    have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
      endMutBorrow_preserves_freshLoan hstep_l hfreshLoan
    have hfreshAbs' : Ω'_l.FreshAbsId absId :=
      endMutBorrow_preserves_freshAbsId hstep_l hfreshAbs
    have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 :=
      fun p hp => endMutBorrow_preserves_freshLoan hstep_l (hfreshSplits p hp)
    have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := (huniq.of_update hupd₁_l).of_update hupd₂_l
    have hlook_step_bor : Ω_l.lookup (.step h_b₁ .borrowMut) = some v₁_r := by
      simp [State.lookup, hbor_l]
    have hvr_no_bm : ∀ ℓ' ∈ v.allLoansShr, v₁_r.containsBorrowMut ℓ' = Bool.false := by
      intro ℓ' hmem
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hno := huniqInner Ω_c hupd_c ℓ' hmem
      have hbor_c : Ω_c.lookup (.step h_b₁ .borrowMut) = some v₁_r := by
        rw [State.lookup_of_update_disjoint (hdisj_bor.step_right .borrowMut) hupd_c, hlook_step_bor]
      exact Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hbor_c hno.2.2
    have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
      intro Ω'_c hupd_c' ℓ' hmem
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      obtain ⟨Ω_c1, hc1, hc2⟩ := State.update_comm_of_disjoint hdisj_bor hupd_c hupd₁_l
      obtain ⟨Ω_c2, hc3, hc4⟩ := State.update_comm_of_disjoint hdisj_loan hc2 hupd₂_l
      rw [hupd_c'] at hc4; injection hc4 with e; subst e
      have hno := huniqInner Ω_c hupd_c ℓ' hmem
      have hno1 := not_contains_of_update_bot hc1 hno
      exact not_contains_of_update_canEndMutBor hc3 hvalid₁ (hvr_no_bm ℓ' hmem) hno1
    have hrel : StateRelM 0 Ω'_l (Ω'_r_mid.pushAbs A) :=
      StateRelM.reborrowSharedBorrow hlook'_loan hpart' hfreshLoan' hfreshAbs' hc₄ hrew' hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
    exact ⟨Ω'_l, Or.inr ⟨Ω₁_l, h_l₁, h_b₁, ℓ, τ₁, v₁_r,
      hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, hsize₁, hplain_abs₁, huniq_loan_l, hty_l⟩, hrel⟩

theorem endMutBorrow_comm_reborrowSharedLoan
    {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar}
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
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hstep : IsZeroOrOneEndMutBorrow
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
  rcases hstep with rfl | ⟨Ω₁_r, h_l, h_b, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  · have hfreshAbs₁ : Ω₁.FreshAbsId absId := State.freshAbsId_of_update hfreshAbs hupd
    have hfreshAbs₂ : Ω₂.FreshAbsId absId := RewriteBorrowShrRes.preserves_freshAbsId hrew hfreshAbs₁
    have hfreshAbs₃ : Ω₃.FreshAbsId absId := RewriteBorrowShrList.preserves_freshAbsId_priv hrewSplits hfreshAbs₂
    have hnoA : ∀ (idx : Nat) (v₀ : Val), A.vals[idx]? = some v₀ → v₀.containsLoanMut ℓ = Bool.false := by
      intro idx v₀ hget
      have hmem : v₀ ∈ A.vals := List.mem_of_getElem? hget
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · simp only [Val.containsLoanMut, SharedReborrowVal.containsLoanMut_keep hpart ℓ]
    have hne_abs_l : h_l.absId? ≠ some A.absId := lookup_loanMut_pushAbs_ne hloan hfreshAbs₃ hnoA
    have hne_abs_b : h_b.absId? ≠ some A.absId := by
      have hnone : h_b.absId? = none := Hole.absId?_eq_none_of_insideAbs_false hnotInAbs
      rw [hnone]
      intro h; cases h
    have hlook_b_3 : Ω₃.lookup h_b = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_b, hbor]
    have hlook_l_3 : Ω₃.lookup h_l = some (.loanMut ℓ τ) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_l, hloan]
    rw [State.update_pushAbs_of_absId?_ne Ω₃ A (.bot (.refMut 0 v_r.ty)) hne_abs_b] at hupd₁
    rcases Option.map_eq_some_iff.mp hupd₁ with ⟨Ω₁_mid, hupd₁_3, rfl⟩
    rw [State.update_pushAbs_of_absId?_ne Ω₁_mid A v_r hne_abs_l] at hupd₂
    rcases Option.map_eq_some_iff.mp hupd₂ with ⟨Ω'₃, hupd₂_3, rfl⟩
    have huniq_l_3 : h_l.UniqueAbsIn Ω₃ := Hole.uniqueAbsIn_of_pushAbs huniq_loan
    have hstep₃ : IsEndMutBorrowStep ℓ Ω₃ Ω'₃ :=
      ⟨h_l, h_b, τ, v_r, Ω₁_mid, hlook_l_3, hlook_b_3, hnotInBor, hnotInAbs, hvalid, hupd₁_3, hupd₂_3, hsize_r, hplain_abs, huniq_l_3,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩
    obtain ⟨Ω'₂, hstep₂, hrewSplits'⟩ := endMutBorrow_comm_rewriteBorrowShrList hrewSplits hstep₃
    have hex₁ : ∃ Ω'₁, IsEndMutBorrowStep ℓ Ω₁ Ω'₁ ∧
        RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
        (Ω'₁ = Ω'₂ ∨ (¬ Ω'₂.containsBorrowShrRes ℓ₀ → Ω'₂.FreshLoan ℓ₀)) := by
      rcases hnoMut with rfl | hfresh_imp
      · exact ⟨Ω'₂, hstep₂, .refl Ω'₂, Or.inl rfl⟩
      · obtain ⟨Ω'₁, hstep₁, hrew'⟩ := endMutBorrow_comm_rewriteBorrowShrRes hrew hstep₂
        refine ⟨Ω'₁, hstep₁, hrew', Or.inr fun hn' => ?_⟩
        rcases hstep₂ with ⟨h_l₂, h_b₂, τ₂, v₂_r, Ω₁_mid₂,
          hlook_l_2, hlook_b_2, hnotInBor₂, hnotInAbs₂, hvalid₂, hupd₁_2, hupd₂_2, hsize₂, hplain_abs₂, huniq_l_2, hty₂⟩
        have huniq_b_2 : h_b₂.UniqueAbsIn Ω₂ := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs₂
        have hdisj_l_b : h_l₂.Disjoint h_b₂ := disjoint_loan_bor_of_endMutBorrow hlook_l_2 hlook_b_2 hvalid₂
        obtain ⟨Ω_mid', hupd₁', _⟩ := State.update_lookup_self hlook_l_2 v₂_r
        obtain ⟨Ω_end', hc₁', hc₂'⟩ := State.update_comm_of_disjoint hdisj_l_b.symm hupd₁_2 hupd₁'
        rw [hupd₂_2] at hc₁'; injection hc₁' with he; subst he
        have hbs_iff := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countBorrowShrRes ℓ₀)
          hdisj_l_b hlook_b_2 hlook_l_2 hupd₁' hc₂' huniq_b_2 huniq_l_2
          rfl rfl (by simp [Val.countBorrowShrRes])
        rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at hbs_iff
        have hn : ¬ Ω₂.containsBorrowShrRes ℓ₀ := hbs_iff.mp hn'
        exact endMutBorrow_preserves_freshLoan ⟨h_l₂, h_b₂, τ₂, v₂_r, Ω₁_mid₂,
          hlook_l_2, hlook_b_2, hnotInBor₂, hnotInAbs₂, hvalid₂, hupd₁_2, hupd₂_2, hsize₂, hplain_abs₂, huniq_l_2, hty₂⟩ (hfresh_imp hn)
    obtain ⟨Ω'₁, hstep₁, hrew', hnoMut'⟩ := hex₁
    rcases hstep₁ with ⟨h_l₁, h_b₁, τ₁, v₁_r, Ω₁_mid₁,
      hloan₁, hbor₁, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_1, hupd₂_1, hsize₁, hplain_abs₁, huniq_loan₁, hty₁⟩
    have hnoLoanShr_mid : ¬ Ω₁_mid₁.containsLoanShr ℓ₀ :=
      State.not_containsLoanShr_of_update_any hupd₁_1 hnoLoanShr rfl
    have hnoLoanShr' : ¬ Ω'₁.containsLoanShr ℓ₀ :=
      State.not_containsLoanShr_of_update_any hupd₂_1 hnoLoanShr_mid (Val.containsLoanShr_of_canEndMutBor hvalid₁ ℓ₀)
    have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
    have hdisj_bor : h_loan.Disjoint h_b₁ := by
      refine ⟨?_, ?_⟩
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hbor₁; cases hbor₁
        · have hl := hbor₁
          rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hins := Hole.insideBorrowedValue_step_loanShr_append h_loan vh'
          rw [← Hole.append_prepend, ← heq, hnotInBor₁] at hins
          cases hins
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hbor₁; cases hbor₁
        · have hl := hlook_loan_1
          rw [heq, State.lookup_append hbor₁, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hv_look : v₁_r.lookup vh' = some (.loanShr ℓ₁ v_fresh) := by simpa [Val.lookup] using hl
          have hc := Val.canEndMutBor_of_lookup hvalid₁ hv_look
          simp [Val.canEndMutBor] at hc
    have hatom : (Val.loanMut ℓ τ₁).IsAtomic := Val.isAtomic_loanMut ℓ
    have hdisj_loan : h_loan.Disjoint h_l₁ := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan₁ hatom hlook_loan_1 with ⟨vh, heq⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_loan_1] at hloan₁; cases hloan₁
        · have hl := hloan₁
          rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hl
          cases δ <;> simp only [Val.lookup, Option.bind] at hl <;> try contradiction
          have hno := SharedReborrowVal.containsLoanMut_fresh hpart ℓ
          have hcon := Val.containsLoanMut_false_of_lookup hl hno
          simp only [Val.containsLoanMut, beq_self_eq_true] at hcon
          cases hcon
      · exact hdisj.symm
    have hdisj_l₁_b₁ : h_l₁.Disjoint h_b₁ := disjoint_loan_bor_of_endMutBorrow hloan₁ hbor₁ hvalid₁
    have hbor_l : Ω_l.lookup h_b₁ = some (.borrowMut ℓ v₁_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_bor hupd, hbor₁]
    have hloan_l : Ω_l.lookup h_l₁ = some (.loanMut ℓ τ₁) := by
      rw [← State.lookup_of_update_disjoint hdisj_loan hupd, hloan₁]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v₁_r.ty))
    obtain ⟨Ω₁_mid'₁, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd hupd₁_l
    rw [hupd₁_1] at hc₁; injection hc₁ with heq₁; subst heq₁
    have hloan_1l : Ω₁_l.lookup h_l₁ = some (.loanMut ℓ τ₁) := by
      rw [State.lookup_of_update_disjoint hdisj_l₁_b₁.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v₁_r
    obtain ⟨Ω'_target, hc₃, hc₄⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hupd₂_l
    rw [hupd₂_1] at hc₃; injection hc₃ with heq₂; subst heq₂
    have huniq_loan_l : h_l₁.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd huniq_loan₁
    have hty_l : EqUpToRegions (stateValTy Ω_l v₁_r) τ₁ :=
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty₁)
    have hstep_l : IsEndMutBorrowStep ℓ Ω_l Ω'_l :=
      ⟨h_l₁, h_b₁, τ₁, v₁_r, Ω₁_l, hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, hsize₁, hplain_abs₁, huniq_loan_l, hty_l⟩
    have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook]
    have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
      hpart.mono_freshSym (fun _ hf => endMutBorrow_preserves_freshSym hstep_l hf)
    have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
      endMutBorrow_preserves_freshLoan hstep_l hfreshLoan
    have hfreshAbs' : Ω'_l.FreshAbsId absId :=
      endMutBorrow_preserves_freshAbsId hstep_l hfreshAbs
    have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 :=
      fun p hp => endMutBorrow_preserves_freshLoan hstep_l (hfreshSplits p hp)
    have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := (huniq.of_update hupd₁_l).of_update hupd₂_l
    have hlook_step_bor : Ω_l.lookup (.step h_b₁ .borrowMut) = some v₁_r := by
      simp [State.lookup, hbor_l]
    have hvr_no_bm : ∀ ℓ' ∈ v.allLoansShr, v₁_r.containsBorrowMut ℓ' = Bool.false := by
      intro ℓ' hmem
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      have hno := huniqInner Ω_c hupd_c ℓ' hmem
      have hbor_c : Ω_c.lookup (.step h_b₁ .borrowMut) = some v₁_r := by
        rw [State.lookup_of_update_disjoint (hdisj_bor.step_right .borrowMut) hupd_c, hlook_step_bor]
      exact Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hbor_c hno.2.2
    have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
      intro Ω'_c hupd_c' ℓ' hmem
      obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
      obtain ⟨Ω_c1, hc1, hc2⟩ := State.update_comm_of_disjoint hdisj_bor hupd_c hupd₁_l
      obtain ⟨Ω_c2, hc3, hc4⟩ := State.update_comm_of_disjoint hdisj_loan hc2 hupd₂_l
      rw [hupd_c'] at hc4; injection hc4 with e; subst e
      have hno := huniqInner Ω_c hupd_c ℓ' hmem
      have hno1 := not_contains_of_update_bot hc1 hno
      exact not_contains_of_update_canEndMutBor hc3 hvalid₁ (hvr_no_bm ℓ' hmem) hno1
    have hrel : StateRelM 0 Ω'_l (Ω'₃.pushAbs A) :=
      StateRelM.reborrowSharedLoan hlook'_loan hpart' hfreshLoan' hfreshAbs' hc₄ hnoLoanShr' hrew'
        hnoMut' hnodupInner huniqInner' huniq'_loan hfreshSplits' hneSplits hnodupSplits hrewSplits'
    exact ⟨Ω'_l, Or.inr ⟨Ω₁_l, h_l₁, h_b₁, ℓ, τ₁, v₁_r,
      hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, hsize₁, hplain_abs₁, huniq_loan_l, hty_l⟩, hrel⟩

theorem Hole.insideAbs_eq_of_isPrefixOf {h₁ h₂ : Hole} (h : h₁.IsPrefixOf h₂) :
    h₁.insideAbs = h₂.insideAbs := by
  induction h₂ with
  | id _ => cases h; rfl
  | abs _ _ => cases h; rfl
  | step h₂ δ ih =>
    rcases h with rfl | hpre
    · rfl
    · exact (ih hpre).trans (by rfl)

theorem Hole.Disjoint.of_insideAbs_neq {h₁ h₂ : Hole} (h₁_abs : h₁.insideAbs = Bool.true) (h₂_abs : h₂.insideAbs = Bool.false) :
    h₁.Disjoint h₂ := by
  constructor
  · intro hpre
    have heq := Hole.insideAbs_eq_of_isPrefixOf hpre
    rw [h₁_abs, h₂_abs] at heq
    contradiction
  · intro hpre
    have heq := Hole.insideAbs_eq_of_isPrefixOf hpre
    rw [h₁_abs, h₂_abs] at heq
    contradiction

theorem endMutBorrow_comm_absPerm
    {Ω_l Ω'_r : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.vals.Perm vals')
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneEndMutBorrow (Ω_l.updateAbsVals A.absId vals') Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.absPerm hA hperm huniq⟩
  · let Ω_r := Ω_l.updateAbsVals A.absId vals'
    have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_l := hupd₁_l
    have hΩ₁_r_eq : Ω₁_r = Ω₁_l.updateAbsVals A.absId vals' := by
      apply State.ext
      · intro id; rfl
      · simp only [State.updateAbsVals, Ω₁_l]; exact habs₁
    have hdisj : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    have hA₁ : Ω₁_l.findAbs? A.absId = some A := hA
    have hA₁_r : Ω₁_r.findAbs? A.absId = some { A with vals := vals' } := by
      rw [hΩ₁_r_eq]
      exact State.findAbs?_updateAbsVals_self hA vals'
    have hperm' : ({ A with vals := vals' } : RegionAbs).vals.Perm A.vals := hperm.symm
    obtain ⟨h_loan_l, habs_eq, hin_eq, _, _, hsame, hlook_l_r, hupd_rel⟩ :=
      State.lookup_update_of_perm_absVals hA₁_r hperm' hloan_1r
    have hΩ₁_l_eq : Ω₁_r.updateAbsVals A.absId A.vals = Ω₁_l := by
      rw [hΩ₁_r_eq]
      change (Ω₁_l.updateAbsVals A.absId vals').updateAbsVals A.absId A.vals = Ω₁_l
      rw [State.updateAbsVals_updateAbsVals, State.updateAbsVals_self_of_findAbs? hA₁ huniq]
    rw [hΩ₁_l_eq] at hlook_l_r
    obtain ⟨A₁, vals₁', hA₁_upd, hperm₁, hupd_l_eq⟩ := hupd_rel v_r Ω'_r hupd₂
    rw [hΩ₁_l_eq] at hupd_l_eq
    let Ω'_l := Ω'_r.updateAbsVals A.absId vals₁'
    have hupd₂_l : Ω₁_l.update h_loan_l v_r = some Ω'_l := hupd_l_eq
    have hdisj_l : h_loan_l.Disjoint h_borrow := by
      by_cases hin : h_loan.insideAbs = Bool.true
      · have hin_l : h_loan_l.insideAbs = Bool.true := by rwa [hin_eq]
        exact Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
      · have hnot : h_loan.insideAbs = Bool.false := by
          cases hc : h_loan.insideAbs <;> simp at hc ⊢ <;> contradiction
        have h_eq : h_loan_l = h_loan := hsame hnot
        rw [h_eq]; exact hdisj
    have hloan_l : Ω_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
      rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hlook_l_r]
    have huniq_l : h_loan_l.UniqueAbsIn Ω_l := by
      unfold Hole.UniqueAbsIn at huniq_loan ⊢
      rw [habs_eq]
      cases habs : h_loan.absId? with
      | none => trivial
      | some a =>
        rw [habs] at huniq_loan
        dsimp only at huniq_loan ⊢
        rwa [State.uniqueAbsAt_updateAbsVals] at huniq_loan
    have hplain_abs_l : h_loan_l.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := by
      intro hin
      rw [hin_eq] at hin
      exact hplain_abs hin
    have huniq_r : Ω'_r.UniqueAbsAt A.absId := by
      unfold State.UniqueAbsAt
      rw [State.countP_absId_eq_of_update A.absId hupd₂]
      rw [hΩ₁_r_eq]
      exact (State.uniqueAbsAt_updateAbsVals Ω₁_l A.absId vals' A.absId).mpr huniq
    have hA₁_id : A₁.absId = A.absId := (State.mem_abs_of_findAbs? hA₁_upd).2
    have hrel_step : StateRelM 0 Ω'_l Ω'_r := by
      have hfind_upd : Ω'_l.findAbs? A.absId = some { A₁ with vals := vals₁' } :=
        State.findAbs?_updateAbsVals_self hA₁_upd vals₁'
      have huniq_upd : Ω'_l.UniqueAbsAt A.absId :=
        (State.uniqueAbsAt_updateAbsVals Ω'_r A.absId vals₁' A.absId).mpr huniq_r
      have hfind_upd' : Ω'_l.findAbs? { A₁ with vals := vals₁' }.absId = some { A₁ with vals := vals₁' } := by
        have h := hfind_upd
        rw [← hA₁_id] at h
        exact h
      have huniq_upd' : Ω'_l.UniqueAbsAt { A₁ with vals := vals₁' }.absId := by
        change Ω'_l.UniqueAbsAt A₁.absId
        rw [hA₁_id]; exact huniq_upd
      have hperm_step := StateRelM.absPerm hfind_upd' hperm₁.symm huniq_upd'
      have hupd_eq : Ω'_l.updateAbsVals { A₁ with vals := vals₁' }.absId A₁.vals = Ω'_r := by
        change (Ω'_r.updateAbsVals A.absId vals₁').updateAbsVals A₁.absId A₁.vals = Ω'_r
        rw [hA₁_id, State.updateAbsVals_updateAbsVals]
        have hA₁_upd' : Ω'_r.findAbs? A₁.absId = some A₁ := by rw [hA₁_id]; exact hA₁_upd
        have huniq_r' : Ω'_r.UniqueAbsAt A₁.absId := by rw [hA₁_id]; exact huniq_r
        have h_self := State.updateAbsVals_self_of_findAbs? hA₁_upd' huniq_r'
        rwa [hA₁_id] at h_self
      rwa [hupd_eq] at hperm_step
    exact ⟨Ω'_l,
      Or.inr ⟨Ω₁_l, h_loan_l, h_borrow, ℓ, τ, v_r,
        hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs_l, huniq_l,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
      hrel_step⟩

theorem endMutBorrow_comm_absEndSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_a : Hole} {ℓ_a : Loan} {v_a : Val}
    (hinAbs : h_a.insideAbs = Bool.true)
    (hlook_a : Ω_l.lookup h_a = some (.loanShr ℓ_a v_a))
    (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ_a)
    (hupd_a : Ω_l.update h_a v_a = some Ω_r)
    (hfreshLoan : Ω_r.FreshLoan ℓ_a)
    (huniq_a : h_a.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRelM.absEndSharedLoan hinAbs hlook_a hnoBor hupd_a hfreshLoan huniq_a⟩
  · have hlook_a_r : Ω_r.lookup h_a = some v_a := State.lookup_of_update hupd_a
    have hdisj_bor : h_borrow.Disjoint h_a := (Hole.Disjoint.of_insideAbs_neq hinAbs hnotInAbs).symm
    have hdisj_loan_bor : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_bor.symm hupd_a, hbor]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor.symm hupd_a hupd₁_l
    rw [hupd₁] at hc₁; injection hc₁ with heq₁; subst heq₁
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁, hloan]
    have hlook_1a_r : Ω₁_r.lookup h_a = some v_a := State.lookup_of_update hc₂
    have hatom : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
    have hlook_step_bor : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by simp [State.lookup, hbor_l]
    have hlook_step_bor_r : Ω_r.lookup (.step h_borrow .borrowMut) = some v_r := by simp [State.lookup, hbor]
    have hvr_noLoan : v_r.containsLoan ℓ_a = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook_step_bor_r
    have hvr_noBor : v_r.containsBorrowShrRes ℓ_a = Bool.false := Val.containsBorrowShrRes_false_of_lookup_not hlook_step_bor hnoBor
    have hnoBor_1 : ¬ Ω₁_l.containsBorrowShrRes ℓ_a := State.not_containsBorrowShrRes_of_update_any hupd₁_l hnoBor rfl
    have hfreshLoan_1 : Ω₁_r.FreshLoan ℓ_a := State.FreshLoan.of_update hfreshLoan hupd₁ rfl
    have hfreshLoan' : Ω'_r.FreshLoan ℓ_a := State.FreshLoan.of_update hfreshLoan_1 hupd₂ hvr_noLoan
    rcases Hole.trichotomy_of_lookup_isAtomic hloan_1r hatom hlook_1a_r with ⟨vh, heq_loan⟩ | hdisj_loan_a
    · rw [heq_loan, State.lookup_append hlook_1a_r] at hloan_1r
      obtain ⟨v'_a, hv_upd, hv_look⟩ := Val.update_lookup_self v_a vh hloan_1r v_r
      have hw_upd : (Val.loanShr ℓ_a v_a).update (Hole.ValHole.prepend .loanShr vh) v_r =
          some (.loanShr ℓ_a v'_a) := by
        rw [Val.update_prepend]
        simp [hv_upd]
      have hlook_1a_l : Ω₁_l.lookup h_a = some (.loanShr ℓ_a v_a) := by
        rw [State.lookup_of_update_disjoint hdisj_bor hupd₁_l, hlook_a]
      obtain ⟨Ω'_l, hupd_a_v', _⟩ := State.update_lookup_self hlook_1a_l (.loanShr ℓ_a v'_a)
      have hupd₂_l : Ω₁_l.update (h_a.append (Hole.ValHole.prepend .loanShr vh)) v_r = some Ω'_l := by
        rw [State.update_append hlook_1a_l (Hole.ValHole.prepend .loanShr vh) hw_upd, hupd_a_v']
      have hlook'_a : Ω'_l.lookup h_a = some (.loanShr ℓ_a v'_a) := State.lookup_of_update hupd_a_v'
      obtain ⟨Ω'_target, hd₂, _⟩ := State.update_lookup_self hlook'_a v'_a
      have hupd_r_eq : Ω₁_r.update h_loan v_r = Ω₁_r.update h_a v'_a := by
        rw [heq_loan]
        exact State.update_append hlook_1a_r vh hv_upd
      rw [hupd_r_eq] at hupd₂
      have hupd_r_idem := State.update_idem hc₂ v'_a
      have hupd'_l_idem := State.update_idem hupd_a_v' v'_a
      have hΩ'_eq : Ω'_target = Ω'_r := by
        rw [hupd'_l_idem, ← hupd_r_idem, hupd₂] at hd₂
        cases hd₂
        rfl
      subst hΩ'_eq
      have hnoBor' : ¬ Ω'_l.containsBorrowShrRes ℓ_a :=
        State.not_containsBorrowShrRes_of_update_any hupd₂_l hnoBor_1 hvr_noBor
      have huniq'_a : h_a.UniqueAbsIn Ω'_l := (huniq_a.of_update hupd₁_l).of_update hupd₂_l
      have hrel_step := StateRelM.absEndSharedLoan hinAbs hlook'_a hnoBor' hd₂ hfreshLoan' huniq'_a
      have hlook_loan_l : Ω_l.lookup (h_a.append (Hole.ValHole.prepend .loanShr vh)) = some (.loanMut ℓ τ) := by
        rw [State.lookup_append hlook_a, Val.lookup_prepend]
        simp [Val.lookup, hloan_1r]
      have hplain_abs_l : (h_a.append (Hole.ValHole.prepend .loanShr vh)).insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := by
        intro _
        have habs_eq : (h_a.append vh).insideAbs = Bool.true := by
          rw [Hole.insideAbs_append, hinAbs]
        rw [← heq_loan] at habs_eq
        exact hplain_abs habs_eq
      have huniq_l : (h_a.append (Hole.ValHole.prepend .loanShr vh)).UniqueAbsIn Ω_l := by
        have hroot_eq : (h_a.append (Hole.ValHole.prepend .loanShr vh)).root = h_a.root := by
          rw [Hole.root_append]
        have habs_eq : (h_a.append (Hole.ValHole.prepend .loanShr vh)).absId? = h_a.absId? := by
          simp only [Hole.absId?_eq_root_absId?, hroot_eq]
        unfold Hole.UniqueAbsIn
        rw [habs_eq]
        exact huniq_a
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_a.append (Hole.ValHole.prepend .loanShr vh), h_borrow, ℓ, τ, v_r,
          hlook_loan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs_l, huniq_l,
          eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
        hrel_step⟩
    · have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj_loan_a.symm hc₂, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_loan_a.symm hc₂ hupd₂_l
      rw [hupd₂] at hd₁; injection hd₁ with heq₂; subst heq₂
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_1l]
      have hlook_1a_l : Ω₁_l.lookup h_a = some (.loanShr ℓ_a v_a) := by
        rw [State.lookup_of_update_disjoint hdisj_bor hupd₁_l, hlook_a]
      have hlook'_a : Ω'_l.lookup h_a = some (.loanShr ℓ_a v_a) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_a hupd₂_l, hlook_1a_l]
      have hnoBor' : ¬ Ω'_l.containsBorrowShrRes ℓ_a :=
        State.not_containsBorrowShrRes_of_update_any hupd₂_l hnoBor_1 hvr_noBor
      have huniq'_a : h_a.UniqueAbsIn Ω'_l := (huniq_a.of_update hupd₁_l).of_update hupd₂_l
      have hrel_step := StateRelM.absEndSharedLoan hinAbs hlook'_a hnoBor' hd₂ hfreshLoan' huniq'_a
      have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_a huniq_loan
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs, huniq_loan_l,
          eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
        hrel_step⟩



theorem not_lookup_loanMut_of_hasNoLoansOrBorrows {v : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hp : v.hasNoLoansOrBorrows = Bool.true)
    (hl : v.lookup vh = some (.loanMut ℓ τ)) : False := by
  have hc : v.containsLoan ℓ = Bool.true :=
    Val.containsLoan_of_lookup (ℓ := ℓ) hl (by simp [Val.containsLoan])
  have hno := Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ
  rw [hno] at hc
  cases hc

theorem not_lookup_loanMut_of_borrowShr {ℓ_d ℓ : Loan} {τ_d τ : Ty} {vh : ValHole}
    (hl : (Val.borrowShr ℓ_d τ_d).lookup vh = some (.loanMut ℓ τ)) : False := by
  have hno : (Val.borrowShr ℓ_d τ_d).containsLoanMut ℓ = Bool.false := by simp [Val.containsLoanMut]
  have hc := Val.containsLoanMut_false_of_lookup hl hno
  simp [Val.containsLoanMut] at hc

theorem Val.hasNoBorrows_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasNoBorrows = Bool.true := by
  induction v <;> simp_all [Val.isPlainVal, Val.hasNoBorrows]

theorem Val.hasNoBorrows_of_hasPlainTy {v : Val} {τ : Ty} (h : v.hasPlainTy τ = Bool.true) :
    v.hasNoBorrows = Bool.true :=
  Val.hasNoBorrows_of_isPlainVal (Val.isPlainVal_of_hasPlainTy h)

theorem endMutBorrow_comm_absDeconstructSum
    {Ω_l Ω₁_r Ω'_r : State} {A : RegionAbs} {w v : Val} {τ_s : Ty} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hw : w = .left v τ_s ∨ w = .right v τ_s)
    (hvals : A.vals = pre ++ [w] ++ suf)
    (hplain : v.hasNoBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val}
    (hloan : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)))
    (hty : EqUpToRegions (stateValTy (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) v_r) τ) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
  · exact endMutBorrow_comm_abs_only
      hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs hty rfl
      (fun x => StateRelM.absDeconstructSum hA hw hvals hplain huniq)
  · let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)
    have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_l := hupd₁_l
    have hΩ₁_r_eq : Ω₁_r = Ω₁_l.updateAbsVals A.absId (pre ++ [v] ++ suf) := by
      apply State.ext
      · intro id; rfl
      · simp only [State.updateAbsVals, Ω₁_l]; exact habs₁
    have hdisj : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    by_cases hloan_in_A : h_loan.absId? = some A.absId
    · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
      cases hr : h_loan.root with
      | id i =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        cases h_root
      | abs a idx =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        simp only [HoleRoot.absId?, Option.some.injEq] at h_root
        subst h_root
        rw [hr] at h_eq
        simp only [Hole.ofRoot] at h_eq
        subst h_eq
        have hA₁ : Ω₁_l.findAbs? A.absId = some A := hA
        have hA₁_r : Ω₁_r.findAbs? A.absId = some { A with vals := pre ++ [v] ++ suf } := by
          rw [hΩ₁_r_eq]
          exact State.findAbs?_updateAbsVals_self hA (pre ++ [v] ++ suf)
        have hlook_abs_r : Ω₁_r.lookup (.abs A.absId idx) = (pre ++ [v] ++ suf)[idx]? := by
          simp only [State.lookup, hA₁_r]
        have hlook_app := hloan_1r
        cases hu : (pre ++ [v] ++ suf)[idx]? with
        | none =>
          rw [State.lookup_append_none (by simpa [hlook_abs_r] using hu)] at hlook_app
          cases hlook_app
        | some u =>
          have hlook_u : u.lookup vh = some (.loanMut ℓ τ) := by
            have hlook_root : Ω₁_r.lookup (.abs A.absId idx) = some u := by
              rw [hlook_abs_r, hu]
            have h1 := State.lookup_append hlook_root vh
            rw [h1] at hlook_app
            exact hlook_app
          have hlook_abs_r' : Ω₁_r.lookup (.abs A.absId idx) = some u := by
            rw [hlook_abs_r, hu]
          obtain ⟨u', hu'_upd, hupd_abs_r⟩ := State.update_append_inv hlook_abs_r' vh hupd₂
          have hlen_r : idx < (pre ++ [v] ++ suf).length :=
            (List.getElem?_eq_some_iff.mp hu).1
          by_cases hne_idx : idx = pre.length
          · subst hne_idx
            rw [List.getElem?_append_mid pre suf v] at hu
            injection hu with heq_u; subst heq_u
            have hv_r_noBor : v_r.hasNoBorrows = Bool.true :=
              Val.hasNoBorrows_of_hasPlainTy (hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append]))
            have hu'_noBor : u'.hasNoBorrows = Bool.true :=
              Val.hasNoBorrows_of_update hplain hv_r_noBor hu'_upd
            have hu_l : (pre ++ [w] ++ suf)[pre.length]? = some w :=
              List.getElem?_append_mid pre suf w
            have hlook_w_l : Ω₁_l.lookup (.abs A.absId pre.length) = some w := by
              simp only [State.lookup, hA₁, hvals, hu_l]
            have hlen_l : pre.length < A.vals.length :=
              (List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)).1
            simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
            have hΩ'_r_eq : Ω'_r = Ω₁_l.updateAbsVals A.absId (pre ++ [u'] ++ suf) := by
              subst hupd_abs_r
              rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, List.set_append_mid]
            rcases hw with rfl | rfl
            · let h_l := ((Hole.abs A.absId pre.length).step .left).append vh
              have hlook_step_l : Ω₁_l.lookup ((Hole.abs A.absId pre.length).step .left) = some v := by
                rw [State.lookup, hlook_w_l]
              have hloan_1l : Ω₁_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [State.lookup_append hlook_step_l vh, hlook_u]
              have hin_l : h_l.insideAbs = Bool.true := by
                simp [h_l, Hole.insideAbs, Hole.insideAbs_append]
              have hdisj_l : h_l.Disjoint h_borrow :=
                Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
              have hloan_l : Ω_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
              let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre ++ [.left u' τ_s] ++ suf)
              have hupd₂_l : Ω₁_l.update h_l v_r = some Ω'_l := by
                rw [State.update_append hlook_step_l vh hu'_upd]
                simp only [State.update, hlook_w_l, hA₁, hlen_l, ↓reduceIte, Option.some.injEq, Ω'_l]
                rw [hvals, List.set_append_mid]
              have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre ++ [.left u' τ_s] ++ suf } :=
                State.findAbs?_updateAbsVals_self hA₁ (pre ++ [.left u' τ_s] ++ suf)
              have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                unfold State.UniqueAbsAt at huniq ⊢
                rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                    State.countP_absId_eq_of_update A.absId hupd₁_l']
                exact huniq
              have hrel' := StateRelM.absDeconstructSum
                (A := { A with vals := pre ++ [.left u' τ_s] ++ suf })
                hA'_l (Or.inl rfl) rfl hu'_noBor huniq'_l
              have hΩ'_r_eq' : Ω'_r = Ω'_l.updateAbsVals A.absId (pre ++ [u'] ++ suf) := by
                rw [hΩ'_r_eq, State.updateAbsVals_updateAbsVals]
              rw [← hΩ'_r_eq'] at hrel'
              have huniq_l : h_l.UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn
                simp only [h_l, Hole.absId?, Hole.absId?_append]
                exact huniq
              have hplain_abs_l : h_l.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
                fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
              exact ⟨Ω'_l,
                Or.inr ⟨Ω₁_l, h_l, h_borrow, ℓ, τ, v_r,
                  hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs_l, huniq_l,
                  eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
                hrel'⟩
            · let h_l := ((Hole.abs A.absId pre.length).step .right).append vh
              have hlook_step_l : Ω₁_l.lookup ((Hole.abs A.absId pre.length).step .right) = some v := by
                rw [State.lookup, hlook_w_l]
              have hloan_1l : Ω₁_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [State.lookup_append hlook_step_l vh, hlook_u]
              have hin_l : h_l.insideAbs = Bool.true := by
                simp [h_l, Hole.insideAbs, Hole.insideAbs_append]
              have hdisj_l : h_l.Disjoint h_borrow :=
                Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
              have hloan_l : Ω_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
              let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre ++ [.right u' τ_s] ++ suf)
              have hupd₂_l : Ω₁_l.update h_l v_r = some Ω'_l := by
                rw [State.update_append hlook_step_l vh hu'_upd]
                simp only [State.update, hlook_w_l, hA₁, hlen_l, ↓reduceIte, Option.some.injEq, Ω'_l]
                rw [hvals, List.set_append_mid]
              have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre ++ [.right u' τ_s] ++ suf } :=
                State.findAbs?_updateAbsVals_self hA₁ (pre ++ [.right u' τ_s] ++ suf)
              have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                unfold State.UniqueAbsAt at huniq ⊢
                rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                    State.countP_absId_eq_of_update A.absId hupd₁_l']
                exact huniq
              have hrel' := StateRelM.absDeconstructSum
                (A := { A with vals := pre ++ [.right u' τ_s] ++ suf })
                hA'_l (Or.inr rfl) rfl hu'_noBor huniq'_l
              have hΩ'_r_eq' : Ω'_r = Ω'_l.updateAbsVals A.absId (pre ++ [u'] ++ suf) := by
                rw [hΩ'_r_eq, State.updateAbsVals_updateAbsVals]
              rw [← hΩ'_r_eq'] at hrel'
              have huniq_l : h_l.UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn
                simp only [h_l, Hole.absId?, Hole.absId?_append]
                exact huniq
              have hplain_abs_l : h_l.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
                fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
              exact ⟨Ω'_l,
                Or.inr ⟨Ω₁_l, h_l, h_borrow, ℓ, τ, v_r,
                  hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs_l, huniq_l,
                  eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
                hrel'⟩
          · have hu_l : (pre ++ [w] ++ suf)[idx]? = some u := by
              rw [List.getElem?_append_ne_mid pre suf w v idx hne_idx, hu]
            have hlook_abs_l : Ω₁_l.lookup (.abs A.absId idx) = some u := by
              simp only [State.lookup, hA₁, hvals, hu_l]
            have hloan_1l : Ω₁_l.lookup ((Hole.abs A.absId idx).append vh) = some (.loanMut ℓ τ) := by
              rw [State.lookup_append hlook_abs_l vh, hlook_u]
            have hdisj_l : ((Hole.abs A.absId idx).append vh).Disjoint h_borrow := by
              have hin_l : ((Hole.abs A.absId idx).append vh).insideAbs = Bool.true := by
                simp [Hole.insideAbs, Hole.insideAbs_append]
              exact Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
            have hloan_l : Ω_l.lookup ((Hole.abs A.absId idx).append vh) = some (.loanMut ℓ τ) := by
              rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
            have hupd_abs_l : Ω₁_l.update ((Hole.abs A.absId idx).append vh) v_r =
                Ω₁_l.update (.abs A.absId idx) u' :=
              State.update_append hlook_abs_l vh hu'_upd
            have hlen_l : idx < A.vals.length := by
              have h := List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)
              exact h.1
            have hupd_idx_l : Ω₁_l.update (.abs A.absId idx) u' =
                some (Ω₁_l.updateAbsVals A.absId (A.vals.set idx u')) := by
              simp only [State.update, hA₁, hlen_l, ↓reduceIte]
            obtain ⟨pre', suf', hset_w, hset_v⟩ := List.set_append_ne_mid pre suf w v u' idx hne_idx
            let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre' ++ [w] ++ suf')
            have hupd₂_l : Ω₁_l.update ((Hole.abs A.absId idx).append vh) v_r = some Ω'_l := by
              rw [hupd_abs_l, hupd_idx_l]
              simp only [Option.some.injEq, Ω'_l]
              rw [hvals, hset_w]
            simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
            have hΩ'_r_eq : Ω'_r = Ω'_l.updateAbsVals A.absId (pre' ++ [v] ++ suf') := by
              subst hupd_abs_r
              rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals]
              rw [hset_v]
            have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre' ++ [w] ++ suf' } :=
              State.findAbs?_updateAbsVals_self hA (pre' ++ [w] ++ suf')
            have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
              unfold State.UniqueAbsAt at huniq ⊢
              rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                  State.countP_absId_eq_of_update A.absId hupd₁_l']
              exact huniq
            have hrel' := StateRelM.absDeconstructSum (A := { A with vals := pre' ++ [w] ++ suf' }) hA'_l hw rfl hplain huniq'_l
            rw [← hΩ'_r_eq] at hrel'
            have huniq_l : ((Hole.abs A.absId idx).append vh).UniqueAbsIn Ω_l := by
              unfold Hole.UniqueAbsIn
              simp only [Hole.absId?, Hole.absId?_append]
              exact huniq
            exact ⟨Ω'_l,
              Or.inr ⟨Ω₁_l, (Hole.abs A.absId idx).append vh, h_borrow, ℓ, τ, v_r,
                hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs, huniq_l,
                eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
              hrel'⟩
    · have hne_loan : h_loan.absId? ≠ some A.absId := hloan_in_A
      have hne_bor : h_borrow.absId? ≠ some A.absId := by
        rw [Hole.absId?_eq_none_of_insideAbs_false hnotInAbs]; intro hc; cases hc
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [hΩ₁_r_eq] at hloan_1r
        rw [← State.lookup_updateAbsVals_ne_absId hne_loan, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      have hupd₂_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ [v] ++ suf) hne_loan hupd₂_l
      rw [← hΩ₁_r_eq, hupd₂] at hupd₂_r'
      injection hupd₂_r' with h'_eq; subst h'_eq
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd₁_l', hloan_1l]
      have hA'_l : Ω'_l.findAbs? A.absId = some A := by
        have hne_root : h_loan.root.absId? ≠ some A.absId := by
          rwa [← Hole.absId?_eq_root_absId?]
        rw [State.findAbs?_of_update_ne_root_absId hne_root hupd₂_l]
        have hne_bor_root : h_borrow.root.absId? ≠ some A.absId :=
          Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
        rw [State.findAbs?_of_update_ne_root_absId hne_bor_root hupd₁_l']
        exact hA
      have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
        unfold State.UniqueAbsAt at huniq ⊢
        rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
            State.countP_absId_eq_of_update A.absId hupd₁_l']
        exact huniq
      have hrel' := StateRelM.absDeconstructSum hA'_l hw hvals hplain huniq'_l
      have huniq_l : h_loan.UniqueAbsIn Ω_l := by
        unfold Hole.UniqueAbsIn at huniq_loan ⊢
        cases habs : h_loan.absId? with
        | none => trivial
        | some a =>
          rw [habs] at huniq_loan
          dsimp only at huniq_loan ⊢
          rwa [State.uniqueAbsAt_updateAbsVals] at huniq_loan
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs, huniq_l,
          eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
        hrel'⟩


private theorem getElem?_append_dup2_ne {α : Type} (pre suf : List α) (b₁ b₂ : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx + 1
    (pre ++ [b₁, b₂] ++ suf)[idx_l]? = (pre ++ [b₁] ++ suf)[idx]? := by
  dsimp only
  by_cases hlt : idx < pre.length
  · have h1 := List.getElem?_append_pair_ne pre suf b₁ b₁ b₂ idx (by omega) (by omega)
    simpa [hlt] using h1
  · have hlt' : ¬ idx + 1 < pre.length := by omega
    have h1 := List.getElem?_append_pair_ne pre suf b₁ b₁ b₂ (idx + 1) (by omega) (by omega)
    simpa [hlt, hlt'] using h1

private theorem set_append_dup2_ne {α : Type} (pre suf : List α) (b₁ b₂ u : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx + 1
    ∃ pre' suf',
      (pre ++ [b₁, b₂] ++ suf).set idx_l u = pre' ++ [b₁, b₂] ++ suf' ∧
      (pre ++ [b₁] ++ suf).set idx u = pre' ++ [b₁] ++ suf' := by
  dsimp only
  by_cases hlt : idx < pre.length
  · obtain ⟨pre', suf', hw, hv⟩ := List.set_append_pair_ne pre suf b₁ b₁ b₂ u idx (by omega) (by omega)
    simp only [hlt, ↓reduceIte] at hw ⊢
    exact ⟨pre', suf', hv, hw⟩
  · have hlt' : ¬ idx + 1 < pre.length := by omega
    obtain ⟨pre', suf', hw, hv⟩ := List.set_append_pair_ne pre suf b₁ b₁ b₂ u (idx + 1) (by omega) (by omega)
    simp only [hlt, hlt', ↓reduceIte, Nat.add_sub_cancel] at hw ⊢
    exact ⟨pre', suf', hv, hw⟩

theorem endMutBorrow_comm_absEndDupSharedBorrow
    {Ω_l Ω₁_r Ω'_r : State} {A : RegionAbs} {ℓ_d : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf)
    (hloan_d : ∃ h_d v_d, Ω_l.lookup h_d = some (.loanShr ℓ_d v_d))
    (huniq : Ω_l.UniqueAbsAt A.absId)
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val}
    (hloan : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)).update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)))
    (hty : EqUpToRegions (stateValTy (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)) v_r) τ) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
  · have henv : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)).env = Ω_l.env := rfl
    have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    obtain ⟨hupd₂_l, habs₂⟩ :=
      State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
    obtain ⟨h_d, v_d, hlook_d⟩ := hloan_d
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
      rcases Hole.trichotomy_of_lookup_isAtomic hloan_l (Val.isAtomic_loanMut ℓ) hbor_l with
        ⟨vh, rfl⟩ | hdisj
      · exfalso
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at hloan_l; rw [hloan_l] at hbor_l; cases hbor_l
        · have hln := hloan_l
          rw [State.lookup_append hbor_l, Val.lookup_prepend] at hln
          cases δ <;> try (simp [Val.lookup] at hln)
          have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
          have hc := Val.canEndMutBor_of_lookup hvalid hv_look
          simp [Val.canEndMutBor] at hc
      · exact hdisj
    have hloan_1l : ({ Ω₁_r with abs := Ω_l.abs } : State).lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    obtain ⟨v'_d, hlook'_d⟩ := endMutBorrow_exists_loanShr_after hlook_d hbor_l hvalid hupd₁_l hloan_1l hupd₂_l
    have hA' : ({ Ω'_r with abs := Ω_l.abs } : State).findAbs? A.absId = some A := hA
    have huniq' : ({ Ω'_r with abs := Ω_l.abs } : State).UniqueAbsAt A.absId := huniq
    have hrel_step := StateRelM.absEndDupSharedBorrow (Ω_l := { Ω'_r with abs := Ω_l.abs }) hA' hvals ⟨h_d, v'_d, hlook'_d⟩ huniq'
    have hΩ'_eq : ({ Ω'_r with abs := Ω_l.abs } : State).updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf) = Ω'_r := by
      apply State.ext
      · intro _; rfl
      · simp only [State.updateAbsVals]; exact (habs₂.trans habs₁).symm
    rw [hΩ'_eq] at hrel_step
    exact ⟨{ Ω'_r with abs := Ω_l.abs },
      Or.inr ⟨{ Ω₁_r with abs := Ω_l.abs }, h_loan, h_borrow, ℓ, τ, v_r,
        hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs,
        (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs),
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
      hrel_step⟩
  · let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)
    have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_l := hupd₁_l
    have hΩ₁_r_eq : Ω₁_r = Ω₁_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d τ₁] ++ suf) := by
      apply State.ext
      · intro id; rfl
      · simp only [State.updateAbsVals, Ω₁_l]; exact habs₁
    have hdisj : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    by_cases hloan_in_A : h_loan.absId? = some A.absId
    · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
      cases hr : h_loan.root with
      | id i =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        cases h_root
      | abs a idx =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        simp only [HoleRoot.absId?, Option.some.injEq] at h_root
        subst h_root
        rw [hr] at h_eq
        simp only [Hole.ofRoot] at h_eq
        subst h_eq
        have hA₁ : Ω₁_l.findAbs? A.absId = some A := hA
        have hA₁_r : Ω₁_r.findAbs? A.absId = some { A with vals := pre ++ [.borrowShr ℓ_d τ₁] ++ suf } := by
          rw [hΩ₁_r_eq]
          exact State.findAbs?_updateAbsVals_self hA (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)
        have hlook_abs_r : Ω₁_r.lookup (.abs A.absId idx) = (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)[idx]? := by
          simp only [State.lookup, hA₁_r]
        have hlook_app := hloan_1r
        cases hu : (pre ++ [.borrowShr ℓ_d τ₁] ++ suf)[idx]? with
        | none =>
          rw [State.lookup_append_none (by simpa [hlook_abs_r] using hu)] at hlook_app
          cases hlook_app
        | some u =>
          have hlook_u : u.lookup vh = some (.loanMut ℓ τ) := by
            have hlook_root : Ω₁_r.lookup (.abs A.absId idx) = some u := by
              rw [hlook_abs_r, hu]
            have h1 := State.lookup_append hlook_root vh
            rw [h1] at hlook_app
            exact hlook_app
          have hne_idx : idx ≠ pre.length := by
            intro heq_idx
            have h_get : (pre ++ [Val.borrowShr ℓ_d τ₁] ++ suf)[pre.length]? = some (.borrowShr ℓ_d τ₁) := by
              have hlen : pre.length < (pre ++ [Val.borrowShr ℓ_d τ₁]).length := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [List.getElem?_append_left hlen]
              have hlen' : pre.length ≤ pre.length := by omega
              rw [List.getElem?_append_right hlen']
              simp
            rw [heq_idx, h_get] at hu
            injection hu with heq_u; subst heq_u
            exact not_lookup_loanMut_of_borrowShr hlook_u
          let idx_l := if idx < pre.length then idx else idx + 1
          have hu_l : (pre ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf)[idx_l]? = some u := by
            rw [getElem?_append_dup2_ne pre suf (.borrowShr ℓ_d τ₁) (.borrowShr ℓ_d τ₂) idx hne_idx, hu]
          have hlook_abs_l : Ω₁_l.lookup (.abs A.absId idx_l) = some u := by
            simp only [State.lookup, hA₁, hvals, hu_l]
          have hloan_1l : Ω₁_l.lookup ((Hole.abs A.absId idx_l).append vh) = some (.loanMut ℓ τ) := by
            rw [State.lookup_append hlook_abs_l vh, hlook_u]
          have hdisj_l : ((Hole.abs A.absId idx_l).append vh).Disjoint h_borrow := by
            have hin_l : ((Hole.abs A.absId idx_l).append vh).insideAbs = Bool.true := by
              simp [Hole.insideAbs, Hole.insideAbs_append]
            exact Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
          have hloan_l : Ω_l.lookup ((Hole.abs A.absId idx_l).append vh) = some (.loanMut ℓ τ) := by
            rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
          have hlook_abs_r' : Ω₁_r.lookup (.abs A.absId idx) = some u := by
            rw [hlook_abs_r, hu]
          obtain ⟨u', hu'_upd, hupd_abs_r⟩ := State.update_append_inv hlook_abs_r' vh hupd₂
          have hupd_abs_l : Ω₁_l.update ((Hole.abs A.absId idx_l).append vh) v_r =
              Ω₁_l.update (.abs A.absId idx_l) u' :=
            State.update_append hlook_abs_l vh hu'_upd
          have hlen_l : idx_l < A.vals.length := by
            have h := List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)
            exact h.1
          have hupd_idx_l : Ω₁_l.update (.abs A.absId idx_l) u' =
              some (Ω₁_l.updateAbsVals A.absId (A.vals.set idx_l u')) := by
            simp only [State.update, hA₁, hlen_l, ↓reduceIte]
          obtain ⟨pre', suf', hset_l, hset_r⟩ := set_append_dup2_ne pre suf (.borrowShr ℓ_d τ₁) (.borrowShr ℓ_d τ₂) u' idx hne_idx
          let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre' ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf')
          have hupd₂_l : Ω₁_l.update ((Hole.abs A.absId idx_l).append vh) v_r = some Ω'_l := by
            rw [hupd_abs_l, hupd_idx_l]
            simp only [Option.some.injEq, Ω'_l]
            rw [hvals, hset_l]
          have hlen_r : idx < (pre ++ [Val.borrowShr ℓ_d τ₁] ++ suf).length := by
            have h := List.getElem?_eq_some_iff.mp hu
            exact h.1
          have hupd_step : Ω₁_r.update (.abs A.absId idx) u' =
              some (Ω₁_r.updateAbsVals A.absId ((pre ++ [Val.borrowShr ℓ_d τ₁] ++ suf).set idx u')) := by
            simp only [State.update, hA₁_r, hlen_r, ↓reduceIte]
          rw [hupd_step] at hupd_abs_r
          injection hupd_abs_r with hupd_abs_r'
          have hΩ'_r_eq : Ω'_r = Ω'_l.updateAbsVals A.absId (pre' ++ [.borrowShr ℓ_d τ₁] ++ suf') := by
            subst hupd_abs_r'
            rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals]
            rw [hset_r]
          have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre' ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf' } :=
            State.findAbs?_updateAbsVals_self hA₁ (pre' ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf')
          have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
            unfold State.UniqueAbsAt at huniq ⊢
            rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                State.countP_absId_eq_of_update A.absId hupd₁_l']
            exact huniq
          obtain ⟨h_d, v_d, hlook_d⟩ := hloan_d
          obtain ⟨v'_d, hlook'_d⟩ := endMutBorrow_exists_loanShr_after hlook_d hbor_l hvalid hupd₁_l' hloan_1l hupd₂_l
          have hrel' := StateRelM.absEndDupSharedBorrow (A := { A with vals := pre' ++ [.borrowShr ℓ_d τ₁, .borrowShr ℓ_d τ₂] ++ suf' })
            hA'_l rfl ⟨h_d, v'_d, hlook'_d⟩ huniq'_l
          rw [← hΩ'_r_eq] at hrel'
          have huniq_l : ((Hole.abs A.absId idx_l).append vh).UniqueAbsIn Ω_l := by
            unfold Hole.UniqueAbsIn
            simp only [Hole.absId?, Hole.absId?_append]
            exact huniq
          have hplain_abs_l : ((Hole.abs A.absId idx_l).append vh).insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
            fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
          exact ⟨Ω'_l,
            Or.inr ⟨Ω₁_l, (Hole.abs A.absId idx_l).append vh, h_borrow, ℓ, τ, v_r,
              hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs_l, huniq_l,
              eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
            hrel'⟩
    · have hne_loan : h_loan.absId? ≠ some A.absId := hloan_in_A
      have hne_bor : h_borrow.absId? ≠ some A.absId := by
        rw [Hole.absId?_eq_none_of_insideAbs_false hnotInAbs]; intro hc; cases hc
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [hΩ₁_r_eq] at hloan_1r
        rw [← State.lookup_updateAbsVals_ne_absId hne_loan, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      have hupd₂_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ [.borrowShr ℓ_d τ₁] ++ suf) hne_loan hupd₂_l
      rw [← hΩ₁_r_eq, hupd₂] at hupd₂_r'
      injection hupd₂_r' with h'_eq; subst h'_eq
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd₁_l', hloan_1l]
      have hA'_l : Ω'_l.findAbs? A.absId = some A := by
        have hne_root : h_loan.root.absId? ≠ some A.absId := by
          rwa [← Hole.absId?_eq_root_absId?]
        rw [State.findAbs?_of_update_ne_root_absId hne_root hupd₂_l]
        have hne_bor_root : h_borrow.root.absId? ≠ some A.absId :=
          Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
        rw [State.findAbs?_of_update_ne_root_absId hne_bor_root hupd₁_l']
        exact hA
      have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
        unfold State.UniqueAbsAt at huniq ⊢
        rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
            State.countP_absId_eq_of_update A.absId hupd₁_l']
        exact huniq
      obtain ⟨h_d, v_d, hlook_d⟩ := hloan_d
      obtain ⟨v'_d, hlook'_d⟩ := endMutBorrow_exists_loanShr_after hlook_d hbor_l hvalid hupd₁_l' hloan_1l hupd₂_l
      have hrel' := StateRelM.absEndDupSharedBorrow hA'_l hvals ⟨h_d, v'_d, hlook'_d⟩ huniq'_l
      have huniq_l : h_loan.UniqueAbsIn Ω_l := by
        unfold Hole.UniqueAbsIn at huniq_loan ⊢
        cases habs : h_loan.absId? with
        | none => trivial
        | some a =>
          rw [habs] at huniq_loan
          dsimp only at huniq_loan ⊢
          rwa [State.uniqueAbsAt_updateAbsVals] at huniq_loan
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs, huniq_l,
          eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
        hrel'⟩


theorem endMutBorrow_comm_absDeconstructPair
    {Ω_l Ω₁_r Ω'_r : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hplain₀ : v₀.hasNoBorrows = Bool.true)
    (hplain₁ : v₁.hasNoBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val}
    (hloan : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)))
    (hty : EqUpToRegions (stateValTy (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) v_r) τ) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
  · exact endMutBorrow_comm_abs_only
      hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs hty rfl
      (fun x => StateRelM.absDeconstructPair hA hvals hplain₀ hplain₁ huniq)
  · let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)
    have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_l := hupd₁_l
    have hΩ₁_r_eq : Ω₁_r = Ω₁_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf) := by
      apply State.ext
      · intro id; rfl
      · simp only [State.updateAbsVals, Ω₁_l]; exact habs₁
    have hdisj : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
    by_cases hloan_in_A : h_loan.absId? = some A.absId
    · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
      cases hr : h_loan.root with
      | id i =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        cases h_root
      | abs a idx =>
        have h_root := hloan_in_A
        rw [Hole.absId?_eq_root_absId?, hr] at h_root
        simp only [HoleRoot.absId?, Option.some.injEq] at h_root
        subst h_root
        rw [hr] at h_eq
        simp only [Hole.ofRoot] at h_eq
        subst h_eq
        have hA₁ : Ω₁_l.findAbs? A.absId = some A := hA
        have hA₁_r : Ω₁_r.findAbs? A.absId = some { A with vals := pre ++ [v₀, v₁] ++ suf } := by
          rw [hΩ₁_r_eq]
          exact State.findAbs?_updateAbsVals_self hA (pre ++ [v₀, v₁] ++ suf)
        have hlook_abs_r : Ω₁_r.lookup (.abs A.absId idx) = (pre ++ [v₀, v₁] ++ suf)[idx]? := by
          simp only [State.lookup, hA₁_r]
        have hlook_app := hloan_1r
        cases hu : (pre ++ [v₀, v₁] ++ suf)[idx]? with
        | none =>
          rw [State.lookup_append_none (by simpa [hlook_abs_r] using hu)] at hlook_app
          cases hlook_app
        | some u =>
          have hlook_u : u.lookup vh = some (.loanMut ℓ τ) := by
            have hlook_root : Ω₁_r.lookup (.abs A.absId idx) = some u := by
              rw [hlook_abs_r, hu]
            have h1 := State.lookup_append hlook_root vh
            rw [h1] at hlook_app
            exact hlook_app
          have hlook_abs_r' : Ω₁_r.lookup (.abs A.absId idx) = some u := by
            rw [hlook_abs_r, hu]
          obtain ⟨u', hu'_upd, hupd_abs_r⟩ := State.update_append_inv hlook_abs_r' vh hupd₂
          have hlen_r : idx < (pre ++ [v₀, v₁] ++ suf).length :=
            (List.getElem?_eq_some_iff.mp hu).1
          by_cases hne_idx₀ : idx = pre.length
          · subst hne_idx₀
            rw [List.getElem?_append_pair_fst pre suf v₀ v₁] at hu
            injection hu with heq_u; subst heq_u
            have hv_r_noBor : v_r.hasNoBorrows = Bool.true :=
              Val.hasNoBorrows_of_hasPlainTy (hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append]))
            have hu'_noBor : u'.hasNoBorrows = Bool.true :=
              Val.hasNoBorrows_of_update hplain₀ hv_r_noBor hu'_upd
            have hu_l : (pre ++ [Val.pair v₀ v₁] ++ suf)[pre.length]? = some (Val.pair v₀ v₁) :=
              List.getElem?_append_mid pre suf (Val.pair v₀ v₁)
            have hlook_w_l : Ω₁_l.lookup (.abs A.absId pre.length) = some (Val.pair v₀ v₁) := by
              simp only [State.lookup, hA₁, hvals, hu_l]
            have hlen_l : pre.length < A.vals.length :=
              (List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)).1
            simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
            have hΩ'_r_eq : Ω'_r = Ω₁_l.updateAbsVals A.absId (pre ++ [u', v₁] ++ suf) := by
              subst hupd_abs_r
              rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, List.set_append_pair_fst]
            let h_l := ((Hole.abs A.absId pre.length).step .fst).append vh
            have hlook_step_l : Ω₁_l.lookup ((Hole.abs A.absId pre.length).step .fst) = some v₀ := by
              rw [State.lookup, hlook_w_l]
            have hloan_1l : Ω₁_l.lookup h_l = some (.loanMut ℓ τ) := by
              rw [State.lookup_append hlook_step_l vh, hlook_u]
            have hin_l : h_l.insideAbs = Bool.true := by
              simp [h_l, Hole.insideAbs, Hole.insideAbs_append]
            have hdisj_l : h_l.Disjoint h_borrow :=
              Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
            have hloan_l : Ω_l.lookup h_l = some (.loanMut ℓ τ) := by
              rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
            let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre ++ [.pair u' v₁] ++ suf)
            have hupd₂_l : Ω₁_l.update h_l v_r = some Ω'_l := by
              rw [State.update_append hlook_step_l vh hu'_upd]
              simp only [State.update, hlook_w_l, hA₁, hlen_l, ↓reduceIte, Option.some.injEq, Ω'_l]
              rw [hvals, List.set_append_mid]
            have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre ++ [.pair u' v₁] ++ suf } :=
              State.findAbs?_updateAbsVals_self hA₁ (pre ++ [.pair u' v₁] ++ suf)
            have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
              unfold State.UniqueAbsAt at huniq ⊢
              rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                  State.countP_absId_eq_of_update A.absId hupd₁_l']
              exact huniq
            have hrel' := StateRelM.absDeconstructPair
              (A := { A with vals := pre ++ [.pair u' v₁] ++ suf })
              hA'_l rfl hu'_noBor hplain₁ huniq'_l
            have hΩ'_r_eq' : Ω'_r = Ω'_l.updateAbsVals A.absId (pre ++ [u', v₁] ++ suf) := by
              rw [hΩ'_r_eq, State.updateAbsVals_updateAbsVals]
            rw [← hΩ'_r_eq'] at hrel'
            have huniq_l : h_l.UniqueAbsIn Ω_l := by
              unfold Hole.UniqueAbsIn
              simp only [h_l, Hole.absId?, Hole.absId?_append]
              exact huniq
            have hplain_abs_l : h_l.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
              fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
            exact ⟨Ω'_l,
              Or.inr ⟨Ω₁_l, h_l, h_borrow, ℓ, τ, v_r,
                hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs_l, huniq_l,
                eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
              hrel'⟩
          · by_cases hne_idx₁ : idx = pre.length + 1
            · subst hne_idx₁
              rw [List.getElem?_append_pair_snd pre suf v₀ v₁] at hu
              injection hu with heq_u; subst heq_u
              have hv_r_noBor : v_r.hasNoBorrows = Bool.true :=
                Val.hasNoBorrows_of_hasPlainTy (hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append]))
              have hu'_noBor : u'.hasNoBorrows = Bool.true :=
                Val.hasNoBorrows_of_update hplain₁ hv_r_noBor hu'_upd
              have hu_l : (pre ++ [Val.pair v₀ v₁] ++ suf)[pre.length]? = some (Val.pair v₀ v₁) :=
                List.getElem?_append_mid pre suf (Val.pair v₀ v₁)
              have hlook_w_l : Ω₁_l.lookup (.abs A.absId pre.length) = some (Val.pair v₀ v₁) := by
                simp only [State.lookup, hA₁, hvals, hu_l]
              have hlen_l : pre.length < A.vals.length :=
                (List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)).1
              simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
              have hΩ'_r_eq : Ω'_r = Ω₁_l.updateAbsVals A.absId (pre ++ [v₀, u'] ++ suf) := by
                subst hupd_abs_r
                rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, List.set_append_pair_snd]
              let h_l := ((Hole.abs A.absId pre.length).step .snd).append vh
              have hlook_step_l : Ω₁_l.lookup ((Hole.abs A.absId pre.length).step .snd) = some v₁ := by
                rw [State.lookup, hlook_w_l]
              have hloan_1l : Ω₁_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [State.lookup_append hlook_step_l vh, hlook_u]
              have hin_l : h_l.insideAbs = Bool.true := by
                simp [h_l, Hole.insideAbs, Hole.insideAbs_append]
              have hdisj_l : h_l.Disjoint h_borrow :=
                Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
              have hloan_l : Ω_l.lookup h_l = some (.loanMut ℓ τ) := by
                rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
              let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre ++ [.pair v₀ u'] ++ suf)
              have hupd₂_l : Ω₁_l.update h_l v_r = some Ω'_l := by
                rw [State.update_append hlook_step_l vh hu'_upd]
                simp only [State.update, hlook_w_l, hA₁, hlen_l, ↓reduceIte, Option.some.injEq, Ω'_l]
                rw [hvals, List.set_append_mid]
              have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre ++ [.pair v₀ u'] ++ suf } :=
                State.findAbs?_updateAbsVals_self hA₁ (pre ++ [.pair v₀ u'] ++ suf)
              have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                unfold State.UniqueAbsAt at huniq ⊢
                rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                    State.countP_absId_eq_of_update A.absId hupd₁_l']
                exact huniq
              have hrel' := StateRelM.absDeconstructPair
                (A := { A with vals := pre ++ [.pair v₀ u'] ++ suf })
                hA'_l rfl hplain₀ hu'_noBor huniq'_l
              have hΩ'_r_eq' : Ω'_r = Ω'_l.updateAbsVals A.absId (pre ++ [v₀, u'] ++ suf) := by
                rw [hΩ'_r_eq, State.updateAbsVals_updateAbsVals]
              rw [← hΩ'_r_eq'] at hrel'
              have huniq_l : h_l.UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn
                simp only [h_l, Hole.absId?, Hole.absId?_append]
                exact huniq
              have hplain_abs_l : h_l.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
                fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
              exact ⟨Ω'_l,
                Or.inr ⟨Ω₁_l, h_l, h_borrow, ℓ, τ, v_r,
                  hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs_l, huniq_l,
                  eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
                hrel'⟩
            · let idx_l := if idx < pre.length then idx else idx - 1
              have hu_l : (pre ++ [.pair v₀ v₁] ++ suf)[idx_l]? = some u := by
                rw [← List.getElem?_append_pair_ne pre suf (.pair v₀ v₁) v₀ v₁ idx hne_idx₀ hne_idx₁, hu]
              have hlook_abs_l : Ω₁_l.lookup (.abs A.absId idx_l) = some u := by
                simp only [State.lookup, hA₁, hvals, hu_l]
              have hloan_1l : Ω₁_l.lookup ((Hole.abs A.absId idx_l).append vh) = some (.loanMut ℓ τ) := by
                rw [State.lookup_append hlook_abs_l vh, hlook_u]
              have hdisj_l : ((Hole.abs A.absId idx_l).append vh).Disjoint h_borrow := by
                have hin_l : ((Hole.abs A.absId idx_l).append vh).insideAbs = Bool.true := by
                  simp [Hole.insideAbs, Hole.insideAbs_append]
                exact Hole.Disjoint.of_insideAbs_neq hin_l hnotInAbs
              have hloan_l : Ω_l.lookup ((Hole.abs A.absId idx_l).append vh) = some (.loanMut ℓ τ) := by
                rw [← State.lookup_of_update_disjoint hdisj_l.symm hupd₁_l', hloan_1l]
              have hupd_abs_l : Ω₁_l.update ((Hole.abs A.absId idx_l).append vh) v_r =
                  Ω₁_l.update (.abs A.absId idx_l) u' :=
                State.update_append hlook_abs_l vh hu'_upd
              have hlen_l : idx_l < A.vals.length := by
                have h := List.getElem?_eq_some_iff.mp (hvals ▸ hu_l)
                exact h.1
              have hupd_idx_l : Ω₁_l.update (.abs A.absId idx_l) u' =
                  some (Ω₁_l.updateAbsVals A.absId (A.vals.set idx_l u')) := by
                simp only [State.update, hA₁, hlen_l, ↓reduceIte]
              obtain ⟨pre', suf', hset_w, hset_v⟩ := List.set_append_pair_ne pre suf (.pair v₀ v₁) v₀ v₁ u' idx hne_idx₀ hne_idx₁
              let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre' ++ [.pair v₀ v₁] ++ suf')
              have hupd₂_l : Ω₁_l.update ((Hole.abs A.absId idx_l).append vh) v_r = some Ω'_l := by
                rw [hupd_abs_l, hupd_idx_l]
                simp only [Option.some.injEq, Ω'_l]
                rw [hvals, hset_w]
              simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
              have hΩ'_r_eq : Ω'_r = Ω'_l.updateAbsVals A.absId (pre' ++ [v₀, v₁] ++ suf') := by
                subst hupd_abs_r
                rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals]
                rw [hset_v]
              have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre' ++ [.pair v₀ v₁] ++ suf' } :=
                State.findAbs?_updateAbsVals_self hA₁ (pre' ++ [.pair v₀ v₁] ++ suf')
              have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
                unfold State.UniqueAbsAt at huniq ⊢
                rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                    State.countP_absId_eq_of_update A.absId hupd₁_l']
                exact huniq
              have hrel' := StateRelM.absDeconstructPair (A := { A with vals := pre' ++ [.pair v₀ v₁] ++ suf' })
                hA'_l rfl hplain₀ hplain₁ huniq'_l
              rw [← hΩ'_r_eq] at hrel'
              have huniq_l : ((Hole.abs A.absId idx_l).append vh).UniqueAbsIn Ω_l := by
                unfold Hole.UniqueAbsIn
                simp only [Hole.absId?, Hole.absId?_append]
                exact huniq
              have hplain_abs_l : ((Hole.abs A.absId idx_l).append vh).insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true :=
                fun _ => hplain_abs (by simp [Hole.insideAbs, Hole.insideAbs_append])
              exact ⟨Ω'_l,
                Or.inr ⟨Ω₁_l, (Hole.abs A.absId idx_l).append vh, h_borrow, ℓ, τ, v_r,
                  hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs_l, huniq_l,
                  eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
                hrel'⟩
    · have hne_loan : h_loan.absId? ≠ some A.absId := hloan_in_A
      have hne_bor : h_borrow.absId? ≠ some A.absId := by
        rw [Hole.absId?_eq_none_of_insideAbs_false hnotInAbs]; intro hc; cases hc
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [hΩ₁_r_eq] at hloan_1r
        rw [← State.lookup_updateAbsVals_ne_absId hne_loan, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      have hupd₂_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ [v₀, v₁] ++ suf) hne_loan hupd₂_l
      rw [← hΩ₁_r_eq, hupd₂] at hupd₂_r'
      injection hupd₂_r' with h'_eq; subst h'_eq
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [← State.lookup_of_update_disjoint hdisj.symm hupd₁_l', hloan_1l]
      have hA'_l : Ω'_l.findAbs? A.absId = some A := by
        have hne_root : h_loan.root.absId? ≠ some A.absId := by
          rwa [← Hole.absId?_eq_root_absId?]
        rw [State.findAbs?_of_update_ne_root_absId hne_root hupd₂_l]
        have hne_bor_root : h_borrow.root.absId? ≠ some A.absId :=
          Hole.root_absId?_ne_some_of_not_insideAbs hnotInAbs A.absId
        rw [State.findAbs?_of_update_ne_root_absId hne_bor_root hupd₁_l']
        exact hA
      have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
        unfold State.UniqueAbsAt at huniq ⊢
        rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
            State.countP_absId_eq_of_update A.absId hupd₁_l']
        exact huniq
      have hrel' := StateRelM.absDeconstructPair hA'_l hvals hplain₀ hplain₁ huniq'_l
      have huniq_l : h_loan.UniqueAbsIn Ω_l := by
        unfold Hole.UniqueAbsIn at huniq_loan ⊢
        cases habs : h_loan.absId? with
        | none => trivial
        | some a =>
          rw [habs] at huniq_loan
          dsimp only at huniq_loan ⊢
          rwa [State.uniqueAbsAt_updateAbsVals] at huniq_loan
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs, huniq_l,
          eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
        hrel'⟩

theorem Val.update_loanShr_is_loanShr (ℓ : Loan) (w : Val) (vh : ValHole) (z : Val) {v' : Val}
    (hupd : (Val.loanShr ℓ w).update vh z = some v') (hne : vh ≠ .here) :
    ∃ w', v' = Val.loanShr ℓ w' := by
  induction vh generalizing z v' with
  | here => contradiction
  | step vh' δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here => simp [Val.lookup] at heq
      | step _ _ => exact ih _ hupd (by intro h; cases h)
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here => simp [Val.lookup] at heq
      | step _ _ => exact ih _ hupd (by intro h; cases h)
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here => simp [Val.lookup] at heq
      | step _ _ => exact ih _ hupd (by intro h; cases h)
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here => simp [Val.lookup] at heq
      | step _ _ => exact ih _ hupd (by intro h; cases h)
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here => simp [Val.lookup] at heq
      | step _ _ => exact ih _ hupd (by intro h; cases h)
    · split at hupd <;> try contradiction
      rename_i heq
      cases vh' with
      | here =>
        simp [Val.lookup] at heq
        obtain ⟨rfl, -⟩ := heq
        simp [Val.update] at hupd
        subst hupd
        exact ⟨_, rfl⟩
      | step _ _ => exact ih _ hupd (by intro h; cases h)

theorem loanShr_mem_set_of_mem {vals : List Val} {ℓ : Loan} {v : Val}
    (hmem : Val.loanShr ℓ v ∈ vals) {idx : Nat} {u u' : Val}
    (hget : vals[idx]? = some u)
    (hshr : ∀ ℓ' w, u = Val.loanShr ℓ' w → ∃ w', u' = Val.loanShr ℓ' w') :
    ∃ v_star, Val.loanShr ℓ v_star ∈ vals.set idx u' := by
  have hlt : idx < vals.length := by
    cases h : vals[idx]? with
    | none => rw [h] at hget; contradiction
    | some _ => exact List.getElem?_eq_some_iff.mp h |>.1
  have hlt_set : idx < (vals.set idx u').length := by simpa using hlt
  by_cases heq : u = Val.loanShr ℓ v
  · obtain ⟨w', hw'⟩ := hshr ℓ v heq
    subst hw'
    refine ⟨w', ?_⟩
    rw [List.mem_iff_getElem]
    exact ⟨idx, hlt_set, List.getElem_set_self hlt_set⟩
  · obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem
    by_cases hkid : idx = k
    · subst hkid
      have : vals[idx]? = some (Val.loanShr ℓ v) := by simp [List.getElem?_eq_getElem hk_lt, hk_eq]
      rw [hget] at this
      injection this with this
      contradiction
    · refine ⟨v, ?_⟩
      rw [List.mem_iff_getElem]
      have hk_lt_set : k < (vals.set idx u').length := by simpa using hk_lt
      refine ⟨k, hk_lt_set, ?_⟩
      rw [List.getElem_set_ne hkid hk_lt_set]
      exact hk_eq

theorem list_set_middle_left {α : Type} (pre suf : List α) (x : α) (idx : Nat) (u' : α) (hlt : idx < pre.length) :
    (pre ++ [x] ++ suf)[idx]? = pre[idx]? ∧
    (pre ++ [x] ++ suf).set idx u' = (pre.set idx u') ++ [x] ++ suf ∧
    idx < (pre ++ [x] ++ suf).length ∧
    (pre ++ suf).set idx u' = pre.set idx u' ++ suf := by
  have : pre ++ [x] ++ suf = pre ++ ([x] ++ suf) := by simp
  have hget : (pre ++ [x] ++ suf)[idx]? = pre[idx]? := by rw [this, List.getElem?_append_left hlt]
  have hset : (pre ++ [x] ++ suf).set idx u' = (pre.set idx u') ++ [x] ++ suf := by
    rw [this, List.set_append_left _ _ hlt]
    simp
  refine ⟨hget, hset, by simp only [List.length_append, List.length_singleton]; omega, List.set_append_left _ _ hlt⟩

theorem list_set_middle_right {α : Type} (pre suf : List α) (x : α) (idx : Nat) (u' : α) (hle : pre.length ≤ idx)
    (hlt : idx - pre.length < suf.length) :
    (pre ++ [x] ++ suf)[idx + 1]? = suf[idx - pre.length]? ∧
    (pre ++ [x] ++ suf).set (idx + 1) u' = pre ++ [x] ++ (suf.set (idx - pre.length) u') ∧
    idx + 1 < (pre ++ [x] ++ suf).length ∧
    (pre ++ suf).set idx u' = pre ++ (suf.set (idx - pre.length) u') := by
  have : pre ++ [x] ++ suf = pre ++ ([x] ++ suf) := by simp
  have hget : (pre ++ [x] ++ suf)[idx + 1]? = suf[idx - pre.length]? := by
    rw [this, List.getElem?_append_right (by omega)]
    have : idx + 1 - pre.length = (idx - pre.length) + 1 := by omega
    rw [this]
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
  have hset : (pre ++ [x] ++ suf).set (idx + 1) u' = pre ++ [x] ++ (suf.set (idx - pre.length) u') := by
    rw [this, List.set_append_right _ _ (by omega)]
    have : idx + 1 - pre.length = (idx - pre.length) + 1 := by omega
    rw [this]
    simp only [List.cons_append, List.nil_append, List.set_cons_succ]
    simp
  refine ⟨hget, hset, by simp only [List.length_append, List.length_singleton]; omega, List.set_append_right _ _ hle⟩

theorem MergeAbs.exists_index_and_update {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A)
    {idx : Nat} {u : Val} (hget : A.vals[idx]? = some u) (u' : Val)
    (hshr : ∀ ℓ v, u = Val.loanShr ℓ v → ∃ v', u' = Val.loanShr ℓ v') :
    (∃ idx₀, idx₀ < A₀.vals.length ∧ A₀.vals[idx₀]? = some u ∧
      MergeAbs { A₀ with vals := A₀.vals.set idx₀ u' } A₁ { A with vals := A.vals.set idx u' }) ∨
    (∃ idx₁, idx₁ < A₁.vals.length ∧ A₁.vals[idx₁]? = some u ∧
      MergeAbs A₀ { A₁ with vals := A₁.vals.set idx₁ u' } { A with vals := A.vals.set idx u' }) := by
  induction h generalizing idx with
  | union B₀ B₁ absId =>
    simp only at hget
    by_cases hlt : idx < B₀.vals.length
    · left
      refine ⟨idx, hlt, by rw [List.getElem?_append_left hlt] at hget; exact hget, ?_⟩
      rw [List.set_append_left idx u' hlt]
      exact MergeAbs.union { B₀ with vals := B₀.vals.set idx u' } B₁ absId
    · right
      have hle : B₀.vals.length ≤ idx := by omega
      have hget₁ : B₁.vals[idx - B₀.vals.length]? = some u := by
        rw [List.getElem?_append_right hle] at hget; exact hget
      have hlt₁ : idx - B₀.vals.length < B₁.vals.length := by
        cases h : B₁.vals[idx - B₀.vals.length]? with
        | none => rw [h] at hget₁; contradiction
        | some _ => exact List.getElem?_eq_some_iff.mp h |>.1
      refine ⟨idx - B₀.vals.length, hlt₁, hget₁, ?_⟩
      rw [List.set_append_right idx u' hle]
      exact MergeAbs.union B₀ { B₁ with vals := B₁.vals.set (idx - B₀.vals.length) u' } absId
  | @mutCancel B₀ B₁ B ℓ τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ hmerge ih =>
    rcases ih hget with ⟨idx₀, hlt₀, hget₀, hmerge'⟩ | ⟨idx₁, hlt₁, hget₁, hmerge'⟩
    · left
      by_cases hpre₀ : idx₀ < pre₀.length
      · obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_left pre₀ suf₀ (Val.loanMut ℓ τ) idx₀ u' hpre₀
        rw [List.getElem?_append_left hpre₀] at hget₀
        refine ⟨idx₀, by rw [hvals₀]; exact hlt', by rw [hvals₀, hget', hget₀], ?_⟩
        rw [hvals₀, hset']
        exact MergeAbs.mutCancel rfl hvals₁ (by rw [← hset_eq]; exact hmerge')
      · have hle₀ : pre₀.length ≤ idx₀ := by omega
        have hlt_suf : idx₀ - pre₀.length < suf₀.length := by
          have : idx₀ < pre₀.length + suf₀.length := by simpa using hlt₀
          omega
        obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_right pre₀ suf₀ (Val.loanMut ℓ τ) idx₀ u' hle₀ hlt_suf
        rw [List.getElem?_append_right hle₀] at hget₀
        refine ⟨idx₀ + 1, by rw [hvals₀]; exact hlt', by rw [hvals₀, hget', hget₀], ?_⟩
        rw [hvals₀, hset']
        exact MergeAbs.mutCancel rfl hvals₁ (by rw [← hset_eq]; exact hmerge')
    · right
      by_cases hpre₁ : idx₁ < pre₁.length
      · obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_left pre₁ suf₁ (Val.borrowMut ℓ (.ignored τ)) idx₁ u' hpre₁
        rw [List.getElem?_append_left hpre₁] at hget₁
        refine ⟨idx₁, by rw [hvals₁]; exact hlt', by rw [hvals₁, hget', hget₁], ?_⟩
        rw [hvals₁, hset']
        exact MergeAbs.mutCancel hvals₀ rfl (by rw [← hset_eq]; exact hmerge')
      · have hle₁ : pre₁.length ≤ idx₁ := by omega
        have hlt_suf : idx₁ - pre₁.length < suf₁.length := by
          have : idx₁ < pre₁.length + suf₁.length := by simpa using hlt₁
          omega
        obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_right pre₁ suf₁ (Val.borrowMut ℓ (.ignored τ)) idx₁ u' hle₁ hlt_suf
        rw [List.getElem?_append_right hle₁] at hget₁
        refine ⟨idx₁ + 1, by rw [hvals₁]; exact hlt', by rw [hvals₁, hget', hget₁], ?_⟩
        rw [hvals₁, hset']
        exact MergeAbs.mutCancel hvals₀ rfl (by rw [← hset_eq]; exact hmerge')
  | @sharedCancel B₀ B₁ B ℓ τ v pre₁ suf₁ hloan hvals₁ hmerge ih =>
    rcases ih hget with ⟨idx₀, hlt₀, hget₀, hmerge'⟩ | ⟨idx₁, hlt₁, hget₁, hmerge'⟩
    · left
      refine ⟨idx₀, hlt₀, hget₀, ?_⟩
      obtain ⟨v_star, hv_star⟩ := loanShr_mem_set_of_mem hloan hget₀ hshr
      exact MergeAbs.sharedCancel hv_star hvals₁ hmerge'
    · right
      by_cases hpre₁ : idx₁ < pre₁.length
      · obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_left pre₁ suf₁ (Val.borrowShr ℓ τ) idx₁ u' hpre₁
        rw [List.getElem?_append_left hpre₁] at hget₁
        refine ⟨idx₁, by rw [hvals₁]; exact hlt', by rw [hvals₁, hget', hget₁], ?_⟩
        rw [hvals₁, hset']
        exact MergeAbs.sharedCancel hloan rfl (by rw [← hset_eq]; exact hmerge')
      · have hle₁ : pre₁.length ≤ idx₁ := by omega
        have hlt_suf : idx₁ - pre₁.length < suf₁.length := by
          have : idx₁ < pre₁.length + suf₁.length := by simpa using hlt₁
          omega
        obtain ⟨hget', hset', hlt', hset_eq⟩ := list_set_middle_right pre₁ suf₁ (Val.borrowShr ℓ τ) idx₁ u' hle₁ hlt_suf
        rw [List.getElem?_append_right hle₁] at hget₁
        refine ⟨idx₁ + 1, by rw [hvals₁]; exact hlt', by rw [hvals₁, hget', hget₁], ?_⟩
        rw [hvals₁, hset']
        exact MergeAbs.sharedCancel hloan rfl (by rw [← hset_eq]; exact hmerge')

private theorem Val.countLoanMut_zero_of_isPlainVal {v : Val} (hp : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih =>
    simp only [Val.isPlainVal] at hp
    exact ih hp
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.countLoanMut, ih₀ hp.1, ih₁ hp.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem Val.treeSum_zero_of_isPlainVal {v : Val} (hp : v.isPlainVal = Bool.true)
    {f : Val → Nat} (hlit : ∀ l, f (.lit l) = 0) (hsym : ∀ σ τ, f (.sym σ τ) = 0) :
    v.treeSum f = 0 := by
  induction v with
  | lit l => exact hlit l
  | sym σ τ => exact hsym σ τ
  | left v _ ih | right v _ ih =>
    simp only [Val.isPlainVal] at hp
    simpa [Val.treeSum] using ih hp
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    simp [Val.treeSum, ih₀ hp.1, ih₁ hp.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp

private theorem Val.plain_update_loanMut_preserves {u v_r u' : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hlook : u.lookup vh = some (.loanMut ℓ τ))
    (hupd : u.update vh v_r = some u')
    (hplain : v_r.isPlainVal = Bool.true) :
    (∀ ℓ', u'.containsBorrowShrRes ℓ' = u.containsBorrowShrRes ℓ') ∧
    (∀ ℓ', ℓ' ≠ ℓ → u'.containsLoanMut ℓ' = u.containsLoanMut ℓ') ∧
    (∀ ℓ', ℓ' ≠ ℓ → u'.containsLoan ℓ' = u.containsLoan ℓ') := by
  refine ⟨fun ℓ' => ?_, fun ℓ' hne => ?_, fun ℓ' hne => ?_⟩
  · have hsum := Val.treeSum_update_add (fBorShrRes ℓ') hlook hupd
    have hz : v_r.treeSum (fBorShrRes ℓ') = 0 :=
      Val.treeSum_zero_of_isPlainVal hplain (fun _ => rfl) (fun _ _ => rfl)
    have heq : u'.treeSum (fBorShrRes ℓ') = u.treeSum (fBorShrRes ℓ') := by
      simp [Val.treeSum, fBorShrRes, hz] at hsum; omega
    exact Bool.eq_iff_iff.mpr (by
      rw [Val.containsBorrowShrRes_iff_treeSum_pos, Val.containsBorrowShrRes_iff_treeSum_pos, heq])
  · have hsum := Val.treeSum_update_add (fLoanMut ℓ') hlook hupd
    have hz : v_r.treeSum (fLoanMut ℓ') = 0 :=
      Val.treeSum_zero_of_isPlainVal hplain (fun _ => rfl) (fun _ _ => rfl)
    have hfalse : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
    have heq : u'.treeSum (fLoanMut ℓ') = u.treeSum (fLoanMut ℓ') := by
      simp [Val.treeSum, fLoanMut, hfalse, hz] at hsum; omega
    exact Bool.eq_iff_iff.mpr (by
      rw [Val.containsLoanMut_iff_treeSum_pos, Val.containsLoanMut_iff_treeSum_pos, heq])
  · have hsum := Val.treeSum_update_add (fLoanAny ℓ') hlook hupd
    have hz : v_r.treeSum (fLoanAny ℓ') = 0 :=
      Val.treeSum_zero_of_isPlainVal hplain (fun _ => rfl) (fun _ _ => rfl)
    have hfalse : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
    have heq : u'.treeSum (fLoanAny ℓ') = u.treeSum (fLoanAny ℓ') := by
      simp [Val.treeSum, fLoanAny, hfalse, hz] at hsum; omega
    exact Bool.eq_iff_iff.mpr (by
      rw [Val.containsLoan_iff_treeSum_fLoanAny, Val.containsLoan_iff_treeSum_fLoanAny, heq])

private theorem endMutBorrow_comm_mergeAbs_eq
    {Ω_l Ω₁_r Ω'_r : State} {A₀ A₁ A : RegionAbs}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val}
    (hΩ_l : Ω_l.WF)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
    (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId)
    (hmerge : MergeAbs A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ' : Loan,
      A₁.containsBorrowShrRes ℓ' = Bool.true → A.containsBorrowShrRes ℓ' = Bool.false →
        ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ')
    (hnoDupMut : ∀ ℓ' : Loan,
      A₀.containsLoanMut ℓ' = Bool.true → A.containsLoanMut ℓ' = Bool.false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ' ∧ A.containsLoan ℓ' = Bool.false)
    (hloan : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_v : v_r.hasPlainTy τ = Bool.true)
    (heq_A : h_loan.absId? = some A.absId)
    (hty : EqUpToRegions (stateValTy (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) v_r) τ) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 1 Ω'_l Ω'_r := by
  let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
  have hbor_rem : Ω_rem.lookup h_borrow = some (.borrowMut ℓ v_r) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hnotInAbs, hbor]
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hnotInAbs, hbor]
  have hne_bor_A₁ : h_borrow.root.absId? ≠ some A₁.absId := by
    intro hc; rw [← Hole.absId?_eq_root_absId?, Hole.absId?_eq_none_of_insideAbs_false hnotInAbs] at hc; cases hc
  have hne_bor_A₀ : h_borrow.root.absId? ≠ some A₀.absId := by
    intro hc; rw [← Hole.absId?_eq_root_absId?, Hole.absId?_eq_none_of_insideAbs_false hnotInAbs] at hc; cases hc
  have hne_bor_A : ∀ B ∈ [A], h_borrow.absId? ≠ some B.absId := by
    intro B hB; simp only [List.mem_singleton] at hB; subst hB
    rw [Hole.absId?_eq_none_of_insideAbs_false hnotInAbs]; intro hc; cases hc
  obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
  have hu1_abs : Ω₁_l.abs = Ω_l.abs :=
    (State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotInAbs hupd₁_l).2
  have hupd₁_rem₀ := State.update_removeAbs_ne_root hne_bor_A₀ hupd₁_l
  have hupd₁_rem₁ := State.update_removeAbs_ne_root hne_bor_A₁ hupd₁_rem₀
  have hΩ₁_r : (Ω_rem.pushAbs A).update h_borrow (.bot (.refMut 0 v_r.ty)) =
      (Ω_rem.update h_borrow (.bot (.refMut 0 v_r.ty))).map (·.pushAbs A) :=
    State.update_pushAbsList_of_ne_absId (As := [A]) hne_bor_A
  rw [hupd₁_rem₁, Option.map_some, hupd₁] at hΩ₁_r
  injection hΩ₁_r with hΩ₁_r_eq; subst hΩ₁_r_eq
  let Ω₁_rem := (Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId
  have hfreshAbs₁ : Ω₁_rem.FreshAbsId A.absId := by
    intro ⟨B, hB, hid⟩
    simp only [Ω₁_rem, State.removeAbs, hu1_abs] at hB
    exact hfreshAbs ⟨B, hB, hid⟩
  have hnoShr₁ : ∀ ℓ', ¬ Ω_rem.containsLoanShr ℓ' → ¬ Ω₁_rem.containsLoanShr ℓ' := by
    intro ℓ' hno0
    have hv_ls : v_r.countLoanShr ℓ' = 0 := Val.countLoanShr_of_canEndMutBor hvalid ℓ'
    have hz0 : IsZeroOf (Val.countLoanShr ℓ') Ω_rem := isZeroOf_countLoanShr_iff.mpr hno0
    have hz₁ : IsZeroOf (Val.countLoanShr ℓ') Ω₁_rem :=
      (IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ') hbor_rem hupd₁_rem₁
        (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs) (by simp [Val.countLoanShr, hv_ls])).mpr hz0
    exact isZeroOf_countLoanShr_iff.mp hz₁
  rcases State.decompose_lookup hloan with
    ⟨id, v₀, vh, rfl, _, _⟩ | ⟨absId', idx, A_found, u, vh, rfl, hfind_A, hu, hu_look⟩
  · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq_A; cases heq_A
  · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq_A
    simp only [Hole.root, HoleRoot.absId?, Option.some.injEq] at heq_A
    subst heq_A
    rw [State.findAbs?_pushAbs_self hfreshAbs] at hfind_A
    injection hfind_A with hA_eq; subst hA_eq
    obtain ⟨u', hu'_upd, _⟩ := Val.update_lookup_self u vh hu_look v_r
    let A' : RegionAbs := { A with vals := A.vals.set idx u' }
    have hfind₁_r : (Ω₁_rem.pushAbs A).findAbs? A.absId = some A :=
      State.findAbs?_pushAbs_self hfreshAbs₁
    have hlook₁_r : (Ω₁_rem.pushAbs A).lookup (.abs A.absId idx) = some u := by
      simp [State.lookup, hfind₁_r, hu]
    have hlt_r : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hu).1
    rw [State.update_append hlook₁_r vh hu'_upd] at hupd₂
    simp only [State.update, hfind₁_r, hlt_r, ↓reduceIte,
      State.updateAbsVals_pushAbs_self_local A _ hfreshAbs₁, Option.some.injEq] at hupd₂
    subst hupd₂
    have hshr : ∀ ℓ_s w, u = Val.loanShr ℓ_s w → ∃ w', u' = Val.loanShr ℓ_s w' := by
      intro ℓ_s w heq_u; subst heq_u
      have hne_here : vh ≠ .here := by intro hc; subst hc; cases hu_look
      exact Val.update_loanShr_is_loanShr ℓ_s w vh v_r hu'_upd hne_here
    have hpres := Val.plain_update_loanMut_preserves hu_look hu'_upd (Val.isPlainVal_of_hasPlainTy hplain_v)
    have hA₀_1 : Ω₁_l.findAbs? A₀.absId = some A₀ := by simp only [State.findAbs?, hu1_abs]; exact hA₀
    have hA₁_1 : Ω₁_l.findAbs? A₁.absId = some A₁ := by simp only [State.findAbs?, hu1_abs]; exact hA₁
    have hv_lm : v_r.countLoanMut ℓ = 0 :=
      Val.countLoanMut_zero_of_isPlainVal (Val.isPlainVal_of_hasPlainTy hplain_v) ℓ
    have hle_abs : absSumCnt (Val.countLoanMut ℓ) Ω₁_l.abs ≤ 1 := by
      rw [hu1_abs]; exact (hΩ_l.uniqueLoanMut ℓ).2.2.1
    rcases MergeAbs.exists_index_and_update hmerge hu u' hshr with
      ⟨idx₀, hlt₀, hget₀, hmerge'⟩ | ⟨idx₁, hlt₁, hget₁, hmerge'⟩
    · let A₀' : RegionAbs := { A₀ with vals := A₀.vals.set idx₀ u' }
      let h_loan_l := (Hole.abs A₀.absId idx₀).append vh
      have hlook₀_l : Ω_l.lookup (.abs A₀.absId idx₀) = some u := by simp [State.lookup, hA₀, hget₀]
      have hloan_l : Ω_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
        rw [State.lookup_append hlook₀_l vh, hu_look]
      have hlook₀_1l : Ω₁_l.lookup (.abs A₀.absId idx₀) = some u := by simp [State.lookup, hA₀_1, hget₀]
      have hloan_1l : Ω₁_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
        rw [State.lookup_append hlook₀_1l vh, hu_look]
      let Ω'_l := Ω₁_l.updateAbsVals A₀.absId (A₀.vals.set idx₀ u')
      have hupd₂_l : Ω₁_l.update h_loan_l v_r = some Ω'_l := by
        rw [State.update_append hlook₀_1l vh hu'_upd]
        simp [State.update, hA₀_1, hlt₀, Ω'_l]
      have huniq_l : h_loan_l.UniqueAbsIn Ω_l := hΩ_l.allUniqueAbs.uniqueAbsIn h_loan_l
      have huniq_1l : h_loan_l.UniqueAbsIn Ω₁_l := by
        unfold Hole.UniqueAbsIn State.UniqueAbsAt at huniq_l ⊢; rwa [hu1_abs]
      have hin_l : h_loan_l.insideAbs = Bool.true := by simp [h_loan_l, Hole.insideAbs, Hole.insideAbs_append]
      obtain ⟨_, hbal⟩ := state_update_hole_balance (valStepAdditive_countLoanMut ℓ).toHoleAdditive hloan_1l hupd₂_l huniq_1l
      have habs_z : absSumCnt (Val.countLoanMut ℓ) Ω'_l.abs = 0 := by
        have hb := (hbal hin_l).2.2
        simp [Val.countLoanMut, hv_lm] at hb; omega
      have hA₀' : Ω'_l.findAbs? A₀'.absId = some A₀' :=
        State.findAbs?_updateAbsVals_self hA₀_1 (A₀.vals.set idx₀ u')
      have hA₁' : Ω'_l.findAbs? A₁.absId = some A₁ := by
        rw [State.findAbs?_updateAbsVals_ne Ω₁_l hne.symm]; exact hA₁_1
      have huniq₀' : Ω'_l.UniqueAbsAt A₀'.absId := by
        unfold State.UniqueAbsAt at huniq₀ ⊢
        rw [State.countP_absId_eq_of_update A₀.absId hupd₂_l, State.countP_absId_eq_of_update A₀.absId hupd₁_l]
        exact huniq₀
      have huniq₁' : Ω'_l.UniqueAbsAt A₁.absId := by
        unfold State.UniqueAbsAt at huniq₁ ⊢
        rw [State.countP_absId_eq_of_update A₁.absId hupd₂_l, State.countP_absId_eq_of_update A₁.absId hupd₁_l]
        exact huniq₁
      have hrem_eq : (Ω'_l.removeAbs A₀'.absId).removeAbs A₁.absId = Ω₁_rem := by
        dsimp only [Ω'_l, A₀', Ω₁_rem]
        rw [State.removeAbs_updateAbsVals_self]
      have hnoDupShr' : ∀ ℓ' : Loan,
          A₁.containsBorrowShrRes ℓ' = Bool.true → A'.containsBorrowShrRes ℓ' = Bool.false →
            ¬ ((Ω'_l.removeAbs A₀'.absId).removeAbs A₁.absId).containsLoanShr ℓ' := by
        intro ℓ' h1 h2
        rw [hrem_eq]
        have h2' : A.containsBorrowShrRes ℓ' = Bool.false := by
          simpa [RegionAbs.containsBorrowShrRes, A', List.any_set_eq_of_eq hu _ (hpres.1 ℓ')] using h2
        exact hnoShr₁ ℓ' (hnoDupShr ℓ' h1 h2')
      have hnoDupMut' : ∀ ℓ' : Loan,
          A₀'.containsLoanMut ℓ' = Bool.true → A'.containsLoanMut ℓ' = Bool.false →
            ((Ω'_l.removeAbs A₀'.absId).removeAbs A₁.absId).FreshLoan ℓ' ∧ A'.containsLoan ℓ' = Bool.false := by
        intro ℓ' h1 h2
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ
          have hpos := RegionAbs.containsLoanMut_iff_countLoanMut_pos.mp h1
          have hfind_le := absSumCnt_removeAbs_add_of_find (Val.countLoanMut ℓ') (As := Ω'_l.abs) hA₀'
          change _ + A₀'.countLoanMut ℓ' ≤ _ at hfind_le
          omega
        · rw [hrem_eq]
          have h1' : A₀.containsLoanMut ℓ' = Bool.true := by
            simpa [RegionAbs.containsLoanMut, A₀', List.any_set_eq_of_eq hget₀ _ (hpres.2.1 ℓ' hℓ)] using h1
          have h2' : A.containsLoanMut ℓ' = Bool.false := by
            simpa [RegionAbs.containsLoanMut, A', List.any_set_eq_of_eq hu _ (hpres.2.1 ℓ' hℓ)] using h2
          obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ' h1' h2'
          have hA'_c : A'.containsLoan ℓ' = Bool.false := by
            simpa [RegionAbs.containsLoan, A', List.any_set_eq_of_eq hu _ (hpres.2.2 ℓ' hℓ)] using hA_c
          exact ⟨State.FreshLoan.of_update hf0 hupd₁_rem₁ rfl, hA'_c⟩
      have hrel' := StateRelM.mergeAbs hA₀' hA₁' hne hmerge' huniq₀' huniq₁' (hrem_eq.symm ▸ hfreshAbs₁) hnoDupShr' hnoDupMut'
      rw [hrem_eq] at hrel'
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_loan_l, h_borrow, ℓ, τ, v_r,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, (fun _ => hplain_v), huniq_l, hty⟩,
        hrel'⟩
    · let A₁' : RegionAbs := { A₁ with vals := A₁.vals.set idx₁ u' }
      let h_loan_l := (Hole.abs A₁.absId idx₁).append vh
      have hlook₁_l : Ω_l.lookup (.abs A₁.absId idx₁) = some u := by simp [State.lookup, hA₁, hget₁]
      have hloan_l : Ω_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
        rw [State.lookup_append hlook₁_l vh, hu_look]
      have hlook₁_1l : Ω₁_l.lookup (.abs A₁.absId idx₁) = some u := by simp [State.lookup, hA₁_1, hget₁]
      have hloan_1l : Ω₁_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
        rw [State.lookup_append hlook₁_1l vh, hu_look]
      let Ω'_l := Ω₁_l.updateAbsVals A₁.absId (A₁.vals.set idx₁ u')
      have hupd₂_l : Ω₁_l.update h_loan_l v_r = some Ω'_l := by
        rw [State.update_append hlook₁_1l vh hu'_upd]
        simp [State.update, hA₁_1, hlt₁, Ω'_l]
      have huniq_l : h_loan_l.UniqueAbsIn Ω_l := hΩ_l.allUniqueAbs.uniqueAbsIn h_loan_l
      have huniq_1l : h_loan_l.UniqueAbsIn Ω₁_l := by
        unfold Hole.UniqueAbsIn State.UniqueAbsAt at huniq_l ⊢; rwa [hu1_abs]
      have hin_l : h_loan_l.insideAbs = Bool.true := by simp [h_loan_l, Hole.insideAbs, Hole.insideAbs_append]
      obtain ⟨_, hbal⟩ := state_update_hole_balance (valStepAdditive_countLoanMut ℓ).toHoleAdditive hloan_1l hupd₂_l huniq_1l
      have habs_z : absSumCnt (Val.countLoanMut ℓ) Ω'_l.abs = 0 := by
        have hb := (hbal hin_l).2.2
        simp [Val.countLoanMut, hv_lm] at hb; omega
      have hA₀' : Ω'_l.findAbs? A₀.absId = some A₀ := by
        rw [State.findAbs?_updateAbsVals_ne Ω₁_l hne]; exact hA₀_1
      have hA₁' : Ω'_l.findAbs? A₁'.absId = some A₁' :=
        State.findAbs?_updateAbsVals_self hA₁_1 (A₁.vals.set idx₁ u')
      have huniq₀' : Ω'_l.UniqueAbsAt A₀.absId := by
        unfold State.UniqueAbsAt at huniq₀ ⊢
        rw [State.countP_absId_eq_of_update A₀.absId hupd₂_l, State.countP_absId_eq_of_update A₀.absId hupd₁_l]
        exact huniq₀
      have huniq₁' : Ω'_l.UniqueAbsAt A₁'.absId := by
        unfold State.UniqueAbsAt at huniq₁ ⊢
        rw [State.countP_absId_eq_of_update A₁.absId hupd₂_l, State.countP_absId_eq_of_update A₁.absId hupd₁_l]
        exact huniq₁
      have hrem_eq : (Ω'_l.removeAbs A₀.absId).removeAbs A₁'.absId = Ω₁_rem := by
        dsimp only [Ω'_l, A₁', Ω₁_rem]
        rw [State.removeAbs_updateAbsVals_ne Ω₁_l hne.symm, State.removeAbs_updateAbsVals_self]
      have hnoDupShr' : ∀ ℓ' : Loan,
          A₁'.containsBorrowShrRes ℓ' = Bool.true → A'.containsBorrowShrRes ℓ' = Bool.false →
            ¬ ((Ω'_l.removeAbs A₀.absId).removeAbs A₁'.absId).containsLoanShr ℓ' := by
        intro ℓ' h1 h2
        rw [hrem_eq]
        have h1' : A₁.containsBorrowShrRes ℓ' = Bool.true := by
          simpa [RegionAbs.containsBorrowShrRes, A₁', List.any_set_eq_of_eq hget₁ _ (hpres.1 ℓ')] using h1
        have h2' : A.containsBorrowShrRes ℓ' = Bool.false := by
          simpa [RegionAbs.containsBorrowShrRes, A', List.any_set_eq_of_eq hu _ (hpres.1 ℓ')] using h2
        exact hnoShr₁ ℓ' (hnoDupShr ℓ' h1' h2')
      have hnoDupMut' : ∀ ℓ' : Loan,
          A₀.containsLoanMut ℓ' = Bool.true → A'.containsLoanMut ℓ' = Bool.false →
            ((Ω'_l.removeAbs A₀.absId).removeAbs A₁'.absId).FreshLoan ℓ' ∧ A'.containsLoan ℓ' = Bool.false := by
        intro ℓ' h1 h2
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ
          have hpos := RegionAbs.containsLoanMut_iff_countLoanMut_pos.mp h1
          have hfind_le := absSumCnt_removeAbs_add_of_find (Val.countLoanMut ℓ') (As := Ω'_l.abs) hA₀'
          change _ + A₀.countLoanMut ℓ' ≤ _ at hfind_le
          omega
        · rw [hrem_eq]
          have h2' : A.containsLoanMut ℓ' = Bool.false := by
            simpa [RegionAbs.containsLoanMut, A', List.any_set_eq_of_eq hu _ (hpres.2.1 ℓ' hℓ)] using h2
          obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ' h1 h2'
          have hA'_c : A'.containsLoan ℓ' = Bool.false := by
            simpa [RegionAbs.containsLoan, A', List.any_set_eq_of_eq hu _ (hpres.2.2 ℓ' hℓ)] using hA_c
          exact ⟨State.FreshLoan.of_update hf0 hupd₁_rem₁ rfl, hA'_c⟩
      have hrel' := StateRelM.mergeAbs hA₀' hA₁' hne hmerge' huniq₀' huniq₁' (hrem_eq.symm ▸ hfreshAbs₁) hnoDupShr' hnoDupMut'
      rw [hrem_eq] at hrel'
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_loan_l, h_borrow, ℓ, τ, v_r,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, (fun _ => hplain_v), huniq_l, hty⟩,
        hrel'⟩

private theorem Val.hasNoBorrowsOrBot_of_isPlainVal_local {v : Val} (h : v.isPlainVal = Bool.true) :
    v.hasNoBorrowsOrBot = Bool.true := by
  induction v with
  | lit _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Val.hasNoBorrowsOrBot, Bool.and_eq_true] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at h

private theorem ToAbs.update_loanMut {v_u : Val} {As : List RegionAbs}
    (hto : ToAbs v_u As) {B : RegionAbs} (hB : B ∈ As)
    {idx : Nat} {w w' v_r : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hget : B.vals[idx]? = some w)
    (hlook : w.lookup vh = some (.loanMut ℓ τ))
    (hupd : w.update vh v_r = some w')
    (hplain_vr : v_r.hasPlainTy τ = Bool.true) :
    ∃ vh_u v'_u,
      v_u.lookup vh_u = some (.loanMut ℓ τ) ∧
      v_u.update vh_u v_r = some v'_u ∧
      ToAbs v'_u (As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx w' } else C)) := by
  induction hto generalizing B idx w w' vh with
  | empty _ => nomatch hB
  | plain absId regions hplain =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hc := Val.containsLoan_of_lookup (ℓ := ℓ) hlook (by simp [Val.containsLoan])
      have hno := Val.containsLoan_false_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainVal' hplain) ℓ
      rw [hno] at hc; cases hc
    | succ _ => simp at hget
  | @sumLeft v₀ τ₁ _ _ ih =>
    obtain ⟨vh₀, v'₀, hl₀, hu₀, hto'⟩ := ih hB hget hlook hupd
    exact ⟨Hole.ValHole.prepend .left vh₀, .left v'₀ τ₁,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
      by rw [Val.update_prepend]; simp [hu₀],
      .sumLeft hto'⟩
  | @sumRight v₀ τ₀ _ _ ih =>
    obtain ⟨vh₀, v'₀, hl₀, hu₀, hto'⟩ := ih hB hget hlook hupd
    exact ⟨Hole.ValHole.prepend .right vh₀, .right v'₀ τ₀,
      by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
      by rw [Val.update_prepend]; simp [hu₀],
      .sumRight hto'⟩
  | @pair v_l v_rp As_l As_r _ hr hdisj ihl ihr =>
    rw [List.map_append]
    rcases List.mem_append.mp hB with hBl | hBr
    · have hneR : ∀ C ∈ As_r, C.absId ≠ B.absId := fun C hC hEq =>
        hdisj B.absId (List.mem_map.mpr ⟨B, hBl, rfl⟩) (hEq ▸ List.mem_map.mpr ⟨C, hC, rfl⟩)
      rw [map_updateAbs_eq_self _ hneR]
      obtain ⟨vh₀, v'₀, hl₀, hu₀, hto'⟩ := ihl hBl hget hlook hupd
      refine ⟨Hole.ValHole.prepend .fst vh₀, .pair v'₀ v_rp,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
        by rw [Val.update_prepend]; simp [hu₀],
        .pair hto' hr (by rwa [map_updateAbs_absId])⟩
    · have hl := ‹ToAbs v_l As_l›
      have hneL : ∀ C ∈ As_l, C.absId ≠ B.absId := fun C hC hEq =>
        hdisj C.absId (List.mem_map.mpr ⟨C, hC, rfl⟩) (hEq ▸ List.mem_map.mpr ⟨B, hBr, rfl⟩)
      rw [map_updateAbs_eq_self _ hneL]
      obtain ⟨vh₀, v'₀, hl₀, hu₀, hto'⟩ := ihr hBr hget hlook hupd
      refine ⟨Hole.ValHole.prepend .snd vh₀, .pair v_l v'₀,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl₀,
        by rw [Val.update_prepend]; simp [hu₀],
        .pair hl hto' (by rwa [map_updateAbs_absId])⟩
  | sharedBorrow _ _ ℓ' _ =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ') hlook; cases hEq
    | succ _ => simp at hget
  | sharedLoan absId regions ℓ' v₀ =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hne_here : vh ≠ .here := by intro hc; subst hc; cases hlook
      obtain ⟨v'₀, rfl⟩ := Val.update_loanShr_is_loanShr ℓ' v₀ vh v_r hupd hne_here
      exact ⟨vh, .loanShr ℓ' v'₀, hlook, hupd, by simp; exact .sharedLoan absId regions ℓ' v'₀⟩
    | succ _ => simp at hget
  | mutLoan absId regions ℓ' τ' =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      obtain ⟨rfl, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ') hlook
      injection hEq with hℓ hτ; subst hℓ hτ
      simp only [Val.update, Option.some.injEq] at hupd; subst hupd
      exact ⟨.here, v_r, rfl, rfl, by simp; exact .plain absId regions (Val.isPlainVal_of_hasPlainTy hplain_vr)⟩
    | succ _ => simp at hget
  | @mutBorrow ℓ_mb v_in As_in absId regions τ_mb hnoBorBot hinner hnotMem hsize hty ih =>
    simp only [List.mem_singleton] at hB; subst hB
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · cases hlook
      · rw [Val.lookup_prepend] at hlook
        cases δ₀ <;> simp [Val.lookup] at hlook
        obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_ignored τ_mb) hlook; cases hEq
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨B_in, hB_in, idx_B, hgetB, hsetB⟩ := flatMap_vals_getElem?_set_of_nodup hinner.nodup_absId hget w'
      obtain ⟨vh_in, v'_in, hl_in, hu_in, hto'_in⟩ := ih hB_in hgetB hlook hupd
      have hplain_val := Val.isPlainVal_of_hasPlainTy hplain_vr
      have hnoBB' := Val.hasNoBorrowsOrBot_of_update hnoBorBot (Val.hasNoBorrowsOrBot_of_isPlainVal_local hplain_val) hu_in
      have hty_eq : v'_in.ty = v_in.ty := Val.update_ty_eq hl_in hu_in (Val.ty_eq_of_hasPlainTy hplain_vr)
      have hty' : v'_in.ty = τ_mb := hty_eq.trans hty
      have hsize' : v'_in.sizeof = τ_mb.sizeof := by rw [← Val.sizeof_ty, hty']
      have hnotMem' : absId ∉ (As_in.map (fun C => if C.absId == B_in.absId then { C with vals := B_in.vals.set idx_B w' } else C)).map RegionAbs.absId := by
        rwa [map_updateAbs_absId]
      refine ⟨Hole.ValHole.prepend .borrowMut vh_in, .borrowMut ℓ_mb v'_in,
        by rw [Val.lookup_prepend]; simpa [Val.lookup] using hl_in,
        by rw [Val.update_prepend]; simp [hu_in], ?_⟩
      simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, List.map_nil, List.set_cons_succ, hsetB]
      exact .mutBorrow absId regions hnoBB' hto'_in hnotMem' hsize' hty'

private theorem endMutBorrow_comm_toSymbolic_m
    {Ω_l Ω_r Ω₁_r Ω'_r : State} {h_sym h_loan h_borrow : Hole}
    {v_sym v_r : Val} {σ : SymId} {τ_sym τ : Ty} {ℓ : Loan}
    (hlook_sym : Ω_l.lookup h_sym = some v_sym) (hplain_sym : v_sym.isPlainVal = Bool.true)
    (hfresh_sym : Ω_l.FreshSym σ) (hupd_sym : Ω_l.update h_sym (.sym σ τ_sym) = some Ω_r)
    (hsize_sym : v_sym.sizeof = τ_sym.sizeof) (hty_sym : v_sym.ty = τ_sym)
    (huniq_sym : h_sym.UniqueAbsIn Ω_l)
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (hsize : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn Ω_r)
    (hty : EqUpToRegions (stateValTy Ω_r v_r) τ) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_sym huniq_loan
  have hlook_sym_r : Ω_r.lookup h_sym = some (.sym σ τ_sym) := State.lookup_of_update hupd_sym
  have hdisj_loan : h_sym.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hloan with ⟨vh, rfl⟩ | hdisj
    · exfalso; rw [State.lookup_append hloan vh] at hlook_sym_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_sym_r; cases heq
    · exact hdisj
  have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hdisj
    · exfalso; rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hloan; rw [hloan] at hbor; cases hbor
      · have hln := hloan; rw [State.lookup_append hbor, Val.lookup_prepend] at hln
        cases δ <;> try (simp [Val.lookup] at hln)
        have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look; simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rwa [State.lookup_of_update_disjoint hdisj_loan hupd_sym] at hloan
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_sym_r (Val.isAtomic_sym σ τ_sym) hbor with ⟨vh, rfl⟩ | hdisj_bor
  · cases hbor_l_opt : Ω_l.lookup h_borrow with
    | none => rw [State.lookup_append_none hbor_l_opt] at hlook_sym; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some v_sym := by rwa [State.lookup_append hbor_l_opt] at hlook_sym
      obtain ⟨w_r, hw_upd, hupd_bor_r⟩ := State.update_append_inv hbor_l_opt vh hupd_sym
      have hw_r_eq : w_r = .borrowMut ℓ v_r := by
        have hbr := State.lookup_of_update hupd_bor_r; rw [hbor] at hbr; exact (Option.some.inj hbr).symm
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ := Val.borrowMut_of_update_eq_borrowMut hw_look hw_upd
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look (Val.canEndMutBor_of_isPlainVal hplain_sym) hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd (by simpa [Val.sizeof] using hsize_sym.symm); omega
      have hty_eq : v_r.ty = v_l.ty := Val.update_ty_eq hv_look hv_upd (by simpa [Val.ty] using hty_sym.symm)
      have hplain_abs_l : h_loan.insideAbs = Bool.true → v_l.hasPlainTy τ = Bool.true := by
        intro hin; have hpr := hplain_abs hin
        have hvl_plain := Val.isPlainVal_of_lookup_update hv_look hplain_sym hv_upd (Val.isPlainVal_of_hasPlainTy hpr)
        exact Val.hasPlainTy_iff.mpr ⟨hvl_plain, hty_eq.symm.trans (Val.ty_eq_of_hasPlainTy hpr)⟩
      obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt (.bot (.refMut 0 v_l.ty))
      have h1_eq : Ω₁_l = Ω₁_r := by
        rw [hty_eq] at hupd₁
        have h := (State.update_idem hupd_bor_r (.bot (.refMut 0 v_l.ty))).symm.trans hupd₁
        rw [hupd₁_l] at h; exact Option.some.inj h
      subst h1_eq
      have hloan_1 : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
      obtain ⟨Ω'_l, hupd₂_l, hlook'_loan⟩ := State.update_lookup_self hloan_1 v_l
      have hlook'_vh : Ω'_l.lookup (h_loan.append vh') = some v_sym := by rw [State.lookup_append hlook'_loan]; exact hv_look
      have hupd'_vh : Ω'_l.update (h_loan.append vh') (.sym σ τ_sym) = some Ω'_r := by
        rw [State.update_append hlook'_loan vh' hv_upd]; exact (State.update_idem hupd₂_l v_r).trans hupd₂
      have hlook_vl : Ω_l.lookup (.step h_borrow .borrowMut) = some v_l := by simp [State.lookup, hbor_l_opt]
      have hfresh_1 : Ω₁_l.FreshSym σ := State.FreshSym.of_update hfresh_sym hupd₁_l rfl
      have hfresh'_l : Ω'_l.FreshSym σ :=
        State.FreshSym.of_update hfresh_1 hupd₂_l (hfresh_sym.containsSym_false_of_lookup hlook_vl)
      have huniq'_vh : (h_loan.append vh').UniqueAbsIn Ω'_l :=
        (Hole.uniqueAbsIn_append_iff h_loan vh' Ω'_l).mpr ((huniq_loan_l.of_update hupd₁_l).of_update hupd₂_l)
      have hty_l : EqUpToRegions (stateValTy Ω_l v_l) τ := by
        have ht := eqUpToRegions_stateValTy_iff.mp hty
        rw [hty_eq] at ht
        exact eqUpToRegions_stateValTy_iff.mpr ht
      exact ⟨Ω'_l, Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_l, hloan_l, hbor_l_opt, hnotInBor, hnotInAbs,
        hvalid_l, hupd₁_l, hupd₂_l, hsize_l, hplain_abs_l, huniq_loan_l, hty_l⟩,
        StateRelM.toSymbolic hlook'_vh hplain_sym hfresh'_l hupd'_vh hsize_sym hty_sym huniq'_vh⟩
  · have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj_bor hupd_sym] at hbor
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd_sym hupd₁_l
    rw [hupd₁] at hc₁; injection hc₁ with hEq1; subst hEq1
    obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hupd₂_l
    rw [hupd₂] at hd₁; injection hd₁ with hEq2; subst hEq2
    have hlook'_sym : Ω'_l.lookup h_sym = some v_sym := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l, State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_sym]
    have hlook_vr : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by simp [State.lookup, hbor_l]
    have hfresh_1l : Ω₁_l.FreshSym σ := State.FreshSym.of_update hfresh_sym hupd₁_l rfl
    have hfresh'_l : Ω'_l.FreshSym σ :=
      State.FreshSym.of_update hfresh_1l hupd₂_l (hfresh_sym.containsSym_false_of_lookup hlook_vr)
    exact ⟨Ω'_l, Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r, hloan_l, hbor_l, hnotInBor, hnotInAbs,
      hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_loan_l, hty⟩,
      StateRelM.toSymbolic hlook'_sym hplain_sym hfresh'_l hd₂ hsize_sym hty_sym ((huniq_sym.of_update hupd₁_l).of_update hupd₂_l)⟩

private theorem endMutBorrow_comm_atomicCongr_m
    {Ω_l Ω_r Ω'_r : State} {h_c : Hole} {v₁ v₂ : Val}
    (hlook_c : Ω_l.lookup h_c = some v₁)
    (hupd_c : Ω_l.update h_c v₂ = some Ω_r)
    (huniq_c : h_c.UniqueAbsIn Ω_l)
    (hatom₂ : v₂.IsAtomic)
    (hne_loan₂ : ∀ ℓ' τ', v₂ ≠ .loanMut ℓ' τ')
    (hne_bor₂ : ∀ ℓ' w, v₂ ≠ .borrowMut ℓ' w)
    (hnotPlain₂ : v₂.isPlainVal = Bool.false)
    (hcan_eq : v₂.canEndMutBor = Bool.true → v₁.canEndMutBor = Bool.true)
    (hsize_eq : v₂.sizeof = v₁.sizeof)
    (hty_eq : EqUpToRegions v₂.ty v₁.ty)
    (hmk : ∀ {Ω₀ Ω₁ : State} {h : Hole},
      Ω₀.lookup h = some v₁ → Ω₀.update h v₂ = some Ω₁ → h.UniqueAbsIn Ω₀ → StateRelM 0 Ω₀ Ω₁)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM 0 Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty⟩
  · exact ⟨Ω_l, Or.inl rfl, hmk hlook_c hupd_c huniq_c⟩
  · have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_c huniq_loan
    have hlook_c_r : Ω_r.lookup h_c = some v₂ := State.lookup_of_update hupd_c
    have hdisj_c_loan : h_c.Disjoint h_loan := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_c_r hatom₂ hloan with ⟨vh, rfl⟩ | hdisj
      · exfalso; rw [State.lookup_append hloan vh] at hlook_c_r
        obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_loanMut ℓ) hlook_c_r
        exact hne_loan₂ ℓ τ heq
      · exact hdisj
    have hdisj_loan_bor : h_loan.Disjoint h_borrow := disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rwa [State.lookup_of_update_disjoint hdisj_c_loan hupd_c] at hloan
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_c_r hatom₂ hbor with ⟨vh, rfl⟩ | hdisj_c_bor
    · cases hbor_l_opt : Ω_l.lookup h_borrow with
      | none => rw [State.lookup_append_none hbor_l_opt] at hlook_c; contradiction
      | some w_l =>
        have hw_look : w_l.lookup vh = some v₁ := by rwa [State.lookup_append hbor_l_opt] at hlook_c
        obtain ⟨w_r, hw_upd, hupd_bor_r⟩ := State.update_append_inv hbor_l_opt vh hupd_c
        have hw_r_eq : w_r = .borrowMut ℓ v_r :=
          Option.some.inj ((State.lookup_of_update hupd_bor_r).symm.trans hbor)
        subst hw_r_eq
        obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
          Val.borrowMut_of_update_ne_borrowMut hw_look hw_upd (hne_bor₂ ℓ v_r)
        have hv₂_can : v₂.canEndMutBor = Bool.true :=
          Val.canEndMutBor_of_lookup hvalid (Val.lookup_of_update hv_upd)
        have hvalid_l : v_l.canEndMutBor = Bool.true :=
          Val.canEndMutBor_of_lookup_update hv_look (hcan_eq hv₂_can) hv_upd hvalid
        have hsize_l : v_l.sizeof = τ.sizeof := by
          have heq := Val.update_sizeof_eq hv_look hv_upd hsize_eq; omega
        have hv_ty_rel : EqUpToRegions v_r.ty v_l.ty := Val.eqUpToRegions_ty_of_update hv_look hv_upd hty_eq
        have hplain_abs_l : h_loan.insideAbs = Bool.true → v_l.hasPlainTy τ = Bool.true := by
          intro habs
          have hp := Val.isPlainVal_of_lookup (Val.isPlainVal_of_hasPlainTy (hplain_abs habs)) (Val.lookup_of_update hv_upd)
          rw [hnotPlain₂] at hp; cases hp
        obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt (.bot (.refMut 0 v_l.ty))
        have hupd₁_l_to_r : Ω₁_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_r := by
          rw [State.update_idem hupd₁_l, ← State.update_idem hupd_bor_r, hupd₁]
        have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
        obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_l
        obtain ⟨Ω_mid, hmid_1r, hmid_l'⟩ := State.update_comm_of_disjoint hdisj_loan_bor.symm hupd₁_l_to_r hupd₂_l
        have hlook_bor_l' : Ω'_l.lookup h_borrow = some (.bot (.refMut 0 v_l.ty)) := by
          rw [State.lookup_of_update_disjoint hdisj_loan_bor hupd₂_l, State.lookup_of_update hupd₁_l]
        have hstep_bot : StateRelM 0 Ω'_l Ω_mid :=
          StateRelM.botCongr hlook_bor_l' hmid_l' (.refMut 0 0 hv_ty_rel.symm)
            (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)
        have hlook_mid_loan : Ω_mid.lookup h_loan = some v_l := State.lookup_of_update hmid_1r
        have hlook_mid_vh : Ω_mid.lookup (h_loan.append vh') = some v₁ := by
          rw [State.lookup_append hlook_mid_loan]; exact hv_look
        have hupd_mid_vh : Ω_mid.update (h_loan.append vh') v₂ = some Ω'_r := by
          rw [State.update_append hlook_mid_loan vh' hv_upd, State.update_idem hmid_1r v_r, hupd₂]
        have huniq_mid_vh : (h_loan.append vh').UniqueAbsIn Ω_mid :=
          (Hole.uniqueAbsIn_append_iff h_loan vh' Ω_mid).mpr ((huniq_loan.of_update hupd₁).of_update hmid_1r)
        have hty_vl : EqUpToRegions (stateValTy Ω_l v_l) τ :=
          eqUpToRegions_stateValTy_iff.mpr (hv_ty_rel.symm.trans (eqUpToRegions_stateValTy_iff.mp hty))
        exact ⟨Ω'_l,
          Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_l, hloan_l, hbor_l_opt, hnotInBor, hnotInAbs,
            hvalid_l, hupd₁_l, hupd₂_l, hsize_l, hplain_abs_l, huniq_loan_l, hty_vl⟩,
          StateRelM.trans hstep_bot (hmk hlook_mid_vh hupd_mid_vh huniq_mid_vh)⟩
    · have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
        rwa [State.lookup_of_update_disjoint hdisj_c_bor hupd_c] at hbor
      obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_c_bor hupd_c hupd₁_l
      rw [hupd₁] at hc₁; injection hc₁ with hEq1; subst hEq1
      obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_c_loan hc₂ hupd₂_l
      rw [hupd₂] at hd₁; injection hd₁ with hEq2; subst hEq2
      have hlook'_c : Ω'_l.lookup h_c = some v₁ := by
        rw [State.lookup_of_update_disjoint hdisj_c_loan.symm hupd₂_l,
            State.lookup_of_update_disjoint hdisj_c_bor.symm hupd₁_l, hlook_c]
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r, hloan_l, hbor_l, hnotInBor, hnotInAbs,
          hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs, huniq_loan_l, hty⟩,
        hmk hlook'_c hd₂ ((huniq_c.of_update hupd₁_l).of_update hupd₂_l)⟩

theorem endMutBorrow_step_m_eq {m : Nat} {Ω_l Ω_r Ω'_r : State}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRelM m Ω_l Ω_r)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM m Ω'_l Ω'_r := by
  induction hrel generalizing Ω'_r with
  | refl _ =>
    exact ⟨Ω'_r, hstep, .refl Ω'_r⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    have hΩ₁ := h₁.preserves_wf hΩ_l
    obtain ⟨Ω'_mid, hs_mid, hr₂⟩ := ih₂ hΩ₁ hstep
    obtain ⟨Ω'_l, hs_l, hr₁⟩ := ih₁ hΩ_l hs_mid
    exact ⟨Ω'_l, hs_l, .trans hr₁ hr₂⟩
  | @toSymbolic Ω_l Ω_r h_sym v_sym σ τ_sym hlook hplain hfresh hupd hsize hty huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty_r⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.toSymbolic hlook hplain hfresh hupd hsize hty huniq⟩
    · exact endMutBorrow_comm_toSymbolic_m
        hlook hplain hfresh hupd hsize hty huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs huniq_loan hty_r
  | @anonValue Ω_l u v_anon hfreshAnon hclear =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty_r⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.anonValue hfreshAnon hclear⟩
    · exact endMutBorrow_comm_anonValue
        hfreshAnon hclear hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs huniq_loan hty_r
  | @moveValue Ω_l Ω₁ h_mv v_mv u τ_mv hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize _ hty_mv =>
    exact endMutBorrow_comm_moveValue
      ⟨hnotInBor, hnotInAbs, v_mv, Ω₁, hlook, hnoOuter, hupd, hfresh, hsize, eqUpToRegions_stateValTy_iff.mp hty_mv, rfl⟩ hstep
  | freshSharedBorrow hlook hfreshAnon hty_sb =>
    exact endMutBorrow_comm_freshSharedBorrow hlook hfreshAnon hty_sb hstep
  | clearAbs hA hempty huniq =>
    exact endMutBorrow_comm_clearAbs hA hempty huniq hstep
  | substLoan hfresh hvalid =>
    exact endMutBorrow_comm_substLoan hfresh hvalid hstep
  | @absClearValue Ω_l A v pre suf hA hplain hvals huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty_r⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.absClearValue hA hplain hvals huniq⟩
    · let vals' := (pre ++ suf) ++ [v]
      have hperm : A.vals.Perm vals' := by
        rw [hvals]
        have h1 : (pre ++ [v] ++ suf).Perm ([v] ++ (pre ++ suf)) := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact List.perm_middle (l₁ := pre) (a := v) (l₂ := suf)
        have h2 : ([v] ++ (pre ++ suf)).Perm ((pre ++ suf) ++ [v]) := List.perm_append_comm
        exact h1.trans h2
      let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ suf)
      have henv : Ω_r.env = Ω_l.env := rfl
      obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
      let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
      have hupd₁_l' : Ω_l.update h_borrow (.bot (.refMut 0 v_r.ty)) = some Ω₁_l := hupd₁_l
      have hΩ₁_r_eq : Ω₁_r = Ω₁_l.updateAbsVals A.absId (pre ++ suf) := by
        apply State.ext
        · intro id; rfl
        · simp only [State.updateAbsVals, Ω₁_l]; exact habs₁
      let Ω_perm := Ω_l.updateAbsVals A.absId vals'
      have hloan_perm : Ω_perm.lookup h_loan = some (.loanMut ℓ τ) :=
        State.lookup_updateAbsVals_append hA hloan
      have hbor_perm : Ω_perm.lookup h_borrow = some (.borrowMut ℓ v_r) :=
        State.lookup_updateAbsVals_append hA hbor
      let Ω₁_perm := Ω₁_l.updateAbsVals A.absId vals'
      obtain ⟨hupd₁_perm, _⟩ :=
        State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_perm) rfl hnotInAbs hupd₁_l'
      have hΩ₁_perm_eq : ({ Ω₁_l with abs := Ω_perm.abs } : State) = Ω₁_perm := by
        apply State.ext
        · intro id; rfl
        · rfl
      rw [hΩ₁_perm_eq] at hupd₁_perm
      have hA₁ : Ω₁_l.findAbs? A.absId = some A := hA
      have hupd₂' := hupd₂
      rw [hΩ₁_r_eq] at hupd₂'
      obtain ⟨A'_upd, hA'_upd, hupd₂_perm⟩ := State.update_updateAbsVals_append hA₁ hupd₂'
      have huniq_perm : h_loan.UniqueAbsIn Ω_perm := by
        unfold Hole.UniqueAbsIn at huniq_loan ⊢
        cases habs : h_loan.absId? with
        | none => trivial
        | some a =>
          rw [habs] at huniq_loan
          dsimp only at huniq_loan ⊢
          rw [State.uniqueAbsAt_updateAbsVals]
          rw [State.uniqueAbsAt_updateAbsVals] at huniq_loan
          exact huniq_loan
      have hplain_abs_perm : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := hplain_abs
      have hstep_perm : IsZeroOrOneEndMutBorrow Ω_perm (Ω'_r.updateAbsVals A.absId (A'_upd.vals ++ [v])) :=
        Or.inr ⟨Ω₁_perm, h_loan, h_borrow, ℓ, τ, v_r,
          hloan_perm, hbor_perm, hnotInBor, hnotInAbs, hvalid, hupd₁_perm, hupd₂_perm, hsize_r, hplain_abs_perm, huniq_perm, hty_r⟩
      obtain ⟨Ω'_l, hs_l, hrel_l⟩ := endMutBorrow_comm_absPerm hA hperm huniq hstep_perm
      have hA'_id : A'_upd.absId = A.absId := (State.mem_abs_of_findAbs? hA'_upd).2
      let A_perm : RegionAbs := { A'_upd with vals := A'_upd.vals ++ [v] }
      have hA_perm_id : A_perm.absId = A.absId := hA'_id
      have hA'_perm : (Ω'_r.updateAbsVals A.absId (A'_upd.vals ++ [v])).findAbs? A_perm.absId =
          some A_perm := by
        rw [hA_perm_id]
        exact State.findAbs?_updateAbsVals_self hA'_upd (A'_upd.vals ++ [v])
      have huniq_r' : Ω'_r.UniqueAbsAt A.absId := by
        unfold State.UniqueAbsAt
        rw [State.countP_absId_eq_of_update A.absId hupd₂]
        rw [State.countP_absId_eq_of_update A.absId hupd₁]
        exact (State.uniqueAbsAt_updateAbsVals Ω_l A.absId (pre ++ suf) A.absId).mpr huniq
      have huniq_perm_A : (Ω'_r.updateAbsVals A.absId (A'_upd.vals ++ [v])).UniqueAbsAt A_perm.absId := by
        rw [hA_perm_id]
        exact (State.uniqueAbsAt_updateAbsVals Ω'_r A.absId (A'_upd.vals ++ [v]) A.absId).mpr huniq_r'
      have hrel_clear := StateRelM.absClearValue hA'_perm hplain (pre := A'_upd.vals) (suf := []) (v := v) (by simp [A_perm]) huniq_perm_A
      simp only [List.append_nil] at hrel_clear
      have hupd_self : (Ω'_r.updateAbsVals A.absId (A'_upd.vals ++ [v])).updateAbsVals A_perm.absId A'_upd.vals = Ω'_r := by
        rw [hA_perm_id, State.updateAbsVals_updateAbsVals]
        have hA'_upd' : Ω'_r.findAbs? A'_upd.absId = some A'_upd := by rw [hA'_id]; exact hA'_upd
        have huniq_r'' : Ω'_r.UniqueAbsAt A'_upd.absId := by rw [hA'_id]; exact huniq_r'
        have h_self := State.updateAbsVals_self_of_findAbs? hA'_upd' huniq_r''
        rwa [hA'_id] at h_self
      rw [hupd_self] at hrel_clear
      exact ⟨Ω'_l, hs_l, StateRelM.trans hrel_l hrel_clear⟩
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty_r⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
    · exact endMutBorrow_comm_absDeconstructPair hA hvals hplain₀ hplain₁ huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs huniq_loan hty_r
  | @absDeconstructSum Ω_l A w v τ_s pre suf hA hw hvals hplain huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty_r⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.absDeconstructSum hA hw hvals hplain huniq⟩
    · exact endMutBorrow_comm_absDeconstructSum hA hw hvals hplain huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs huniq_loan hty_r
  | @absPerm Ω_l A vals' hA hperm huniq =>
    exact endMutBorrow_comm_absPerm hA hperm huniq hstep
  | @toAbs Ω_l u v_u As hlook htoAbs hnodup hfresh =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty_r⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.toAbs hlook htoAbs hnodup hfresh⟩
    · by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · let Ω_e := Ω_l.erase (.unnamed u)
        have hloan_e : Ω_e.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hloanNotAbs, hloan]
        have hbor_e : Ω_e.lookup h_borrow = some (.borrowMut ℓ v_r) := by
          rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs, hbor]
        obtain ⟨hupd₁_e, habs_u1⟩ :=
          State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs hupd₁
        obtain ⟨hupd₂_e, habs_u2⟩ :=
          State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_e.abs }) rfl hloanNotAbs hupd₂
        have hne_loan : h_loan.root ≠ .id (.unnamed u) := by
          intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan
          rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hloan_e
          cases hloan_e
        have hne_bor : h_borrow.root ≠ .id (.unnamed u) := by
          intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_borrow
          rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hbor_e
          cases hbor_e
        have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
          rwa [State.lookup_erase_ne_root Ω_l hne_loan] at hloan_e
        have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
          rwa [State.lookup_erase_ne_root Ω_l hne_bor] at hbor_e
        rw [State.update_erase_ne_root Ω_l (.bot (.refMut 0 v_r.ty)) hne_bor, Option.map_eq_some_iff] at hupd₁_e
        obtain ⟨Ω₁_l, hupd₁_l, h1_eq⟩ := hupd₁_e; rw [← h1_eq] at hupd₂_e
        rw [State.update_erase_ne_root Ω₁_l v_r hne_loan, Option.map_eq_some_iff] at hupd₂_e
        obtain ⟨Ω'_l, hupd₂_l, h'_eq⟩ := hupd₂_e
        have hlook_u' : Ω'_l (.unnamed u) = some v_u := by
          rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor, hlook]
        obtain ⟨_, hu1_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotInAbs hupd₁_l
        obtain ⟨_, hu2_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_l) rfl hloanNotAbs hupd₂_l
        have habs'_l : Ω'_l.abs = Ω_l.abs := hu2_abs.trans hu1_abs
        have hfreshAbs' : ∀ A ∈ As, Ω'_l.FreshAbsId A.absId := fun A hA ⟨B, hB, hid⟩ =>
          hfresh A hA ⟨B, habs'_l ▸ hB, hid⟩
        have hΩ'_r_eq : Ω'_r = (Ω'_l.erase (.unnamed u)).pushAbsList As := by
          apply State.ext
          · intro id; exact (congrArg (fun s : State => s id) h'_eq).symm
          · simp only [State.pushAbsList, State.erase_abs, habs'_l]; exact habs_u2.trans habs_u1
        rw [hΩ'_r_eq]
        have huniq_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
        exact ⟨Ω'_l,
          Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
            hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs, huniq_l, hty_r⟩,
          StateRelM.toAbs hlook_u' htoAbs hnodup hfreshAbs'⟩
      · by_cases hne : ∀ B ∈ As, h_loan.absId? ≠ some B.absId
        · let Ω_e := Ω_l.erase (.unnamed u)
          have hloan_e : Ω_e.lookup h_loan = some (.loanMut ℓ τ) := by
            rw [← State.lookup_pushAbsList_of_ne_absId hne, hloan]
          have hbor_e : Ω_e.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs, hbor]
          obtain ⟨hupd₁_e, habs_u1⟩ :=
            State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs hupd₁
          have h_in : h_loan.insideAbs = Bool.true := by
            cases h : h_loan.insideAbs
            · exact absurd h hloanNotAbs
            · rfl
          obtain ⟨vh_loan, heq_loan⟩ := Hole.exists_root_append h_loan
          cases hr_loan : h_loan.root with
          | id i => rw [heq_loan, hr_loan, Hole.insideAbs_append] at h_in; cases h_in
          | abs a idx =>
            have hne_loan : h_loan.root ≠ .id (.unnamed u) := by rw [hr_loan]; intro hc; cases hc
            have hne_bor : h_borrow.root ≠ .id (.unnamed u) := by
              intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_borrow
              rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hbor_e
              cases hbor_e
            have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
              rwa [State.lookup_erase_ne_root Ω_l hne_loan] at hloan_e
            have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
              rwa [State.lookup_erase_ne_root Ω_l hne_bor] at hbor_e
            rw [State.update_erase_ne_root Ω_l (.bot (.refMut 0 v_r.ty)) hne_bor, Option.map_eq_some_iff] at hupd₁_e
            obtain ⟨Ω₁_l, hupd₁_l, h1_eq⟩ := hupd₁_e
            have hu1_abs : Ω₁_l.abs = Ω_l.abs :=
              (State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotInAbs hupd₁_l).2
            have hΩ₁_r_eq : Ω₁_r = (Ω₁_l.erase (.unnamed u)).pushAbsList As := by
              apply State.ext
              · intro id; exact (congrArg (fun s : State => s id) h1_eq).symm
              · simp only [State.pushAbsList, State.erase_abs, hu1_abs]; exact habs_u1
            rw [hΩ₁_r_eq, State.update_pushAbsList_of_ne_absId hne, Option.map_eq_some_iff] at hupd₂
            obtain ⟨Ω'_e, hupd₂_e, h'_eq⟩ := hupd₂
            rw [State.update_erase_ne_root Ω₁_l v_r hne_loan, Option.map_eq_some_iff] at hupd₂_e
            obtain ⟨Ω'_l, hupd₂_l, he_eq⟩ := hupd₂_e
            have hlook_u' : Ω'_l (.unnamed u) = some v_u := by
              rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor, hlook]
            have hfreshAbs' : ∀ A ∈ As, Ω'_l.FreshAbsId A.absId := by
              intro A hA ⟨B, hB, hid⟩
              have hmem : A.absId ∈ Ω'_l.abs.map RegionAbs.absId := List.mem_map.mpr ⟨B, hB, hid⟩
              rw [State.abs_map_absId_update hupd₂_l, State.abs_map_absId_update hupd₁_l] at hmem
              obtain ⟨B', hB', hid'⟩ := List.mem_map.mp hmem
              exact hfresh A hA ⟨B', hB', hid'⟩
            have hΩ'_r_eq : Ω'_r = (Ω'_l.erase (.unnamed u)).pushAbsList As := by
              rw [he_eq, h'_eq]
            rw [hΩ'_r_eq]
            have huniq_l : h_loan.UniqueAbsIn Ω_l := by
              have h_eq : h_loan.UniqueAbsIn ((Ω_l.erase (.unnamed u)).pushAbsList As) ↔
                  h_loan.UniqueAbsIn (Ω_l.erase (.unnamed u)) :=
                Hole.uniqueAbsIn_pushAbsList_of_ne_absId hne
              rw [h_eq] at huniq_loan
              unfold Hole.UniqueAbsIn at huniq_loan ⊢
              cases habs : h_loan.absId? with
              | none => trivial
              | some a =>
                rw [habs] at huniq_loan
                unfold State.UniqueAbsAt at huniq_loan ⊢
                simp only [State.erase_abs] at huniq_loan
                exact huniq_loan
            exact ⟨Ω'_l,
              Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
                hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs, huniq_l, hty_r⟩,
              StateRelM.toAbs hlook_u' htoAbs hnodup hfreshAbs'⟩
        · obtain ⟨B, hB_neg⟩ := Classical.not_forall.mp hne
          obtain ⟨hB, hne_B⟩ := Classical.not_imp.mp hB_neg
          have heq_B : h_loan.absId? = some B.absId := Classical.not_not.mp hne_B
          let Ω_e := Ω_l.erase (.unnamed u)
          have hbor_e : Ω_e.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs, hbor]
          obtain ⟨hupd₁_e, habs_u1⟩ :=
            State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hnotInAbs hupd₁
          have hne_bor : h_borrow.root ≠ .id (.unnamed u) := by
            intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_borrow
            rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hbor_e
            cases hbor_e
          have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rwa [State.lookup_erase_ne_root Ω_l hne_bor] at hbor_e
          rw [State.update_erase_ne_root Ω_l (.bot (.refMut 0 v_r.ty)) hne_bor, Option.map_eq_some_iff] at hupd₁_e
          obtain ⟨Ω₁_l, hupd₁_l, h1_eq⟩ := hupd₁_e
          have hu1_abs : Ω₁_l.abs = Ω_l.abs :=
            (State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotInAbs hupd₁_l).2
          have hΩ₁_r_eq : Ω₁_r = (Ω₁_l.erase (.unnamed u)).pushAbsList As := by
            apply State.ext
            · intro id; exact (congrArg (fun s : State => s id) h1_eq).symm
            · simp only [State.pushAbsList, State.erase_abs, hu1_abs]; exact habs_u1
          have h_in : h_loan.insideAbs = Bool.true := by
            cases h : h_loan.insideAbs
            · exact absurd h hloanNotAbs
            · rfl
          have hplain_vr : v_r.hasPlainTy τ = Bool.true := hplain_abs h_in
          rcases State.decompose_lookup hloan with
            ⟨id, v₀, vh, rfl, _, _⟩ | ⟨absId', idx, B_found, w, vh, rfl, hfind_B, hget_w, hw_look⟩
          · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq_B; cases heq_B
          · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq_B
            simp only [Hole.root, HoleRoot.absId?, Option.some.injEq] at heq_B
            subst heq_B
            have hfresh_e : ∀ A ∈ As, Ω_e.FreshAbsId A.absId := hfresh
            rw [findAbs?_pushAbsList_of_mem hfresh_e hnodup hB] at hfind_B
            injection hfind_B with hB_eq; subst hB_eq
            obtain ⟨w', hw'_upd, _⟩ := Val.update_lookup_self w vh hw_look v_r
            have hfresh_1e : ∀ A ∈ As, (Ω₁_l.erase (.unnamed u)).FreshAbsId A.absId := by
              intro A hA ⟨C, hC, hid⟩
              simp only [State.erase_abs, hu1_abs] at hC
              exact hfresh A hA ⟨C, hC, hid⟩
            have hfind₁_r : ((Ω₁_l.erase (.unnamed u)).pushAbsList As).findAbs? B.absId = some B :=
              findAbs?_pushAbsList_of_mem hfresh_1e hnodup hB
            have hlook₁_r : ((Ω₁_l.erase (.unnamed u)).pushAbsList As).lookup (.abs B.absId idx) = some w := by
              simp [State.lookup, hfind₁_r, hget_w]
            have hlt_w : idx < B.vals.length := (List.getElem?_eq_some_iff.mp hget_w).1
            rw [hΩ₁_r_eq, State.update_append hlook₁_r vh hw'_upd] at hupd₂
            simp only [State.update, hfind₁_r, hlt_w, ↓reduceIte,
              updateAbsVals_pushAbsList_of_fresh As _ (hfresh_1e B hB), Option.some.injEq] at hupd₂
            subst hupd₂
            obtain ⟨vh_u, v'_u, hl_u, hu_u, htoAbs'⟩ :=
              ToAbs.update_loanMut htoAbs hB hget_w hw_look hw'_upd hplain_vr
            let h_loan_l := (Hole.id (.unnamed u)).append vh_u
            have hlook_0u : Ω_l.lookup (.id (.unnamed u)) = some v_u := hlook
            have hloan_l : Ω_l.lookup h_loan_l = some (.loanMut ℓ τ) := by
              rw [State.lookup_append hlook_0u vh_u, hl_u]
            have hlook_1u : Ω₁_l.lookup (.id (.unnamed u)) = some v_u := by
              change Ω₁_l (.unnamed u) = some v_u
              rw [State.update_apply_ne_root hupd₁_l hne_bor, hlook]
            let Ω'_l := Ω₁_l.set (.unnamed u) v'_u
            have hupd₂_l : Ω₁_l.update h_loan_l v_r = some Ω'_l := by
              rw [State.update_append hlook_1u vh_u hu_u]
              rfl
            let As' := As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx w' } else C)
            have hnodup' : (As'.map RegionAbs.absId).Nodup := by
              rw [map_updateAbs_absId]; exact hnodup
            have hfresh' : ∀ A ∈ As', Ω'_l.FreshAbsId A.absId := by
              intro A hA ⟨C, hC, hid⟩
              have hmem : A.absId ∈ As.map RegionAbs.absId := by
                rw [← map_updateAbs_absId As B.absId (B.vals.set idx w')]
                exact List.mem_map.mpr ⟨A, hA, rfl⟩
              obtain ⟨A₀, hA₀, hidA⟩ := List.mem_map.mp hmem
              simp only [Ω'_l, State.set, hu1_abs] at hC
              exact hfresh A₀ hA₀ ⟨C, hC, hid.trans hidA.symm⟩
            have hrel' : StateRelM 0 Ω'_l ((Ω₁_l.erase (.unnamed u)).pushAbsList As') := by
              have hrel0 := StateRelM.toAbs (State.set_self Ω₁_l (.unnamed u) v'_u) htoAbs' hnodup' hfresh'
              rwa [State.erase_set_self] at hrel0
            exact ⟨Ω'_l,
              Or.inr ⟨Ω₁_l, h_loan_l, h_borrow, ℓ, τ, v_r,
                hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r,
                (fun _ => hplain_vr), hΩ_l.allUniqueAbs.uniqueAbsIn h_loan_l, hty_r⟩,
              hrel'⟩
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty_r⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
    · by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · have henv : (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).env = Ω_l.env := rfl
        have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
        have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
          rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
        obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
        obtain ⟨hupd₂_l, habs₂⟩ :=
          State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
        let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
        obtain ⟨hupd₁_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_rem) rfl hnotInAbs hupd₁_l
        obtain ⟨hupd₂_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := { Ω₁_r with abs := Ω_l.abs }) (Ω₂ := { Ω₁_r with abs := Ω_rem.abs }) rfl hloanNotAbs hupd₂_l
        have hnoDupMut' : ∀ ℓ' : Loan,
            A₀.containsLoanMut ℓ' = Bool.true → A.containsLoanMut ℓ' = Bool.false →
              (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ' ∧
                A.containsLoan ℓ' = Bool.false := by
          intro ℓ' h1 h2
          obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ' h1 h2
          have hbor_rem : Ω_rem.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_rem) rfl hnotInAbs, hbor_l]
          have hlook_vr_rem : Ω_rem.lookup (.step h_borrow .borrowMut) = some v_r := by
            simp [State.lookup, hbor_rem]
          have hvr_no := hf0.containsLoan_false_of_lookup hlook_vr_rem
          have hf₁ := State.FreshLoan.of_update hf0 hupd₁_rem rfl
          have hf₂ := State.FreshLoan.of_update hf₁ hupd₂_rem hvr_no
          have hrem_eq : (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId) =
              { Ω'_r with abs := Ω_rem.abs } := by
            apply State.ext
            · intro id; rfl
            · rfl
          exact ⟨hrem_eq.symm ▸ hf₂, hA_c⟩
        have hnoDupShr' : ∀ ℓ' : Loan,
            A₁.containsBorrowShrRes ℓ' = Bool.true → A.containsBorrowShrRes ℓ' = Bool.false →
              ¬ (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).containsLoanShr ℓ' := by
          intro ℓ' h1 h2
          have hno0 := hnoDupShr ℓ' h1 h2
          have hrem_eq : (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId) =
              { Ω'_r with abs := Ω_rem.abs } := by
            apply State.ext
            · intro id; rfl
            · rfl
          rw [hrem_eq]
          have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
            rcases Hole.trichotomy_of_lookup_isAtomic hloan_l (Val.isAtomic_loanMut ℓ) hbor_l with
              ⟨vh, rfl⟩ | hdisj
            · exfalso
              rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
              · simp [Hole.append] at hloan_l; rw [hloan_l] at hbor_l; cases hbor_l
              · have hln := hloan_l
                rw [State.lookup_append hbor_l, Val.lookup_prepend] at hln
                cases δ <;> try (simp [Val.lookup] at hln)
                have hv_look : v_r.lookup vh' = some (.loanMut ℓ τ) := by simpa [Val.lookup] using hln
                have hc := Val.canEndMutBor_of_lookup hvalid hv_look
                simp [Val.canEndMutBor] at hc
            · exact hdisj
          have hbor_rem : Ω_rem.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_rem) rfl hnotInAbs, hbor_l]
          have hloan_l_rem : Ω_rem.lookup h_loan = some (.loanMut ℓ τ) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_rem) rfl hloanNotAbs, hloan_l]
          have hloan_1rem : ({ Ω₁_r with abs := Ω_rem.abs } : State).lookup h_loan = some (.loanMut ℓ τ) := by
            rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_rem, hloan_l_rem]
          have huniq_bor_rem : h_borrow.UniqueAbsIn Ω_rem := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
          have huniq_loan_rem : h_loan.UniqueAbsIn { Ω₁_r with abs := Ω_rem.abs } := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
          have hv_ls : v_r.countLoanShr ℓ' = 0 := Val.countLoanShr_of_canEndMutBor hvalid ℓ'
          have hadd_ls := valHoleAdditive_countLoanShr ℓ'
          have hz0 : IsZeroOf (Val.countLoanShr ℓ') Ω_rem := isZeroOf_countLoanShr_iff.mpr hno0
          have hz₁ : IsZeroOf (Val.countLoanShr ℓ') { Ω₁_r with abs := Ω_rem.abs } :=
            (IsZeroOf.iff_of_update_eq hadd_ls hbor_rem hupd₁_rem huniq_bor_rem (by simp [Val.countLoanShr, hv_ls])).mpr hz0
          have hz₂ : IsZeroOf (Val.countLoanShr ℓ') { Ω'_r with abs := Ω_rem.abs } :=
            (IsZeroOf.iff_of_update_eq hadd_ls hloan_1rem hupd₂_rem huniq_loan_rem (by simp [Val.countLoanShr, hv_ls])).mpr hz₁
          exact isZeroOf_countLoanShr_iff.mp hz₂
        have hA₀' : ({ Ω'_r with abs := Ω_l.abs } : State).findAbs? A₀.absId = some A₀ := hA₀
        have hA₁' : ({ Ω'_r with abs := Ω_l.abs } : State).findAbs? A₁.absId = some A₁ := hA₁
        have hrel_step := StateRelM.mergeAbs (Ω_l := { Ω'_r with abs := Ω_l.abs }) hA₀' hA₁' hne hmerge
          (huniq₀ := huniq₀) (huniq₁ := huniq₁)
          (hfreshAbs := hfreshAbs) (hnoDupShr := hnoDupShr') (hnoDupMut := hnoDupMut')
        have hΩ'_eq : ((((({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)) = Ω'_r := by
          apply State.ext
          · intro _; rfl
          · simp only [State.pushAbs, State.removeAbs]; exact (habs₂.trans habs₁).symm
        rw [hΩ'_eq] at hrel_step
        exact ⟨{ Ω'_r with abs := Ω_l.abs },
          Or.inr ⟨{ Ω₁_r with abs := Ω_l.abs }, h_loan, h_borrow, ℓ, τ, v_r,
            hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs,
            (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs), hty_r⟩,
          hrel_step⟩
      · by_cases hne_A : h_loan.absId? ≠ some A.absId
        · let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
          have hne_list : ∀ B ∈ [A], h_loan.absId? ≠ some B.absId := by
            intro B hB; simp only [List.mem_singleton] at hB; subst hB; exact hne_A
          have hloan_rem : Ω_rem.lookup h_loan = some (.loanMut ℓ τ) := by
            rw [← State.lookup_pushAbsList_of_ne_absId (As := [A]) hne_list]
            exact hloan
          have hbor_rem : Ω_rem.lookup h_borrow = some (.borrowMut ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hnotInAbs, hbor]
          have h_in : h_loan.insideAbs = Bool.true := by
            cases h : h_loan.insideAbs
            · exact absurd h hloanNotAbs
            · rfl
          obtain ⟨vh_loan, heq_loan⟩ := Hole.exists_root_append h_loan
          cases hr_loan : h_loan.root with
          | id i => rw [heq_loan, hr_loan, Hole.insideAbs_append] at h_in; cases h_in
          | abs a idx =>
            have hne_loan_A₁ : h_loan.root.absId? ≠ some A₁.absId :=
              Hole.root_absId?_ne_of_lookup_removeAbs hloan_rem
            have hloan_rem₀ : (Ω_l.removeAbs A₀.absId).lookup h_loan = some (.loanMut ℓ τ) := by
              rwa [State.lookup_removeAbs_ne_root (Ω_l.removeAbs A₀.absId) hne_loan_A₁] at hloan_rem
            have hne_loan_A₀ : h_loan.root.absId? ≠ some A₀.absId :=
              Hole.root_absId?_ne_of_lookup_removeAbs hloan_rem₀
            have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
              rwa [State.lookup_removeAbs_ne_root Ω_l hne_loan_A₀] at hloan_rem₀
            have hne_bor_A₁ : h_borrow.root.absId? ≠ some A₁.absId := by
              intro hc; rw [← Hole.absId?_eq_root_absId?, Hole.absId?_eq_none_of_insideAbs_false hnotInAbs] at hc; cases hc
            have hne_bor_A₀ : h_borrow.root.absId? ≠ some A₀.absId := by
              intro hc; rw [← Hole.absId?_eq_root_absId?, Hole.absId?_eq_none_of_insideAbs_false hnotInAbs] at hc; cases hc
            have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
              rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hnotInAbs, hbor]
            obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 v_r.ty))
            have hdisj : h_loan.Disjoint h_borrow :=
              Hole.Disjoint.of_insideAbs_neq h_in hnotInAbs
            have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
              rw [State.lookup_of_update_disjoint hdisj.symm hupd₁_l, hloan_l]
            obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
            have hne_bor_A : ∀ B ∈ [A], h_borrow.absId? ≠ some B.absId := by
              intro B hB; simp only [List.mem_singleton] at hB; subst hB
              rw [Hole.absId?_eq_none_of_insideAbs_false hnotInAbs]; intro hc; cases hc
            have hupd₁_rem₀ := State.update_removeAbs_ne_root hne_bor_A₀ hupd₁_l
            have hupd₁_rem₁ := State.update_removeAbs_ne_root hne_bor_A₁ hupd₁_rem₀
            have hΩ₁_r : (Ω_rem.pushAbs A).update h_borrow (.bot (.refMut 0 v_r.ty)) = (Ω_rem.update h_borrow (.bot (.refMut 0 v_r.ty))).map (·.pushAbs A) :=
              State.update_pushAbsList_of_ne_absId (As := [A]) hne_bor_A
            rw [hupd₁_rem₁, Option.map_some] at hΩ₁_r
            rw [hupd₁] at hΩ₁_r; injection hΩ₁_r with hΩ₁_r_eq; subst hΩ₁_r_eq
            have hupd₂_rem₀ := State.update_removeAbs_ne_root hne_loan_A₀ hupd₂_l
            have hupd₂_rem₁ := State.update_removeAbs_ne_root hne_loan_A₁ hupd₂_rem₀
            have hΩ'_r : (((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).update h_loan v_r =
                (((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId).update h_loan v_r).map (·.pushAbs A) :=
              State.update_pushAbsList_of_ne_absId (As := [A]) hne_list
            rw [hupd₂_rem₁, Option.map_some] at hΩ'_r
            rw [hupd₂] at hΩ'_r; injection hΩ'_r with hΩ'_r_eq; subst hΩ'_r_eq
            have hA₀_1 : Ω₁_l.findAbs? A₀.absId = some A₀ := by
              rw [State.findAbs?_of_update_ne_root_absId hne_bor_A₀ hupd₁_l, hA₀]
            have hA₁_1 : Ω₁_l.findAbs? A₁.absId = some A₁ := by
              rw [State.findAbs?_of_update_ne_root_absId hne_bor_A₁ hupd₁_l, hA₁]
            have hA₀' : Ω'_l.findAbs? A₀.absId = some A₀ := by
              rw [State.findAbs?_of_update_ne_root_absId hne_loan_A₀ hupd₂_l, hA₀_1]
            have hA₁' : Ω'_l.findAbs? A₁.absId = some A₁ := by
              rw [State.findAbs?_of_update_ne_root_absId hne_loan_A₁ hupd₂_l, hA₁_1]
            have huniq₀' : Ω'_l.UniqueAbsAt A₀.absId := by
              unfold State.UniqueAbsAt at huniq₀ ⊢
              rw [State.countP_absId_eq_of_update A₀.absId hupd₂_l, State.countP_absId_eq_of_update A₀.absId hupd₁_l]
              exact huniq₀
            have huniq₁' : Ω'_l.UniqueAbsAt A₁.absId := by
              unfold State.UniqueAbsAt at huniq₁ ⊢
              rw [State.countP_absId_eq_of_update A₁.absId hupd₂_l, State.countP_absId_eq_of_update A₁.absId hupd₁_l]
              exact huniq₁
            have hfreshAbs' : ((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by
              intro ⟨B, hB, hid⟩
              have hmem : A.absId ∈ ((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.map RegionAbs.absId :=
                List.mem_map.mpr ⟨B, hB, hid⟩
              rw [State.abs_map_absId_update hupd₂_rem₁, State.abs_map_absId_update hupd₁_rem₁] at hmem
              obtain ⟨B', hB', hid'⟩ := List.mem_map.mp hmem
              exact hfreshAbs ⟨B', hB', hid'⟩
            have hplain_v : v_r.hasPlainTy τ = Bool.true := hplain_abs h_in
            have hnoDupMut' : ∀ ℓ' : Loan,
                A₀.containsLoanMut ℓ' = Bool.true → A.containsLoanMut ℓ' = Bool.false →
                  ((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ' ∧ A.containsLoan ℓ' = Bool.false := by
              intro ℓ' h1 h2
              obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ' h1 h2
              have hf₁ := State.FreshLoan.of_update hf0 hupd₁_rem₁ rfl
              have hvr_no : v_r.containsLoan ℓ' = Bool.false :=
                Val.containsLoan_false_of_hasNoLoansOrBorrows (Val.hasNoLoansOrBorrows_of_isPlainVal' (Val.isPlainVal_of_hasPlainTy hplain_v)) ℓ'
              have hf₂ := State.FreshLoan.of_update hf₁ hupd₂_rem₁ hvr_no
              exact ⟨hf₂, hA_c⟩
            have hnoDupShr' : ∀ ℓ' : Loan,
                A₁.containsBorrowShrRes ℓ' = Bool.true → A.containsBorrowShrRes ℓ' = Bool.false →
                  ¬ ((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ' := by
              intro ℓ' h1 h2
              have hno0 := hnoDupShr ℓ' h1 h2
              have hbor_rem' : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup h_borrow = some (.borrowMut ℓ v_r) := hbor_rem
              have hloan_1rem' : ((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId).lookup h_loan = some (.loanMut ℓ τ) := by
                rw [State.lookup_of_update_disjoint hdisj.symm hupd₁_rem₁, hloan_rem]
              have huniq_bor_rem : h_borrow.UniqueAbsIn ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId) :=
                Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
              have hu1_abs : Ω₁_l.abs = Ω_l.abs :=
                (State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hnotInAbs hupd₁_l).2
              have h_abs_eq : ((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId).abs = ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs := by
                simp only [State.removeAbs, hu1_abs]
              have huniq_loan_rem : h_loan.UniqueAbsIn ((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId) := by
                have h_eq : h_loan.UniqueAbsIn ((Ω_l.removeAbs A₀.absId |>.removeAbs A₁.absId).pushAbs A) ↔
                    h_loan.UniqueAbsIn (Ω_l.removeAbs A₀.absId |>.removeAbs A₁.absId) :=
                  Hole.uniqueAbsIn_pushAbsList_of_ne_absId (As := [A]) hne_list
                have hu' := huniq_loan
                rw [h_eq] at hu'
                unfold Hole.UniqueAbsIn State.UniqueAbsAt at hu' ⊢
                rwa [h_abs_eq]
              have hv_ls : v_r.countLoanShr ℓ' = 0 := Val.countLoanShr_of_canEndMutBor hvalid ℓ'
              have hadd_ls := valHoleAdditive_countLoanShr ℓ'
              have hz0 : IsZeroOf (Val.countLoanShr ℓ') ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId) :=
                isZeroOf_countLoanShr_iff.mpr hno0
              have hz₁ : IsZeroOf (Val.countLoanShr ℓ') ((Ω₁_l.removeAbs A₀.absId).removeAbs A₁.absId) :=
                (IsZeroOf.iff_of_update_eq hadd_ls hbor_rem' hupd₁_rem₁ huniq_bor_rem (by simp [Val.countLoanShr, hv_ls])).mpr hz0
              have hz₂ : IsZeroOf (Val.countLoanShr ℓ') ((Ω'_l.removeAbs A₀.absId).removeAbs A₁.absId) :=
                (IsZeroOf.iff_of_update_eq hadd_ls hloan_1rem' hupd₂_rem₁ huniq_loan_rem (by simp [Val.countLoanShr, hv_ls])).mpr hz₁
              exact isZeroOf_countLoanShr_iff.mp hz₂
            have huniq_l : h_loan.UniqueAbsIn Ω_l := hΩ_l.allUniqueAbs.uniqueAbsIn h_loan
            exact ⟨Ω'_l,
              Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
                hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs, huniq_l, hty_r⟩,
              StateRelM.mergeAbs hA₀' hA₁' hne hmerge huniq₀' huniq₁' hfreshAbs' hnoDupShr' hnoDupMut'⟩
        · have h_in : h_loan.insideAbs = Bool.true := by
            cases h : h_loan.insideAbs
            · exact absurd h hloanNotAbs
            · rfl
          have heq_A : h_loan.absId? = some A.absId := Classical.not_not.mp hne_A
          exact endMutBorrow_comm_mergeAbs_eq hΩ_l hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs
            hnoDupShr hnoDupMut hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize_r
            (hplain_abs h_in) heq_A hty_r
  | @freshMutLoan Ω_l Ω₁ h_m v_m ℓ_m τ_m u hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty_m =>
    exact endMutBorrow_comm_freshMutLoan
      ⟨hnotInShr, hnotInAbs, hfreshLoan, v_m, Ω₁, hlook, hupd, hfreshAnon, hsize, eqUpToRegions_stateValTy_iff.mp hty_m, rfl⟩ hstep
  | @freshSharedLoan Ω_l Ω_r h_s v_s ℓ_s hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact endMutBorrow_comm_freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hstep
  | @reborrowMutBorrow Ω_l Ω₁ h_m ℓ₀ ℓ₁ v_m τ_m u hlook hfreshLoan hupd hfreshAnon hsize huniq hty_m =>
    exact endMutBorrow_comm_reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty_m hstep
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v_sl v_keep v_fresh splits absId regions hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact endMutBorrow_comm_reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hstep
  | @absEndSharedLoan Ω_l Ω_r h_a ℓ_a v_a hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact endMutBorrow_comm_absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq hstep
  | @absEndDupSharedBorrow Ω_l A ℓ_d τ₁ τ₂ pre suf hA hvals hloan_d huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan, hty_r⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRelM.absEndDupSharedBorrow hA hvals hloan_d huniq⟩
    · exact endMutBorrow_comm_absEndDupSharedBorrow hA hvals hloan_d huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs huniq_loan hty_r
  | @reborrowSharedBorrow Ω_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v_sb v_keep v_fresh splits absId regions hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact endMutBorrow_comm_reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hstep
  | @botCongr Ω_l Ω_r h_c τ₁ τ₂ hlook hupd hty_c huniq =>
    exact endMutBorrow_comm_atomicCongr_m hlook hupd huniq Val.isAtomic_bot
      (fun _ _ => by rintro ⟨⟩) (fun _ _ => by rintro ⟨⟩) rfl (fun _ => rfl)
      (sizeof_eq_of_eqUpToRegions hty_c.symm) hty_c.symm
      (fun hl hu hq => StateRelM.botCongr hl hu hty_c hq) hstep
  | @borrowCongr Ω_l Ω_r h_c ℓ_c τ₁ τ₂ v₁ v₂ hv hlook hupd hty_c huniq =>
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact endMutBorrow_comm_atomicCongr_m hlook hupd huniq (Val.isAtomic_borrowShr ℓ_c)
        (fun _ _ => by rintro ⟨⟩) (fun _ _ => by rintro ⟨⟩) rfl (fun _ => rfl)
        rfl (.ref 0 0 hty_c.symm)
        (fun hl hu hq => StateRelM.borrowCongr (Or.inl ⟨rfl, rfl⟩) hl hu hty_c hq) hstep
    · exact endMutBorrow_comm_atomicCongr_m hlook hupd huniq (Val.isAtomic_borrowRes ℓ_c)
        (fun _ _ => by rintro ⟨⟩) (fun _ _ => by rintro ⟨⟩) rfl (fun h => by cases h)
        rfl (.refMut 0 0 hty_c.symm)
        (fun hl hu hq => StateRelM.borrowCongr (Or.inr ⟨rfl, rfl⟩) hl hu hty_c hq) hstep

theorem endMutBorrow_step_m {m : Nat} {Ω_l Ω_r Ω'_r : State}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRelM m Ω_l Ω_r)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ m' Ω'_l, m' ≤ m ∧ IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRelM m' Ω'_l Ω'_r := by
  obtain ⟨Ω'_l, hs_l, hrel'⟩ := endMutBorrow_step_m_eq hΩ_l hrel hstep
  exact ⟨m, Ω'_l, Nat.le_refl m, hs_l, hrel'⟩

theorem endMutBorrow_step {Ω_l Ω_r Ω'_r : State}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  obtain ⟨m, hrel_m⟩ := hrel.to_stateRelM
  obtain ⟨Ω'_l, hs_l, hrel'_m⟩ := endMutBorrow_step_m_eq hΩ_l hrel_m hstep
  exact ⟨Ω'_l, hs_l, hrel'_m.to_stateRel⟩

theorem Reorg.endMutBorrow_r2l_m
    {m : Nat} {Ω_l Ω_r Ω₁_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRelM m Ω_l Ω_r)
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn Ω_r)
    (hty : EqUpToRegions (stateValTy Ω_r v) τ) :
    ∃ m' Ω'_l, m' ≤ m ∧ Reorg .llbcPlus Ω_l Ω'_l ∧ StateRelM m' Ω'_l Ω'_r := by
  have hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r :=
    Or.inr ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan, hty⟩
  obtain ⟨Ω'_l, hstep_l, hrel'⟩ := endMutBorrow_step_m_eq hΩ_l hrel hstep
  exact ⟨m, Ω'_l, Nat.le_refl m, hstep_l.toReorg, hrel'⟩

theorem Reorg.endMutBorrow_r2l
    {Ω_l Ω_r Ω₁_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn Ω_r)
    (hty : EqUpToRegions (stateValTy Ω_r v) τ) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r :=
    Or.inr ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan, hty⟩
  obtain ⟨Ω'_l, hstep_l, hrel'⟩ := endMutBorrow_step hΩ_l hrel hstep
  exact ⟨Ω'_l, hstep_l.toReorg, hrel'⟩

end LeanDev.LLBCSharp
