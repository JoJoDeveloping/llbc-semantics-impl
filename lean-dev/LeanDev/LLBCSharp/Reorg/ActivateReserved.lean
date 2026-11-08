import LeanDev.LLBCSharp.Reorg.Pullback

namespace LeanDev.LLBCSharp

/-! ### 8. `Reorg.activateReserved` Helpers and `activateReserved_r2l` -/

def IsActivateReservedStepOn (ℓ : Loan) (Ω Ω' : State) : Prop :=
  ∃ Ω₁ Ω₂ Ω₃ h_loan h_borrow τ τ_b v,
    Ω.lookup h_loan = some (.loanShr ℓ v) ∧
    Ω.lookup h_borrow = some (.borrowRes ℓ τ_b) ∧
    h_loan.insideAbs = Bool.false ∧
    h_borrow.insideAbs = Bool.false ∧
    v.canEndMutBor = Bool.true ∧
    h_loan.insideSharedValue = Bool.false ∧
    Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁ ∧
    Ω₁.update h_loan v = some Ω₂ ∧
    Ω₂.FreshLoan ℓ ∧
    Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃ ∧
    Ω₃.update h_loan (.loanMut ℓ τ) = some Ω' ∧
    v.sizeof = τ.sizeof ∧
    EqUpToRegions (stateValTy Ω v) τ

theorem IsActivateReservedStepOn.toStep {ℓ : Loan} {Ω Ω' : State}
    (h : IsActivateReservedStepOn ℓ Ω Ω') : IsActivateReservedStep Ω Ω' := by
  obtain ⟨Ω₁, Ω₂, Ω₃, h_loan, h_borrow, τ, τ_b, v, rest⟩ := h
  exact ⟨Ω₁, Ω₂, Ω₃, h_loan, h_borrow, ℓ, τ, τ_b, v, rest⟩

theorem activateReserved_disj_bor_loan
    {Ω : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ_b : Ty} {v : Val}
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hvalid : v.canEndMutBor = Bool.true) :
    h_borrow.Disjoint h_loan := by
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

theorem activateReserved_comm_borrowResStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_s : Ty}
    (hlook_b : Ω_l.lookup h_b = some (.borrowRes ℓ₀ τ_s))
    (hupd_b : Ω_l.update h_b (.borrowRes ℓ₁ τ_s) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hne₀ : ℓ ≠ ℓ₀) (hne₁ : ℓ ≠ ℓ₁)
    (hstep : IsActivateReservedStepOn ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStepOn ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowRes ℓ₀ τ_s) ∧
        Ω'_l.update h'_b (.borrowRes ℓ₁ τ_s) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowRes ℓ₁ τ_s) := State.lookup_of_update hupd_b
  have hdisj_bor : h_b.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowRes ℓ₁) hbor with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rw [State.lookup_append hbor vh] at hlook_b_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_b_r
      injection heq with hℓ _; exact hne₁ hℓ.symm
    · exact hdisj
  have hdisj_loan : h_b.Disjoint h_loan := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowRes ℓ₁) hloan with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hlook_b_r; rw [hlook_b_r] at hloan; cases hloan
      · rw [State.lookup_append hloan, Val.lookup_prepend] at hlook_b_r
        cases δ <;> try (simp [Val.lookup] at hlook_b_r)
        have hv_look : v_r.lookup vh' = some (.borrowRes ℓ₁ τ_s) := by simpa [Val.lookup] using hlook_b_r
        have hc := Val.canEndMutBor_of_lookup hvalid hv_look
        simp [Val.canEndMutBor] at hc
    · exact hdisj
  have hdisj_bor_loan := activateReserved_disj_bor_loan hloan hbor hvalid
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rwa [State.lookup_of_update_disjoint hdisj_bor hupd_b] at hbor
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_of_update_disjoint hdisj_loan hupd_b] at hloan
  obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
  have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
  obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
  obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd_b hclear₁_l
  rw [hclear₁] at hc₁; injection hc₁ with e1; subst e1
  obtain ⟨Ω₂_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hclear₂_l
  rw [hclear₂] at hd₁; injection hd₁ with e2; subst e2
  have hlook_2_b : Ω₂_l.lookup h_b = some (.borrowRes ℓ₀ τ_s) := by
    rw [State.lookup_of_update_disjoint hdisj_loan.symm hclear₂_l,
        State.lookup_of_update_disjoint hdisj_bor.symm hclear₁_l, hlook_b]
  have huniq_2 : ∀ a, h_b.root.absId? = some a → Ω₂_l.abs.countP (fun B => B.absId == a) ≤ 1 :=
    fun a ha => by
      rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
      exact Hole.uniqueAbsIn_iff_countP.mp huniq_b a ha
  have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
    State.FreshLoan.of_lookup_false_update hlook_2_b hd₂
      (by simp [Val.containsLoan, beq_false_of_ne hne₀]) huniq_2 hnoLoan
  obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
  have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
  obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
  obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd_b hupd₁_l
  rw [hupd₁] at he₁; injection he₁ with e3; subst e3
  obtain ⟨Ω'_mid, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_loan he₂ hupd₂_l
  rw [hupd₂] at hf₁; injection hf₁ with e4; subst e4
  have hlook'_b : Ω'_l.lookup h_b = some (.borrowRes ℓ₀ τ_s) := by
    rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
        State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_b]
  exact ⟨Ω'_l,
    ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, τ, τ_b, v_r,
      hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize, hty⟩,
    h_b, hlook'_b, hf₂, (huniq_b.of_update hupd₁_l).of_update hupd₂_l⟩

theorem Val.loanShr_of_update_ne_loanShr {w_l u w v_r : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : w_l.lookup vh = some u)
    (hupd : w_l.update vh w = some (.loanShr ℓ v_r))
    (hne : w ≠ .loanShr ℓ v_r) :
    ∃ v_l vh', w_l = .loanShr ℓ v_l ∧ vh = Hole.ValHole.prepend .loanShr vh' ∧
      v_l.lookup vh' = some u ∧ v_l.update vh' w = some v_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp only [Val.update, Option.some.injEq] at hupd
    exact False.elim (hne hupd)
  · cases w_l <;> rw [Val.update_prepend] at hupd <;> cases δ <;> simp at hupd
    rename_i ℓ' v_l
    rcases hupd with ⟨hv_upd, rfl⟩
    rw [Val.lookup_prepend] at hlook
    exact ⟨v_l, vh', rfl, rfl, by simpa [Val.lookup] using hlook, hv_upd⟩

theorem activateReserved_comm_borrowShrStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_s : Ty}
    (hlook_b : Ω_l.lookup h_b = some (.borrowShr ℓ₀ τ_s))
    (hupd_b : Ω_l.update h_b (.borrowShr ℓ₁ τ_s) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hne₀ : ℓ ≠ ℓ₀)
    (hstep : IsActivateReservedStepOn ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStepOn ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowShr ℓ₀ τ_s) ∧
        Ω'_l.update h'_b (.borrowShr ℓ₁ τ_s) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowShr ℓ₁ τ_s) := State.lookup_of_update hupd_b
  have hdisj_bor : h_b.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowShr ℓ₁) hbor with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rw [State.lookup_append hbor vh] at hlook_b_r
      obtain ⟨rfl, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_b_r
      cases heq
    · exact hdisj
  have hdisj_bor_loan := activateReserved_disj_bor_loan hloan hbor hvalid
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rwa [State.lookup_of_update_disjoint hdisj_bor hupd_b] at hbor
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_b_r (Val.isAtomic_borrowShr ℓ₁) hloan with
    ⟨vh, rfl⟩ | hdisj_loan
  · cases hloan_l_opt : Ω_l.lookup h_loan with
    | none => rw [State.lookup_append_none hloan_l_opt] at hlook_b; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some (.borrowShr ℓ₀ τ_s) := by
        rwa [State.lookup_append hloan_l_opt] at hlook_b
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ := State.update_append_inv hloan_l_opt vh hupd_b
      have hw_r_eq : w_r = .loanShr ℓ v_r :=
        Option.some.inj ((State.lookup_of_update hupd_loan_r).symm.trans hloan)
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look rfl hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd rfl
        omega
      have hty_l : EqUpToRegions (stateValTy Ω_l v_l) τ :=
        eqUpToRegions_stateValTy_iff.mpr
          ((Val.eqUpToRegions_ty_of_update hv_look hv_upd (.refl _)).symm.trans
            (eqUpToRegions_stateValTy_iff.mp hty))
      obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l_opt]
      obtain ⟨Ω₂_l, hclear₂_l, hlook_2l⟩ := State.update_lookup_self hloan_1l v_l
      obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan hclear₁_l hupd_loan_r
      rw [hclear₁] at hc₂; injection hc₂ with e1; subst e1
      have hupd_2_to_r : Ω₂_l.update (h_loan.append vh') (.borrowShr ℓ₁ τ_s) = some Ω₂_r := by
        rw [State.update_append hlook_2l vh' hv_upd]
        exact (State.update_idem hclear₂_l v_r).trans ((State.update_idem hc₁ v_r).symm.trans hclear₂)
      have hlook_2_vh : Ω₂_l.lookup (h_loan.append vh') = some (.borrowShr ℓ₀ τ_s) := by
        rw [State.lookup_append hlook_2l]; exact hv_look
      have hnotAbs_2_vh : (h_loan.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hloanNotAbs
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
        State.FreshLoan.of_lookup_false_update hlook_2_vh hupd_2_to_r
          (by simp [Val.containsLoan, beq_false_of_ne hne₀])
          (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs_2_vh] at hc; cases hc) hnoLoan
      obtain ⟨Ω₃_l, hupd₁_l, hlook_3l_bor⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_l)
      have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l_opt]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
      have hlook_final_bor : Ω'_l.lookup h_borrow = some (.borrowMut ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hupd₂_l, hlook_3l_bor]
      have hlook_final_vh : Ω'_l.lookup ((Hole.step h_borrow .borrowMut).append vh') = some (.borrowShr ℓ₀ τ_s) := by
        have hstep_bor : Ω'_l.lookup (.step h_borrow .borrowMut) = some v_l := by
          simp [State.lookup, hlook_final_bor]
        rw [State.lookup_append hstep_bor]; exact hv_look
      have hupd_final_vh : Ω'_l.update ((Hole.step h_borrow .borrowMut).append vh') (.borrowShr ℓ₁ τ_s) =
          some Ω'_r := by
        have hbor_upd : (Val.borrowMut ℓ v_l).update (Hole.ValHole.prepend .borrowMut vh') (.borrowShr ℓ₁ τ_s) =
            some (.borrowMut ℓ v_r) := by
          rw [Val.update_prepend]; simp [hv_upd]
        rw [← Hole.append_prepend, State.update_append hlook_final_bor _ hbor_upd]
        obtain ⟨Ω_vr, h_vr, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
        obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hupd_loan_r h_vr
        rw [hupd₁] at he₁; injection he₁ with e3; subst e3
        have h_vr_loan : Ω_vr.update h_loan (.loanMut ℓ τ) = some Ω'_r :=
          (State.update_idem he₂ (.loanMut ℓ τ)).symm.trans hupd₂
        have h3l_bor : Ω₃_l.update h_borrow (.borrowMut ℓ v_r) = some Ω_vr :=
          (State.update_idem hupd₁_l (.borrowMut ℓ v_r)).trans h_vr
        obtain ⟨Ω_end, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hupd₂_l h3l_bor
        rw [h_vr_loan] at hf₂; injection hf₂ with e4; subst e4
        exact hf₁
      exact ⟨Ω'_l,
        ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, τ, τ_b, v_l,
          hloan_l_opt, hbor_l, hloanNotAbs, hborNotAbs, hvalid_l, hnotInShr,
          hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l, hty_l⟩,
        (Hole.step h_borrow .borrowMut).append vh', hlook_final_vh, hupd_final_vh,
        Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hborNotAbs)⟩
  · have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj_loan hupd_b] at hloan
    obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
    obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd_b hclear₁_l
    rw [hclear₁] at hc₁; injection hc₁ with e1; subst e1
    obtain ⟨Ω₂_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hclear₂_l
    rw [hclear₂] at hd₁; injection hd₁ with e2; subst e2
    have hlook_2_b : Ω₂_l.lookup h_b = some (.borrowShr ℓ₀ τ_s) := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hclear₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hclear₁_l, hlook_b]
    have huniq_2 : ∀ a, h_b.root.absId? = some a → Ω₂_l.abs.countP (fun B => B.absId == a) ≤ 1 :=
      fun a ha => by
        rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
        exact Hole.uniqueAbsIn_iff_countP.mp huniq_b a ha
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
      State.FreshLoan.of_lookup_false_update hlook_2_b hd₂
        (by simp [Val.containsLoan, beq_false_of_ne hne₀]) huniq_2 hnoLoan
    obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
    have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
    obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd_b hupd₁_l
    rw [hupd₁] at he₁; injection he₁ with e3; subst e3
    obtain ⟨Ω'_mid, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_loan he₂ hupd₂_l
    rw [hupd₂] at hf₁; injection hf₁ with e4; subst e4
    have hlook'_b : Ω'_l.lookup h_b = some (.borrowShr ℓ₀ τ_s) := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_b]
    exact ⟨Ω'_l,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, τ, τ_b, v_r,
        hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize, hty⟩,
      h_b, hlook'_b, hf₂, (huniq_b.of_update hupd₁_l).of_update hupd₂_l⟩

theorem activateReserved_comm_rewriteBorrowShr
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hne₀ : ℓ ≠ ℓ₀)
    (hstep : IsActivateReservedStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsActivateReservedStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShr ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | step _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      activateReserved_comm_borrowShrStep hlook hupd huniq hne₀ (hstep := hstep)
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .step hrew' hlook' hupd' huniq'⟩

theorem activateReserved_comm_rewriteBorrowShrRes
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hne₀ : ℓ ≠ ℓ₀) (hne₁ : ℓ ≠ ℓ₁)
    (hstep : IsActivateReservedStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsActivateReservedStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | refl => exact ⟨Ω'₂, hstep, .refl Ω'₂⟩
  | stepShr _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      activateReserved_comm_borrowShrStep hlook hupd huniq hne₀ (hstep := hstep)
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepShr hrew' hlook' hupd' huniq'⟩
  | stepRes _ hlook hupd huniq ih =>
    obtain ⟨Ω'_mid, hstep_mid, h'_b, hlook', hupd', huniq'⟩ :=
      activateReserved_comm_borrowResStep hlook hupd huniq hne₀ hne₁ hstep
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := ih hstep_mid
    exact ⟨Ω'₁, hstep₁, .stepRes hrew' hlook' hupd' huniq'⟩

theorem activateReserved_comm_rewriteBorrowShrList
    {splits : List (Loan × Loan)} {ℓ : Loan} {Ω₁ Ω₂ Ω'₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂)
    (hne : ∀ p ∈ splits, ℓ ≠ p.1)
    (hstep : IsActivateReservedStepOn ℓ Ω₂ Ω'₂) :
    ∃ Ω'₁, IsActivateReservedStepOn ℓ Ω₁ Ω'₁ ∧ RewriteBorrowShrList splits Ω'₁ Ω'₂ := by
  induction hrew generalizing Ω'₂ with
  | nil _ => exact ⟨Ω'₂, hstep, .nil _⟩
  | @cons ℓ_a ℓ_r rest Ω_a Ω_m Ω_b hrew_hd _ ih =>
    have hne_hd : ℓ ≠ ℓ_a := hne (ℓ_a, ℓ_r) (List.mem_cons.mpr (Or.inl rfl))
    have hne_rest := fun p hp => hne p (List.mem_cons_of_mem _ hp)
    obtain ⟨Ω'_m, hstep_m, hrew_tl'⟩ := ih hne_rest hstep
    obtain ⟨Ω'₁, hstep_a, hrew_hd'⟩ :=
      activateReserved_comm_rewriteBorrowShr hrew_hd hne_hd (hstep := hstep_m)
    exact ⟨Ω'₁, hstep_a, .cons hrew_hd' hrew_tl'⟩

theorem State.exists_loanShr_canEndMutBor_of_update_isAtomic
    {Ω Ω' : State} {h_u h_l : Hole} {u w v' : Val} {ℓ : Loan}
    (hatom_w : w.IsAtomic) (hu_end : u.canEndMutBor = Bool.true)
    (hlook_u : Ω.lookup h_u = some u)
    (hupd : Ω.update h_u w = some Ω')
    (hlook' : Ω'.lookup h_l = some (.loanShr ℓ v'))
    (hv'_end : v'.canEndMutBor = Bool.true) :
    ∃ v, Ω.lookup h_l = some (.loanShr ℓ v) ∧ v.canEndMutBor = Bool.true := by
  have hlook_u' := State.lookup_of_update hupd
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_u' hatom_w hlook' with ⟨vh, rfl⟩ | hdisj
  · cases hloan_l_opt : Ω.lookup h_l with
    | none =>
      have hl := State.lookup_append_none hloan_l_opt vh
      rw [hlook_u] at hl; cases hl
    | some w_l =>
      have hw_look : w_l.lookup vh = some u := by
        rwa [State.lookup_append hloan_l_opt] at hlook_u
      obtain ⟨w_r, hw_upd, hupd_l⟩ := State.update_append_inv hloan_l_opt vh hupd
      have hw_r_eq : w_r = .loanShr ℓ v' :=
        Option.some.inj ((State.lookup_of_update hupd_l).symm.trans hlook')
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd
          (fun heq => by subst heq; have hc := hatom_w .loanShr; simp [Val.lookup] at hc)
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look hu_end hv_upd hv'_end
      exact ⟨v_l, rfl, hvalid_l⟩
  · have hloan_l : Ω.lookup h_l = some (.loanShr ℓ v') := by
      rw [← State.lookup_of_update_disjoint hdisj hupd, hlook']
    exact ⟨v', hloan_l, hv'_end⟩

theorem State.exists_loanShr_canEndMutBor_of_update_borrowRes
    {Ω Ω' : State} {h_u h_l : Hole} {ℓ₀ ℓ₁ ℓ : Loan} {τ_b : Ty} {v' : Val}
    (hlook_u : Ω.lookup h_u = some (.borrowRes ℓ₀ τ_b))
    (hupd : Ω.update h_u (.borrowRes ℓ₁ τ_b) = some Ω')
    (hlook' : Ω'.lookup h_l = some (.loanShr ℓ v'))
    (hv'_end : v'.canEndMutBor = Bool.true) :
    Ω.lookup h_l = some (.loanShr ℓ v') := by
  have hlook_u' := State.lookup_of_update hupd
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_u' (Val.isAtomic_borrowRes ℓ₁) hlook' with ⟨vh, rfl⟩ | hdisj
  · cases hloan_l_opt : Ω.lookup h_l with
    | none =>
      have hl := State.lookup_append_none hloan_l_opt vh
      rw [hlook_u] at hl; cases hl
    | some w_l =>
      obtain ⟨w_r, hw_upd, hupd_l⟩ := State.update_append_inv hloan_l_opt vh hupd
      have hw_r_eq : w_r = .loanShr ℓ v' :=
        Option.some.inj ((State.lookup_of_update hupd_l).symm.trans hlook')
      subst hw_r_eq
      have hw_look : w_l.lookup vh = some (.borrowRes ℓ₀ τ_b) := by
        rwa [State.lookup_append hloan_l_opt] at hlook_u
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (fun heq => by cases heq)
      have hc := Val.canEndMutBor_of_lookup hv'_end (Val.lookup_of_update hv_upd)
      simp [Val.canEndMutBor] at hc
  · rw [← State.lookup_of_update_disjoint hdisj hupd, hlook']

theorem RewriteBorrowShr.exists_loanShr_canEndMutBor_before
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {h : Hole} {v₂ : Val}
    (hl : Ω₂.lookup h = some (.loanShr ℓ v₂))
    (hv₂ : v₂.canEndMutBor = Bool.true) :
    ∃ v₁, Ω₁.lookup h = some (.loanShr ℓ v₁) ∧ v₁.canEndMutBor = Bool.true := by
  induction hrew generalizing h v₂ with
  | refl => exact ⟨v₂, hl, hv₂⟩
  | step hprev hlook_b hupd_b _ ih =>
    obtain ⟨v_mid, hl_mid, hv_mid⟩ := State.exists_loanShr_canEndMutBor_of_update_isAtomic
      (Val.isAtomic_borrowShr ℓ₁) rfl hlook_b hupd_b hl hv₂
    exact ih hl_mid hv_mid

theorem RewriteBorrowShrRes.exists_loanShr_canEndMutBor_before
    {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {h : Hole} {v₂ : Val}
    (hl : Ω₂.lookup h = some (.loanShr ℓ v₂))
    (hv₂ : v₂.canEndMutBor = Bool.true) :
    ∃ v₁, Ω₁.lookup h = some (.loanShr ℓ v₁) ∧ v₁.canEndMutBor = Bool.true := by
  induction hrew generalizing h v₂ with
  | refl => exact ⟨v₂, hl, hv₂⟩
  | stepShr hprev hlook_b hupd_b _ ih =>
    obtain ⟨v_mid, hl_mid, hv_mid⟩ := State.exists_loanShr_canEndMutBor_of_update_isAtomic
      (Val.isAtomic_borrowShr ℓ₁) rfl hlook_b hupd_b hl hv₂
    exact ih hl_mid hv_mid
  | stepRes hprev hlook_b hupd_b _ ih =>
    have hl_mid := State.exists_loanShr_canEndMutBor_of_update_borrowRes hlook_b hupd_b hl hv₂
    exact ih hl_mid hv₂

theorem RewriteBorrowShrList.exists_loanShr_canEndMutBor_before
    {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) {h : Hole} {ℓ : Loan} {v₂ : Val}
    (hl : Ω₂.lookup h = some (.loanShr ℓ v₂))
    (hv₂ : v₂.canEndMutBor = Bool.true) :
    ∃ v₁, Ω₁.lookup h = some (.loanShr ℓ v₁) ∧ v₁.canEndMutBor = Bool.true := by
  induction hrew generalizing h v₂ with
  | nil _ => exact ⟨v₂, hl, hv₂⟩
  | cons hstep _ ih =>
    obtain ⟨v_mid, hl_mid, hv_mid⟩ := ih hl hv₂
    exact hstep.exists_loanShr_canEndMutBor_before hl_mid hv_mid

theorem activateReserved_split_fst_ne
    {Ω_l Ω₁ : State} {h_s h_loan : Hole} {ℓ₀ ℓ ℓ_s : Loan} {v w_s v₁ : Val}
    (hlook : Ω_l.lookup h_s = some (.loanShr ℓ₀ v))
    (hupd : Ω_l.update h_s (.loanShr ℓ_s w_s) = some Ω₁)
    (hne_s : ℓ ≠ ℓ_s)
    (hloan₁ : Ω₁.lookup h_loan = some (.loanShr ℓ v₁))
    (hv₁_valid : v₁.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (huniqInner : ∀ Ω_c, Ω_l.update h_s (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    {ℓ_a : Loan} (hmem : ℓ_a ∈ v.allLoansShr) :
    ℓ ≠ ℓ_a := by
  have hdisj_sl : h_s.Disjoint h_loan := by
    refine ⟨?_, ?_⟩
    · intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at hloan₁
        have hs₁ := State.lookup_of_update hupd
        rw [hs₁] at hloan₁; injection hloan₁ with heq; injection heq with heq_l
        exact hne_s heq_l.symm
      · have hs₁ : Ω₁.lookup (h_s.append (Hole.ValHole.prepend δ vh')) = some (.loanShr ℓ v₁) := hloan₁
        rw [State.lookup_append (State.lookup_of_update hupd), Val.lookup_prepend] at hs₁
        cases δ <;> simp [Val.lookup] at hs₁
        rw [Hole.append_prepend, Hole.insideSharedValue_step_loanShr_append] at hnotInShr
        cases hnotInShr
    · intro hp
      obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at heq; subst heq
        have hs₁ := State.lookup_of_update hupd
        rw [hs₁] at hloan₁; injection hloan₁ with heq; injection heq with heq_l
        exact hne_s heq_l.symm
      · have hs₁ := State.lookup_of_update hupd
        rw [heq, State.lookup_append hloan₁, Val.lookup_prepend] at hs₁
        cases δ <;> simp [Val.lookup] at hs₁
        have hc := Val.canEndMutBor_of_lookup hv₁_valid hs₁; simp [Val.canEndMutBor] at hc
  obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
  have hloan_c : Ω_c.lookup h_loan = some (.loanShr ℓ v₁) := by
    rw [State.lookup_of_update_disjoint hdisj_sl hupd_c,
        ← State.lookup_of_update_disjoint hdisj_sl hupd, hloan₁]
  intro heq
  have hcon : Ω_c.containsLoanShr ℓ :=
    State.containsLoanShr_of_lookup_val hloan_c (by simp [Val.containsLoanShr])
  rw [heq] at hcon
  exact (huniqInner Ω_c hupd_c ℓ_a hmem).1 hcon

theorem ToAbs.exists_containsLoan {v : Val} {As : List RegionAbs} {ℓ : Loan}
    (hto : ToAbs v As) (hcon : v.containsLoan ℓ = Bool.true) :
    ∃ A ∈ As, A.containsLoan ℓ = Bool.true := by
  induction hto with
  | empty hp => rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ] at hcon; cases hcon
  | plain _ _ hp => rw [Val.containsLoan_false_of_isPlainVal hp ℓ] at hcon; cases hcon
  | sumLeft _ ih | sumRight _ ih => exact ih hcon
  | pair _ _ _ ihl ihr =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hcon
    rcases hcon with hl | hr
    · obtain ⟨A, hA, hc⟩ := ihl hl; exact ⟨A, List.mem_append_left _ hA, hc⟩
    · obtain ⟨A, hA, hc⟩ := ihr hr; exact ⟨A, List.mem_append_right _ hA, hc⟩
  | sharedBorrow a r ℓ' τ' =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, hcon]⟩
  | sharedLoan a r ℓ' w =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, hcon]⟩
  | mutLoan a r ℓ' τ' =>
    exact ⟨_, List.mem_singleton.mpr rfl, by simp [RegionAbs.containsLoan, hcon]⟩
  | @mutBorrow ℓ' w As_in a r τ' _ _ _ _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hcon
    rcases hcon with hEq | hw
    · refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      simp [RegionAbs.containsLoan, Val.containsLoan, hEq]
    · obtain ⟨B, hB, hBc⟩ := ih hw
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hBc
      obtain ⟨z, hz, hzc⟩ := hBc
      refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
      simp only [RegionAbs.containsLoan, List.any_cons, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨z, List.mem_flatMap.mpr ⟨B, hB, hz⟩, hzc⟩

theorem MergeAbs.loanShr_mem_right {A₀ A₁ A : RegionAbs} {ℓ : Loan} {w : Val}
    (hm : MergeAbs A₀ A₁ A) (hmem : .loanShr ℓ w ∈ A₀.vals) : .loanShr ℓ w ∈ A.vals := by
  induction hm with
  | union _ _ _ => exact List.mem_append_left _ hmem
  | @mutCancel B₀ _ _ _ _ pre₀ suf₀ _ _ hvals₀ _ _ ih =>
    apply ih
    rw [hvals₀] at hmem
    simp only [List.mem_append, List.mem_singleton] at hmem ⊢
    rcases hmem with (hpre | hEq) | hsuf
    · exact Or.inl hpre
    · cases hEq
    · exact Or.inr hsuf
  | sharedCancel _ _ _ ih => exact ih hmem

theorem MergeAbs.containsLoanMut_of_cancelled {A₀ A₁ A : RegionAbs} {ℓ : Loan}
    (hm : MergeAbs A₀ A₁ A)
    (hA : A.containsLoan ℓ = Bool.false)
    (h01 : A₀.containsLoan ℓ = Bool.true ∨ A₁.containsLoan ℓ = Bool.true) :
    A₀.containsLoanMut ℓ = Bool.true := by
  induction hm with
  | union B₀ B₁ _ =>
    simp only [RegionAbs.containsLoan, List.any_append, Bool.or_eq_false_iff] at hA
    rcases h01 with h₀ | h₁
    · unfold RegionAbs.containsLoan at h₀; rw [hA.1] at h₀; cases h₀
    · unfold RegionAbs.containsLoan at h₁; rw [hA.2] at h₁; cases h₁
  | @mutCancel B₀ B₁ B ℓ' τ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ ih =>
    by_cases hEq : ℓ == ℓ'
    · simp only [RegionAbs.containsLoanMut, hvals₀, List.any_eq_true]
      exact ⟨.loanMut ℓ' τ, by simp, by simp [Val.containsLoanMut, hEq]⟩
    · have hc : ({ B₀ with vals := pre₀ ++ suf₀ } : RegionAbs).containsLoan ℓ = Bool.true ∨
          ({ B₁ with vals := pre₁ ++ suf₁ } : RegionAbs).containsLoan ℓ = Bool.true := by
        rcases h01 with h₀ | h₁
        · left
          simp only [RegionAbs.containsLoan, hvals₀, List.any_append, List.any_cons, List.any_nil,
            Val.containsLoan, hEq, Bool.or_false] at h₀ ⊢
          exact h₀
        · right
          simp only [RegionAbs.containsLoan, hvals₁, List.any_append, List.any_cons, List.any_nil,
            Val.containsLoan, hEq, Bool.or_false] at h₁ ⊢
          exact h₁
      have hm₀ := ih hA hc
      simp only [RegionAbs.containsLoanMut, List.any_append] at hm₀
      simp only [RegionAbs.containsLoanMut, hvals₀, List.any_append, List.any_cons, List.any_nil,
        Bool.or_false]
      rcases Bool.or_eq_true_iff.mp hm₀ with hp | hs
      · simp [hp]
      · simp [hs]
  | @sharedCancel B₀ B₁ B ℓ' τ' w pre₁ suf₁ hloan hvals₁ hm' ih =>
    by_cases hEq : ℓ == ℓ'
    · exfalso
      have heq := eq_of_beq hEq; subst heq
      have hmemA := hm'.loanShr_mem_right hloan
      have hcA : B.containsLoan ℓ = Bool.true := by
        simp only [RegionAbs.containsLoan, List.any_eq_true]
        exact ⟨.loanShr ℓ w, hmemA, by simp [Val.containsLoan]⟩
      rw [hA] at hcA; cases hcA
    · apply ih hA
      rcases h01 with h₀ | h₁
      · exact Or.inl h₀
      · right
        simp only [RegionAbs.containsLoan, hvals₁, List.any_append, List.any_cons, List.any_nil,
          Val.containsLoan, hEq, Bool.or_false] at h₁ ⊢
        exact h₁

private theorem Val.canTakeImmBor_of_isPlainVal_priv {w : Val} (hplain : w.isPlainVal = Bool.true) :
    w.canTakeImmBor = Bool.true := by
  induction w <;> simp_all [Val.isPlainVal, Val.canTakeImmBor]

theorem SharedReborrowVal.canTakeImmBor_all {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hp : SharedReborrowVal Ω v v_k v_f splits) :
    v_k.canTakeImmBor = Bool.true ∧ v_f.canTakeImmBor = Bool.true := by
  induction hp with
  | lit _ | borrowShr _ _ => exact ⟨rfl, rfl⟩
  | sym hplain _ _ _ => exact ⟨Val.canTakeImmBor_of_isPlainVal_priv hplain, rfl⟩
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih =>
    simpa [Val.canTakeImmBor] using ih
  | pair _ _ _ ih₁ ih₂ =>
    simp [Val.canTakeImmBor, ih₁.1, ih₁.2, ih₂.1, ih₂.2]

theorem SharedReborrowVal.containsLoan_false_of_both {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hp : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan)
    (hk : v_k.containsLoan ℓ = Bool.false) (hf : v_f.containsLoan ℓ = Bool.false) :
    v.containsLoan ℓ = Bool.false := by
  induction hp with
  | lit _ | borrowShr _ _ => exact hk
  | @sym w _ _ hplain _ _ _ => exact Val.containsLoan_false_of_isPlainVal hplain ℓ
  | left _ _ ih | right _ _ ih => exact ih hk hf
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hk hf ⊢
    exact ⟨ih₁ hk.1 hf.1, ih₂ hk.2 hf.2⟩
  | loanShr_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hk ⊢
    exact ⟨hk.1, ih hk.2 hf⟩
  | loanShr_fresh _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hf ⊢
    exact ⟨hf.1, ih hk hf.2⟩
  | loanShr_split_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hk hf ⊢
    exact ⟨hk.1, ih hk.2 hf.2⟩
  | loanShr_split_fresh _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hk hf ⊢
    exact ⟨hf.1, ih hk.2 hf.2⟩

theorem SharedReborrowVal.splits_ne_of_containsLoan_false
    {Ω : State} {v v_k v_f : Val} {splits : List (Loan × Loan)}
    (hp : SharedReborrowVal Ω v v_k v_f splits) (ℓ : Loan)
    (hk : v_k.containsLoan ℓ = Bool.false) (hf : v_f.containsLoan ℓ = Bool.false) :
    ∀ p ∈ splits, ℓ ≠ p.1 ∧ ℓ ≠ p.2 := by
  induction hp with
  | lit _ | borrowShr _ _ | sym _ _ _ _ => intro _ h; cases h
  | left _ _ ih | right _ _ ih => exact ih hk hf
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hk hf
    intro p hp
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · exact ih₁ hk.1 hf.1 p hp₁
    · exact ih₂ hk.2 hf.2 p hp₂
  | loanShr_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hk
    exact ih hk.2 hf
  | loanShr_fresh _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hf
    exact ih hk hf.2
  | loanShr_split_keep _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk hf
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp_rest
    · exact ⟨hk.1, hf.1⟩
    · exact ih hk.2 hf.2 p hp_rest
  | loanShr_split_fresh _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk hf
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp_rest
    · exact ⟨hf.1, hk.1⟩
    · exact ih hk.2 hf.2 p hp_rest

theorem activateReserved_comm_substLoan
    {Ω_l Ω'_r : State} {ℓ_new ℓ_old : Loan}
    (hfresh_new : Ω_l.FreshLoan ℓ_new)
    (hvalid_old : Ω_l.ValidSubstLoan ℓ_old)
    (hstep : IsActivateReservedStep (Ω_l.substLoan ℓ_new ℓ_old) Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧
      Ω'_r = Ω'_l.substLoan ℓ_new ℓ_old ∧ Ω'_l.FreshLoan ℓ_new ∧ Ω'_l.ValidSubstLoan ℓ_old := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, ℓ, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  rw [State.lookup_substLoan, Option.map_eq_some_iff] at hloan hbor
  obtain ⟨u_loan, hloan_l_raw, hu_loan_eq⟩ := hloan
  obtain ⟨u_bor, hbor_l_raw, hu_bor_eq⟩ := hbor
  cases u_loan <;> simp [Val.substLoan] at hu_loan_eq
  rename_i ℓ_l v_l
  rcases hu_loan_eq with ⟨hℓ_l, rfl⟩
  cases u_bor <;> simp [Val.substLoan] at hu_bor_eq
  rename_i ℓ_b τ_b_l
  obtain ⟨hu_bor_eq, hτ_eq⟩ := hu_bor_eq; subst τ_b_l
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
    · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hu_bor_eq
      exact False.elim (hne_b_new (hu_bor_eq.trans hℓ_l.symm))
    · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hu_bor_eq
      exact False.elim (hne_l_new (hℓ_l.trans hu_bor_eq.symm))
    · simp only [hl, ↓reduceIte] at hℓ_l; simp only [hb, ↓reduceIte] at hu_bor_eq
      exact hu_bor_eq.trans hℓ_l.symm
  cases hℓ_b_eq_l
  have hvalid_l : v_l.canEndMutBor = Bool.true := by
    rwa [Val.canEndMutBor_substLoan] at hvalid
  have hsize_l : v_l.sizeof = τ.sizeof := by
    rwa [Val.sizeof_substLoan] at hsize
  have hty_l : EqUpToRegions (stateValTy Ω_l v_l) τ := by
    rw [eqUpToRegions_stateValTy_iff] at hty ⊢
    rwa [Val.ty_substLoan] at hty
  have hdisj_bor_loan := activateReserved_disj_bor_loan hloan_l_raw hbor_l_raw hvalid_l
  obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l_raw (.bot (.refMut 0 τ_b))
  have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ_l v_l) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l_raw]
  obtain ⟨Ω₂_l, hclear₂_l, hlook_2l_loan⟩ := State.update_lookup_self hloan_1l v_l
  have hc1_eq : Ω₁_r = Ω₁_l.substLoan ℓ_new ℓ_old := by
    have h := State.update_substLoan Ω_l h_borrow (.bot (.refMut 0 τ_b)) ℓ_new ℓ_old
    simp only [Val.substLoan, hclear₁, hclear₁_l, Option.map_some, Option.some.injEq] at h
    exact h
  subst hc1_eq
  have hc2_eq : Ω₂_r = Ω₂_l.substLoan ℓ_new ℓ_old := by
    have h := State.update_substLoan Ω₁_l h_loan v_l ℓ_new ℓ_old
    simp only [hclear₂, hclear₂_l, Option.map_some, Option.some.injEq] at h
    exact h
  subst hc2_eq
  obtain ⟨Ω₃_l, hupd₁_l, hlook_3l_bor⟩ := State.update_lookup_self hbor_l_raw (.borrowMut ℓ_l v_l)
  have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ_l v_l) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l_raw]
  obtain ⟨Ω'_l, hupd₂_l, hlook'_loan⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ_l τ)
  have hℓ_l_beq : (if ℓ_l == ℓ_old then ℓ_new else ℓ_l) = ℓ := by
    by_cases h : ℓ_l = ℓ_old <;> simp_all
  have hu1_eq : Ω₃_r = Ω₃_l.substLoan ℓ_new ℓ_old := by
    have h := State.update_substLoan Ω_l h_borrow (.borrowMut ℓ_l v_l) ℓ_new ℓ_old
    simp only [Val.substLoan, hℓ_l_beq, hupd₁, hupd₁_l, Option.map_some, Option.some.injEq] at h
    exact h
  subst hu1_eq
  have hu2_eq : Ω'_r = Ω'_l.substLoan ℓ_new ℓ_old := by
    have h := State.update_substLoan Ω₃_l h_loan (.loanMut ℓ_l τ) ℓ_new ℓ_old
    simp only [Val.substLoan, hℓ_l_beq, hupd₂, hupd₂_l, Option.map_some, Option.some.injEq] at h
    exact h
  subst hu2_eq
  have hvl_no_new : v_l.containsLoan ℓ_new = Bool.false := by
    have hc := hfresh_new.containsLoan_false_of_lookup hloan_l_raw
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
  have hfresh_new' : Ω'_l.FreshLoan ℓ_new := by
    have hf₃ := State.FreshLoan.of_update hfresh_new hupd₁_l
      (by simp [Val.containsLoan, hne_l_new.symm, hvl_no_new])
    exact State.FreshLoan.of_update hf₃ hupd₂_l
      (by simp [Val.containsLoan, hne_l_new.symm])
  have huniq_loan : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs
  have huniq_bor : h_borrow.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs
  by_cases hEqOld : ℓ_l = ℓ_old
  · subst hEqOld
    simp only [↓reduceIte] at hℓ_l; subst hℓ_l
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ_l := State.FreshLoan.of_substLoan_new hnoLoan
    have hvl_no_old : v_l.containsLoan ℓ_l = Bool.false :=
      hnoLoan_l.containsLoan_false_of_lookup hlook_2l_loan
    have h13 : Ω₁_l.update h_borrow (.borrowMut ℓ_l v_l) = some Ω₃_l :=
      (State.update_idem hclear₁_l _).trans hupd₁_l
    obtain ⟨Ω_mid, hm₁, hm₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hclear₂_l h13
    have hm_end : Ω_mid.update h_loan (.loanMut ℓ_l τ) = some Ω'_l :=
      (State.update_idem hm₂ _).trans hupd₂_l
    have hlook_2l_bor : Ω₂_l.lookup h_borrow = some (.bot (.refMut 0 τ_b)) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hclear₂_l]
      exact State.lookup_of_update hclear₁_l
    have hlook_mid_loan : Ω_mid.lookup h_loan = some v_l := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hm₁, hlook_2l_loan]
    have hvalid_old' : Ω'_l.ValidSubstLoan ℓ_l := by
      refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · apply Classical.byContradiction; intro hno
        exact IsZeroOf.not_of_lookup_pos (valStepAdditive_countLoanMut ℓ_l).toHoleAdditive
          hlook'_loan (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
          (by simp [Val.countLoanMut]) (isZeroOf_countLoanMut_iff.mpr hno)
      · rw [atMostOneBorrowMut_iff]
        have hz2 : IsZeroOf (Val.countBorrowMut ℓ_l) Ω₂_l :=
          isZeroOf_countBorrowMut_iff.mpr (fun hc => hnoLoan_l (State.containsLoan_of_containsBorrowMut hc))
        have hvl_bm : v_l.countBorrowMut ℓ_l = 0 := by
          apply Val.countBorrowMut_eq_zero_of_containsBorrowMut_false
          cases hc : v_l.containsBorrowMut ℓ_l with
          | false => rfl
          | true => rw [Val.containsLoan_of_containsBorrowMut hc] at hvl_no_old; cases hvl_no_old
        have hamo_mid := AtMostOneOf.of_zero_update (valStepAdditive_countBorrowMut ℓ_l)
          hz2 hlook_2l_bor hm₁ (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
          (by simp [Val.countBorrowMut, hvl_bm])
        exact hamo_mid.of_update_le (valStepAdditive_countBorrowMut ℓ_l)
          hlook_mid_loan hm_end (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
          (by simp [Val.countBorrowMut])
      · rw [← isZeroOf_countLoanShr_iff]
        have hz2 : IsZeroOf (Val.countLoanShr ℓ_l) Ω₂_l :=
          isZeroOf_countLoanShr_iff.mpr (State.not_containsLoanShr_of_freshLoan hnoLoan_l)
        have hvl_ls : v_l.countLoanShr ℓ_l = 0 := by
          cases hc : v_l.countLoanShr ℓ_l with
          | zero => rfl
          | succ _ =>
            have hcon := Val.containsLoan_of_containsLoanShr
              (Val.containsLoanShr_iff_countLoanShr_pos.mpr (by rw [hc]; omega))
            rw [hvl_no_old] at hcon; cases hcon
        have hz_mid := (IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ_l)
          hlook_2l_bor hm₁ (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
          (by simp [Val.countLoanShr, hvl_ls])).mpr hz2
        exact (IsZeroOf.iff_of_update_eq (valHoleAdditive_countLoanShr ℓ_l)
          hlook_mid_loan hm_end (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
          (by simp [Val.countLoanShr, hvl_ls])).mpr hz_mid
      · have hn2 : ¬ Ω₂_l.containsBorrowShrRes ℓ_l := fun hc => by
          rcases hc with ⟨i, w, hg, hw⟩ | ⟨A, hA, hAw⟩
          · exact hnoLoan_l (Or.inl ⟨i, w, hg, Val.containsLoan_of_containsBorrowShrRes hw⟩)
          · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hAw
            obtain ⟨w, hw, hwc⟩ := hAw
            exact hnoLoan_l (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, Val.containsLoan_of_containsBorrowShrRes hwc⟩⟩)
        have hvl_bs : v_l.containsBorrowShrRes ℓ_l = Bool.false := by
          cases hc : v_l.containsBorrowShrRes ℓ_l with
          | false => rfl
          | true => rw [Val.containsLoan_of_containsBorrowShrRes hc] at hvl_no_old; cases hvl_no_old
        have hn_mid := State.not_containsBorrowShrRes_of_update_any hm₁ hn2
          (by simp [Val.containsBorrowShrRes, hvl_bs])
        exact State.not_containsBorrowShrRes_of_update_any hm_end hn_mid rfl
    exact ⟨Ω'_l,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ_l, τ, τ_b, v_l,
        hloan_l_raw, hbor_l_raw, hloanNotAbs, hborNotAbs, hvalid_l, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l, hty_l⟩,
      rfl, hfresh_new', hvalid_old'⟩
  · simp only [hEqOld, ↓reduceIte] at hℓ_l; subst hℓ_l
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ_l :=
      State.FreshLoan.of_substLoan_other hne_l_new hEqOld hnoLoan
    have hneq_sym : (ℓ_old == ℓ_l) = Bool.false := beq_false_of_ne (Ne.symm hEqOld)
    have hvalid_old' : Ω'_l.ValidSubstLoan ℓ_old :=
      hvalid_old.of_relocate_disjoint hdisj_bor_loan hloan_l_raw hbor_l_raw hupd₁_l hupd₂_l
        huniq_loan huniq_bor
        (by simp [Val.containsLoan, Ne.symm hEqOld])
        (by simp [Val.containsLoan, Ne.symm hEqOld])
        (by simp [Val.countLoanMut])
        (by simp [Val.countBorrowMut, hneq_sym])
        (by simp [Val.countLoanShr, hneq_sym])
        (by simp [Val.countBorrowShrRes])
    exact ⟨Ω'_l,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ_l, τ, τ_b, v_l,
        hloan_l_raw, hbor_l_raw, hloanNotAbs, hborNotAbs, hvalid_l, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l, hty_l⟩,
      rfl, hfresh_new', hvalid_old'⟩

theorem activateReserved_comm_reborrowMutBorrow
    {Ω_l Ω₁ Ω'_r : State} {h_m : Hole} {ℓ₀ ℓ₁ : Loan} {v_m : Val} {τ_m : Ty} {u : Unnamed}
    (hlook_m : Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hfresh₁ : Ω_l.FreshLoan ℓ₁)
    (hupd_m : Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize_m : v_m.sizeof = τ_m.sizeof)
    (huniq_m : h_m.UniqueAbsIn Ω_l)
    (hty_m : EqUpToRegions (stateValTy Ω_l v_m) τ_m)
    (hΩ_r : (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ_m))).WF)
    (hstep : IsActivateReservedStep (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ_m))) Ω'_r) :
    ∃ Ω'_l Ω'_1 h'_m v'_m, IsActivateReservedStep Ω_l Ω'_l ∧
      Ω'_r = Ω'_1.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ_m)) ∧
      Ω'_l.lookup h'_m = some (.borrowMut ℓ₀ v'_m) ∧
      Ω'_l.FreshLoan ℓ₁ ∧
      Ω'_l.update h'_m (.borrowMut ℓ₁ v'_m) = some Ω'_1 ∧
      Ω'_1 (.unnamed u) = Option.none ∧
      v'_m.sizeof = τ_m.sizeof ∧
      h'_m.UniqueAbsIn Ω'_l ∧
      EqUpToRegions (stateValTy Ω'_l v'_m) τ_m := by
  let w_u : Val := .borrowMut ℓ₀ (.loanMut ℓ₁ τ_m)
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, ℓ, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hvb_ty : EqUpToRegions v_r.ty τ_b :=
    hΩ_r.eqUpToRegions_of_loanShr_borrowShrRes hloan (Or.inr hbor)
  have hlook_wu : (Ω₁.set (.unnamed u) w_u).lookup (.id (.unnamed u)) = some w_u :=
    State.set_self Ω₁ (.unnamed u) w_u
  have hroot_loan : h_loan.root ≠ .id (.unnamed u) := by
    intro hr
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_loan
    rw [hr, Hole.ofRoot] at h_eq
    have hl := hloan
    rw [h_eq, State.lookup_append hlook_wu] at hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup, w_u] at hl
    · rw [Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup, w_u] at hl
      rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', _, rfl⟩
      · simp [Val.lookup] at hl
      · rw [Val.lookup_prepend] at hl; cases δ' <;> simp [Val.lookup] at hl
  have hroot_bor : h_borrow.root ≠ .id (.unnamed u) := by
    intro hr
    obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h_borrow
    rw [hr, Hole.ofRoot] at h_eq
    have hl := hbor
    rw [h_eq, State.lookup_append hlook_wu] at hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup, w_u] at hl
    · rw [Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup, w_u] at hl
      rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', _, rfl⟩
      · simp [Val.lookup] at hl
      · rw [Val.lookup_prepend] at hl; cases δ' <;> simp [Val.lookup] at hl
  have hloan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_set_ne_root Ω₁ w_u hroot_loan] at hloan
  have hbor_1 : Ω₁.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rwa [State.lookup_set_ne_root Ω₁ w_u hroot_bor] at hbor
  rw [State.update_set_ne_root Ω₁ w_u (.bot (.refMut 0 τ_b)) hroot_bor] at hclear₁
  rcases Option.map_eq_some_iff.mp hclear₁ with ⟨Ω₁_1, hclear₁_1, rfl⟩
  rw [State.update_set_ne_root Ω₁_1 w_u v_r hroot_loan] at hclear₂
  rcases Option.map_eq_some_iff.mp hclear₂ with ⟨Ω₂_1, hclear₂_1, rfl⟩
  have hwu_no_ℓ : w_u.containsLoan ℓ = Bool.false :=
    hnoLoan.containsLoan_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₂_1 (.unnamed u) w_u)
  have hne₀ : ℓ ≠ ℓ₀ := fun he => by subst he; simp [w_u, Val.containsLoan] at hwu_no_ℓ
  have hne₁ : ℓ ≠ ℓ₁ := fun he => by subst he; simp [w_u, Val.containsLoan] at hwu_no_ℓ
  have hnoLoan_1 : Ω₂_1.FreshLoan ℓ := by
    rintro (⟨id', z, hg, hcon⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid
        rw [State.update_apply_ne_root hclear₂_1 hroot_loan,
            State.update_apply_ne_root hclear₁_1 hroot_bor, hfreshAnon] at hg
        cases hg
      · exact hnoLoan (Or.inl ⟨id', z, by rw [State.set_ne Ω₂_1 w_u hid, hg], hcon⟩)
    · exact hnoLoan (Or.inr hA)
  rw [State.update_set_ne_root Ω₁ w_u (.borrowMut ℓ v_r) hroot_bor] at hupd₁
  rcases Option.map_eq_some_iff.mp hupd₁ with ⟨Ω₃_1, hupd₁_1, rfl⟩
  rw [State.update_set_ne_root Ω₃_1 w_u (.loanMut ℓ τ) hroot_loan] at hupd₂
  rcases Option.map_eq_some_iff.mp hupd₂ with ⟨Ω'_1, hupd₂_1, rfl⟩
  have hfreshAnon' : Ω'_1 (.unnamed u) = Option.none := by
    rw [State.update_apply_ne_root hupd₂_1 hroot_loan,
        State.update_apply_ne_root hupd₁_1 hroot_bor, hfreshAnon]
  have hlook_m₁ : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd_m
  have hnot_bor_pref : ¬ h_borrow.IsPrefixOf h_m := by
    intro hp
    obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [heq, State.lookup_append hbor_1 vh] at hlook_m₁
    obtain ⟨_, hc⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_m₁
    cases hc
  have hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁ :=
    ⟨huniq_m, hfresh₁, v_m, hlook_m, hupd_m, hsize_m, eqUpToRegions_stateValTy_iff.mp hty_m⟩
  by_cases hp_loan : h_loan.IsPrefixOf h_m
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp_loan
    have hdisj_bor_loan := activateReserved_disj_bor_loan hloan_1 hbor_1 hvalid
    have hdisj_m_bor : (h_loan.append vh).Disjoint h_borrow := by
      refine ⟨fun hp => ?_, hnot_bor_pref⟩
      obtain ⟨vh₂, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [Hole.append_assoc] at hdisj_bor_loan
      exact hdisj_bor_loan.2 (Hole.isPrefixOf_append h_loan (vh.append vh₂))
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
      rwa [State.lookup_of_update_disjoint hdisj_m_bor hupd_m] at hbor_1
    cases hloan_l_opt : Ω_l.lookup h_loan with
    | none => rw [State.lookup_append_none hloan_l_opt] at hlook_m; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some (.borrowMut ℓ₀ v_m) := by
        rwa [State.lookup_append hloan_l_opt] at hlook_m
      obtain ⟨w_r, hw_upd, hupd_loan_1⟩ := State.update_append_inv hloan_l_opt vh hupd_m
      have hw_r_eq : w_r = .loanShr ℓ v_r :=
        Option.some.inj ((State.lookup_of_update hupd_loan_1).symm.trans hloan_1)
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (by rintro ⟨⟩)
      have hvalid_l : v_l.canEndMutBor = Bool.true := by
        have hvm_can : v_m.canEndMutBor = Bool.true := by
          have hc := Val.canEndMutBor_of_lookup hvalid (Val.lookup_of_update hv_upd)
          simpa [Val.canEndMutBor] using hc
        exact Val.canEndMutBor_of_lookup_update hv_look (by simp [Val.canEndMutBor, hvm_can]) hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd rfl
        omega
      have hty_l : EqUpToRegions (stateValTy Ω_l v_l) τ :=
        eqUpToRegions_stateValTy_iff.mpr
          ((Val.eqUpToRegions_ty_of_update hv_look hv_upd (.refl _)).symm.trans
            (eqUpToRegions_stateValTy_iff.mp hty))
      obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l_opt]
      obtain ⟨Ω₂_l, hclear₂_l, hlook_2l⟩ := State.update_lookup_self hloan_1l v_l
      obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan hclear₁_l hupd_loan_1
      rw [hclear₁_1] at hc₂; injection hc₂ with e1; subst e1
      have hupd_2_to_1 : Ω₂_l.update (h_loan.append vh') (.borrowMut ℓ₁ v_m) = some Ω₂_1 := by
        rw [State.update_append hlook_2l vh' hv_upd]
        exact (State.update_idem hclear₂_l v_r).trans ((State.update_idem hc₁ v_r).symm.trans hclear₂_1)
      have hlook_2_vh : Ω₂_l.lookup (h_loan.append vh') = some (.borrowMut ℓ₀ v_m) := by
        rw [State.lookup_append hlook_2l]; exact hv_look
      have hvm_no_ℓ : v_m.containsLoan ℓ = Bool.false := by
        have hlook_bm2 : Ω₂_1.lookup (h_loan.append vh') = some (.borrowMut ℓ₁ v_m) :=
          State.lookup_of_update hupd_2_to_1
        have hc := hnoLoan_1.containsLoan_false_of_lookup hlook_bm2
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      have hnotAbs_2_vh : (h_loan.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hloanNotAbs
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
        State.FreshLoan.of_lookup_false_update hlook_2_vh hupd_2_to_1
          (by simp [Val.containsLoan, beq_false_of_ne hne₀, hvm_no_ℓ])
          (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs_2_vh] at hc; cases hc) hnoLoan_1
      obtain ⟨Ω₃_l, hupd₁_l, hlook_3l_bor⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_l)
      have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l_opt]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
      have hlook_final_bor : Ω'_l.lookup h_borrow = some (.borrowMut ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hupd₂_l, hlook_3l_bor]
      have hlook_final_vh : Ω'_l.lookup ((Hole.step h_borrow .borrowMut).append vh') = some (.borrowMut ℓ₀ v_m) := by
        have hstep_bor : Ω'_l.lookup (.step h_borrow .borrowMut) = some v_l := by
          simp [State.lookup, hlook_final_bor]
        rw [State.lookup_append hstep_bor]; exact hv_look
      have hupd_final_vh : Ω'_l.update ((Hole.step h_borrow .borrowMut).append vh') (.borrowMut ℓ₁ v_m) =
          some Ω'_1 := by
        have hbor_upd : (Val.borrowMut ℓ v_l).update (Hole.ValHole.prepend .borrowMut vh') (.borrowMut ℓ₁ v_m) =
            some (.borrowMut ℓ v_r) := by
          rw [Val.update_prepend]; simp [hv_upd]
        rw [← Hole.append_prepend, State.update_append hlook_final_bor _ hbor_upd]
        obtain ⟨Ω_vr, h_vr, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
        obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hupd_loan_1 h_vr
        rw [hupd₁_1] at he₁; injection he₁ with e3; subst e3
        have h_vr_loan : Ω_vr.update h_loan (.loanMut ℓ τ) = some Ω'_1 :=
          (State.update_idem he₂ (.loanMut ℓ τ)).symm.trans hupd₂_1
        have h3l_bor : Ω₃_l.update h_borrow (.borrowMut ℓ v_r) = some Ω_vr :=
          (State.update_idem hupd₁_l (.borrowMut ℓ v_r)).trans h_vr
        obtain ⟨Ω_end, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hupd₂_l h3l_bor
        rw [h_vr_loan] at hf₂; injection hf₂ with e4; subst e4
        exact hf₁
      have hvl_no_1 : v_l.containsLoan ℓ₁ = Bool.false := by
        have hc := hfresh₁.containsLoan_false_of_lookup hloan_l_opt
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      have hfresh₁' : Ω'_l.FreshLoan ℓ₁ := by
        have hf₃ := State.FreshLoan.of_update hfresh₁ hupd₁_l
          (by simp [Val.containsLoan, hne₁.symm, hvl_no_1])
        exact State.FreshLoan.of_update hf₃ hupd₂_l
          (by simp [Val.containsLoan, hne₁.symm])
      exact ⟨Ω'_l, Ω'_1, (Hole.step h_borrow .borrowMut).append vh', v_m,
        ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ, τ, τ_b, v_l,
          hloan_l_opt, hbor_l, hloanNotAbs, hborNotAbs, hvalid_l, hnotInShr,
          hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l, hty_l⟩,
        rfl, hlook_final_vh, hfresh₁', hupd_final_vh, hfreshAnon', hsize_m,
        Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hborNotAbs),
        (eqUpToRegions_stateValTy_iff (Ω := Ω'_l)).mpr ((eqUpToRegions_stateValTy_iff (Ω := Ω_l)).mp hty_m)⟩
  · have hdisj_bor_loan := activateReserved_disj_bor_loan hloan_1 hbor_1 hvalid
    have hloan_l_direct : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      by_cases hp : h_m.IsPrefixOf h_loan
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · exact False.elim (hp_loan (Hole.isPrefixOf_refl h_m))
        · have hl := hloan_1
          rw [State.lookup_append hlook_m₁, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          rw [State.lookup_append hlook_m, Val.lookup_prepend]; simpa [Val.lookup] using hl
      · have hdisj : h_m.Disjoint h_loan := ⟨hp, hp_loan⟩
        rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hloan_1
    have hvr_no_1 : v_r.containsLoan ℓ₁ = Bool.false := by
      have hc := hfresh₁.containsLoan_false_of_lookup hloan_l_direct
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    obtain ⟨Ω₁_l, hbor_l, hclear₁_l, hm₁⟩ :=
      hm.step_pullback hbor_1 hclear₁_1 hnot_bor_pref rfl rfl (.refl _)
    have hloan_1_1 : Ω₁_1.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_1, hloan_1]
    obtain ⟨Ω₂_l, _, hclear₂_l, hm₂⟩ :=
      hm₁.step_pullback hloan_1_1 hclear₂_1 hp_loan rfl hvr_no_1 (.refl _)
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ := hm₂.freshLoan hne₀ hnoLoan_1
    obtain ⟨Ω₃_l, _, hupd₁_l, hm₃⟩ :=
      hm.step_pullback hbor_1 hupd₁_1 hnot_bor_pref rfl
        (by simp [Val.containsLoan, hne₁.symm, hvr_no_1])
        (EqUpToRegions.refMut 0 0 hvb_ty)
    have hloan_3_1 : Ω₃_1.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_1, hloan_1]
    obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ :=
      hm₃.step_pullback hloan_3_1 hupd₂_1 hp_loan hsize.symm
        (by simp [Val.containsLoan, hne₁.symm])
        ((eqUpToRegions_stateValTy_iff (Ω := Ω₁.set (.unnamed u) w_u)).mp hty).symm
    obtain ⟨huniq'_m, hfresh'₁, v'_m, hlook'_m, hupd'_m, hsize'_m, hty'_m⟩ := hm'
    exact ⟨Ω'_l, Ω'_1, h_m, v'_m,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, ℓ, τ, τ_b, v_r,
        hloan_l_direct, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize,
        (eqUpToRegions_stateValTy_iff (Ω := Ω_l)).mpr ((eqUpToRegions_stateValTy_iff (Ω := Ω₁.set (.unnamed u) w_u)).mp hty)⟩,
      rfl, hlook'_m, hfresh'₁, hupd'_m, hfreshAnon', hsize'_m, huniq'_m,
      (eqUpToRegions_stateValTy_iff (Ω := Ω'_l)).mpr hty'_m⟩

theorem activateReserved_comm_wrapLoanShr
    {Ω_l Ω₁ Ω'₁ : State} {h_wrap : Hole} {v_s : Val} {ℓ_s ℓ : Loan}
    (hlook_s : Ω_l.lookup h_wrap = some v_s)
    (hupd_s : Ω_l.update h_wrap (.loanShr ℓ_s v_s) = some Ω₁)
    (huniq_s : h_wrap.UniqueAbsIn Ω_l)
    (hne_s : ℓ ≠ ℓ_s)
    (hstep : IsActivateReservedStepOn ℓ Ω₁ Ω'₁) :
    ∃ Ω'_l Ω₃_l v'_s h_loan h_bor τ τ_b v_r,
      IsActivateReservedStepOn ℓ Ω_l Ω'_l ∧
      h_loan.insideAbs = Bool.false ∧ h_bor.insideAbs = Bool.false ∧
      h_bor.Disjoint h_loan ∧
      v_r.canEndMutBor = Bool.true ∧ h_loan.insideSharedValue = Bool.false ∧
      Ω_l.lookup h_loan = some (.loanShr ℓ v_r) ∧
      Ω_l.lookup h_bor = some (.borrowRes ℓ τ_b) ∧
      Ω_l.update h_bor (.borrowMut ℓ v_r) = some Ω₃_l ∧
      Ω₃_l.update h_loan (.loanMut ℓ τ) = some Ω'_l ∧
      Ω'_l.lookup h_wrap = some v'_s ∧
      Ω'_l.update h_wrap (.loanShr ℓ_s v'_s) = some Ω'₁ ∧
      h_wrap.UniqueAbsIn Ω'_l ∧
      ((h_wrap.Disjoint h_bor ∧ v'_s = v_s) ∨
        ∃ vh_b, h_bor = h_wrap.append vh_b ∧ v_s.lookup vh_b = some (.borrowRes ℓ τ_b) ∧
          v_s.update vh_b (.borrowMut ℓ v_r) = some v'_s ∧ Ω_l.update h_wrap v'_s = some Ω₃_l) := by
  obtain ⟨Ω₁_1, Ω₂_1, Ω₃_1, h_loan, h_borrow, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hlook_s₁ : Ω₁.lookup h_wrap = some (.loanShr ℓ_s v_s) := State.lookup_of_update hupd_s
  have hdisj_wrap_loan : h_wrap.Disjoint h_loan := by
    refine ⟨?_, ?_⟩
    · intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at hloan; rw [hloan] at hlook_s₁
        cases hlook_s₁; exact hne_s rfl
      · have hl := hloan
        rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hl
        cases δ <;> simp [Val.lookup] at hl
        rw [Hole.append_prepend, Hole.insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared] at hnotInShr
        simp at hnotInShr
    · intro hp
      obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at heq; subst heq; rw [hloan] at hlook_s₁
        cases hlook_s₁; exact hne_s rfl
      · have hs := hlook_s₁
        rw [heq, State.lookup_append hloan, Val.lookup_prepend] at hs
        cases δ <;> simp [Val.lookup] at hs
        have hc := Val.canEndMutBor_of_lookup hvalid hs
        simp [Val.canEndMutBor] at hc
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_of_update_disjoint hdisj_wrap_loan hupd_s] at hloan
  rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hlook_s₁ with
    ⟨vh, rfl⟩ | hdisj_bor_wrap
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh_b, rfl⟩
    · simp [Hole.append] at hbor; rw [hbor] at hlook_s₁; cases hlook_s₁
    · have hb := hbor
      rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hb
      cases δ <;> simp [Val.lookup] at hb
      have hbor_l : Ω_l.lookup (h_wrap.append vh_b) = some (.borrowRes ℓ τ_b) := by
        rw [State.lookup_append hlook_s]; exact hb
      have hborNotAbs_l : (h_wrap.append vh_b).insideAbs = Bool.false := by
        rw [Hole.insideAbs_append] at hborNotAbs ⊢; exact hborNotAbs
      have hdisj_bor_loan_l : (h_wrap.append vh_b).Disjoint h_loan :=
        activateReserved_disj_bor_loan hloan_l hbor_l hvalid
      obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
      obtain ⟨vs_bot, hvs_bot, hupd_w_bot⟩ := State.update_append_inv hlook_s vh_b hclear₁_l
      have hls_bot : (Val.loanShr ℓ_s v_s).update (Hole.ValHole.prepend .loanShr vh_b) (.bot (.refMut 0 τ_b)) =
          some (.loanShr ℓ_s vs_bot) := by rw [Val.update_prepend]; simp [hvs_bot]
      have hclear₁_w : Ω₁.update h_wrap (.loanShr ℓ_s vs_bot) = some Ω₁_1 := by
        rw [← State.update_append hlook_s₁ _ hls_bot]; exact hclear₁
      have h1l_to_11 : Ω₁_l.update h_wrap (.loanShr ℓ_s vs_bot) = some Ω₁_1 :=
        (State.update_idem hupd_w_bot _).trans ((State.update_idem hupd_s _).symm.trans hclear₁_w)
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan_l hclear₁_l, hloan_l]
      obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      obtain ⟨Ω₂_end, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_wrap_loan h1l_to_11 hclear₂_l
      rw [hclear₂] at hc₁; injection hc₁ with e1; subst e1
      have hlook_2_w : Ω₂_l.lookup h_wrap = some vs_bot := by
        rw [State.lookup_of_update_disjoint hdisj_wrap_loan.symm hclear₂_l]
        exact State.lookup_of_update hupd_w_bot
      have hvs_bot_no_ℓ : vs_bot.containsLoan ℓ = Bool.false := by
        have hc := hnoLoan.containsLoan_false_of_lookup (State.lookup_of_update hc₂)
        simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
        State.FreshLoan.of_lookup_false_update hlook_2_w hc₂ hvs_bot_no_ℓ
          (fun _ hc => by
            have hn : h_wrap.insideAbs = Bool.false := by rw [Hole.insideAbs_append] at hborNotAbs; exact hborNotAbs
            rw [Hole.absId?_eq_none_of_not_insideAbs hn] at hc; cases hc) hnoLoan
      obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
      obtain ⟨v'_s, hv'_s, hupd_w_bm⟩ := State.update_append_inv hlook_s vh_b hupd₁_l
      have hls_bm : (Val.loanShr ℓ_s v_s).update (Hole.ValHole.prepend .loanShr vh_b) (.borrowMut ℓ v_r) =
          some (.loanShr ℓ_s v'_s) := by rw [Val.update_prepend]; simp [hv'_s]
      have hupd₁_w : Ω₁.update h_wrap (.loanShr ℓ_s v'_s) = some Ω₃_1 := by
        rw [← State.update_append hlook_s₁ _ hls_bm]; exact hupd₁
      have h3l_to_31 : Ω₃_l.update h_wrap (.loanShr ℓ_s v'_s) = some Ω₃_1 :=
        (State.update_idem hupd_w_bm _).trans ((State.update_idem hupd_s _).symm.trans hupd₁_w)
      have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan_l hupd₁_l, hloan_l]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
      obtain ⟨Ω'_end, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_wrap_loan h3l_to_31 hupd₂_l
      rw [hupd₂] at hd₁; injection hd₁ with e2; subst e2
      have hlook'_w : Ω'_l.lookup h_wrap = some v'_s := by
        rw [State.lookup_of_update_disjoint hdisj_wrap_loan.symm hupd₂_l]
        exact State.lookup_of_update hupd_w_bm
      exact ⟨Ω'_l, Ω₃_l, v'_s, h_loan, h_wrap.append vh_b, τ, τ_b, v_r,
        ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_wrap.append vh_b, τ, τ_b, v_r,
          hloan_l, hbor_l, hloanNotAbs, hborNotAbs_l, hvalid, hnotInShr,
          hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize, hty⟩,
        hloanNotAbs, hborNotAbs_l, hdisj_bor_loan_l, hvalid, hnotInShr,
        hloan_l, hbor_l, hupd₁_l, hupd₂_l,
        hlook'_w, hd₂, (huniq_s.of_update hupd₁_l).of_update hupd₂_l,
        Or.inr ⟨vh_b, rfl, hb, hv'_s, hupd_w_bm⟩⟩
  · have hdisj_wrap_bor : h_wrap.Disjoint h_borrow := hdisj_bor_wrap.symm
    have hdisj_bor_loan := activateReserved_disj_bor_loan hloan hbor hvalid
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
      rwa [State.lookup_of_update_disjoint hdisj_wrap_bor hupd_s] at hbor
    obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
    obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_wrap_bor hupd_s hclear₁_l
    rw [hclear₁] at hc₁; injection hc₁ with e1; subst e1
    obtain ⟨Ω₂_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_wrap_loan hc₂ hclear₂_l
    rw [hclear₂] at hd₁; injection hd₁ with e2; subst e2
    have hlook_2_w : Ω₂_l.lookup h_wrap = some v_s := by
      rw [State.lookup_of_update_disjoint hdisj_wrap_loan.symm hclear₂_l,
          State.lookup_of_update_disjoint hdisj_wrap_bor.symm hclear₁_l, hlook_s]
    have hvs_no_ℓ : v_s.containsLoan ℓ = Bool.false := by
      have hc := hnoLoan.containsLoan_false_of_lookup (State.lookup_of_update hd₂)
      simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
    have huniq_2 : ∀ a, h_wrap.root.absId? = some a → Ω₂_l.abs.countP (fun B => B.absId == a) ≤ 1 :=
      fun a ha => by
        rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
        exact Hole.uniqueAbsIn_iff_countP.mp huniq_s a ha
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
      State.FreshLoan.of_lookup_false_update hlook_2_w hd₂ hvs_no_ℓ huniq_2 hnoLoan
    obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
    have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
    obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_wrap_bor hupd_s hupd₁_l
    rw [hupd₁] at he₁; injection he₁ with e3; subst e3
    obtain ⟨Ω'_mid, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_wrap_loan he₂ hupd₂_l
    rw [hupd₂] at hf₁; injection hf₁ with e4; subst e4
    have hlook'_w : Ω'_l.lookup h_wrap = some v_s := by
      rw [State.lookup_of_update_disjoint hdisj_wrap_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_wrap_bor.symm hupd₁_l, hlook_s]
    exact ⟨Ω'_l, Ω₃_l, v_s, h_loan, h_borrow, τ, τ_b, v_r,
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, τ, τ_b, v_r,
        hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize, hty⟩,
      hloanNotAbs, hborNotAbs, hdisj_bor_loan, hvalid, hnotInShr,
      hloan_l, hbor_l, hupd₁_l, hupd₂_l,
      hlook'_w, hf₂, (huniq_s.of_update hupd₁_l).of_update hupd₂_l, Or.inl ⟨hdisj_wrap_bor, rfl⟩⟩

theorem activateReserved_comm_disjoint_loanShr
    {Ω_l Ω₁ Ω'₁ : State} {h_s : Hole} {v_s w_s : Val} {ℓ_a ℓ_b ℓ : Loan}
    (hlook_s : Ω_l.lookup h_s = some (.loanShr ℓ_a v_s))
    (hupd_s : Ω_l.update h_s (.loanShr ℓ_b w_s) = some Ω₁)
    (huniq_s : h_s.UniqueAbsIn Ω_l)
    (hws_imm : w_s.canTakeImmBor = Bool.true)
    (hne_a : ℓ ≠ ℓ_a) (hne_b : ℓ ≠ ℓ_b)
    (hvs_no : v_s.containsLoan ℓ = Bool.false)
    (hstep : IsActivateReservedStepOn ℓ Ω₁ Ω'₁) :
    ∃ Ω'_l Ω₃_l h_loan h_borrow τ τ_b v_r,
      h_loan.insideAbs = Bool.false ∧ h_borrow.insideAbs = Bool.false ∧
      h_s.Disjoint h_borrow ∧ h_s.Disjoint h_loan ∧
      h_borrow.Disjoint h_loan ∧
      Ω_l.lookup h_loan = some (.loanShr ℓ v_r) ∧
      Ω_l.lookup h_borrow = some (.borrowRes ℓ τ_b) ∧
      Ω_l.update h_borrow (.borrowMut ℓ v_r) = some Ω₃_l ∧
      Ω₃_l.update h_loan (.loanMut ℓ τ) = some Ω'_l ∧
      IsActivateReservedStepOn ℓ Ω_l Ω'_l ∧
      Ω'_l.lookup h_s = some (.loanShr ℓ_a v_s) ∧
      Ω'_l.update h_s (.loanShr ℓ_b w_s) = some Ω'₁ ∧
      h_s.UniqueAbsIn Ω'_l := by
  obtain ⟨Ω₁_1, Ω₂_1, Ω₃_1, h_loan, h_borrow, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hlook_s₁ : Ω₁.lookup h_s = some (.loanShr ℓ_b w_s) := State.lookup_of_update hupd_s
  have hdisj_s_bor : h_s.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hlook_s₁ with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hbor; rw [hbor] at hlook_s₁; cases hlook_s₁
      · rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hbor
        cases δ <;> simp [Val.lookup] at hbor
        have hc := Val.canTakeImmBor_of_lookup hws_imm hbor
        simp [Val.canTakeImmBor] at hc
    · exact hdisj.symm
  have hdisj_s_loan : h_s.Disjoint h_loan := by
    refine ⟨?_, ?_⟩
    · intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at hloan; rw [hloan] at hlook_s₁
        cases hlook_s₁; exact hne_b rfl
      · rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hloan
        cases δ <;> simp [Val.lookup] at hloan
        rw [Hole.append_prepend, Hole.insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared] at hnotInShr
        simp at hnotInShr
    · intro hp
      obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at heq; subst heq; rw [hloan] at hlook_s₁
        cases hlook_s₁; exact hne_b rfl
      · rw [heq, State.lookup_append hloan, Val.lookup_prepend] at hlook_s₁
        cases δ <;> simp [Val.lookup] at hlook_s₁
        have hc := Val.canEndMutBor_of_lookup hvalid hlook_s₁
        simp [Val.canEndMutBor] at hc
  have hdisj_bor_loan := activateReserved_disj_bor_loan hloan hbor hvalid
  have hbor_l : Ω_l.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rwa [State.lookup_of_update_disjoint hdisj_s_bor hupd_s] at hbor
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_of_update_disjoint hdisj_s_loan hupd_s] at hloan
  obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
  have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
  obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
  obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_s_bor hupd_s hclear₁_l
  rw [hclear₁] at hc₁; injection hc₁ with e1; subst e1
  obtain ⟨Ω₂_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_s_loan hc₂ hclear₂_l
  rw [hclear₂] at hd₁; injection hd₁ with e2; subst e2
  have hlook_2_s : Ω₂_l.lookup h_s = some (.loanShr ℓ_a v_s) := by
    rw [State.lookup_of_update_disjoint hdisj_s_loan.symm hclear₂_l,
        State.lookup_of_update_disjoint hdisj_s_bor.symm hclear₁_l, hlook_s]
  have huniq_2 : ∀ a, h_s.root.absId? = some a → Ω₂_l.abs.countP (fun B => B.absId == a) ≤ 1 :=
    fun a ha => by
      rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
      exact Hole.uniqueAbsIn_iff_countP.mp huniq_s a ha
  have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
    State.FreshLoan.of_lookup_false_update hlook_2_s hd₂
      (by simp [Val.containsLoan, hne_a, hvs_no]) huniq_2 hnoLoan
  obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
  have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
  obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
  obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_s_bor hupd_s hupd₁_l
  rw [hupd₁] at he₁; injection he₁ with e3; subst e3
  obtain ⟨Ω'_mid, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_s_loan he₂ hupd₂_l
  rw [hupd₂] at hf₁; injection hf₁ with e4; subst e4
  have hlook'_s : Ω'_l.lookup h_s = some (.loanShr ℓ_a v_s) := by
    rw [State.lookup_of_update_disjoint hdisj_s_loan.symm hupd₂_l,
        State.lookup_of_update_disjoint hdisj_s_bor.symm hupd₁_l, hlook_s]
  exact ⟨Ω'_l, Ω₃_l, h_loan, h_borrow, τ, τ_b, v_r,
    hloanNotAbs, hborNotAbs, hdisj_s_bor, hdisj_s_loan, hdisj_bor_loan,
    hloan_l, hbor_l, hupd₁_l, hupd₂_l,
    ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_borrow, τ, τ_b, v_r,
      hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize, hty⟩,
    hlook'_s, hf₂, (huniq_s.of_update hupd₁_l).of_update hupd₂_l⟩

theorem IsZeroOf.of_update_hole_zero {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω' : State} {h : Hole} {u w : Val}
    (hz : IsZeroOf cnt Ω) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hw : cnt w = 0) :
    IsZeroOf cnt Ω' := by
  obtain ⟨hfalse, htrue⟩ := state_update_hole_balance hadd hlook hupd huniq
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨id, v₀, v₀', hv₀, rfl, _, heq⟩ := hfalse hin
    have := hz.1 id v₀ hv₀
    refine ⟨fun id' z hg => ?_, hz.2⟩
    by_cases he : id' = id
    · subst he; rw [State.set_self] at hg; injection hg with hz'; subst hz'; omega
    · rw [State.set_ne _ _ he] at hg; exact hz.1 id' z hg
  | true =>
    obtain ⟨henv, _, heq⟩ := htrue hin
    have := hz.2
    exact ⟨fun id' z hg => hz.1 id' z (by simpa [State.get?, henv] using hg), by omega⟩

theorem activateReserved_preserves_freshSym {ℓ : Loan} {Ω Ω' : State}
    (hs : IsActivateReservedStepOn ℓ Ω Ω') {σ : SymId} (hf : Ω.FreshSym σ) : Ω'.FreshSym σ := by
  obtain ⟨_, _, Ω₃, h_loan, _, _, _, v_r, hloan, _, _, _, _, _, _, _, _, hupd₁, hupd₂, _, _⟩ := hs
  have hvr_no : v_r.containsSym σ = Bool.false :=
    hf.containsSym_false_of_lookup (h := .step h_loan .loanShr) (by simp [State.lookup, hloan])
  exact State.FreshSym.of_update (State.FreshSym.of_update hf hupd₁ hvr_no) hupd₂ rfl

theorem activateReserved_preserves_freshLoan {ℓ ℓ' : Loan} {Ω Ω' : State}
    (hs : IsActivateReservedStepOn ℓ Ω Ω') (hne : ℓ' ≠ ℓ) (hf : Ω.FreshLoan ℓ') : Ω'.FreshLoan ℓ' := by
  obtain ⟨_, _, Ω₃, h_loan, _, _, _, v_r, hloan, _, _, _, _, _, _, _, _, hupd₁, hupd₂, _, _⟩ := hs
  have hvr_no : v_r.containsLoan ℓ' = Bool.false := by
    have hc := hf.containsLoan_false_of_lookup hloan
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
  have hf₃ := State.FreshLoan.of_update hf hupd₁ (by simp [Val.containsLoan, hne, hvr_no])
  exact State.FreshLoan.of_update hf₃ hupd₂ (by simp [Val.containsLoan, hne])

theorem activateReserved_pullback_pushAbs {Ω Ω'_r : State} {A : RegionAbs}
    (hstep : IsActivateReservedStep (Ω.pushAbs A) Ω'_r) :
    ∃ ℓ Ω', IsActivateReservedStepOn ℓ Ω Ω' ∧ Ω'_r = Ω'.pushAbs A ∧ A.containsLoan ℓ = Bool.false := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, ℓ, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hloan_0 : Ω.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hloanNotAbs, hloan]
  have hbor_0 : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hborNotAbs, hbor]
  obtain ⟨hclear₁_0, habs_c1⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hborNotAbs hclear₁
  obtain ⟨hclear₂_0, habs_c2⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω.abs }) rfl hloanNotAbs hclear₂
  obtain ⟨hupd₁_0, habs_u1⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω.pushAbs A) (Ω₂ := Ω) rfl hborNotAbs hupd₁
  obtain ⟨hupd₂_0, habs_u2⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω.abs }) rfl hloanNotAbs hupd₂
  have habs₂ : Ω₂_r.abs = Ω.abs ++ [A] := habs_c2.trans habs_c1
  have hnoLoan_0 : ({ Ω₂_r with abs := Ω.abs } : State).FreshLoan ℓ := by
    rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
    · exact hnoLoan (Or.inl ⟨id, z, hg, hc⟩)
    · exact hnoLoan (Or.inr ⟨B, habs₂ ▸ List.mem_append_left _ hB, hc⟩)
  have hA_no : A.containsLoan ℓ = Bool.false := by
    cases hc : A.containsLoan ℓ with
    | false => rfl
    | true => exact False.elim (hnoLoan (Or.inr ⟨A, habs₂ ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl), hc⟩))
  have hΩ'_eq : Ω'_r = ({ Ω'_r with abs := Ω.abs } : State).pushAbs A := by
    apply State.ext
    · intro _; rfl
    · simp only [State.pushAbs]; exact habs_u2.trans habs_u1
  exact ⟨ℓ, { Ω'_r with abs := Ω.abs },
    ⟨{ Ω₁_r with abs := Ω.abs }, { Ω₂_r with abs := Ω.abs }, { Ω₃_r with abs := Ω.abs },
      h_loan, h_borrow, τ, τ_b, v_r,
      hloan_0, hbor_0, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_0, hclear₂_0, hnoLoan_0, hupd₁_0, hupd₂_0, hsize,
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
    hΩ'_eq, hA_no⟩

theorem activateReserved_preserve_noLoanShrMut_disjoint
    {Ω_l Ω₃_l Ω'_l : State} {h_s h_loan h_bor : Hole} {u_s v_r : Val} {ℓ ℓ' : Loan} {τ τ_b : Ty}
    (hdisj_sb : h_s.Disjoint h_bor) (hdisj_sl : h_s.Disjoint h_loan) (hdisj_bl : h_bor.Disjoint h_loan)
    (hloanNotAbs : h_loan.insideAbs = Bool.false) (hborNotAbs : h_bor.insideAbs = Bool.false)
    (hlook_s : Ω_l.lookup h_s = some u_s)
    (hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r))
    (hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ τ_b))
    (hupd₁_l : Ω_l.update h_bor (.borrowMut ℓ v_r) = some Ω₃_l)
    (hupd₂_l : Ω₃_l.update h_loan (.loanMut ℓ τ) = some Ω'_l)
    (hne : ℓ' ≠ ℓ)
    (hno : ∀ Ω_c, Ω_l.update h_s (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') :
    ∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
      ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
  intro Ω'_c hupd_c'
  obtain ⟨Ω_c0, hupd_c0, _⟩ := State.update_lookup_self hlook_s (.lit .unit)
  obtain ⟨hc0_ls, hc0_lm, hc0_bm⟩ := hno Ω_c0 hupd_c0
  obtain ⟨Ω_c3, hc3_1, hc3_2⟩ := State.update_comm_of_disjoint hdisj_sb hupd_c0 hupd₁_l
  obtain ⟨Ω_ce, hce_1, hce_2⟩ := State.update_comm_of_disjoint hdisj_sl hc3_2 hupd₂_l
  rw [hupd_c'] at hce_2; injection hce_2 with e; subst e
  have hloan_c0 : Ω_c0.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_sl hupd_c0, hloan_l]
  have hbor_c0 : Ω_c0.lookup h_bor = some (.borrowRes ℓ τ_b) := by
    rw [State.lookup_of_update_disjoint hdisj_sb hupd_c0, hbor_l]
  have huniq_l0 := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c0) hloanNotAbs
  have huniq_b0 := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω_c0) hborNotAbs
  have hneq_beq : (ℓ' == ℓ) = Bool.false := beq_false_of_ne hne
  have hls_iff := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countLoanShr ℓ')
    hdisj_bl hloan_c0 hbor_c0 hc3_1 hce_1 huniq_l0 huniq_b0
    rfl rfl (by simp [Val.countLoanShr, hneq_beq])
  have hlm_iff := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countLoanMut ℓ').toHoleAdditive
    hdisj_bl hloan_c0 hbor_c0 hc3_1 hce_1 huniq_l0 huniq_b0
    (by simp [Val.countLoanMut, hneq_beq]) rfl (by simp [Val.countLoanMut])
  have hbm_iff := IsZeroOf.iff_of_relocate_disjoint (valStepAdditive_countBorrowMut ℓ').toHoleAdditive
    hdisj_bl hloan_c0 hbor_c0 hc3_1 hce_1 huniq_l0 huniq_b0
    rfl rfl (by simp [Val.countBorrowMut, hneq_beq])
  exact ⟨isZeroOf_countLoanShr_iff.mp (hls_iff.mpr (isZeroOf_countLoanShr_iff.mpr hc0_ls)),
         isZeroOf_countLoanMut_iff.mp (hlm_iff.mpr (isZeroOf_countLoanMut_iff.mpr hc0_lm)),
         isZeroOf_countBorrowMut_iff.mp (hbm_iff.mpr (isZeroOf_countBorrowMut_iff.mpr hc0_bm))⟩

theorem activateReserved_loanShr_inner_no_loan
    {Ω₁ Ω'₁ : State} {h_s : Hole} {w_s : Val} {ℓ_b ℓ : Loan}
    (hlook_s₁ : Ω₁.lookup h_s = some (.loanShr ℓ_b w_s))
    (hws_imm : w_s.canTakeImmBor = Bool.true)
    (hne_b : ℓ ≠ ℓ_b)
    (hstep : IsActivateReservedStepOn ℓ Ω₁ Ω'₁) :
    w_s.containsLoan ℓ = Bool.false := by
  obtain ⟨Ω₁_1, Ω₂_1, _, h_loan, h_bor, _, _, v_r,
    hloan, hbor, _, _, hvalid, hnotInShr, hclear₁, hclear₂, hnoLoan, _, _, _, _⟩ := hstep
  have hdisj_sb : h_s.Disjoint h_bor := by
    rcases Hole.trichotomy_of_lookup_isAtomic hbor (Val.isAtomic_borrowRes ℓ) hlook_s₁ with
      ⟨vh, rfl⟩ | hdisj
    · exfalso
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp [Hole.append] at hbor; rw [hbor] at hlook_s₁; cases hlook_s₁
      · rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hbor
        cases δ <;> simp [Val.lookup] at hbor
        have hc := Val.canTakeImmBor_of_lookup hws_imm hbor; simp [Val.canTakeImmBor] at hc
    · exact hdisj.symm
  have hdisj_sl : h_s.Disjoint h_loan := by
    refine ⟨?_, ?_⟩
    · intro hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at hloan; rw [hloan] at hlook_s₁; cases hlook_s₁; exact hne_b rfl
      · rw [State.lookup_append hlook_s₁, Val.lookup_prepend] at hloan
        cases δ <;> simp [Val.lookup] at hloan
        rw [Hole.append_prepend, Hole.insideSharedValue_append, Hole.insideSharedValue, ValStep.isShared] at hnotInShr
        simp at hnotInShr
    · intro hp
      obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Hole.append] at heq; subst heq; rw [hloan] at hlook_s₁; cases hlook_s₁; exact hne_b rfl
      · rw [heq, State.lookup_append hloan, Val.lookup_prepend] at hlook_s₁
        cases δ <;> simp [Val.lookup] at hlook_s₁
        have hc := Val.canEndMutBor_of_lookup hvalid hlook_s₁; simp [Val.canEndMutBor] at hc
  have hlook_2 : Ω₂_1.lookup (.step h_s .loanShr) = some w_s := by
    have hs₂ : Ω₂_1.lookup h_s = some (.loanShr ℓ_b w_s) := by
      rw [State.lookup_of_update_disjoint hdisj_sl.symm hclear₂,
          State.lookup_of_update_disjoint hdisj_sb.symm hclear₁, hlook_s₁]
    simp [State.lookup, hs₂]
  exact hnoLoan.containsLoan_false_of_lookup hlook_2

theorem activateReserved_isZeroOf_iff {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {ℓ : Loan} {Ω Ω' : State}
    (hstep : IsActivateReservedStepOn ℓ Ω Ω')
    (hbr : ∀ τ_b, cnt (.borrowRes ℓ τ_b) = 0)
    (hlm : ∀ τ, cnt (.loanMut ℓ τ) = 0)
    (hrel : ∀ w, cnt (.borrowMut ℓ w) = cnt (.loanShr ℓ w)) :
    IsZeroOf cnt Ω ↔ IsZeroOf cnt Ω' := by
  obtain ⟨_, _, Ω₃, h_loan, h_bor, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, _, _, _, _, hupd₁, hupd₂, _, _⟩ := hstep
  exact (IsZeroOf.iff_of_relocate_disjoint hadd
    (activateReserved_disj_bor_loan hloan hbor hvalid)
    hloan hbor hupd₁ hupd₂
    (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
    (Hole.uniqueAbsIn_of_insideAbs_false hborNotAbs)
    (hlm τ) (hbr τ_b) (hrel v_r)).symm

theorem activateReserved_abs_eq {ℓ : Loan} {Ω Ω' : State}
    (hstep : IsActivateReservedStepOn ℓ Ω Ω') : Ω'.abs = Ω.abs := by
  obtain ⟨_, _, Ω₃, _, _, _, _, _, _, _, hloanNotAbs, hborNotAbs, _, _, _, _, _, hupd₁, hupd₂, _, _⟩ := hstep
  obtain ⟨_, habs₁⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω) rfl hborNotAbs hupd₁
  obtain ⟨_, habs₂⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₃) rfl hloanNotAbs hupd₂
  exact habs₂.trans habs₁
theorem activateReserved_comm_reborrowSharedLoan
    {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State} {h_s : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_s = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_s (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (_hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_s (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_s.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (_hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (_hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hstep : IsActivateReservedStep
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) Ω'_r) :
    ∃ ℓ Ω'_l Ω'₁ Ω'₂ Ω'₃, IsActivateReservedStepOn ℓ Ω_l Ω'_l ∧
      v.containsLoan ℓ = Bool.false ∧
      Ω'_r = Ω'₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] } ∧
      Ω'_l.lookup h_s = some (.loanShr ℓ₀ v) ∧
      SharedReborrowVal Ω'_l v v_keep v_fresh splits ∧
      Ω'_l.FreshLoan ℓ₁ ∧ Ω'_l.FreshAbsId absId ∧
      Ω'_l.update h_s (.loanShr ℓ₁ v_fresh) = some Ω'₁ ∧
      ¬ Ω'₁.containsLoanShr ℓ₀ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
      (Ω'₁ = Ω'₂ ∨ (¬ Ω'₂.containsBorrowShrRes ℓ₀ → Ω'₂.FreshLoan ℓ₀)) ∧
      (∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ') ∧
      h_s.UniqueAbsIn Ω'_l ∧
      (∀ p ∈ splits, Ω'_l.FreshLoan p.2) ∧
      RewriteBorrowShrList splits Ω'₂ Ω'₃ := by
  obtain ⟨ℓ, Ω'₃, hstep₃, rfl, hA_no⟩ := activateReserved_pullback_pushAbs hstep
  simp only [RegionAbs.containsLoan, List.any_cons, List.any_nil, Val.containsLoan,
    Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hA_no
  obtain ⟨hne₁, hne₀, hvk_no⟩ := hA_no
  have hs_on₃ := hstep₃
  obtain ⟨Ω₁_3, Ω₂_3, Ω₃_3, h_loan, h_bor, τ, τ_b₃, v_r,
    hloan₃, hbor₃, hloanNotAbs, hborNotAbs, hvalid₃, hnotInShr₃,
    hclear₁₃, hclear₂₃, hnoLoan₃, hupd₁₃, hupd₂₃, hsize₃, hty₃⟩ := hs_on₃
  obtain ⟨v₂_l, hloan₂, hv₂_valid⟩ := hrewSplits.exists_loanShr_canEndMutBor_before hloan₃ hvalid₃
  obtain ⟨v₁_l, hloan₁, hv₁_valid⟩ := hrew.exists_loanShr_canEndMutBor_before hloan₂ hv₂_valid
  have hne_splits_fst : ∀ p ∈ splits, ℓ ≠ p.1 := fun p hp =>
    activateReserved_split_fst_ne hlook hupd hne₁ hloan₁ hv₁_valid hnotInShr₃ huniqInner (hpart.split_fst_mem_allLoansShr hp)
  obtain ⟨Ω'₂, hstep₂, hrewSplits'⟩ := activateReserved_comm_rewriteBorrowShrList hrewSplits hne_splits_fst hstep₃
  have hneq₀_beq : (ℓ₀ == ℓ) = Bool.false := beq_false_of_ne hne₀.symm
  have hex₁ : ∃ Ω'₁, IsActivateReservedStepOn ℓ Ω₁ Ω'₁ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
      (Ω'₁ = Ω'₂ ∨ (¬ Ω'₂.containsBorrowShrRes ℓ₀ → Ω'₂.FreshLoan ℓ₀)) := by
    rcases hnoMut with rfl | hfresh_imp
    · exact ⟨Ω'₂, hstep₂, .refl Ω'₂, Or.inl rfl⟩
    · obtain ⟨Ω'₁, hstep₁, hrew'⟩ := activateReserved_comm_rewriteBorrowShrRes hrew hne₀ hne₁ hstep₂
      refine ⟨Ω'₁, hstep₁, hrew', Or.inr fun hn' => ?_⟩
      have hbs_iff := activateReserved_isZeroOf_iff (valHoleAdditive_countBorrowShrRes ℓ₀) hstep₂
        (fun _ => by simp [Val.countBorrowShrRes, hneq₀_beq]) (fun _ => rfl) (fun _ => rfl)
      have hn : ¬ Ω₂.containsBorrowShrRes ℓ₀ :=
        isZeroOf_countBorrowShrRes_iff.mp (hbs_iff.mpr (isZeroOf_countBorrowShrRes_iff.mpr hn'))
      exact activateReserved_preserves_freshLoan hstep₂ hne₀.symm (hfresh_imp hn)
  obtain ⟨Ω'₁, hstep₁, hrew', hnoMut'⟩ := hex₁
  have hnoLoanShr' : ¬ Ω'₁.containsLoanShr ℓ₀ := by
    have hls_iff := activateReserved_isZeroOf_iff (valHoleAdditive_countLoanShr ℓ₀) hstep₁
      (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [Val.countLoanShr, hneq₀_beq])
    exact isZeroOf_countLoanShr_iff.mp (hls_iff.mp (isZeroOf_countLoanShr_iff.mpr hnoLoanShr))
  have hvf_imm := (SharedReborrowVal.canTakeImmBor_all hpart).2
  have hvf_no : v_fresh.containsLoan ℓ = Bool.false :=
    activateReserved_loanShr_inner_no_loan (State.lookup_of_update hupd) hvf_imm hne₁ hstep₁
  have hv_no : v.containsLoan ℓ = Bool.false :=
    SharedReborrowVal.containsLoan_false_of_both hpart ℓ hvk_no hvf_no
  have hne_splits_snd : ∀ p ∈ splits, p.2 ≠ ℓ := fun p hp =>
    (SharedReborrowVal.splits_ne_of_containsLoan_false hpart ℓ hvk_no hvf_no p hp).2.symm
  obtain ⟨Ω'_l, Ω₃_l, h_loan, h_bor, τ, τ_b_l, v_r,
    hloanNotAbs, hborNotAbs, hdisj_sb, hdisj_sl, hdisj_bl,
    hloan_l, hbor_l, hupd₁_l, hupd₂_l, hstep_l, hlook'_s, hupd'_s, huniq'⟩ :=
    activateReserved_comm_disjoint_loanShr hlook hupd huniq hvf_imm hne₀ hne₁ hv_no hstep₁
  have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
    hpart.mono_freshSym (fun _ hf => activateReserved_preserves_freshSym hstep_l hf)
  have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
    activateReserved_preserves_freshLoan hstep_l hne₁.symm hfreshLoan
  have hfreshAbs' : Ω'_l.FreshAbsId absId := by
    rintro ⟨B, hB, hid⟩
    rw [activateReserved_abs_eq hstep_l] at hB
    exact hfreshAbs ⟨B, hB, hid⟩
  have huniqInner' : ∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
    intro Ω'_c hupd_c' ℓ' hmem
    have hne' : ℓ' ≠ ℓ := fun heq => by
      subst heq
      have hcon := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hmem)
      rw [hv_no] at hcon; cases hcon
    exact activateReserved_preserve_noLoanShrMut_disjoint
      hdisj_sb hdisj_sl hdisj_bl hloanNotAbs hborNotAbs hlook hloan_l hbor_l hupd₁_l hupd₂_l hne'
      (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
  have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
    activateReserved_preserves_freshLoan hstep_l (hne_splits_snd p hp) (hfreshSplits p hp)
  exact ⟨ℓ, Ω'_l, Ω'₁, Ω'₂, Ω'₃, hstep_l, hv_no, rfl,
    hlook'_s, hpart', hfreshLoan', hfreshAbs', hupd'_s,
    hnoLoanShr', hrew', hnoMut', huniqInner', huniq', hfreshSplits', hrewSplits'⟩

theorem activateReserved_comm_reborrowSharedBorrow
    {Ω_l Ω₁ Ω₂ Ω₃ Ω'_r : State} {h_s : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {splits : List (Loan × Loan)}
    {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_s = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_s (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (_hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_s (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_s.UniqueAbsIn Ω_l)
    (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2)
    (_hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (_hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hstep : IsActivateReservedStep
      (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] }) Ω'_r) :
    ∃ ℓ Ω'_l Ω'₁ Ω'₂ Ω'₃, IsActivateReservedStepOn ℓ Ω_l Ω'_l ∧
      v.containsLoan ℓ = Bool.false ∧
      Ω'_r = Ω'₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] } ∧
      Ω'_l.lookup h_s = some (.loanShr ℓ₀ v) ∧
      SharedReborrowVal Ω'_l v v_keep v_fresh splits ∧
      Ω'_l.FreshLoan ℓ₁ ∧ Ω'_l.FreshAbsId absId ∧
      Ω'_l.update h_s (.loanShr ℓ₀ v_keep) = some Ω'₁ ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
      (∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ') ∧
      h_s.UniqueAbsIn Ω'_l ∧
      (∀ p ∈ splits, Ω'_l.FreshLoan p.2) ∧
      RewriteBorrowShrList splits Ω'₂ Ω'₃ := by
  obtain ⟨ℓ, Ω'₃, hstep₃, rfl, hA_no⟩ := activateReserved_pullback_pushAbs hstep
  simp only [RegionAbs.containsLoan, List.any_cons, List.any_nil, Val.containsLoan,
    Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hA_no
  obtain ⟨hne₀, hne₁, hvf_no⟩ := hA_no
  have hs_on₃ := hstep₃
  obtain ⟨Ω₁_3, Ω₂_3, Ω₃_3, h_loan, h_bor, τ, τ_b₃, v_r,
    hloan₃, hbor₃, hloanNotAbs, hborNotAbs, hvalid₃, hnotInShr₃,
    hclear₁₃, hclear₂₃, hnoLoan₃, hupd₁₃, hupd₂₃, hsize₃, hty₃⟩ := hs_on₃
  obtain ⟨v₂_l, hloan₂, hv₂_valid⟩ := hrewSplits.exists_loanShr_canEndMutBor_before hloan₃ hvalid₃
  obtain ⟨v₁_l, hloan₁, hv₁_valid⟩ := hrew.exists_loanShr_canEndMutBor_before hloan₂ hv₂_valid
  have hne_splits_fst : ∀ p ∈ splits, ℓ ≠ p.1 := fun p hp =>
    activateReserved_split_fst_ne hlook hupd hne₀ hloan₁ hv₁_valid hnotInShr₃ huniqInner (hpart.split_fst_mem_allLoansShr hp)
  obtain ⟨Ω'₂, hstep₂, hrewSplits'⟩ := activateReserved_comm_rewriteBorrowShrList hrewSplits hne_splits_fst hstep₃
  obtain ⟨Ω'₁, hstep₁, hrew'⟩ := activateReserved_comm_rewriteBorrowShr hrew hne₀ (hstep := hstep₂)
  have hvk_imm := (SharedReborrowVal.canTakeImmBor_all hpart).1
  have hvk_no : v_keep.containsLoan ℓ = Bool.false :=
    activateReserved_loanShr_inner_no_loan (State.lookup_of_update hupd) hvk_imm hne₀ hstep₁
  have hv_no : v.containsLoan ℓ = Bool.false :=
    SharedReborrowVal.containsLoan_false_of_both hpart ℓ hvk_no hvf_no
  have hne_splits_snd : ∀ p ∈ splits, p.2 ≠ ℓ := fun p hp =>
    (SharedReborrowVal.splits_ne_of_containsLoan_false hpart ℓ hvk_no hvf_no p hp).2.symm
  obtain ⟨Ω'_l, Ω₃_l, h_loan, h_bor, τ, τ_b_l, v_r,
    hloanNotAbs, hborNotAbs, hdisj_sb, hdisj_sl, hdisj_bl,
    hloan_l, hbor_l, hupd₁_l, hupd₂_l, hstep_l, hlook'_s, hupd'_s, huniq'⟩ :=
    activateReserved_comm_disjoint_loanShr hlook hupd huniq hvk_imm hne₀ hne₀ hv_no hstep₁
  have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh splits :=
    hpart.mono_freshSym (fun _ hf => activateReserved_preserves_freshSym hstep_l hf)
  have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
    activateReserved_preserves_freshLoan hstep_l hne₁.symm hfreshLoan
  have hfreshAbs' : Ω'_l.FreshAbsId absId := by
    rintro ⟨B, hB, hid⟩
    rw [activateReserved_abs_eq hstep_l] at hB
    exact hfreshAbs ⟨B, hB, hid⟩
  have huniqInner' : ∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
    intro Ω'_c hupd_c' ℓ' hmem
    have hne' : ℓ' ≠ ℓ := fun heq => by
      subst heq
      have hcon := Val.containsLoan_of_containsLoanShr (Val.mem_allLoansShr_iff.mp hmem)
      rw [hv_no] at hcon; cases hcon
    exact activateReserved_preserve_noLoanShrMut_disjoint
      hdisj_sb hdisj_sl hdisj_bl hloanNotAbs hborNotAbs hlook hloan_l hbor_l hupd₁_l hupd₂_l hne'
      (fun Ω_c hc => huniqInner Ω_c hc ℓ' hmem) Ω'_c hupd_c'
  have hfreshSplits' : ∀ p ∈ splits, Ω'_l.FreshLoan p.2 := fun p hp =>
    activateReserved_preserves_freshLoan hstep_l (hne_splits_snd p hp) (hfreshSplits p hp)
  exact ⟨ℓ, Ω'_l, Ω'₁, Ω'₂, Ω'₃, hstep_l, hv_no, rfl,
    hlook'_s, hpart', hfreshLoan', hfreshAbs', hupd'_s,
    hrew', huniqInner', huniq', hfreshSplits', hrewSplits'⟩

theorem activateReserved_comm_moveValue
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r Ω'_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r)
    (hΩ_r : Ω_r.WF)
    (hstep : IsActivateReservedStep Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ MoveValueRel h_mv u τ_mv Ω'_l Ω'_r := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hvb_ty : EqUpToRegions v_r.ty τ_b :=
    hΩ_r.eqUpToRegions_of_loanShr_borrowShrRes hloan (Or.inr hbor)
  have hdisj_bl := activateReserved_disj_bor_loan hloan hbor hvalid
  have hbot_bor : ∀ vh, (Val.borrowRes ℓ τ_b).lookup vh = some (.bot τ_mv) →
      ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
    intro vh hl; obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hl; cases hEq
  have hbot_loan : ∀ vh, (Val.loanShr ℓ v_r).lookup vh = some (.bot τ_mv) →
      ∃ δ vh', vh = Hole.ValHole.prepend δ vh' ∧ δ.isBorrowed = Bool.true := by
    intro vh hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
      exact ⟨.loanShr, vh', rfl, rfl⟩
  obtain ⟨Ω_tmp, htmp, _⟩ := State.update_lookup_self hloan v_r
  obtain ⟨_, hloan_l, _, _⟩ := hm.step_pullback hloan htmp hbot_loan rfl (Or.inr rfl) (.refl _)
  obtain ⟨Ω₁_l, hbor_l, hclear₁_l, hm₁⟩ := hm.step_pullback hbor hclear₁ hbot_bor rfl (Or.inl rfl) (.refl _)
  have hloan_1r : Ω₁_r.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bl hclear₁, hloan]
  obtain ⟨Ω₂_l, _, hclear₂_l, hm₂⟩ := hm₁.step_pullback hloan_1r hclear₂ hbot_loan rfl (Or.inr rfl) (.refl _)
  obtain ⟨Ω₃_l, _, hupd₁_l, hm₃⟩ := hm.step_pullback hbor hupd₁ hbot_bor rfl (Or.inl rfl)
    (EqUpToRegions.refMut 0 0 hvb_ty)
  have hloan_3r : Ω₃_r.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bl hupd₁, hloan]
  obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ := hm₃.step_pullback hloan_3r hupd₂ hbot_loan hsize.symm (Or.inr rfl)
    (eqUpToRegions_stateValTy_iff.mp hty).symm
  exact ⟨Ω'_l,
    ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan.replaceIdRoot (.unnamed u) h_mv, h_bor.replaceIdRoot (.unnamed u) h_mv,
      ℓ, τ, τ_b, v_r, hloan_l, hbor_l,
      by rw [Hole.insideAbs_replaceIdRoot hm.2.1, hloanNotAbs],
      by rw [Hole.insideAbs_replaceIdRoot hm.2.1, hborNotAbs],
      hvalid,
      by rw [Hole.insideSharedValue_replaceIdRoot (Hole.insideSharedValue_of_insideBorrowedValue_false hm.1), hnotInShr],
      hclear₁_l, hclear₂_l, hm₂.freshLoan hnoLoan, hupd₁_l, hupd₂_l, hsize,
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
    hm'⟩

theorem activateReserved_comm_freshMutLoan
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r Ω'_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
    (hΩ_r : Ω_r.WF)
    (hstep : IsActivateReservedStep Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧ FreshMutLoanRel h_m ℓ_m τ_m u Ω'_l Ω'_r := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hvb_ty : EqUpToRegions v_r.ty τ_b :=
    hΩ_r.eqUpToRegions_of_loanShr_borrowShrRes hloan (Or.inr hbor)
  have hdisj_bl := activateReserved_disj_bor_loan hloan hbor hvalid
  have hne_bor_u : h_bor ≠ .id (.unnamed u) := by
    rintro rfl; obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hm
    simp [State.lookup] at hbor
  have hne_loan_u : h_loan ≠ .id (.unnamed u) := by
    rintro rfl; obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hm
    simp [State.lookup] at hloan
  have hlm_bor : ∀ vh, (Val.borrowRes ℓ τ_b).lookup vh = some (.loanMut ℓ_m τ_m) →
      vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
    intro vh hl; obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hl; cases hEq
  have hlm_loan : ∀ vh, (Val.loanShr ℓ v_r).lookup vh = some (.loanMut ℓ_m τ_m) →
      vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh' := by
    intro vh hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · cases hl
    · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
      exact ⟨fun h => by cases vh' <;> simp [Hole.ValHole.prepend] at h, vh', rfl⟩
  obtain ⟨Ω_tmp, htmp, _⟩ := State.update_lookup_self hloan (.bot τ)
  obtain ⟨_, hloan_l, _, _⟩ := hm.step_pullback hloan htmp hne_loan_u hlm_loan hsize.symm rfl
    (eqUpToRegions_stateValTy_iff.mp hty).symm
  have hvr_no_m : v_r.containsLoan ℓ_m = Bool.false := by
    have hc := hm.2.2.1.containsLoan_false_of_lookup hloan_l
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hc; exact hc.2
  obtain ⟨Ω₁_l, hbor_l, hclear₁_l, hm₁⟩ := hm.step_pullback hbor hclear₁ hne_bor_u hlm_bor rfl rfl (.refl _)
  have hloan_1r : Ω₁_r.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bl hclear₁, hloan]
  obtain ⟨Ω₂_l, _, hclear₂_l, hm₂⟩ := hm₁.step_pullback hloan_1r hclear₂ hne_loan_u hlm_loan rfl hvr_no_m (.refl _)
  have hne_m : ℓ ≠ ℓ_m := by
    obtain ⟨_, _, _, v'₂, Ω₁'₂, _, _, _, _, _, hΩ₂_eq⟩ := hm₂
    intro heq; subst heq
    have hc := hnoLoan.containsLoan_false_of_lookup (h := .id (.unnamed u)) (by rw [hΩ₂_eq]; exact State.set_self _ _ _)
    simp [Val.containsLoan] at hc
  obtain ⟨Ω₃_l, _, hupd₁_l, hm₃⟩ := hm.step_pullback hbor hupd₁ hne_bor_u hlm_bor rfl
    (by simp [Val.containsLoan, hne_m.symm, hvr_no_m])
    (EqUpToRegions.refMut 0 0 hvb_ty)
  have hloan_3r : Ω₃_r.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj_bl hupd₁, hloan]
  obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ := hm₃.step_pullback hloan_3r hupd₂ hne_loan_u hlm_loan hsize.symm
    (by simp [Val.containsLoan, hne_m.symm])
    (eqUpToRegions_stateValTy_iff.mp hty).symm
  exact ⟨Ω'_l,
    ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan.unwrapIdBorrowMut (.unnamed u) h_m, h_bor.unwrapIdBorrowMut (.unnamed u) h_m,
      ℓ, τ, τ_b, v_r, hloan_l, hbor_l,
      by rw [Hole.insideAbs_unwrapIdBorrowMut hm.2.1, hloanNotAbs],
      by rw [Hole.insideAbs_unwrapIdBorrowMut hm.2.1, hborNotAbs],
      hvalid,
      Hole.insideSharedValue_unwrapIdBorrowMut_false hm.1 hnotInShr,
      hclear₁_l, hclear₂_l, hm₂.freshLoan hnoLoan, hupd₁_l, hupd₂_l, hsize,
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
    hm'⟩

theorem activateReserved_comm_toAbs
    {Ω_l Ω'_r : State} {u : Unnamed} {v_u : Val} {As : List RegionAbs}
    (hlook_u : Ω_l (.unnamed u) = some v_u)
    (htoAbs : ToAbs v_u As)
    (_hnodup : (As.map RegionAbs.absId).Nodup)
    (hfreshAbs : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hstep : IsActivateReservedStep ((Ω_l.erase (.unnamed u)).pushAbsList As) Ω'_r) :
    ∃ Ω₁_l Ω₂_l Ω₃_l Ω'_l h_loan h_bor ℓ τ τ_b v_r,
      h_bor.root ≠ .id (.unnamed u) ∧
      Ω_l.lookup h_loan = some (.loanShr ℓ v_r) ∧
      Ω_l.lookup h_bor = some (.borrowRes ℓ τ_b) ∧
      h_loan.insideAbs = Bool.false ∧ h_bor.insideAbs = Bool.false ∧
      v_r.canEndMutBor = Bool.true ∧ h_loan.insideSharedValue = Bool.false ∧
      Ω_l.update h_bor (.bot (.refMut 0 τ_b)) = some Ω₁_l ∧
      Ω₁_l.update h_loan v_r = some Ω₂_l ∧ Ω₂_l.FreshLoan ℓ ∧
      Ω_l.update h_bor (.borrowMut ℓ v_r) = some Ω₃_l ∧
      Ω₃_l.update h_loan (.loanMut ℓ τ) = some Ω'_l ∧
      v_r.sizeof = τ.sizeof ∧ EqUpToRegions (stateValTy Ω_l v_r) τ ∧
      Ω'_r = (Ω'_l.erase (.unnamed u)).pushAbsList As ∧
      Ω'_l (.unnamed u) = some v_u ∧
      (∀ A ∈ As, Ω'_l.FreshAbsId A.absId) := by
  let Ω_e := Ω_l.erase (.unnamed u)
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hloan_e : Ω_e.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hloanNotAbs, hloan]
  have hbor_e : Ω_e.lookup h_bor = some (.borrowRes ℓ τ_b) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hborNotAbs, hbor]
  obtain ⟨hclear₁_e, habs_c1⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hborNotAbs hclear₁
  obtain ⟨hclear₂_e, habs_c2⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_e.abs }) rfl hloanNotAbs hclear₂
  obtain ⟨hupd₁_e, habs_u1⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_e.pushAbsList As) (Ω₂ := Ω_e) rfl hborNotAbs hupd₁
  obtain ⟨hupd₂_e, habs_u2⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_e.abs }) rfl hloanNotAbs hupd₂
  have habs₂ : Ω₂_r.abs = Ω_l.abs ++ As := habs_c2.trans habs_c1
  have hne_loan : h_loan.root ≠ .id (.unnamed u) := by
    intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan
    rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hloan_e
    cases hloan_e
  have hne_bor : h_bor.root ≠ .id (.unnamed u) := by
    intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_bor
    rw [heq, hr, Hole.ofRoot, State.lookup_append_none (by simp [State.lookup, Ω_e])] at hbor_e
    cases hbor_e
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_erase_ne_root Ω_l hne_loan] at hloan_e
  have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ τ_b) := by
    rwa [State.lookup_erase_ne_root Ω_l hne_bor] at hbor_e
  rw [State.update_erase_ne_root Ω_l (.bot (.refMut 0 τ_b)) hne_bor, Option.map_eq_some_iff] at hclear₁_e
  obtain ⟨Ω₁_l, hclear₁_l, h1_eq⟩ := hclear₁_e; rw [← h1_eq] at hclear₂_e
  rw [State.update_erase_ne_root Ω₁_l v_r hne_loan, Option.map_eq_some_iff] at hclear₂_e
  obtain ⟨Ω₂_l, hclear₂_l, h2_eq⟩ := hclear₂_e
  rw [State.update_erase_ne_root Ω_l (.borrowMut ℓ v_r) hne_bor, Option.map_eq_some_iff] at hupd₁_e
  obtain ⟨Ω₃_l, hupd₁_l, h3_eq⟩ := hupd₁_e; rw [← h3_eq] at hupd₂_e
  rw [State.update_erase_ne_root Ω₃_l (.loanMut ℓ τ) hne_loan, Option.map_eq_some_iff] at hupd₂_e
  obtain ⟨Ω'_l, hupd₂_l, h'_eq⟩ := hupd₂_e
  have hvu_no : v_u.containsLoan ℓ = Bool.false := by
    cases hc : v_u.containsLoan ℓ with
    | false => rfl
    | true =>
      obtain ⟨A, hA, hAc⟩ := htoAbs.exists_containsLoan hc
      exact False.elim (hnoLoan (Or.inr ⟨A, habs₂ ▸ List.mem_append_right _ hA, hAc⟩))
  have hnoLoan_l : Ω₂_l.FreshLoan ℓ := by
    rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
    · by_cases hid : id = .unnamed u
      · subst hid
        rw [State.update_apply_ne_root hclear₂_l hne_loan,
            State.update_apply_ne_root hclear₁_l hne_bor, hlook_u] at hg
        injection hg with e; subst e; rw [hvu_no] at hc; cases hc
      · have hg_r : Ω₂_r id = some z := by
          have heq_id := congrArg (fun s : State => s id) h2_eq
          simp only [State.erase_ne _ hid] at heq_id
          exact heq_id.symm.trans hg
        exact hnoLoan (Or.inl ⟨id, z, hg_r, hc⟩)
    · obtain ⟨_, hc1_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hborNotAbs hclear₁_l
      obtain ⟨_, hc2_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_l) rfl hloanNotAbs hclear₂_l
      rw [hc2_abs.trans hc1_abs] at hB
      exact hnoLoan (Or.inr ⟨B, habs₂ ▸ List.mem_append_left _ hB, hc⟩)
  have hlook_u' : Ω'_l (.unnamed u) = some v_u := by
    rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor, hlook_u]
  obtain ⟨_, hu1_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω_l) rfl hborNotAbs hupd₁_l
  obtain ⟨_, hu2_abs⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₃_l) rfl hloanNotAbs hupd₂_l
  have habs'_l : Ω'_l.abs = Ω_l.abs := hu2_abs.trans hu1_abs
  have hfreshAbs' : ∀ A ∈ As, Ω'_l.FreshAbsId A.absId := fun A hA ⟨B, hB, hid⟩ =>
    hfreshAbs A hA ⟨B, habs'_l ▸ hB, hid⟩
  have hΩ'_r_eq : Ω'_r = (Ω'_l.erase (.unnamed u)).pushAbsList As := by
    apply State.ext
    · intro id
      exact (congrArg (fun s : State => s id) h'_eq).symm
    · simp only [State.pushAbsList, State.erase_abs, habs'_l]; exact habs_u2.trans habs_u1
  exact ⟨Ω₁_l, Ω₂_l, Ω₃_l, Ω'_l, h_loan, h_bor, ℓ, τ, τ_b, v_r,
    hne_bor, hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize,
    eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty),
    hΩ'_r_eq, hlook_u', hfreshAbs'⟩

theorem State.exists_loanShr_after_update_ty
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

theorem activateReserved_exists_loanShr_after
    {Ω Ω₃ Ω' : State} {h_l h_loan h_bor : Hole} {v_l v_r : Val} {ℓ₀ ℓ : Loan} {τ τ_b : Ty}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v_r))
    (hbor : Ω.lookup h_bor = some (.borrowRes ℓ τ_b))
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_bor (.borrowMut ℓ v_r) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hne : ℓ ≠ ℓ₀) :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) := by
  have hdisj := activateReserved_disj_bor_loan hloan hbor hvalid
  obtain ⟨v₁, hl₁⟩ := State.exists_loanShr_after_update hlook_l hbor hupd₁
    (fun vh w hl => by obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hl; cases hEq)
  have hloan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj hupd₁, hloan]
  exact State.exists_loanShr_after_update hl₁ hloan₃ hupd₂
    (fun vh w hl => by
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hl; exact hne hl.1
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
        have hc := Val.canEndMutBor_of_lookup hvalid hl; simp [Val.canEndMutBor] at hc)

theorem activateReserved_exists_loanShr_after_ty
    {Ω Ω₃ Ω' : State} {h_l h_loan h_bor : Hole} {v_l v_r : Val} {ℓ₀ ℓ : Loan} {τ τ_b : Ty}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ v_r))
    (hbor : Ω.lookup h_bor = some (.borrowRes ℓ τ_b))
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_bor (.borrowMut ℓ v_r) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (hne : ℓ ≠ ℓ₀)
    (hvb_ty : EqUpToRegions v_r.ty τ_b)
    (hty : EqUpToRegions v_r.ty τ) :
    ∃ v'_l, Ω'.lookup h_l = some (.loanShr ℓ₀ v'_l) ∧ EqUpToRegions v'_l.ty v_l.ty := by
  have hdisj := activateReserved_disj_bor_loan hloan hbor hvalid
  obtain ⟨v₁, hl₁, hty₁⟩ := State.exists_loanShr_after_update_ty hlook_l hbor hupd₁
    (fun vh w hl => by obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hl; cases hEq)
    (EqUpToRegions.refMut 0 0 hvb_ty)
  have hloan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [State.lookup_of_update_disjoint hdisj hupd₁, hloan]
  obtain ⟨v₂, hl₂, hty₂⟩ := State.exists_loanShr_after_update_ty hl₁ hloan₃ hupd₂
    (fun vh w hl => by
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
      · simp only [Val.lookup, Option.some.injEq, Val.loanShr.injEq] at hl; exact hne hl.1
      · rw [Val.lookup_prepend] at hl; cases δ <;> simp [Val.lookup] at hl
        have hc := Val.canEndMutBor_of_lookup hvalid hl; simp [Val.canEndMutBor] at hc)
    hty.symm
  exact ⟨v₂, hl₂, hty₂.trans hty₁⟩

theorem activateReserved_comm_freshSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_s : Hole} {v_s : Val} {ℓ_s : Loan}
    (hlook_s : Ω_l.lookup h_s = some v_s)
    (hfreshLoan : Ω_l.FreshLoan ℓ_s)
    (hupd_s : Ω_l.update h_s (.loanShr ℓ_s v_s) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v_s ≠ .loanShr ℓ₀ w)
    (_hnotStepShr : ∀ h', h_s ≠ .step h' .loanShr)
    (huniq_s : h_s.UniqueAbsIn Ω_l)
    (hcan : v_s.canTakeImmBor = Bool.true)
    (hstep : IsActivateReservedStep Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧
      Ω'_l.lookup h_s = some v_s ∧ Ω'_l.FreshLoan ℓ_s ∧
      Ω'_l.update h_s (.loanShr ℓ_s v_s) = some Ω'_r ∧ h_s.UniqueAbsIn Ω'_l := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hs_on : IsActivateReservedStepOn ℓ Ω_r Ω'_r :=
    ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩
  have hne_s : ℓ ≠ ℓ_s := by
    intro heq; subst heq
    have hno_l : ¬ Ω_l.containsBorrowShrRes ℓ := fun hc => by
      rcases hc with ⟨i, w, hg, hw⟩ | ⟨A, hA, hAw⟩
      · exact hfreshLoan (Or.inl ⟨i, w, hg, Val.containsLoan_of_containsBorrowShrRes hw⟩)
      · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hAw
        obtain ⟨w, hw, hwc⟩ := hAw
        exact hfreshLoan (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, Val.containsLoan_of_containsBorrowShrRes hwc⟩⟩)
    have hvs_bs : v_s.containsBorrowShrRes ℓ = Bool.false :=
      Val.containsBorrowShrRes_false_of_lookup_not hlook_s hno_l
    have hno_r := State.not_containsBorrowShrRes_of_update_any hupd_s hno_l
      (by simp [Val.containsBorrowShrRes, hvs_bs])
    have hbr := Val.containsBorrowShrRes_false_of_lookup_not hbor hno_r
    simp [Val.containsBorrowShrRes] at hbr
  obtain ⟨Ω'_l, _, v'_s, _, _, _, _, v_r, hstep_l, _, _, _, _, _, _, _, _, _, hlook'_s, hupd'_s, huniq', hv_cases⟩ :=
    activateReserved_comm_wrapLoanShr hlook_s hupd_s huniq_s hne_s hs_on
  rcases hv_cases with ⟨_, rfl⟩ | ⟨vh_b, _, hb, _, _⟩
  · exact ⟨Ω'_l, hstep_l.toStep,
      hlook'_s, activateReserved_preserves_freshLoan hstep_l hne_s.symm hfreshLoan,
      hupd'_s, huniq'⟩
  · have hc := Val.canTakeImmBor_of_lookup hcan hb
    simp [Val.canTakeImmBor] at hc

theorem activateReserved_comm_freshSharedBorrow
    {Ω_l Ω'_r : State} {h₀ : Hole} {ℓ₀ : Loan} {τ_shr : Ty} {v₀ : Val} {u : Unnamed}
    (hlook₀ : Ω_l.lookup h₀ = some (.loanShr ℓ₀ v₀))
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hty_shr : EqUpToRegions v₀.ty τ_shr)
    (hΩ_r : (Ω_l.set (.unnamed u) (.borrowShr ℓ₀ τ_shr)).WF)
    (hstep : IsActivateReservedStep (Ω_l.set (.unnamed u) (.borrowShr ℓ₀ τ_shr)) Ω'_r) :
    ∃ Ω'_l v'₀, IsActivateReservedStep Ω_l Ω'_l ∧
      Ω'_r = Ω'_l.set (.unnamed u) (.borrowShr ℓ₀ τ_shr) ∧
      Ω'_l.lookup h₀ = some (.loanShr ℓ₀ v'₀) ∧
      Ω'_l (.unnamed u) = Option.none ∧
      EqUpToRegions v'₀.ty τ_shr := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hvb_ty : EqUpToRegions v_r.ty τ_b :=
    hΩ_r.eqUpToRegions_of_loanShr_borrowShrRes hloan (Or.inr hbor)
  have hlook_u : (Ω_l.set (.unnamed u) (.borrowShr ℓ₀ τ_shr)).lookup (.id (.unnamed u)) =
      some (.borrowShr ℓ₀ τ_shr) := State.set_self _ _ _
  have hne_loan : h_loan.root ≠ .id (.unnamed u) := by
    intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan
    rw [heq, hr, Hole.ofRoot, State.lookup_append hlook_u] at hloan
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hloan; cases hEq
  have hne_bor : h_bor.root ≠ .id (.unnamed u) := by
    intro hr; obtain ⟨vh, heq⟩ := Hole.exists_root_append h_bor
    rw [heq, hr, Hole.ofRoot, State.lookup_append hlook_u] at hbor
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hbor; cases hEq
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rwa [State.lookup_set_ne_root Ω_l _ hne_loan] at hloan
  have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ τ_b) := by
    rwa [State.lookup_set_ne_root Ω_l _ hne_bor] at hbor
  rw [State.update_set_ne_root Ω_l _ (.bot (.refMut 0 τ_b)) hne_bor, Option.map_eq_some_iff] at hclear₁
  obtain ⟨Ω₁_l, hclear₁_l, rfl⟩ := hclear₁
  rw [State.update_set_ne_root Ω₁_l _ v_r hne_loan, Option.map_eq_some_iff] at hclear₂
  obtain ⟨Ω₂_l, hclear₂_l, rfl⟩ := hclear₂
  have hfresh₂ : Ω₂_l (.unnamed u) = Option.none := by
    rw [State.update_apply_ne_root hclear₂_l hne_loan, State.update_apply_ne_root hclear₁_l hne_bor, hfreshAnon]
  have hne₀ : ℓ ≠ ℓ₀ := by
    intro heq; subst heq
    have hc := hnoLoan.containsLoan_false_of_lookup (h := .id (.unnamed u)) (State.set_self Ω₂_l _ _)
    simp [Val.containsLoan] at hc
  have hnoLoan_l : Ω₂_l.FreshLoan ℓ := by
    rintro (⟨id', w, hg, hc⟩ | hA)
    · by_cases hid : id' = .unnamed u
      · subst hid; rw [hfresh₂] at hg; cases hg
      · exact hnoLoan (Or.inl ⟨id', w, by rw [State.set_ne Ω₂_l _ hid, hg], hc⟩)
    · exact hnoLoan (Or.inr hA)
  rw [State.update_set_ne_root Ω_l _ (.borrowMut ℓ v_r) hne_bor, Option.map_eq_some_iff] at hupd₁
  obtain ⟨Ω₃_l, hupd₁_l, rfl⟩ := hupd₁
  rw [State.update_set_ne_root Ω₃_l _ (.loanMut ℓ τ) hne_loan, Option.map_eq_some_iff] at hupd₂
  obtain ⟨Ω'_l, hupd₂_l, rfl⟩ := hupd₂
  have hfresh' : Ω'_l (.unnamed u) = Option.none := by
    rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor, hfreshAnon]
  obtain ⟨v'₀, hlook'₀, hty_v0⟩ := activateReserved_exists_loanShr_after_ty
    hlook₀ hloan_l hbor_l hvalid hupd₁_l hupd₂_l hne₀ hvb_ty (eqUpToRegions_stateValTy_iff.mp hty)
  exact ⟨Ω'_l, v'₀,
    ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize,
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
    rfl, hlook'₀, hfresh', hty_v0.trans hty_shr⟩

theorem activateReserved_freshLoan_of_updateAbsVals
    {Ω_l Ω₂_r : State} {A : RegionAbs} {vals' : List Val} {ℓ : Loan}
    (hA : Ω_l.findAbs? A.absId = some A)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (habs₂ : Ω₂_r.abs = (Ω_l.updateAbsVals A.absId vals').abs)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (himp : ∀ z ∈ A.vals, z.containsLoan ℓ = Bool.true → ∃ z' ∈ vals', z'.containsLoan ℓ = Bool.true) :
    ({ Ω₂_r with abs := Ω_l.abs } : State).FreshLoan ℓ := by
  have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hA
  rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
  · exact hnoLoan (Or.inl ⟨id, z, hg, hc⟩)
  · by_cases hBeq : B.absId = A.absId
    · have hBA : B = A := RegionAbs.eq_of_countP_le_one huniq hA_mem hB hA_id hBeq
      subst hBA
      simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
      obtain ⟨z, hz, hzc⟩ := hc
      obtain ⟨z', hz', hz'c⟩ := himp z hz hzc
      refine hnoLoan (Or.inr ⟨{ B with vals := vals' }, ?_, List.any_eq_true.mpr ⟨z', hz', hz'c⟩⟩)
      rw [habs₂]; simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, by simp⟩
    · refine hnoLoan (Or.inr ⟨B, ?_, hc⟩)
      rw [habs₂]; simp only [State.updateAbsVals, List.mem_map]
      exact ⟨B, hB, by simp [beq_false_of_ne hBeq]⟩

theorem activateReserved_comm_absEndSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_a : Hole} {ℓ₀ : Loan} {v₀ : Val}
    (hinAbs : h_a.insideAbs = Bool.true)
    (hlook_a : Ω_l.lookup h_a = some (.loanShr ℓ₀ v₀))
    (hnoBor_a : ¬ Ω_l.containsBorrowShrRes ℓ₀)
    (hupd_a : Ω_l.update h_a v₀ = some Ω_r)
    (hfresh₀ : Ω_r.FreshLoan ℓ₀)
    (huniq_a : h_a.UniqueAbsIn Ω_l)
    (hstep : IsActivateReservedStep Ω_r Ω'_r) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧
      Ω'_l.abs = Ω_l.abs ∧
      Ω'_l.lookup h_a = some (.loanShr ℓ₀ v₀) ∧
      ¬ Ω'_l.containsBorrowShrRes ℓ₀ ∧
      Ω'_l.update h_a v₀ = some Ω'_r ∧
      Ω'_r.FreshLoan ℓ₀ := by
  obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
    hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
    hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
  have hs_on : IsActivateReservedStepOn ℓ Ω_r Ω'_r :=
    ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩
  obtain ⟨_, henv⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_l) rfl hinAbs hupd_a
  have hne₀ : ℓ ≠ ℓ₀ := fun heq => by
    subst heq; have hc := hfresh₀.containsLoan_false_of_lookup hloan; simp [Val.containsLoan] at hc
  obtain ⟨_, habs_c1⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_r) (Ω₂ := Ω_r) rfl hborNotAbs hclear₁
  obtain ⟨_, habs_c2⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
  have habs₂ : Ω₂_r.abs = Ω_r.abs := habs_c2.trans habs_c1
  have hlook_2l : ({ Ω₂_r with abs := Ω_l.abs } : State).lookup h_a = some (.loanShr ℓ₀ v₀) := by
    rw [State.lookup_eq_of_abs_eq_insideAbs (Ω₁ := { Ω₂_r with abs := Ω_l.abs }) (Ω₂ := Ω_l) rfl hinAbs, hlook_a]
  have hupd_2l : ({ Ω₂_r with abs := Ω_l.abs } : State).update h_a v₀ = some Ω₂_r := by
    obtain ⟨hu, _⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := { Ω₂_r with abs := Ω_l.abs }) rfl hinAbs hupd_a
    rwa [State.with_abs_eq_self habs₂.symm] at hu
  have hv₀_no : v₀.containsLoan ℓ = Bool.false := by
    have hlook_2r : Ω₂_r.lookup h_a = some v₀ := by
      rw [State.lookup_eq_of_abs_eq_insideAbs habs₂ hinAbs]; exact State.lookup_of_update hupd_a
    exact hnoLoan.containsLoan_false_of_lookup hlook_2r
  have hnoLoan_l : ({ Ω₂_r with abs := Ω_l.abs } : State).FreshLoan ℓ :=
    State.FreshLoan.of_lookup_false_update hlook_2l hupd_2l
      (by simp [Val.containsLoan, hne₀, hv₀_no])
      (Hole.uniqueAbsIn_iff_countP.mp huniq_a) hnoLoan
  have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
  have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ τ_b) := by
    rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hborNotAbs, hbor]
  obtain ⟨hclear₁_l, _⟩ := State.update_of_env_eq_not_insideAbs henv hborNotAbs hclear₁
  obtain ⟨hclear₂_l, _⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hclear₂
  obtain ⟨hupd₁_l, habs_u1⟩ := State.update_of_env_eq_not_insideAbs henv hborNotAbs hupd₁
  obtain ⟨hupd₂_l, habs_u2⟩ :=
    State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
  have habs'_r : Ω'_r.abs = Ω_r.abs := habs_u2.trans habs_u1
  have hvr_bs : v_r.containsBorrowShrRes ℓ₀ = Bool.false := by
    cases hc : v_r.containsBorrowShrRes ℓ₀ with
    | false => rfl
    | true =>
      have hcon := Val.containsLoan_of_containsBorrowShrRes hc
      have hstep_l : Ω_r.lookup (.step h_loan .loanShr) = some v_r := by simp [State.lookup, hloan]
      have hf := hfresh₀.containsLoan_false_of_lookup hstep_l
      rw [hf] at hcon; cases hcon
  have hnoBor_3l := State.not_containsBorrowShrRes_of_update_any hupd₁_l hnoBor_a
    (by simp [Val.containsBorrowShrRes, hvr_bs])
  have hnoBor'_l := State.not_containsBorrowShrRes_of_update_any hupd₂_l hnoBor_3l rfl
  have hlook'_a : ({ Ω'_r with abs := Ω_l.abs } : State).lookup h_a = some (.loanShr ℓ₀ v₀) := by
    rw [State.lookup_eq_of_abs_eq_insideAbs (Ω₁ := { Ω'_r with abs := Ω_l.abs }) (Ω₂ := Ω_l) rfl hinAbs, hlook_a]
  have hupd'_a : ({ Ω'_r with abs := Ω_l.abs } : State).update h_a v₀ = some Ω'_r := by
    obtain ⟨hu, _⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := { Ω'_r with abs := Ω_l.abs }) rfl hinAbs hupd_a
    rwa [State.with_abs_eq_self habs'_r.symm] at hu
  have hfresh'₀ : Ω'_r.FreshLoan ℓ₀ := activateReserved_preserves_freshLoan hs_on hne₀.symm hfresh₀
  exact ⟨{ Ω'_r with abs := Ω_l.abs },
    ⟨{ Ω₁_r with abs := Ω_l.abs }, { Ω₂_r with abs := Ω_l.abs }, { Ω₃_r with abs := Ω_l.abs },
      h_loan, h_bor, ℓ, τ, τ_b, v_r, hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize,
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
    rfl, hlook'_a, hnoBor'_l, hupd'_a, hfresh'₀⟩

theorem activateReserved_comm_atomicCongr
    {Ω_l Ω_r Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_c h_loan h_bor : Hole}
    {u_c w_c v_r : Val} {ℓ : Loan} {τ τ_b : Ty}
    (hlook_c : Ω_l.lookup h_c = some u_c)
    (hupd_c : Ω_l.update h_c w_c = some Ω_r)
    (huniq_c : h_c.UniqueAbsIn Ω_l)
    (hw_atom : w_c.IsAtomic)
    (hw_not_ls : ∀ v', w_c ≠ .loanShr ℓ v')
    (hcan_eq : u_c.canEndMutBor = w_c.canEndMutBor)
    (hsize_eq : w_c.sizeof = u_c.sizeof)
    (hty_eq : EqUpToRegions w_c.ty u_c.ty)
    (hloan_eq : u_c.containsLoan ℓ = w_c.containsLoan ℓ)
    (hloan : Ω_r.lookup h_loan = some (.loanShr ℓ v_r))
    (hbor : Ω_r.lookup h_bor = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_bor.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : Ω_r.update h_bor (.bot (.refMut 0 τ_b)) = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v_r = some Ω₂_r)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (hupd₁ : Ω_r.update h_bor (.borrowMut ℓ v_r) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (hsize : v_r.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy Ω_r v_r) τ)
    (hne_bor : h_c ≠ h_bor) :
    ∃ Ω'_l, IsActivateReservedStep Ω_l Ω'_l ∧
      ∃ h'_c, Ω'_l.lookup h'_c = some u_c ∧
        Ω'_l.update h'_c w_c = some Ω'_r ∧ h'_c.UniqueAbsIn Ω'_l := by
  have hlook_c_r : Ω_r.lookup h_c = some w_c := State.lookup_of_update hupd_c
  have hdisj_bor : h_c.Disjoint h_bor := by
    rcases Hole.trichotomy_of_lookup_isAtomic hlook_c_r hw_atom hbor with ⟨vh, rfl⟩ | hdisj
    · exfalso; rw [State.lookup_append hbor vh] at hlook_c_r
      obtain ⟨rfl, _⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ) hlook_c_r
      exact hne_bor (Hole.append_here h_bor)
    · exact hdisj
  have hdisj_bor_loan := activateReserved_disj_bor_loan hloan hbor hvalid
  have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ τ_b) := by
    rwa [State.lookup_of_update_disjoint hdisj_bor hupd_c] at hbor
  rcases Hole.trichotomy_of_lookup_isAtomic hlook_c_r hw_atom hloan with ⟨vh, rfl⟩ | hdisj_loan
  · cases hloan_l_opt : Ω_l.lookup h_loan with
    | none => rw [State.lookup_append_none hloan_l_opt] at hlook_c; contradiction
    | some w_l =>
      have hw_look : w_l.lookup vh = some u_c := by rwa [State.lookup_append hloan_l_opt] at hlook_c
      obtain ⟨w_r, hw_upd, hupd_loan_r⟩ := State.update_append_inv hloan_l_opt vh hupd_c
      have hw_r_eq : w_r = .loanShr ℓ v_r :=
        Option.some.inj ((State.lookup_of_update hupd_loan_r).symm.trans hloan)
      subst hw_r_eq
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.loanShr_of_update_ne_loanShr hw_look hw_upd (hw_not_ls v_r)
      have hu_can : u_c.canEndMutBor = Bool.true :=
        hcan_eq.trans (Val.canEndMutBor_of_lookup hvalid (Val.lookup_of_update hv_upd))
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look hu_can hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof :=
        (Val.update_sizeof_eq hv_look hv_upd hsize_eq).symm.trans hsize
      have hty_l : EqUpToRegions (stateValTy Ω_l v_l) τ :=
        eqUpToRegions_stateValTy_iff.mpr
          ((Val.eqUpToRegions_ty_of_update hv_look hv_upd hty_eq).symm.trans
            (eqUpToRegions_stateValTy_iff.mp hty))
      obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l_opt]
      obtain ⟨Ω₂_l, hclear₂_l, hlook_2l⟩ := State.update_lookup_self hloan_1l v_l
      obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan hclear₁_l hupd_loan_r
      rw [hclear₁] at hc₂; injection hc₂ with e1; subst e1
      have hupd_2_to_r : Ω₂_l.update (h_loan.append vh') w_c = some Ω₂_r := by
        rw [State.update_append hlook_2l vh' hv_upd]
        exact (State.update_idem hclear₂_l v_r).trans ((State.update_idem hc₁ v_r).symm.trans hclear₂)
      have hlook_2_vh : Ω₂_l.lookup (h_loan.append vh') = some u_c := by
        rw [State.lookup_append hlook_2l]; exact hv_look
      have hnotAbs_2_vh : (h_loan.append vh').insideAbs = Bool.false := by
        rw [Hole.insideAbs_append]; exact hloanNotAbs
      have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
        State.FreshLoan.of_lookup_false_update hlook_2_vh hupd_2_to_r
          (hloan_eq.trans (hnoLoan.containsLoan_false_of_lookup (State.lookup_of_update hupd_2_to_r)))
          (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hnotAbs_2_vh] at hc; cases hc) hnoLoan
      obtain ⟨Ω₃_l, hupd₁_l, hlook_3l_bor⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_l)
      have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l_opt]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
      have hlook_final_bor : Ω'_l.lookup h_bor = some (.borrowMut ℓ v_l) := by
        rw [State.lookup_of_update_disjoint hdisj_bor_loan.symm hupd₂_l, hlook_3l_bor]
      have hlook_final_vh : Ω'_l.lookup ((Hole.step h_bor .borrowMut).append vh') = some u_c := by
        have hstep_bor : Ω'_l.lookup (.step h_bor .borrowMut) = some v_l := by simp [State.lookup, hlook_final_bor]
        rw [State.lookup_append hstep_bor]; exact hv_look
      have hupd_final_vh : Ω'_l.update ((Hole.step h_bor .borrowMut).append vh') w_c = some Ω'_r := by
        have hbor_upd : (Val.borrowMut ℓ v_l).update (Hole.ValHole.prepend .borrowMut vh') w_c =
            some (.borrowMut ℓ v_r) := by rw [Val.update_prepend]; simp [hv_upd]
        rw [← Hole.append_prepend, State.update_append hlook_final_bor _ hbor_upd]
        obtain ⟨Ω_vr, h_vr, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
        obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hupd_loan_r h_vr
        rw [hupd₁] at he₁; injection he₁ with e3; subst e3
        obtain ⟨Ω_end, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_bor_loan.symm hupd₂_l
          ((State.update_idem hupd₁_l (.borrowMut ℓ v_r)).trans h_vr)
        rw [(State.update_idem he₂ (.loanMut ℓ τ)).symm.trans hupd₂] at hf₂; injection hf₂ with e4; subst e4
        exact hf₁
      exact ⟨Ω'_l, ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_bor, ℓ, τ, τ_b, v_l, hloan_l_opt, hbor_l, hloanNotAbs, hborNotAbs,
        hvalid_l, hnotInShr, hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize_l, hty_l⟩,
        (Hole.step h_bor .borrowMut).append vh', hlook_final_vh, hupd_final_vh,
        Hole.uniqueAbsIn_of_insideAbs_false (by rw [Hole.insideAbs_append]; exact hborNotAbs)⟩
  · have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_of_update_disjoint hdisj_loan hupd_c] at hloan
    obtain ⟨Ω₁_l, hclear₁_l, _⟩ := State.update_lookup_self hbor_l (.bot (.refMut 0 τ_b))
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hclear₁_l, hloan_l]
    obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd_c hclear₁_l
    rw [hclear₁] at hc₁; injection hc₁ with e1; subst e1
    obtain ⟨Ω₂_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hclear₂_l
    rw [hclear₂] at hd₁; injection hd₁ with e2; subst e2
    have hlook_2_c : Ω₂_l.lookup h_c = some u_c := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hclear₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hclear₁_l, hlook_c]
    have huniq_2 : ∀ a, h_c.root.absId? = some a → Ω₂_l.abs.countP (fun B => B.absId == a) ≤ 1 :=
      fun a ha => by
        rw [State.countP_absId_eq_of_update a hclear₂_l, State.countP_absId_eq_of_update a hclear₁_l]
        exact Hole.uniqueAbsIn_iff_countP.mp huniq_c a ha
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ :=
      State.FreshLoan.of_lookup_false_update hlook_2_c hd₂
        (hloan_eq.trans (hnoLoan.containsLoan_false_of_lookup (State.lookup_of_update hd₂))) huniq_2 hnoLoan
    obtain ⟨Ω₃_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l (.borrowMut ℓ v_r)
    have hloan_3l : Ω₃_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [State.lookup_of_update_disjoint hdisj_bor_loan hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_3l (.loanMut ℓ τ)
    obtain ⟨Ω₃_mid, he₁, he₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd_c hupd₁_l
    rw [hupd₁] at he₁; injection he₁ with e3; subst e3
    obtain ⟨Ω'_mid, hf₁, hf₂⟩ := State.update_comm_of_disjoint hdisj_loan he₂ hupd₂_l
    rw [hupd₂] at hf₁; injection hf₁ with e4; subst e4
    have hlook'_c : Ω'_l.lookup h_c = some u_c := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook_c]
    exact ⟨Ω'_l, ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_bor, ℓ, τ, τ_b, v_r, hloan_l, hbor_l, hloanNotAbs, hborNotAbs,
      hvalid, hnotInShr, hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize,
      eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
      h_c, hlook'_c, hf₂, (huniq_c.of_update hupd₁_l).of_update hupd₂_l⟩

def ActivateReservedOut (S_l S_r : EnvState) (Ω'_r : State) : Prop :=
  ∃ Ω'_l ρ'_l,
    IsActivateReservedStep S_l.Ω Ω'_l ∧
    ReorgEnv .llbcPlus S_l (S_l.stepTo Ω'_l ρ'_l) ∧
    (∀ σ, ρ'_l.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) ∧
    (∀ a, ρ'_l.lookup? (backVar a) = S_l.ρ.lookup? (backVar a)) ∧
    ∀ ρ'_r,
      (S_r.stepTo Ω'_r ρ'_r).WF →
      (∀ σ, ρ'_r.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ)) →
      (∀ a, ρ'_r.lookup? (backVar a) = S_r.ρ.lookup? (backVar a)) →
      StateRelEnv (S_l.stepTo Ω'_l ρ'_l) (S_r.stepTo Ω'_r ρ'_r)

theorem ActivateReservedOut.of_universal {S_l S_r : EnvState} {Ω'_r : State}
    (hS_l : S_l.WF)
    (h : ∃ Ω'_l, IsActivateReservedStep S_l.Ω Ω'_l ∧
      ∀ ρ'_l ρ'_r,
        (S_l.stepTo Ω'_l ρ'_l).WF → (S_r.stepTo Ω'_r ρ'_r).WF →
        (∀ σ, ρ'_l.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) →
        (∀ a, ρ'_l.lookup? (backVar a) = S_l.ρ.lookup? (backVar a)) →
        (∀ σ, ρ'_r.lookup? (symVar σ) = S_r.ρ.lookup? (symVar σ)) →
        (∀ a, ρ'_r.lookup? (backVar a) = S_r.ρ.lookup? (backVar a)) →
        StateRelEnv (S_l.stepTo Ω'_l ρ'_l) (S_r.stepTo Ω'_r ρ'_r)) :
    ActivateReservedOut S_l S_r Ω'_r := by
  obtain ⟨Ω'_l, hs_l, hrel_fn⟩ := h
  obtain ⟨ρ'_l, hreorg_l, hsym_l, hback_l⟩ := hs_l.exists_reorgEnv hS_l
  exact ⟨Ω'_l, ρ'_l, hs_l, hreorg_l, hsym_l, hback_l, fun ρ'_r hwf_r hsym_r hback_r =>
    hrel_fn ρ'_l ρ'_r (ReorgEnv.preserves_wf hS_l hreorg_l) hwf_r hsym_l hback_l hsym_r hback_r⟩

theorem ActivateReservedOut.of_preserves_sym_back {S_l S_r : EnvState} {Ω'_l Ω'_r : State}
    (hS_l : S_l.WF)
    (hs_l : IsActivateReservedStep S_l.Ω Ω'_l)
    (hsym_sr : ∀ σ, S_r.ρ.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ))
    (hback_sr : ∀ a, S_r.ρ.lookup? (backVar a) = S_l.ρ.lookup? (backVar a))
    (hmid : ∀ ρ'_l, (S_l.stepTo Ω'_l ρ'_l).WF →
      (∀ σ, ρ'_l.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) →
      (∀ a, ρ'_l.lookup? (backVar a) = S_l.ρ.lookup? (backVar a)) →
      ∃ ρ_mid, StateRelEnv (S_l.stepTo Ω'_l ρ'_l) (S_l.stepTo Ω'_r ρ_mid) ∧
        (∀ σ, ¬ Ω'_r.FreshSym σ → ρ_mid.lookup? (symVar σ) = ρ'_l.lookup? (symVar σ)) ∧
        (∀ A ∈ Ω'_r.abs, ρ_mid.lookup? (backVar A.absId) = ρ'_l.lookup? (backVar A.absId))) :
    ActivateReservedOut S_l S_r Ω'_r := by
  refine ActivateReservedOut.of_universal hS_l ⟨Ω'_l, hs_l,
    fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r => ?_⟩
  obtain ⟨ρ_mid, hstep, hs_m, hb_m⟩ := hmid ρ'_l hwf_l hsym_l hback_l
  refine hstep.trans (StateRelEnv.of_wf_sym_abs rfl (hstep.preserves_wf hwf_l) hwf_r (fun σ hnot => ?_)
    fun A hA f₀ f₁ hf₀ hf₁ => ?_)
  · dsimp [EnvState.stepTo]
    rw [hs_m σ hnot, hsym_l σ, hsym_r σ, hsym_sr σ]
  · dsimp [EnvState.stepTo] at hf₀ hf₁
    rw [hb_m A hA, hback_l A.absId] at hf₀
    rw [hback_r A.absId, hback_sr A.absId] at hf₁
    rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _

theorem ActivateReservedOut.of_same_env {S_l : EnvState} {Ω_r Ω'_l Ω'_r : State}
    (hS_l : S_l.WF)
    (hs_l : IsActivateReservedStep S_l.Ω Ω'_l)
    (hstep : ∀ ρ'_l, (S_l.stepTo Ω'_l ρ'_l).WF →
      StateRelEnv (S_l.stepTo Ω'_l ρ'_l) (S_l.stepTo Ω'_r ρ'_l)) :
    ActivateReservedOut S_l (S_l.stepTo Ω_r S_l.ρ) Ω'_r :=
  ActivateReservedOut.of_preserves_sym_back hS_l hs_l (fun _ => rfl) (fun _ => rfl)
    fun ρ'_l hwf_l _ _ => ⟨ρ'_l, hstep ρ'_l hwf_l, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem applyMergeAbsHLLC_lookup?_eq (A₀ A₁ A : RegionAbs) {ρ₁ ρ₂ : HLLCEnv}
    (hno₁ : ρ₁.NoTmpVars) (hno₂ : ρ₂.NoTmpVars)
    (hback : ∀ b, ρ₁.lookup? (backVar b) = ρ₂.lookup? (backVar b)) :
    (∀ σ, (applyMergeAbsHLLC A₀ A₁ A ρ₁).lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) ∧
    (∀ b, (applyMergeAbsHLLC A₀ A₁ A ρ₁).lookup? (backVar b) =
          (applyMergeAbsHLLC A₀ A₁ A ρ₂).lookup? (backVar b)) := by
  refine ⟨fun σ => by
    unfold applyMergeAbsHLLC
    simp [symVar_ne_backVar σ A.absId, symVar_ne_backVar σ A₁.absId,
          symVar_ne_backVar σ A₀.absId], fun b => ?_⟩
  by_cases hb : b = A.absId
  · subst hb
    let P : Var → Prop := fun y => y = backVar A₀.absId ∨ y = backVar A₁.absId ∨ ∃ i, y = tmpVar i
    have htmp : ∀ i, P (tmpVar i) := fun i => .inr (.inr ⟨i, rfl⟩)
    have hzip : ∀ (ls : List (Loan × HLLC.Ty)) (n k : Nat) q x,
        (q, x) ∈ ls.zip ((List.range n).map (fun i => tmpVar (k + i))) → P x := by
      intro ls n k q x hm
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.of_mem_zip hm).2
      exact htmp _
    have hzip₂ : ∀ (ls₁ ls₂ : List (Loan × HLLC.Ty)) (n₁ n₂ k₁ k₂ : Nat) q x,
        (q, x) ∈ ls₁.zip ((List.range n₁).map (fun i => tmpVar (k₁ + i))) ++
                 ls₂.zip ((List.range n₂).map (fun i => tmpVar (k₂ + i))) → P x := by
      intro ls₁ ls₂ n₁ n₂ k₁ k₂ q x hm
      rcases List.mem_append.mp hm with h₁ | h₂
      · exact hzip _ _ _ _ _ h₁
      · exact hzip _ _ _ _ _ h₂
    unfold applyMergeAbsHLLC
    simp only [HLLCEnv.lookup?_set, ↓reduceIte, Option.some.injEq, HLLC.Val.lam.injEq, true_and]
    refine HLLC.Expr.SubstOn.letTuple htmp _
      (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
      (fun ρa ρb h => by simp [HLLC.Expr.substMany_var, h _ (htmp 0)])
      (HLLC.Expr.SubstOn.letTuple htmp _
        (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
        (fun ρa ρb h => by
          simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (.inr (.inl rfl))]
          congr 1
          refine HLLC.Expr.SubstOn.mkTupleExpr (fun e he => ?_) ρa ρb h
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
          exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip _ _ _))
        (HLLC.Expr.SubstOn.letTuple htmp _
          (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact htmp _)
          (fun ρa ρb h => by
            simp only [HLLC.Expr.substMany_app, HLLC.Expr.substMany_var, h _ (.inl rfl)]
            congr 1
            refine HLLC.Expr.SubstOn.mkTupleExpr (fun e he => ?_) ρa ρb h
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
            exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip₂ _ _ _ _ _ _))
          (HLLC.Expr.SubstOn.mkTupleExpr (fun e he => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
            exact HLLC.Expr.SubstOn.lookupLoanVarExpr p (hzip₂ _ _ _ _ _ _))))) ρ₁ ρ₂ ?_
    rintro y (rfl | rfl | ⟨i, rfl⟩)
    · exact hback A₀.absId
    · exact hback A₁.absId
    · exact (hno₁ i).trans (hno₂ i).symm
  · unfold applyMergeAbsHLLC
    simp only [HLLCEnv.lookup?_set, mt backVar_inj.mp hb, ↓reduceIte, HLLCEnv.lookup?_erase]
    by_cases h1 : backVar b = backVar A₁.absId
    · simp [h1]
    · by_cases h0 : backVar b = backVar A₀.absId <;> simp [h1, h0, hback b]

private theorem lookup?_bindValSymsEnv_symVar_congr (v : Val) (hv : HLLC.Val) {ρ₁ ρ₂ : HLLCEnv}
    (hsym : ∀ σ, ρ₁.lookup? (symVar σ) = ρ₂.lookup? (symVar σ)) :
    ∀ σ, (bindValSymsEnv v hv ρ₁).lookup? (symVar σ) = (bindValSymsEnv v hv ρ₂).lookup? (symVar σ) := by
  induction v generalizing hv ρ₁ ρ₂ with
  | sym σ' _ =>
    intro σ
    by_cases he : σ = σ'
    · subst he; simp [bindValSymsEnv]
    · simp [bindValSymsEnv, mt symVar_inj.mp he, hsym σ]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv with
    | pair hv₀ hv₁ => exact ih₁ hv₁ (ih₀ hv₀ hsym)
    | _ => exact ih₁ _ (ih₀ _ hsym)
  | left v _ ih =>
    cases hv with
    | inl hv' => exact ih hv' hsym
    | _ => exact ih _ hsym
  | right v _ ih =>
    cases hv with
    | inr hv' => exact ih hv' hsym
    | _ => exact ih _ hsym
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv hsym
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hsym

private theorem evalVal_congr_find_sym {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {w : Val} {hv? : Option HLLC.Val}
    (hev : EvalVal Ω₁ ρ₁ w hv?)
    (hw_bor : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true → Ω₂.containsBorrowShrRes ℓ)
    (hfind : ∀ ℓ, Ω₂.containsBorrowShrRes ℓ → Ω₂.findSharedLoanVal? ℓ = Ω₁.findSharedLoanVal? ℓ)
    (hsym : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ w hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [← hsym σ]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair (ih₀ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h]))
                (ih₁ fun ℓ h => hw_bor ℓ (by simp [Val.containsBorrowShrRes, h]))
  | left τ _ ih => exact .left τ (ih fun ℓ h => hw_bor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | right τ _ ih => exact .right τ (ih fun ℓ h => hw_bor ℓ (by simpa [Val.containsBorrowShrRes] using h))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih fun ℓ' h => hw_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih fun ℓ' h => hw_bor ℓ' (by simpa [Val.containsBorrowShrRes] using h))
  | @borrowShr ℓ τ _ _ hf _ ih =>
    have hb₂ := hw_bor ℓ (by simp [Val.containsBorrowShrRes])
    have hf₂ := (hfind ℓ hb₂).trans hf
    exact .borrowShr τ hf₂ (ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h)
  | @borrowRes ℓ τ _ _ hf _ ih =>
    have hb₂ := hw_bor ℓ (by simp [Val.containsBorrowShrRes])
    have hf₂ := (hfind ℓ hb₂).trans hf
    exact .borrowRes τ hf₂ (ih fun _ h => containsBorrowShrRes_of_findSharedLoanVal? hf₂ h)
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem activateReserved_evalHoleOrVal_loanShr {S_l : EnvState} {Ω'_l : State} {ρ'_l : HLLCEnv}
    {ℓ ℓ₀ : Loan} {h_s : Hole} {v : Val} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF) (hwf_l : (S_l.stepTo Ω'_l ρ'_l).WF)
    (hs_on : IsActivateReservedStepOn ℓ S_l.Ω Ω'_l)
    (hlook : S_l.lookup h_s = some (.loanShr ℓ₀ v)) (huniq : h_s.UniqueAbsIn S_l.Ω)
    (hlook' : Ω'_l.lookup h_s = some (.loanShr ℓ₀ v))
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_s v hv?)
    (hsym_l : ∀ σ, ρ'_l.lookup? (symVar σ) = S_l.ρ.lookup? (symVar σ)) :
    ∃ hv_v, hv? = some hv_v ∧ EvalHoleOrVal Ω'_l ρ'_l h_s v (some hv_v) := by
  have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS_l.uniqueLoanShr ℓ₀) hlook huniq
  obtain ⟨hv_v, hev_v⟩ := hS_l.evalVal_of_findSharedLoanVal? hf₀
  cases EvalHoleOrVal.of_evalVal_some hev_v heval
  obtain ⟨_, _, _, h_loan, h_bor, τ, τ_b, v_r, hloan, hbor, hloanNotAbs, hborNotAbs,
    hvalid, hnotInShr, _, _, _, hupd₁, hupd₂, _, _⟩ := hs_on
  obtain ⟨_, _, _, _, _, _, hf₃, hf'⟩ := reorg_activateReserved_loanShr
    hS_l.wf_Ω.allUniqueAbs hS_l.uniqueLoanShr hS_l.loanShrClean hloan hbor hloanNotAbs hborNotAbs
    hvalid hnotInShr hupd₁ hupd₂
  obtain ⟨hv'?, heval'⟩ := EvalHoleOrVal.exists_of_wf hwf_l h_s fun ℓ' hc =>
    containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hc)
  have hev_v' : EvalVal Ω'_l ρ'_l v (some hv_v) := evalVal_congr_find_sym hev_v
    (fun ℓ' hc => containsBorrowShrRes_of_lookup hlook' (by simpa [Val.containsBorrowShrRes] using hc))
    (fun ℓ' hbsr => by
      have hne : ℓ' ≠ ℓ := by
        rintro rfl
        exact (hwf_l.wf_Ω.noMixedLoans ℓ' (hwf_l.wf_Ω.borrowShrResHasLoan ℓ' hbsr)).1
          ((State.containsLoanMut_iff_anyValTree Ω'_l ℓ').mpr
            (State.AnyValTree.of_lookup (State.lookup_of_update hupd₂) (by simp [Val.treeSum, fLoanMut])))
      exact (hf' ℓ' hne).trans (hf₃ ℓ'))
    hsym_l
  cases EvalHoleOrVal.of_evalVal_some hev_v' heval'
  exact ⟨hv_v, rfl, heval'⟩

theorem activateReserved_step {S_l S_r : EnvState} {Ω'_r : State}
    (hrel : StateRelEnv S_l S_r)
    (hS_l : S_l.WF)
    (hstep : IsActivateReservedStep S_r.Ω Ω'_r) :
    ActivateReservedOut S_l S_r Ω'_r := by
  induction hrel generalizing Ω'_r with
  | refl S =>
    obtain ⟨ρ'_l, hreorg, hsym_l, hback_l⟩ := hstep.exists_reorgEnv hS_l
    exact ⟨Ω'_r, ρ'_l, hstep, hreorg, hsym_l, hback_l, fun ρ'_r hwf_r hsym_r hback_r =>
      StateRelEnv.of_wf_sym_abs rfl (ReorgEnv.preserves_wf hS_l hreorg) hwf_r
        (fun σ _ => (hsym_l σ).trans (hsym_r σ).symm)
        (fun B _ f₀ f₁ hf₀ hf₁ => by
          dsimp [EnvState.stepTo] at hf₀ hf₁
          rw [hback_l] at hf₀; rw [hback_r] at hf₁; rw [hf₁] at hf₀
          injection hf₀ with e; subst e; exact .refl _)⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs _ _ =>
    dsimp only at hstep
    obtain ⟨Ω₁, Ω₂, Ω₃, h_loan, h_bor, ℓ, τ, τ_b, v_r, hloan, hbor, hloanNotAbs, hborNotAbs,
      hvalid, hnotInShr, hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
    have hs_on : IsActivateReservedStepOn ℓ Ω Ω'_r :=
      ⟨Ω₁, Ω₂, Ω₃, h_loan, h_bor, τ, τ_b, v_r, hloan, hbor, hloanNotAbs, hborNotAbs,
        hvalid, hnotInShr, hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩
    refine ActivateReservedOut.of_universal hS_l ⟨Ω'_r, hs_on.toStep,
      fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r =>
        StateRelEnv.of_wf_sym_abs rfl hwf_l hwf_r (fun σ hnot => ?_) (fun B hB f₀ f₁ hf₀ hf₁ => ?_)⟩
    · obtain ⟨hv, h₀, h₁⟩ := hsym σ (fun hf => hnot (activateReserved_preserves_freshSym hs_on hf))
      dsimp [EnvState.stepTo]; rw [hsym_l, h₀, hsym_r, h₁]
    · obtain ⟨x₀, b₀, x₁, b₁, h₀, h₁, hceq⟩ := habs B (activateReserved_abs_eq hs_on ▸ hB)
      dsimp [EnvState.stepTo] at hf₀ hf₁
      rw [hback_l, h₀] at hf₀; rw [hback_r, h₁] at hf₁; cases hf₀; cases hf₁; exact hceq
  | trans hr₁ hr₂ ih₁ ih₂ =>
    obtain ⟨Ω'_mid, ρ'_mid, hs_mid, hreorg_mid, hsym_mid, hback_mid, hrel₂⟩ :=
      ih₂ (hr₁.preserves_wf hS_l) hstep
    obtain ⟨Ω'_l, ρ'_l, hs_l, hreorg_l, hsym_l, hback_l, hrel₁⟩ := ih₁ hS_l hs_mid
    have hr₁' := hrel₁ ρ'_mid (ReorgEnv.preserves_wf (hr₁.preserves_wf hS_l) hreorg_mid) hsym_mid hback_mid
    exact ⟨Ω'_l, ρ'_l, hs_l, hreorg_l, hsym_l, hback_l,
      fun ρ'_r hwf_r hsym_r hback_r => hr₁'.trans (hrel₂ ρ'_r hwf_r hsym_r hback_r)⟩
  | @toSymbolic S_l Ω_r h_s v_s σ τ_s hv_s hlook hplain hfresh hupd heval hsize hty huniq =>
    dsimp only [EnvState.stepTo] at hstep
    obtain ⟨_, _, _, _, _, _, _, _, _, hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize_r, hty_r⟩ := hstep
    obtain ⟨Ω'_l, hs_l, hfn⟩ := ReorgEnv.activateReserved_comm_toSymbolic
      hlook hplain hfresh hupd heval hsize hty (Hole.uniqueAbsIn_iff_countP.mp huniq)
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize_r hty_r
    exact ActivateReservedOut.of_universal hS_l ⟨Ω'_l, hs_l,
      fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r =>
        hfn ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r
          fun a => (hback_r a).trans (HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ a).symm)⟩
  | @moveValue S_l Ω₁_mv h_mv v_mv u τ_mv hv?_mv ρ'_mv hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    have hS_r := (StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty).preserves_wf hS_l
    obtain ⟨Ω'_l, hs_l, hm'⟩ := activateReserved_comm_moveValue
      ⟨hnotInBor, hnotInAbs, _, _, hlook, hnoOuter, hupd, hfresh, hsize, eqUpToRegions_stateValTy_iff.mp hty, rfl⟩
      hS_r.wf_Ω hstep
    exact ActivateReservedOut.of_preserves_sym_back hS_l hs_l
      (fun σ => (href.lookup?_symVar σ).trans (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm _))
      (fun a => (href.lookup?_backVar a).trans (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u a).symm _))
      fun ρ'_l hwf_l _ _ =>
        let ⟨ρ_mid, hm_rel, hs_m, hb_m⟩ := hm'.exists_stateRelMEnv hwf_l
        ⟨ρ_mid, hm_rel.to_stateRelEnv, fun σ _ => hs_m σ, fun B _ => hb_m B.absId⟩
  | @toAbs S_l u v_u As e_src ρ_out hlook hsrc htoAbs hnodup hfresh =>
    obtain ⟨Ω₁_l, Ω₂_l, Ω₃_l, Ω'_l, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hne_bor, hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize, hty,
      hΩ'_eq, hlook'_u, hfresh'_abs⟩ := activateReserved_comm_toAbs hlook htoAbs.toToAbs hnodup hfresh hstep
    obtain ⟨ρ'_l, href_l, hend_l⟩ := ReorgEnv.exists_activateReserved_of_wf (m := .llbcPlus) hS_l
      hloan_l hbor_l hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l hsize hty
    have hS'_l : (S_l.stepTo Ω'_l ρ'_l).WF := ReorgEnv.preserves_wf hS_l hend_l
    have hroot_id : ∀ h₀ : Hole, h₀.rootIdent? = some (.unnamed u) → h₀.root = .id (.unnamed u) := by
      intro h₀ hr
      induction h₀ with
      | id _ => injection hr with e; subst e; rfl
      | abs _ _ => cases hr
      | step _ _ ih => exact ih hr
    have hu_eq : ρ'_l.lookup? (anonVar u) = S_l.ρ.lookup? (anonVar u) :=
      href_l.lookup?_of_ne_root (id₁ := .unnamed u) fun id₀ hr he => hne_bor (hroot_id h_bor (he ▸ hr))
    have he_src : ∀ ρ : HLLCEnv, e_src.substMany ρ = e_src := by cases hsrc <;> intro _ <;> simp
    have hsrc' : ToAbsSourceExpr Ω'_l ρ'_l u v_u e_src := by
      cases hsrc with
      | bound hb => exact .bound (hu_eq.trans hb)
      | unbound hbot hu => exact .unbound hbot (hu_eq.trans hu)
    obtain ⟨ρ'_mid, htoAbs', hs_ta, hb_ta, hm_ta⟩ := htoAbs.reexec_closed he_src (ρ'_l.erase (anonVar u))
    have hstep_ta : StateRelEnv (S_l.stepTo Ω'_l ρ'_l) (S_l.stepTo Ω'_r ρ'_mid) := by
      have h := StateRelEnv.toAbs (S_l := S_l.stepTo Ω'_l ρ'_l) hlook'_u hsrc' htoAbs' hnodup hfresh'_abs
      dsimp only [EnvState.stepTo] at h; rwa [← hΩ'_eq] at h
    refine ⟨Ω'_l, ρ'_l, ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_bor, ℓ, τ, τ_b, v_r,
        hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize, hty⟩,
      hend_l, href_l.lookup?_symVar, href_l.lookup?_backVar,
      fun ρ'_r hwf_r hsym_r hback_r => hstep_ta.trans (StateRelEnv.of_wf_sym_abs rfl
        (hstep_ta.preserves_wf hS'_l) hwf_r (fun σ _ => ?_) (fun B _ f₀ f₁ hf₀ hf₁ => ?_))⟩
    · dsimp [EnvState.stepTo] at hsym_r ⊢
      rw [(hs_ta σ).1, hsym_r σ, (hs_ta σ).2]
      simp [(anonVar_ne_symVar u σ).symm, href_l.lookup?_symVar]
    · dsimp [EnvState.stepTo] at hf₀ hf₁ hback_r; rw [hback_r] at hf₁
      by_cases hex : ∃ C ∈ As, C.absId = B.absId
      · obtain ⟨C, hC, hEq⟩ := hex; have h := hm_ta C hC; rw [hEq] at h
        rw [h, hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
      · have hnotB : ∀ C ∈ As, C.absId ≠ B.absId := fun C hC hEq => hex ⟨C, hC, hEq⟩
        rw [(hb_ta B.absId hnotB).1] at hf₀; rw [(hb_ta B.absId hnotB).2] at hf₁
        simp only [HLLCEnv.lookup?_erase, (anonVar_ne_backVar u B.absId).symm, ↓reduceIte,
                   href_l.lookup?_backVar] at hf₀ hf₁
        rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
  | @mergeAbs S_l A₀ A₁ A _ hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    cases hmerge with
    | mk hmerge =>
    let Ω_l := S_l.Ω
    dsimp only [EnvState.stepTo] at hstep
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have habs₂ : Ω₂_r.abs = ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A] := hc2.trans hc1
    have hA_no : A.containsLoan ℓ = Bool.false := by
      cases hc : A.containsLoan ℓ with
      | false => rfl
      | true => exact False.elim (hnoLoan (Or.inr ⟨A, habs₂ ▸ List.mem_append_right _ (List.mem_singleton.mpr rfl), hc⟩))
    have hnoLoan_l : ({ Ω₂_r with abs := Ω_l.abs } : State).FreshLoan ℓ := by
      have ⟨hA₀_mem, hA₀_id⟩ := State.mem_abs_of_findAbs? hA₀
      have ⟨hA₁_mem, hA₁_id⟩ := State.mem_abs_of_findAbs? hA₁
      rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hnoLoan (Or.inl ⟨id, z, hg, hc⟩)
      · by_cases hb0 : B.absId = A₀.absId
        · have hBA : B = A₀ := RegionAbs.eq_of_countP_le_one huniq₀ hA₀_mem hB hA₀_id hb0
          subst hBA
          have hcm := hmerge.containsLoanMut_of_cancelled hA_no (Or.inl hc)
          have hA_lm : A.containsLoanMut ℓ = Bool.false := by
            cases hm : A.containsLoanMut ℓ with
            | false => rfl
            | true => rw [RegionAbs.containsLoan_of_containsLoanMut hm] at hA_no; cases hA_no
          have hf_rem := (hnoDupMut ℓ hcm hA_lm).1
          have hloan_rem : ((Ω_l.removeAbs B.absId).removeAbs A₁.absId).lookup h_loan = some (.loanShr ℓ v_r) := by
            rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := ((Ω_l.removeAbs B.absId).removeAbs A₁.absId).pushAbs A) (Ω₂ := (Ω_l.removeAbs B.absId).removeAbs A₁.absId) rfl hloanNotAbs, hloan]
          have hcon := hf_rem.containsLoan_false_of_lookup hloan_rem
          simp [Val.containsLoan] at hcon
        · by_cases hb1 : B.absId = A₁.absId
          · have hBA : B = A₁ := RegionAbs.eq_of_countP_le_one huniq₁ hA₁_mem hB hA₁_id hb1
            subst hBA
            have hcm := hmerge.containsLoanMut_of_cancelled hA_no (Or.inr hc)
            have hA_lm : A.containsLoanMut ℓ = Bool.false := by
              cases hm : A.containsLoanMut ℓ with
              | false => rfl
              | true => rw [RegionAbs.containsLoan_of_containsLoanMut hm] at hA_no; cases hA_no
            have hf_rem := (hnoDupMut ℓ hcm hA_lm).1
            have hloan_rem : ((Ω_l.removeAbs A₀.absId).removeAbs B.absId).lookup h_loan = some (.loanShr ℓ v_r) := by
              rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := ((Ω_l.removeAbs A₀.absId).removeAbs B.absId).pushAbs A) (Ω₂ := (Ω_l.removeAbs A₀.absId).removeAbs B.absId) rfl hloanNotAbs, hloan]
            have hcon := hf_rem.containsLoan_false_of_lookup hloan_rem
            simp [Val.containsLoan] at hcon
          · refine hnoLoan (Or.inr ⟨B, habs₂ ▸ List.mem_append_left _ ?_, hc⟩)
            simp [State.removeAbs, List.mem_filter, hB, hb0, hb1]
    let Ω_rem := (Ω_l.removeAbs A₀.absId).removeAbs A₁.absId
    have hloan_rem : Ω_rem.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hloanNotAbs, hloan]
    have hbor_rem : Ω_rem.lookup h_bor = some (.borrowRes ℓ τ_b) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hborNotAbs, hbor]
    obtain ⟨hc1_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hborNotAbs hclear₁
    obtain ⟨hc2_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_rem.abs }) rfl hloanNotAbs hclear₂
    obtain ⟨hu1_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_rem) rfl hborNotAbs hupd₁
    obtain ⟨hu2_rem, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_rem.abs }) rfl hloanNotAbs hupd₂
    have hnoLoan_rem : ({ Ω₂_r with abs := Ω_rem.abs } : State).FreshLoan ℓ := by
      rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hnoLoan (Or.inl ⟨id, z, hg, hc⟩)
      · exact hnoLoan (Or.inr ⟨B, habs₂ ▸ List.mem_append_left _ hB, hc⟩)
    have hstep_rem : IsActivateReservedStepOn ℓ Ω_rem { Ω'_r with abs := Ω_rem.abs } :=
      ⟨{ Ω₁_r with abs := Ω_rem.abs }, { Ω₂_r with abs := Ω_rem.abs }, { Ω₃_r with abs := Ω_rem.abs },
        h_loan, h_bor, τ, τ_b, v_r, hloan_rem, hbor_rem, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hc1_rem, hc2_rem, hnoLoan_rem, hu1_rem, hu2_rem, hsize,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩
    have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hloanNotAbs, hloan]
    have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ τ_b) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hborNotAbs, hbor]
    obtain ⟨hc1_l, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hborNotAbs hclear₁
    obtain ⟨hc2_l, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hclear₂
    obtain ⟨hu1_l, habs_u1⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_rem.pushAbs A) (Ω₂ := Ω_l) rfl hborNotAbs hupd₁
    obtain ⟨hu2_l, habs_u2⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
    have habs'_r : Ω'_r.abs = Ω_rem.abs ++ [A] := habs_u2.trans habs_u1
    have hnoDupShr' : ∀ ℓ' : Loan,
        A₁.containsBorrowShrRes ℓ' = Bool.true → A.containsBorrowShrRes ℓ' = Bool.false →
          ¬ (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).containsLoanShr ℓ' := by
      intro ℓ' h1 h2
      have hno0 := hnoDupShr ℓ' h1 h2
      have hne' : ℓ' ≠ ℓ := fun heq => by
        subst heq
        exact IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ') hloan_rem
          (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs) (by simp [Val.countLoanShr])
          (isZeroOf_countLoanShr_iff.mpr hno0)
      have hls_iff := activateReserved_isZeroOf_iff (valHoleAdditive_countLoanShr ℓ') hstep_rem
        (fun _ => rfl) (fun _ => rfl) (fun _ => by simp [Val.countLoanShr, beq_false_of_ne hne'])
      exact isZeroOf_countLoanShr_iff.mp (hls_iff.mp (isZeroOf_countLoanShr_iff.mpr hno0))
    have hnoDupMut' : ∀ ℓ' : Loan,
        A₀.containsLoanMut ℓ' = Bool.true → A.containsLoanMut ℓ' = Bool.false →
          (({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId |>.removeAbs A₁.absId).FreshLoan ℓ' ∧
            A.containsLoan ℓ' = Bool.false := by
      intro ℓ' h1 h2
      obtain ⟨hf0, hA_c⟩ := hnoDupMut ℓ' h1 h2
      have hne' : ℓ' ≠ ℓ := fun heq => by
        subst heq; have hc := hf0.containsLoan_false_of_lookup hloan_rem; simp [Val.containsLoan] at hc
      exact ⟨activateReserved_preserves_freshLoan hstep_rem hne' hf0, hA_c⟩
    have hΩ'_eq : Ω'_r = ((({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A := by
      apply State.ext
      · intro _; rfl
      · simp only [State.pushAbs, State.removeAbs]; exact habs'_r
    refine ActivateReservedOut.of_universal hS_l ⟨{ Ω'_r with abs := Ω_l.abs },
      ⟨{ Ω₁_r with abs := Ω_l.abs }, { Ω₂_r with abs := Ω_l.abs }, { Ω₃_r with abs := Ω_l.abs },
        h_loan, h_bor, ℓ, τ, τ_b, v_r, hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hc1_l, hc2_l, hnoLoan_l, hu1_l, hu2_l, hsize,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩,
      fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r => ?_⟩
    have hstep_m : StateRelEnv (S_l.stepTo { Ω'_r with abs := Ω_l.abs } ρ'_l)
        (S_l.stepTo Ω'_r (applyMergeAbsHLLC A₀ A₁ A ρ'_l)) := by
      rw [hΩ'_eq]
      exact StateRelEnv.mergeAbs (S_l := S_l.stepTo { Ω'_r with abs := Ω_l.abs } ρ'_l)
        hA₀ hA₁ hne (.mk hmerge) huniq₀ huniq₁ hfreshAbs hnoDupShr' hnoDupMut'
    obtain ⟨hs_ma, hb_ma⟩ := applyMergeAbsHLLC_lookup?_eq A₀ A₁ A (ρ₁ := ρ'_l) (ρ₂ := S_l.ρ) hwf_l.no_tmp hS_l.no_tmp hback_l
    obtain ⟨hs_ma₀, _⟩ := applyMergeAbsHLLC_lookup?_eq A₀ A₁ A (ρ₁ := S_l.ρ) (ρ₂ := S_l.ρ) hS_l.no_tmp hS_l.no_tmp (fun _ => rfl)
    refine hstep_m.trans (StateRelEnv.of_wf_sym_abs rfl (hstep_m.preserves_wf hwf_l) hwf_r
      (fun σ _ => by dsimp [EnvState.stepTo] at hsym_r ⊢; rw [hs_ma, hsym_l, hsym_r, hs_ma₀])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁ hback_r
        rw [hb_ma] at hf₀; rw [hback_r] at hf₁; rw [hf₁] at hf₀
        injection hf₀ with e; subst e; exact .refl _))
  | @clearAbs S_l A hA hempty huniq =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := S_l.Ω.removeAbs A.absId) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have habs₂ : Ω₂_r.abs = (S_l.Ω.removeAbs A.absId).abs := hc2.trans hc1
    have hnoLoan_l : ({ Ω₂_r with abs := S_l.Ω.abs } : State).FreshLoan ℓ := by
      have ⟨hA_mem, hA_id⟩ := State.mem_abs_of_findAbs? hA
      rintro (⟨id, z, hg, hc⟩ | ⟨B, hB, hc⟩)
      · exact hnoLoan (Or.inl ⟨id, z, hg, hc⟩)
      · by_cases hBeq : B.absId = A.absId
        · have hBA : B = A := RegionAbs.eq_of_countP_le_one huniq hA_mem hB hA_id hBeq
          subst hBA; simp [RegionAbs.containsLoan, hempty] at hc
        · exact hnoLoan (Or.inr ⟨B, habs₂ ▸ by simp [State.removeAbs, List.mem_filter, hB, hBeq], hc⟩)
    refine ActivateReservedOut.of_universal hS_l (ReorgEnv.activateReserved_comm_abs_only
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan_l hupd₁ hupd₂ hsize hty rfl
      fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r => ?_)
    have hstep_c := StateRelEnv.clearAbs (S_l := S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l) hA hempty huniq
    refine hstep_c.trans (StateRelEnv.of_wf_sym_abs rfl (hstep_c.preserves_wf hwf_l) hwf_r
      (fun σ _ => by
        dsimp [EnvState.stepTo] at hsym_r ⊢
        simp [hsym_l, hsym_r])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁ hback_r; rw [hback_r] at hf₁
        by_cases hb : backVar B.absId = backVar A.absId <;> simp [hb, hback_l] at hf₀ hf₁
        rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _))
  | @freshMutLoan S_l Ω₁_m h_m v_m ℓ_m τ_m u hv?_m ρ'_m hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    have hS_r := (StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty).preserves_wf hS_l
    obtain ⟨Ω'_l, hs_l, hm'⟩ := activateReserved_comm_freshMutLoan
      ⟨hnotInShr, hnotInAbs, hfreshLoan, _, _, hlook, hupd, hfreshAnon, hsize, eqUpToRegions_stateValTy_iff.mp hty, rfl⟩
      hS_r.wf_Ω hstep
    exact ActivateReservedOut.of_preserves_sym_back hS_l hs_l
      (fun σ => (href.lookup?_symVar σ).trans ((initFreshMutLoanRootEnv_lookup?_symVar h_m v_m τ_m _ σ).trans
        (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm _)))
      (fun a => (href.lookup?_backVar a).trans ((initFreshMutLoanRootEnv_lookup?_backVar h_m v_m τ_m _ a).trans
        (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u a).symm _)))
      fun ρ'_l hwf_l _ _ =>
        let ⟨ρ_mid, hm_rel, hs_m, hb_m⟩ := hm'.exists_stateRelMEnv hwf_l
        ⟨ρ_mid, hm_rel.to_stateRelEnv, fun σ _ => hs_m σ, fun B _ => hb_m B.absId⟩
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    obtain ⟨Ω'_l, hs_l, hlook'_s, hfresh', hupd'_s, huniq'_s⟩ :=
      activateReserved_comm_freshSharedLoan hlook hfreshLoan hupd hnotLoanShr hnotStepShr huniq hcan hstep
    exact ActivateReservedOut.of_same_env hS_l hs_l fun _ _ =>
      StateRelEnv.freshSharedLoan hlook'_s hfresh' hupd'_s hnotLoanShr huniq'_s hnotStepShr hcan
  | @reborrowMutBorrow S_l Ω₁_m h_m ℓ₀ ℓ₁ v_m τ_m u hv?_m hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    have hS_r := (StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty).preserves_wf hS_l
    obtain ⟨Ω'_l, Ω'_1, h'_m, v'_m, hs_l, hΩ'_eq, hlook'_m, hfresh'₁, hupd'_m, hfresh'_u, hsize'_m, huniq'_m, hty'_m⟩ :=
      activateReserved_comm_reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty hS_r.wf_Ω hstep
    refine ActivateReservedOut.of_preserves_sym_back hS_l hs_l
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm _)
      (fun a => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u a).symm _)
      fun ρ'_l hwf_l _ _ => ?_
    obtain ⟨hv'?, heval'⟩ := EvalHoleOrVal.exists_of_wf hwf_l h'_m fun ℓ' hc =>
      containsBorrowShrRes_of_lookup hlook'_m (by simpa [Val.containsBorrowShrRes] using hc)
    refine ⟨ρ'_l.setOpt (anonVar u) hv'?, ?_,
      fun σ _ => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm _,
      fun B _ => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm _⟩
    rw [hΩ'_eq]
    exact StateRelEnv.reborrowMutBorrow (S_l := S_l.stepTo Ω'_l ρ'_l)
      hlook'_m hfresh'₁ hupd'_m hfresh'_u heval' hsize'_m huniq'_m hty'_m
  | @freshSharedBorrow S_l h₀ ℓ₀ v₀ u τ_shr hv?_0 hlook hfreshAnon heval hty =>
    have hS_r := (StateRelEnv.freshSharedBorrow hlook hfreshAnon heval hty).preserves_wf hS_l
    obtain ⟨Ω'_l, v'₀, hs_l, hΩ'_eq, hlook'₀, hfresh'_u, hty'⟩ :=
      activateReserved_comm_freshSharedBorrow hlook hfreshAnon hty hS_r.wf_Ω hstep
    refine ActivateReservedOut.of_preserves_sym_back hS_l hs_l
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm _)
      (fun a => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u a).symm _)
      fun ρ'_l hwf_l _ _ => ?_
    obtain ⟨hv'?, heval'⟩ := EvalHoleOrVal.exists_of_wf hwf_l h₀ fun ℓ' hc =>
      containsBorrowShrRes_of_lookup hlook'₀ (by simpa [Val.containsBorrowShrRes] using hc)
    refine ⟨ρ'_l.setOpt (anonVar u) hv'?, ?_,
      fun σ _ => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm _,
      fun B _ => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm _⟩
    rw [hΩ'_eq]
    exact StateRelEnv.freshSharedBorrow (S_l := S_l.stepTo Ω'_l ρ'_l) hlook'₀ hfresh'_u heval' hty'
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_s ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv? hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    obtain ⟨ℓ, Ω'_l, Ω'₁, Ω'₂, Ω'₃, hs_on, _, hΩ'_eq, hlook'_s, hpart', hfreshLoan', hfreshAbs', hupd'_s, hnoLoanShr', hrew', hnoMut', huniqInner', huniq', hfreshSplits', hrewSplits'⟩ :=
      activateReserved_comm_reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hstep
    refine ActivateReservedOut.of_universal hS_l ⟨Ω'_l, hs_on.toStep,
      fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r => ?_⟩
    obtain ⟨hv_v, rfl, heval'⟩ :=
      activateReserved_evalHoleOrVal_loanShr hS_l hwf_l hs_on hlook huniq hlook'_s heval hsym_l
    have hstep_sl : StateRelEnv (S_l.stepTo Ω'_l ρ'_l)
        (S_l.stepTo Ω'_r ((bindValSymsOptEnv v_fresh (some hv_v) ρ'_l).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
      rw [hΩ'_eq]
      exact StateRelEnv.reborrowSharedLoan (S_l := S_l.stepTo Ω'_l ρ'_l)
        hlook'_s hpart' hfreshLoan' hfreshAbs' hupd'_s hnoLoanShr' hrew' heval'
        hnoMut' hnodupInner huniqInner' huniq' hfreshSplits' hneSplits hnodupSplits hrewSplits'
    refine hstep_sl.trans (StateRelEnv.of_wf_sym_abs rfl (hstep_sl.preserves_wf hwf_l) hwf_r
      (fun σ _ => by
        dsimp [EnvState.stepTo, bindValSymsOptEnv] at hsym_r ⊢
        rw [HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ absId), hsym_r,
            HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ absId)]
        exact lookup?_bindValSymsEnv_symVar_congr v_fresh hv_v hsym_l σ)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo, bindValSymsOptEnv] at hf₀ hf₁ hback_r; rw [hback_r] at hf₁
        by_cases hb : backVar B.absId = backVar absId <;>
          simp only [HLLCEnv.lookup?_set, hb, ↓reduceIte,
                     HLLCEnv.lookup?_bindValSymsEnv_backVar, hback_l] at hf₀ hf₁ <;>
          (rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _)))
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    obtain ⟨Ω'_l, hs_l, habs_eq, hlook'_a, hnoBor'_a, hupd'_a, hfresh₀'⟩ :=
      activateReserved_comm_absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq hstep
    exact ActivateReservedOut.of_same_env hS_l hs_l fun _ _ =>
      StateRelEnv.absEndSharedLoan hinAbs hlook'_a hnoBor'_a hupd'_a hfresh₀'
        (Hole.uniqueAbsIn_iff_countP.mpr fun a ha => habs_eq ▸ Hole.uniqueAbsIn_iff_countP.mp huniq a ha)
  | @absEndDupSharedBorrow S_l A ℓ₀ τ₁ τ₂ pre suf hA hvals hloan₀ huniq =>
    let Ω_l := S_l.Ω
    dsimp only [EnvState.stepTo] at hstep
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) (Ω₂ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have habs₂ : Ω₂_r.abs = (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)).abs := hc2.trans hc1
    have hnoLoan_l := activateReserved_freshLoan_of_updateAbsVals hA huniq habs₂ hnoLoan
      (fun z hz hzc => by
        rw [hvals] at hz; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with (hp | (rfl | rfl)) | hs
        · exact ⟨z, by simp [hp], hzc⟩
        · exact ⟨.borrowShr ℓ₀ τ₁, by simp, hzc⟩
        · exact ⟨.borrowShr ℓ₀ τ₁, by simp, by simpa [Val.containsLoan] using hzc⟩
        · exact ⟨z, by simp [hs], hzc⟩)
    have hne₀ : ℓ ≠ ℓ₀ := by
      have ⟨hA_mem, _⟩ := State.mem_abs_of_findAbs? hA
      intro heq; subst heq
      refine hnoLoan (Or.inr ⟨{ A with vals := pre ++ [.borrowShr ℓ τ₁] ++ suf }, ?_, ?_⟩)
      · rw [habs₂]; simp only [State.updateAbsVals, List.mem_map]
        exact ⟨A, hA_mem, by simp⟩
      · simp [RegionAbs.containsLoan, Val.containsLoan]
    have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) (Ω₂ := Ω_l) rfl hloanNotAbs, hloan]
    have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ τ_b) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) (Ω₂ := Ω_l) rfl hborNotAbs, hbor]
    obtain ⟨hc1_l, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) (Ω₂ := Ω_l) rfl hborNotAbs hclear₁
    obtain ⟨hc2_l, _⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hclear₂
    obtain ⟨hu1_l, habs_u1⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) (Ω₂ := Ω_l) rfl hborNotAbs hupd₁
    obtain ⟨hu2_l, habs_u2⟩ := State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₃_r) (Ω₂ := { Ω₃_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
    obtain ⟨h_l0, v_l0, hl0⟩ := hloan₀
    obtain ⟨v'_l0, hl0'⟩ := activateReserved_exists_loanShr_after hl0 hloan_l hbor_l hvalid hu1_l hu2_l hne₀
    have hΩ'_eq : ({ Ω'_r with abs := Ω_l.abs } : State).updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf) = Ω'_r := by
      apply State.ext
      · intro _; rfl
      · simp only [State.updateAbsVals]; exact (habs_u2.trans habs_u1).symm
    refine ActivateReservedOut.of_same_env hS_l
      ⟨{ Ω₁_r with abs := Ω_l.abs }, { Ω₂_r with abs := Ω_l.abs }, { Ω₃_r with abs := Ω_l.abs },
        h_loan, h_bor, ℓ, τ, τ_b, v_r, hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hc1_l, hc2_l, hnoLoan_l, hu1_l, hu2_l, hsize,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩
      fun ρ'_l _ => ?_
    rw [← hΩ'_eq]
    exact StateRelEnv.absEndDupSharedBorrow (S_l := S_l.stepTo { Ω'_r with abs := Ω_l.abs } ρ'_l)
      hA hvals ⟨h_l0, v'_l0, hl0'⟩ huniq
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω₃ h_s ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv? hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    obtain ⟨ℓ, Ω'_l, Ω'₁, Ω'₂, Ω'₃, hs_on, _, hΩ'_eq, hlook'_s, hpart', hfreshLoan', hfreshAbs', hupd'_s, hrew', huniqInner', huniq', hfreshSplits', hrewSplits'⟩ :=
      activateReserved_comm_reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits hstep
    refine ActivateReservedOut.of_universal hS_l ⟨Ω'_l, hs_on.toStep,
      fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r => ?_⟩
    obtain ⟨hv_v, rfl, heval'⟩ :=
      activateReserved_evalHoleOrVal_loanShr hS_l hwf_l hs_on hloan huniq hlook'_s heval hsym_l
    have hstep_sb : StateRelEnv (S_l.stepTo Ω'_l ρ'_l)
        (S_l.stepTo Ω'_r ((bindValSymsOptEnv v_fresh (some hv_v) ρ'_l).set
          (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) := by
      rw [hΩ'_eq]
      exact StateRelEnv.reborrowSharedBorrow (S_l := S_l.stepTo Ω'_l ρ'_l)
        hlook'_s hpart' hfreshLoan' hfreshAbs' hupd'_s hrew' heval'
        hnodupInner huniqInner' huniq' hfreshSplits' hneSplits hnodupSplits hrewSplits'
    refine hstep_sb.trans (StateRelEnv.of_wf_sym_abs rfl (hstep_sb.preserves_wf hwf_l) hwf_r
      (fun σ _ => by
        dsimp [EnvState.stepTo, bindValSymsOptEnv] at hsym_r ⊢
        rw [HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ absId), hsym_r,
            HLLCEnv.lookup?_set_ne (symVar_ne_backVar σ absId)]
        exact lookup?_bindValSymsEnv_symVar_congr v_fresh hv_v hsym_l σ)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo, bindValSymsOptEnv] at hf₀ hf₁ hback_r; rw [hback_r] at hf₁
        by_cases hb : backVar B.absId = backVar absId <;>
          simp only [HLLCEnv.lookup?_set, hb, ↓reduceIte,
                     HLLCEnv.lookup?_bindValSymsEnv_backVar, hback_l] at hf₀ hf₁ <;>
          (rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _)))
  | @absClearValue S_l A v pre suf hA hplain hvals huniq =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := S_l.Ω.updateAbsVals A.absId (pre ++ suf)) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have hnoLoan_l := activateReserved_freshLoan_of_updateAbsVals hA huniq (hc2.trans hc1) hnoLoan
      (fun z hz hzc => by
        rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with (hp | rfl) | hs
        · exact ⟨z, List.mem_append_left _ hp, hzc⟩
        · rw [Val.containsLoan_false_of_hasNoLoansOrBorrows hplain ℓ] at hzc; cases hzc
        · exact ⟨z, List.mem_append_right _ hs, hzc⟩)
    refine ActivateReservedOut.of_universal hS_l (ReorgEnv.activateReserved_comm_abs_only
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan_l hupd₁ hupd₂ hsize hty rfl
      fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r => ?_)
    have hstep_c := StateRelEnv.absClearValue (S_l := S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l) hA hplain hvals huniq
    exact hstep_c.trans (StateRelEnv.of_wf_sym_abs rfl (hstep_c.preserves_wf hwf_l) hwf_r
      (fun σ _ => (hsym_l σ).trans (hsym_r σ).symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁ hback_r
        rw [hback_l] at hf₀; rw [hback_r] at hf₁; rw [hf₁] at hf₀
        injection hf₀ with e; subst e; exact .refl _))
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have hnoLoan_l := activateReserved_freshLoan_of_updateAbsVals hA huniq (hc2.trans hc1) hnoLoan
      (fun z hz hzc => by
        rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with (hp | rfl) | hs
        · exact ⟨z, by simp [hp], hzc⟩
        · simp only [Val.containsLoan, Bool.or_eq_true] at hzc
          rcases hzc with h0 | h1
          · exact ⟨v₀, by simp, h0⟩
          · exact ⟨v₁, by simp, h1⟩
        · exact ⟨z, by simp [hs], hzc⟩)
    refine ActivateReservedOut.of_universal hS_l (ReorgEnv.activateReserved_comm_abs_only
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan_l hupd₁ hupd₂ hsize hty rfl
      fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r => ?_)
    have hstep_c := StateRelEnv.absDeconstructPair (S_l := S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l) hA hvals hplain₀ hplain₁ huniq
    exact hstep_c.trans (StateRelEnv.of_wf_sym_abs rfl (hstep_c.preserves_wf hwf_l) hwf_r
      (fun σ _ => (hsym_l σ).trans (hsym_r σ).symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁ hback_r
        rw [hback_l] at hf₀; rw [hback_r] at hf₁; rw [hf₁] at hf₀
        injection hf₀ with e; subst e; exact .refl _))
  | @absDeconstructSum S_l A w v τ_s pre suf hA hw hvals hplain huniq =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)) rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have hnoLoan_l := activateReserved_freshLoan_of_updateAbsVals hA huniq (hc2.trans hc1) hnoLoan
      (fun z hz hzc => by
        rw [hvals] at hz; simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with (hp | rfl) | hs
        · exact ⟨z, by simp [hp], hzc⟩
        · rcases hw with rfl | rfl <;> exact ⟨v, by simp, hzc⟩
        · exact ⟨z, by simp [hs], hzc⟩)
    refine ActivateReservedOut.of_universal hS_l (ReorgEnv.activateReserved_comm_abs_only
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan_l hupd₁ hupd₂ hsize hty rfl
      fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r => ?_)
    have hstep_c := StateRelEnv.absDeconstructSum (S_l := S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l) hA hw hvals hplain huniq
    exact hstep_c.trans (StateRelEnv.of_wf_sym_abs rfl (hstep_c.preserves_wf hwf_l) hwf_r
      (fun σ _ => (hsym_l σ).trans (hsym_r σ).symm)
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.stepTo] at hf₀ hf₁ hback_r
        rw [hback_l] at hf₀; rw [hback_r] at hf₁; rw [hf₁] at hf₀
        injection hf₀ with e; subst e; exact .refl _))
  | @anonValue S_l u v_anon hv?_anon hfreshAnon hclear _ =>
    let Ω_l := S_l.Ω
    dsimp only [EnvState.stepTo] at hstep
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
    have hne_loan := State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hloan (by simp [Val.containsLoan])
    have hne_bor := State.root_ne_unnamed_of_lookup_containsLoan hclear ℓ hbor (by simp [Val.containsLoan])
    have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ v_r) := by
      rwa [State.lookup_set_ne_root Ω_l v_anon hne_loan] at hloan
    have hbor_l : Ω_l.lookup h_bor = some (.borrowRes ℓ τ_b) := by
      rwa [State.lookup_set_ne_root Ω_l v_anon hne_bor] at hbor
    rw [State.update_set_ne_root Ω_l v_anon (.bot (.refMut 0 τ_b)) hne_bor, Option.map_eq_some_iff] at hclear₁
    obtain ⟨Ω₁_l, hclear₁_l, rfl⟩ := hclear₁
    rw [State.update_set_ne_root Ω₁_l v_anon v_r hne_loan, Option.map_eq_some_iff] at hclear₂
    obtain ⟨Ω₂_l, hclear₂_l, rfl⟩ := hclear₂
    have hfresh₂_l : Ω₂_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hclear₂_l hne_loan, State.update_apply_ne_root hclear₁_l hne_bor]; exact hfreshAnon
    have hnoLoan_l : Ω₂_l.FreshLoan ℓ := by
      rintro (⟨id', w, hg, hc⟩ | hA)
      · by_cases hid : id' = .unnamed u
        · subst hid; rw [hfresh₂_l] at hg; cases hg
        · exact hnoLoan (Or.inl ⟨id', w, by rw [State.set_ne Ω₂_l _ hid, hg], hc⟩)
      · exact hnoLoan (Or.inr hA)
    rw [State.update_set_ne_root Ω_l v_anon (.borrowMut ℓ v_r) hne_bor, Option.map_eq_some_iff] at hupd₁
    obtain ⟨Ω₃_l, hupd₁_l, rfl⟩ := hupd₁
    rw [State.update_set_ne_root Ω₃_l v_anon (.loanMut ℓ τ) hne_loan, Option.map_eq_some_iff] at hupd₂
    obtain ⟨Ω'_l, hupd₂_l, rfl⟩ := hupd₂
    have hfresh'_l : Ω'_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor]; exact hfreshAnon
    refine ActivateReservedOut.of_preserves_sym_back hS_l
      ⟨Ω₁_l, Ω₂_l, Ω₃_l, h_loan, h_bor, ℓ, τ, τ_b, v_r,
        hloan_l, hbor_l, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
        hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂_l, hsize,
        eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm _)
      (fun a => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u a).symm _)
      fun ρ'_l _ _ _ => ?_
    obtain ⟨hv'?, heval'⟩ := EvalValDefault.exists_of_isAnonClearable Ω'_l ρ'_l hclear
    exact ⟨ρ'_l.setOpt (anonVar u) hv'?,
      StateRelEnv.anonValue (S_l := S_l.stepTo Ω'_l ρ'_l) hfresh'_l hclear heval',
      fun σ _ => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm _,
      fun B _ => HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm _⟩
  | @absPerm S_l A vals' hA hperm huniq =>
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
    obtain ⟨_, hc1⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := S_l.Ω.updateAbsVals A.absId vals') rfl hborNotAbs hclear₁
    obtain ⟨_, hc2⟩ := State.update_of_env_eq_not_insideAbs (Ω₂ := Ω₁_r) rfl hloanNotAbs hclear₂
    have hnoLoan_l := activateReserved_freshLoan_of_updateAbsVals hA huniq (hc2.trans hc1) hnoLoan
      (fun z hz hzc => ⟨z, hperm.subset hz, hzc⟩)
    refine ActivateReservedOut.of_universal hS_l (ReorgEnv.activateReserved_comm_abs_only
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan_l hupd₁ hupd₂ hsize hty rfl
      fun ρ'_l ρ'_r hwf_l hwf_r hsym_l hback_l hsym_r hback_r => ?_)
    have hstep_p := StateRelEnv.absPerm (S_l := S_l.stepTo { Ω'_r with abs := S_l.Ω.abs } ρ'_l) hA hperm huniq
    refine hstep_p.trans (StateRelEnv.of_wf_sym_abs rfl (hstep_p.preserves_wf hwf_l) hwf_r
      (fun σ _ => by
        dsimp [EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC] at hsym_r ⊢
        simp [symVar_ne_backVar σ A.absId, hsym_l, hsym_r])
      (fun B _ f₀ f₁ hf₀ hf₁ => by
        dsimp [EnvState.permAbsVals, EnvState.stepTo] at hf₀ hf₁ hback_r
        rw [applyAbsPermHLLC_lookup?_eq A vals' (ρ₁ := ρ'_l) (ρ₂ := S_l.ρ) hwf_l.no_tmp hS_l.no_tmp (hback_l A.absId) B.absId] at hf₀
        rw [hback_r] at hf₁
        by_cases hb : B.absId = A.absId
        · simp only [hb, ↓reduceIte] at hf₀; rw [hb] at hf₁; rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _
        · simp only [hb, ↓reduceIte, hback_l] at hf₀
          unfold applyAbsPermHLLC at hf₁; simp only [HLLCEnv.lookup?_set, mt backVar_inj.mp hb, ↓reduceIte] at hf₁
          rw [hf₁] at hf₀; injection hf₀ with e; subst e; exact .refl _))
  | substLoan hfresh hvalid =>
    obtain ⟨Ω'_l, hs_l, hΩ'_eq, hfresh', hvalid'⟩ := activateReserved_comm_substLoan hfresh hvalid hstep
    exact ActivateReservedOut.of_same_env hS_l hs_l fun ρ'_l _ => by
      rw [hΩ'_eq]; exact StateRelEnv.substLoan (S_l := _ ) hfresh' hvalid'
  | @botCongr S_l Ω_r h_c τ₁ τ₂ hlook_c hupd_c hty_c huniq_c =>
    dsimp only [EnvState.stepTo] at hstep
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
    have hne_bor : h_c ≠ h_bor := fun heq => by
      subst heq; have h := State.lookup_of_update hupd_c; rw [hbor] at h; cases h
    obtain ⟨Ω'_l, hstep_l, h'_c, hlook'_c, hupd'_c, huniq'_c⟩ :=
      activateReserved_comm_atomicCongr hlook_c hupd_c huniq_c Val.isAtomic_bot (by rintro _ ⟨⟩)
        rfl (sizeof_eq_of_eqUpToRegions hty_c).symm hty_c.symm rfl
        hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
        hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty hne_bor
    exact ActivateReservedOut.of_same_env hS_l hstep_l fun _ _ =>
      StateRelEnv.botCongr hlook'_c hupd'_c hty_c huniq'_c
  | @borrowCongr S_l Ω_r h_c ℓ_c τ₁ τ₂ v₁_c v₂_c hv_c hlook_c hupd_c hty_c huniq_c =>
    let Ω_l := S_l.Ω
    dsimp only [EnvState.stepTo] at hstep
    obtain ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_bor, ℓ, τ, τ_b, v_r,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩ := hstep
    rcases hv_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hne_bor : h_c ≠ h_bor := fun heq => by
        subst heq; have h := State.lookup_of_update hupd_c; rw [hbor] at h; cases h
      obtain ⟨Ω'_l, hstep_l, h'_c, hlook'_c, hupd'_c, huniq'_c⟩ :=
        activateReserved_comm_atomicCongr hlook_c hupd_c huniq_c (Val.isAtomic_borrowShr ℓ_c) (by rintro _ ⟨⟩)
          rfl rfl (.ref 0 0 hty_c.symm) rfl
          hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
          hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty hne_bor
      exact ActivateReservedOut.of_same_env hS_l hstep_l fun _ _ =>
        StateRelEnv.borrowCongr (Or.inl ⟨rfl, rfl⟩) hlook'_c hupd'_c hty_c huniq'_c
    · by_cases heq_bor : h_c = h_bor
      · subst heq_bor
        have heq_b : Val.borrowRes ℓ_c τ₂ = .borrowRes ℓ τ_b :=
          Option.some.inj ((State.lookup_of_update hupd_c).symm.trans hbor)
        injection heq_b with hℓ_eq hτ_eq; subst hℓ_eq; subst hτ_eq
        have hdisj_bl := activateReserved_disj_bor_loan hloan hbor hvalid
        have hloan_l : Ω_l.lookup h_loan = some (.loanShr ℓ_c v_r) := by
          rwa [State.lookup_of_update_disjoint hdisj_bl hupd_c] at hloan
        obtain ⟨Ω₁_l, hclear₁_l, hlook_1l_bor⟩ := State.update_lookup_self hlook_c (.bot (.refMut 0 τ₁))
        have hloan_1l : Ω₁_l.lookup h_loan = some (.loanShr ℓ_c v_r) := by
          rw [State.lookup_of_update_disjoint hdisj_bl hclear₁_l, hloan_l]
        obtain ⟨Ω₂_l, hclear₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
        have hc₁ : Ω₁_l.update h_c (.bot (.refMut 0 τ₂)) = some Ω₁_r := by
          rw [State.update_idem hclear₁_l, ← State.update_idem hupd_c, hclear₁]
        obtain ⟨Ω₂_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_bl hc₁ hclear₂_l
        rw [hclear₂] at hd₁; injection hd₁ with e2; subst e2
        have hlook_2_c : Ω₂_l.lookup h_c = some (.bot (.refMut 0 τ₁)) := by
          rw [State.lookup_of_update_disjoint hdisj_bl.symm hclear₂_l, hlook_1l_bor]
        have hnoLoan_l : Ω₂_l.FreshLoan ℓ_c :=
          State.FreshLoan.of_lookup_false_update hlook_2_c hd₂ rfl
            (fun _ hc => by rw [Hole.absId?_eq_none_of_not_insideAbs hborNotAbs] at hc; cases hc) hnoLoan
        have hupd₁_l : Ω_l.update h_c (.borrowMut ℓ_c v_r) = some Ω₃_r := by
          rwa [State.update_idem hupd_c] at hupd₁
        exact ActivateReservedOut.of_same_env hS_l
          ⟨Ω₁_l, Ω₂_l, Ω₃_r, h_loan, h_c, ℓ_c, τ, τ₁, v_r,
            hloan_l, hlook_c, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
            hclear₁_l, hclear₂_l, hnoLoan_l, hupd₁_l, hupd₂, hsize,
            eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)⟩
          fun _ _ => .refl _
      · obtain ⟨Ω'_l, hstep_l, h'_c, hlook'_c, hupd'_c, huniq'_c⟩ :=
          activateReserved_comm_atomicCongr hlook_c hupd_c huniq_c (Val.isAtomic_borrowRes ℓ_c) (by rintro _ ⟨⟩)
            rfl rfl (.refMut 0 0 hty_c.symm) rfl
            hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
            hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty heq_bor
        exact ActivateReservedOut.of_same_env hS_l hstep_l fun _ _ =>
          StateRelEnv.borrowCongr (Or.inr ⟨rfl, rfl⟩) hlook'_c hupd'_c hty_c huniq'_c

/-- Preservation of `StateRelEnv` across `ReorgEnv.activateReserved`. -/
theorem ReorgEnv.activateReserved_r2l
    {S_l S_r : EnvState} {Ω₁_r Ω₂_r Ω₃_r Ω'_r : State} {h_loan h_borrow : Hole}
    {ℓ : Loan} {τ τ_b : Ty} {v : Val} {ρ'_r : HLLCEnv}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hloan : S_r.lookup h_loan = some (.loanShr ℓ v))
    (hbor : S_r.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : S_r.Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁_r)
    (hclear₂ : Ω₁_r.update h_loan v = some Ω₂_r)
    (hnoLoan : Ω₂_r.FreshLoan ℓ)
    (hupd₁ : S_r.Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃_r)
    (hupd₂ : Ω₃_r.update h_loan (.loanMut ℓ τ) = some Ω'_r)
    (href : RefreshHoleRootEnv Ω'_r h_borrow S_r.ρ ρ'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy S_r.Ω v) τ) :
    ∃ S'_l, ReorgEnv .llbcPlus S_l S'_l ∧ StateRelEnv S'_l (S_r.stepTo Ω'_r ρ'_r) := by
  have hS_r : S_r.WF := hrel.preserves_wf hS_l
  have hreorg_r : ReorgEnv .llbcPlus S_r (S_r.stepTo Ω'_r ρ'_r) :=
    .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty
  obtain ⟨Ω'_l, ρ'_l, _, hreorg_l, _, _, hrel_fn⟩ := activateReserved_step hrel hS_l
    ⟨Ω₁_r, Ω₂_r, Ω₃_r, h_loan, h_borrow, ℓ, τ, τ_b, v,
      hloan, hbor, hloanNotAbs, hborNotAbs, hvalid, hnotInShr,
      hclear₁, hclear₂, hnoLoan, hupd₁, hupd₂, hsize, hty⟩
  exact ⟨S_l.stepTo Ω'_l ρ'_l, hreorg_l,
    hrel_fn ρ'_r (ReorgEnv.preserves_wf hS_r hreorg_r) href.lookup?_symVar href.lookup?_backVar⟩

end LeanDev.LLBCSharp
