import LeanDev.LLBCSharp.ReorgPreservation

namespace LeanDev.LLBCSharp

theorem IsEndMutBorrowStep.toReorg {ℓ : Loan} {Ω Ω' : State}
    (h : IsEndMutBorrowStep ℓ Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  obtain ⟨h_loan, h_borrow, τ, v, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩ := h
  exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq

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
    (hupd₁ : (Ω_l.set (.unnamed u) v_anon).update h_borrow .bot = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq : h_loan.UniqueAbsIn (Ω_l.set (.unnamed u) v_anon)) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
  rw [State.update_set_ne_root Ω_l v_anon .bot hne_bor] at hupd₁
  cases hupd₁_l : Ω_l.update h_borrow .bot with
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
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_l⟩,
        StateRel.anonValue hfresh'_l hclear⟩

theorem endMutBorrow_comm_abs_only {Ω_l Ω_r Ω₁_r Ω'_r : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow .bot = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (henv : Ω_r.env = Ω_l.env)
    (hstep : ∀ Ω'_r : State, StateRel { Ω'_r with abs := Ω_l.abs } { Ω'_r with abs := Ω_r.abs }) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)⟩,
    hrel_step⟩

theorem endMutBorrow_comm_moveValue
    {h_mv : Hole} {u : Unnamed} {τ_mv : Ty} {Ω_l Ω_r Ω'_r : State}
    (hm : MoveValueRel h_mv u τ_mv Ω_l Ω_r)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRel⟩
  · have hdisj_loan_bor : h_loan.Disjoint h_borrow := by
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
    obtain ⟨_, hloan_l, _, _⟩ := hm.step_pullback hloan htmp hbot_loan (by simpa [Val.sizeof] using hsize) (Or.inr rfl)
    obtain ⟨Ω₁_l, hbor_l, hupd₁_l, hm₁⟩ := hm.step_pullback hbor hupd₁ hbot_bor rfl (Or.inl rfl)
    have hloan_1r : Ω₁_r.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁, hloan]
    obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ := hm₁.step_pullback hloan_1r hupd₂ hbot_loan hsize (Or.inr rfl)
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
        hupd₁_l, hupd₂_l, hsize, hplain_abs_l, huniq_l⟩,
      hm'.toStateRel⟩

theorem endMutBorrow_exists_loanShr_after
    {Ω Ω₁ Ω' : State} {h_l h_loan h_bor : Hole} {v_l v : Val} {ℓ₀ ℓ : Loan} {τ : Ty}
    (hlook_l : Ω.lookup h_l = some (.loanShr ℓ₀ v_l))
    (hbor : Ω.lookup h_bor = some (.borrowMut ℓ v))
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω.update h_bor .bot = some Ω₁)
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

theorem Hole.root_absId?_ne_of_lookup_removeAbs {Ω : State} {h : Hole} {w : Val} {absId : AbsId}
    (hl : (Ω.removeAbs absId).lookup h = some w) :
    h.root.absId? ≠ some absId := by
  intro heq
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  cases hr : h.root with
  | id i => rw [hr] at heq; simp [HoleRoot.absId?] at heq
  | abs a idx =>
    rw [hr] at heq h_eq
    simp only [HoleRoot.absId?, Option.some.injEq] at heq
    subst heq
    rw [h_eq, Hole.ofRoot] at hl
    cases hlook₀ : (Ω.removeAbs a).lookup (.abs a idx) with
    | none => rw [State.lookup_append_none hlook₀] at hl; cases hl
    | some w₀ =>
      simp only [State.lookup, State.findAbs?_removeAbs_self] at hlook₀
      cases hlook₀

theorem endMutBorrow_comm_clearAbs {Ω_l Ω'_r : State} {A : RegionAbs}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hempty : A.vals = [])
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneEndMutBorrow (Ω_l.removeAbs A.absId) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.clearAbs hA hempty huniq⟩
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
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l .bot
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
        hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_loan_l⟩,
      by rw [hΩ'_eq]; exact StateRel.clearAbs hA' hempty huniq'⟩

theorem endMutBorrow_comm_freshSharedBorrow
    {Ω_l Ω'_r : State} {h₀ : Hole} {ℓ₀ : Loan} {v₀ : Val} {u : Unnamed}
    (hlook₀ : Ω_l.lookup h₀ = some (.loanShr ℓ₀ v₀))
    (hfreshAnon : Ω_l (.unnamed u) = Option.none)
    (hstep : IsZeroOrOneEndMutBorrow (Ω_l.set (.unnamed u) (.borrowShr ℓ₀)) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.freshSharedBorrow hlook₀ hfreshAnon⟩
  · have hlook_u : (Ω_l.set (.unnamed u) (.borrowShr ℓ₀)).lookup (.id (.unnamed u)) =
        some (.borrowShr ℓ₀) := State.set_self _ _ _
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
      (Hole.uniqueAbsIn_set h_loan Ω_l (.unnamed u) (.borrowShr ℓ₀)).mp huniq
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
    rw [State.update_set_ne_root Ω_l _ .bot hne_bor, Option.map_eq_some_iff] at hupd₁
    obtain ⟨Ω₁_l, hupd₁_l, rfl⟩ := hupd₁
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    rw [State.update_set_ne_root Ω₁_l _ v hne_loan, Option.map_eq_some_iff] at hupd₂
    obtain ⟨Ω'_l, hupd₂_l, rfl⟩ := hupd₂
    have hfresh' : Ω'_l (.unnamed u) = Option.none := by
      rw [State.update_apply_ne_root hupd₂_l hne_loan, State.update_apply_ne_root hupd₁_l hne_bor, hfreshAnon]
    obtain ⟨v'₀, hlook'₀⟩ := endMutBorrow_exists_loanShr_after
      hlook₀ hbor_l hvalid hupd₁_l hloan_1l hupd₂_l
    exact ⟨Ω'_l,
      Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v,
        hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_l⟩,
      StateRel.freshSharedBorrow hlook'₀ hfresh'⟩

theorem Val.countLoanShr_of_canEndMutBor {v : Val} (hv : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanShr ℓ = 0 := by
  induction v with
  | lit _ | bot _ | borrowShr _ | sym _ _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowRes _ | ignored _ => cases hv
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
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.substLoan hfresh_new hvalid_old⟩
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
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_raw .bot
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ_l τ_l) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l_raw]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_b
    have h1 := State.update_substLoan Ω_l h_borrow .bot ℓ_new ℓ_old
    simp only [Val.substLoan, hupd₁, hupd₁_l, Option.map_some, Option.some.injEq] at h1
    subst h1
    have h2 := State.update_substLoan Ω₁_l h_loan v_b ℓ_new ℓ_old
    simp only [hupd₂, hupd₂_l, Option.map_some, Option.some.injEq] at h2
    subst h2
    have hstep_l : IsZeroOrOneEndMutBorrow Ω_l Ω'_l :=
      Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ_l, τ_l, v_b,
        hloan_l_raw, hbor_l_raw, hnotInBor, hnotInAbs, hvalid_l,
        hupd₁_l, hupd₂_l, hsize_l, hplain_l, huniq_l⟩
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
          exact ⟨Ω'_l, hstep_l, StateRel.substLoan hfresh_new' hvalid'⟩
        · have hf_old : Ω'_l.FreshLoan ℓ_l :=
            State.freshLoan_of_not_parts hlm' hn_bm' hn_ls' hn_bs'
          rw [State.substLoan_eq_self_of_freshLoan hf_old]
          exact ⟨Ω'_l, hstep_l, StateRel.refl Ω'_l⟩
      · exact False.elim (hn_lm hlm_l)
    · have hneq_sym : (ℓ_old == ℓ_l) = Bool.false := beq_false_of_ne (Ne.symm hEqOld)
      have hu_dst : (Val.loanMut ℓ_l τ_l).containsLoan ℓ_old = Bool.false := by
        simp [Val.containsLoan, Ne.symm hEqOld]
      have hw_src : (Val.bot).containsLoan ℓ_old = Bool.false := rfl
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
      exact ⟨Ω'_l, hstep_l, StateRel.substLoan hfresh_new' hvalid_old'⟩

theorem FreshMutLoanRel.lookup_pullback
    {h_m h : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r : State} {u_val : Val}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
    (hlook : Ω_r.lookup h = some u_val)
    (hne_u : h ≠ .id (.unnamed u))
    (hlm_guard : ∀ vh, u_val.lookup vh = some (.loanMut ℓ_m τ_m) →
      vh ≠ .here ∧ ∃ vh', vh = Hole.ValHole.prepend .loanShr vh') :
    Ω_l.lookup (h.unwrapIdBorrowMut (.unnamed u) h_m) = some u_val := by
  obtain ⟨hnotShr, _, _, v_m, Ω₁, hlook_m, hupd_m, _, _, rfl⟩ := hm
  by_cases hroot : h.root = .id (.unnamed u)
  · obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
    rw [hroot, Hole.ofRoot] at h_eq
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · exact False.elim (hne_u h_eq)
    · have hlook_u : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).lookup (.id (.unnamed u)) =
          some (.borrowMut ℓ_m v_m) := State.set_self Ω₁ (.unnamed u) _
      have hl := hlook
      rw [h_eq, State.lookup_append hlook_u, Val.lookup_prepend] at hl
      cases δ <;> simp [Val.lookup] at hl
      rw [Hole.append_prepend] at h_eq
      subst h_eq
      rw [Hole.unwrapIdBorrowMut_step_append]
      rw [State.lookup_append hlook_m vh']
      exact hl
  · rw [Hole.unwrapIdBorrowMut_eq_self hroot]
    have hlook₁ : Ω₁.lookup h = some u_val := by
      rwa [State.lookup_set_ne_root Ω₁ _ hroot] at hlook
    have hlook_lm : Ω₁.lookup h_m = some (.loanMut ℓ_m τ_m) := State.lookup_of_update hupd_m
    have hdisj : h_m.Disjoint h := by
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_lm (Val.isAtomic_loanMut ℓ_m) hlook₁ with
        ⟨vh, heq⟩ | hdisj
      · exfalso
        rw [heq, State.lookup_append hlook₁ vh] at hlook_lm
        obtain ⟨_, vh', rfl⟩ := hlm_guard vh hlook_lm
        rw [Hole.append_prepend] at heq
        have hin : h_m.insideSharedValue = Bool.true := by
          rw [heq]; exact Hole.insideSharedValue_step_loanShr_append h vh'
        rw [hnotShr] at hin; cases hin
      · exact hdisj
    rwa [State.lookup_of_update_disjoint hdisj hupd_m] at hlook₁

theorem endMutBorrow_comm_freshMutLoan
    {h_m : Hole} {ℓ_m : Loan} {τ_m : Ty} {u : Unnamed} {Ω_l Ω_r Ω'_r : State}
    (hm : FreshMutLoanRel h_m ℓ_m τ_m u Ω_l Ω_r)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩
  · exact ⟨Ω_l, Or.inl rfl, hm.toStateRel⟩
  · have hnotShr := hm.1
    have hnotAbs := hm.2.1
    have hfreshL := hm.2.2.1
    obtain ⟨v_m, Ω₁, hlook_m, hupd_m, hfreshU, hsize_m, hΩ_r_eq⟩ := hm.2.2.2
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
      have hupd₁' : (Ω₁.set (.unnamed u) (.borrowMut ℓ_m v_m)).update (.id (.unnamed u)) .bot =
          some (Ω₁.set (.unnamed u) .bot) := by simp [State.update, State.set_set_self]
      rw [hΩ_r_eq, hupd₁'] at hupd₁; injection hupd₁ with h1; subst h1
      rw [hloan_eq_m] at hroot_loan hupd₂
      rw [State.update_set_ne_root Ω₁ .bot v_m hroot_loan] at hupd₂
      have hupd_m_self : Ω₁.update h_m v_m = some Ω_l := by
        rw [State.update_idem hupd_m]
        exact State.update_self_of_lookup_uniqueAbsIn (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs) hlook_m
      rw [hupd_m_self] at hupd₂
      injection hupd₂ with h2; subst h2
      have hfreshU_l : Ω_l (.unnamed u) = Option.none := by
        rw [← State.update_apply_ne_root hupd_m hroot_loan]; exact hfreshU
      exact ⟨Ω_l, Or.inl rfl, StateRel.anonValue hfreshU_l rfl⟩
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
      obtain ⟨Ω₁_l, hbor_l, hupd₁_l, hm₁⟩ := hm.step_pullback hbor hupd₁ hne_bor_u hlm_bor rfl rfl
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
      obtain ⟨Ω'_l, _, hupd₂_l, hm'⟩ := hm₁.step_pullback hloan_1r hupd₂ hne_loan_u hlm_loan hsize_w hvr_no_m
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
          hupd₁_l, hupd₂_l, hsize, hplain_abs_l, huniq_l⟩,
        hm'.toStateRel⟩

theorem borrowMut_eq_of_lookup_update_freshLoan
    {Ω_l Ω₁ : State} {h_m h_b : Hole} {ℓ₀ ℓ₁ : Loan} {v_m v_r : Val}
    (hlook_m : Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd_m : Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hlook_b : Ω₁.lookup h_b = some (.borrowMut ℓ₁ v_r))
    (hnotInBor : h_b.insideBorrowedValue = Bool.false) :
    h_b = h_m ∧ v_r = v_m := by
  have hlook₁_m : Ω₁.lookup h_m = some (.borrowMut ℓ₁ v_m) := State.lookup_of_update hupd_m
  have hunary : ∀ δ, δ ≠ ValStep.borrowMut → (Val.borrowMut ℓ₁ v_m : Val).lookup (ValHole.step .here δ) = none := by
    rintro (_ | _ | _ | _ | _ | _) h <;> first | contradiction | rfl
  rcases Hole.trichotomy_of_lookup_unary hlook₁_m hunary hlook_b with ⟨vh, heq_m⟩ | ⟨vh, heq_b⟩ | hdisj
  · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Hole.append_here] at heq_m
      subst heq_m
      have heq_val : some (Val.borrowMut ℓ₁ v_r) = some (Val.borrowMut ℓ₁ v_m) := hlook_b.symm.trans hlook₁_m
      injection heq_val with heq_val'
      injection heq_val' with _ heq_v
      exact ⟨rfl, heq_v⟩
    · cases hlook_bl_opt : Ω_l.lookup h_b with
      | none =>
        rw [heq_m, State.lookup_append_none hlook_bl_opt] at hlook_m
        cases hlook_m
      | some w_l =>
        have hupd_app : Ω_l.update (h_b.append (Hole.ValHole.prepend δ vh')) (.borrowMut ℓ₁ v_m) = some Ω₁ := by
          rwa [← heq_m]
        obtain ⟨w_1, hw_upd, hupd_b_1⟩ := State.update_append_inv hlook_bl_opt (Hole.ValHole.prepend δ vh') hupd_app
        have hw_1_eq : w_1 = .borrowMut ℓ₁ v_r :=
          Option.some.inj ((State.lookup_of_update hupd_b_1).symm.trans hlook_b)
        subst hw_1_eq
        rw [Val.update_prepend] at hw_upd
        cases δ <;> cases w_l <;> simp at hw_upd
        rename_i ℓ' v_l
        obtain ⟨_, rfl⟩ := hw_upd
        have hc := hfreshLoan.containsLoan_false_of_lookup hlook_bl_opt
        simp [Val.containsLoan] at hc
  · have hins := Hole.insideBorrowedValue_step_borrowMut_append h_m vh
    rw [← heq_b, hnotInBor] at hins
    cases hins
  · have hlook_bl : Ω_l.lookup h_b = some (.borrowMut ℓ₁ v_r) := by
      rw [← State.lookup_of_update_disjoint hdisj hupd_m, hlook_b]
    have hc := hfreshLoan.containsLoan_false_of_lookup hlook_bl
    simp [Val.containsLoan] at hc

theorem endMutBorrow_comm_freshSharedLoan
    {Ω_l Ω_r Ω'_r : State} {h_s : Hole} {v_s : Val} {ℓ_s : Loan}
    (hlook : Ω_l.lookup h_s = some v_s)
    (hfreshLoan : Ω_l.FreshLoan ℓ_s)
    (hupd : Ω_l.update h_s (.loanShr ℓ_s v_s) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v_s ≠ .loanShr ℓ₀ w)
    (huniq : h_s.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq⟩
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
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l .bot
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
        obtain ⟨v'_s, hv_upd, hv_look⟩ := Val.update_lookup_self v_s vh' hloan_1r v_r
        have hlook_1s_l : Ω₁_l.lookup h_s = some v_s := by
          rw [State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook]
        have hlook_loan_l : Ω_l.lookup (h_s.append vh') = some (.loanMut ℓ τ) := by
          rw [State.lookup_append hlook, hloan_1r]
        obtain ⟨Ω'_l, hupd_s_v', _⟩ := State.update_lookup_self hlook_1s_l v'_s
        have hupd₂_l : Ω₁_l.update (h_s.append vh') v_r = some Ω'_l := by
          rw [State.update_append hlook_1s_l vh' hv_upd, hupd_s_v']
        have hlook'_s : Ω'_l.lookup h_s = some v'_s := State.lookup_of_update hupd_s_v'
        obtain ⟨Ω'_target, hd₂, _⟩ := State.update_lookup_self hlook'_s (.loanShr ℓ_s v'_s)
        have hw_upd : (Val.loanShr ℓ_s v_s).update (Hole.ValHole.prepend .loanShr vh') v_r =
            some (.loanShr ℓ_s v'_s) := by
          rw [Val.update_prepend]
          simp [hv_upd]
        have hupd_r_eq : Ω₁_r.update h_loan v_r = Ω₁_r.update h_s (.loanShr ℓ_s v'_s) := by
          rw [heq_loan]
          exact State.update_append hlook_1s_r (Hole.ValHole.prepend .loanShr vh') hw_upd
        rw [hupd_r_eq] at hupd₂
        have hupd_r_idem := State.update_idem hc₂ (.loanShr ℓ_s v'_s)
        have hupd'_l_idem := State.update_idem hupd_s_v' (.loanShr ℓ_s v'_s)
        have hΩ'_eq : Ω'_target = Ω'_r := by
          rw [hupd'_l_idem, ← hupd_r_idem, hupd₂] at hd₂
          cases hd₂
          rfl
        subst hΩ'_eq
        have hnotLoanShr' : ∀ ℓ₀ w, v'_s ≠ .loanShr ℓ₀ w := by
          intro ℓ₀ w hw
          rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ', vh'', rfl⟩
          · simp only [Val.update, Option.some.injEq] at hv_upd; rw [← hv_upd] at hw; subst hw
            cases hvalid
          · rw [Val.update_prepend] at hv_upd
            cases δ' <;> cases v_s <;> simp at hv_upd
            · obtain ⟨_, _, rfl⟩ := hv_upd; cases hw
            · obtain ⟨_, _, rfl⟩ := hv_upd; cases hw
            · obtain ⟨_, _, rfl⟩ := hv_upd; cases hw
            · obtain ⟨_, _, rfl⟩ := hv_upd; cases hw
            · obtain ⟨_, _, rfl⟩ := hv_upd; cases hw
            · exact hnotLoanShr _ _ rfl
        have hlook_step_bor : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by
          simp [State.lookup, hbor_l]
        have hvr_noLoan : v_r.containsLoan ℓ_s = Bool.false :=
          hfreshLoan.containsLoan_false_of_lookup hlook_step_bor
        have hfreshLoan_1 : Ω₁_l.FreshLoan ℓ_s := State.FreshLoan.of_update hfreshLoan hupd₁_l (by simp [Val.containsLoan])
        have hfreshLoan' : Ω'_l.FreshLoan ℓ_s := State.FreshLoan.of_update hfreshLoan_1 hupd₂_l hvr_noLoan
        have huniq'_s : h_s.UniqueAbsIn Ω'_l := (huniq.of_update hupd₁_l).of_update hupd₂_l
        have hplain_abs_l : (h_s.append vh').insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true := by
          intro habs
          have habs_eq : (h_s.append vh').insideAbs = h_loan.insideAbs := by
            rw [heq_loan, Hole.insideAbs_append, Hole.insideAbs_append]
          rw [habs_eq] at habs
          exact hplain_abs habs
        have huniq_l : (h_s.append vh').UniqueAbsIn Ω_l := by
          unfold Hole.UniqueAbsIn
          have habs_eq : (h_s.append vh').absId? = h_s.absId? := by
            simp only [Hole.absId?_eq_root_absId?, Hole.root_append]
          rw [habs_eq]
          exact huniq
        exact ⟨Ω'_l,
          Or.inr ⟨Ω₁_l, h_s.append vh', h_borrow, ℓ, τ, v_r,
            hlook_loan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs_l, huniq_l⟩,
          StateRel.freshSharedLoan hlook'_s hfreshLoan' hd₂ hnotLoanShr' huniq'_s⟩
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
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs_l, huniq_loan_l⟩,
        StateRel.freshSharedLoan hlook'_s hfreshLoan' hd₂ hnotLoanShr huniq'_s⟩

theorem endMutBorrow_comm_reborrowMutBorrow
    {Ω_l Ω₁ Ω'_r : State} {h_m : Hole} {ℓ₀ ℓ₁ : Loan} {v_m : Val} {τ_m : Ty} {u : Unnamed}
    (hlook : Ω_l.lookup h_m = some (.borrowMut ℓ₀ v_m))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_m (.borrowMut ℓ₁ v_m) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u) = Option.none)
    (hsize : v_m.sizeof = τ_m.sizeof)
    (huniq : h_m.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneEndMutBorrow (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ_m))) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let w_u : Val := .borrowMut ℓ₀ (.loanMut ℓ₁ τ_m)
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq⟩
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
    rw [State.update_set_ne_root Ω₁ w_u .bot hne_bor] at hupd₁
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
          have hupd_m_bot : Ω_l.update h_borrow .bot = some Ω₁_1 :=
            (State.update_idem hupd .bot).symm.trans hupd₁_1
          have hnotInBor_l : h_borrow.insideBorrowedValue = Bool.false := hnotInBor
          have hnotInAbs_l : h_borrow.insideAbs = Bool.false := hnotInAbs
          have hnoOuter : (Val.borrowMut ℓ₀ v_r).hasOuterLoan = Bool.false := rfl
          have hfresh_1 : Ω₁_1 (.unnamed u) = none := by
            rw [State.update_apply_ne_root hupd₁_1 (by intro hr; rw [hr] at hne_bor; cases hne_bor rfl)]
            exact hfreshAnon
          have hrel_move := StateRel.moveValue (τ := .int) hlook hnoOuter hnotInBor_l hnotInAbs_l hupd_m_bot hfresh_1 rfl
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
            have hplain_abs_l : h_loan.insideAbs = Bool.true → v_l.hasPlainTy τ = Bool.true := by
              intro habs
              have hplain_b := Val.isPlainVal_of_lookup (Val.isPlainVal_of_hasPlainTy (hplain_abs habs)) (Val.lookup_of_update hv_upd)
              simp [Val.isPlainVal] at hplain_b
            have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
              rwa [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd_bor_r] at hloan_1
            obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt .bot
            have hΩ₁_eq : Ω₁_1 = Ω₁_l := by
              have h1 : Ω₁.update h_borrow .bot = Ω_l.update h_borrow .bot := State.update_idem hupd_bor_r .bot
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
            exact ⟨Ω'_l,
              Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_l,
                hloan_l, hbor_l_opt, hnotInBor, hnotInAbs, hvalid_l, hupd₁_l, hupd₂_l, hsize_l, hplain_abs_l, huniq_loan_l⟩,
              StateRel.reborrowMutBorrow hlook_final_m hfresh'₁ hupd_final_m hfreshAnon' hsize huniq'_m⟩
      · have hins := Hole.insideBorrowedValue_step_borrowMut_append h_m vh
        rw [← heq_b, hnotInBor] at hins
        cases hins
      · have hm : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω_l Ω₁ := ⟨huniq, hfreshLoan, v_m, hlook, hupd, hsize⟩
        have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
          rwa [State.lookup_of_update_disjoint hdisj_m_bor hupd] at hbor_1
        obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l .bot
        obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_m_bor hupd hupd₁_l
        rw [hupd₁_1] at hc₁; injection hc₁ with e1; subst e1
        have hlook_m₁_l : Ω₁_l.lookup h_m = some (.borrowMut ℓ₀ v_m) := by
          rw [State.lookup_of_update_disjoint hdisj_m_bor.symm hupd₁_l, hlook]
        have hm₁ : BorrowMutTagRel h_m ℓ₀ ℓ₁ τ_m Ω₁_l Ω₁_1 :=
          ⟨huniq.of_update hupd₁_l, State.FreshLoan.of_update hfreshLoan hupd₁_l rfl,
           v_m, hlook_m₁_l, hc₂, hsize⟩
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
          hm₁.step_pullback hloan_1_1 hupd₂_1 hp_loan hsize_r hvr_no_1
        obtain ⟨huniq'_m, hfresh'₁, v'_m, hlook'_m, hupd'_m, hsize'_m⟩ := hm'
        have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [← State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_1l]
        exact ⟨Ω'_l,
          Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
            hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs, huniq_loan_l⟩,
          StateRel.reborrowMutBorrow hlook'_m hfresh'₁ hupd'_m hfreshAnon' hsize'_m huniq'_m⟩

theorem IsEndMutBorrowStep.toZeroOrOne {ℓ : Loan} {Ω Ω' : State}
    (h : IsEndMutBorrowStep ℓ Ω Ω') : IsZeroOrOneEndMutBorrow Ω Ω' := by
  obtain ⟨h_loan, h_borrow, τ, v, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩ := h
  exact Or.inr ⟨Ω₁, h_loan, h_borrow, ℓ, τ, v, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩

theorem Val.borrowMut_of_update_ne_borrowMut {w_l u w v_r : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : w_l.lookup vh = some u)
    (hupd : w_l.update vh w = some (.borrowMut ℓ v_r))
    (hne : w ≠ .borrowMut ℓ v_r) :
    ∃ v_l vh', w_l = .borrowMut ℓ v_l ∧ vh = Hole.ValHole.prepend .borrowMut vh' ∧
      v_l.lookup vh' = some u ∧ v_l.update vh' w = some v_r := by
  rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
  · simp only [Val.update, Option.some.injEq] at hupd
    exact False.elim (hne hupd)
  · cases w_l <;> rw [Val.update_prepend] at hupd <;> cases δ <;> simp at hupd
    rename_i ℓ' v_l
    rcases hupd with ⟨hv_upd, rfl⟩
    rw [Val.lookup_prepend] at hlook
    exact ⟨v_l, vh', rfl, rfl, by simpa [Val.lookup] using hlook, hv_upd⟩

theorem endMutBorrow_comm_borrowShrStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan}
    (hlook_b : Ω_l.lookup h_b = some (.borrowShr ℓ₀))
    (hupd_b : Ω_l.update h_b (.borrowShr ℓ₁) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hstep : IsEndMutBorrowStep ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsEndMutBorrowStep ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowShr ℓ₀) ∧
        Ω'_l.update h'_b (.borrowShr ℓ₁) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_loan, h_borrow, τ, v_r, Ω₁_r, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowShr ℓ₁) := State.lookup_of_update hupd_b
  have hatom_b : (Val.borrowShr ℓ₁).IsAtomic := Val.isAtomic_borrowShr ℓ₁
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
      have hw_look : w_l.lookup vh = some (.borrowShr ℓ₀) := by
        have hl := hlook_b
        rwa [State.lookup_append hbor_l_opt] at hl
      obtain ⟨v_l, vh', rfl, rfl, hv_look, hv_upd⟩ :=
        Val.borrowMut_of_update_ne_borrowMut hw_look hw_upd (by rintro ⟨⟩)
      have hvalid_l : v_l.canEndMutBor = Bool.true :=
        Val.canEndMutBor_of_lookup_update hv_look rfl hv_upd hvalid
      have hsize_l : v_l.sizeof = τ.sizeof := by
        have heq := Val.update_sizeof_eq hv_look hv_upd rfl
        omega
      have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
        have hdisj_bor_loan : h_borrow.Disjoint h_loan := hdisj_loan_bor.symm
        rwa [State.lookup_of_update_disjoint hdisj_bor_loan hupd_bor_r] at hloan
      obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l_opt .bot
      have hΩ₁_eq : Ω₁_r = Ω₁_l := by
        have h1 : Ω_r.update h_borrow .bot = Ω_l.update h_borrow .bot :=
          State.update_idem hupd_bor_r .bot
        rw [hupd₁, hupd₁_l] at h1
        injection h1
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
      obtain ⟨Ω'_l, hupd₂_l, hlook_loan'_l⟩ := State.update_lookup_self hloan_1l v_l
      have hlook_final_b : Ω'_l.lookup (h_loan.append vh') = some (.borrowShr ℓ₀) := by
        rw [State.lookup_append hlook_loan'_l]; exact hv_look
      have hupd_final_b : Ω'_l.update (h_loan.append vh') (.borrowShr ℓ₁) = some Ω'_r := by
        have h1 : Ω'_l.update (h_loan.append vh') (.borrowShr ℓ₁) = Ω'_l.update h_loan v_r :=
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
      exact ⟨Ω'_l,
        ⟨h_loan, h_borrow, τ, v_l, Ω₁_l, hloan_l, hbor_l_opt, hnotInBor, hnotInAbs, hvalid_l, hupd₁_l, hupd₂_l, hsize_l, hplain_abs_l, huniq_loan_l⟩,
        h_loan.append vh', hlook_final_b, hupd_final_b, huniq'_b⟩
  · have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [← State.lookup_of_update_disjoint hdisj_b_loan hupd_b, hloan]
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_b_bor hupd_b, hbor]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l .bot
    obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_b_bor hupd_b hupd₁_l
    rw [hupd₁] at hc₁; injection hc₁ with e1; subst e1
    have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
      rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
    obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_b_loan hc₂ hupd₂_l
    rw [hupd₂] at hd₁; injection hd₁ with e2; subst e2
    have hlook'_b : Ω'_l.lookup h_b = some (.borrowShr ℓ₀) := by
      rw [State.lookup_of_update_disjoint hdisj_b_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_b_bor.symm hupd₁_l, hlook_b]
    have huniq'_b : h_b.UniqueAbsIn Ω'_l := (huniq_b.of_update hupd₁_l).of_update hupd₂_l
    have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_b huniq_loan
    exact ⟨Ω'_l,
      ⟨h_loan, h_borrow, τ, v_r, Ω₁_l, hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_loan_l⟩,
      h_b, hlook'_b, hd₂, huniq'_b⟩

theorem endMutBorrow_comm_borrowResStep
    {Ω_l Ω_r Ω'_r : State} {h_b : Hole} {ℓ₀ ℓ₁ ℓ : Loan}
    (hlook_b : Ω_l.lookup h_b = some (.borrowRes ℓ₀))
    (hupd_b : Ω_l.update h_b (.borrowRes ℓ₁) = some Ω_r)
    (huniq_b : h_b.UniqueAbsIn Ω_l)
    (hstep : IsEndMutBorrowStep ℓ Ω_r Ω'_r) :
    ∃ Ω'_l, IsEndMutBorrowStep ℓ Ω_l Ω'_l ∧
      ∃ h'_b, Ω'_l.lookup h'_b = some (.borrowRes ℓ₀) ∧
        Ω'_l.update h'_b (.borrowRes ℓ₁) = some Ω'_r ∧ h'_b.UniqueAbsIn Ω'_l := by
  obtain ⟨h_loan, h_borrow, τ, v_r, Ω₁_r, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan⟩ := hstep
  have hlook_b_r : Ω_r.lookup h_b = some (.borrowRes ℓ₁) := State.lookup_of_update hupd_b
  have hatom_b : (Val.borrowRes ℓ₁).IsAtomic := Val.isAtomic_borrowRes ℓ₁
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
        have hv_look : v_r.lookup vh' = some (.borrowRes ℓ₁) := by simpa [Val.lookup] using hlook_b_r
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
  obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l .bot
  obtain ⟨Ω₁_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_b_bor hupd_b hupd₁_l
  rw [hupd₁] at hc₁; injection hc₁ with e1; subst e1
  have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
    rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_l]
  obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
  obtain ⟨Ω'_mid, hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_b_loan hc₂ hupd₂_l
  rw [hupd₂] at hd₁; injection hd₁ with e2; subst e2
  have hlook'_b : Ω'_l.lookup h_b = some (.borrowRes ℓ₀) := by
    rw [State.lookup_of_update_disjoint hdisj_b_loan.symm hupd₂_l,
        State.lookup_of_update_disjoint hdisj_b_bor.symm hupd₁_l, hlook_b]
  have huniq'_b : h_b.UniqueAbsIn Ω'_l := (huniq_b.of_update hupd₁_l).of_update hupd₂_l
  have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_b huniq_loan
  exact ⟨Ω'_l,
    ⟨h_loan, h_borrow, τ, v_r, Ω₁_l, hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize, hplain_abs, huniq_loan_l⟩,
    h_b, hlook'_b, hd₂, huniq'_b⟩

theorem endMutBorrow_comm_rewriteBorrowShr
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

theorem endMutBorrow_comm_rewriteBorrowShrRes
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

theorem Val.containsLoanMut_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsLoanMut]

theorem SharedReborrowVal.containsLoanMut_fresh {Ω : State} {v v_k v_f : Val}
    (hp : SharedReborrowVal Ω v v_k v_f) (ℓ : Loan) :
    v_f.containsLoanMut ℓ = Bool.false := by
  induction hp with
  | lit => rfl
  | borrowShr => rfl
  | sym hplain => simp [Val.containsLoanMut]
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih
  | pair _ _ _ iha ihb => simp [Val.containsLoanMut, iha, ihb]
  | loanShr_keep _ ih => exact ih
  | loanShr_fresh _ ih => simp [Val.containsLoanMut, ih]

theorem SharedReborrowVal.containsLoanMut_keep {Ω : State} {v v_k v_f : Val}
    (hp : SharedReborrowVal Ω v v_k v_f) (ℓ : Loan) :
    v_k.containsLoanMut ℓ = Bool.false := by
  induction hp with
  | lit => rfl
  | borrowShr => rfl
  | sym hplain => exact Val.containsLoanMut_of_isPlainVal hplain ℓ
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih
  | pair _ _ _ iha ihb => simp [Val.containsLoanMut, iha, ihb]
  | loanShr_keep _ ih => simp [Val.containsLoanMut, ih]
  | loanShr_fresh _ ih => exact ih

theorem RewriteBorrowShr.preserves_noLoanMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanMut ℓ) :
    ¬ Ω₂.containsLoanMut ℓ := by
  have hz := isZeroOf_countLoanMut_iff.mpr hno
  have hz' := rewriteBorrowShr_preserves_isZeroOf (valStepAdditive_countLoanMut ℓ) hrew hz
  exact isZeroOf_countLoanMut_iff.mp hz'

theorem RewriteBorrowShrRes.preserves_noLoanMut {ℓ₀ ℓ₁ ℓ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hno : ¬ Ω₁.containsLoanMut ℓ) :
    ¬ Ω₂.containsLoanMut ℓ := by
  have hz := isZeroOf_countLoanMut_iff.mpr hno
  have hz' := rewriteBorrowShrRes_preserves_isZeroOf (valStepAdditive_countLoanMut ℓ) hrew hz
  exact isZeroOf_countLoanMut_iff.mp hz'

theorem ne_of_lookup_loanMut_of_not_containsLoanMut {ℓ ℓ' : Loan} {Ω : State} {h : Hole} {τ : Ty}
    (hlook : Ω.lookup h = some (.loanMut ℓ τ)) (huniq : h.UniqueAbsIn Ω)
    (hno : ¬ Ω.containsLoanMut ℓ') : ℓ ≠ ℓ' := by
  rintro rfl
  exact IsZeroOf.not_of_lookup_pos (valStepAdditive_countLoanMut ℓ).toHoleAdditive
    hlook huniq (by simp [Val.countLoanMut]) (isZeroOf_countLoanMut_iff.mpr hno)

theorem Val.containsLoanShr_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.containsLoanShr ℓ = Bool.false := by
  induction v <;> simp_all [canEndMutBor, containsLoanShr]

theorem Val.containsLoanMut_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.containsLoanMut ℓ = Bool.false := by
  induction v <;> simp_all [canEndMutBor, containsLoanMut]

theorem Hole.insideSharedValue_of_append {h : Hole} {vh : ValHole} (h_in : h.insideSharedValue = Bool.true) :
    (h.append vh).insideSharedValue = Bool.true := by
  induction vh with
  | here => exact h_in
  | step vh' δ ih =>
    cases δ <;> simp [Hole.append, Hole.insideSharedValue, ih]

theorem endMutBorrow_preserves_freshSym {ℓ : Loan} {Ω Ω' : State}
    (hs : IsEndMutBorrowStep ℓ Ω Ω') {σ : SymId} (hf : Ω.FreshSym σ) : Ω'.FreshSym σ := by
  obtain ⟨h_loan, h_borrow, τ, v_r, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩ := hs
  have hlook_step_bor : Ω.lookup (.step h_borrow .borrowMut) = some v_r := by
    simp [State.lookup, hbor]
  have hvr_no : v_r.containsSym σ = Bool.false :=
    hf.containsSym_false_of_lookup hlook_step_bor
  have hf₁ := State.FreshSym.of_update hf hupd₁ (by simp [Val.containsSym])
  exact State.FreshSym.of_update hf₁ hupd₂ hvr_no

theorem endMutBorrow_preserves_freshLoan {ℓ ℓ' : Loan} {Ω Ω' : State}
    (hs : IsEndMutBorrowStep ℓ Ω Ω') (hf : Ω.FreshLoan ℓ') : Ω'.FreshLoan ℓ' := by
  obtain ⟨h_loan, h_borrow, τ, v_r, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩ := hs
  have hlook_step_bor : Ω.lookup (.step h_borrow .borrowMut) = some v_r := by
    simp [State.lookup, hbor]
  have hvr_no : v_r.containsLoan ℓ' = Bool.false :=
    hf.containsLoan_false_of_lookup hlook_step_bor
  have hf₁ := State.FreshLoan.of_update hf hupd₁ (by simp [Val.containsLoan])
  exact State.FreshLoan.of_update hf₁ hupd₂ hvr_no

theorem State.freshAbsId_of_update {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
    (hfresh : Ω.FreshAbsId absId) (hupd : Ω.update h w = some Ω') :
    Ω'.FreshAbsId absId := by
  induction h generalizing w Ω' with
  | id _ => simp [State.update] at hupd; subst hupd; exact hfresh
  | abs a idx =>
    simp only [State.update] at hupd
    split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    simp only [Option.some.injEq] at hupd; subst hupd
    rintro ⟨B', hB', hId⟩
    simp only [State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, rfl⟩ := hB'
    have hId' : B.absId = absId := by split at hId <;> exact hId
    exact hfresh ⟨B, hB, hId'⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;> exact ih hupd

theorem endMutBorrow_preserves_freshAbsId {ℓ : Loan} {Ω Ω' : State}
    (hs : IsEndMutBorrowStep ℓ Ω Ω') {absId : AbsId} (hf : Ω.FreshAbsId absId) : Ω'.FreshAbsId absId := by
  obtain ⟨h_loan, h_borrow, τ, v_r, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩ := hs
  exact State.freshAbsId_of_update (State.freshAbsId_of_update hf hupd₁) hupd₂

theorem Hole.Disjoint.step_right {h₁ h₂ : Hole} (δ : ValStep) (hd : h₁.Disjoint h₂) :
    h₁.Disjoint (Hole.step h₂ δ) := by
  refine ⟨?_, not_step_isPrefixOf_of_disjoint δ hd.symm⟩
  intro hp
  rcases hp with rfl | hp'
  · exact hd.2 (Or.inr (Hole.isPrefixOf_refl h₂))
  · exact hd.1 hp'

theorem Hole.Disjoint.step_left {h₁ h₂ : Hole} (δ : ValStep) (hd : h₁.Disjoint h₂) :
    (Hole.step h₁ δ).Disjoint h₂ :=
  (Hole.Disjoint.step_right δ hd.symm).symm

theorem Val.containsLoanShr_false_of_lookup_not_containsLoanShr {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsLoanShr ℓ) :
    v.containsLoanShr ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsLoanShr ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsLoanShr ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsLoanShr, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsLoanShr]

theorem State.not_containsLoanShr_of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsLoanShr ℓ)
    (hw : w.containsLoanShr ℓ = Bool.false) :
    ¬ Ω'.containsLoanShr ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; contradiction
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsLoanShr, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsLoanShr, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hpair hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanShr_false_of_lookup_not_containsLoanShr hloan hno
      simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanShr, hp.1, hw])

theorem Val.containsLoanMut_false_of_lookup_not_containsLoanMut {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsLoanMut ℓ) :
    v.containsLoanMut ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsLoanMut ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsLoanMut ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsLoanMut, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsLoanMut]

theorem State.not_containsLoanMut_of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsLoanMut ℓ)
    (hw : w.containsLoanMut ℓ = Bool.false) :
    ¬ Ω'.containsLoanMut ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; contradiction
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsLoanMut, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsLoanMut, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hpair hno
      simp only [Val.containsLoanMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsLoanMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hborrow
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hborrow hno
      simp only [Val.containsLoanMut] at hp
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsLoanMut_false_of_lookup_not_containsLoanMut hloan hno
      simp only [Val.containsLoanMut] at hp
      exact ih hupd hw

theorem Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hno : ¬ Ω.containsBorrowMut ℓ) :
    v.containsBorrowMut ℓ = Bool.false := by
  induction h generalizing v with
  | id i =>
    rcases Bool.eq_false_or_eq_true (v.containsBorrowMut ℓ) with ht | hf
    · exfalso; exact hno (Or.inl ⟨i, v, hlook, ht⟩)
    · exact hf
  | abs id₀ idx =>
    simp only [State.lookup] at hlook
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hlook
    | some A =>
      simp only [hfind] at hlook
      rcases Bool.eq_false_or_eq_true (v.containsBorrowMut ℓ) with ht | hf
      · exfalso
        refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
        simp only [RegionAbs.containsBorrowMut, List.any_eq_true]
        exact ⟨v, List.mem_of_getElem? hlook, ht⟩
      · exact hf
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      cases hlook <;> have hp := ih ‹_› <;> simp_all [Val.containsBorrowMut]

theorem State.not_containsBorrowMut_of_update_any {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hno : ¬ Ω.containsBorrowMut ℓ)
    (hw : w.containsBorrowMut ℓ = Bool.false) :
    ¬ Ω'.containsBorrowMut ℓ := by
  induction h generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    rintro (⟨id', v', hget, hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [State.set_apply] at hget
      split at hget
      · cases hget; rw [hw] at hcon; contradiction
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
    · exact hno (Or.inr ⟨A, hA, hcon⟩)
  | abs id₀ idx =>
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? id₀ with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      cases hupd
      rintro (⟨id', v', hget, hcon⟩ | ⟨B', hB', hcon⟩)
      · exact hno (Or.inl ⟨id', v', hget, hcon⟩)
      · simp only [State.updateAbsVals, List.mem_map] at hB'
        obtain ⟨B, hB, rfl⟩ := hB'
        by_cases hEq : B.absId == id₀
        · simp only [hEq, ↓reduceIte, RegionAbs.containsBorrowMut, List.any_eq_true] at hcon
          obtain ⟨u, hu, hucon⟩ := hcon
          rcases List.mem_or_eq_of_mem_set hu with huA | rfl
          · refine hno (Or.inr ⟨A, List.mem_of_find?_eq_some hfind, ?_⟩)
            simp only [RegionAbs.containsBorrowMut, List.any_eq_true]
            exact ⟨u, huA, hucon⟩
          · rw [hw] at hucon; contradiction
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hcon
          exact hno (Or.inr ⟨B, hB, hcon⟩)
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hw, hp.2])
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hpair hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      exact ih hupd hw
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hborrow
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hborrow hno
      simp only [Val.containsBorrowMut, Bool.or_eq_false_iff] at hp
      exact ih hupd (by simp [Val.containsBorrowMut, hp.1, hw])
    · split at hupd <;> try contradiction
      rename_i ℓ' v₀ hloan
      have hp := Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hloan hno
      simp only [Val.containsBorrowMut] at hp
      exact ih hupd hw

theorem not_contains_of_update_bot {Ω Ω' : State} {h : Hole} {ℓ : Loan}
    (hupd : Ω.update h .bot = some Ω')
    (hno : ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ) :
    ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ ¬ Ω'.containsBorrowMut ℓ := by
  refine ⟨State.not_containsLoanShr_of_update_any hupd hno.1 rfl,
          State.not_containsLoanMut_of_update_any hupd hno.2.1 rfl,
          State.not_containsBorrowMut_of_update_any hupd hno.2.2 rfl⟩

theorem not_contains_of_update_canEndMutBor {Ω Ω' : State} {h : Hole} {w : Val} {ℓ : Loan}
    (hupd : Ω.update h w = some Ω') (hvalid : w.canEndMutBor = Bool.true)
    (hno_bm : w.containsBorrowMut ℓ = Bool.false)
    (hno : ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ) :
    ¬ Ω'.containsLoanShr ℓ ∧ ¬ Ω'.containsLoanMut ℓ ∧ ¬ Ω'.containsBorrowMut ℓ := by
  refine ⟨State.not_containsLoanShr_of_update_any hupd hno.1 (Val.containsLoanShr_of_canEndMutBor hvalid ℓ),
          State.not_containsLoanMut_of_update_any hupd hno.2.1 (Val.containsLoanMut_of_canEndMutBor hvalid ℓ),
          State.not_containsBorrowMut_of_update_any hupd hno.2.2 hno_bm⟩

theorem State.updateAbsVals_pushAbs_ne (Ω : State) (A : RegionAbs) (a : AbsId) (vals' : List Val)
    (hne : a ≠ A.absId) :
    (Ω.pushAbs A).updateAbsVals a vals' = (Ω.updateAbsVals a vals').pushAbs A := by
  simp only [State.updateAbsVals, State.pushAbs]
  congr 1
  simp only [List.map_append, List.map_singleton]
  have : (A.absId == a) = Bool.false := beq_false_of_ne hne.symm
  simp [this]

theorem State.lookup_pushAbs_of_absId?_ne {Ω : State} {A : RegionAbs} {h : Hole}
    (hne : h.absId? ≠ some A.absId) :
    (Ω.pushAbs A).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs a idx =>
    have hne_a : a ≠ A.absId := fun e => hne (congrArg some e)
    simp only [State.lookup, State.findAbs?_pushAbs_ne Ω hne_a]
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, ih hne]

theorem State.update_pushAbs_of_absId?_ne (Ω : State) (A : RegionAbs) {h : Hole} (w : Val)
    (hne : h.absId? ≠ some A.absId) :
    (Ω.pushAbs A).update h w = (Ω.update h w).map (fun Ω' => Ω'.pushAbs A) := by
  induction h generalizing w with
  | id _ => rfl
  | abs a idx =>
    have hne_a : a ≠ A.absId := fun e => hne (congrArg some e)
    simp only [State.update]
    rw [State.findAbs?_pushAbs_ne Ω hne_a]
    cases Ω.findAbs? a with
    | none => rfl
    | some B =>
      dsimp only [Option.map]
      split
      · rw [State.updateAbsVals_pushAbs_ne Ω A a _ hne_a]
      · rfl
  | step h' δ ih =>
    have hlook_eq := State.lookup_pushAbs_of_absId?_ne (Ω := Ω) (A := A) (h := h') hne
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hne]

theorem Hole.insideBorrowedValue_of_insideSharedValue {h : Hole}
    (hinShr : h.insideSharedValue = Bool.true) :
    h.insideBorrowedValue = Bool.true := by
  induction h with
  | id _ => cases hinShr
  | abs _ _ => cases hinShr
  | step h δ ih =>
    simp only [Hole.insideSharedValue, Bool.or_eq_true] at hinShr
    simp only [Hole.insideBorrowedValue, Bool.or_eq_true]
    rcases hinShr with hδ | hih
    · left; cases δ <;> simp only [ValStep.isShared, ValStep.isBorrowed] at hδ ⊢ <;>
        first | rfl | contradiction
    · right; exact ih hih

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

theorem endMutBorrow_comm_splitSharedLoan
    {Ω_l Ω₁ Ω_r Ω'_r : State} {h_s : Hole} {ℓ₀ ℓ₁ : Loan} {v_s : Val}
    (hinShr : True)
    (hlook : Ω_l.lookup h_s = some (.loanShr ℓ₀ v_s))
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h_s (.loanShr ℓ₀ (.loanShr ℓ₁ v_s)) = some Ω₁)
    (hnoInner : v_s.containsLoanShr ℓ₀ = Bool.false ∧ v_s.containsLoanMut ℓ₀ = Bool.false ∧ v_s.containsBorrowMut ℓ₀ = Bool.false)
    (hnoOuter : ∀ Ω_c, Ω_l.update h_s (.lit .unit) = some Ω_c →
      ¬ Ω_c.containsLoanShr ℓ₀ ∧ ¬ Ω_c.containsLoanMut ℓ₀ ∧ ¬ Ω_c.containsBorrowMut ℓ₀)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω_r)
    (huniq : h_s.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq⟩
  · have hstep_on : IsEndMutBorrowStep ℓ Ω_r Ω'_r :=
      ⟨h_loan, h_borrow, τ, v_r, Ω₁_r, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := endMutBorrow_comm_rewriteBorrowShr hrew hstep_on
    rcases hstep₁ with ⟨h_l, h_b, τ', v'_r, Ω₁_mid,
      hloan_1, hbor_1, hnotInBor_1, hnotInAbs_1, hvalid_1, hupd₁_1, hupd₂_1, hsize_1, hplain_abs_1, huniq_l_1⟩
    have hlook_s_1 : Ω₁.lookup h_s = some (.loanShr ℓ₀ (.loanShr ℓ₁ v_s)) := State.lookup_of_update hupd
    have hdisj_bor : h_s.Disjoint h_b := by
      refine ⟨?_, ?_⟩
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_s_1] at hbor_1; cases hbor_1
        · cases δ with
          | loanShr =>
            have hin : h_b.insideSharedValue = Bool.true := by
              rw [heq, Hole.append_prepend]; exact Hole.insideSharedValue_step_loanShr_append h_s vh'
            have hcon := Hole.insideBorrowedValue_of_insideSharedValue hin
            rw [hnotInBor_1] at hcon; cases hcon
          | fst | snd | left | right | borrowMut =>
            rw [heq, Hole.append_prepend, State.lookup_append_none (by simp [State.lookup, hlook_s_1]) vh'] at hbor_1
            cases hbor_1
      · intro hp
        obtain ⟨vh, heq⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
        · simp [Hole.append] at heq; subst heq; rw [hlook_s_1] at hbor_1; cases hbor_1
        · have hl := hlook_s_1
          rw [heq, State.lookup_append hbor_1, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hv_look : v'_r.lookup vh' = some (.loanShr ℓ₀ (.loanShr ℓ₁ v_s)) := by simpa [Val.lookup] using hl
          have hc := Val.canEndMutBor_of_lookup hvalid_1 hv_look
          simp [Val.canEndMutBor] at hc
    have hatom : (Val.loanMut ℓ τ').IsAtomic := Val.isAtomic_loanMut ℓ
    rcases Hole.trichotomy_of_lookup_isAtomic hloan_1 hatom hlook_s_1 with ⟨vh, heq_loan⟩ | hdisj_loan_s
    · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · simp [Hole.append] at heq_loan; subst heq_loan
        rw [hlook_s_1] at hloan_1; cases hloan_1
      · rw [heq_loan, State.lookup_append hlook_s_1, Val.lookup_prepend] at hloan_1
        cases δ₀ <;> simp only [Val.lookup, Option.bind] at hloan_1 <;> try contradiction
        rcases Hole.ValHole.cases_head vh' with rfl | ⟨δ₁, vh'', rfl⟩
        · cases hloan_1
        · rw [Val.lookup_prepend] at hloan_1
          cases δ₁ <;> simp only [Val.lookup, Option.bind] at hloan_1 <;> try contradiction
          obtain ⟨v'_s, hv_upd, hv_look⟩ := Val.update_lookup_self v_s vh'' hloan_1 v'_r
          have hw_l_upd : (Val.loanShr ℓ₀ v_s).update (Hole.ValHole.prepend .loanShr vh'') v'_r =
              some (.loanShr ℓ₀ v'_s) := by
            rw [Val.update_prepend]; simp [hv_upd]
          have hlook_l_in : Ω_l.lookup (h_s.append (Hole.ValHole.prepend .loanShr vh'')) = some (.loanMut ℓ τ') := by
            rw [State.lookup_append hlook, Val.lookup_prepend]; simp [Val.lookup, hloan_1]
          have hbor_l : Ω_l.lookup h_b = some (.borrowMut ℓ v'_r) := by
            rw [← State.lookup_of_update_disjoint hdisj_bor hupd, hbor_1]
          obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l .bot
          obtain ⟨Ω₁_mid', hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd hupd₁_l
          rw [hupd₁_1] at hc₁; injection hc₁ with heq₁; subst heq₁
          have hlook_1s_l : Ω₁_l.lookup h_s = some (.loanShr ℓ₀ v_s) := by
            rw [State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook]
          obtain ⟨Ω'_l, hupd_s_v', _⟩ := State.update_lookup_self hlook_1s_l (.loanShr ℓ₀ v'_s)
          have hupd₂_l : Ω₁_l.update (h_s.append (Hole.ValHole.prepend .loanShr vh'')) v'_r = some Ω'_l := by
            rw [State.update_append hlook_1s_l (Hole.ValHole.prepend .loanShr vh'') hw_l_upd, hupd_s_v']
          have hlook'_s : Ω'_l.lookup h_s = some (.loanShr ℓ₀ v'_s) := State.lookup_of_update hupd_s_v'
          obtain ⟨Ω'_target, hupd'_s, _⟩ := State.update_lookup_self hlook'_s (.loanShr ℓ₀ (.loanShr ℓ₁ v'_s))
          have hw_upd : (Val.loanShr ℓ₀ (.loanShr ℓ₁ v_s)).update (Hole.ValHole.prepend .loanShr (Hole.ValHole.prepend .loanShr vh'')) v'_r =
              some (.loanShr ℓ₀ (.loanShr ℓ₁ v'_s)) := by
            rw [Val.update_prepend]
            dsimp only []
            rw [Val.update_prepend]
            simp [hv_upd]
          have hupd_1_eq : Ω₁_mid.update h_l v'_r = Ω₁_mid.update h_s (.loanShr ℓ₀ (.loanShr ℓ₁ v'_s)) := by
            rw [heq_loan]
            have hlook_s_mid : Ω₁_mid.lookup h_s = some (.loanShr ℓ₀ (.loanShr ℓ₁ v_s)) := State.lookup_of_update hc₂
            exact State.update_append hlook_s_mid (Hole.ValHole.prepend .loanShr (Hole.ValHole.prepend .loanShr vh'')) hw_upd
          rw [hupd_1_eq] at hupd₂_1
          have hupd_1_idem := State.update_idem hc₂ (.loanShr ℓ₀ (.loanShr ℓ₁ v'_s))
          have hupd'_l_idem := State.update_idem hupd_s_v' (.loanShr ℓ₀ (.loanShr ℓ₁ v'_s))
          have hΩ'_eq : Ω'_target = Ω'₁ := by
            rw [hupd'_l_idem, ← hupd_1_idem, hupd₂_1] at hupd'_s
            cases hupd'_s; rfl
          subst hΩ'_eq
          have hlook_step_bor : Ω_l.lookup (.step h_b .borrowMut) = some v'_r := by
            simp [State.lookup, hbor_l]
          have hvr_noLoan : v'_r.containsLoan ℓ₁ = Bool.false :=
            hfreshLoan.containsLoan_false_of_lookup hlook_step_bor
          have hfreshLoan_1 : Ω₁_l.FreshLoan ℓ₁ := State.FreshLoan.of_update hfreshLoan hupd₁_l (by simp [Val.containsLoan])
          have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ := State.FreshLoan.of_update hfreshLoan_1 hupd₂_l hvr_noLoan
          have huniq'_s : h_s.UniqueAbsIn Ω'_l := (huniq.of_update hupd₁_l).of_update hupd₂_l
          have huniq_l : (h_s.append (Hole.ValHole.prepend .loanShr vh'')).UniqueAbsIn Ω_l := by
            have hroot_eq : (h_s.append (Hole.ValHole.prepend .loanShr vh'')).root = h_l.root := by
              rw [Hole.root_append, heq_loan, Hole.root_append]
            have habs_eq : (h_s.append (Hole.ValHole.prepend .loanShr vh'')).absId? = h_l.absId? := by
              simp only [Hole.absId?_eq_root_absId?, hroot_eq]
            have hu := Hole.uniqueAbsIn_of_update_inv hupd huniq_l_1
            unfold Hole.UniqueAbsIn at hu ⊢; rw [habs_eq]; exact hu
          have hplain_abs_l : (h_s.append (Hole.ValHole.prepend .loanShr vh'')).insideAbs = Bool.true → v'_r.hasPlainTy τ' = Bool.true := by
            intro habs
            have habs_eq : (h_s.append (Hole.ValHole.prepend .loanShr vh'')).insideAbs = h_l.insideAbs := by
              rw [heq_loan, Hole.insideAbs_append, Hole.insideAbs_append]
            rw [habs_eq] at habs
            exact hplain_abs_1 habs
          have hw_no_ls : v'_r.containsLoanShr ℓ₀ = Bool.false := Val.containsLoanShr_of_canEndMutBor hvalid_1 ℓ₀
          have hw_no_lm : v'_r.containsLoanMut ℓ₀ = Bool.false := Val.containsLoanMut_of_canEndMutBor hvalid_1 ℓ₀
          have hvr_no_bm : v'_r.containsBorrowMut ℓ₀ = Bool.false := by
            obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
            have hno := hnoOuter Ω_c hupd_c
            have hbor_c : Ω_c.lookup (.step h_b .borrowMut) = some v'_r := by
              rw [State.lookup_of_update_disjoint (hdisj_bor.step_right .borrowMut) hupd_c, hlook_step_bor]
            exact Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hbor_c hno.2.2
          have hnoInner' : v'_s.containsLoanShr ℓ₀ = Bool.false ∧ v'_s.containsLoanMut ℓ₀ = Bool.false ∧ v'_s.containsBorrowMut ℓ₀ = Bool.false :=
            ⟨Val.not_containsLoanShr_of_update hnoInner.1 hv_upd hw_no_ls,
             Val.not_containsLoanMut_of_update hnoInner.2.1 hv_upd hw_no_lm,
             Val.not_containsBorrowMut_of_update hnoInner.2.2 hv_upd hvr_no_bm⟩
          have hnoOuter' : ∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
              ¬ Ω'_c.containsLoanShr ℓ₀ ∧ ¬ Ω'_c.containsLoanMut ℓ₀ ∧ ¬ Ω'_c.containsBorrowMut ℓ₀ := by
            intro Ω'_c hupd_c'
            obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
            obtain ⟨Ω_c1, hc1, hc2⟩ := State.update_comm_of_disjoint hdisj_bor hupd_c hupd₁_l
            have hsame : Ω'_l.update h_s (.lit .unit) = Ω₁_l.update h_s (.lit .unit) := by
              rw [State.update_idem hupd_s_v']
            rw [hsame] at hupd_c'
            rw [hupd_c'] at hc2; injection hc2 with e; subst e
            have hno := hnoOuter Ω_c hupd_c
            exact not_contains_of_update_bot hc1 hno
          exact ⟨Ω'_l,
            Or.inr ⟨Ω₁_l, h_s.append (Hole.ValHole.prepend .loanShr vh''), h_b, ℓ, τ', v'_r,
              hlook_l_in, hbor_l, hnotInBor_1, hnotInAbs_1, hvalid_1, hupd₁_l, hupd₂_l, hsize_1, hplain_abs_l, huniq_l⟩,
            StateRel.splitSharedLoan hinShr hlook'_s hfreshLoan' hupd'_s hnoInner' hnoOuter' hrew' huniq'_s⟩
    · have hdisj_s_l : h_s.Disjoint h_l := hdisj_loan_s.symm
      have hdisj_loan_bor : h_l.Disjoint h_b := by
        rcases Hole.trichotomy_of_lookup_isAtomic hloan_1 (Val.isAtomic_loanMut ℓ) hbor_1 with
          ⟨vh, rfl⟩ | hdisj
        · exfalso
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp [Hole.append] at hloan_1; rw [hloan_1] at hbor_1; cases hbor_1
          · have hln := hloan_1
            rw [State.lookup_append hbor_1, Val.lookup_prepend] at hln
            cases δ <;> try (simp [Val.lookup] at hln)
            have hv_look : v'_r.lookup vh' = some (.loanMut ℓ τ') := by simpa [Val.lookup] using hln
            have hc := Val.canEndMutBor_of_lookup hvalid_1 hv_look
            simp [Val.canEndMutBor] at hc
        · exact hdisj
      have hbor_l : Ω_l.lookup h_b = some (.borrowMut ℓ v'_r) := by
        rw [← State.lookup_of_update_disjoint hdisj_bor hupd, hbor_1]
      obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l .bot
      obtain ⟨Ω₁_mid', hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd hupd₁_l
      rw [hupd₁_1] at hc₁; injection hc₁ with heq₁; subst heq₁
      have hloan_mid : Ω₁_mid.lookup h_l = some (.loanMut ℓ τ') := by
        rw [State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_1, hloan_1]
      have hloan_1l : Ω₁_l.lookup h_l = some (.loanMut ℓ τ') := by
        rw [← State.lookup_of_update_disjoint hdisj_s_l hc₂, hloan_mid]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v'_r
      obtain ⟨Ω'_mid', hd₁, hd₂⟩ := State.update_comm_of_disjoint hdisj_s_l hc₂ hupd₂_l
      rw [hupd₂_1] at hd₁; injection hd₁ with heq₂; subst heq₂
      have hlook'_s : Ω'_l.lookup h_s = some (.loanShr ℓ₀ v_s) := by
        rw [State.lookup_of_update_disjoint hdisj_loan_s hupd₂_l,
            State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook]
      have hloan_l : Ω_l.lookup h_l = some (.loanMut ℓ τ') := by
        rw [← State.lookup_of_update_disjoint hdisj_loan_bor.symm hupd₁_l, hloan_1l]
      have hstep_l : IsEndMutBorrowStep ℓ Ω_l Ω'_l :=
        ⟨h_l, h_b, τ', v'_r, Ω₁_l, hloan_l, hbor_l, hnotInBor_1, hnotInAbs_1, hvalid_1, hupd₁_l, hupd₂_l,
         hsize_1, hplain_abs_1, Hole.uniqueAbsIn_of_update_inv hupd huniq_l_1⟩
      have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
        endMutBorrow_preserves_freshLoan hstep_l hfreshLoan
      have huniq'_s : h_s.UniqueAbsIn Ω'_l := (huniq.of_update hupd₁_l).of_update hupd₂_l
      have hlook_step_bor : Ω_l.lookup (.step h_b .borrowMut) = some v'_r := by
        simp [State.lookup, hbor_l]
      have hvr_no_bm : v'_r.containsBorrowMut ℓ₀ = Bool.false := by
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        have hno := hnoOuter Ω_c hupd_c
        have hbor_c : Ω_c.lookup (.step h_b .borrowMut) = some v'_r := by
          rw [State.lookup_of_update_disjoint (hdisj_bor.step_right .borrowMut) hupd_c, hlook_step_bor]
        exact Val.containsBorrowMut_false_of_lookup_not_containsBorrowMut hbor_c hno.2.2
      have hnoOuter' : ∀ Ω'_c, Ω'_l.update h_s (.lit .unit) = some Ω'_c →
          ¬ Ω'_c.containsLoanShr ℓ₀ ∧ ¬ Ω'_c.containsLoanMut ℓ₀ ∧ ¬ Ω'_c.containsBorrowMut ℓ₀ := by
        intro Ω'_c hupd_c'
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        obtain ⟨Ω_c1, hc1, hc2⟩ := State.update_comm_of_disjoint hdisj_bor hupd_c hupd₁_l
        obtain ⟨Ω_c2, hc3, hc4⟩ := State.update_comm_of_disjoint hdisj_s_l hc2 hupd₂_l
        rw [hupd_c'] at hc4; injection hc4 with e; subst e
        have hno := hnoOuter Ω_c hupd_c
        have hno1 := not_contains_of_update_bot hc1 hno
        exact not_contains_of_update_canEndMutBor hc3 hvalid_1 hvr_no_bm hno1
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_l, h_b, ℓ, τ', v'_r, hloan_l, hbor_l, hnotInBor_1, hnotInAbs_1, hvalid_1, hupd₁_l, hupd₂_l,
         hsize_1, hplain_abs_1, Hole.uniqueAbsIn_of_update_inv hupd huniq_l_1⟩,
        StateRel.splitSharedLoan hinShr hlook'_s hfreshLoan' hd₂ hnoInner hnoOuter' hrew' huniq'_s⟩

theorem State.findAbs?_pushAbsList_mem_or_old {Ω : State} {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.pushAbsList As).findAbs? absId = some A) :
    A ∈ As ∨ Ω.findAbs? absId = some A := by
  simp only [State.findAbs?, State.pushAbsList, List.find?_append] at hfind
  cases h : Ω.abs.find? (fun B => B.absId == absId) with
  | some A' =>
    rw [h] at hfind
    injection hfind with hEq
    subst hEq
    exact Or.inr h
  | none =>
    rw [h] at hfind
    exact Or.inl (List.mem_of_find?_eq_some hfind)

theorem State.findAbs?_pushAbs_eq_or_old {Ω : State} {A₀ : RegionAbs}
    {absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.pushAbs A₀).findAbs? absId = some A) :
    A = A₀ ∨ Ω.findAbs? absId = some A := by
  rcases State.findAbs?_pushAbsList_mem_or_old (As := [A₀]) hfind with hmem | hold
  · exact Or.inl (List.mem_singleton.mp hmem)
  · exact Or.inr hold

theorem State.decompose_lookup {Ω : State} {h : Hole} {u : Val}
    (hlook : Ω.lookup h = some u) :
    (∃ id v₀ vh, h = (Hole.id id).append vh ∧ Ω id = some v₀ ∧ v₀.lookup vh = some u) ∨
    (∃ absId idx A v₀ vh, h = (Hole.abs absId idx).append vh ∧
      Ω.findAbs? absId = some A ∧ A.vals[idx]? = some v₀ ∧ v₀.lookup vh = some u) := by
  obtain ⟨vh, h_eq⟩ := Hole.exists_root_append h
  obtain ⟨v₀, hv₀⟩ := State.lookup_root_isSome hlook
  have hsub : v₀.lookup vh = some u := by
    rw [← State.lookup_append hv₀ vh, ← h_eq, hlook]
  cases hr : h.root with
  | id id =>
    rw [hr, Hole.ofRoot] at h_eq hv₀
    exact Or.inl ⟨id, v₀, vh, h_eq, hv₀, hsub⟩
  | abs absId idx =>
    rw [hr, Hole.ofRoot] at h_eq hv₀
    simp only [State.lookup] at hv₀
    cases hA : Ω.findAbs? absId with
    | none => simp [hA] at hv₀
    | some A =>
      simp only [hA] at hv₀
      exact Or.inr ⟨absId, idx, A, v₀, vh, h_eq, hA, hv₀, hsub⟩

theorem RewriteBorrowShr.preserves_freshAbsId {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {absId : AbsId}
    (hf : Ω₁.FreshAbsId absId) : Ω₂.FreshAbsId absId := by
  intro ⟨A, hA, hid⟩
  have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨A, hA, hid⟩
  rw [RewriteBorrowShr.abs_map_absId_eq hrew] at hmem
  obtain ⟨A', hA', hid'⟩ := List.mem_map.mp hmem
  exact hf ⟨A', hA', hid'⟩

theorem RewriteBorrowShrRes.preserves_freshAbsId {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {absId : AbsId}
    (hf : Ω₁.FreshAbsId absId) : Ω₂.FreshAbsId absId := by
  intro ⟨A, hA, hid⟩
  have hmem : absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨A, hA, hid⟩
  rw [RewriteBorrowShrRes.abs_map_absId_eq hrew] at hmem
  obtain ⟨A', hA', hid'⟩ := List.mem_map.mp hmem
  exact hf ⟨A', hA', hid'⟩

theorem State.uniqueAbsAt_of_pushAbs {Ω : State} {A : RegionAbs} {a : AbsId}
    (h : (Ω.pushAbs A).UniqueAbsAt a) : Ω.UniqueAbsAt a := by
  simp only [UniqueAbsAt, pushAbs] at h ⊢
  rw [List.countP_append] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

theorem Hole.uniqueAbsIn_of_pushAbs {Ω : State} {A : RegionAbs} {h : Hole}
    (huniq : h.UniqueAbsIn (Ω.pushAbs A)) : h.UniqueAbsIn Ω := by
  unfold UniqueAbsIn at huniq ⊢
  cases heq : h.absId? with
  | none => trivial
  | some a =>
    rw [heq] at huniq
    exact State.uniqueAbsAt_of_pushAbs huniq

theorem lookup_loanMut_pushAbs_ne {Ω : State} {A : RegionAbs} {h : Hole} {ℓ : Loan} {τ : Ty}
    (hlook : (Ω.pushAbs A).lookup h = some (.loanMut ℓ τ))
    (hfreshA : Ω.FreshAbsId A.absId)
    (hnoA : ∀ (idx : Nat) (v₀ : Val), A.vals[idx]? = some v₀ → v₀.containsLoanMut ℓ = Bool.false) :
    h.absId? ≠ some A.absId := by
  intro heq
  rcases State.decompose_lookup hlook with
    ⟨id, v₀, vh, rfl, hid, hsub⟩ | ⟨absId', idx, A', v₀, vh, rfl, hfind, hget, hsub⟩
  · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq
    cases heq
  · rw [Hole.absId?_eq_root_absId?, Hole.root_append] at heq
    simp only [Hole.root, HoleRoot.absId?, Option.some.injEq] at heq
    subst heq
    rcases State.findAbs?_pushAbs_eq_or_old hfind with rfl | hold
    · have hno := hnoA idx v₀ hget
      have hcon := Val.containsLoanMut_false_of_lookup hsub hno
      simp only [Val.containsLoanMut, beq_self_eq_true] at hcon
      cases hcon
    · have ⟨hmem, hid⟩ := State.mem_abs_of_findAbs? hold
      exact hfreshA ⟨A', hmem, hid⟩

theorem disjoint_loan_bor_of_endMutBorrow
    {Ω : State} {h_l h_b : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hloan : Ω.lookup h_l = some (.loanMut ℓ τ))
    (hbor : Ω.lookup h_b = some (.borrowMut ℓ v))
    (hvalid : v.canEndMutBor = Bool.true) :
    h_l.Disjoint h_b := by
  have hatom : (Val.loanMut ℓ τ).IsAtomic := Val.isAtomic_loanMut ℓ
  rcases Hole.trichotomy_of_lookup_isAtomic hloan hatom hbor with ⟨vh, rfl⟩ | hdisj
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

theorem endMutBorrow_comm_reborrowSharedBorrow
    {Ω_l Ω₁ Ω₂ Ω'_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
    {absId : AbsId} {regions : List RegionVar}
    (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
    (hpart : SharedReborrowVal Ω_l v v_keep v_fresh)
    (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    (hnodupInner : v.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn Ω_l)
    (hstep : IsZeroOrOneEndMutBorrow
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }
  rcases hstep with rfl | ⟨Ω₁_r, h_l, h_b, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowSharedBorrow hlook hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq⟩
  · have hfreshAbs₁ : Ω₁.FreshAbsId absId := State.freshAbsId_of_update hfreshAbs hupd
    have hfreshAbs₂ : Ω₂.FreshAbsId absId := RewriteBorrowShr.preserves_freshAbsId hrew hfreshAbs₁
    have hnoA : ∀ (idx : Nat) (v₀ : Val), A.vals[idx]? = some v₀ → v₀.containsLoanMut ℓ = Bool.false := by
      intro idx v₀ hget
      have hmem : v₀ ∈ A.vals := List.mem_of_getElem? hget
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · simp only [Val.containsLoanMut, SharedReborrowVal.containsLoanMut_fresh hpart ℓ]
    have hne_abs_l : h_l.absId? ≠ some A.absId := lookup_loanMut_pushAbs_ne hloan hfreshAbs₂ hnoA
    have hne_abs_b : h_b.absId? ≠ some A.absId := by
      have hnone : h_b.absId? = none := Hole.absId?_eq_none_of_insideAbs_false hnotInAbs
      rw [hnone]
      intro h; cases h
    have hlook_b_2 : Ω₂.lookup h_b = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_b, hbor]
    have hlook_l_2 : Ω₂.lookup h_l = some (.loanMut ℓ τ) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_l, hloan]
    rw [State.update_pushAbs_of_absId?_ne Ω₂ A .bot hne_abs_b] at hupd₁
    rcases Option.map_eq_some_iff.mp hupd₁ with ⟨Ω₁_mid, hupd₁_2, rfl⟩
    rw [State.update_pushAbs_of_absId?_ne Ω₁_mid A v_r hne_abs_l] at hupd₂
    rcases Option.map_eq_some_iff.mp hupd₂ with ⟨Ω'₂, hupd₂_2, rfl⟩
    have huniq_l_2 : h_l.UniqueAbsIn Ω₂ := Hole.uniqueAbsIn_of_pushAbs huniq_loan
    have hstep₂ : IsEndMutBorrowStep ℓ Ω₂ Ω'₂ :=
      ⟨h_l, h_b, τ, v_r, Ω₁_mid, hlook_l_2, hlook_b_2, hnotInBor, hnotInAbs, hvalid, hupd₁_2, hupd₂_2, hsize_r, hplain_abs, huniq_l_2⟩
    obtain ⟨Ω'₁, hstep₁, hrew'⟩ := endMutBorrow_comm_rewriteBorrowShr hrew hstep₂
    rcases hstep₁ with ⟨h_l₁, h_b₁, τ₁, v₁_r, Ω₁_mid₁,
      hloan₁, hbor₁, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_1, hupd₂_1, hsize₁, hplain_abs₁, huniq_loan₁⟩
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
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l .bot
    obtain ⟨Ω₁_mid'₁, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd hupd₁_l
    rw [hupd₁_1] at hc₁; injection hc₁ with heq₁; subst heq₁
    have hloan_1l : Ω₁_l.lookup h_l₁ = some (.loanMut ℓ τ₁) := by
      rw [State.lookup_of_update_disjoint hdisj_l₁_b₁.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v₁_r
    obtain ⟨Ω'_target, hc₃, hc₄⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hupd₂_l
    rw [hupd₂_1] at hc₃; injection hc₃ with heq₂; subst heq₂
    have huniq_loan_l : h_l₁.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd huniq_loan₁
    have hstep_l : IsEndMutBorrowStep ℓ Ω_l Ω'_l :=
      ⟨h_l₁, h_b₁, τ₁, v₁_r, Ω₁_l, hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, hsize₁, hplain_abs₁, huniq_loan_l⟩
    have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook]
    have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh :=
      hpart.mono_freshSym (fun _ hf => endMutBorrow_preserves_freshSym hstep_l hf)
    have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
      endMutBorrow_preserves_freshLoan hstep_l hfreshLoan
    have hfreshAbs' : Ω'_l.FreshAbsId absId :=
      endMutBorrow_preserves_freshAbsId hstep_l hfreshAbs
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
    have hrel : StateRel Ω'_l (Ω'₂.pushAbs A) :=
      StateRel.reborrowSharedBorrow hlook'_loan hpart' hfreshLoan' hfreshAbs' hc₄ hrew' hnodupInner huniqInner' huniq'_loan
    exact ⟨Ω'_l, Or.inr ⟨Ω₁_l, h_l₁, h_b₁, ℓ, τ₁, v₁_r,
      hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, hsize₁, hplain_abs₁, huniq_loan_l⟩, hrel⟩

theorem endMutBorrow_comm_reborrowSharedLoan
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
    (hstep : IsZeroOrOneEndMutBorrow
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] }
  rcases hstep with rfl | ⟨Ω₁_r, h_l, h_b, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq⟩
  · have hfreshAbs₁ : Ω₁.FreshAbsId absId := State.freshAbsId_of_update hfreshAbs hupd
    have hfreshAbs₂ : Ω₂.FreshAbsId absId := RewriteBorrowShrRes.preserves_freshAbsId hrew hfreshAbs₁
    have hnoA : ∀ (idx : Nat) (v₀ : Val), A.vals[idx]? = some v₀ → v₀.containsLoanMut ℓ = Bool.false := by
      intro idx v₀ hget
      have hmem : v₀ ∈ A.vals := List.mem_of_getElem? hget
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · rfl
      · simp only [Val.containsLoanMut, SharedReborrowVal.containsLoanMut_keep hpart ℓ]
    have hne_abs_l : h_l.absId? ≠ some A.absId := lookup_loanMut_pushAbs_ne hloan hfreshAbs₂ hnoA
    have hne_abs_b : h_b.absId? ≠ some A.absId := by
      have hnone : h_b.absId? = none := Hole.absId?_eq_none_of_insideAbs_false hnotInAbs
      rw [hnone]
      intro h; cases h
    have hlook_b_2 : Ω₂.lookup h_b = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_b, hbor]
    have hlook_l_2 : Ω₂.lookup h_l = some (.loanMut ℓ τ) := by
      rw [← State.lookup_pushAbs_of_absId?_ne hne_abs_l, hloan]
    rw [State.update_pushAbs_of_absId?_ne Ω₂ A .bot hne_abs_b] at hupd₁
    rcases Option.map_eq_some_iff.mp hupd₁ with ⟨Ω₁_mid, hupd₁_2, rfl⟩
    rw [State.update_pushAbs_of_absId?_ne Ω₁_mid A v_r hne_abs_l] at hupd₂
    rcases Option.map_eq_some_iff.mp hupd₂ with ⟨Ω'₂, hupd₂_2, rfl⟩
    have huniq_l_2 : h_l.UniqueAbsIn Ω₂ := Hole.uniqueAbsIn_of_pushAbs huniq_loan
    have huniq_b_2 : h_b.UniqueAbsIn Ω₂ := Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs
    have hdisj_l_b : h_l.Disjoint h_b := disjoint_loan_bor_of_endMutBorrow hlook_l_2 hlook_b_2 hvalid
    have hstep₂ : IsEndMutBorrowStep ℓ Ω₂ Ω'₂ :=
      ⟨h_l, h_b, τ, v_r, Ω₁_mid, hlook_l_2, hlook_b_2, hnotInBor, hnotInAbs, hvalid, hupd₁_2, hupd₂_2, hsize_r, hplain_abs, huniq_l_2⟩
    have hex₁ : ∃ Ω'₁, IsEndMutBorrowStep ℓ Ω₁ Ω'₁ ∧
        RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'₁ Ω'₂ ∧
        (Ω'₁ = Ω'₂ ∨ (¬ Ω'₂.containsBorrowShrRes ℓ₀ → Ω'₂.FreshLoan ℓ₀)) := by
      rcases hnoMut with rfl | hfresh_imp
      · exact ⟨Ω'₂, hstep₂, .refl Ω'₂, Or.inl rfl⟩
      · obtain ⟨Ω'₁, hstep₁, hrew'⟩ := endMutBorrow_comm_rewriteBorrowShrRes hrew hstep₂
        refine ⟨Ω'₁, hstep₁, hrew', Or.inr fun hn' => ?_⟩
        obtain ⟨Ω_mid', hupd₁', _⟩ := State.update_lookup_self hlook_l_2 v_r
        obtain ⟨Ω_end', hc₁', hc₂'⟩ := State.update_comm_of_disjoint hdisj_l_b.symm hupd₁_2 hupd₁'
        rw [hupd₂_2] at hc₁'; injection hc₁' with he; subst he
        have hbs_iff := IsZeroOf.iff_of_relocate_disjoint (valHoleAdditive_countBorrowShrRes ℓ₀)
          hdisj_l_b hlook_b_2 hlook_l_2 hupd₁' hc₂' huniq_b_2 huniq_l_2
          rfl rfl (by simp [Val.countBorrowShrRes])
        rw [isZeroOf_countBorrowShrRes_iff, isZeroOf_countBorrowShrRes_iff] at hbs_iff
        have hn : ¬ Ω₂.containsBorrowShrRes ℓ₀ := hbs_iff.mp hn'
        exact endMutBorrow_preserves_freshLoan hstep₂ (hfresh_imp hn)
    obtain ⟨Ω'₁, hstep₁, hrew', hnoMut'⟩ := hex₁
    rcases hstep₁ with ⟨h_l₁, h_b₁, τ₁, v₁_r, Ω₁_mid₁,
      hloan₁, hbor₁, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_1, hupd₂_1, hsize₁, hplain_abs₁, huniq_loan₁⟩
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
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l .bot
    obtain ⟨Ω₁_mid'₁, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj_bor hupd hupd₁_l
    rw [hupd₁_1] at hc₁; injection hc₁ with heq₁; subst heq₁
    have hloan_1l : Ω₁_l.lookup h_l₁ = some (.loanMut ℓ τ₁) := by
      rw [State.lookup_of_update_disjoint hdisj_l₁_b₁.symm hupd₁_l, hloan_l]
    obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v₁_r
    obtain ⟨Ω'_target, hc₃, hc₄⟩ := State.update_comm_of_disjoint hdisj_loan hc₂ hupd₂_l
    rw [hupd₂_1] at hc₃; injection hc₃ with heq₂; subst heq₂
    have huniq_loan_l : h_l₁.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd huniq_loan₁
    have hstep_l : IsEndMutBorrowStep ℓ Ω_l Ω'_l :=
      ⟨h_l₁, h_b₁, τ₁, v₁_r, Ω₁_l, hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, hsize₁, hplain_abs₁, huniq_loan_l⟩
    have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
      rw [State.lookup_of_update_disjoint hdisj_loan.symm hupd₂_l,
          State.lookup_of_update_disjoint hdisj_bor.symm hupd₁_l, hlook]
    have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh :=
      hpart.mono_freshSym (fun _ hf => endMutBorrow_preserves_freshSym hstep_l hf)
    have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
      endMutBorrow_preserves_freshLoan hstep_l hfreshLoan
    have hfreshAbs' : Ω'_l.FreshAbsId absId :=
      endMutBorrow_preserves_freshAbsId hstep_l hfreshAbs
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
    have hrel : StateRel Ω'_l (Ω'₂.pushAbs A) :=
      StateRel.reborrowSharedLoan hlook'_loan hpart' hfreshLoan' hfreshAbs' hc₄ hnoLoanShr' hrew'
        hnoMut' hnodupInner huniqInner' huniq'_loan
    exact ⟨Ω'_l, Or.inr ⟨Ω₁_l, h_l₁, h_b₁, ℓ, τ₁, v₁_r,
      hloan_l, hbor_l, hnotInBor₁, hnotInAbs₁, hvalid₁, hupd₁_l, hupd₂_l, hsize₁, hplain_abs₁, huniq_loan_l⟩, hrel⟩

theorem State.UniqueAbsAt.eq_of_findAbs? {Ω : State} {absId : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt absId) (hf : Ω.findAbs? absId = some A) :
    ∀ B ∈ Ω.abs, (B.absId == absId) = Bool.true → B = A := by
  simp only [State.UniqueAbsAt, State.findAbs?] at huniq hf
  generalize Ω.abs = As at huniq hf
  induction As with
  | nil => simp at hf
  | cons C As ih =>
    simp only [List.find?] at hf
    cases hc : C.absId == absId
    · rw [hc] at hf
      have huniq' : As.countP (fun B => B.absId == absId) ≤ 1 := by
        simpa [List.countP_cons, hc] using huniq
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rw [hc] at hBeq; cases hBeq
      · exact ih huniq' hf B hB_tl hBeq
    · rw [hc] at hf; simp only [Option.some.injEq] at hf; subst hf
      have hzero : As.countP (fun B => B.absId == absId) = 0 := by
        simp only [List.countP_cons, hc, ↓reduceIte] at huniq; omega
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rfl
      · exfalso
        have hnone := List.countP_eq_zero.mp hzero B hB_tl
        exact hnone hBeq

theorem Hole.insideAbs_eq_of_isPrefixOf {h₁ h₂ : Hole} (h : h₁.IsPrefixOf h₂) :
    h₁.insideAbs = h₂.insideAbs := by
  induction h₂ with
  | id _ => cases h; rfl
  | abs _ _ => cases h; rfl
  | step h₂ δ ih =>
    rcases h with rfl | hpre
    · rfl
    · exact (ih hpre).trans (by rfl)

theorem State.updateAbsVals_self_of_findAbs? {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId) :
    Ω.updateAbsVals A.absId A.vals = Ω := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals]
    have hBeq := State.UniqueAbsAt.eq_of_findAbs? huniq hA
    generalize Ω.abs = As at hBeq
    induction As with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.cons.injEq]
      have hB_mem : B ∈ B :: Bs := by simp
      have ih' := ih (fun C hC => hBeq C (List.mem_cons_of_mem _ hC))
      refine ⟨?_, ih'⟩
      cases hc : B.absId == A.absId
      · rfl
      · have hB_eq : B = A := hBeq B hB_mem hc
        rw [hB_eq]
        simp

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

theorem State.lookup_updateAbsVals_append {Ω : State} {A : RegionAbs} {L : List Val} {v : Val}
    (hA : Ω.findAbs? A.absId = some A)
    {h : Hole} {w : Val}
    (hlook : (Ω.updateAbsVals A.absId L).lookup h = some w) :
    (Ω.updateAbsVals A.absId (L ++ [v])).lookup h = some w := by
  induction h generalizing w with
  | id i =>
    simp only [State.lookup, State.updateAbsVals] at hlook ⊢
    exact hlook
  | abs absId' idx =>
    simp only [State.lookup] at hlook ⊢
    by_cases heq : absId' = A.absId
    · subst heq
      have hfind_L := State.findAbs?_updateAbsVals_self hA L
      have hfind_Lv := State.findAbs?_updateAbsVals_self hA (L ++ [v])
      rw [hfind_L] at hlook
      rw [hfind_Lv]
      dsimp only at hlook ⊢
      have hlen : idx < L.length := (List.getElem?_eq_some_iff.mp hlook).1
      have hget : (L ++ [v])[idx]? = L[idx]? := List.getElem?_append_left hlen
      rw [hget, hlook]
    · rw [State.findAbs?_updateAbsVals_ne _ heq] at hlook ⊢
      exact hlook
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook ⊢
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have ih' := ih hpair
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      have ih' := ih hpair
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      cases hlook
      have ih' := ih hleft
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      cases hlook
      have ih' := ih hright
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      cases hlook
      have ih' := ih hbor
      rw [ih']
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      cases hlook
      have ih' := ih hloan
      rw [ih']

theorem State.update_updateAbsVals_append {Ω : State} {A : RegionAbs} {L : List Val} {v : Val}
    (hA : Ω.findAbs? A.absId = some A)
    {h : Hole} {w : Val} {Ω'_r : State}
    (hupd : (Ω.updateAbsVals A.absId L).update h w = some Ω'_r) :
    ∃ A' : RegionAbs, Ω'_r.findAbs? A.absId = some A' ∧
      (Ω.updateAbsVals A.absId (L ++ [v])).update h w =
        some (Ω'_r.updateAbsVals A.absId (A'.vals ++ [v])) := by
  induction h generalizing w Ω'_r with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    have hfind := State.findAbs?_updateAbsVals_self hA L
    refine ⟨{ A with vals := L }, hfind, ?_⟩
    simp only [State.update, State.set_updateAbsVals, Option.some.injEq]
    rw [State.updateAbsVals_updateAbsVals]
  | abs absId' idx =>
    simp only [State.update] at hupd ⊢
    by_cases heq : absId' = A.absId
    · subst heq
      have hfind_L := State.findAbs?_updateAbsVals_self hA L
      have hfind_Lv := State.findAbs?_updateAbsVals_self hA (L ++ [v])
      rw [hfind_L] at hupd
      rw [hfind_Lv]
      dsimp only at hupd ⊢
      split at hupd <;> try contradiction
      rename_i hlen
      injection hupd with heq_r
      subst heq_r
      have hlen_v : idx < (L ++ [v]).length := Nat.lt_trans hlen (by simp)
      simp only [hlen_v, ↓reduceIte, Option.some.injEq]
      have hfind_upd : ((Ω.updateAbsVals A.absId L).updateAbsVals A.absId (L.set idx w)).findAbs? A.absId = some { A with vals := L.set idx w } := by
        rw [State.updateAbsVals_updateAbsVals]
        exact State.findAbs?_updateAbsVals_self hA (L.set idx w)
      refine ⟨{ A with vals := L.set idx w }, hfind_upd, ?_⟩
      dsimp only
      rw [List.set_append_left idx w hlen, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals]
    · have hfind_ne := State.findAbs?_updateAbsVals_ne Ω heq L
      have hfind_ne_v := State.findAbs?_updateAbsVals_ne Ω heq (L ++ [v])
      rw [hfind_ne] at hupd
      rw [hfind_ne_v]
      cases hfind : Ω.findAbs? absId' with
      | none => rw [hfind] at hupd; contradiction
      | some B =>
        rw [hfind] at hupd
        dsimp only at hupd ⊢
        split at hupd <;> try contradiction
        rename_i hlen
        injection hupd with heq_r
        subst heq_r
        simp only [hlen, ↓reduceIte, Option.some.injEq]
        have hfind_upd : ((Ω.updateAbsVals A.absId L).updateAbsVals absId' (B.vals.set idx w)).findAbs? A.absId = some { A with vals := L } := by
          rw [State.findAbs?_updateAbsVals_ne (Ω.updateAbsVals A.absId L) (Ne.symm heq) (B.vals.set idx w), State.findAbs?_updateAbsVals_self hA L]
        refine ⟨{ A with vals := L }, hfind_upd, ?_⟩
        have hcomm := State.updateAbsVals_comm Ω (Ne.symm heq) (L ++ [v]) (B.vals.set idx w)
        rw [hcomm]
        have hcomm_r := State.updateAbsVals_comm Ω (Ne.symm heq) L (B.vals.set idx w)
        dsimp only
        rw [hcomm_r, State.updateAbsVals_updateAbsVals]
  | step h₀ δ ih =>
    cases δ <;> simp only [State.update] at hupd ⊢
    all_goals
      cases hlook : (Ω.updateAbsVals A.absId L).lookup h₀ with
      | none => rw [hlook] at hupd; contradiction
      | some v_h =>
        rw [hlook] at hupd
        have hlook_v := State.lookup_updateAbsVals_append hA hlook (v := v)
        rw [hlook_v]
        cases v_h <;> try contradiction
        first | rename_i v₁ v₂ | rename_i v₁ τ | rename_i ℓ v₁
        exact ih hupd

theorem endMutBorrow_comm_absPerm
    {Ω_l Ω'_r : State} {A : RegionAbs} {vals' : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.vals.Perm vals')
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hstep : IsZeroOrOneEndMutBorrow (Ω_l.updateAbsVals A.absId vals') Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.absPerm hA hperm huniq⟩
  · let Ω_r := Ω_l.updateAbsVals A.absId vals'
    have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow .bot = some Ω₁_l := hupd₁_l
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
    have hrel_step : StateRel Ω'_l Ω'_r := by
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
      have hperm_step := StateRel.absPerm hfind_upd' hperm₁.symm huniq_upd'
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
        hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs_l, huniq_l⟩,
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
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
    hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.absEndSharedLoan hinAbs hlook_a hnoBor hupd_a hfreshLoan huniq_a⟩
  · have hlook_a_r : Ω_r.lookup h_a = some v_a := State.lookup_of_update hupd_a
    have hdisj_bor : h_borrow.Disjoint h_a := (Hole.Disjoint.of_insideAbs_neq hinAbs hnotInAbs).symm
    have hdisj_loan_bor : h_loan.Disjoint h_borrow :=
      disjoint_loan_bor_of_endMutBorrow hloan hbor hvalid
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_of_update_disjoint hdisj_bor.symm hupd_a, hbor]
    obtain ⟨Ω₁_l, hupd₁_l, _⟩ := State.update_lookup_self hbor_l .bot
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
      have hrel_step := StateRel.absEndSharedLoan hinAbs hlook'_a hnoBor' hd₂ hfreshLoan' huniq'_a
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
          hlook_loan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs_l, huniq_l⟩,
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
      have hrel_step := StateRel.absEndSharedLoan hinAbs hlook'_a hnoBor' hd₂ hfreshLoan' huniq'_a
      have huniq_loan_l : h_loan.UniqueAbsIn Ω_l := Hole.uniqueAbsIn_of_update_inv hupd_a huniq_loan
      exact ⟨Ω'_l,
        Or.inr ⟨Ω₁_l, h_loan, h_borrow, ℓ, τ, v_r,
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs, huniq_loan_l⟩,
        hrel_step⟩


theorem State.lookup_updateAbsVals_ne_absId {Ω : State} {absId : AbsId} {vals' : List Val}
    {h : Hole} (hne : h.absId? ≠ some absId) :
    (Ω.updateAbsVals absId vals').lookup h = Ω.lookup h := by
  induction h with
  | id i => rfl
  | abs absId' idx =>
    simp only [State.lookup, Hole.absId?] at hne ⊢
    have hne' : absId' ≠ absId := fun heq => hne (congrArg some heq)
    rw [State.findAbs?_updateAbsVals_ne Ω hne']
  | step h₀ δ ih =>
    have hne₀ : h₀.absId? ≠ some absId := hne
    cases δ <;> simp only [State.lookup, ih hne₀]

theorem State.update_updateAbsVals_ne_absId {Ω Ω' : State} {absId : AbsId} {vals' : List Val}
    {h : Hole} {w : Val} (hne : h.absId? ≠ some absId) (hupd : Ω.update h w = some Ω') :
    (Ω.updateAbsVals absId vals').update h w = some (Ω'.updateAbsVals absId vals') := by
  induction h generalizing w Ω' with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    rfl
  | abs absId' idx =>
    simp only [Hole.absId?] at hne
    have hne' : absId' ≠ absId := fun heq => hne (congrArg some heq)
    simp only [State.update] at hupd ⊢
    rw [State.findAbs?_updateAbsVals_ne Ω hne']
    split at hupd <;> try contradiction
    rename_i A hfind
    split at hupd <;> try contradiction
    rename_i hlen
    injection hupd with heq; subst heq
    simp only [hlen, ↓reduceIte, Option.some.injEq]
    exact State.updateAbsVals_comm Ω (Ne.symm hne') vals' (A.vals.set idx w)
  | step h₀ δ ih =>
    have hne₀ : h₀.absId? ≠ some absId := hne
    have hlook_eq := State.lookup_updateAbsVals_ne_absId (Ω := Ω) (absId := absId) (vals' := vals') hne₀
    cases δ <;> simp only [State.update] at hupd ⊢ <;> rw [hlook_eq]
    all_goals split at hupd <;> try contradiction
    all_goals rename_i heq_look; exact ih hne₀ hupd


theorem not_lookup_loanMut_of_hasNoLoansOrBorrows {v : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hp : v.hasNoLoansOrBorrows = Bool.true)
    (hl : v.lookup vh = some (.loanMut ℓ τ)) : False := by
  have hc : v.containsLoan ℓ = Bool.true :=
    Val.containsLoan_of_lookup (ℓ := ℓ) hl (by simp [Val.containsLoan])
  have hno := Val.containsLoan_false_of_hasNoLoansOrBorrows hp ℓ
  rw [hno] at hc
  cases hc

theorem List.getElem?_append_ne_mid {α : Type} (pre suf : List α) (w v : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    (pre ++ [w] ++ suf)[idx]? = (pre ++ [v] ++ suf)[idx]? := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hlen₁ : idx < (pre ++ [w]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hlen₂ : idx < (pre ++ [v]).length := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    have hlen : idx < pre.length := hlt
    rw [List.getElem?_append_left hlen, List.getElem?_append_left hlen]
  · have hlen₁ : (pre ++ [w]).length ≤ idx := by
      simp only [List.length_append, List.length_singleton]
      omega
    have hlen₂ : (pre ++ [v]).length ≤ idx := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [List.getElem?_append_right hlen₁, List.getElem?_append_right hlen₂]
    simp only [List.length_append, List.length_singleton]

theorem List.set_append_ne_mid {α : Type} (pre suf : List α) (w v u : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    ∃ pre' suf',
      (pre ++ [w] ++ suf).set idx u = pre' ++ [w] ++ suf' ∧
      (pre ++ [v] ++ suf).set idx u = pre' ++ [v] ++ suf' := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [w] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [v] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · refine ⟨pre, suf.set (idx - pre.length - 1) u, ?_, ?_⟩
    · have hle : (pre ++ [w]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [w]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      have hsub : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
      rw [hrew, hsub]
    · have hle : (pre ++ [v]).length ≤ idx := by
        simp only [List.length_append, List.length_singleton]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [v]) (t := suf) hle
      simp only [List.length_append, List.length_singleton] at hrew
      have hsub : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
      rw [hrew, hsub]

theorem List.getElem?_append_pair_ne {α : Type} (pre suf : List α) (w v₀ v₁ : α) (idx : Nat)
    (hne₀ : idx ≠ pre.length) (hne₁ : idx ≠ pre.length + 1) :
    (pre ++ [v₀, v₁] ++ suf)[idx]? = (pre ++ [w] ++ suf)[if idx < pre.length then idx else idx - 1]? := by
  by_cases hlt : idx < pre.length
  · rw [if_pos hlt]
    have hlen₁ : idx < (pre ++ [v₀, v₁]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hlen₂ : idx < (pre ++ [w]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [if_neg hlt]
    have hle₁ : (pre ++ [v₀, v₁]).length ≤ idx := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hle₂ : (pre ++ [w]).length ≤ idx - 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rw [List.getElem?_append_right hle₁, List.getElem?_append_right hle₂]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hsub : idx - (pre.length + 2) = idx - 1 - (pre.length + 1) := by omega
    rw [hsub]

theorem List.set_append_pair_ne {α : Type} (pre suf : List α) (w v₀ v₁ u : α) (idx : Nat)
    (hne₀ : idx ≠ pre.length) (hne₁ : idx ≠ pre.length + 1) :
    let idx_l := if idx < pre.length then idx else idx - 1
    ∃ pre' suf',
      (pre ++ [w] ++ suf).set idx_l u = pre' ++ [w] ++ suf' ∧
      (pre ++ [v₀, v₁] ++ suf).set idx u = pre' ++ [v₀, v₁] ++ suf' := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [if_pos hlt]
    refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.append_assoc pre [w] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
    · rw [List.append_assoc pre [v₀, v₁] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · rw [if_neg hlt]
    refine ⟨pre, suf.set (idx - pre.length - 2) u, ?_, ?_⟩
    · have hle : (pre ++ [w]).length ≤ idx - 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right (idx - 1) u (s := pre ++ [w]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      have hsub : idx - 1 - (pre.length + 1) = idx - pre.length - 2 := by omega
      rw [hrew, hsub]
    · have hle : (pre ++ [v₀, v₁]).length ≤ idx := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [v₀, v₁]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      have hsub : idx - (pre.length + 2) = idx - pre.length - 2 := by omega
      rw [hrew, hsub]

theorem not_lookup_loanMut_of_borrowShr {ℓ_d ℓ : Loan} {τ : Ty} {vh : ValHole}
    (hl : (Val.borrowShr ℓ_d).lookup vh = some (.loanMut ℓ τ)) : False := by
  have hno : (Val.borrowShr ℓ_d).containsLoanMut ℓ = Bool.false := by simp [Val.containsLoanMut]
  have hc := Val.containsLoanMut_false_of_lookup hl hno
  simp [Val.containsLoanMut] at hc

theorem List.getElem?_append_singleton_ne {α : Type} (pre suf : List α) (b : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    (pre ++ [b] ++ suf)[idx]? = (pre ++ suf)[if idx < pre.length then idx else idx - 1]? := by
  by_cases hlt : idx < pre.length
  · rw [if_pos hlt]
    have hlen₁ : idx < (pre ++ [b]).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hlen₂ : idx < pre.length := hlt
    rw [List.getElem?_append_left hlen₁, List.getElem?_append_left hlen₂]
    rw [List.getElem?_append_left hlen₂]
  · rw [if_neg hlt]
    have hle₁ : (pre ++ [b]).length ≤ idx := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hle₂ : pre.length ≤ idx - 1 := by omega
    rw [List.getElem?_append_right hle₁, List.getElem?_append_right hle₂]
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hsub : idx - (pre.length + 1) = idx - 1 - pre.length := by omega
    rw [hsub]

theorem List.set_append_singleton_ne {α : Type} (pre suf : List α) (b u : α) (idx : Nat)
    (hne : idx ≠ pre.length) :
    let idx_l := if idx < pre.length then idx else idx - 1
    ∃ pre' suf',
      (pre ++ suf).set idx_l u = pre' ++ suf' ∧
      (pre ++ [b] ++ suf).set idx u = pre' ++ [b] ++ suf' := by
  dsimp only
  by_cases hlt : idx < pre.length
  · rw [if_pos hlt]
    refine ⟨pre.set idx u, suf, ?_, ?_⟩
    · rw [List.set_append_left idx u (s := pre) hlt]
    · rw [List.append_assoc pre [b] suf, List.set_append_left idx u (s := pre) hlt, ← List.append_assoc]
  · rw [if_neg hlt]
    refine ⟨pre, suf.set (idx - pre.length - 1) u, ?_, ?_⟩
    · have hle : pre.length ≤ idx - 1 := by omega
      have hrew := List.set_append_right (idx - 1) u (s := pre) (t := suf) hle
      have hsub : idx - 1 - pre.length = idx - pre.length - 1 := by omega
      rw [hrew, hsub]
    · have hle : (pre ++ [b]).length ≤ idx := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hrew := List.set_append_right idx u (s := pre ++ [b]) (t := suf) hle
      simp only [List.length_append, List.length_cons, List.length_nil] at hrew
      have hsub : idx - (pre.length + 1) = idx - pre.length - 1 := by omega
      rw [hrew, hsub]


theorem endMutBorrow_comm_absDeconstructSum
    {Ω_l Ω₁_r Ω'_r : State} {A : RegionAbs} {w v : Val} {τ_s : Ty} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hw : w = .left v τ_s ∨ w = .right v τ_s)
    (hvals : A.vals = pre ++ [w] ++ suf)
    (hplain : v.hasNoLoansOrBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val}
    (hloan : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)).update h_borrow .bot = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf))) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
  · exact endMutBorrow_comm_abs_only
      hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs rfl
      (fun x => StateRel.absDeconstructSum hA hw hvals hplain huniq)
  · let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)
    have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow .bot = some Ω₁_l := hupd₁_l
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
          have hne_idx : idx ≠ pre.length := by
            intro heq_idx
            have h_get : (pre ++ [v] ++ suf)[pre.length]? = some v := by
              have hlen : pre.length < (pre ++ [v]).length := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [List.getElem?_append_left hlen]
              have hlen' : pre.length ≤ pre.length := by omega
              rw [List.getElem?_append_right hlen']
              simp
            rw [heq_idx, h_get] at hu
            injection hu with heq_u; subst heq_u
            exact not_lookup_loanMut_of_hasNoLoansOrBorrows hplain hlook_u
          have hu_l : (pre ++ [w] ++ suf)[idx]? = some u := by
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
          have hlook_abs_r' : Ω₁_r.lookup (.abs A.absId idx) = some u := by
            rw [hlook_abs_r, hu]
          obtain ⟨u', hu'_upd, hupd_abs_r⟩ := State.update_append_inv hlook_abs_r' vh hupd₂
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
          have hlen_r : idx < (pre ++ [v] ++ suf).length := by
            have h := List.getElem?_eq_some_iff.mp hu
            exact h.1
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
          have hrel' := StateRel.absDeconstructSum (A := { A with vals := pre' ++ [w] ++ suf' }) hA'_l hw rfl hplain huniq'_l
          rw [← hΩ'_r_eq] at hrel'
          have huniq_l : ((Hole.abs A.absId idx).append vh).UniqueAbsIn Ω_l := by
            unfold Hole.UniqueAbsIn
            simp only [Hole.absId?, Hole.absId?_append]
            exact huniq
          exact ⟨Ω'_l,
            Or.inr ⟨Ω₁_l, (Hole.abs A.absId idx).append vh, h_borrow, ℓ, τ, v_r,
              hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs, huniq_l⟩,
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
      have hrel' := StateRel.absDeconstructSum hA'_l hw hvals hplain huniq'_l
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
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs, huniq_l⟩,
        hrel'⟩


theorem endMutBorrow_comm_absEndDupSharedBorrow
    {Ω_l Ω₁_r Ω'_r : State} {A : RegionAbs} {ℓ_d : Loan} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ suf)
    (hloan_d : ∃ h_d v_d, Ω_l.lookup h_d = some (.loanShr ℓ_d v_d))
    (huniq : Ω_l.UniqueAbsAt A.absId)
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val}
    (hloan : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d] ++ suf)).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d] ++ suf)).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d] ++ suf)).update h_borrow .bot = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d] ++ suf))) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
  · have henv : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d] ++ suf)).env = Ω_l.env := rfl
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
    have hrel_step := StateRel.absEndDupSharedBorrow (Ω_l := { Ω'_r with abs := Ω_l.abs }) hA' hvals ⟨h_d, v'_d, hlook'_d⟩ huniq'
    have hΩ'_eq : ({ Ω'_r with abs := Ω_l.abs } : State).updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d] ++ suf) = Ω'_r := by
      apply State.ext
      · intro _; rfl
      · simp only [State.updateAbsVals]; exact (habs₂.trans habs₁).symm
    rw [hΩ'_eq] at hrel_step
    exact ⟨{ Ω'_r with abs := Ω_l.abs },
      Or.inr ⟨{ Ω₁_r with abs := Ω_l.abs }, h_loan, h_borrow, ℓ, τ, v_r,
        hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs,
        (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)⟩,
      hrel_step⟩
  · let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d] ++ suf)
    have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow .bot = some Ω₁_l := hupd₁_l
    have hΩ₁_r_eq : Ω₁_r = Ω₁_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d] ++ suf) := by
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
        have hA₁_r : Ω₁_r.findAbs? A.absId = some { A with vals := pre ++ [.borrowShr ℓ_d] ++ suf } := by
          rw [hΩ₁_r_eq]
          exact State.findAbs?_updateAbsVals_self hA (pre ++ [.borrowShr ℓ_d] ++ suf)
        have hlook_abs_r : Ω₁_r.lookup (.abs A.absId idx) = (pre ++ [.borrowShr ℓ_d] ++ suf)[idx]? := by
          simp only [State.lookup, hA₁_r]
        have hlook_app := hloan_1r
        cases hu : (pre ++ [.borrowShr ℓ_d] ++ suf)[idx]? with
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
            have h_get : (pre ++ [.borrowShr ℓ_d] ++ suf)[pre.length]? = some (.borrowShr ℓ_d) := by
              have hlen : pre.length < (pre ++ [.borrowShr ℓ_d]).length := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [List.getElem?_append_left hlen]
              have hlen' : pre.length ≤ pre.length := by omega
              rw [List.getElem?_append_right hlen']
              simp
            rw [heq_idx, h_get] at hu
            injection hu with heq_u; subst heq_u
            exact not_lookup_loanMut_of_borrowShr hlook_u
          let idx_l := if idx < pre.length then idx else idx - 1
          have hu_l : (pre ++ suf)[idx_l]? = some u := by
            rw [← List.getElem?_append_singleton_ne pre suf (.borrowShr ℓ_d) idx hne_idx, hu]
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
          obtain ⟨pre', suf', hset_l, hset_r⟩ := List.set_append_singleton_ne pre suf (.borrowShr ℓ_d) u' idx hne_idx
          let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre' ++ suf')
          have hupd₂_l : Ω₁_l.update ((Hole.abs A.absId idx_l).append vh) v_r = some Ω'_l := by
            rw [hupd_abs_l, hupd_idx_l]
            simp only [Option.some.injEq, Ω'_l]
            rw [hvals, hset_l]
          have hlen_r : idx < (pre ++ [.borrowShr ℓ_d] ++ suf).length := by
            have h := List.getElem?_eq_some_iff.mp hu
            exact h.1
          simp only [State.update, hA₁_r, hlen_r, ↓reduceIte, Option.some.injEq] at hupd_abs_r
          have hΩ'_r_eq : Ω'_r = Ω'_l.updateAbsVals A.absId (pre' ++ [.borrowShr ℓ_d] ++ suf') := by
            subst hupd_abs_r
            rw [hΩ₁_r_eq, State.updateAbsVals_updateAbsVals, State.updateAbsVals_updateAbsVals]
            rw [hset_r]
          have hA'_l : Ω'_l.findAbs? A.absId = some { A with vals := pre' ++ suf' } :=
            State.findAbs?_updateAbsVals_self hA₁ (pre' ++ suf')
          have huniq'_l : Ω'_l.UniqueAbsAt A.absId := by
            unfold State.UniqueAbsAt at huniq ⊢
            rw [State.countP_absId_eq_of_update A.absId hupd₂_l,
                State.countP_absId_eq_of_update A.absId hupd₁_l']
            exact huniq
          obtain ⟨h_d, v_d, hlook_d⟩ := hloan_d
          obtain ⟨v'_d, hlook'_d⟩ := endMutBorrow_exists_loanShr_after hlook_d hbor_l hvalid hupd₁_l' hloan_1l hupd₂_l
          have hrel' := StateRel.absEndDupSharedBorrow (A := { A with vals := pre' ++ suf' })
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
              hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs_l, huniq_l⟩,
            hrel'⟩
    · have hne_loan : h_loan.absId? ≠ some A.absId := hloan_in_A
      have hne_bor : h_borrow.absId? ≠ some A.absId := by
        rw [Hole.absId?_eq_none_of_insideAbs_false hnotInAbs]; intro hc; cases hc
      have hloan_1l : Ω₁_l.lookup h_loan = some (.loanMut ℓ τ) := by
        rw [hΩ₁_r_eq] at hloan_1r
        rw [← State.lookup_updateAbsVals_ne_absId hne_loan, hloan_1r]
      obtain ⟨Ω'_l, hupd₂_l, _⟩ := State.update_lookup_self hloan_1l v_r
      have hupd₂_r' := State.update_updateAbsVals_ne_absId (vals' := pre ++ [.borrowShr ℓ_d] ++ suf) hne_loan hupd₂_l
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
      have hrel' := StateRel.absEndDupSharedBorrow hA'_l hvals ⟨h_d, v'_d, hlook'_d⟩ huniq'_l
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
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs, huniq_l⟩,
        hrel'⟩


theorem endMutBorrow_comm_absDeconstructPair
    {Ω_l Ω₁_r Ω'_r : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
    (hA : Ω_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
    (hplain₀ : v₀.hasNoLoansOrBorrows = Bool.true)
    (hplain₁ : v₁.hasNoLoansOrBorrows = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v_r : Val}
    (hloan : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h_loan = some (.loanMut ℓ τ))
    (hbor : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h_borrow = some (.borrowMut ℓ v_r))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v_r.canEndMutBor = Bool.true)
    (hupd₁ : (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).update h_borrow .bot = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v_r = some Ω'_r)
    (hsize_r : v_r.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v_r.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf))) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
  · exact endMutBorrow_comm_abs_only
      hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs rfl
      (fun x => StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq)
  · let Ω_r := Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)
    have henv : Ω_r.env = Ω_l.env := rfl
    have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
      rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
    obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
    let Ω₁_l : State := { Ω₁_r with abs := Ω_l.abs }
    have hupd₁_l' : Ω_l.update h_borrow .bot = some Ω₁_l := hupd₁_l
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
          have hne_idx₀ : idx ≠ pre.length := by
            intro heq_idx
            have h_get : (pre ++ [v₀, v₁] ++ suf)[pre.length]? = some v₀ := by
              have hlen : pre.length < (pre ++ [v₀, v₁]).length := by
                simp only [List.length_append, List.length_cons, List.length_nil]; omega
              rw [List.getElem?_append_left hlen]
              have hlen' : pre.length ≤ pre.length := by omega
              rw [List.getElem?_append_right hlen']
              simp
            rw [heq_idx, h_get] at hu
            injection hu with heq_u; subst heq_u
            exact not_lookup_loanMut_of_hasNoLoansOrBorrows hplain₀ hlook_u
          have hne_idx₁ : idx ≠ pre.length + 1 := by
            intro heq_idx
            have h_get : (pre ++ [v₀, v₁] ++ suf)[pre.length + 1]? = some v₁ := by
              have hlen : pre.length + 1 < (pre ++ [v₀, v₁]).length := by
                simp only [List.length_append, List.length_cons, List.length_nil]; omega
              rw [List.getElem?_append_left hlen]
              have hlen' : pre.length ≤ pre.length + 1 := by omega
              rw [List.getElem?_append_right hlen']
              simp
            rw [heq_idx, h_get] at hu
            injection hu with heq_u; subst heq_u
            exact not_lookup_loanMut_of_hasNoLoansOrBorrows hplain₁ hlook_u
          let idx_l := if idx < pre.length then idx else idx - 1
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
          obtain ⟨pre', suf', hset_w, hset_v⟩ := List.set_append_pair_ne pre suf (.pair v₀ v₁) v₀ v₁ u' idx hne_idx₀ hne_idx₁
          let Ω'_l := Ω₁_l.updateAbsVals A.absId (pre' ++ [.pair v₀ v₁] ++ suf')
          have hupd₂_l : Ω₁_l.update ((Hole.abs A.absId idx_l).append vh) v_r = some Ω'_l := by
            rw [hupd_abs_l, hupd_idx_l]
            simp only [Option.some.injEq, Ω'_l]
            rw [hvals, hset_w]
          have hlen_r : idx < (pre ++ [v₀, v₁] ++ suf).length := by
            have h := List.getElem?_eq_some_iff.mp hu
            exact h.1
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
          have hrel' := StateRel.absDeconstructPair (A := { A with vals := pre' ++ [.pair v₀ v₁] ++ suf' })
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
              hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs_l, huniq_l⟩,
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
      have hrel' := StateRel.absDeconstructPair hA'_l hvals hplain₀ hplain₁ huniq'_l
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
          hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l', hupd₂_l, hsize_r, hplain_abs, huniq_l⟩,
        hrel'⟩


theorem endMutBorrow_edge_step {Ω_l Ω_r Ω'_r : State}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneEndMutBorrow Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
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
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.toSymbolic hlook hplain hfresh hupd hsize hty huniq⟩
    · exact Reorg.endMutBorrow_comm_toSymbolic
        hlook hplain hfresh hupd hsize hty huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs huniq_loan
  | @anonValue Ω_l u v_anon hfreshAnon hclear =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.anonValue hfreshAnon hclear⟩
    · exact endMutBorrow_comm_anonValue
        hfreshAnon hclear hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs huniq_loan
  | @moveValue Ω_l Ω₁ h_mv v_mv u τ_mv hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    exact endMutBorrow_comm_moveValue
      ⟨hnotInBor, hnotInAbs, v_mv, Ω₁, hlook, hnoOuter, hupd, hfresh, hsize, rfl⟩ hstep
  | freshSharedBorrow hlook hfreshAnon =>
    exact endMutBorrow_comm_freshSharedBorrow hlook hfreshAnon hstep
  | clearAbs hA hempty huniq =>
    exact endMutBorrow_comm_clearAbs hA hempty huniq hstep
  | substLoan hfresh hvalid =>
    exact endMutBorrow_comm_substLoan hfresh hvalid hstep
  | @absClearValue Ω_l A v pre suf hA hplain hvals huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absClearValue hA hplain hvals huniq⟩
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
      have hupd₁_l' : Ω_l.update h_borrow .bot = some Ω₁_l := hupd₁_l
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
          hloan_perm, hbor_perm, hnotInBor, hnotInAbs, hvalid, hupd₁_perm, hupd₂_perm, hsize_r, hplain_abs_perm, huniq_perm⟩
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
      have hrel_clear := StateRel.absClearValue hA'_perm hplain (pre := A'_upd.vals) (suf := []) (v := v) (by simp [A_perm]) huniq_perm_A
      simp only [List.append_nil] at hrel_clear
      have hupd_self : (Ω'_r.updateAbsVals A.absId (A'_upd.vals ++ [v])).updateAbsVals A_perm.absId A'_upd.vals = Ω'_r := by
        rw [hA_perm_id, State.updateAbsVals_updateAbsVals]
        have hA'_upd' : Ω'_r.findAbs? A'_upd.absId = some A'_upd := by rw [hA'_id]; exact hA'_upd
        have huniq_r'' : Ω'_r.UniqueAbsAt A'_upd.absId := by rw [hA'_id]; exact huniq_r'
        have h_self := State.updateAbsVals_self_of_findAbs? hA'_upd' huniq_r''
        rwa [hA'_id] at h_self
      rw [hupd_self] at hrel_clear
      exact ⟨Ω'_l, hs_l, StateRel.trans hrel_l hrel_clear⟩
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
    · exact endMutBorrow_comm_absDeconstructPair hA hvals hplain₀ hplain₁ huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs huniq_loan
  | @absDeconstructSum Ω_l A w v τ_s pre suf hA hw hvals hplain huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absDeconstructSum hA hw hvals hplain huniq⟩
    · exact endMutBorrow_comm_absDeconstructSum hA hw hvals hplain huniq
        hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs huniq_loan
  | @absPerm Ω_l A vals' hA hperm huniq =>
    exact endMutBorrow_comm_absPerm hA hperm huniq hstep
  | @toAbs Ω_l u v_u As hlook htoAbs hnodup hfresh =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.toAbs hlook htoAbs hnodup hfresh⟩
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
        rw [State.update_erase_ne_root Ω_l .bot hne_bor, Option.map_eq_some_iff] at hupd₁_e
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
            hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs, huniq_l⟩,
          StateRel.toAbs hlook_u' htoAbs hnodup hfreshAbs'⟩
      · sorry
  | @mergeAbs Ω_l A₀ A₁ A hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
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
        have hrel_step := StateRel.mergeAbs (Ω_l := { Ω'_r with abs := Ω_l.abs }) hA₀' hA₁' hne hmerge
          (hfreshAbs := hfreshAbs) (hnoDupShr := hnoDupShr') (hnoDupMut := hnoDupMut')
        have hΩ'_eq : ((((({ Ω'_r with abs := Ω_l.abs } : State).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)) = Ω'_r := by
          apply State.ext
          · intro _; rfl
          · simp only [State.pushAbs, State.removeAbs]; exact (habs₂.trans habs₁).symm
        rw [hΩ'_eq] at hrel_step
        exact ⟨{ Ω'_r with abs := Ω_l.abs },
          Or.inr ⟨{ Ω₁_r with abs := Ω_l.abs }, h_loan, h_borrow, ℓ, τ, v_r,
            hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs,
            (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)⟩,
          hrel_step⟩
      · sorry
  | @freshMutLoan Ω_l Ω₁ h_m v_m ℓ_m τ_m u hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact endMutBorrow_comm_freshMutLoan
      ⟨hnotInShr, hnotInAbs, hfreshLoan, v_m, Ω₁, hlook, hupd, hfreshAnon, hsize, rfl⟩ hstep
  | @freshSharedLoan Ω_l Ω_r h_s v_s ℓ_s hlook hfreshLoan hupd hnotLoanShr huniq =>
    exact endMutBorrow_comm_freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hstep
  | @reborrowMutBorrow Ω_l Ω₁ h_m ℓ₀ ℓ₁ v_m τ_m u hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact endMutBorrow_comm_reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hstep
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v_sl v_keep v_fresh absId regions hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq =>
    exact endMutBorrow_comm_reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hstep
  | @absEndSharedLoan Ω_l Ω_r h_a ℓ_a v_a hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact endMutBorrow_comm_absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq hstep
  | @absEndDupSharedBorrow Ω_l A ℓ_d pre suf hA hvals hloan_d huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absEndDupSharedBorrow hA hvals hloan_d huniq⟩
    · by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · have henv : (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d] ++ suf)).env = Ω_l.env := rfl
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
        have hrel_step := StateRel.absEndDupSharedBorrow (Ω_l := { Ω'_r with abs := Ω_l.abs }) hA' hvals ⟨h_d, v'_d, hlook'_d⟩ huniq'
        have hΩ'_eq : ({ Ω'_r with abs := Ω_l.abs } : State).updateAbsVals A.absId (pre ++ [.borrowShr ℓ_d] ++ suf) = Ω'_r := by
          apply State.ext
          · intro _; rfl
          · simp only [State.updateAbsVals]; exact (habs₂.trans habs₁).symm
        rw [hΩ'_eq] at hrel_step
        exact ⟨{ Ω'_r with abs := Ω_l.abs },
          Or.inr ⟨{ Ω₁_r with abs := Ω_l.abs }, h_loan, h_borrow, ℓ, τ, v_r,
            hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs,
            (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)⟩,
          hrel_step⟩
      · sorry
  | @reborrowSharedBorrow Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ v_sb v_keep v_fresh absId regions hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq =>
    exact endMutBorrow_comm_reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hstep
  | splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    exact endMutBorrow_comm_splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq hstep

theorem Reorg.endMutBorrow_edge_holds
    {Ω_l Ω_r Ω₁_r Ω'_r : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
    (hΩ_l : Ω_l.WF)
    (hrel : StateRel Ω_l Ω_r)
    (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : Ω_r.update h_borrow .bot = some Ω₁_r)
    (hupd₂ : Ω₁_r.update h_loan v = some Ω'_r)
    (hsize : v.sizeof = τ.sizeof)
    (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true)
    (huniq_loan : h_loan.UniqueAbsIn Ω_r) :
    ∃ Ω'_l, Reorg .llbcPlus Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  have hstep : IsZeroOrOneEndMutBorrow Ω_r Ω'_r :=
    Or.inr ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq_loan⟩
  obtain ⟨Ω'_l, hstep_l, hrel'⟩ := endMutBorrow_edge_step hΩ_l hrel hstep
  exact ⟨Ω'_l, hstep_l.toReorg, hrel'⟩

end LeanDev.LLBCSharp
