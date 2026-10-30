import LeanDev.LLBCSharp.ReorgPreservation

namespace LeanDev.LLBCSharp

theorem IsEndMutBorrowStep.toReorg {ℓ : Loan} {Ω Ω' : State}
    (h : IsEndMutBorrowStep ℓ Ω Ω') : Reorg .llbcPlus Ω Ω' := by
  obtain ⟨h_loan, h_borrow, τ, v, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩ := h
  exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq

theorem IsEndMutBorrowStep.toZeroOrOne {ℓ : Loan} {Ω Ω' : State}
    (h : IsEndMutBorrowStep ℓ Ω Ω') : IsZeroOrOneEndMutBorrow Ω Ω' := by
  obtain ⟨h_loan, h_borrow, τ, v, Ω₁, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩ := h
  exact Or.inr ⟨Ω₁, h_loan, h_borrow, ℓ, τ, v, hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize, hplain_abs, huniq⟩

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
    · by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · exact endMutBorrow_comm_abs_only
          hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs rfl
          (fun x => StateRel.absClearValue hA hplain hvals huniq)
      · sorry
  | @absDeconstructPair Ω_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
    · by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · exact endMutBorrow_comm_abs_only
          hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs rfl
          (fun x => StateRel.absDeconstructPair hA hvals hplain₀ hplain₁ huniq)
      · sorry
  | @absDeconstructSum Ω_l A w v τ_s pre suf hA hw hvals hplain huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absDeconstructSum hA hw hvals hplain huniq⟩
    · by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · exact endMutBorrow_comm_abs_only
          hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs rfl
          (fun x => StateRel.absDeconstructSum hA hw hvals hplain huniq)
      · sorry
  | @absPerm Ω_l A vals' hA hperm huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absPerm hA hperm huniq⟩
    · by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · exact endMutBorrow_comm_abs_only
          hloan hbor hnotInBor hnotInAbs hloanNotAbs hvalid hupd₁ hupd₂ hsize_r hplain_abs rfl
          (fun x => StateRel.absPerm hA hperm huniq)
      · sorry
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
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq⟩
    · by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · sorry
      · sorry
  | @reborrowMutBorrow Ω_l Ω₁ h_m ℓ₀ ℓ₁ v_m τ_m u hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq⟩
    · by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · sorry
      · sorry
  | @reborrowSharedLoan Ω_l Ω₁ Ω₂ h_loan ℓ₀ ℓ₁ v_sl v_keep v_fresh absId regions hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan', h_borrow, ℓ, τ, v_r,
      hloan', hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq⟩
    · by_cases hloanNotAbs : h_loan'.insideAbs = Bool.false
      · sorry
      · sorry
  | @absEndSharedLoan Ω_l Ω_r h_a ℓ_a v_a hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan, h_borrow, ℓ, τ, v_r,
      hloan, hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq⟩
    · by_cases hloanNotAbs : h_loan.insideAbs = Bool.false
      · obtain ⟨hu_l, henv⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := Ω_l) rfl hinAbs hupd
        have hloan_l : Ω_l.lookup h_loan = some (.loanMut ℓ τ) := by
          rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hloanNotAbs, hloan]
        have hbor_l : Ω_l.lookup h_borrow = some (.borrowMut ℓ v_r) := by
          rw [← State.lookup_eq_of_env_eq_not_insideAbs henv hnotInAbs, hbor]
        obtain ⟨hupd₁_l, habs₁⟩ := State.update_of_env_eq_not_insideAbs henv hnotInAbs hupd₁
        obtain ⟨hupd₂_l, habs₂⟩ :=
          State.update_of_env_eq_not_insideAbs (Ω₁ := Ω₁_r) (Ω₂ := { Ω₁_r with abs := Ω_l.abs }) rfl hloanNotAbs hupd₂
        have hlook' : ({ Ω'_r with abs := Ω_l.abs } : State).lookup h_a = some (.loanShr ℓ_a v_a) := by
          rw [State.lookup_eq_of_abs_eq_insideAbs (Ω₁ := { Ω'_r with abs := Ω_l.abs }) (Ω₂ := Ω_l) rfl hinAbs, hlook]
        obtain ⟨hu', _⟩ := State.update_of_abs_eq_insideAbs (Ω₁ := Ω_l) (Ω₂ := { Ω'_r with abs := Ω_l.abs }) rfl hinAbs hupd
        have hΩ'_eq : ({ Ω'_r with abs := Ω_l.abs } : State).update h_a v_a = some Ω'_r := by
          rw [State.with_abs_eq_self (habs₂.trans habs₁).symm] at hu'; exact hu'
        have hlook_vr : Ω_l.lookup (.step h_borrow .borrowMut) = some v_r := by simp [State.lookup, hbor_l]
        have hvr_no : v_r.containsBorrowShrRes ℓ_a = Bool.false :=
          Val.containsBorrowShrRes_false_of_lookup_not hlook_vr hnoBor
        have hnoBor_1 := State.not_containsBorrowShrRes_of_update_any hupd₁_l hnoBor rfl
        have hnoBor' := State.not_containsBorrowShrRes_of_update_any hupd₂_l hnoBor_1 hvr_no
        have hlook_vr_r : Ω_r.lookup (.step h_borrow .borrowMut) = some v_r := by simp [State.lookup, hbor]
        have hvr_no_loan : v_r.containsLoan ℓ_a = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook_vr_r
        have hfresh₁ := State.FreshLoan.of_update hfreshLoan hupd₁ rfl
        have hfresh' := State.FreshLoan.of_update hfresh₁ hupd₂ hvr_no_loan
        have hrel_step := StateRel.absEndSharedLoan (Ω_l := { Ω'_r with abs := Ω_l.abs })
          hinAbs hlook' hnoBor' hΩ'_eq (hfreshLoan := hfresh') (huniq := huniq)
        exact ⟨{ Ω'_r with abs := Ω_l.abs },
          Or.inr ⟨{ Ω₁_r with abs := Ω_l.abs }, h_loan, h_borrow, ℓ, τ, v_r,
            hloan_l, hbor_l, hnotInBor, hnotInAbs, hvalid, hupd₁_l, hupd₂_l, hsize_r, hplain_abs,
            (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)⟩,
          hrel_step⟩
      · sorry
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
    rcases hstep with rfl | ⟨Ω₁_r, h_loan', h_borrow, ℓ, τ, v_r,
      hloan', hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq⟩
    · by_cases hloanNotAbs : h_loan'.insideAbs = Bool.false
      · sorry
      · sorry
  | @splitSharedLoan Ω_l Ω₁ Ω_r h_loan ℓ₀ ℓ₁ v_spl hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq =>
    rcases hstep with rfl | ⟨Ω₁_r, h_loan', h_borrow, ℓ, τ, v_r,
      hloan', hbor, hnotInBor, hnotInAbs, hvalid, hupd₁, hupd₂, hsize_r, hplain_abs, huniq_loan⟩
    · exact ⟨Ω_l, Or.inl rfl, StateRel.splitSharedLoan hinShr hlook hfreshLoan hupd hnoInner hnoOuter hrew huniq⟩
    · by_cases hloanNotAbs : h_loan'.insideAbs = Bool.false
      · sorry
      · sorry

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
