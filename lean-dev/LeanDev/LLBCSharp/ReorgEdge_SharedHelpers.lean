import LeanDev.LLBCSharp.ReorgPreservation
import LeanDev.LLBCSharp.ReorgEdge_EndShrResBorrow

namespace LeanDev.LLBCSharp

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
        · have hl := hbor_1
          rw [heq, State.lookup_append hlook_s_1, Val.lookup_prepend] at hl
          cases δ <;> simp [Val.lookup] at hl
          have hsh : h_b.insideSharedValue = Bool.true := by
            rw [heq, Hole.append_prepend]; exact Hole.insideSharedValue_step_loanShr_append h_s vh'
          have hcon := Hole.insideBorrowedValue_of_insideSharedValue hsh
          rw [hnotInBor_1] at hcon; cases hcon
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

theorem Hole.uniqueAbsIn_iff_of_update {Ω Ω' : State} {h h' : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    h'.UniqueAbsIn Ω ↔ h'.UniqueAbsIn Ω' := by
  unfold UniqueAbsIn State.UniqueAbsAt
  cases habs : h'.absId? with
  | none => simp
  | some a =>
    simp only []
    rw [State.countP_absId_eq_of_update a hupd]

theorem RewriteBorrowShr.comm_expandPair
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {Ω'_₂ : State}
    (hlook : Ω₂.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω₂.FreshSym σ₀)
    (hfresh₁ : Ω₂.FreshSym σ₁)
    (_hne : σ₀ ≠ σ₁)
    (hupd : Ω₂.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₂)
    (huniq : h.UniqueAbsIn Ω₂) :
    ∃ Ω'_₁, Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₁ ∧
      RewriteBorrowShr ℓ₀ ℓ₁ Ω'_₁ Ω'_₂ ∧
      Ω₁.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
      Ω₁.FreshSym σ₀ ∧ Ω₁.FreshSym σ₁ ∧ h.UniqueAbsIn Ω₁ := by
  induction hrew generalizing Ω'_₂ with
  | refl =>
    exact ⟨Ω'_₂, hupd, .refl _, hlook, hfresh₀, hfresh₁, huniq⟩
  | @step Ω_a Ω_b h_b hprev hlook_b hupd_b huniq_b ih =>
    have hatom_sym : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowShr ℓ₁) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom_sym hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hl : (Val.borrowShr ℓ₁).lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have hl' := hlook; rw [heq, State.lookup_append hlook_b₂ vh] at hl'; exact hl'
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hl
      cases heq'
    · have hdisj' : h_b.Disjoint h := hdisj.symm
      have hlook_a : Ω_a.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd_b, hlook]
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hfresh₀_a : Ω_a.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₀
      have hfresh₁_a : Ω_a.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₁
      have huniq_a : h.UniqueAbsIn Ω_a := (Hole.uniqueAbsIn_iff_of_update hupd_b).mpr huniq
      obtain ⟨Ω'_₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        ih hlook_a hfresh₀_a hfresh₁_a hupd_a huniq_a
      refine ⟨Ω'_₁, hupd_₁, .step hrew' ?_ hc₂ (huniq_b.of_update hupd_a), hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩
      rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]

theorem RewriteBorrowShrRes.comm_expandPair
    {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {Ω'_₂ : State}
    (hlook : Ω₂.lookup h = some (.sym σ (.pair τ₀ τ₁)))
    (hfresh₀ : Ω₂.FreshSym σ₀)
    (hfresh₁ : Ω₂.FreshSym σ₁)
    (_hne : σ₀ ≠ σ₁)
    (hupd : Ω₂.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₂)
    (huniq : h.UniqueAbsIn Ω₂) :
    ∃ Ω'_₁, Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_₁ ∧
      RewriteBorrowShrRes ℓ₀ ℓ₁ Ω'_₁ Ω'_₂ ∧
      Ω₁.lookup h = some (.sym σ (.pair τ₀ τ₁)) ∧
      Ω₁.FreshSym σ₀ ∧ Ω₁.FreshSym σ₁ ∧ h.UniqueAbsIn Ω₁ := by
  induction hrew generalizing Ω'_₂ with
  | refl =>
    exact ⟨Ω'_₂, hupd, .refl _, hlook, hfresh₀, hfresh₁, huniq⟩
  | @stepShr Ω_a Ω_b h_b hprev hlook_b hupd_b huniq_b ih =>
    have hatom_sym : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowShr ℓ₁) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom_sym hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hl : (Val.borrowShr ℓ₁).lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have hl' := hlook; rw [heq, State.lookup_append hlook_b₂ vh] at hl'; exact hl'
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₁) hl
      cases heq'
    · have hdisj' : h_b.Disjoint h := hdisj.symm
      have hlook_a : Ω_a.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd_b, hlook]
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hfresh₀_a : Ω_a.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₀
      have hfresh₁_a : Ω_a.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₁
      have huniq_a : h.UniqueAbsIn Ω_a := (Hole.uniqueAbsIn_iff_of_update hupd_b).mpr huniq
      obtain ⟨Ω'_₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        ih hlook_a hfresh₀_a hfresh₁_a hupd_a huniq_a
      refine ⟨Ω'_₁, hupd_₁, .stepShr hrew' ?_ hc₂ (huniq_b.of_update hupd_a), hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩
      rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]
  | @stepRes Ω_a Ω_b h_b hprev hlook_b hupd_b huniq_b ih =>
    have hatom_sym : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
    have hlook_b₂ : Ω_b.lookup h_b = some (.borrowRes ℓ₁) := State.lookup_of_update hupd_b
    rcases Hole.trichotomy_of_lookup_isAtomic hlook hatom_sym hlook_b₂ with ⟨vh, heq⟩ | hdisj
    · have hl : (Val.borrowRes ℓ₁).lookup vh = some (.sym σ (.pair τ₀ τ₁)) := by
        have hl' := hlook; rw [heq, State.lookup_append hlook_b₂ vh] at hl'; exact hl'
      obtain ⟨_, heq'⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowRes ℓ₁) hl
      cases heq'
    · have hdisj' : h_b.Disjoint h := hdisj.symm
      have hlook_a : Ω_a.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_of_update_disjoint hdisj' hupd_b, hlook]
      obtain ⟨Ω'_a, hupd_a, _⟩ := State.update_lookup_self hlook_a (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
      obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd_b hupd_a
      rw [hupd] at hc₁; injection hc₁ with heq; subst heq
      have hfresh₀_a : Ω_a.FreshSym σ₀ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₀
      have hfresh₁_a : Ω_a.FreshSym σ₁ :=
        State.FreshSym.of_lookup_false_update hlook_b hupd_b (by simp [Val.containsSym])
          (Hole.uniqueAbsIn_iff_countP.mp huniq_b) hfresh₁
      have huniq_a : h.UniqueAbsIn Ω_a := (Hole.uniqueAbsIn_iff_of_update hupd_b).mpr huniq
      obtain ⟨Ω'_₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        ih hlook_a hfresh₀_a hfresh₁_a hupd_a huniq_a
      refine ⟨Ω'_₁, hupd_₁, .stepRes hrew' ?_ hc₂ (huniq_b.of_update hupd_a), hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩
      rw [State.lookup_of_update_disjoint hdisj hupd_a, hlook_b]

theorem State.FreshSym.of_pushAbs {Ω : State} {A : RegionAbs} {σ : SymId}
    (h : (Ω.pushAbs A).FreshSym σ) : Ω.FreshSym σ := by
  intro hcon
  apply h
  rcases hcon with ⟨id, v, hid, hv⟩ | ⟨B, hB, hBsym⟩
  · exact Or.inl ⟨id, v, hid, hv⟩
  · exact Or.inr ⟨B, by simp [State.pushAbs, hB], hBsym⟩

theorem SharedReborrowVal.containsSym_keep_iff {Ω : State} {v v_k v_f : Val}
    (h : SharedReborrowVal Ω v v_k v_f) (σ : SymId) :
    v_k.containsSym σ = v.containsSym σ := by
  induction h with
  | lit _ | borrowShr _ => rfl
  | sym _ _ _ _ => rfl
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih =>
    simpa [Val.containsSym] using ih
  | pair _ _ _ iha ihb =>
    simp only [Val.containsSym, iha, ihb]

theorem SharedReborrowVal.mono_update {Ω Ω' : State} {h : Hole} {w : Val}
    {v v_k v_f : Val} (hpart : SharedReborrowVal Ω v v_k v_f)
    (hupd : Ω.update h w = some Ω')
    (hdisj : ∀ σ : SymId, v_f.containsSym σ = Bool.true → w.containsSym σ = Bool.false) :
    SharedReborrowVal Ω' v v_k v_f := by
  induction hpart with
  | lit l => exact .lit l
  | borrowShr ℓ => exact .borrowShr ℓ
  | sym hplain hfresh hsize hty =>
    refine .sym hplain (State.FreshSym.of_update hfresh hupd ?_) hsize hty
    exact hdisj _ (by simp [Val.containsSym])
  | left τ _ ih =>
    exact .left τ (ih fun σ hc => hdisj σ (by simpa [Val.containsSym] using hc))
  | right τ _ ih =>
    exact .right τ (ih fun σ hc => hdisj σ (by simpa [Val.containsSym] using hc))
  | pair ha hb hdisj_pair iha ihb =>
    refine .pair (iha fun σ hc => hdisj σ (by simp [Val.containsSym, hc]))
                 (ihb fun σ hc => hdisj σ (by simp [Val.containsSym, hc]))
                 hdisj_pair
  | loanShr_keep _ ih =>
    exact .loanShr_keep (ih hdisj)
  | loanShr_fresh _ ih =>
    exact .loanShr_fresh (ih fun σ hc => hdisj σ (by simpa [Val.containsSym] using hc))

theorem SharedReborrowVal.expand_keep {Ω : State} {v v_k v_f v'_k : Val}
    (hpart : SharedReborrowVal Ω v v_k v_f)
    {vh_k : ValHole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
    (hlook_k : v_k.lookup vh_k = some (.sym σ (.pair τ₀ τ₁)))
    (hupd_k : v_k.update vh_k (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v'_k) :
    ∃ vh_v v',
      v.lookup vh_v = some (.sym σ (.pair τ₀ τ₁)) ∧
      v.update vh_v (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some v' ∧
      SharedReborrowVal Ω v' v'_k v_f ∧
      v'.allLoansShr = v.allLoansShr := by
  induction hpart generalizing vh_k v'_k with
  | lit l =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_lit l) hlook_k; cases heq
  | borrowShr ℓ =>
    obtain ⟨_, heq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_k; cases heq
  | @sym v_inner σ_f τ_f hplain hfresh hsize hty =>
    have hw_plain : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).isPlainVal = Bool.true := by simp [Val.isPlainVal]
    have hplain' : v'_k.isPlainVal = Bool.true := Val.isPlainVal_update hplain hw_plain hupd_k
    have hw_sz : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).sizeof = (Val.sym σ (.pair τ₀ τ₁)).sizeof := by simp [Val.sizeof, Ty.sizeof]
    have hsz_eq := Val.update_sizeof_eq hlook_k hupd_k hw_sz
    have hsz : v'_k.sizeof = τ_f.sizeof := by rw [hsz_eq, hsize]
    have hw_ty : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).ty = (Val.sym σ (.pair τ₀ τ₁)).ty := by simp [Val.ty]
    have hty_eq := Val.update_ty_eq hlook_k hupd_k hw_ty
    have hty' : v'_k.ty = τ_f := by rw [hty_eq, hty]
    have hall : v'_k.allLoansShr = v_inner.allLoansShr := by
      rw [Val.allLoansShr_eq_nil_of_isPlainVal hplain', Val.allLoansShr_eq_nil_of_isPlainVal hplain]
    exact ⟨vh_k, v'_k, hlook_k, hupd_k, .sym hplain' hfresh hsz hty', hall⟩
  | left τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k; cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k_inner, hv_upd, rfl⟩
      obtain ⟨vh_v, v'_inner, hlook_v, hupd_v, hpart', hall'⟩ := ih hlook_k hv_upd
      refine ⟨Hole.ValHole.prepend .left vh_v, .left v'_inner τ, ?_, ?_, .left τ hpart', ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
      · rw [Val.update_prepend]; simp [hupd_v]
      · simp [Val.allLoansShr, hall']
  | right τ _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k; cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k_inner, hv_upd, rfl⟩
      obtain ⟨vh_v, v'_inner, hlook_v, hupd_v, hpart', hall'⟩ := ih hlook_k hv_upd
      refine ⟨Hole.ValHole.prepend .right vh_v, .right v'_inner τ, ?_, ?_, .right τ hpart', ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
      · rw [Val.update_prepend]; simp [hupd_v]
      · simp [Val.allLoansShr, hall']
  | pair ha hb hdisj iha ihb =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k
      cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook_k <;> try contradiction
      · rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨a'_k, hv_upd, rfl⟩
        obtain ⟨vh_v, a', hlook_v, hupd_v, hpart', hall'⟩ := iha hlook_k hv_upd
        refine ⟨Hole.ValHole.prepend .fst vh_v, .pair a' _, ?_, ?_, .pair hpart' hb hdisj, ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.update_prepend]; simp [hupd_v]
        · simp [Val.allLoansShr, hall']
      · rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨b'_k, hv_upd, rfl⟩
        obtain ⟨vh_v, b', hlook_v, hupd_v, hpart', hall'⟩ := ihb hlook_k hv_upd
        refine ⟨Hole.ValHole.prepend .snd vh_v, .pair _ b', ?_, ?_, .pair ha hpart' hdisj, ?_⟩
        · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
        · rw [Val.update_prepend]; simp [hupd_v]
        · simp [Val.allLoansShr, hall']
  | loanShr_keep _ ih =>
    rcases Hole.ValHole.cases_head vh_k with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook_k
    · rw [Val.lookup_prepend] at hlook_k; cases δ₀ <;> simp [Val.lookup] at hlook_k
      rw [Val.update_prepend] at hupd_k; rcases Option.map_eq_some_iff.mp hupd_k with ⟨v'_k_inner, hv_upd, rfl⟩
      obtain ⟨vh_v, v'_inner, hlook_v, hupd_v, hpart', hall'⟩ := ih hlook_k hv_upd
      refine ⟨Hole.ValHole.prepend .loanShr vh_v, .loanShr _ v'_inner, ?_, ?_, .loanShr_keep hpart', ?_⟩
      · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
      · rw [Val.update_prepend]; simp [hupd_v]
      · simp [Val.allLoansShr, hall']
  | loanShr_fresh _ ih =>
    obtain ⟨vh_v, v'_inner, hlook_v, hupd_v, hpart', hall'⟩ := ih hlook_k hupd_k
    refine ⟨Hole.ValHole.prepend .loanShr vh_v, .loanShr _ v'_inner, ?_, ?_, .loanShr_fresh hpart', ?_⟩
    · rw [Val.lookup_prepend]; simpa [Val.lookup] using hlook_v
    · rw [Val.update_prepend]; simp [hupd_v]
    · simp [Val.allLoansShr, hall']

theorem expandPair_comm_reborrowSharedBorrow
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
    (hstep : IsZeroOrOneExpandPair
      (Ω₂.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }) Ω'_r) :
    ∃ Ω'_l, IsZeroOrOneExpandPair Ω_l Ω'_l ∧ StateRel Ω'_l Ω'_r := by
  let A : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] }
  rcases hstep with rfl | ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_r, hfresh₀_r, hfresh₁_r, hne, hupd_r, huniq_r⟩
  · exact ⟨Ω_l, Or.inl rfl, StateRel.reborrowSharedBorrow hlook hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq⟩
  · by_cases hne_abs : h.absId? = some A.absId
    · sorry
    · have hlook_2 : Ω₂.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
        rw [← State.lookup_pushAbs_of_absId?_ne hne_abs, hlook_r]
      rw [State.update_pushAbs_of_absId?_ne Ω₂ A (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) hne_abs] at hupd_r
      rcases Option.map_eq_some_iff.mp hupd_r with ⟨Ω'₂, hupd_2, rfl⟩
      have huniq_2 : h.UniqueAbsIn Ω₂ := Hole.uniqueAbsIn_of_pushAbs huniq_r
      have hfresh₀_2 : Ω₂.FreshSym σ₀ := State.FreshSym.of_pushAbs hfresh₀_r
      have hfresh₁_2 : Ω₂.FreshSym σ₁ := State.FreshSym.of_pushAbs hfresh₁_r
      obtain ⟨Ω'₁, hupd_₁, hrew', hlook_₁, hfresh₀_₁, hfresh₁_₁, huniq_₁⟩ :=
        RewriteBorrowShr.comm_expandPair hrew hlook_2 hfresh₀_2 hfresh₁_2 hne hupd_2 huniq_2
      have hlook_loan_1 : Ω₁.lookup h_loan = some (.loanShr ℓ₀ v_keep) := State.lookup_of_update hupd
      have hatom : (Val.sym σ (.pair τ₀ τ₁)).IsAtomic := Val.isAtomic_sym σ (.pair τ₀ τ₁)
      rcases Hole.trichotomy_of_lookup_isAtomic hlook_₁ hatom hlook_loan_1 with ⟨vh, heq⟩ | hdisj
      · rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
        · rw [Hole.append] at heq; subst heq
          rw [hlook_loan_1] at hlook_₁; cases hlook_₁
        · rw [heq, State.lookup_append hlook_loan_1, Val.lookup_prepend] at hlook_₁
          cases δ₀ <;> simp only [Val.lookup, Option.bind] at hlook_₁ <;> try contradiction
          obtain ⟨v'_keep, hv_upd, _⟩ := Val.update_lookup_self v_keep vh' hlook_₁ (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
          obtain ⟨vh_v, v', hlook_v, hupd_v, hpart', hall_eq⟩ := SharedReborrowVal.expand_keep hpart hlook_₁ hv_upd
          have hw_l_upd : (Val.loanShr ℓ₀ v).update (Hole.ValHole.prepend .loanShr vh_v) (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
              some (.loanShr ℓ₀ v') := by
            rw [Val.update_prepend]; simp [hupd_v]
          have hlook_l_in : Ω_l.lookup (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)) = some (.sym σ (.pair τ₀ τ₁)) := by
            rw [State.lookup_append hlook, Val.lookup_prepend]; simp [Val.lookup, hlook_v]
          obtain ⟨Ω'_l, hupd_l_v', _⟩ := State.update_lookup_self hlook (.loanShr ℓ₀ v')
          have hupd_l : Ω_l.update (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)) (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω'_l := by
            rw [State.update_append hlook (Hole.ValHole.prepend .loanShr vh_v) hw_l_upd, hupd_l_v']
          have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v') := State.lookup_of_update hupd_l_v'
          obtain ⟨Ω'_target, hupd'_loan, _⟩ := State.update_lookup_self hlook'_loan (.loanShr ℓ₀ v'_keep)
          have hw_upd : (Val.loanShr ℓ₀ v_keep).update (Hole.ValHole.prepend .loanShr vh') (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) =
              some (.loanShr ℓ₀ v'_keep) := by
            rw [Val.update_prepend]; simp [hv_upd]
          have hupd_1_eq : Ω₁.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = Ω₁.update h_loan (.loanShr ℓ₀ v'_keep) := by
            rw [heq]
            exact State.update_append hlook_loan_1 (Hole.ValHole.prepend .loanShr vh') hw_upd
          rw [hupd_1_eq] at hupd_₁
          have hupd_1_idem := State.update_idem hupd (.loanShr ℓ₀ v'_keep)
          have hupd'_l_idem := State.update_idem hupd_l_v' (.loanShr ℓ₀ v'_keep)
          have hΩ'_eq : Ω'_target = Ω'₁ := by
            rw [hupd'_l_idem, ← hupd_1_idem, hupd_₁] at hupd'_loan
            cases hupd'_loan; rfl
          subst hΩ'_eq
          have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ₁ = Bool.false := by
            simp [Val.containsLoan]
          have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
            State.FreshLoan.of_update hfreshLoan hupd_l hw_noLoan
          have hfreshAbs' : Ω'_l.FreshAbsId absId :=
            State.freshAbsId_of_update hfreshAbs hupd_l
          have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
          have huniq_l : (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)).UniqueAbsIn Ω_l := by
            have hroot_eq : (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)).root = h.root := by
              rw [Hole.root_append, heq, Hole.root_append]
            have habs_eq : (h_loan.append (Hole.ValHole.prepend .loanShr vh_v)).absId? = h.absId? := by
              simp only [Hole.absId?_eq_root_absId?, hroot_eq]
            have hu := (Hole.uniqueAbsIn_iff_of_update hupd).mpr huniq_₁
            unfold Hole.UniqueAbsIn at hu ⊢; rw [habs_eq]; exact hu
          have hfresh₀_l : Ω_l.FreshSym σ₀ :=
            State.FreshSym.of_lookup_false_update hlook hupd
              (by
                have hcon := hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
                simp only [Val.containsSym] at hcon ⊢
                rwa [← hpart.containsSym_keep_iff])
              (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁
          have hfresh₁_l : Ω_l.FreshSym σ₁ :=
            State.FreshSym.of_lookup_false_update hlook hupd
              (by
                have hcon := hfresh₁_₁.containsSym_false_of_lookup hlook_loan_1
                simp only [Val.containsSym] at hcon ⊢
                rwa [← hpart.containsSym_keep_iff])
              (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₁_₁
          have hnodupInner' : v'.allLoansShr.Nodup := by
            rw [hall_eq]; exact hnodupInner
          have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
              ∀ ℓ' ∈ v'.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
            intro Ω'_c hupd_c' ℓ' hmem
            have hsame : Ω'_l.update h_loan (.lit .unit) = Ω_l.update h_loan (.lit .unit) := by
              rw [State.update_idem hupd_l_v']
            rw [hsame] at hupd_c'
            rw [hall_eq] at hmem
            exact huniqInner Ω'_c hupd_c' ℓ' hmem
          have hpart'' : SharedReborrowVal Ω'_l v' v'_keep v_fresh :=
            hpart'.mono_update hupd_l (by
              intro σ' hc
              have hcon_A : A.containsSym σ' = Bool.true := by
                simp [A, RegionAbs.containsSym, Val.containsSym, hc]
              have hnot₀ : σ' ≠ σ₀ := by
                rintro rfl
                exact hfresh₀_r (Or.inr ⟨A, by simp [State.pushAbs, A], hcon_A⟩)
              have hnot₁ : σ' ≠ σ₁ := by
                rintro rfl
                exact hfresh₁_r (Or.inr ⟨A, by simp [State.pushAbs, A], hcon_A⟩)
              simp [Val.containsSym, beq_eq_false_iff_ne.mpr hnot₀, beq_eq_false_iff_ne.mpr hnot₁])
          exact ⟨Ω'_l,
            Or.inr ⟨h_loan.append (Hole.ValHole.prepend .loanShr vh_v), σ, σ₀, σ₁, τ₀, τ₁,
              hlook_l_in, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
            StateRel.reborrowSharedBorrow hlook'_loan hpart'' hfreshLoan' hfreshAbs' hupd'_loan hrew' hnodupInner' huniqInner' huniq'_loan⟩
      · have hdisj' : h_loan.Disjoint h := hdisj.symm
        have hlook_l : Ω_l.lookup h = some (.sym σ (.pair τ₀ τ₁)) := by
          rw [← State.lookup_of_update_disjoint hdisj' hupd, hlook_₁]
        obtain ⟨Ω'_l, hupd_l, _⟩ := State.update_lookup_self hlook_l (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁))
        obtain ⟨Ω_mid, hc₁, hc₂⟩ := State.update_comm_of_disjoint hdisj' hupd hupd_l
        rw [hupd_₁] at hc₁; injection hc₁ with heq; subst heq
        have hlook'_loan : Ω'_l.lookup h_loan = some (.loanShr ℓ₀ v) := by
          rw [State.lookup_of_update_disjoint hdisj hupd_l, hlook]
        have hw_noLoan : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoan ℓ₁ = Bool.false := by
          simp [Val.containsLoan]
        have hfreshLoan' : Ω'_l.FreshLoan ℓ₁ :=
          State.FreshLoan.of_update hfreshLoan hupd_l hw_noLoan
        have hfreshAbs' : Ω'_l.FreshAbsId absId :=
          State.freshAbsId_of_update hfreshAbs hupd_l
        have hpart' : SharedReborrowVal Ω'_l v v_keep v_fresh :=
          hpart.mono_update hupd_l (by
            intro σ' hc
            have hcon_A : A.containsSym σ' = Bool.true := by
              simp [A, RegionAbs.containsSym, Val.containsSym, hc]
            have hnot₀ : σ' ≠ σ₀ := by
              rintro rfl
              exact hfresh₀_r (Or.inr ⟨A, by simp [State.pushAbs, A], hcon_A⟩)
            have hnot₁ : σ' ≠ σ₁ := by
              rintro rfl
              exact hfresh₁_r (Or.inr ⟨A, by simp [State.pushAbs, A], hcon_A⟩)
            simp [Val.containsSym, beq_eq_false_iff_ne.mpr hnot₀, beq_eq_false_iff_ne.mpr hnot₁])
        have huniq'_loan : h_loan.UniqueAbsIn Ω'_l := huniq.of_update hupd_l
        have huniq_l : h.UniqueAbsIn Ω_l := (Hole.uniqueAbsIn_iff_of_update hupd).mpr huniq_₁
        have hfresh₀_l : Ω_l.FreshSym σ₀ :=
          State.FreshSym.of_lookup_false_update hlook hupd
            (by
              have hcon := hfresh₀_₁.containsSym_false_of_lookup hlook_loan_1
              simp only [Val.containsSym] at hcon ⊢
              rwa [← hpart.containsSym_keep_iff])
            (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₀_₁
        have hfresh₁_l : Ω_l.FreshSym σ₁ :=
          State.FreshSym.of_lookup_false_update hlook hupd
            (by
              have hcon := hfresh₁_₁.containsSym_false_of_lookup hlook_loan_1
              simp only [Val.containsSym] at hcon ⊢
              rwa [← hpart.containsSym_keep_iff])
            (Hole.uniqueAbsIn_iff_countP.mp huniq) hfresh₁_₁
        have huniqInner' : ∀ Ω'_c, Ω'_l.update h_loan (.lit .unit) = some Ω'_c →
            ∀ ℓ' ∈ v.allLoansShr, ¬ Ω'_c.containsLoanShr ℓ' ∧ ¬ Ω'_c.containsLoanMut ℓ' ∧ ¬ Ω'_c.containsBorrowMut ℓ' := by
          intro Ω'_c hupd_c' ℓ' hmem
          obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
          obtain ⟨Ω_m, hc1, hc2⟩ := State.update_comm_of_disjoint hdisj hupd_l hupd_c
          rw [hupd_c'] at hc1; injection hc1 with e; subst e
          have hno := huniqInner Ω_c hupd_c ℓ' hmem
          have hw_no_ls : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoanShr ℓ' = Bool.false := by simp [Val.containsLoanShr]
          have hw_no_lm : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsLoanMut ℓ' = Bool.false := by simp [Val.containsLoanMut]
          have hw_no_bm : (Val.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)).containsBorrowMut ℓ' = Bool.false := by simp [Val.containsBorrowMut]
          refine ⟨State.not_containsLoanShr_of_update_any hc2 hno.1 hw_no_ls,
                  State.not_containsLoanMut_of_update_any hc2 hno.2.1 hw_no_lm,
                  State.not_containsBorrowMut_of_update_any hc2 hno.2.2 hw_no_bm⟩
        exact ⟨Ω'_l,
          Or.inr ⟨h, σ, σ₀, σ₁, τ₀, τ₁, hlook_l, hfresh₀_l, hfresh₁_l, hne, hupd_l, huniq_l⟩,
          StateRel.reborrowSharedBorrow hlook'_loan hpart' hfreshLoan' hfreshAbs' hc₂ hrew' hnodupInner huniqInner' huniq'_loan⟩

end LeanDev.LLBCSharp
