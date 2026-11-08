/-
  Lifted `shrResBorrow_reborrowSharedLoan`: commuting a shared / reserved borrow at a
  `.mut`-resolved hole `h` with a `StateRelEnv.reborrowSharedLoan` step.
-/
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv

namespace LeanDev.LLBCSharp

theorem shrResBorrow_reborrowSharedLoan_pos_env
    (isShr : Bool) {τ_bor : Ty}
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ Ω'_r : State} {h h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {w v_keep v_fresh v_l v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId}
    {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hpos : h_loan.Disjoint h ∨ (h.IsPrefixOf h_loan ∧ h ≠ h_loan))
    (hnotNew : h.absId? ≠ some absId)
    (huniq_l : h.UniqueAbsIn S_l.Ω)
    (huniq_r : h.UniqueAbsIn (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }))
    (hne_step_l : (∀ ℓ' y, v_l ≠ .loanShr ℓ' y) → ∀ h', h ≠ .step h' .loanShr)
    (hne_step_r : (∀ ℓ' y, v_r ≠ .loanShr ℓ' y) → ∀ h', h ≠ .step h' .loanShr)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ w))
    (hpart : SharedReborrowVal S_l.Ω w v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan w hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : w.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (hlook_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h = some v_r)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hty_bor : EqUpToRegions τ_bor v_l.ty)
    (hty_r : EqUpToRegions τ_bor v_r.ty)
    (hloan_r : SharedLoanStep (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h v'_l = some Ω'_l ∧
      ValStateRelEnv (mkBor isShr ℓ_l τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
        (mkBor isShr ℓ_r τ_bor)
        { Ω := Ω'_r,
          ρ := (bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))) } := by
  have hf₀ : S_l.Ω.findSharedLoanVal? ℓ₀ = some w :=
    hS_l.findSharedLoanVal?_of_lookup_loanShr_uniq hlook huniq
  obtain ⟨hv_w, hev_w⟩ := hS_l.evalVal_of_findSharedLoanVal? hf₀
  cases EvalHoleOrVal.of_evalVal_some hev_w heval
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
  let ρ_r : HLLCEnv := (bindValSymsOptEnv v_fresh (some hv_w) S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))
  let S_r : EnvState := { Ω := Ω₃.pushAbs A_new, ρ := ρ_r }
  have hrel_top : StateRelEnv S_l S_r :=
    StateRelEnv.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  have hS_r : S_r.WF := hrel_top.preserves_wf hS_l
  have hne_abs : h.absId? ≠ some A_new.absId := by simpa [A_new] using hnotNew
  have hlook₃_h : Ω₃.lookup h = some v_r := by
    rwa [State.lookup_pushAbs_of_absId?_ne hne_abs] at hlook_r
  have h1_info : ∃ v₁, Ω₁.lookup h = some v₁ ∧ v₁.outerLoanShr? = v_l.outerLoanShr? := by
    rcases hpos with hdisj | ⟨hp, hne⟩
    · exact ⟨v_l, by rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l], rfl⟩
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
      · exact False.elim (hne rfl)
      · obtain ⟨v₁, hv₁, hΩ₁⟩ := State.update_append_inv hlook_l (Hole.ValHole.prepend δ₀ vh') hupd
        exact ⟨v₁, State.lookup_of_update hΩ₁, Val.outerLoanShr?_of_update_prepend hv₁⟩
  obtain ⟨v₁, hlook₁, hout₁⟩ := h1_info
  obtain ⟨v₂, hlook₂', hout₂⟩ := hrew.lookup_outerLoanShr?_eq hlook₁
  obtain ⟨v₃, hlook₃', hout₃⟩ := hrewSplits.lookup_outerLoanShr?_eq hlook₂'
  rw [hlook₃'] at hlook₃_h; injection hlook₃_h with hveq; subst hveq
  have hout : v₃.outerLoanShr? = v_l.outerLoanShr? := hout₃.trans (hout₂.trans hout₁)
  rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · cases v_l with
    | loanShr ℓ_l w_l =>
      simp only [Val.outerLoanShr?, Option.some.injEq] at hout; subst hout
      have hupd_self_r := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_r
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l
      have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, S_l.Ω, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l,
        fun x hv_a? hv_b? hx_l hx_r hev_l hev_r => ?_⟩
      change S_l.Ω (.var x) = none at hx_l
      change S_r.Ω (.var x) = none at hx_r
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
      have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
      have hlook_set : (S_l.Ω.set (.var x) (mkBor isShr ℓ_r τ_bor)).lookup h_loan = some (.loanShr ℓ₀ w) := by
        rw [State.lookup_set_ne_root _ _ hne, hlook]
      have hpart_set : SharedReborrowVal (S_l.Ω.set (.var x) (mkBor isShr ℓ_r τ_bor)) w v_keep v_fresh splits :=
        hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl
      have hupd_set : (S_l.Ω.set (.var x) (mkBor isShr ℓ_r τ_bor)).update h_loan (.loanShr ℓ₁ v_fresh) =
          some (Ω₁.set (.var x) (mkBor isShr ℓ_r τ_bor)) := by
        rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl
      have hnoLS_set : ¬ (Ω₁.set (.var x) (mkBor isShr ℓ_r τ_bor)).containsLoanShr ℓ₀ :=
        State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) (by cases isShr <;> rfl)
      have hrew_set := hrew.set_ne_root hx₁ (mkBor isShr ℓ_r τ_bor)
      have hnoMixed_set : (S_l.Ω.set (.var x) (mkBor isShr ℓ_r τ_bor)).NoMixedLoans :=
        hS_l.wf_Ω.noMixedLoans.set_of_no_loans (.var x)
          (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl)
      have hstep := StateRelEnv.reborrowSharedLoan
        (S_l := { Ω := S_l.Ω.set (.var x) (mkBor isShr ℓ_r τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        (regions := regions)
        hlook_set hpart_set
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (mkBor_containsLoan isShr ℓ_r ℓ₁ τ_bor hne_1r))
        (hfreshAbs.set (.var x) (mkBor isShr ℓ_r τ_bor))
        hupd_set hnoLS_set hrew_set
        (evalHoleOrVal_set_mkBor_of_evalVal isShr hS_l hx_l hev_w h_loan)
        (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set
          hlook_set hpart_set hupd_set hnoLS_set hrew_set))
        hnodupInner
        (fun Ω_c' hupd_c' ℓ' hmem' => by
          obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
          rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
          injection hupd_c' with hEq; subst hEq
          obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
          exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
            State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
            State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩)
        ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
        (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
          (mkBor_containsLoan isShr ℓ_r p.snd τ_bor (fun e => by
            subst e
            have hc := Val.not_containsLoan_of_lookup_freshLoan (hfreshSplits p hp) hlook_l
            simp [Val.containsLoan] at hc)))
        hneSplits
        hnodupSplits
        (hrewSplits.set_ne_root hx₂ (mkBor isShr ℓ_r τ_bor))
      dsimp only [EnvState.stepTo] at hstep
      rw [← State.set_pushAbs_comm] at hstep
      exact StateRelEnv.close_mkBor_uniq isShr hS_l hS_r hlook_l hlook_r huniq_l huniq_r
        hty_bor hty_r hx_l hx_r hev_l hev_r hstep
        (agreeExceptVar_reborrow_env x hv_a? v_fresh (some hv_w) absId S_l.ρ)
    | _ => simp [Val.outerLoanShr?] at hout
  · have hnot_l : ∀ ℓ' y, v_l ≠ .loanShr ℓ' y := by
      rintro ℓ' y rfl
      cases v₃ with
      | loanShr ℓ'' y'' => exact hnot_r ℓ'' y'' rfl
      | _ => simp [Val.outerLoanShr?] at hout
    refine finish_sharedLoan_fresh_uniq_env (S_r := S_r) isShr hS_l hS_r
      huniq_l (hne_step_l hnot_l) huniq_r (hne_step_r hnot_r)
      hlook_l hnot_l himm_l hlook_r hnot_r himm_r hty_bor hty_r hfresh_r hupd_r
      (max (max (ℓ₀ + 1) (ℓ₁ + 1)) (List.maxSnd splits)) ?_
    intro ℓ hfl_l hfl_r hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hv_a? hv_b? hx'_l hx'_r hev_l hev_r
    change Ω'_l (.var x) = none at hx'_l
    change Ω'_r_ℓ (.var x) = none at hx'_r
    have hwf'_l : EnvState.WF { Ω := Ω'_l, ρ := S_l.ρ } :=
      hS_l.wrap_loanShr_uniq hlook_l hnot_l hfl_l hupd_ℓ_l huniq_l (hne_step_l hnot_l) himm_l
    have hwf'_r : EnvState.WF { Ω := Ω'_r_ℓ, ρ := ρ_r } :=
      hS_r.wrap_loanShr_uniq hlook_r hnot_r hfl_r hupd_ℓ_r huniq_r (hne_step_r hnot_r) himm_r
    have hev_w' : EvalVal Ω'_l S_l.ρ w (some hv_w) :=
      evalVal_frame_wrap_loanShr hS_l hwf'_l hlook_l hupd_ℓ_l huniq_l hfl_l hf₀ hev_w
    have hne_0ℓ : ℓ₀ ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hle)))
    have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hle)))
    have hmax_splits : List.maxSnd splits ≤ ℓ := Nat.le_trans (Nat.le_max_right _ _) hle
    have hne_mem : ∀ ℓ' ∈ w.allLoansShr, ℓ' ≠ ℓ := by
      intro ℓ' hmem heq; subst heq
      have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_l hlook
      simp [Val.containsLoan, Val.containsLoan_true_of_mem_allLoansShr hmem] at hc
    have hreloc : ∃ h_loan' Ω₁_w,
        h_loan'.UniqueAbsIn Ω'_l ∧
        Ω'_l.lookup h_loan' = some (.loanShr ℓ₀ w) ∧
        Ω'_l.update h_loan' (.loanShr ℓ₁ v_fresh) = some Ω₁_w ∧
        Ω₁.update h (.loanShr ℓ v₁) = some Ω₁_w ∧
        (∀ Ω_c', Ω'_l.update h_loan' (.lit .unit) = some Ω_c' →
          ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c'.containsLoanShr ℓ' ∧ ¬ Ω_c'.containsLoanMut ℓ' ∧ ¬ Ω_c'.containsBorrowMut ℓ') := by
      rcases hpos with hdisj | ⟨hp, _⟩
      · obtain ⟨Ω₁_w, _, hlook_w, hupd_1w, hupd_w_step⟩ :=
          State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd
        rw [hlook] at hlook_w
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        obtain ⟨Ω_c_w, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
          State.wrapLoanShr_disjoint_lookup_update ℓ hdisj hlook_l hupd_ℓ_l hupd_c
        refine ⟨h_loan, Ω₁_w, huniq.of_update hupd_ℓ_l, hlook_w, hupd_w_step, ?_, ?_⟩
        · have hv_eq : v₁ = v_l := by
            rw [State.lookup_of_update_disjoint hdisj hupd, hlook_l] at hlook₁
            exact (Option.some.inj hlook₁).symm
          rwa [hv_eq]
        · intro Ω_c' hc' ℓ' hmem'
          rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
          obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
          exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct (hne_mem ℓ' hmem') hupd_cw,
            State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
            State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        obtain ⟨v₁', Ω₁_w, _, hlook₁', hlook_w, hupd_1w, hupd_w_step⟩ :=
          State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
        rw [hlook₁] at hlook₁'; injection hlook₁' with heqv; subst heqv
        rw [hlook] at hlook_w
        obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
        obtain ⟨_, Ω_c_w, _, hlook_ct, _, hupd_cw, hupd_wc⟩ :=
          State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd_c
        refine ⟨(h.step .loanShr).append vh, Ω₁_w,
          (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl),
          hlook_w, hupd_w_step, hupd_1w, ?_⟩
        intro Ω_c' hc' ℓ' hmem'
        rw [hupd_wc] at hc'; injection hc' with hEq; subst hEq
        obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
        exact ⟨State.not_containsLoanShr_of_update_loanShr_ne h₁ hlook_ct (hne_mem ℓ' hmem') hupd_cw,
          State.not_containsLoanMut_of_update_loanShr h₂ hlook_ct hupd_cw,
          State.not_containsBorrowMut_of_update_loanShr h₃ hlook_ct hupd_cw⟩
    obtain ⟨h_loan', Ω₁_w, huniq', hlook_w, hupd_w_step, hupd_1w, huniqInner'⟩ := hreloc
    obtain ⟨v₂', Ω₂_w, hlook₂'', hupd_2w, hrew_w⟩ := hrew.of_wrapLoanShr hlook₁ hupd_1w
    rw [hlook₂'] at hlook₂''; injection hlook₂'' with heqv; subst heqv
    obtain ⟨v₃', Ω₃_w, hlook₃'', hupd_3w, hrewSplits_w⟩ := hrewSplits.of_wrapLoanShr hlook₂' hupd_2w
    rw [hlook₃'] at hlook₃''; injection hlook₃'' with heqv; subst heqv
    have hlook_ℓ_r := State.lookup_of_update hupd_ℓ_r
    have huniq'_r := huniq_r.of_update hupd_ℓ_r
    rw [State.update_pushAbs_of_absId?_ne Ω₃ A_new _ hne_abs, hupd_3w] at hupd_ℓ_r
    dsimp only [Option.map] at hupd_ℓ_r
    injection hupd_ℓ_r with heqΩ; subst heqΩ
    have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
    have hx₁_w : Ω₁_w (.var x) = none := (State.update_eq_none_iff hlook_w hupd_w_step (.var x)).mpr hx'_l
    have hx₂_w : Ω₂_w (.var x) = none := (hrew_w.eq_none_iff (.var x)).mp hx₁_w
    have hlook_set : (Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor)).lookup h_loan' = some (.loanShr ℓ₀ w) := by
      rw [State.lookup_set_ne_root _ _ hne_w, hlook_w]
    have hpart_set : SharedReborrowVal (Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor)) w v_keep v_fresh splits :=
      (hpart.of_update_loanShr hlook_l hupd_ℓ_l).set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl
    have hupd_set : (Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor)).update h_loan' (.loanShr ℓ₁ v_fresh) =
        some (Ω₁_w.set (.var x) (mkBor isShr ℓ τ_bor)) := by
      rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl
    have hnoLS_set : ¬ (Ω₁_w.set (.var x) (mkBor isShr ℓ τ_bor)).containsLoanShr ℓ₀ :=
      State.not_containsLoanShr_set_of_false
        (State.not_containsLoanShr_of_update_loanShr_ne hnoLoanShr hlook₁ hne_0ℓ hupd_1w)
        (.var x) (by cases isShr <;> rfl)
    have hrew_set := hrew_w.set_ne_root hx₁_w (mkBor isShr ℓ τ_bor)
    have hnoMixed_set : (Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor)).NoMixedLoans :=
      hwf'_l.wf_Ω.noMixedLoans.set_of_no_loans (.var x)
        (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl)
    have hstep := StateRelEnv.reborrowSharedLoan
      (S_l := { Ω := Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      (regions := regions)
      hlook_set hpart_set
      (State.FreshLoan.set_of_false
        (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
        (.var x) (mkBor_containsLoan isShr ℓ ℓ₁ τ_bor hne_1ℓ))
      ((hfreshAbs.of_update_priv hupd_ℓ_l).set (.var x) (mkBor isShr ℓ τ_bor))
      hupd_set hnoLS_set hrew_set
      (evalHoleOrVal_set_mkBor_of_evalVal isShr hwf'_l hx'_l hev_w' h_loan')
      (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set
        hlook_set hpart_set hupd_set hnoLS_set hrew_set))
      hnodupInner
      (fun Ω_c' hupd_c' ℓ' hmem' => by
        obtain ⟨Ω_c_w, hupd_cw, _⟩ := State.update_lookup_self hlook_w (.lit .unit)
        rw [State.update_set_ne_root _ _ _ hne_w, hupd_cw] at hupd_c'
        injection hupd_c' with hEq; subst hEq
        obtain ⟨h₁, h₂, h₃⟩ := huniqInner' Ω_c_w hupd_cw ℓ' hmem'
        exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
          State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
          State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩)
      ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq')
      (fun p hp => State.FreshLoan.set_of_false
        (State.freshLoan_of_update_loanShr_ne (hfreshSplits p hp) hlook_l
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.lt_maxSnd hp) hmax_splits)) hupd_ℓ_l)
        (.var x) (mkBor_containsLoan isShr ℓ p.snd τ_bor (Nat.ne_of_lt (Nat.lt_of_lt_of_le (List.lt_maxSnd hp) hmax_splits))))
      hneSplits
      hnodupSplits
      (hrewSplits_w.set_ne_root hx₂_w (mkBor isShr ℓ τ_bor))
    dsimp only [EnvState.stepTo] at hstep
    rw [← State.set_pushAbs_comm] at hstep
    exact StateRelEnv.close_mkBor_uniq isShr hwf'_l hwf'_r
      (State.lookup_of_update hupd_ℓ_l) hlook_ℓ_r
      (huniq_l.of_update hupd_ℓ_l) huniq'_r
      hty_bor hty_r hx'_l hx'_r hev_l hev_r hstep
      (agreeExceptVar_reborrow_env x hv_a? v_fresh (some hv_w) absId S_l.ρ)

theorem shrResBorrow_reborrowSharedLoan_env
    (isShr : Bool) {τ_bor : Ty}
    {S_l : EnvState} {Ω₁ Ω₂ Ω₃ Ω'_r : State} {x_p : Var} {h h_loan : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan}
    {w v_keep v_fresh v_l v_r v'_r : Val} {splits : List (Loan × Loan)} {absId : AbsId}
    {regions : List RegionVar} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hroot : h.root = .id (.var x_p))
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : S_l.Ω.lookup h_loan = some (.loanShr ℓ₀ w))
    (hpart : SharedReborrowVal S_l.Ω w v_keep v_fresh splits)
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hfreshAbs : S_l.Ω.FreshAbsId absId)
    (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
    (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan w hv?)
    (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀))
    (hnodupInner : w.allLoansShr.Nodup)
    (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
      ∀ ℓ' ∈ w.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ')
    (huniq : h_loan.UniqueAbsIn S_l.Ω)
    (hfreshSplits : ∀ p ∈ splits, S_l.Ω.FreshLoan p.2)
    (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁)
    (hnodupSplits : (splits.map Prod.snd).Nodup)
    (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃)
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (hlook_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).lookup h = some v_r)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hty_bor : EqUpToRegions τ_bor v_l.ty)
    (hloan_r : SharedLoanStep (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }) v_r v'_r ℓ_r)
    (hupd_r : (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h v'_l = some Ω'_l ∧
      ValStateRelEnv (mkBor isShr ℓ_l τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
        (mkBor isShr ℓ_r τ_bor)
        { Ω := Ω'_r,
          ρ := (bindValSymsOptEnv v_fresh hv? S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))) } := by
  have hf₀ : S_l.Ω.findSharedLoanVal? ℓ₀ = some w :=
    hS_l.findSharedLoanVal?_of_lookup_loanShr_uniq hlook huniq
  obtain ⟨hv_w, hev_w⟩ := hS_l.evalVal_of_findSharedLoanVal? hf₀
  cases EvalHoleOrVal.of_evalVal_some hev_w heval
  let A_new : RegionAbs := { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] }
  let ρ_r : HLLCEnv := (bindValSymsOptEnv v_fresh (some hv_w) S_l.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))
  let S_r : EnvState := { Ω := Ω₃.pushAbs A_new, ρ := ρ_r }
  have hrel_top : StateRelEnv S_l S_r :=
    StateRelEnv.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  have hS_r : S_r.WF := hrel_top.preserves_wf hS_l
  obtain ⟨v_l'', hlook_l'', href⟩ := hrel_top.lookup_refinesAtHole hroot hnotShr hlook_r
  change S_l.Ω.lookup h = some v_l'' at hlook_l''
  rw [hlook_l] at hlook_l''; injection hlook_l'' with hveq; subst hveq
  have hty_r : EqUpToRegions τ_bor v_r.ty := hty_bor.trans href.eqUpToRegions
  by_cases hp₀ : h_loan.IsPrefixOf h
  · have heq := Hole.not_strict_prefix_of_loanShr_not_insideSharedValue hlook hlook_l hnotShr hp₀
    subst heq
    rw [hlook] at hlook_l; injection hlook_l with hveq; subst hveq
    have hlook₃_h : Ω₃.lookup h_loan = some v_r := by
      rwa [State.lookup_pushAbs_of_not_insideAbs_env Ω₃ A_new hnotAbs] at hlook_r
    have hlook₁_h : Ω₁.lookup h_loan = some (.loanShr ℓ₁ v_fresh) := State.lookup_of_update hupd
    obtain ⟨v_mid, hlook_mid, hout_mid⟩ := hrew.lookup_outerLoanShr?_eq hlook₁_h
    obtain ⟨v₃, hlook₃', hout₃⟩ := hrewSplits.lookup_outerLoanShr?_eq hlook_mid
    rw [hlook₃'] at hlook₃_h; injection hlook₃_h with hveq; subst hveq
    have hout₂ : v₃.outerLoanShr? = (Val.loanShr ℓ₁ v_fresh).outerLoanShr? := hout₃.trans hout_mid
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, _, _⟩
    · simp only [Val.outerLoanShr?, Option.some.injEq] at hout₂; subst hout₂
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook
      have hne_0r : ℓ₀ ≠ ℓ_r := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ₀ w, ℓ₀, S_l.Ω, Or.inl ⟨w, rfl, rfl⟩, hupd_self_l,
        fun x hv_a? hv_b? hx_l hx_r hev_l hev_r => ?_⟩
      change S_l.Ω (.var x) = none at hx_l
      change S_r.Ω (.var x) = none at hx_r
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
      have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
      have hrew₁ := hrew.set_ne_root hx₁ (mkBor isShr ℓ₀ τ_bor)
      have hrew_full : RewriteBorrowShrRes ℓ₀ ℓ_r (Ω₁.set (.var x) (mkBor isShr ℓ₀ τ_bor)) (Ω₂.set (.var x) (mkBor isShr ℓ_r τ_bor)) :=
        .step_mkBor isShr hrew₁ (h := .id (.var x))
          (State.set_self Ω₂ (.var x) (mkBor isShr ℓ₀ τ_bor))
          (by simp [State.update, State.set_set_self])
          trivial
      have hlook_set : (S_l.Ω.set (.var x) (mkBor isShr ℓ₀ τ_bor)).lookup h_loan = some (.loanShr ℓ₀ w) := by
        rw [State.lookup_set_ne_root _ _ hne, hlook]
      have hpart_set : SharedReborrowVal (S_l.Ω.set (.var x) (mkBor isShr ℓ₀ τ_bor)) w v_keep v_fresh splits :=
        hpart.set_of_not_containsSym_fresh (.var x) fun _ _ => by cases isShr <;> rfl
      have hupd_set : (S_l.Ω.set (.var x) (mkBor isShr ℓ₀ τ_bor)).update h_loan (.loanShr ℓ_r v_fresh) =
          some (Ω₁.set (.var x) (mkBor isShr ℓ₀ τ_bor)) := by
        rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl
      have hnoLS_set : ¬ (Ω₁.set (.var x) (mkBor isShr ℓ₀ τ_bor)).containsLoanShr ℓ₀ :=
        State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) (by cases isShr <;> rfl)
      have hnoMixed_set : (S_l.Ω.set (.var x) (mkBor isShr ℓ₀ τ_bor)).NoMixedLoans :=
        hS_l.wf_Ω.noMixedLoans.set_of_no_loans (.var x)
          (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl) (fun _ => by cases isShr <;> rfl)
      have hstep := StateRelEnv.reborrowSharedLoan
        (S_l := { Ω := S_l.Ω.set (.var x) (mkBor isShr ℓ₀ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        (regions := regions)
        hlook_set hpart_set
        (State.FreshLoan.set_of_false hfreshLoan (.var x) (mkBor_containsLoan isShr ℓ₀ ℓ_r τ_bor hne_0r.symm))
        (hfreshAbs.set (.var x) (mkBor isShr ℓ₀ τ_bor))
        hupd_set hnoLS_set hrew_full
        (evalHoleOrVal_set_mkBor_of_evalVal isShr hS_l hx_l hev_w h_loan)
        (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set
          hlook_set hpart_set hupd_set hnoLS_set hrew_full))
        hnodupInner
        (fun Ω_c' hupd_c' ℓ' hmem' => by
          obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
          rw [State.update_set_ne_root _ _ _ hne, hupd_c] at hupd_c'
          injection hupd_c' with hEq; subst hEq
          obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
          exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (by cases isShr <;> rfl),
            State.not_containsLoanMut_set_of_false h₂ (.var x) (by cases isShr <;> rfl),
            State.not_containsBorrowMut_set_of_false h₃ (.var x) (by cases isShr <;> rfl)⟩)
        ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
        (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
          (mkBor_containsLoan isShr ℓ₀ p.snd τ_bor (fun e => by
            subst e
            have hc := Val.not_containsLoan_of_lookup_freshLoan (hfreshSplits p hp) hlook
            simp [Val.containsLoan] at hc)))
        hneSplits
        hnodupSplits
        (hrewSplits.set_ne_root hx₂ (mkBor isShr ℓ_r τ_bor))
      dsimp only [EnvState.stepTo] at hstep
      rw [← State.set_pushAbs_comm] at hstep
      exact hstep.close_except_var
        (hS_l.set_fresh_mkBor isShr hx_l (hS_l.findSharedLoanVal?_of_lookup_loanShr hlook hnotAbs) hty_bor hev_l)
        (hS_r.set_fresh_mkBor isShr hx_r (hS_r.findSharedLoanVal?_of_lookup_loanShr hlook_r hnotAbs) hty_r hev_r)
        (agreeExceptVar_reborrow_env x hv_a? v_fresh (some hv_w) absId S_l.ρ)
    · cases v₃ with
      | loanShr ℓ' y' => exact False.elim (hnot_r ℓ' y' rfl)
      | _ => simp [Val.outerLoanShr?] at hout₂
  · have hpos : h_loan.Disjoint h ∨ (h.IsPrefixOf h_loan ∧ h ≠ h_loan) := by
      by_cases hp : h.IsPrefixOf h_loan
      · by_cases heq : h = h_loan
        · subst heq; exact False.elim (hp₀ (Hole.isPrefixOf_refl _))
        · exact Or.inr ⟨hp, heq⟩
      · exact Or.inl ⟨hp₀, hp⟩
    have hnotNew : h.absId? ≠ some absId := by
      intro e; rw [Hole.absId?_eq_none_of_insideAbs_false hnotAbs] at e; cases e
    exact shrResBorrow_reborrowSharedLoan_pos_env isShr hS_l hpos hnotNew
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
      (fun _ => Hole.ne_step_loanShr_of_not_insideSharedValue hnotShr)
      (fun _ => Hole.ne_step_loanShr_of_not_insideSharedValue hnotShr)
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut
      hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
      hlook_l hlook_r himm_l himm_r hty_bor hty_r hloan_r hupd_r

end LeanDev.LLBCSharp
