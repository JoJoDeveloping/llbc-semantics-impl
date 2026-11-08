/-
  Lifted `shrResBorrow_reborrowMutBorrow`: commuting a shared / reserved borrow at a
  `.mut`-resolved hole `h` with a `StateRelEnv.reborrowMutBorrow` step.
-/
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv

namespace LeanDev.LLBCSharp

/-- Bottom-edge helper for commuting `mkBor isShr ℓ τ_bor` at `x` with a `StateRelEnv.reborrowMutBorrow`
step (`h_m` has `.borrowMut ℓ₀ u'`, updated to `.borrowMut ℓ₁ u'` in `Ω₁_b`). Reusable for holes
inside abstractions (`UniqueAbsIn`). -/
theorem reborrowMutBorrow_bot
    (isShr : Bool) {τ_bor : Ty} {x : Var} {ℓ ℓ₀ ℓ₁ : Loan} {τ : Ty} {u₀ : Unnamed}
    {Ω_a Ω₁_b : State} {ρ_l : HLLCEnv} {h_a h_b h_m : Hole} {w_a w_b u' : Val}
    {hv? hv_a? hv_b? : Option HLLC.Val}
    (hwf_a : EnvState.WF { Ω := Ω_a, ρ := ρ_l })
    (hwf_b : EnvState.WF { Ω := Ω₁_b.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)), ρ := ρ_l.setOpt (anonVar u₀) hv? })
    (hlook_a : Ω_a.lookup h_a = some (.loanShr ℓ w_a))
    (hlook_b : (Ω₁_b.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).lookup h_b = some (.loanShr ℓ w_b))
    (huniq_a : h_a.UniqueAbsIn Ω_a)
    (huniq_b : h_b.UniqueAbsIn (Ω₁_b.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))))
    (hty_a : EqUpToRegions τ_bor w_a.ty)
    (hty_b : EqUpToRegions τ_bor w_b.ty)
    (hx_a : Ω_a (.var x) = none)
    (hx_b : (Ω₁_b.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (.var x) = none)
    (hev_a : EvalVal Ω_a ρ_l (mkBor isShr ℓ τ_bor) hv_a?)
    (hev_b : EvalVal (Ω₁_b.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) (ρ_l.setOpt (anonVar u₀) hv?) (mkBor isShr ℓ τ_bor) hv_b?)
    (hlook_m : Ω_a.lookup h_m = some (.borrowMut ℓ₀ u'))
    (hfl_m : Ω_a.FreshLoan ℓ₁)
    (hne_1ℓ : ℓ₁ ≠ ℓ)
    (hupd_m : Ω_a.update h_m (.borrowMut ℓ₁ u') = some Ω₁_b)
    (hfreshAnon_m : Ω₁_b (.unnamed u₀) = none)
    (hsize' : u'.sizeof = τ.sizeof)
    (huniq_m : h_m.UniqueAbsIn Ω_a)
    (hty' : EqUpToRegions u'.ty τ) :
    StateRelEnv
      { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_l.setOpt (progVar x) hv_a? }
      { Ω := (Ω₁_b.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).set (.var x) (mkBor isShr ℓ τ_bor),
        ρ := (ρ_l.setOpt (anonVar u₀) hv?).setOpt (progVar x) hv_b? } := by
  have hne_uv : Ident.unnamed u₀ ≠ Ident.var x := fun e => by cases e
  have hne_m := State.root_ne_id_of_lookup_of_eq_none hlook_m hx_a
  have hwf_ax := hwf_a.set_fresh_mkBor isShr hx_a
    (hwf_a.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_a huniq_a) hty_a hev_a
  have hlook_mx : (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)).lookup h_m = some (.borrowMut ℓ₀ u') := by
    rw [State.lookup_set_ne_root _ _ hne_m, hlook_m]
  obtain ⟨hv?', heval'⟩ := EvalHoleOrVal.exists_of_wf hwf_ax h_m fun _ hc =>
    containsBorrowShrRes_of_lookup hlook_mx (by simpa [Val.containsBorrowShrRes] using hc)
  have hstep := StateRelEnv.reborrowMutBorrow
    (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := ρ_l.setOpt (progVar x) hv_a? })
    hlook_mx
    (State.FreshLoan.set_of_false hfl_m (.var x) (mkBor_containsLoan isShr ℓ ℓ₁ τ_bor hne_1ℓ))
    (by rw [State.update_set_ne_root _ _ _ hne_m, hupd_m]; rfl)
    (by rw [State.set_ne _ _ hne_uv, hfreshAnon_m])
    heval' hsize' ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_m)
    (eqUpToRegions_stateValTy_iff.mpr hty')
  dsimp only [EnvState.stepTo] at hstep
  rw [State.set_set_comm Ω₁_b _ _ hne_uv.symm] at hstep
  exact StateRelEnv.close_mkBor_symBack_uniq isShr hwf_a hwf_b hlook_a hlook_b huniq_a huniq_b
    hty_a hty_b hx_a hx_b hev_a hev_b hstep
    ((AgreeSymBack.setOpt_progVar ρ_l x hv_a?).setOpt_anonVar u₀ hv? hv?')

theorem shrResBorrow_reborrowMutBorrow_env
    (isShr : Bool) {τ_bor : Ty}
    {S_l : EnvState} {Ω₁ Ω'_r : State} {x_p : Var} {h h₀ : Hole} {ℓ₀ ℓ₁ ℓ_r : Loan} {u v_l v_r v'_r : Val}
    {τ : Ty} {u₀ : Unnamed} {hv? : Option HLLC.Val}
    (hS_l : S_l.WF)
    (hroot : h.root = .id (.var x_p))
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : S_l.Ω.lookup h₀ = some (.borrowMut ℓ₀ u))
    (hfreshLoan : S_l.Ω.FreshLoan ℓ₁)
    (hupd : S_l.Ω.update h₀ (.borrowMut ℓ₁ u) = some Ω₁)
    (hfreshAnon : Ω₁ (.unnamed u₀) = none)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h₀ u hv?)
    (hsize : u.sizeof = τ.sizeof)
    (huniq : h₀.UniqueAbsIn S_l.Ω)
    (hty : EqUpToRegions (stateValTy S_l.Ω u) τ)
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (hlook_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).lookup h = some v_r)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hty_bor : EqUpToRegions τ_bor v_l.ty)
    (hloan_r : SharedLoanStep (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) v_r v'_r ℓ_r)
    (hupd_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h v'_l = some Ω'_l ∧
      ValStateRelEnv (mkBor isShr ℓ_l τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
        (mkBor isShr ℓ_r τ_bor) { Ω := Ω'_r, ρ := S_l.ρ.setOpt (anonVar u₀) hv? } := by
  let Ω_r := Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))
  let S_r : EnvState := { Ω := Ω_r, ρ := S_l.ρ.setOpt (anonVar u₀) hv? }
  have hrel_top : StateRelEnv S_l S_r :=
    StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty
  have hS_r : S_r.WF := hrel_top.preserves_wf hS_l
  obtain ⟨v_l'', hlook_l'', href⟩ := hrel_top.lookup_refinesAtHole hroot hnotShr hlook_r
  change S_l.Ω.lookup h = some v_l'' at hlook_l''
  rw [hlook_l] at hlook_l''; injection hlook_l'' with hveq; subst hveq
  have hty_r : EqUpToRegions τ_bor v_r.ty := hty_bor.trans href.eqUpToRegions
  have hu_ty : EqUpToRegions u.ty τ := eqUpToRegions_stateValTy_iff.mp hty
  have hnotAbs_u : ∀ {Ω : State} {h' : Hole}, h'.insideAbs = Bool.false → h'.UniqueAbsIn Ω :=
    fun ha => Hole.uniqueAbsIn_of_insideAbs_false ha
  have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
  have hlook₁ : Ω₁.lookup h = some v_r := by
    rwa [State.lookup_set_ne_root _ _ hne_hu] at hlook_r
  by_cases hp : h.IsPrefixOf h₀
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd
    have hlook₁' : Ω₁.lookup h = some v_r' := State.lookup_of_update hΩ_upd
    rw [hlook₁'] at hlook₁; injection hlook₁ with hveq; subst hveq
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · obtain ⟨w_l, rfl⟩ := Val.loanShr_of_update_eq_loanShr' (u' := .borrowMut ℓ₁ u) hv_upd rfl (by rintro _ _ ⟨⟩)
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
        simp [Val.containsLoan] at hc
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, S_l.Ω, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l,
        fun x hv_a? hv_b? hx_l hx_r hev_l hev_r => ?_⟩
      exact reborrowMutBorrow_bot isShr hS_l hS_r hlook_l hlook_r (hnotAbs_u hnotAbs) (hnotAbs_u hnotAbs)
        hty_bor hty_r hx_l hx_r hev_l hev_r hlook hfreshLoan hne_1r hupd hfreshAnon hsize huniq hu_ty
    · have hlook_vh : v_l.lookup vh = some (.borrowMut ℓ₀ u) := by
        rw [← State.lookup_append hlook_l vh]; exact hlook
      have hnot_l := Val.not_loanShr_of_update_non_here hlook_vh hv_upd (by rintro _ _ ⟨⟩) hnot_r
      refine finish_sharedLoan_fresh_env (S_r := S_r)
        isShr hS_l hS_r hnotAbs hnotShr hnotAbs hnotShr
        hlook_l hnot_l himm_l hlook_r hnot_r himm_r hty_bor hty_r hfresh_r hupd_r (ℓ₁ + 1) ?_
      intro ℓ hfl_l hfl_r hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hv_a? hv_b? hx'_l hx'_r hev_a hev_b
      change Ω'_l (.var x) = none at hx'_l; change Ω'_r_ℓ (.var x) = none at hx'_r
      change EvalVal Ω'_l S_l.ρ (mkBor isShr ℓ τ_bor) hv_a? at hev_a
      change EvalVal Ω'_r_ℓ S_r.ρ (mkBor isShr ℓ τ_bor) hv_b? at hev_b
      have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt hle
      obtain ⟨Ω₁_ℓ, hupd₁_ℓ, _⟩ := State.update_lookup_self hlook₁' (.loanShr ℓ v_r')
      have hupd_set_r : Ω_r.update h (.loanShr ℓ v_r') =
          some (Ω₁_ℓ.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
        rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_ℓ]; rfl
      change Ω_r.update h (.loanShr ℓ v_r') = some Ω'_r_ℓ at hupd_ℓ_r
      rw [hupd_set_r] at hupd_ℓ_r; injection hupd_ℓ_r with hEq_r; subst hEq_r
      obtain ⟨v_r'', Ω₁_w, hv_upd', _, hlook_w, hupd_1w, hupd_w_step⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
      rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
      rw [hupd₁_ℓ] at hupd_1w; injection hupd_1w with hEq_Ω; subst hEq_Ω
      rw [hlook] at hlook_w
      exact reborrowMutBorrow_bot isShr
        (hS_l.wrap_loanShr hlook_l hnot_l hfl_l hupd_ℓ_l hnotAbs hnotShr himm_l)
        (hS_r.wrap_loanShr hlook_r hnot_r hfl_r hupd_set_r hnotAbs hnotShr himm_r)
        (State.lookup_of_update hupd_ℓ_l) (State.lookup_of_update hupd_set_r)
        (hnotAbs_u hnotAbs) (hnotAbs_u hnotAbs) hty_bor hty_r hx'_l hx'_r hev_a hev_b
        hlook_w (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l) hne_1ℓ
        hupd_w_step (by rw [State.update_apply_ne_root hupd₁_ℓ hne_hu, hfreshAnon])
        hsize ((huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)) hu_ty
  · by_cases hp₀ : h₀.IsPrefixOf h
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
      have hvh_ne : vh ≠ .here := fun e => hp (by subst e; exact Hole.isPrefixOf_refl _)
      obtain ⟨δ₀, vh', rfl⟩ : ∃ δ₀ vh', vh = Hole.ValHole.prepend δ₀ vh' := by
        rcases Hole.ValHole.cases_head vh with rfl | hh
        · exact False.elim (hvh_ne rfl)
        · exact hh
      have hlook_l_vh : (Val.borrowMut ℓ₀ u).lookup (Hole.ValHole.prepend δ₀ vh') = some v_l := by
        rw [← State.lookup_append hlook]; exact hlook_l
      rw [Val.lookup_prepend] at hlook_l_vh
      cases δ₀ <;> simp [Val.lookup] at hlook_l_vh
      have hlook₁_h₀ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ u) := State.lookup_of_update hupd
      have hlook₁_vh : (Val.borrowMut ℓ₁ u).lookup (Hole.ValHole.prepend .borrowMut vh') = some v_r := by
        rw [← State.lookup_append hlook₁_h₀]; exact hlook₁
      rw [Val.lookup_prepend] at hlook₁_vh
      simp [Val.lookup] at hlook₁_vh
      have hv_eq : v_l = v_r := by rw [hlook_l_vh] at hlook₁_vh; exact Option.some.inj hlook₁_vh
      subst hv_eq
      rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
      · have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r
        rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
        have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
        have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
          subst e
          have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
          simp [Val.containsLoan] at hc
        refine ⟨.loanShr ℓ_r w_r, ℓ_r, S_l.Ω, Or.inl ⟨w_r, rfl, rfl⟩, hupd_self_l,
          fun x hv_a? hv_b? hx_l hx_r hev_l hev_r => ?_⟩
        exact reborrowMutBorrow_bot isShr hS_l hS_r hlook_l hlook_r (hnotAbs_u hnotAbs) (hnotAbs_u hnotAbs)
          hty_bor hty_r hx_l hx_r hev_l hev_r hlook hfreshLoan hne_1r hupd hfreshAnon hsize huniq hu_ty
      · refine finish_sharedLoan_fresh_env (S_r := S_r)
          isShr hS_l hS_r hnotAbs hnotShr hnotAbs hnotShr
          hlook_l hnot_r himm_l hlook_r hnot_r himm_r hty_bor hty_r hfresh_r hupd_r (ℓ₁ + 1) ?_
        intro ℓ hfl_l hfl_r hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hv_a? hv_b? hx'_l hx'_r hev_a hev_b
        change Ω'_l (.var x) = none at hx'_l; change Ω'_r_ℓ (.var x) = none at hx'_r
        change EvalVal Ω'_l S_l.ρ (mkBor isShr ℓ τ_bor) hv_a? at hev_a
        change EvalVal Ω'_r_ℓ S_r.ρ (mkBor isShr ℓ τ_bor) hv_b? at hev_b
        have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt hle
        obtain ⟨u', hu'_upd, _⟩ := Val.update_lookup_self u vh' hlook_l_vh (.loanShr ℓ v_l)
        have hu'_sz : u'.sizeof = τ.sizeof :=
          (Val.update_sizeof_eq hlook_l_vh hu'_upd rfl).trans hsize
        have hu'_ty : EqUpToRegions u'.ty τ :=
          (Val.update_ty_eqUpToRegions hlook_l_vh hu'_upd (.refl _)).trans hu_ty
        have hlook_step_l : S_l.Ω.lookup (h₀.step .borrowMut) = some u := by simp [State.lookup, hlook]
        have hlook_step₁ : Ω₁.lookup (h₀.step .borrowMut) = some u := by simp [State.lookup, hlook₁_h₀]
        have hupd_l_eq : S_l.Ω.update h₀ (.borrowMut ℓ₀ u') = some Ω'_l := by
          rw [Hole.append_prepend, State.update_append hlook_step_l vh' hu'_upd] at hupd_ℓ_l
          simpa [State.update, hlook] using hupd_ℓ_l
        obtain ⟨Ω₁_ℓ, hupd₁_ℓ, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ v_l)
        have hupd_set_r : Ω_r.update (h₀.append (Hole.ValHole.prepend .borrowMut vh')) (.loanShr ℓ v_l) =
            some (Ω₁_ℓ.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
          rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_ℓ]; rfl
        change Ω_r.update (h₀.append (Hole.ValHole.prepend .borrowMut vh')) (.loanShr ℓ v_l) = some Ω'_r_ℓ at hupd_ℓ_r
        rw [hupd_set_r] at hupd_ℓ_r; injection hupd_ℓ_r with hEq_r; subst hEq_r
        have hupd₁_eq : Ω'_l.update h₀ (.borrowMut ℓ₁ u') = some Ω₁_ℓ := by
          rw [Hole.append_prepend, State.update_append hlook_step₁ vh' hu'_upd] at hupd₁_ℓ
          simp only [State.update, hlook₁_h₀] at hupd₁_ℓ
          rw [State.update_idem hupd_l_eq, ← State.update_idem hupd]
          exact hupd₁_ℓ
        exact reborrowMutBorrow_bot isShr
          (hS_l.wrap_loanShr hlook_l hnot_r hfl_l hupd_ℓ_l hnotAbs hnotShr himm_l)
          (hS_r.wrap_loanShr hlook_r hnot_r hfl_r hupd_set_r hnotAbs hnotShr himm_r)
          (State.lookup_of_update hupd_ℓ_l) (State.lookup_of_update hupd_set_r)
          (hnotAbs_u hnotAbs) (hnotAbs_u hnotAbs) hty_bor hty_r hx'_l hx'_r hev_a hev_b
          (State.lookup_of_update hupd_l_eq)
          (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l) hne_1ℓ
          hupd₁_eq (by rw [State.update_apply_ne_root hupd₁_ℓ hne_hu, hfreshAnon])
          hu'_sz (huniq.of_update hupd_ℓ_l) hu'_ty
    · have hdisj : h₀.Disjoint h := ⟨hp₀, hp⟩
      have hlook_eq : Ω_r.lookup h = S_l.Ω.lookup h := by
        rw [State.lookup_set_ne_root _ _ hne_hu, State.lookup_of_update_disjoint hdisj hupd]
      refine finish_shrResBorrow_disjoint_env (S_r := S_r)
        isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq
        himm_r hty_bor hloan_r hupd_r (ℓ₁ + 1) ?_
      intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b hcases
      obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ w)
      have hupd_set_b : Ω_r.update h (.loanShr ℓ w) =
          some (Ω₁_b.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
        rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_b]; rfl
      change Ω_r.update h (.loanShr ℓ w) = some Ω_b at hupd_b
      rw [hupd_set_b] at hupd_b; injection hupd_b with hEq_b; subst hEq_b
      have hlook_a_h₀ : Ω_a.lookup h₀ = some (.borrowMut ℓ₀ u) := by
        rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
      obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
      rw [hupd₁_b] at h₂; injection h₂ with hEq; subst hEq
      have hfl_a : Ω_a.FreshLoan ℓ₁ := by
        rcases hcases with ⟨rfl, _⟩ | ⟨rfl, hle, _, _⟩
        · exact hfreshLoan
        · exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l (Nat.ne_of_lt hle) hupd_a
      have hne_1ℓ : ℓ₁ ≠ ℓ := fun e => by
        subst e
        have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_a hlook_a
        simp [Val.containsLoan] at hc
      exact reborrowMutBorrow_bot isShr hwf_a hwf_b hlook_a hlook_b
        (hnotAbs_u hnotAbs) (hnotAbs_u hnotAbs) hty_w hty_w hx_a hx_b hev_a hev_b
        hlook_a_h₀ hfl_a hne_1ℓ h₁ (by rw [State.update_apply_ne_root hupd₁_b hne_hu, hfreshAnon])
        hsize (huniq.of_update hupd_a) hu_ty

end LeanDev.LLBCSharp
