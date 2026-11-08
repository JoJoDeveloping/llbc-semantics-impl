/-
  Lifted `shrResBorrow_borrowCongr`: commuting a shared / reserved borrow at a `.mut`-resolved
  hole `h` with a `StateRelEnv.borrowCongr` step (possibly inside the borrowed value).
-/
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv

namespace LeanDev.LLBCSharp

theorem shrResBorrow_borrowCongr_env
    (isShr : Bool) {τ_bor : Ty}
    {S_l : EnvState} {Ω_r Ω'_r : State} {x_p : Var} {h h₀ : Hole} {v₁ v₂ v_l v_r v'_r : Val}
    {ℓ₀ ℓ_r : Loan} {τ₁ τ₂ : Ty}
    (hS_l : S_l.WF)
    (hroot : h.root = .id (.var x_p))
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hvars : (v₁ = .borrowShr ℓ₀ τ₁ ∧ v₂ = .borrowShr ℓ₀ τ₂) ∨
             (v₁ = .borrowRes ℓ₀ τ₁ ∧ v₂ = .borrowRes ℓ₀ τ₂))
    (hlook : S_l.Ω.lookup h₀ = some v₁)
    (hupd : S_l.Ω.update h₀ v₂ = some Ω_r)
    (hty : EqUpToRegions τ₁ τ₂)
    (huniq : h₀.UniqueAbsIn S_l.Ω)
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (hlook_r : Ω_r.lookup h = some v_r)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hty_bor : EqUpToRegions τ_bor v_l.ty)
    (hloan_r : SharedLoanStep Ω_r v_r v'_r ℓ_r)
    (hupd_r : Ω_r.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h v'_l = some Ω'_l ∧
      ValStateRelEnv (mkBor isShr ℓ_l τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
        (mkBor isShr ℓ_r τ_bor) { Ω := Ω'_r, ρ := S_l.ρ } := by
  have hrel_top : StateRelEnv S_l { Ω := Ω_r, ρ := S_l.ρ } :=
    StateRelEnv.borrowCongr hvars hlook hupd hty huniq
  have hS_r : EnvState.WF { Ω := Ω_r, ρ := S_l.ρ } := hrel_top.preserves_wf hS_l
  obtain ⟨v_l'', hlook_l'', href⟩ := hrel_top.lookup_refinesAtHole hroot hnotShr hlook_r
  change S_l.Ω.lookup h = some v_l'' at hlook_l''
  rw [hlook_l] at hlook_l''; injection hlook_l'' with hveq; subst hveq
  have hty_r : EqUpToRegions τ_bor v_r.ty := hty_bor.trans href.eqUpToRegions
  have hatom_v₂ : v₂.IsAtomic := by
    rcases hvars with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Val.isAtomic_borrowShr ℓ₀
    · exact Val.isAtomic_borrowRes ℓ₀
  have hnot_v₁ : ∀ ℓ' w, v₁ ≠ .loanShr ℓ' w := by
    rcases hvars with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rintro _ _ ⟨⟩
  have hnot_v₂ : ∀ ℓ' w, v₂ ≠ .loanShr ℓ' w := by
    rcases hvars with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rintro _ _ ⟨⟩
  have hlook_v₂_r : Ω_r.lookup h₀ = some v₂ := State.lookup_of_update hupd
  rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_r hlook_v₂_r hatom_v₂ with
    ⟨vh, rfl⟩ | hdisj
  · obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd
    have hlook_r' : Ω_r.lookup h = some v_r' := State.lookup_of_update hΩ_upd
    rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · obtain ⟨w_l, rfl⟩ := Val.loanShr_of_update_eq_loanShr' hv_upd rfl hnot_v₂
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r'
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, S_l.Ω, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l,
        fun x hv_a? hv_b? hx_l hx_r hev_l hev_r => ?_⟩
      change S_l.Ω (.var x) = none at hx_l; change Ω_r (.var x) = none at hx_r
      change EvalVal S_l.Ω S_l.ρ (mkBor isShr ℓ_r τ_bor) hv_a? at hev_l
      change EvalVal Ω_r S_l.ρ (mkBor isShr ℓ_r τ_bor) hv_b? at hev_r
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      refine StateRelEnv.close_mkBor_same_ρ isShr hS_l hS_r hlook_l hlook_r' hnotAbs hnotAbs
        hty_bor hty_r hx_l hx_r hev_l hev_r ?_
      exact StateRelEnv.borrowCongr
        (S_l := { Ω := S_l.Ω.set (.var x) (mkBor isShr ℓ_r τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        hvars
        (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne, hlook])
        (by dsimp only [EnvState.update]; rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
        hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    · have hlook_vh : v_l.lookup vh = some v₁ := by
        rw [← State.lookup_append hlook_l vh]; exact hlook
      have hnot_l := Val.not_loanShr_of_update_non_here hlook_vh hv_upd hnot_v₁ hnot_r
      refine finish_sharedLoan_fresh_env (S_r := { Ω := Ω_r, ρ := S_l.ρ })
        isShr hS_l hS_r hnotAbs hnotShr hnotAbs hnotShr
        hlook_l hnot_l himm_l hlook_r' hnot_r himm_r hty_bor hty_r hfresh_r hupd_r 0 ?_
      intro ℓ hfl_l hfl_r _ Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hv_a? hv_b? hx'_l hx'_r hev_a hev_b
      change Ω'_l (.var x) = none at hx'_l; change Ω'_r_ℓ (.var x) = none at hx'_r
      change EvalVal Ω'_l S_l.ρ (mkBor isShr ℓ τ_bor) hv_a? at hev_a
      change EvalVal Ω'_r_ℓ S_l.ρ (mkBor isShr ℓ τ_bor) hv_b? at hev_b
      obtain ⟨v_r'', Ω_r_w, hv_upd', _, hlook_w, hupd_rw, hupd_w_step⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
      rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
      rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with hEq_Ω; subst hEq_Ω
      rw [hlook] at hlook_w
      have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
      have huniq_w : ((h.step .loanShr).append vh).UniqueAbsIn Ω'_l :=
        (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)
      refine StateRelEnv.close_mkBor_same_ρ isShr
        (hS_l.wrap_loanShr hlook_l hnot_l hfl_l hupd_ℓ_l hnotAbs hnotShr himm_l)
        (hS_r.wrap_loanShr hlook_r' hnot_r hfl_r hupd_ℓ_r hnotAbs hnotShr himm_r)
        (State.lookup_of_update hupd_ℓ_l) (State.lookup_of_update hupd_ℓ_r)
        hnotAbs hnotAbs hty_bor hty_r hx'_l hx'_r hev_a hev_b ?_
      exact StateRelEnv.borrowCongr
        (S_l := { Ω := Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        hvars
        (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
        (by dsimp only [EnvState.update]; rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
        hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w)
  · have hlook_eq : Ω_r.lookup h = S_l.Ω.lookup h := State.lookup_of_update_disjoint hdisj hupd
    refine finish_shrResBorrow_disjoint_env (S_r := { Ω := Ω_r, ρ := S_l.ρ })
      isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq
      himm_r hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b _
    have hlook_a_h₀ : Ω_a.lookup h₀ = some v₁ := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    refine StateRelEnv.close_mkBor_same_ρ isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs
      hty_w hty_w hx_a hx_b hev_a hev_b ?_
    exact StateRelEnv.borrowCongr
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      hvars
      (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      (by dsimp only [EnvState.update]; rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))

end LeanDev.LLBCSharp
