/-
  Lifted `shrResBorrow_toSymbolic`: commuting a shared / reserved borrow at a `.mut`-resolved
  hole `h` with a `StateRelEnv.toSymbolic` step (possibly inside the borrowed value).
-/
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv

namespace LeanDev.LLBCSharp

theorem EvalVal.congr_isPlainVal {Ω₁ Ω₂ : State} {ρ₁ ρ₂ : HLLCEnv} {u : Val} {hv? : Option HLLC.Val}
    (hev : EvalVal Ω₁ ρ₁ u hv?) (hplain : u.isPlainVal = Bool.true)
    (hs : ∀ σ, ρ₂.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω₂ ρ₂ u hv? := by
  induction hev with
  | lit l => exact .lit l
  | sym σ τ => rw [← hs σ]; exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    exact .pair (ih₀ hplain.1) (ih₁ hplain.2)
  | left τ _ ih => exact .left τ (ih hplain)
  | right τ _ ih => exact .right τ (ih hplain)
  | borrowMut _ _ _ | loanShr _ _ _ | borrowShr _ _ _ _ | borrowRes _ _ _ _
  | bot _ | loanMut _ _ | ignored _ => cases hplain

theorem shrResBorrow_toSymbolic_env
    (isShr : Bool) {τ_bor : Ty}
    {S_l : EnvState} {Ω_r Ω'_r : State} {x_p : Var} {h h₀ : Hole} {u v_l v_r v'_r : Val}
    {σ₀ : SymId} {τ : Ty} {ℓ_r : Loan} {hv : HLLC.Val}
    (hS_l : S_l.WF)
    (hroot : h.root = .id (.var x_p))
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : S_l.Ω.lookup h₀ = some u)
    (hplain : u.isPlainVal = Bool.true)
    (hfreshSym : S_l.Ω.FreshSym σ₀)
    (hupd : S_l.Ω.update h₀ (.sym σ₀ τ) = some Ω_r)
    (heval : EvalVal S_l.Ω S_l.ρ u (some hv))
    (hsize : u.sizeof = τ.sizeof)
    (hty : u.ty = τ)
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
        (mkBor isShr ℓ_r τ_bor) { Ω := Ω'_r, ρ := S_l.ρ.set (symVar σ₀) hv } := by
  let S_r : EnvState := { Ω := Ω_r, ρ := S_l.ρ.set (symVar σ₀) hv }
  have hrel_top : StateRelEnv S_l S_r :=
    StateRelEnv.toSymbolic hlook hplain hfreshSym hupd heval hsize hty huniq
  have hS_r : S_r.WF := hrel_top.preserves_wf hS_l
  obtain ⟨v_l'', hlook_l'', href⟩ := hrel_top.lookup_refinesAtHole hroot hnotShr hlook_r
  change S_l.Ω.lookup h = some v_l'' at hlook_l''
  rw [hlook_l] at hlook_l''; injection hlook_l'' with hveq; subst hveq
  have hty_r : EqUpToRegions τ_bor v_r.ty := hty_bor.trans href.eqUpToRegions
  have hlook_sym_r : Ω_r.lookup h₀ = some (.sym σ₀ τ) := State.lookup_of_update hupd
  rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_r hlook_sym_r (Val.isAtomic_sym σ₀ τ) with
    ⟨vh, rfl⟩ | hdisj
  · obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd
    have hlook_r' : Ω_r.lookup h = some v_r' := State.lookup_of_update hΩ_upd
    rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
    rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
    · obtain ⟨w_l, rfl⟩ := Val.loanShr_of_update_eq_loanShr' (u' := .sym σ₀ τ) hv_upd rfl (by rintro _ _ ⟨⟩)
      have hupd_self_r := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r'
      rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
      have hupd_self_l := State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l
      refine ⟨.loanShr ℓ_r w_l, ℓ_r, S_l.Ω, Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l,
        fun x hv_a? hv_b? hx_l hx_r hev_l hev_r => ?_⟩
      change S_l.Ω (.var x) = none at hx_l; change Ω_r (.var x) = none at hx_r
      change EvalVal S_l.Ω S_l.ρ (mkBor isShr ℓ_r τ_bor) hv_a? at hev_l
      change EvalVal Ω_r S_r.ρ (mkBor isShr ℓ_r τ_bor) hv_b? at hev_r
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
      refine StateRelEnv.close_mkBor isShr hS_l hS_r hlook_l hlook_r' hnotAbs hnotAbs
        hty_bor hty_r hx_l hx_r hev_l hev_r ?_
        ((AgreeExceptVar.refl x hv_a? S_l.ρ).set_ne (progVar_ne_symVar x σ₀).symm hv)
      exact StateRelEnv.toSymbolic
        (S_l := { Ω := S_l.Ω.set (.var x) (mkBor isShr ℓ_r τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne, hlook])
        hplain
        (State.FreshSym.set_of_false hfreshSym (.var x) (mkBor_containsSym isShr ℓ_r τ_bor σ₀))
        (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
        (heval.congr_isPlainVal hplain fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm hv_a?)
        hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
    · have hnot_u : ∀ ℓ₀ w, u ≠ .loanShr ℓ₀ w := by
        rintro ℓ₀ w rfl; simp [Val.isPlainVal] at hplain
      have hlook_vh : v_l.lookup vh = some u := by
        rw [← State.lookup_append hlook_l vh]; exact hlook
      have hnot_l := Val.not_loanShr_of_update_non_here hlook_vh hv_upd hnot_u hnot_r
      refine finish_sharedLoan_fresh_env (S_r := S_r)
        isShr hS_l hS_r hnotAbs hnotShr hnotAbs hnotShr
        hlook_l hnot_l himm_l hlook_r' hnot_r himm_r hty_bor hty_r hfresh_r hupd_r 0 ?_
      intro ℓ hfl_l hfl_r _ Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hv_a? hv_b? hx'_l hx'_r hev_a hev_b
      change Ω'_l (.var x) = none at hx'_l; change Ω'_r_ℓ (.var x) = none at hx'_r
      change EvalVal Ω'_l S_l.ρ (mkBor isShr ℓ τ_bor) hv_a? at hev_a
      change EvalVal Ω'_r_ℓ S_r.ρ (mkBor isShr ℓ τ_bor) hv_b? at hev_b
      obtain ⟨v_r'', Ω_r_w, hv_upd', _, hlook_w, hupd_rw, hupd_w_step⟩ :=
        State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
      rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
      rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with hEq_Ω; subst hEq_Ω
      rw [hlook] at hlook_w
      have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
      have huniq_w : ((h.step .loanShr).append vh).UniqueAbsIn Ω'_l :=
        (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)
      refine StateRelEnv.close_mkBor isShr
        (hS_l.wrap_loanShr hlook_l hnot_l hfl_l hupd_ℓ_l hnotAbs hnotShr himm_l)
        (hS_r.wrap_loanShr hlook_r' hnot_r hfl_r hupd_ℓ_r hnotAbs hnotShr himm_r)
        (State.lookup_of_update hupd_ℓ_l) (State.lookup_of_update hupd_ℓ_r)
        hnotAbs hnotAbs hty_bor hty_r hx'_l hx'_r hev_a hev_b ?_
        ((AgreeExceptVar.refl x hv_a? S_l.ρ).set_ne (progVar_ne_symVar x σ₀).symm hv)
      exact StateRelEnv.toSymbolic
        (S_l := { Ω := Ω'_l.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
        hplain
        (State.FreshSym.set_of_false (hfreshSym.of_update_loanShr hlook_l hupd_ℓ_l) (.var x)
          (mkBor_containsSym isShr ℓ τ_bor σ₀))
        (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
        (heval.congr_isPlainVal hplain fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm hv_a?)
        hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w)
  · have hlook_eq : Ω_r.lookup h = S_l.Ω.lookup h := State.lookup_of_update_disjoint hdisj hupd
    refine finish_shrResBorrow_disjoint_env (S_r := S_r)
      isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq
      himm_r hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b hcases
    have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    have hfs_a : Ω_a.FreshSym σ₀ := by
      rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _, _, _⟩
      · exact hfreshSym
      · exact hfreshSym.of_update_loanShr hlook_l hupd_a
    refine StateRelEnv.close_mkBor isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs
      hty_w hty_w hx_a hx_b hev_a hev_b ?_
      ((AgreeExceptVar.refl x hv_a? S_l.ρ).set_ne (progVar_ne_symVar x σ₀).symm hv)
    exact StateRelEnv.toSymbolic
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      hplain
      (State.FreshSym.set_of_false hfs_a (.var x) (mkBor_containsSym isShr ℓ τ_bor σ₀))
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      (heval.congr_isPlainVal hplain fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm hv_a?)
      hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))

end LeanDev.LLBCSharp
