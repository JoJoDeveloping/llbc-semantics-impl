import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv.Main
import LeanDev.LLBCSharp.Reborrow.LoanInsideStep

open Std

namespace LeanDev.LLBCSharp

theorem Val.ImmValRel.canTakeImmBor_of_right_true {R} {v_l v_r : Val} (hrel : Val.ImmValRel R v_l v_r) (h : v_r.canTakeImmBor = Bool.true) : v_l.canTakeImmBor = Bool.true := by
  induction hrel with
  | lit _ => rfl
  | bot _ _ _ => contradiction
  | loanMut _ _ _ _ => contradiction
  | sym _ _ _ hplain _ _ => exact Val.canTakeImmBor_of_isPlainVal hplain
  | ignored _ _ _ => contradiction
  | borrowRes _ _ _ => contradiction
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.canTakeImmBor, Bool.and_eq_true] at h ⊢
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut _ ih => exact ih h
  | loanShr_l _ ih => exact ih h
  | loanShr_r _ ih => exact ih h
  | borrowShr _ _ => rfl

private theorem State.abs_map_absId_of_update_priv {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  induction h generalizing w with
  | id i =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; rfl
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hf : Ω.findAbs? absId with
    | none => simp [hf] at hupd
    | some A =>
      simp only [hf] at hupd
      split at hupd
      · injection hupd with hEq; subst hEq
        simp only [State.updateAbsVals, List.map_map]
        refine List.map_congr_left fun B _ => ?_
        by_cases hb : B.absId = absId <;> simp [hb]
      · simp at hupd
  | step h' δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (cases hl : Ω.lookup h' with
       | none => simp [hl] at hupd
       | some u =>
         cases u <;> simp only [hl] at hupd <;> try contradiction
         exact ih hupd)

theorem valStateRelEnv_mkBor_of_envEquiv (isShr : Bool) {Ω Ω' : State} {ρ₀ ρ₁ : HLLCEnv}
    {h_w : Hole} {ℓ : Loan} {w : Val} {τ_bor : Ty}
    (hwf₀ : EnvState.WF { Ω := Ω', ρ := ρ₀ })
    (hwf₁ : EnvState.WF { Ω := Ω', ρ := ρ₁ })
    (hlook_w : Ω'.lookup h_w = some (.loanShr ℓ w))
    (huniq_w : h_w.UniqueAbsIn Ω')
    (hty_w : EqUpToRegions τ_bor w.ty)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ∃ hv, ρ₀.lookup? (symVar σ) = some hv ∧ ρ₁.lookup? (symVar σ) = some hv)
    (habs : ∀ A ∈ Ω.abs, ∃ x₀ b₀ x₁ b₁,
      ρ₀.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
      ρ₁.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧
      ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁))
    (hsym_imp : ∀ σ, ¬ Ω'.FreshSym σ → ¬ Ω.FreshSym σ)
    (habs_eq : Ω'.abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId) :
    ValStateRelEnv (mkBor isShr ℓ τ_bor) { Ω := Ω', ρ := ρ₀ } (mkBor isShr ℓ τ_bor) { Ω := Ω', ρ := ρ₁ } := by
  intro x hv_a? hv_b? hx_a hx_b hev_a hev_b
  change Ω' (.var x) = none at hx_a hx_b
  change EvalVal Ω' ρ₀ (mkBor isShr ℓ τ_bor) hv_a? at hev_a
  change EvalVal Ω' ρ₁ (mkBor isShr ℓ τ_bor) hv_b? at hev_b
  have hfind := hwf₀.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_w huniq_w
  have hwf₀' := hwf₀.set_fresh_mkBor isShr hx_a hfind hty_w hev_a
  have hwf₁' := hwf₁.set_fresh_mkBor isShr hx_b hfind hty_w hev_b
  refine StateRelEnv.of_wf_sym_abs rfl hwf₀' hwf₁' (fun σ hnot => ?_) (fun B hB f₀ f₁ hf₀ hf₁ => ?_)
  · dsimp only [EnvState.stepTo] at hnot ⊢
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm,
        HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
    have hnot' : ¬ Ω'.FreshSym σ := fun hf => hnot fun hc => by
      rcases EnvState.containsSym_set hc with hc | hΩ'
      · rw [mkBor_containsSym] at hc; cases hc
      · exact hf hΩ'
    obtain ⟨hv, h₀, h₁⟩ := hsym σ (hsym_imp σ hnot')
    rw [h₀, h₁]
  · dsimp only [EnvState.stepTo] at hB hf₀ hf₁ ⊢
    rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x B.absId).symm] at hf₀ hf₁
    rw [State.set_abs] at hB
    have hmem_id : B.absId ∈ Ω.abs.map RegionAbs.absId := habs_eq ▸ List.mem_map_of_mem hB
    obtain ⟨B₀, hB₀, hid_eq⟩ := List.mem_map.mp hmem_id
    obtain ⟨x₀, b₀, x₁, b₁, g₀, g₁, hcl⟩ := habs B₀ hB₀
    rw [hid_eq] at g₀ g₁
    rw [g₀] at hf₀; rw [g₁] at hf₁
    injection hf₀ with e₀; injection hf₁ with e₁; subst e₀; subst e₁
    exact hcl




theorem ResolvePlaceIn.of_immStepRel {R : Loan → Loan → Prop} {Ω_l Ω_r : State}
    (hstep : State.ImmStepRel R Ω_l Ω_r)
    {p : Place} {h_r : Hole} {v_r : Val}
    (hp_r : ResolvePlaceIn Ω_r .imm p h_r)
    (hlook_r : Ω_r.lookup h_r = some v_r) :
    ∃ h_l v_l,
      ResolvePlaceIn Ω_l .imm p h_l ∧
      Ω_l.lookup h_l = some v_l ∧
      Val.ImmValRel R v_l v_r := by
  induction h_r generalizing v_r with
  | id _ | abs _ _ =>
    cases hp_r with
    | sub hres_r =>
      obtain ⟨h_l, v_l, hres_l, hlook_l, hrel_v⟩ := hres_r.of_immStepRel hstep hlook_r
      exact ⟨h_l, v_l, .sub hres_l, hlook_l, hrel_v⟩
  | step h₀_r s ih =>
    cases hp_r with
    | sub hres_r =>
      obtain ⟨h_l, v_l, hres_l, hlook_l, hrel_v⟩ := hres_r.of_immStepRel hstep hlook_r
      exact ⟨h_l, v_l, .sub hres_l, hlook_l, hrel_v⟩
    | sharedLoan hp₀_r hlook₀_r =>
      simp only [State.lookup, hlook₀_r, Option.some.injEq] at hlook_r
      subst hlook_r
      obtain ⟨h₀_l, w_l, hp₀_l, hlook₀_l, hrel₀⟩ := ih hp₀_r hlook₀_r
      exact ResolvePlaceIn.strip_loanShr_of_immValRel hp₀_l hlook₀_l hrel₀ rfl

theorem finish_sharedBorrow_deref_step {R : Loan → Loan → Prop} {S_l S_r : EnvState}
    {p' : Place} {h_bor_r h_r : Hole} {ℓ_r : Loan} {τ_bor_r : Ty} {w_r : Val}
    (hS_l : S_l.WF) (hS_r : S_r.WF)
    (hstep : State.ImmStepRel R S_l.Ω S_r.Ω)
    (hp_bor_r : ResolvePlaceIn S_r.Ω .imm p' h_bor_r)
    (hlook_bor_r : S_r.Ω.lookup h_bor_r = some (.borrowShr ℓ_r τ_bor_r))
    (hlook_loan_r : S_r.Ω.lookup h_r = some (.loanShr ℓ_r w_r))
    (himm_r : (Val.loanShr ℓ_r w_r).canTakeImmBor = Bool.true)
    (hphase1 : ∀ {x : Var} {ℓ_l : Loan} {τ_bor : Ty} {hv_l? : Option HLLC.Val},
      S_l.Ω (.var x) = none →
      S_r.Ω (.var x) = none →
      ValCopyLoanRel R (.borrowShr ℓ_l τ_bor) (.borrowShr ℓ_r τ_bor) →
      (∀ ℓ' w', S_l.Ω.findSharedLoanVal? ℓ' = some w' →
        (S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor)).findSharedLoanVal? ℓ' = some w') →
      AgreeExceptVar x hv_l? S_l.ρ (S_l.ρ.setOpt (progVar x) hv_l?) →
      ∃ ρ_res,
        StateRelEnv { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? }
                    { Ω := S_r.Ω.set (.var x) (.borrowShr ℓ_r τ_bor), ρ := ρ_res } ∧
        AgreeExceptVar x hv_l? S_r.ρ ρ_res) :
    ∃ h_bor_l τ_bor_l h_l ℓ_l w_l,
      ResolvePlaceIn S_l.Ω .imm p' h_bor_l ∧
      S_l.Ω.lookup h_bor_l = some (.borrowShr ℓ_l τ_bor_l) ∧
      S_l.Ω.lookup h_l = some (.loanShr ℓ_l w_l) ∧
      (Val.loanShr ℓ_l w_l).canTakeImmBor = Bool.true ∧
      ValStateRelEnv (.borrowShr ℓ_l w_l.ty) S_l (.borrowShr ℓ_r w_r.ty) S_r := by
  obtain ⟨h₀_l, u_l, hp₀_l, hlook₀_l, hrel₀⟩ :=
    ResolvePlaceIn.of_immStepRel hstep hp_bor_r hlook_bor_r
  obtain ⟨h_bor_l, ℓ_l, τ_bor_l, hp_bor_l, hlook_bor_l, hR, _⟩ :=
    ResolvePlaceIn.strip_borrowShr_of_immValRel hp₀_l hlook₀_l hrel₀ rfl
  obtain ⟨h_l, w_l, hlook_loan_l, hrel_w⟩ := hstep.2 hR hlook_loan_r
  have himm_l : (Val.loanShr ℓ_l w_l).canTakeImmBor = Bool.true :=
    Val.ImmValRel.canTakeImmBor_of_right_true (.loanShr_l (.loanShr_r hrel_w)) himm_r
  have hty_w : EqUpToRegions w_l.ty w_r.ty :=
    Val.ImmValRel.eqUpToRegions_of_canTakeImmBor hrel_w himm_r
  have huniq_l : h_l.UniqueAbsIn S_l.Ω := hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_l
  have huniq_r : h_r.UniqueAbsIn S_r.Ω := hS_r.wf_Ω.allUniqueAbs.uniqueAbsIn h_r
  refine ⟨h_bor_l, τ_bor_l, h_l, ℓ_l, w_l, hp_bor_l, hlook_bor_l, hlook_loan_l, himm_l,
    ValStateRelEnv.mkBor_congr true ?_ hS_r hlook_loan_r huniq_r hty_w (.refl _) hty_w⟩
  intro x hv_l? hv_r? hx_l hx_r hev_l hev_r
  have hf_set : ∀ ℓ' w', S_l.Ω.findSharedLoanVal? ℓ' = some w' →
      (S_l.Ω.set (.var x) (.borrowShr ℓ_l w_l.ty)).findSharedLoanVal? ℓ' = some w' :=
    fun ℓ' _ hf => (State.findSharedLoanVal?_set_mkBor true ℓ_l w_l.ty hS_l.uniqueLoanShr hx_l ℓ').symm ▸ hf
  obtain ⟨ρ_res, hrel_step, hag_res⟩ :=
    hphase1 hx_l hx_r (.borrowShr w_l.ty hR) hf_set (AgreeExceptVar.refl x hv_l? S_l.ρ)
  exact hrel_step.close_except_var
    (hS_l.set_fresh_mkBor true hx_l (hS_l.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_loan_l huniq_l) (.refl _) hev_l)
    (hS_r.set_fresh_mkBor true hx_r (hS_r.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_loan_r huniq_r) hty_w hev_r)
    hag_res

theorem sharedBorrow_deref_preserves
    {S_l S_r : EnvState} {p' : Place} {h_bor_r h_r : Hole} {ℓ_r : Loan} {τ_bor_r : Ty} {w_r : Val}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hp_bor_r : ResolvePlaceIn S_r.Ω .imm p' h_bor_r)
    (hlook_bor_r : S_r.Ω.lookup h_bor_r = some (.borrowShr ℓ_r τ_bor_r))
    (hlook_loan_r : S_r.Ω.lookup h_r = some (.loanShr ℓ_r w_r))
    (himm_r : (Val.loanShr ℓ_r w_r).canTakeImmBor = Bool.true) :
    ∃ h_bor_l τ_bor_l h_l ℓ_l w_l,
      ResolvePlaceIn S_l.Ω .imm p' h_bor_l ∧
      S_l.Ω.lookup h_bor_l = some (.borrowShr ℓ_l τ_bor_l) ∧
      S_l.Ω.lookup h_l = some (.loanShr ℓ_l w_l) ∧
      (Val.loanShr ℓ_l w_l).canTakeImmBor = Bool.true ∧
      ValStateRelEnv (.borrowShr ℓ_l w_l.ty) S_l (.borrowShr ℓ_r w_r.ty) S_r := by
  have hne_uv : ∀ {x : Var} (u₀ : Unnamed), Ident.unnamed u₀ ≠ .var x :=
    fun _ h => Ident.noConfusion h
  induction hrel generalizing h_bor_r τ_bor_r h_r ℓ_r w_r with
  | refl S =>
    exact ⟨h_bor_r, τ_bor_r, h_r, ℓ_r, w_r, hp_bor_r, hlook_bor_r, hlook_loan_r, himm_r,
      ValStateRelEnv.refl _ _⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    have hS_r := (StateRelEnv.envEquiv hsym habs hlive htmp).preserves_wf hS_l
    exact ⟨h_bor_r, τ_bor_r, h_r, ℓ_r, w_r, hp_bor_r, hlook_bor_r, hlook_loan_r, himm_r,
      valStateRelEnv_mkBor_of_envEquiv true hS_l hS_r hlook_loan_r
        (hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_r) (.refl _) hsym habs (fun _ h => h) rfl⟩
  | @trans S_l S_mid S_r hrel₁ hrel₂ ih₁ ih₂ =>
    have hS_mid := hrel₁.preserves_wf hS_l
    obtain ⟨h_bor_mid, τ_bor_mid, h_mid, ℓ_mid, w_mid, hp_bor_mid, hlook_bor_mid, hlook_loan_mid, himm_mid, hval₂⟩ :=
      ih₂ hS_mid hp_bor_r hlook_bor_r hlook_loan_r himm_r
    obtain ⟨h_bor_l, τ_bor_l, h_l, ℓ_l, w_l, hp_bor_l, hlook_bor_l, hlook_loan_l, himm_l, hval₁⟩ :=
      ih₁ hS_l hp_bor_mid hlook_bor_mid hlook_loan_mid himm_mid
    obtain ⟨hv_mid, hev_mid⟩ := hS_mid.exists_evalVal_mkBor_uniq true w_mid.ty hlook_loan_mid
      (hS_mid.wf_Ω.allUniqueAbs.uniqueAbsIn h_mid)
    exact ⟨h_bor_l, τ_bor_l, h_l, ℓ_l, w_l, hp_bor_l, hlook_bor_l, hlook_loan_l, himm_l,
      hval₁.trans hval₂ ⟨some hv_mid, hev_mid⟩⟩
  | @toSymbolic S_l Ω_r h₀ w σ₀ τ hv hlook hplain hfreshSym hupd heval hsize hty huniq =>
    have hS_r := (StateRelEnv.toSymbolic hlook hplain hfreshSym hupd heval hsize hty huniq).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_toSymbolic hlook hplain hupd hsize hty)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l _ hloan hf_set hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    exact ⟨_, StateRelEnv.toSymbolic
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      ((State.lookup_set_ne_root S_l.Ω _ hne).trans hlook)
      hplain
      (State.FreshSym.set_of_false hfreshSym (.var x) rfl)
      (by rw [State.update_set_ne_root S_l.Ω _ (.sym σ₀ τ) hne, hupd]; rfl)
      (heval.congr_find_sym' hf_set hag₀.lookup?_symVar)
      hsize hty
      ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) _).mpr huniq),
      hag₀.set_ne (progVar_ne_symVar x σ₀).symm hv⟩
  | @moveValue S_l Ω₁ h₀ w u₀ τ hw? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon heval href hsize hnotBot hty =>
    have hS_r := (StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon heval href hsize hnotBot hty).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_moveValue hlook hupd hsize)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l hx_r hloan hf_set hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hcomm := State.set_set_comm Ω₁ w (.borrowShr ℓ_l τ_bor) (hne_uv (x := x) u₀)
    obtain ⟨ρ_mid, href', hag_mid⟩ := href.agreeExceptVar
      (Ω₂ := (Ω₁.set (.var x) (.borrowShr ℓ_l τ_bor)).set (.unnamed u₀) w) hne
      (fun id hr => by rw [← hcomm]; exact State.set_ne _ _ (Hole.rootIdent?_ne_var_of_root_ne hne hr))
      (fun ℓ' _ hf => by
        rw [← hcomm]
        exact (State.findSharedLoanVal?_set_mkBor true ℓ_l τ_bor hS_r.uniqueLoanShr hx_r ℓ').symm ▸ hf)
      (hag₀.setOpt_ne (progVar_ne_anonVar x u₀).symm hw?)
    have hstep := StateRelEnv.moveValue
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      ((State.lookup_set_ne_root S_l.Ω _ hne).trans hlook)
      hnoOuter hnotInBor hnotInAbs
      (by rw [State.update_set_ne_root S_l.Ω _ (.bot τ) hne, hupd]; rfl)
      ((State.set_ne _ _ (hne_uv u₀)).trans hfreshAnon)
      (heval.set_fresh_var hne hag₀ hf_set)
      href' hsize hnotBot hty
    exact ⟨ρ_mid, by simpa [EnvState.stepTo, hcomm] using hstep, hag_mid⟩
  | @toAbs S_l u₀ w As e_src ρ_out hu hsrc hto hnodup hfresh =>
    have hS_r := (StateRelEnv.toAbs hu hsrc hto hnodup hfresh).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_toAbs hu hto.toToAbs)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hsrc' : ToAbsSourceExpr (S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor)) (S_l.ρ.setOpt (progVar x) hv_l?) u₀ w e_src := by
      cases hsrc with
      | bound hb => exact .bound ((HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_anonVar x u₀).symm hv_l?).trans hb)
      | unbound hbot hn => exact .unbound hbot ((HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_anonVar x u₀).symm hv_l?).trans hn)
    have he_src : e_src.hasVar (progVar x) = Bool.false := by cases hsrc <;> rfl
    obtain ⟨ρ_mid, hto', hag_mid⟩ := hto.agreeExceptVar he_src (hag₀.erase_ne (progVar_ne_anonVar x u₀).symm)
    have hcomm : ((S_l.Ω.erase (.unnamed u₀)).pushAbsList As).set (.var x) (.borrowShr ℓ_l τ_bor) =
        (((S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor)).erase (.unnamed u₀)).pushAbsList As) := by
      rw [State.erase_set_comm S_l.Ω _ (hne_uv u₀).symm]; rfl
    have hstep := StateRelEnv.toAbs
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      ((State.set_ne _ _ (hne_uv u₀)).trans hu) hsrc' hto' hnodup
      (fun A hA => (hfresh A hA).set (.var x) _)
    exact ⟨ρ_mid, by simpa [EnvState.stepTo, hcomm] using hstep, hag_mid⟩
  | @mergeAbs S_l A₀ A₁ A ρ_out hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hS_r := (StateRelEnv.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_mergeAbs hA₀ hA₁ hmerge.toMergeAbs)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    obtain ⟨ρ_mid, hmerge', hag_mid⟩ := hmerge.agreeExceptVar hag₀
    refine ⟨ρ_mid, StateRelEnv.mergeAbs
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      hA₀ hA₁ hne hmerge' huniq₀ huniq₁ hfreshAbs
      (fun ℓ h₁ h₂ => State.not_containsLoanShr_set_of_false (hnoDupShr ℓ h₁ h₂) (.var x)
        (hloan.containsLoanShr_false_left ℓ)) (fun ℓ h₁ h₂ => ?_), hag_mid⟩
    obtain ⟨hfl_rem, hA_no⟩ := hnoDupMut ℓ h₁ h₂
    have hno_r : ¬ (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).containsBorrowShrRes ℓ := by
      intro hbr_r
      rcases State.containsLoan_of_containsBorrowShrRes_priv hbr_r with ⟨id', u', hid', hu'⟩ | ⟨B, hB, hB_con⟩
      · exact hfl_rem (Or.inl ⟨id', u', hid', hu'⟩)
      · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB_old | rfl
        · exact hfl_rem (Or.inr ⟨B, hB_old, hB_con⟩)
        · rw [hA_no] at hB_con; cases hB_con
    exact ⟨State.FreshLoan.set_of_false hfl_rem (.var x)
      (hloan.containsLoan_false_left fun _ _ hR => fun hEq => hno_r (hEq ▸ hR.1 ▸ hR.2)), hA_no⟩
  | @clearAbs S_l A hA hempty huniq =>
    have hS_r := (StateRelEnv.clearAbs hA hempty huniq).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_clearAbs _ _)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    exact ⟨_, StateRelEnv.clearAbs
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      hA hempty huniq, hag₀.erase_ne (progVar_ne_backVar x A.absId).symm⟩
  | @freshMutLoan S_l Ω₁ h₀ w ℓ τ u₀ hw? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    have hS_r := (StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_freshMutLoan hlook hfreshLoan hupd hsize)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l hx_r hloan hf_set hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hcomm := State.set_set_comm Ω₁ (.borrowMut ℓ w) (.borrowShr ℓ_l τ_bor) (hne_uv (x := x) u₀)
    obtain ⟨ρ_mid, href', hag_mid⟩ := href.agreeExceptVar
      (Ω₂ := (Ω₁.set (.var x) (.borrowShr ℓ_l τ_bor)).set (.unnamed u₀) (.borrowMut ℓ w)) hne
      (fun id hr => by rw [← hcomm]; exact State.set_ne _ _ (Hole.rootIdent?_ne_var_of_root_ne hne hr))
      (fun ℓ' _ hf => by
        rw [← hcomm]
        exact (State.findSharedLoanVal?_set_mkBor true ℓ_l τ_bor hS_r.uniqueLoanShr hx_r ℓ').symm ▸ hf)
      (initFreshMutLoanRootEnv_agreeExceptVar w τ hne (hag₀.setOpt_ne (progVar_ne_anonVar x u₀).symm hw?))
    have hstep := StateRelEnv.freshMutLoan
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      ((State.lookup_set_ne_root S_l.Ω _ hne).trans hlook)
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root S_l.Ω _ (.loanMut ℓ τ) hne, hupd]; rfl)
      ((State.set_ne _ _ (hne_uv u₀)).trans hfreshAnon)
      (heval.set_fresh_var hne hag₀ hf_set)
      href' hsize hnotInShr hnotInAbs hty
    exact ⟨ρ_mid, by simpa [EnvState.stepTo, hcomm] using hstep, hag_mid⟩
  | @freshSharedLoan S_l Ω_r h₀ w ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hS_r := (StateRelEnv.freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_freshSharedLoan hlook hfreshLoan hupd)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    exact ⟨_, StateRelEnv.freshSharedLoan
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      ((State.lookup_set_ne_root S_l.Ω _ hne).trans hlook)
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root S_l.Ω _ (.loanShr ℓ₀ w) hne, hupd]; rfl)
      hnotLoanShr
      ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) _).mpr huniq)
      hnotStepShr hcan, hag₀⟩
  | @reborrowMutBorrow S_l Ω₁ h₀ ℓ₀ ℓ₁ w τ u₀ hw? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    have hS_r := (StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_reborrowMutBorrow hlook hfreshLoan hupd)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l _ hloan hf_set hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hcomm := State.set_set_comm Ω₁ (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) (.borrowShr ℓ_l τ_bor) (hne_uv (x := x) u₀)
    have hstep := StateRelEnv.reborrowMutBorrow
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      ((State.lookup_set_ne_root S_l.Ω _ hne).trans hlook)
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root S_l.Ω _ (.borrowMut ℓ₁ w) hne, hupd]; rfl)
      ((State.set_ne _ _ (hne_uv u₀)).trans hfreshAnon)
      (heval.set_fresh_var hne hag₀ hf_set)
      hsize
      ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) _).mpr huniq)
      hty
    exact ⟨_, by simpa [EnvState.stepTo, hcomm] using hstep,
      hag₀.setOpt_ne (progVar_ne_anonVar x u₀).symm hw?⟩
  | @freshSharedBorrow S_l h₀ ℓ w u₀ τ hw? hlook hfreshAnon heval hty =>
    have hS_r := (StateRelEnv.freshSharedBorrow hlook hfreshAnon heval hty).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_freshSharedBorrow _ _ _ _)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l _ hloan hf_set hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hcomm := State.set_set_comm S_l.Ω (.borrowShr ℓ τ) (.borrowShr ℓ_l τ_bor) (hne_uv (x := x) u₀)
    have hstep := StateRelEnv.freshSharedBorrow
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      ((State.lookup_set_ne_root S_l.Ω _ hne).trans hlook)
      ((State.set_ne _ _ (hne_uv u₀)).trans hfreshAnon)
      (heval.set_fresh_var hne hag₀ hf_set)
      hty
    exact ⟨_, by simpa [EnvState.stepTo, hcomm] using hstep,
      hag₀.setOpt_ne (progVar_ne_anonVar x u₀).symm hw?⟩
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ w v_keep v_fresh splits absId regions hw?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hS_r := (StateRelEnv.reborrowSharedLoan (regions := regions) hlook hpart hfreshLoan hfreshAbs hupd
      hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r
      (immStepRel_reborrowSharedLoan hlook hpart hfreshLoan hfreshSplits hneSplits hnodupSplits hupd hrew hrewSplits)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l _ hloan hf_set hag₀
    let v'_l : Val := .borrowShr ℓ_l τ_bor
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hlook hupd (.var x)).mpr hx_l
    have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
    have hpart' : SharedReborrowVal (S_l.Ω.set (.var x) v'_l) w v_keep v_fresh splits :=
      hpart.set_of_not_containsSym_fresh (.var x) (fun _ _ => rfl)
    obtain ⟨v'_mid0, hstep₀, hlist⟩ := ValCopyLoanRel.to_fst_and_list hneSplits hnodupSplits hloan
    have hrew_trans := RewriteBorrowShrRes.trans (hrew.set_ne_root hx₁ v'_l)
      (hstep₀.rewriteBorrowShrRes (h := .id (.var x)) (Ω_cur := Ω₂.set (.var x) v'_l) (Ω_next := Ω₂.set (.var x) v'_mid0)
        rfl (State.set_self Ω₂ (.var x) v'_l) (by simp [State.update, State.set_set_self]))
    have hnoMixed_set : (S_l.Ω.set (.var x) v'_l).NoMixedLoans :=
      hS_l.wf_Ω.noMixedLoans.set_of_no_loans (.var x) hloan.containsLoanShr_false_left
        hloan.containsLoanMut_false_left hloan.containsBorrowMut_false_left
    have hlook_set : ({ Ω := S_l.Ω.set (.var x) v'_l, ρ := S_l.ρ.setOpt (progVar x) hv_l? } : EnvState).lookup h_loan =
        some (.loanShr ℓ₀ w) := (State.lookup_set_ne_root S_l.Ω v'_l hne).trans hlook
    have hupd_set : (S_l.Ω.set (.var x) v'_l).update h_loan (.loanShr ℓ₁ v_fresh) = some (Ω₁.set (.var x) v'_l) := by
      rw [State.update_set_ne_root S_l.Ω v'_l (.loanShr ℓ₁ v_fresh) hne, hupd]; rfl
    have hnoLoanShr_set : ¬ (Ω₁.set (.var x) v'_l).containsLoanShr ℓ₀ :=
      State.not_containsLoanShr_set_of_false hnoLoanShr (.var x) (hloan.containsLoanShr_false_left ℓ₀)
    refine ⟨_, StateRelEnv.reborrowSharedLoan
      (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      hlook_set hpart'
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.1))
      (hfreshAbs.set (.var x) v'_l) hupd_set hnoLoanShr_set hrew_trans
      (heval.set_fresh_var hne hag₀ hf_set)
      (Or.inr (StateRel.reborrowSharedLoan_freshLoan_of_noMixedLoans hnoMixed_set hlook_set hpart' hupd_set hnoLoanShr_set hrew_trans))
      hnodupInner ?_ ((Hole.uniqueAbsIn_set h_loan S_l.Ω (.var x) v'_l).mpr huniq)
      (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
        (hloan.containsLoan_false_left fun _ _ h => h.2.1 p hp))
      hneSplits hnodupSplits (hrewSplits.set_splits hx₂ hlist),
      agreeExceptVar_reborrow_env x hv_l? v_fresh hw? absId S_l.ρ⟩
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hlook (.lit .unit)
    rw [State.update_set_ne_root S_l.Ω v'_l (.lit .unit) hne, hupd_c] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (hloan.containsLoanShr_false_left ℓ'),
      State.not_containsLoanMut_set_of_false h₂ (.var x) (hloan.containsLoanMut_false_left ℓ'),
      State.not_containsBorrowMut_set_of_false h₃ (.var x) (hloan.containsBorrowMut_false_left ℓ')⟩
  | @absEndSharedLoan S_l Ω_r h₀ ℓ w hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hS_r := (StateRelEnv.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_absEndSharedLoan hinAbs hlook hnoBor hupd)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    exact ⟨_, StateRelEnv.absEndSharedLoan
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      hinAbs
      ((State.lookup_set_ne_root S_l.Ω _ hne).trans hlook)
      (State.not_containsBorrowShrRes_set_of_false hnoBor (.var x)
        (hloan.containsBorrowShrRes_false_left fun _ _ h => h.2))
      (by rw [State.update_set_ne_root S_l.Ω _ w hne, hupd]; rfl)
      (State.FreshLoan.set_of_false hfreshLoan (.var x)
        (hloan.containsLoan_false_left fun _ _ h => h.2))
      ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) _).mpr huniq), hag₀⟩
  | @absEndDupSharedBorrow S_l A ℓ τ₁ τ₂ pre suf hA hvals hloan_ex huniq =>
    have hS_r := (StateRelEnv.absEndDupSharedBorrow hA hvals hloan_ex huniq).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_absEndDupSharedBorrow hA hvals)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan_ex
    have hne_l := State.root_ne_id_of_lookup_of_eq_none hlook_l hx_l
    exact ⟨_, StateRelEnv.absEndDupSharedBorrow
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      hA hvals ⟨h_l, v_l, (State.lookup_set_ne_root S_l.Ω _ hne_l).trans hlook_l⟩ huniq, hag₀⟩
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ w v_keep v_fresh splits absId regions hw?
      hloan_look hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hS_r := (StateRelEnv.reborrowSharedBorrow (regions := regions) hloan_look hpart hfreshLoan hfreshAbs hupd
      hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r
      (immStepRel_reborrowSharedBorrow hloan_look hpart hfreshLoan hfreshSplits hneSplits hnodupSplits hupd hrew hrewSplits)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l _ hloan hf_set hag₀
    let v'_l : Val := .borrowShr ℓ_l τ_bor
    have hne := State.root_ne_id_of_lookup_of_eq_none hloan_look hx_l
    have hx₁ : Ω₁ (.var x) = none := (State.update_eq_none_iff hloan_look hupd (.var x)).mpr hx_l
    have hx₂ : Ω₂ (.var x) = none := (hrew.eq_none_iff (.var x)).mp hx₁
    obtain ⟨v'_mid0, hstep₀, hlist⟩ := ValCopyLoanRel.to_fst_and_list hneSplits hnodupSplits hloan
    refine ⟨_, StateRelEnv.reborrowSharedBorrow
      (S_l := { Ω := S_l.Ω.set (.var x) v'_l, ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      ((State.lookup_set_ne_root S_l.Ω v'_l hne).trans hloan_look)
      (hpart.set_of_not_containsSym_fresh (.var x) (fun _ _ => rfl))
      (State.FreshLoan.set_of_false hfreshLoan (.var x) (hloan.containsLoan_false_left fun _ _ h => h.1))
      (hfreshAbs.set (.var x) v'_l)
      (by rw [State.update_set_ne_root S_l.Ω v'_l (.loanShr ℓ₀ v_keep) hne, hupd]; rfl)
      (RewriteBorrowShr.trans (hrew.set_ne_root hx₁ v'_l)
        (hstep₀.rewriteBorrowShr (h := .id (.var x)) (Ω_cur := Ω₂.set (.var x) v'_l) (Ω_next := Ω₂.set (.var x) v'_mid0)
          rfl (State.set_self Ω₂ (.var x) v'_l) (by simp [State.update, State.set_set_self])))
      (heval.set_fresh_var hne hag₀ hf_set)
      hnodupInner ?_ ((Hole.uniqueAbsIn_set h_loan S_l.Ω (.var x) v'_l).mpr huniq)
      (fun p hp => State.FreshLoan.set_of_false (hfreshSplits p hp) (.var x)
        (hloan.containsLoan_false_left fun _ _ h => h.2.1 p hp))
      hneSplits hnodupSplits (hrewSplits.set_splits hx₂ hlist),
      agreeExceptVar_reborrow_env x hv_l? v_fresh hw? absId S_l.ρ⟩
    intro Ω_c' hupd_c' ℓ' hmem'
    obtain ⟨Ω_c, hupd_c, _⟩ := State.update_lookup_self hloan_look (.lit .unit)
    rw [State.update_set_ne_root S_l.Ω v'_l (.lit .unit) hne, hupd_c] at hupd_c'
    injection hupd_c' with hEq; subst hEq
    obtain ⟨h₁, h₂, h₃⟩ := huniqInner Ω_c hupd_c ℓ' hmem'
    exact ⟨State.not_containsLoanShr_set_of_false h₁ (.var x) (hloan.containsLoanShr_false_left ℓ'),
      State.not_containsLoanMut_set_of_false h₂ (.var x) (hloan.containsLoanMut_false_left ℓ'),
      State.not_containsBorrowMut_set_of_false h₃ (.var x) (hloan.containsBorrowMut_false_left ℓ')⟩
  | @absClearValue S_l A w pre suf hA hplain hvals huniq =>
    have hS_r := (StateRelEnv.absClearValue hA hplain hvals huniq).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_absClearValue hA hvals)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    exact ⟨_, StateRelEnv.absClearValue
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      hA hplain hvals huniq, hag₀⟩
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    have hS_r := (StateRelEnv.absDeconstructPair hA hvals hplain₀ hplain₁ huniq).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_absDeconstructPair hA hvals)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    exact ⟨_, StateRelEnv.absDeconstructPair
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      hA hvals hplain₀ hplain₁ huniq, hag₀⟩
  | @absDeconstructSum S_l A w v₀ τ pre suf hA hw hvals hplain huniq =>
    have hS_r := (StateRelEnv.absDeconstructSum hA hw hvals hplain huniq).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_absDeconstructSum hA hw hvals)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    exact ⟨_, StateRelEnv.absDeconstructSum
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      hA hw hvals hplain huniq, hag₀⟩
  | @anonValue S_l u₀ w hw? hfreshAnon hclear heval =>
    have hS_r := (StateRelEnv.anonValue hfreshAnon hclear heval).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_anonValue hclear)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? _ _ hloan hf_set hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    have hcomm := State.set_set_comm S_l.Ω w (.borrowShr ℓ_l τ_bor) (hne_uv (x := x) u₀)
    have hstep := StateRelEnv.anonValue
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      ((State.set_ne _ _ (hne_uv u₀)).trans hfreshAnon)
      hclear (heval.congr_find_sym' hf_set hag₀.lookup?_symVar)
    exact ⟨_, by simpa [EnvState.stepTo, hcomm] using hstep,
      hag₀.setOpt_ne (progVar_ne_anonVar x u₀).symm hw?⟩
  | @absPerm S_l A vals' hA hperm huniq =>
    have hS_r := (StateRelEnv.absPerm hA hperm huniq).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_absPerm hA hperm)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? _ _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h.1)]
    exact ⟨_, StateRelEnv.absPerm
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      hA hperm huniq, applyAbsPermHLLC_agreeExceptVar A vals' hag₀⟩
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    have hS_r := (StateRelEnv.substLoan hfresh hvalid).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_substLoan hfresh)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l _ hloan _ hag₀
    rw [hloan.substLoan_eq (fun _ _ h => h.2.2)]
    have hsub_eq : (S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor)).substLoan ℓ_new ℓ_old =
        (S_l.Ω.substLoan ℓ_new ℓ_old).set (.var x) ((Val.borrowShr ℓ_l τ_bor).substLoan ℓ_new ℓ_old) := by
      apply State.ext
      · intro id'
        simp only [State.set_apply, State.substLoan_apply]
        by_cases h₁ : id' == .var x <;> simp [h₁]
      · rfl
    have hstep := StateRelEnv.substLoan
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      (State.FreshLoan.set_of_false hfresh (.var x) (hloan.containsLoan_false_left fun _ _ h => h.2.1))
      (State.ValidSubstLoan.set_of_copyVal hx_l
        (hloan.containsLoanMut_false_left ℓ_old)
        (hloan.containsBorrowMut_false_left ℓ_old)
        (hloan.containsLoanShr_false_left ℓ_old)
        (fun hnbr => hloan.containsBorrowShrRes_false_left fun _ _ hR => fun hEq => hnbr (hEq ▸ hR.1))
        hvalid)
    exact ⟨_, by simpa [EnvState.stepTo, hsub_eq] using hstep, hag₀⟩
  | @botCongr S_l Ω_r h₀ τ₁ τ₂ hlook hupd hty huniq =>
    have hS_r := (StateRelEnv.botCongr hlook hupd hty huniq).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_botCongr hlook hupd hty)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    exact ⟨_, StateRelEnv.botCongr
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      ((State.lookup_set_ne_root S_l.Ω _ hne).trans hlook)
      (by rw [State.update_set_ne_root S_l.Ω _ (.bot τ₂) hne, hupd]; rfl)
      hty
      ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) _).mpr huniq), hag₀⟩
  | @borrowCongr S_l Ω_r h₀ ℓ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    have hS_r := (StateRelEnv.borrowCongr hv hlook hupd hty huniq).preserves_wf hS_l
    refine finish_sharedBorrow_deref_step hS_l hS_r (immStepRel_borrowCongr hv hlook hupd hty)
      hp_bor_r hlook_bor_r hlook_loan_r himm_r ?_
    intro x ℓ_l τ_bor hv_l? hx_l _ hloan _ hag₀
    rw [hloan.eq_of_imp_eq (fun _ _ h => h)]
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
    exact ⟨_, StateRelEnv.borrowCongr
      (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_l τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_l? })
      hv
      ((State.lookup_set_ne_root S_l.Ω _ hne).trans hlook)
      (by rw [State.update_set_ne_root S_l.Ω _ v₂ hne, hupd]; rfl)
      hty
      ((Hole.uniqueAbsIn_set h₀ S_l.Ω (.var x) _).mpr huniq), hag₀⟩

theorem ResolvePlace.imm_cases_of_not_mut {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω .imm p h)
    (hnotMut : ¬ ResolvePlace Ω .mut p h) :
    h.insideSharedValue = Bool.true ∨
    (∃ p' h_bor ℓ τ v, p = .deref p' ∧ ResolvePlaceIn Ω .imm p' h_bor ∧
      Ω.lookup h_bor = some (.borrowShr ℓ τ) ∧ Ω.lookup h = some (.loanShr ℓ v)) := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => k = .imm → ¬ ResolvePlace Ω .mut p h →
      h.insideSharedValue = Bool.true ∨
      (∃ p' h_bor ℓ τ v, p = .deref p' ∧ ResolvePlaceIn Ω .imm p' h_bor ∧
        Ω.lookup h_bor = some (.borrowShr ℓ τ) ∧ Ω.lookup h = some (.loanShr ℓ v)))
    (fun k p h _ => k = .imm → ¬ ResolvePlaceIn Ω .mut p h →
      h.insideSharedValue = Bool.true ∨
      (∃ p' h_bor ℓ τ v, p = .deref p' ∧ ResolvePlaceIn Ω .imm p' h_bor ∧
        Ω.lookup h_bor = some (.borrowShr ℓ τ) ∧ Ω.lookup h = some (.loanShr ℓ v)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p h hres rfl hnotMut
  · intro _ _ _ hdom _ hnotMut
    exact False.elim (hnotMut (.base hdom))
  · intro _ _ _ _ _ _ hlook' ih hk hnotMut
    rcases ih hk (fun hp_mut => hnotMut (.projPairFst hp_mut hlook')) with h_in | ⟨_, _, _, _, _, _, _, _, hlook_loan⟩
    · exact Or.inl (by simp [Hole.insideSharedValue, h_in])
    · rw [hlook'] at hlook_loan; cases hlook_loan
  · intro _ _ _ _ _ _ hlook' hfst ih hk hnotMut
    rcases ih hk (fun hp_mut => hnotMut (.projPairSnd hp_mut hlook' hfst)) with h_in | ⟨_, _, _, _, _, _, _, _, hlook_loan⟩
    · exact Or.inl (by simp [Hole.insideSharedValue, h_in])
    · rw [hlook'] at hlook_loan; cases hlook_loan
  · intro _ _ _ _ _ _ hlook' ih hk hnotMut
    rcases ih hk (fun hp_mut => hnotMut (.projSumLeft hp_mut hlook')) with h_in | ⟨_, _, _, _, _, _, _, _, hlook_loan⟩
    · exact Or.inl (by simp [Hole.insideSharedValue, h_in])
    · rw [hlook'] at hlook_loan; cases hlook_loan
  · intro _ _ _ _ _ _ hlook' ih hk hnotMut
    rcases ih hk (fun hp_mut => hnotMut (.projSumRight hp_mut hlook')) with h_in | ⟨_, _, _, _, _, _, _, _, hlook_loan⟩
    · exact Or.inl (by simp [Hole.insideSharedValue, h_in])
    · rw [hlook'] at hlook_loan; cases hlook_loan
  · intro _ _ _ _ _ _ _ hlook' ih hk hnotMut
    rcases ih hk (fun hp_mut => hnotMut (.derefMutBorrow (Or.inr rfl) hp_mut hlook')) with h_in | ⟨_, _, _, _, _, _, _, _, hlook_loan⟩
    · exact Or.inl (by simp [Hole.insideSharedValue, h_in])
    · rw [hlook'] at hlook_loan; cases hlook_loan
  · intro p' h' _ ℓ τ v' hp' hlook_bor hlook_loan _ _ _
    exact Or.inr ⟨p', h', ℓ, τ, v', rfl, hp', hlook_bor, hlook_loan⟩
  · intro _ _ _ _ ih hk hnotMut
    exact ih hk (fun hp_mut => hnotMut (.sub hp_mut))
  · intro _ _ _ _ _ _ _ _ _
    exact Or.inl (by simp [Hole.insideSharedValue, ValStep.isShared])

theorem ResolvePlace.imm_of_mut {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω .mut p h) : ResolvePlace Ω .imm p h := by
  refine @ResolvePlace.rec Ω
    (fun k p h _ => k = .mut → ResolvePlace Ω .imm p h)
    (fun k p h _ => k = .mut → ResolvePlaceIn Ω .imm p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .mut p h hres rfl
  · intro _ _ _ hdom _
    exact .base hdom
  · intro _ _ _ _ _ _ hlook ih hk
    exact .projPairFst (ih hk) hlook
  · intro _ _ _ _ _ _ hlook hfst ih hk
    exact .projPairSnd (ih hk) hlook hfst
  · intro _ _ _ _ _ _ hlook ih hk
    exact .projSumLeft (ih hk) hlook
  · intro _ _ _ _ _ _ hlook ih hk
    exact .projSumRight (ih hk) hlook
  · intro _ _ _ _ _ _ _ hlook ih hk
    exact .derefMutBorrow (Or.inl rfl) (ih hk) hlook
  · intro _ _ _ _ _ _ _ _ _ _ hk
    cases hk
  · intro _ _ _ _ ih hk
    exact .sub (ih hk)
  · intro _ _ _ _ _ _ _ hk
    cases hk

theorem ResolvePlace.of_same_hole_imm {Ω_l Ω_r : State} {p : Place} {h : Hole}
    (P : Hole → Prop)
    (hres : ResolvePlace Ω_r .imm p h)
    (hP_var : ∀ x : Var, P (.id (.var x)))
    (hP_step : ∀ h' δ, P h' → P (h'.step δ))
    (hdom : ∀ x, Ω_r.inDom x → Ω_l.inDom x)
    (hpair : ∀ h' v₀ v₁, P h' → Ω_r.lookup h' = some (.pair v₀ v₁) →
      ∃ v₀' v₁', Ω_l.lookup h' = some (.pair v₀' v₁') ∧ v₀'.sizeof = v₀.sizeof)
    (hleft : ∀ h' v₀ τ₁, P h' → Ω_r.lookup h' = some (.left v₀ τ₁) →
      ∃ v₀', Ω_l.lookup h' = some (.left v₀' τ₁))
    (hright : ∀ h' v₁ τ₀, P h' → Ω_r.lookup h' = some (.right v₁ τ₀) →
      ∃ v₁', Ω_l.lookup h' = some (.right v₁' τ₀))
    (hborMut : ∀ h' ℓ v₀, P h' → Ω_r.lookup h' = some (.borrowMut ℓ v₀) →
      ∃ ℓ' v₀', Ω_l.lookup h' = some (.borrowMut ℓ' v₀'))
    (hderefShr : ∀ h_bor h_loan ℓ τ w, P h_bor →
      Ω_r.lookup h_bor = some (.borrowShr ℓ τ) →
      Ω_r.lookup h_loan = some (.loanShr ℓ w) →
      P h_loan ∧ ∃ ℓ' τ' w', Ω_l.lookup h_bor = some (.borrowShr ℓ' τ') ∧ Ω_l.lookup h_loan = some (.loanShr ℓ' w'))
    (hloanShr : ∀ h' ℓ v₀, P h' → Ω_r.lookup h' = some (.loanShr ℓ v₀) →
      ∃ ℓ' v₀', Ω_l.lookup h' = some (.loanShr ℓ' v₀')) :
    P h ∧ ResolvePlace Ω_l .imm p h := by
  refine @ResolvePlace.rec Ω_r
    (fun k p h _ => k = .imm → P h ∧ ResolvePlace Ω_l .imm p h)
    (fun k p h _ => k = .imm → P h ∧ ResolvePlaceIn Ω_l .imm p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p h hres rfl
  · intro _ x _ hdom_r _
    exact ⟨hP_var x, .base (hdom x hdom_r)⟩
  · intro _ _ h' _ _ _ hlook ih hk
    obtain ⟨hP, hp_l⟩ := ih hk
    obtain ⟨_, _, hlook_l, _⟩ := hpair h' _ _ hP hlook
    exact ⟨hP_step h' .fst hP, .projPairFst hp_l hlook_l⟩
  · intro _ _ h' _ _ _ hlook hfst ih hk
    obtain ⟨hP, hp_l⟩ := ih hk
    obtain ⟨_, _, hlook_l, hsz⟩ := hpair h' _ _ hP hlook
    exact ⟨hP_step h' .snd hP, .projPairSnd hp_l hlook_l (hsz.trans hfst)⟩
  · intro _ _ h' _ _ _ hlook ih hk
    obtain ⟨hP, hp_l⟩ := ih hk
    obtain ⟨_, hlook_l⟩ := hleft h' _ _ hP hlook
    exact ⟨hP_step h' .left hP, .projSumLeft hp_l hlook_l⟩
  · intro _ _ h' _ _ _ hlook ih hk
    obtain ⟨hP, hp_l⟩ := ih hk
    obtain ⟨_, hlook_l⟩ := hright h' _ _ hP hlook
    exact ⟨hP_step h' .right hP, .projSumRight hp_l hlook_l⟩
  · intro _ _ h' _ _ _ _ hlook ih hk
    obtain ⟨hP, hp_l⟩ := ih hk
    obtain ⟨_, _, hlook_l⟩ := hborMut h' _ _ hP hlook
    exact ⟨hP_step h' .borrowMut hP, .derefMutBorrow (Or.inl rfl) hp_l hlook_l⟩
  · intro _ h_bor h_loan ℓ τ w _ hlook_bor hlook_loan ih hk
    obtain ⟨hP_bor, hp_bor_l⟩ := ih hk
    obtain ⟨hP_loan, ℓ', τ', w', hlook_bor_l, hlook_loan_l⟩ :=
      hderefShr h_bor h_loan ℓ τ w hP_bor hlook_bor hlook_loan
    exact ⟨hP_loan, .derefSharedBorrow hp_bor_l hlook_bor_l hlook_loan_l⟩
  · intro _ _ _ _ ih hk
    obtain ⟨hP, hres_l⟩ := ih hk
    exact ⟨hP, .sub hres_l⟩
  · intro _ h' _ _ _ hlook ih hk
    obtain ⟨hP, hp_l⟩ := ih hk
    obtain ⟨_, _, hlook_l⟩ := hloanShr h' _ _ hP hlook
    exact ⟨hP_step h' .loanShr hP, .sharedLoan hp_l hlook_l⟩

theorem ResolvePlace.of_lookup_eq_on_prop {Ω_l Ω_r : State} {p : Place} {h : Hole}
    (P : Hole → Prop)
    (hres : ResolvePlace Ω_r .imm p h)
    (hP_var : ∀ x : Var, P (.id (.var x)))
    (hP_step : ∀ h' δ, P h' → P (h'.step δ))
    (hP_loan : ∀ h_loan ℓ w, Ω_r.lookup h_loan = some (.loanShr ℓ w) → P h_loan)
    (hlook_eq : ∀ h', P h' → Ω_r.lookup h' = Ω_l.lookup h') :
    P h ∧ ResolvePlace Ω_l .imm p h := by
  refine ResolvePlace.of_same_hole_imm P hres hP_var hP_step
    (fun x hx => by
      have heq := hlook_eq (.id (.var x)) (hP_var x)
      simp only [State.inDom, State.lookup] at hx heq ⊢
      rwa [← heq])
    (fun h' v₀ v₁ hP hlook => ⟨v₀, v₁, (hlook_eq h' hP).symm.trans hlook, rfl⟩)
    (fun h' v₀ _ hP hlook => ⟨v₀, (hlook_eq h' hP).symm.trans hlook⟩)
    (fun h' v₁ _ hP hlook => ⟨v₁, (hlook_eq h' hP).symm.trans hlook⟩)
    (fun h' ℓ v₀ hP hlook => ⟨ℓ, v₀, (hlook_eq h' hP).symm.trans hlook⟩)
    (fun h_bor h_loan ℓ τ w hP_bor hlook_bor hlook_loan =>
      have hP_l := hP_loan h_loan ℓ w hlook_loan
      ⟨hP_l, ℓ, τ, w, (hlook_eq h_bor hP_bor).symm.trans hlook_bor,
        (hlook_eq h_loan hP_l).symm.trans hlook_loan⟩)
    (fun h' ℓ v₀ hP hlook => ⟨ℓ, v₀, (hlook_eq h' hP).symm.trans hlook⟩)

theorem State.lookup_removeAbs_ne_absId
    (Ω : State) (absId : AbsId) {h : Hole} (hne : h.absId? ≠ some absId) :
    (Ω.removeAbs absId).lookup h = Ω.lookup h := by
  induction h with
  | id _ => rfl
  | abs aId idx =>
    have hne_a : aId ≠ absId := fun e => hne (by simp [Hole.absId?, e])
    simp [State.lookup, State.findAbs?_removeAbs_ne Ω hne_a]
  | step _ δ ih => cases δ <;> simp [State.lookup, ih hne]

theorem State.removeAbs_updateAbsVals (Ω : State) (absId aId : AbsId) (vals' : List Val) :
    (Ω.removeAbs absId).updateAbsVals aId vals' = (Ω.updateAbsVals aId vals').removeAbs absId := by
  cases Ω with | mk env abs =>
  simp only [State.removeAbs, State.updateAbsVals, State.mk.injEq, true_and, List.filter_map]
  have hfn : (fun A : RegionAbs => A.absId != absId) =
      ((fun A : RegionAbs => A.absId != absId) ∘ fun A : RegionAbs =>
        if A.absId == aId then { A with vals := vals' } else A) := by
    funext A; simp only [Function.comp_apply]; split <;> rfl
  rw [← hfn]

theorem State.lookup_loanShr_update_of_not_isPrefixOf
    {Ω Ω' : State} {h_mod h₀ : Hole} {v_old v_new v₀ : Val} {ℓ : Loan}
    (hlook_mod : Ω.lookup h_mod = some v_old)
    (hupd_mod : Ω.update h_mod v_new = some Ω')
    (hnot : ¬ h_mod.IsPrefixOf h₀)
    (hlook₀ : Ω'.lookup h₀ = some (.loanShr ℓ v₀)) :
    ∃ v₀', Ω.lookup h₀ = some (.loanShr ℓ v₀') := by
  by_cases hp : h₀.IsPrefixOf h_mod
  · obtain ⟨vh₀, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ, vh, rfl⟩
    · exact False.elim (hnot (Hole.isPrefixOf_refl h₀))
    · rw [Hole.append_prepend] at hlook_mod hupd_mod
      obtain ⟨u_step, hlook_step⟩ := State.lookup_step_isSome_of_update_append hupd_mod
      obtain ⟨u_step', _, hupd_step⟩ := State.update_append_inv hlook_step vh hupd_mod
      cases δ <;> simp only [State.lookup] at hlook_step <;> simp only [State.update] at hupd_step
      all_goals split at hlook_step <;> try contradiction
      all_goals rename_i hmatch; cases hlook_step; rw [hmatch] at hupd_step
      all_goals have hlook' := State.lookup_of_update hupd_step; rw [hlook'] at hlook₀; cases hlook₀
      exact ⟨u_step, hmatch⟩
  · have hdisj : h_mod.Disjoint h₀ := ⟨hnot, hp⟩
    rw [State.lookup_of_update_disjoint hdisj hupd_mod] at hlook₀
    exact ⟨v₀, hlook₀⟩

theorem ResolvePlace.of_update_atomic_not_borrowShr_imm
    {Ω Ω' : State} {p : Place} {h h_mod : Hole} {v_old v_new : Val}
    (hlook_mod : Ω.lookup h_mod = some v_old)
    (hupd_mod : Ω.update h_mod v_new = some Ω')
    (hsize : v_new.sizeof = v_old.sizeof)
    (hatom : v_new.IsAtomic)
    (hnot_bor : ∀ ℓ' τ', v_new ≠ .borrowShr ℓ' τ')
    (hres : ResolvePlace Ω' .imm p h) :
    ResolvePlace Ω .imm p h := by
  have hlook_new := State.lookup_of_update hupd_mod
  have hnot_pref : ∀ h₀ w₀, Ω'.lookup h₀ = some w₀ → ¬ w₀.IsAtomic → ¬ h_mod.IsPrefixOf h₀ := by
    intro h₀ w₀ hlook₀ hnotAtom hp
    obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
    rw [State.lookup_append hlook_new vh] at hlook₀
    obtain ⟨_, rfl⟩ := Val.lookup_eq_of_isAtomic hatom hlook₀
    exact hnotAtom hatom
  refine (ResolvePlace.of_same_hole_imm (Ω_l := Ω) (fun _ => True) hres
    (fun _ => trivial) (fun _ _ _ => trivial) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
  · intro x hdom
    simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hdom ⊢
    rwa [← State.update_eq_none_iff hlook_mod hupd_mod (.var x)]
  · intro h₀ v₀ v₁ _ hlook₀
    have hnp := hnot_pref h₀ (.pair v₀ v₁) hlook₀ (fun h => by have := h .fst; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).1 v₀ v₁ hlook₀
  · intro h₀ v₀ τ₁ _ hlook₀
    have hnp := hnot_pref h₀ (.left v₀ τ₁) hlook₀ (fun h => by have := h .left; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.1 v₀ τ₁ hlook₀
  · intro h₀ v₀ τ₀ _ hlook₀
    have hnp := hnot_pref h₀ (.right v₀ τ₀) hlook₀ (fun h => by have := h .right; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.2.1 v₀ τ₀ hlook₀
  · intro h₀ ℓ v₀ _ hlook₀
    have hnp := hnot_pref h₀ (.borrowMut ℓ v₀) hlook₀ (fun h => by have := h .borrowMut; simp [Val.lookup] at this)
    exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.2.2 ℓ v₀ hlook₀
  · intro h_bor h_loan ℓ τ w _ hlook_bor hlook_loan
    have hne_bor : h_mod ≠ h_bor := by
      intro heq; subst heq; rw [hlook_new] at hlook_bor
      injection hlook_bor with hEq; exact hnot_bor ℓ τ hEq
    have hdisj_bor := Hole.disjoint_of_lookup_isAtomic_ne hlook_new hatom hlook_bor (Val.isAtomic_borrowShr ℓ) hne_bor
    have hlook_bor_l : Ω.lookup h_bor = some (.borrowShr ℓ τ) := by
      rw [← State.lookup_of_update_disjoint hdisj_bor hupd_mod, hlook_bor]
    have hnp_loan := hnot_pref h_loan (.loanShr ℓ w) hlook_loan (fun h => by have := h .loanShr; simp [Val.lookup] at this)
    obtain ⟨w', hlook_loan_l⟩ := State.lookup_loanShr_update_of_not_isPrefixOf hlook_mod hupd_mod hnp_loan hlook_loan
    exact ⟨trivial, ℓ, τ, w', hlook_bor_l, hlook_loan_l⟩
  · intro h₀ ℓ v₀ _ hlook₀
    have hnp := hnot_pref h₀ (.loanShr ℓ v₀) hlook₀ (fun h => by have := h .loanShr; simp [Val.lookup] at this)
    obtain ⟨v₀', hlook_l⟩ := State.lookup_loanShr_update_of_not_isPrefixOf hlook_mod hupd_mod hnp hlook₀
    exact ⟨ℓ, v₀', hlook_l⟩

theorem ResolvePlace.of_update_borrowCongr_imm
    {Ω Ω' : State} {p : Place} {h h_mod : Hole} {ℓ₀ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val}
    (hv : (v₁ = .borrowShr ℓ₀ τ₁ ∧ v₂ = .borrowShr ℓ₀ τ₂) ∨
          (v₁ = .borrowRes ℓ₀ τ₁ ∧ v₂ = .borrowRes ℓ₀ τ₂))
    (hlook_mod : Ω.lookup h_mod = some v₁)
    (hupd_mod : Ω.update h_mod v₂ = some Ω')
    (hres : ResolvePlace Ω' .imm p h) :
    ResolvePlace Ω .imm p h := by
  have hatom : v₂.IsAtomic := by
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Val.isAtomic_borrowShr ℓ₀
    · exact Val.isAtomic_borrowRes ℓ₀
  have hsize : v₂.sizeof = v₁.sizeof := by
    rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hlook_new := State.lookup_of_update hupd_mod
    have hnot_pref : ∀ h₀ w₀, Ω'.lookup h₀ = some w₀ → ¬ w₀.IsAtomic → ¬ h_mod.IsPrefixOf h₀ := by
      intro h₀ w₀ hlook₀ hnotAtom hp
      obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rw [State.lookup_append hlook_new vh] at hlook₀
      obtain ⟨_, rfl⟩ := Val.lookup_eq_of_isAtomic hatom hlook₀
      exact hnotAtom hatom
    refine (ResolvePlace.of_same_hole_imm (Ω_l := Ω) (fun _ => True) hres
      (fun _ => trivial) (fun _ _ _ => trivial) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
    · intro x hdom
      simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hdom ⊢
      rwa [← State.update_eq_none_iff hlook_mod hupd_mod (.var x)]
    · intro h₀ v₀ v₀' _ hlook₀
      have hnp := hnot_pref h₀ (.pair v₀ v₀') hlook₀ (fun h => by have := h .fst; simp [Val.lookup] at this)
      exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).1 v₀ v₀' hlook₀
    · intro h₀ v₀ τ₁' _ hlook₀
      have hnp := hnot_pref h₀ (.left v₀ τ₁') hlook₀ (fun h => by have := h .left; simp [Val.lookup] at this)
      exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.1 v₀ τ₁' hlook₀
    · intro h₀ v₀ τ₀' _ hlook₀
      have hnp := hnot_pref h₀ (.right v₀ τ₀') hlook₀ (fun h => by have := h .right; simp [Val.lookup] at this)
      exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.2.1 v₀ τ₀' hlook₀
    · intro h₀ ℓ v₀ _ hlook₀
      have hnp := hnot_pref h₀ (.borrowMut ℓ v₀) hlook₀ (fun h => by have := h .borrowMut; simp [Val.lookup] at this)
      exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod hsize hnp).2.2.2 ℓ v₀ hlook₀
    · intro h_bor h_loan ℓ τ w _ hlook_bor hlook_loan
      have hlook_bor_l : ∃ τ', Ω.lookup h_bor = some (.borrowShr ℓ τ') := by
        by_cases hne_bor : h_mod = h_bor
        · subst hne_bor; rw [hlook_new] at hlook_bor
          injection hlook_bor with hEq; injection hEq with hℓ _; subst hℓ
          exact ⟨τ₁, hlook_mod⟩
        · have hdisj_bor := Hole.disjoint_of_lookup_isAtomic_ne hlook_new hatom hlook_bor (Val.isAtomic_borrowShr ℓ) hne_bor
          exact ⟨τ, by rw [← State.lookup_of_update_disjoint hdisj_bor hupd_mod, hlook_bor]⟩
      obtain ⟨τ', hlook_bor_l⟩ := hlook_bor_l
      have hnp_loan := hnot_pref h_loan (.loanShr ℓ w) hlook_loan (fun h => by have := h .loanShr; simp [Val.lookup] at this)
      obtain ⟨w', hlook_loan_l⟩ := State.lookup_loanShr_update_of_not_isPrefixOf hlook_mod hupd_mod hnp_loan hlook_loan
      exact ⟨trivial, ℓ, τ', w', hlook_bor_l, hlook_loan_l⟩
    · intro h₀ ℓ v₀ _ hlook₀
      have hnp := hnot_pref h₀ (.loanShr ℓ v₀) hlook₀ (fun h => by have := h .loanShr; simp [Val.lookup] at this)
      obtain ⟨v₀', hlook_l⟩ := State.lookup_loanShr_update_of_not_isPrefixOf hlook_mod hupd_mod hnp hlook₀
      exact ⟨ℓ, v₀', hlook_l⟩
  · exact ResolvePlace.of_update_atomic_not_borrowShr_imm hlook_mod hupd_mod hsize hatom
      (fun _ _ h => by cases h) hres

theorem State.update_removeAbs_ne_absId
    (Ω : State) (absId : AbsId) {h : Hole} (w : Val) (hne : h.absId? ≠ some absId) :
    (Ω.removeAbs absId).update h w = (Ω.update h w).map (fun Ω' => Ω'.removeAbs absId) := by
  induction h generalizing w with
  | id _ => rfl
  | abs aId idx =>
    have hne_a : aId ≠ absId := fun e => hne (by simp [Hole.absId?, e])
    simp only [State.update, State.findAbs?_removeAbs_ne Ω hne_a]
    cases hfind : Ω.findAbs? aId with
    | none => rfl
    | some B =>
      split
      · simp [State.removeAbs_updateAbsVals]
      · rfl
  | step h' δ ih =>
    have hlook_eq := State.lookup_removeAbs_ne_absId Ω absId (h := h') hne
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hne]

theorem State.findAbs?_update_ne_absId
    {Ω Ω' : State} {h : Hole} {w : Val} {absId : AbsId}
    (hne : h.absId? ≠ some absId)
    (hupd : Ω.update h w = some Ω') :
    Ω'.findAbs? absId = Ω.findAbs? absId := by
  induction h generalizing w Ω' with
  | id _ =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; rfl
  | abs aId idx =>
    have hne_a : absId ≠ aId := fun e => hne (by simp [Hole.absId?, e])
    simp only [State.update] at hupd
    cases hfind : Ω.findAbs? aId with
    | none => simp [hfind] at hupd
    | some B =>
      simp only [hfind] at hupd
      split at hupd <;> try contradiction
      simp only [Option.some.injEq] at hupd; subst hupd
      exact State.findAbs?_updateAbsVals_ne Ω hne_a _
  | step _ δ ih =>
    cases δ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hne hupd

theorem finish_sharedBorrow_same_hole
    {S_l S_r : EnvState} {Ω'_r : State} {p : Place} {h : Hole} {v_l v_r v'_r : Val} {ℓ_r : Loan}
    (hS_l : S_l.WF)
    (hS_r : S_r.WF)
    (hres_l : ResolvePlace S_l.Ω .imm p h)
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (hlook_r : S_r.Ω.lookup h = some v_r)
    (hlook_eq : S_r.Ω.lookup h = S_l.Ω.lookup h)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep S_r.Ω v_r v'_r ℓ_r)
    (hupd_r : S_r.Ω.update h v'_r = some Ω'_r)
    (bound : Nat)
    (hlift : ∀ {ℓ : Loan} {w : Val} {Ω_a Ω_b : State} (x : Var) (hv_a? : Option HLLC.Val),
      S_l.Ω.update h (.loanShr ℓ w) = some Ω_a →
      S_r.Ω.update h (.loanShr ℓ w) = some Ω_b →
      Ω_a.lookup h = some (.loanShr ℓ w) →
      Ω_b.lookup h = some (.loanShr ℓ w) →
      EnvState.WF { Ω := Ω_a, ρ := S_l.ρ } →
      EnvState.WF { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_l.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? } →
      Ω_a (.var x) = none →
      Ω_b (.var x) = none →
      (∀ ℓ' w', Ω_a.findSharedLoanVal? ℓ' = some w' →
        (Ω_a.set (.var x) (.borrowShr ℓ v_l.ty)).findSharedLoanVal? ℓ' = some w') →
      (Ω_a = S_l.Ω ∧ Ω_b = S_r.Ω ∨ w = v_l ∧ bound ≤ ℓ ∧ S_l.Ω.FreshLoan ℓ ∧ S_r.Ω.FreshLoan ℓ) →
      ∃ ρ_res,
        StateRelEnv { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_l.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? }
                    { Ω := Ω_b.set (.var x) (.borrowShr ℓ v_l.ty), ρ := ρ_res } ∧
        AgreeSymBack S_r.ρ ρ_res) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace S_l.Ω .imm p h_l ∧
      S_l.Ω.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h_l v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ)
                     (.borrowShr ℓ_r v_r.ty) (S_r.stepTo Ω'_r S_r.ρ) := by
  have hv_eq : v_l = v_r := by
    rw [hlook_l] at hlook_eq; rw [hlook_eq] at hlook_r; exact Option.some.inj hlook_r
  subst hv_eq
  have huniq_l : h.UniqueAbsIn S_l.Ω := hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h
  have huniq_r : h.UniqueAbsIn S_r.Ω := hS_r.wf_Ω.allUniqueAbs.uniqueAbsIn h
  have hne_step : ∀ h', h ≠ .step h' .loanShr :=
    Hole.ne_step_loanShr_of_lookup_resolvePlace hS_l.wf_Ω hres_l hlook_l
  rcases hloan_r with ⟨w, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · have hupd_self_r := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_r
    rw [hupd_self_r] at hupd_r
    injection hupd_r with hEq; subst hEq
    have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l
    refine ⟨h, .loanShr ℓ_r w, .loanShr ℓ_r w, ℓ_r, S_l.Ω, hres_l, hlook_l, himm_r,
      Or.inl ⟨w, rfl, rfl⟩, hupd_self_l, fun x hv_a? hv_b? hx_l hx_r hev_a hev_b => ?_⟩
    have hwf_ax := hS_l.set_fresh_mkBor true hx_l
      (hS_l.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_l huniq_l) (.refl _) hev_a
    have hf_set : ∀ ℓ' w', S_l.Ω.findSharedLoanVal? ℓ' = some w' →
        (S_l.Ω.set (.var x) (.borrowShr ℓ_r w.ty)).findSharedLoanVal? ℓ' = some w' :=
      fun ℓ' _ hf => (State.findSharedLoanVal?_set_mkBor true ℓ_r w.ty hS_l.uniqueLoanShr hx_l ℓ').symm ▸ hf
    obtain ⟨ρ_res, hrel_step, hag⟩ :=
      hlift x hv_a? hupd_self_l hupd_self_r hlook_l hlook_r hS_l hwf_ax hx_l hx_r hf_set (Or.inl ⟨rfl, rfl⟩)
    exact StateRelEnv.close_mkBor_symBack_uniq true hS_l hS_r hlook_l hlook_r huniq_l huniq_r
      (.refl _) (.refl _) hx_l hx_r hev_a hev_b hrel_step hag
  · obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
      finish_sharedLoan_fresh_uniq_env true hS_l hS_r huniq_l hne_step huniq_r hne_step
        hlook_l hnot_r himm_r hlook_r hnot_r himm_r (.refl _) (.refl _) hfresh_r hupd_r bound
        (fun ℓ hfl_l hfl_r hle Ω_a Ω_b hupd_a hupd_b x hv_a? hv_b? hx_a hx_b hev_a hev_b => by
          change Ω_a (.var x) = none at hx_a
          change Ω_b (.var x) = none at hx_b
          have hlook_a := State.lookup_of_update hupd_a
          have hlook_b := State.lookup_of_update hupd_b
          have hwf_a := hS_l.wrap_loanShr_uniq hlook_l hnot_r hfl_l hupd_a huniq_l hne_step himm_r
          have hwf_b := hS_r.wrap_loanShr_uniq hlook_r hnot_r hfl_r hupd_b huniq_r hne_step himm_r
          have huniq_a := huniq_l.of_update hupd_a
          have huniq_b := huniq_r.of_update hupd_b
          have hwf_ax := hwf_a.set_fresh_mkBor true hx_a
            (hwf_a.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_a huniq_a) (.refl _) hev_a
          have hf_set : ∀ ℓ' w', Ω_a.findSharedLoanVal? ℓ' = some w' →
              (Ω_a.set (.var x) (.borrowShr ℓ v_l.ty)).findSharedLoanVal? ℓ' = some w' :=
            fun ℓ' _ hf => (State.findSharedLoanVal?_set_mkBor true ℓ v_l.ty hwf_a.uniqueLoanShr hx_a ℓ').symm ▸ hf
          obtain ⟨ρ_res, hrel_step, hag⟩ :=
            hlift x hv_a? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_ax hx_a hx_b hf_set
              (Or.inr ⟨rfl, hle, hfl_l, hfl_r⟩)
          exact StateRelEnv.close_mkBor_symBack_uniq true hwf_a hwf_b hlook_a hlook_b huniq_a huniq_b
            (.refl _) (.refl _) hx_a hx_b hev_a hev_b hrel_step hag)
    exact ⟨h, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_r, hloan_l, hupd_l, hval⟩

theorem ResolvePlace.decompose_not_mut_imm
    {Ω_r : State} {p : Place} {h_r : Hole}
    (hres_r : ResolvePlace Ω_r .imm p h_r)
    (hnotMut : ¬ ResolvePlace Ω_r .mut p h_r) :
    (∃ p' h_bor ℓ τ v, p = .deref p' ∧ ResolvePlaceIn Ω_r .imm p' h_bor ∧
      Ω_r.lookup h_bor = some (.borrowShr ℓ τ) ∧ Ω_r.lookup h_r = some (.loanShr ℓ v)) ∨
    (∃ p₀ h₀_r ℓ_b w_r vh,
      h_r = (h₀_r.step .loanShr).append vh ∧
      Ω_r.lookup h₀_r = some (.loanShr ℓ_b w_r) ∧
      (∀ Ω_l h₀_l ℓ_l,
        ResolvePlace Ω_l .imm p₀ h₀_l →
        Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_r) →
        ResolvePlace Ω_l .imm p ((h₀_l.step .loanShr).append vh)) ∧
      (ResolvePlace Ω_r .mut p₀ h₀_r ∨
       (∃ p' h_bor_r τ_b,
        p₀ = .deref p' ∧
        ResolvePlaceIn Ω_r .imm p' h_bor_r ∧
        Ω_r.lookup h_bor_r = some (.borrowShr ℓ_b τ_b)))) := by
  refine @ResolvePlace.rec Ω_r
    (fun k p h_r _ => k = .imm → ¬ ResolvePlace Ω_r .mut p h_r →
      (∃ p' h_bor ℓ τ v, p = .deref p' ∧ ResolvePlaceIn Ω_r .imm p' h_bor ∧
        Ω_r.lookup h_bor = some (.borrowShr ℓ τ) ∧ Ω_r.lookup h_r = some (.loanShr ℓ v)) ∨
      (∃ p₀ h₀_r ℓ_b w_r vh,
        h_r = (h₀_r.step .loanShr).append vh ∧
        Ω_r.lookup h₀_r = some (.loanShr ℓ_b w_r) ∧
        (∀ Ω_l h₀_l ℓ_l,
          ResolvePlace Ω_l .imm p₀ h₀_l →
          Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_r) →
          ResolvePlace Ω_l .imm p ((h₀_l.step .loanShr).append vh)) ∧
        (ResolvePlace Ω_r .mut p₀ h₀_r ∨
         (∃ p' h_bor_r τ_b,
          p₀ = .deref p' ∧
          ResolvePlaceIn Ω_r .imm p' h_bor_r ∧
          Ω_r.lookup h_bor_r = some (.borrowShr ℓ_b τ_b)))))
    (fun k p h_r _ => k = .imm → ¬ ResolvePlaceIn Ω_r .mut p h_r →
      (∃ p' h_bor ℓ τ v, p = .deref p' ∧ ResolvePlaceIn Ω_r .imm p' h_bor ∧
        Ω_r.lookup h_bor = some (.borrowShr ℓ τ) ∧ Ω_r.lookup h_r = some (.loanShr ℓ v)) ∨
      (∃ p₀ h₀_r ℓ_b w_r vh,
        h_r = (h₀_r.step .loanShr).append vh ∧
        Ω_r.lookup h₀_r = some (.loanShr ℓ_b w_r) ∧
        (∀ Ω_l h₀_l ℓ_l,
          ResolvePlace Ω_l .imm p₀ h₀_l →
          Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_r) →
          ResolvePlaceIn Ω_l .imm p ((h₀_l.step .loanShr).append vh)) ∧
        (ResolvePlace Ω_r .mut p₀ h₀_r ∨
         (∃ p' h_bor_r τ_b,
          p₀ = .deref p' ∧
          ResolvePlaceIn Ω_r .imm p' h_bor_r ∧
          Ω_r.lookup h_bor_r = some (.borrowShr ℓ_b τ_b)))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p h_r hres_r rfl hnotMut
  · intro _ _ _ hdom _ hnotMut
    exact False.elim (hnotMut (.base hdom))
  · intro _ _ _ _ _ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projPairFst hm hlook)) with
      ⟨_, _, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · exact Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .fst, rfl, hlook₀,
        fun Ω_l h₀_l ℓ_l hres₀ hlook₀_l => .projPairFst (hlift Ω_l h₀_l ℓ_l hres₀ hlook₀_l)
          ((State.lookup_step_loanShr_append_congr hlook₀_l hlook₀ vh).trans hlook), hbase⟩
  · intro _ _ _ _ _ _ hlook hfst ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projPairSnd hm hlook hfst)) with
      ⟨_, _, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · exact Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .snd, rfl, hlook₀,
        fun Ω_l h₀_l ℓ_l hres₀ hlook₀_l => .projPairSnd (hlift Ω_l h₀_l ℓ_l hres₀ hlook₀_l)
          ((State.lookup_step_loanShr_append_congr hlook₀_l hlook₀ vh).trans hlook) hfst, hbase⟩
  · intro _ _ _ _ _ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projSumLeft hm hlook)) with
      ⟨_, _, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · exact Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .left, rfl, hlook₀,
        fun Ω_l h₀_l ℓ_l hres₀ hlook₀_l => .projSumLeft (hlift Ω_l h₀_l ℓ_l hres₀ hlook₀_l)
          ((State.lookup_step_loanShr_append_congr hlook₀_l hlook₀ vh).trans hlook), hbase⟩
  · intro _ _ _ _ _ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projSumRight hm hlook)) with
      ⟨_, _, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · exact Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .right, rfl, hlook₀,
        fun Ω_l h₀_l ℓ_l hres₀ hlook₀_l => .projSumRight (hlift Ω_l h₀_l ℓ_l hres₀ hlook₀_l)
          ((State.lookup_step_loanShr_append_congr hlook₀_l hlook₀ vh).trans hlook), hbase⟩
  · intro _ _ _ _ _ _ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.derefMutBorrow (Or.inr rfl) hm hlook)) with
      ⟨_, _, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · exact Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .borrowMut, rfl, hlook₀,
        fun Ω_l h₀_l ℓ_l hres₀ hlook₀_l => .derefMutBorrow (Or.inl rfl) (hlift Ω_l h₀_l ℓ_l hres₀ hlook₀_l)
          ((State.lookup_step_loanShr_append_congr hlook₀_l hlook₀ vh).trans hlook), hbase⟩
  · intro p' h_bor _ ℓ τ v hp_bor hlook_bor hlook_loan _ _ _
    exact Or.inl ⟨p', h_bor, ℓ, τ, v, rfl, hp_bor, hlook_bor, hlook_loan⟩
  · intro _ _ _ _ ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.sub hm)) with
      h_dir | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · exact Or.inl h_dir
    · exact Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀,
        fun Ω_l h₀_l ℓ_l hres₀ hlook₀_l => .sub (hlift Ω_l h₀_l ℓ_l hres₀ hlook₀_l), hbase⟩
  · intro p' h' ℓ v _ hlook ih hk _
    by_cases hm : ResolvePlaceIn Ω_r .mut p' h'
    · have hm_res : ResolvePlace Ω_r .mut p' h' := by cases hm with | sub h => exact h
      exact Or.inr ⟨p', h', ℓ, v, .here, rfl, hlook,
        fun Ω_l h₀_l ℓ_l hres₀ hlook₀_l => .sharedLoan (.sub hres₀) hlook₀_l, Or.inl hm_res⟩
    · rcases ih hk hm with
        ⟨p'', h_bor, ℓ_b, τ_b, w_r, rfl, hp_bor, hlook_bor, hlook_loan⟩ |
        ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
      · rw [hlook_loan] at hlook; injection hlook with hEq; injection hEq with h₁ h₂; subst h₁ h₂
        exact Or.inr ⟨.deref p'', h', ℓ_b, w_r, .here, rfl, hlook_loan,
          fun Ω_l h₀_l ℓ_l hres₀ hlook₀_l => .sharedLoan (.sub hres₀) hlook₀_l,
          Or.inr ⟨p'', h_bor, τ_b, rfl, hp_bor, hlook_bor⟩⟩
      · exact Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .loanShr, rfl, hlook₀,
          fun Ω_l h₀_l ℓ_l hres₀ hlook₀_l => .sharedLoan (hlift Ω_l h₀_l ℓ_l hres₀ hlook₀_l)
            ((State.lookup_step_loanShr_append_congr hlook₀_l hlook₀ vh).trans hlook), hbase⟩

theorem ValHole.step_ne_loanShr_of_ne {δ₀ : ValStep} (h : δ₀ ≠ .loanShr)
    {vh vh' : ValHole} {δ : ValStep} (e : vh.step δ₀ = vh'.step δ) : δ ≠ .loanShr := by
  injection e with _ e_eq
  subst e_eq
  exact h

theorem ResolvePlace.decompose_not_mut_imm_rel
    {Ω_r : State} {p : Place} {h_r : Hole}
    (hres_r : ResolvePlace Ω_r .imm p h_r)
    (hnotMut : ¬ ResolvePlace Ω_r .mut p h_r) :
    (∃ p' h_bor ℓ τ v, p = .deref p' ∧ ResolvePlaceIn Ω_r .imm p' h_bor ∧
      Ω_r.lookup h_bor = some (.borrowShr ℓ τ) ∧ Ω_r.lookup h_r = some (.loanShr ℓ v)) ∨
    (∃ p₀ h₀_r ℓ_b w_r vh,
      h_r = (h₀_r.step .loanShr).append vh ∧
      Ω_r.lookup h₀_r = some (.loanShr ℓ_b w_r) ∧
      (∀ Ω_l h₀_l ℓ_l w_l vh_l,
        ResolvePlace Ω_l .imm p₀ h₀_l →
        Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_l) →
        Val.PathLift w_l w_r vh vh_l →
        ResolvePlace Ω_l .imm p ((h₀_l.step .loanShr).append vh_l)) ∧
      (ResolvePlace Ω_r .mut p₀ h₀_r ∨
       (∃ p' h_bor_r τ_b,
        p₀ = .deref p' ∧
        ResolvePlaceIn Ω_r .imm p' h_bor_r ∧
        Ω_r.lookup h_bor_r = some (.borrowShr ℓ_b τ_b)))) := by
  have hmain := @ResolvePlace.rec Ω_r
    (fun k p h_r _ => k = .imm → ¬ ResolvePlace Ω_r .mut p h_r →
      (∃ p' h_bor ℓ τ v, p = .deref p' ∧ ResolvePlaceIn Ω_r .imm p' h_bor ∧
        Ω_r.lookup h_bor = some (.borrowShr ℓ τ) ∧ Ω_r.lookup h_r = some (.loanShr ℓ v)) ∨
      (∃ p₀ h₀_r ℓ_b w_r vh,
        h_r = (h₀_r.step .loanShr).append vh ∧
        Ω_r.lookup h₀_r = some (.loanShr ℓ_b w_r) ∧
        (∀ Ω_l h₀_l ℓ_l w_l vh_l,
          ResolvePlace Ω_l .imm p₀ h₀_l →
          Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_l) →
          Val.PathLift w_l w_r vh vh_l →
          ResolvePlace Ω_l .imm p ((h₀_l.step .loanShr).append vh_l)) ∧
        (∀ vh' δ, vh = .step vh' δ → δ ≠ .loanShr) ∧
        (ResolvePlace Ω_r .mut p₀ h₀_r ∨
         (∃ p' h_bor_r τ_b,
          p₀ = .deref p' ∧
          ResolvePlaceIn Ω_r .imm p' h_bor_r ∧
          Ω_r.lookup h_bor_r = some (.borrowShr ℓ_b τ_b)))))
    (fun k p h_r _ => k = .imm → ¬ ResolvePlaceIn Ω_r .mut p h_r →
      (∃ p' h_bor ℓ τ v, p = .deref p' ∧ ResolvePlaceIn Ω_r .imm p' h_bor ∧
        Ω_r.lookup h_bor = some (.borrowShr ℓ τ) ∧ Ω_r.lookup h_r = some (.loanShr ℓ v)) ∨
      (∃ p₀ h₀_r ℓ_b w_r vh,
        h_r = (h₀_r.step .loanShr).append vh ∧
        Ω_r.lookup h₀_r = some (.loanShr ℓ_b w_r) ∧
        (∀ Ω_l h₀_l ℓ_l w_l vh_l,
          ResolvePlace Ω_l .imm p₀ h₀_l →
          Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_l) →
          Val.PathLiftIn w_l w_r vh vh_l →
          ResolvePlaceIn Ω_l .imm p ((h₀_l.step .loanShr).append vh_l)) ∧
        (ResolvePlace Ω_r .mut p₀ h₀_r ∨
         (∃ p' h_bor_r τ_b,
          p₀ = .deref p' ∧
          ResolvePlaceIn Ω_r .imm p' h_bor_r ∧
          Ω_r.lookup h_bor_r = some (.borrowShr ℓ_b τ_b)))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p h_r hres_r rfl hnotMut
  rcases hmain with h_dir | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, _, hbase⟩
  · exact Or.inl h_dir
  · exact Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
  · intro _ _ _ hdom _ hnotMut
    exact False.elim (hnotMut (.base hdom))
  · intro _ _ _ _ _ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projPairFst hm hlook)) with
      ⟨_, _, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .fst, rfl, hlook₀, ?_, (fun vh' δ => ValHole.step_ne_loanShr_of_ne (by decide)), hbase⟩
      intro Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath
      cases hpath with
      | projPairFst h_in hlook_r' hlook_l =>
        have hp_l := hlift Ω_l h₀_l ℓ_l w_l _ hres₀ hlook₀_l h_in
        have hlook_Ω_l := (State.lookup_step_loanShr_append hlook₀_l _).trans hlook_l
        exact .projPairFst hp_l hlook_Ω_l
  · intro _ _ _ _ _ _ hlook hfst ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projPairSnd hm hlook hfst)) with
      ⟨_, _, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .snd, rfl, hlook₀, ?_, (fun vh' δ => ValHole.step_ne_loanShr_of_ne (by decide)), hbase⟩
      intro Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath
      cases hpath with
      | projPairSnd h_in hlook_r' hlook_l hsz =>
        have hp_l := hlift Ω_l h₀_l ℓ_l w_l _ hres₀ hlook₀_l h_in
        have hlook_Ω_l := (State.lookup_step_loanShr_append hlook₀_l _).trans hlook_l
        have h_eq : w_r.lookup vh = _ := (State.lookup_step_loanShr_append hlook₀ vh).symm.trans hlook
        rw [hlook_r'] at h_eq; injection h_eq with heq; injection heq with heq₁ _; subst heq₁
        have hsz_l : _ = _ := hsz.trans hfst
        exact .projPairSnd hp_l hlook_Ω_l hsz_l
  · intro _ _ _ _ _ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projSumLeft hm hlook)) with
      ⟨_, _, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .left, rfl, hlook₀, ?_, (fun vh' δ => ValHole.step_ne_loanShr_of_ne (by decide)), hbase⟩
      intro Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath
      cases hpath with
      | projSumLeft h_in hlook_r' hlook_l =>
        have hp_l := hlift Ω_l h₀_l ℓ_l w_l _ hres₀ hlook₀_l h_in
        have hlook_Ω_l := (State.lookup_step_loanShr_append hlook₀_l _).trans hlook_l
        exact .projSumLeft hp_l hlook_Ω_l
  · intro _ _ _ _ _ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.projSumRight hm hlook)) with
      ⟨_, _, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .right, rfl, hlook₀, ?_, (fun vh' δ => ValHole.step_ne_loanShr_of_ne (by decide)), hbase⟩
      intro Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath
      cases hpath with
      | projSumRight h_in hlook_r' hlook_l =>
        have hp_l := hlift Ω_l h₀_l ℓ_l w_l _ hres₀ hlook₀_l h_in
        have hlook_Ω_l := (State.lookup_step_loanShr_append hlook₀_l _).trans hlook_l
        exact .projSumRight hp_l hlook_Ω_l
  · intro _ _ _ _ _ _ _ hlook ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.derefMutBorrow (Or.inr rfl) hm hlook)) with
      ⟨_, _, _, _, _, _, _, _, hloan⟩ | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hbase⟩
    · rw [hlook] at hloan; cases hloan
    · refine Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .borrowMut, rfl, hlook₀, ?_, (fun vh' δ => ValHole.step_ne_loanShr_of_ne (by decide)), hbase⟩
      intro Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath
      cases hpath with
      | derefMutBorrow h_in hlook_r' hlook_l =>
        have hp_l := hlift Ω_l h₀_l ℓ_l w_l _ hres₀ hlook₀_l h_in
        have hlook_Ω_l := (State.lookup_step_loanShr_append hlook₀_l _).trans hlook_l
        exact .derefMutBorrow (Or.inl rfl) hp_l hlook_Ω_l
  · intro p' h_bor _ ℓ τ v hp_bor hlook_bor hlook_loan _ _ _
    exact Or.inl ⟨p', h_bor, ℓ, τ, v, rfl, hp_bor, hlook_bor, hlook_loan⟩
  · intro _ _ _ _ ih hk hnotMut
    rcases ih hk (fun hm => hnotMut (.sub hm)) with
      h_dir | ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift, hnotLoan, hbase⟩
    · exact Or.inl h_dir
    · exact Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀,
        fun Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath =>
          ResolvePlaceIn.of_pathLiftIn_sub
            (fun vh_l' h => hlift Ω_l h₀_l ℓ_l w_l vh_l' hres₀ hlook₀_l h)
            hlook₀_l hpath hnotLoan, hbase⟩
  · intro p' h' ℓ v _ hlook ih hk _
    by_cases hm : ResolvePlaceIn Ω_r .mut p' h'
    · have hm_res : ResolvePlace Ω_r .mut p' h' := by cases hm with | sub h => exact h
      exact Or.inr ⟨p', h', ℓ, v, .here, rfl, hlook,
        fun Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath =>
          ResolvePlaceIn.of_pathLiftIn_here hres₀ hlook₀_l hpath, Or.inl hm_res⟩
    · rcases ih hk hm with
        ⟨p'', h_bor, ℓ_b, τ_b, w_r, rfl, hp_bor, hlook_bor, hlook_loan⟩ |
        ⟨p₀, h₀_r, ℓ_b, w_r, vh, rfl, hlook₀, hlift_ih, hbase⟩
      · rw [hlook_loan] at hlook; injection hlook with hEq; injection hEq with h₁ h₂; subst h₁ h₂
        exact Or.inr ⟨.deref p'', h', ℓ_b, w_r, .here, rfl, hlook_loan,
          fun Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath =>
            ResolvePlaceIn.of_pathLiftIn_here hres₀ hlook₀_l hpath,
          Or.inr ⟨p'', h_bor, τ_b, rfl, hp_bor, hlook_bor⟩⟩
      · exact Or.inr ⟨p₀, h₀_r, ℓ_b, w_r, .step vh .loanShr, rfl, hlook₀,
          fun Ω_l h₀_l ℓ_l w_l vh_l hres₀ hlook₀_l hpath =>
            ResolvePlaceIn.of_pathLiftIn_step_loanShr
              (fun vh_l' h => hlift_ih Ω_l h₀_l ℓ_l w_l vh_l' hres₀ hlook₀_l h)
              hlook₀_l hpath, hbase⟩

theorem sharedBorrow_reduce_to_loanShr
    {R : Loan → Loan → Prop}
    {S_l S_r : EnvState} {Ω'_r : State} {p : Place} {h_r : Hole}
    {v_r v'_r : Val} {ℓ_r : Loan}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hstep : State.ImmStepRel R S_l.Ω S_r.Ω)
    (hres_r : ResolvePlace S_r.Ω .imm p h_r)
    (hlook_r : S_r.Ω.lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep S_r.Ω v_r v'_r ℓ_r)
    (hupd_r : S_r.Ω.update h_r v'_r = some Ω'_r)
    (h_in_case : ∀ (p₀ : Place) h₀_r ℓ_b w_r vh,
      h_r = (h₀_r.step .loanShr).append vh →
      S_r.Ω.lookup h₀_r = some (.loanShr ℓ_b w_r) →
      w_r.lookup vh = some v_r →
      ((h₀_r.root = .id (.var p₀.rootVar) ∧
        h₀_r.insideAbs = Bool.false ∧
        h₀_r.insideSharedValue = Bool.false ∧
        ∀ ℓ_l, S_l.Ω.lookup h₀_r = some (.loanShr ℓ_l w_r) →
          ResolvePlace S_l.Ω .imm p ((h₀_r.step .loanShr).append vh)) ∨
       (∃ ℓ_l, R ℓ_l ℓ_b ∧
        ∀ h₀_l, S_l.Ω.lookup h₀_l = some (.loanShr ℓ_l w_r) →
          ResolvePlace S_l.Ω .imm p ((h₀_l.step .loanShr).append vh))) →
      ∃ h_l v_l v'_l ℓ_l Ω'_l,
        ResolvePlace S_l.Ω .imm p h_l ∧
        S_l.Ω.lookup h_l = some v_l ∧
        v_l.canTakeImmBor = Bool.true ∧
        SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
        S_l.Ω.update h_l v'_l = some Ω'_l ∧
        ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ)
                       (.borrowShr ℓ_r v_r.ty) (S_r.stepTo Ω'_r S_r.ρ)) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace S_l.Ω .imm p h_l ∧
      S_l.Ω.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h_l v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ)
                     (.borrowShr ℓ_r v_r.ty) (S_r.stepTo Ω'_r S_r.ρ) := by
  by_cases h_mut : ResolvePlace S_r.Ω .mut p h_r
  · have hres_l_mut : ResolvePlace S_l.Ω .mut p h_r :=
      h_mut.of_stateRelEnv_ne_imm hrel (by decide)
    have ⟨hroot, _, hnotShr, _, _⟩ :=
      ResolvePlace.root_and_flags_of_ne_imm h_mut (by decide)
    obtain ⟨v_l, hlook_l, hrel_v⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
    have himm_l : v_l.canTakeImmBor = Bool.true := hrel_v.2.2.2.1 himm_r
    obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
      shrResBorrow_preserves_holds_env true hS_l hrel hres_l_mut hlook_l himm_l hlook_r himm_r hloan_r hupd_r
    exact ⟨h_r, v_l, v'_l, ℓ_l, Ω'_l, ResolvePlace.imm_of_mut hres_l_mut, hlook_l,
      himm_l, hloan_l, hupd_l, hval⟩
  · rcases ResolvePlace.decompose_not_mut_imm hres_r h_mut with
      ⟨p', h_bor, ℓ_bor, τ_bor, w_r, rfl, hp_bor, hlook_bor, hlook_loan⟩ |
      ⟨p₀, h₀_r, ℓ_b, w_r, vh, heq_hr, hlook₀_r, hlift, hbase⟩
    · rw [hlook_loan] at hlook_r
      injection hlook_r with hEq_v; subst hEq_v
      rcases hloan_r with ⟨_, hEq_loan, rfl⟩ | ⟨hnot_loan, _, _⟩
      · injection hEq_loan with hEq_ℓ _
        subst hEq_ℓ
        have hS_r := hrel.preserves_wf hS_l
        rw [State.update_self_of_lookup_uniqueAbsIn (hS_r.wf_Ω.allUniqueAbs.uniqueAbsIn h_r) hlook_loan] at hupd_r
        injection hupd_r with hEq_Ω; subst hEq_Ω
        obtain ⟨h_bor_l, τ_bor_l, h_l, ℓ_l, w_l, hp_bor_l, hlook_bor_l, hlook_loan_l, himm_l, hval⟩ :=
          sharedBorrow_deref_preserves hS_l hrel hp_bor hlook_bor hlook_loan himm_r
        have hupd_l : S_l.Ω.update h_l (.loanShr ℓ_l w_l) = some S_l.Ω :=
          State.update_self_of_lookup_uniqueAbsIn (hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_l) hlook_loan_l
        exact ⟨h_l, .loanShr ℓ_l w_l, .loanShr ℓ_l w_l, ℓ_l, S_l.Ω,
          .derefSharedBorrow hp_bor_l hlook_bor_l hlook_loan_l, hlook_loan_l, himm_l,
          Or.inl ⟨w_l, rfl, rfl⟩, hupd_l, hval⟩
      · exact False.elim (hnot_loan ℓ_bor w_r rfl)
    · have hstep_r : S_r.Ω.lookup (h₀_r.step .loanShr) = some w_r := by simp [State.lookup, hlook₀_r]
      have hlook_vh : w_r.lookup vh = some v_r := by
        rw [← State.lookup_append hstep_r vh, ← heq_hr, hlook_r]
      refine h_in_case p₀ h₀_r ℓ_b w_r vh heq_hr hlook₀_r hlook_vh ?_
      rcases hbase with hm₀ | ⟨p', h_bor_r, τ_b, rfl, hp_bor_r, hlook_bor_r⟩
      · have hres₀_l : ResolvePlace S_l.Ω .imm p₀ h₀_r :=
          ResolvePlace.imm_of_mut (hm₀.of_stateRelEnv_ne_imm hrel (by decide))
        have ⟨hroot₀, hnotAbs₀, hnotShr₀, _, _⟩ :=
          ResolvePlace.root_and_flags_of_ne_imm hm₀ (by decide)
        exact Or.inl ⟨hroot₀, hnotAbs₀, hnotShr₀,
          fun ℓ_l hlook₀_l => hlift S_l.Ω h₀_r ℓ_l hres₀_l hlook₀_l⟩
      · obtain ⟨h_b0, u_b0, hp_b0, hlook_b0, hrel_b0⟩ :=
          ResolvePlaceIn.of_immStepRel hstep hp_bor_r hlook_bor_r
        obtain ⟨h_bor_l, ℓ_l, τ_bor_l, hp_bor_l, hlook_bor_l, hR, _⟩ :=
          ResolvePlaceIn.strip_borrowShr_of_immValRel hp_b0 hlook_b0 hrel_b0 rfl
        exact Or.inr ⟨ℓ_l, hR, fun h₀_l hlook₀_l =>
          hlift S_l.Ω h₀_l ℓ_l (.derefSharedBorrow hp_bor_l hlook_bor_l hlook₀_l) hlook₀_l⟩

theorem sharedBorrow_reduce_to_loanShr_rel
    {R : Loan → Loan → Prop}
    {S_l S_r : EnvState} {Ω'_r : State} {p : Place} {h_r : Hole}
    {v_r v'_r : Val} {ℓ_r : Loan}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hstep : State.ImmStepRel R S_l.Ω S_r.Ω)
    (hres_r : ResolvePlace S_r.Ω .imm p h_r)
    (hlook_r : S_r.Ω.lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep S_r.Ω v_r v'_r ℓ_r)
    (hupd_r : S_r.Ω.update h_r v'_r = some Ω'_r)
    (h_in_case : ∀ (p₀ : Place) h₀_r ℓ_b w_r vh,
      h_r = (h₀_r.step .loanShr).append vh →
      S_r.Ω.lookup h₀_r = some (.loanShr ℓ_b w_r) →
      w_r.lookup vh = some v_r →
      ((h₀_r.root = .id (.var p₀.rootVar) ∧
        h₀_r.insideAbs = Bool.false ∧
        h₀_r.insideSharedValue = Bool.false ∧
        ∀ ℓ_l w_l vh_l,
          S_l.Ω.lookup h₀_r = some (.loanShr ℓ_l w_l) →
          Val.PathLift w_l w_r vh vh_l →
          ResolvePlace S_l.Ω .imm p ((h₀_r.step .loanShr).append vh_l)) ∨
       (∃ ℓ_l, R ℓ_l ℓ_b ∧
        ∀ h₀_l w_l vh_l,
          S_l.Ω.lookup h₀_l = some (.loanShr ℓ_l w_l) →
          Val.PathLift w_l w_r vh vh_l →
          ResolvePlace S_l.Ω .imm p ((h₀_l.step .loanShr).append vh_l))) →
      ∃ h_l v_l v'_l ℓ_l Ω'_l,
        ResolvePlace S_l.Ω .imm p h_l ∧
        S_l.Ω.lookup h_l = some v_l ∧
        v_l.canTakeImmBor = Bool.true ∧
        SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
        S_l.Ω.update h_l v'_l = some Ω'_l ∧
        ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ)
                       (.borrowShr ℓ_r v_r.ty) (S_r.stepTo Ω'_r S_r.ρ)) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace S_l.Ω .imm p h_l ∧
      S_l.Ω.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h_l v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ)
                     (.borrowShr ℓ_r v_r.ty) (S_r.stepTo Ω'_r S_r.ρ) := by
  by_cases h_mut : ResolvePlace S_r.Ω .mut p h_r
  · have hres_l_mut : ResolvePlace S_l.Ω .mut p h_r :=
      h_mut.of_stateRelEnv_ne_imm hrel (by decide)
    have ⟨hroot, _, hnotShr, _, _⟩ :=
      ResolvePlace.root_and_flags_of_ne_imm h_mut (by decide)
    obtain ⟨v_l, hlook_l, hrel_v⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
    have himm_l : v_l.canTakeImmBor = Bool.true := hrel_v.2.2.2.1 himm_r
    obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
      shrResBorrow_preserves_holds_env true hS_l hrel hres_l_mut hlook_l himm_l hlook_r himm_r hloan_r hupd_r
    exact ⟨h_r, v_l, v'_l, ℓ_l, Ω'_l, ResolvePlace.imm_of_mut hres_l_mut, hlook_l,
      himm_l, hloan_l, hupd_l, hval⟩
  · rcases ResolvePlace.decompose_not_mut_imm_rel hres_r h_mut with
      ⟨p', h_bor, ℓ_bor, τ_bor, w_r, rfl, hp_bor, hlook_bor, hlook_loan⟩ |
      ⟨p₀, h₀_r, ℓ_b, w_r, vh, heq_hr, hlook₀_r, hlift, hbase⟩
    · rw [hlook_loan] at hlook_r
      injection hlook_r with hEq_v; subst hEq_v
      rcases hloan_r with ⟨_, hEq_loan, rfl⟩ | ⟨hnot_loan, _, _⟩
      · injection hEq_loan with hEq_ℓ _
        subst hEq_ℓ
        have hS_r := hrel.preserves_wf hS_l
        rw [State.update_self_of_lookup_uniqueAbsIn (hS_r.wf_Ω.allUniqueAbs.uniqueAbsIn h_r) hlook_loan] at hupd_r
        injection hupd_r with hEq_Ω; subst hEq_Ω
        obtain ⟨h_bor_l, τ_bor_l, h_l, ℓ_l, w_l, hp_bor_l, hlook_bor_l, hlook_loan_l, himm_l, hval⟩ :=
          sharedBorrow_deref_preserves hS_l hrel hp_bor hlook_bor hlook_loan himm_r
        have hupd_l : S_l.Ω.update h_l (.loanShr ℓ_l w_l) = some S_l.Ω :=
          State.update_self_of_lookup_uniqueAbsIn (hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_l) hlook_loan_l
        exact ⟨h_l, .loanShr ℓ_l w_l, .loanShr ℓ_l w_l, ℓ_l, S_l.Ω,
          .derefSharedBorrow hp_bor_l hlook_bor_l hlook_loan_l, hlook_loan_l, himm_l,
          Or.inl ⟨w_l, rfl, rfl⟩, hupd_l, hval⟩
      · exact False.elim (hnot_loan ℓ_bor w_r rfl)
    · have hstep_r : S_r.Ω.lookup (h₀_r.step .loanShr) = some w_r := by simp [State.lookup, hlook₀_r]
      have hlook_vh : w_r.lookup vh = some v_r := by
        rw [← State.lookup_append hstep_r vh, ← heq_hr, hlook_r]
      refine h_in_case p₀ h₀_r ℓ_b w_r vh heq_hr hlook₀_r hlook_vh ?_
      rcases hbase with hm₀ | ⟨p', h_bor_r, τ_b, rfl, hp_bor_r, hlook_bor_r⟩
      · have hres₀_l : ResolvePlace S_l.Ω .imm p₀ h₀_r :=
          ResolvePlace.imm_of_mut (hm₀.of_stateRelEnv_ne_imm hrel (by decide))
        have ⟨hroot₀, hnotAbs₀, hnotShr₀, _, _⟩ :=
          ResolvePlace.root_and_flags_of_ne_imm hm₀ (by decide)
        exact Or.inl ⟨hroot₀, hnotAbs₀, hnotShr₀,
          fun ℓ_l w_l vh_l hlook₀_l hlift_path => hlift S_l.Ω h₀_r ℓ_l w_l vh_l hres₀_l hlook₀_l hlift_path⟩
      · obtain ⟨h_b0, u_b0, hp_b0, hlook_b0, hrel_b0⟩ :=
          ResolvePlaceIn.of_immStepRel hstep hp_bor_r hlook_bor_r
        obtain ⟨h_bor_l, ℓ_l, τ_bor_l, hp_bor_l, hlook_bor_l, hR, _⟩ :=
          ResolvePlaceIn.strip_borrowShr_of_immValRel hp_b0 hlook_b0 hrel_b0 rfl
        exact Or.inr ⟨ℓ_l, hR, fun h₀_l w_l vh_l hlook₀_l hlift_path =>
          hlift S_l.Ω h₀_l ℓ_l w_l vh_l (.derefSharedBorrow hp_bor_l hlook_bor_l hlook₀_l) hlook₀_l hlift_path⟩

theorem finish_sharedBorrow_loanShr_pair
    {S_l S_r : EnvState} {Ω'_r : State} {p : Place} {h₀_l h₀_r : Hole} {ℓ_l ℓ_b ℓ_r : Loan}
    {w_r v_r v'_r : Val} {vh : ValHole}
    (hS_l : S_l.WF)
    (hS_r : S_r.WF)
    (hlook₀_l : S_l.Ω.lookup h₀_l = some (.loanShr ℓ_l w_r))
    (hlook₀_r : S_r.Ω.lookup h₀_r = some (.loanShr ℓ_b w_r))
    (hlook_vh : w_r.lookup vh = some v_r)
    (hres_l : ResolvePlace S_l.Ω .imm p ((h₀_l.step .loanShr).append vh))
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep S_r.Ω v_r v'_r ℓ_r)
    (hupd_r : S_r.Ω.update ((h₀_r.step .loanShr).append vh) v'_r = some Ω'_r)
    (bound : Nat)
    (hstep : ∀ ℓ w'_r Ω_a Ω_b (x : Var) (hv_a? : Option HLLC.Val),
      S_l.Ω.update h₀_l (.loanShr ℓ_l w'_r) = some Ω_a →
      S_r.Ω.update h₀_r (.loanShr ℓ_b w'_r) = some Ω_b →
      EnvState.WF { Ω := Ω_a, ρ := S_l.ρ } →
      EnvState.WF { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? } →
      Ω_a (.var x) = none →
      Ω_b (.var x) = none →
      (∀ ℓ' w', Ω_a.findSharedLoanVal? ℓ' = some w' →
        (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty)).findSharedLoanVal? ℓ' = some w') →
      ((w'_r = w_r ∧ Ω_a = S_l.Ω ∧ Ω_b = S_r.Ω ∧ (∃ w₀, v_r = .loanShr ℓ w₀)) ∨
       (w_r.update vh (.loanShr ℓ v_r) = some w'_r ∧
        bound ≤ ℓ ∧ S_l.Ω.FreshLoan ℓ ∧ S_r.Ω.FreshLoan ℓ)) →
      ∃ ρ_res,
        StateRelEnv { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? }
                    { Ω := Ω_b.set (.var x) (.borrowShr ℓ v_r.ty), ρ := ρ_res } ∧
        AgreeSymBack S_r.ρ ρ_res) :
    ∃ h_l v_l v'_l ℓ_out Ω'_l,
      ResolvePlace S_l.Ω .imm p h_l ∧
      S_l.Ω.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_out ∧
      S_l.Ω.update h_l v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_out v_l.ty) (S_l.stepTo Ω'_l S_l.ρ)
                     (.borrowShr ℓ_r v_r.ty) (S_r.stepTo Ω'_r S_r.ρ) := by
  have hstep_l : S_l.Ω.lookup (h₀_l.step .loanShr) = some w_r := by simp [State.lookup, hlook₀_l]
  have hstep_r : S_r.Ω.lookup (h₀_r.step .loanShr) = some w_r := by simp [State.lookup, hlook₀_r]
  have hlook_l : S_l.Ω.lookup ((h₀_l.step .loanShr).append vh) = some v_r := by
    rw [State.lookup_append hstep_l vh, hlook_vh]
  have hlook_r : S_r.Ω.lookup ((h₀_r.step .loanShr).append vh) = some v_r := by
    rw [State.lookup_append hstep_r vh, hlook_vh]
  have huniq_l := hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn ((h₀_l.step .loanShr).append vh)
  have huniq_r := hS_r.wf_Ω.allUniqueAbs.uniqueAbsIn ((h₀_r.step .loanShr).append vh)
  have hne_step_l : ∀ h', (h₀_l.step .loanShr).append vh ≠ .step h' .loanShr :=
    Hole.ne_step_loanShr_of_lookup_resolvePlace hS_l.wf_Ω hres_l hlook_l
  have hne_step_r : ∀ h', (h₀_r.step .loanShr).append vh ≠ .step h' .loanShr := by
    cases vh with
    | here => exact fun _ _ => absurd rfl (hne_step_l h₀_l)
    | step vh' δ =>
      intro h' he; cases δ <;> simp [Hole.append] at he
      exact hne_step_l ((h₀_l.step .loanShr).append vh') rfl
  rcases hloan_r with ⟨w₀, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
  · have hupd_self_r := State.update_self_of_lookup_uniqueAbsIn huniq_r hlook_r
    rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
    have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq_l hlook_l
    have hupd₀_l := State.update_self_of_lookup_uniqueAbsIn (hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h₀_l) hlook₀_l
    have hupd₀_r := State.update_self_of_lookup_uniqueAbsIn (hS_r.wf_Ω.allUniqueAbs.uniqueAbsIn h₀_r) hlook₀_r
    refine ⟨_, .loanShr ℓ_r w₀, .loanShr ℓ_r w₀, ℓ_r, S_l.Ω, hres_l, hlook_l, himm_r,
      Or.inl ⟨w₀, rfl, rfl⟩, hupd_self_l, fun x hv_a? hv_b? hx_l hx_r hev_a hev_b => ?_⟩
    have hwf_ax := hS_l.set_fresh_mkBor true hx_l
      (hS_l.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_l huniq_l) (.refl _) hev_a
    have hf_set : ∀ ℓ' w', S_l.Ω.findSharedLoanVal? ℓ' = some w' →
        (S_l.Ω.set (.var x) (.borrowShr ℓ_r w₀.ty)).findSharedLoanVal? ℓ' = some w' :=
      fun ℓ' _ hf => (State.findSharedLoanVal?_set_mkBor true ℓ_r w₀.ty hS_l.uniqueLoanShr hx_l ℓ').symm ▸ hf
    obtain ⟨ρ_res, hrel_step, hag⟩ :=
      hstep ℓ_r w_r S_l.Ω S_r.Ω x hv_a? hupd₀_l hupd₀_r hS_l hwf_ax hx_l hx_r hf_set
        (Or.inl ⟨rfl, rfl, rfl, ⟨w₀, rfl⟩⟩)
    exact StateRelEnv.close_mkBor_symBack_uniq true hS_l hS_r hlook_l hlook_r huniq_l huniq_r
      (.refl _) (.refl _) hx_l hx_r hev_a hev_b hrel_step hag
  · obtain ⟨v'_l, ℓ_out, Ω'_l, hloan_l, hupd_l, hval⟩ :=
      finish_sharedLoan_fresh_uniq_env true hS_l hS_r huniq_l hne_step_l huniq_r hne_step_r
        hlook_l hnot_r himm_r hlook_r hnot_r himm_r (.refl _) (.refl _) hfresh_r hupd_r bound
        (fun ℓ hfl_l hfl_r hle Ω_a Ω_b hupd_a hupd_b x hv_a? hv_b? hx_a hx_b hev_a hev_b => by
          change Ω_a (.var x) = none at hx_a
          change Ω_b (.var x) = none at hx_b
          obtain ⟨w'_r, hw_upd, _⟩ := Val.update_lookup_self w_r vh hlook_vh (.loanShr ℓ v_r)
          have hupd_a0 : S_l.Ω.update h₀_l (.loanShr ℓ_l w'_r) = some Ω_a := by
            rw [State.update_append hstep_l vh hw_upd] at hupd_a
            simpa [State.update, hlook₀_l] using hupd_a
          have hupd_b0 : S_r.Ω.update h₀_r (.loanShr ℓ_b w'_r) = some Ω_b := by
            rw [State.update_append hstep_r vh hw_upd] at hupd_b
            simpa [State.update, hlook₀_r] using hupd_b
          have hlook_a := State.lookup_of_update hupd_a
          have hlook_b := State.lookup_of_update hupd_b
          have hwf_a := hS_l.wrap_loanShr_uniq hlook_l hnot_r hfl_l hupd_a huniq_l hne_step_l himm_r
          have hwf_b := hS_r.wrap_loanShr_uniq hlook_r hnot_r hfl_r hupd_b huniq_r hne_step_r himm_r
          have huniq_a := huniq_l.of_update hupd_a
          have huniq_b := huniq_r.of_update hupd_b
          have hwf_ax := hwf_a.set_fresh_mkBor true hx_a
            (hwf_a.findSharedLoanVal?_of_lookup_loanShr_uniq hlook_a huniq_a) (.refl _) hev_a
          have hf_set : ∀ ℓ' w', Ω_a.findSharedLoanVal? ℓ' = some w' →
              (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty)).findSharedLoanVal? ℓ' = some w' :=
            fun ℓ' _ hf => (State.findSharedLoanVal?_set_mkBor true ℓ v_r.ty hwf_a.uniqueLoanShr hx_a ℓ').symm ▸ hf
          obtain ⟨ρ_res, hrel_step, hag⟩ :=
            hstep ℓ w'_r Ω_a Ω_b x hv_a? hupd_a0 hupd_b0 hwf_a hwf_ax hx_a hx_b hf_set
              (Or.inr ⟨hw_upd, hle, hfl_l, hfl_r⟩)
          exact StateRelEnv.close_mkBor_symBack_uniq true hwf_a hwf_b hlook_a hlook_b huniq_a huniq_b
            (.refl _) (.refl _) hx_a hx_b hev_a hev_b hrel_step hag)
    exact ⟨_, v_r, v'_l, ℓ_out, Ω'_l, hres_l, hlook_l, himm_r, hloan_l, hupd_l, hval⟩

theorem Val.hasOuterLoan_of_update_imp
    {u u' u₀ u₀' : Val} {vh : ValHole}
    (hlook : u.lookup vh = some u₀)
    (hupd : u.update vh u₀' = some u')
    (himp : u₀.hasOuterLoan = Bool.false → u₀'.hasOuterLoan = Bool.false) :
    u.hasOuterLoan = Bool.false → u'.hasOuterLoan = Bool.false := by
  induction vh generalizing u₀ u₀' u' with
  | here =>
    simp [Val.lookup, Val.update] at hlook hupd
    subst hlook hupd
    exact himp
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (fun h => by simp [Val.hasOuterLoan] at h ⊢; exact ⟨himp h.1, h.2⟩)
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (fun h => by simp [Val.hasOuterLoan] at h ⊢; exact ⟨h.1, himp h.2⟩)
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd himp
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd himp
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (fun _ => rfl)
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd (fun h => by cases h)

theorem Val.hasOuterLoan_update_loanShr
    {u u' w w' : Val} {vh : ValHole} {ℓ : Loan}
    (hnoOuter : u.hasOuterLoan = Bool.false)
    (hlook : u.lookup vh = some (.loanShr ℓ w))
    (hupd : u.update vh (.loanShr ℓ w') = some u') :
    u'.hasOuterLoan = Bool.false :=
  Val.hasOuterLoan_of_update_imp hlook hupd (fun h => by cases h) hnoOuter

theorem Hole.disjoint_of_atomic_and_loanShr
    {Ω : State} {h_atom h_loan : Hole} {v_atom w : Val} {ℓ : Loan}
    (hlook_atom : Ω.lookup h_atom = some v_atom)
    (hatom : v_atom.IsAtomic)
    (hnot_loan : v_atom ≠ .loanShr ℓ w)
    (hlook_loan : Ω.lookup h_loan = some (.loanShr ℓ w))
    (hnot_shr : h_atom.insideSharedValue = Bool.false) :
    h_atom.Disjoint h_loan := by
  refine ⟨fun hp₁ => ?_, fun hp₂ => ?_⟩
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₁
    rw [State.lookup_append hlook_atom vh] at hlook_loan
    obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic hatom hlook_loan
    exact hnot_loan hEq.symm
  · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · rw [Hole.append_here, hlook_loan] at hlook_atom
      injection hlook_atom with hEq; exact hnot_loan hEq.symm
    · rw [Hole.append_prepend] at hlook_atom hnot_shr
      cases δ with
      | loanShr =>
        have hin : ∀ vh₀, ((h_loan.step .loanShr).append vh₀).insideSharedValue = Bool.true := by
          intro vh₀
          induction vh₀ with
          | here => rfl
          | step _ _ ih => simp [Hole.insideSharedValue, ih]
        rw [hin vh'] at hnot_shr; cases hnot_shr
      | fst | snd | left | right | borrowMut =>
        rw [State.lookup_append_none (by simp [State.lookup, hlook_loan]) vh'] at hlook_atom
        cases hlook_atom

theorem ResolvePlace.of_update_reborrowMutBorrow_imm
    {Ω Ω' : State} {p : Place} {h h_mod : Hole} {ℓ₀ ℓ₁ : Loan} {v_inner : Val}
    (hlook_mod : Ω.lookup h_mod = some (.borrowMut ℓ₀ v_inner))
    (hupd_mod : Ω.update h_mod (.borrowMut ℓ₁ v_inner) = some Ω')
    (hres : ResolvePlace Ω' .imm p h) :
    ResolvePlace Ω .imm p h := by
  have hlook_new := State.lookup_of_update hupd_mod
  have hpref_eq : ∀ {vh : ValHole} {w₀ : Val},
      Ω'.lookup (h_mod.append vh) = some w₀ →
      (vh = .here ∧ w₀ = .borrowMut ℓ₁ v_inner) ∨
      (Ω.lookup (h_mod.append vh) = some w₀) := by
    intro vh w₀ hlook₀
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · rw [Hole.append_here, hlook_new] at hlook₀
      injection hlook₀ with hEq
      exact Or.inl ⟨rfl, hEq.symm⟩
    · rw [Hole.append_prepend] at hlook₀ ⊢
      cases δ with
      | borrowMut =>
        have hstep_new : Ω'.lookup (h_mod.step .borrowMut) = some v_inner := by
          simp [State.lookup, hlook_new]
        have hstep_old : Ω.lookup (h_mod.step .borrowMut) = some v_inner := by
          simp [State.lookup, hlook_mod]
        rw [State.lookup_append hstep_new vh'] at hlook₀
        rw [State.lookup_append hstep_old vh']
        exact Or.inr hlook₀
      | fst | snd | left | right | loanShr =>
        rw [State.lookup_append_none (by simp [State.lookup, hlook_new]) vh'] at hlook₀
        contradiction
  refine (ResolvePlace.of_same_hole_imm (Ω_l := Ω) (fun _ => True) hres
    (fun _ => trivial) (fun _ _ _ => trivial) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
  · intro x hdom
    simp only [State.inDom, Option.isSome_iff_ne_none, ne_eq] at hdom ⊢
    rwa [← State.update_eq_none_iff hlook_mod hupd_mod (.var x)]
  · intro h₀ v₀ v₁ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨_, hEq⟩ | hlook_old
      · cases hEq
      · exact ⟨v₀, v₁, hlook_old, rfl⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).1 v₀ v₁ hlook₀
  · intro h₀ v₀ τ₁ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨_, hEq⟩ | hlook_old
      · cases hEq
      · exact ⟨v₀, hlook_old⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).2.1 v₀ τ₁ hlook₀
  · intro h₀ v₀ τ₀ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨_, hEq⟩ | hlook_old
      · cases hEq
      · exact ⟨v₀, hlook_old⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).2.2.1 v₀ τ₀ hlook₀
  · intro h₀ ℓ v₀ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨rfl, hEq⟩ | hlook_old
      · injection hEq with _ hv_eq; subst hv_eq; exact ⟨ℓ₀, v₀, hlook_mod⟩
      · exact ⟨ℓ, v₀, hlook_old⟩
    · exact (State.lookup_update_of_not_isPrefixOf hlook_mod hupd_mod rfl hp).2.2.2 ℓ v₀ hlook₀
  · intro h_bor h_loan ℓ τ w _ hlook_bor hlook_loan
    have hlook_bor_l : Ω.lookup h_bor = some (.borrowShr ℓ τ) := by
      by_cases hp : h_mod.IsPrefixOf h_bor
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases hpref_eq hlook_bor with ⟨_, hEq⟩ | hlook_old
        · cases hEq
        · exact hlook_old
      · have hnp₂ : ¬ h_bor.IsPrefixOf h_mod := by
          intro hp₂
          obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₂
          rw [State.lookup_append hlook_bor vh] at hlook_new
          obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ) hlook_new
          cases hEq
        rw [← State.lookup_of_update_disjoint ⟨hp, hnp₂⟩ hupd_mod, hlook_bor]
    have hlook_loan_l : ∃ w', Ω.lookup h_loan = some (.loanShr ℓ w') := by
      by_cases hp : h_mod.IsPrefixOf h_loan
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        rcases hpref_eq hlook_loan with ⟨_, hEq⟩ | hlook_old
        · cases hEq
        · exact ⟨w, hlook_old⟩
      · exact State.lookup_loanShr_update_of_not_isPrefixOf hlook_mod hupd_mod hp hlook_loan
    obtain ⟨w', hlook_loan_l⟩ := hlook_loan_l
    exact ⟨trivial, ℓ, τ, w', hlook_bor_l, hlook_loan_l⟩
  · intro h₀ ℓ v₀ _ hlook₀
    by_cases hp : h_mod.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      rcases hpref_eq hlook₀ with ⟨_, hEq⟩ | hlook_old
      · cases hEq
      · exact ⟨ℓ, v₀, hlook_old⟩
    · obtain ⟨v₀', hlook_l⟩ := State.lookup_loanShr_update_of_not_isPrefixOf hlook_mod hupd_mod hp hlook₀
      exact ⟨ℓ, v₀', hlook_l⟩

theorem freshLoan_and_ne_of_loanShr_pair_cases
    {Ω_l Ω_a Ω_r Ω_b : State} {h₀_l : Hole} {ℓ₀ ℓ_l ℓ : Loan} {w_r w'_r v_r : Val} {vh : ValHole}
    (hfl : Ω_l.FreshLoan ℓ₀)
    (hlook₀_l : Ω_l.lookup h₀_l = some (.loanShr ℓ_l w_r))
    (hlook_vh : w_r.lookup vh = some v_r)
    (hupd_a : Ω_l.update h₀_l (.loanShr ℓ_l w'_r) = some Ω_a)
    (hcases :
      (w'_r = w_r ∧ Ω_a = Ω_l ∧ Ω_b = Ω_r ∧ (∃ w₀, v_r = .loanShr ℓ w₀)) ∨
      (w_r.update vh (.loanShr ℓ v_r) = some w'_r ∧
       (ℓ₀ + 1) ≤ ℓ ∧ Ω_l.FreshLoan ℓ ∧ Ω_r.FreshLoan ℓ)) :
    Ω_a.FreshLoan ℓ₀ ∧ ℓ₀ ≠ ℓ := by
  have hstep_l : Ω_l.lookup (h₀_l.step .loanShr) = some w_r := by simp [State.lookup, hlook₀_l]
  have hlook_hr : Ω_l.lookup ((h₀_l.step .loanShr).append vh) = some v_r := by
    rw [State.lookup_append hstep_l vh, hlook_vh]
  rcases hcases with ⟨rfl, rfl, _, ⟨w₀, rfl⟩⟩ | ⟨hw_upd, hle, _, _⟩
  · have hc := Val.not_containsLoan_of_lookup_freshLoan hfl hlook_hr
    exact ⟨hfl, fun e => by subst e; simp [Val.containsLoan] at hc⟩
  · have hne : ℓ₀ ≠ ℓ := Nat.ne_of_lt hle
    have hupd_hr : Ω_l.update ((h₀_l.step .loanShr).append vh) (.loanShr ℓ v_r) = some Ω_a := by
      rw [State.update_append hstep_l vh hw_upd]
      simpa [State.update, hlook₀_l] using hupd_a
    exact ⟨State.freshLoan_of_update_loanShr_ne hfl hlook_hr hne hupd_hr, hne⟩

theorem State.update_updateAbsVals_ne_absId_map
    (Ω : State) (absId : AbsId) (vals' : List Val) {h : Hole} (w : Val)
    (hne : h.absId? ≠ some absId) :
    (Ω.updateAbsVals absId vals').update h w =
      (Ω.update h w).map (fun Ω' => Ω'.updateAbsVals absId vals') := by
  induction h generalizing w with
  | id _ => rfl
  | abs aId idx =>
    have hne_a : aId ≠ absId := fun e => hne (by simp [Hole.absId?, e])
    simp only [State.update, State.findAbs?_updateAbsVals_ne Ω hne_a vals']
    cases hfind : Ω.findAbs? aId with
    | none => rfl
    | some B =>
      split
      · simp [State.updateAbsVals_comm Ω (Ne.symm hne_a)]
      · rfl
  | step h' δ ih =>
    have hlook_eq := State.lookup_updateAbsVals_ne_absId (Ω := Ω) (absId := absId) (vals' := vals') (h := h') hne
    cases δ <;> simp only [State.update] <;> rw [hlook_eq]
    all_goals split <;> simp [ih _ hne]

theorem Val.activeMut_of_update_eq {v v' u u' : Val} {vh : ValHole}
    (hlook : v.lookup vh = some u)
    (hupd : v.update vh u' = some v')
    (hty : u'.ty = u.ty)
    (hlm : u'.activeLoansMut = u.activeLoansMut)
    (hlmt : u'.activeLoansMutTyped = u.activeLoansMutTyped)
    (hbmt : u'.activeBorrowsMutTyped = u.activeBorrowsMutTyped)
    (hbml : u'.activeBorrowsMut.length = u.activeBorrowsMut.length) :
    v'.ty = v.ty ∧
    v'.activeLoansMut = v.activeLoansMut ∧
    v'.activeLoansMutTyped = v.activeLoansMutTyped ∧
    v'.activeBorrowsMutTyped = v.activeBorrowsMutTyped ∧
    v'.activeBorrowsMut.length = v.activeBorrowsMut.length := by
  induction vh generalizing u u' v' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd
    exact ⟨hty, hlm, hlmt, hbmt, hbml⟩
  | step vh' δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd <;>
      (split at hlook <;> try contradiction
       rename_i hmatch; cases hlook; rw [hmatch] at hupd
       apply ih hmatch hupd <;> simp [Val.ty, Val.activeLoansMut, Val.activeLoansMutTyped,
         Val.activeBorrowsMutTyped, Val.activeBorrowsMut, hty, hlm, hlmt, hbmt, hbml])

theorem Val.activeMut_of_loanShr_slot {v₀ v₀' w_r w'_r : Val} {vh₀ : ValHole} {ℓ_b ℓ : Loan}
    (hsub : v₀.lookup vh₀ = some (.loanShr ℓ_b w_r))
    (hupd : v₀.update vh₀ (.loanShr ℓ_b w'_r) = some v₀')
    (hw : w'_r = w_r ∨ ∃ vh u_sub, w_r.lookup vh = some u_sub ∧ w_r.update vh (.loanShr ℓ u_sub) = some w'_r) :
    v₀'.ty = v₀.ty ∧
    v₀'.activeLoansMut = v₀.activeLoansMut ∧
    v₀'.activeLoansMutTyped = v₀.activeLoansMutTyped ∧
    v₀'.activeBorrowsMutTyped = v₀.activeBorrowsMutTyped ∧
    v₀'.activeBorrowsMut.length = v₀.activeBorrowsMut.length := by
  have hw_eq : w'_r.ty = w_r.ty ∧ w'_r.activeLoansMut = w_r.activeLoansMut ∧
      w'_r.activeLoansMutTyped = w_r.activeLoansMutTyped ∧
      w'_r.activeBorrowsMutTyped = w_r.activeBorrowsMutTyped ∧
      w'_r.activeBorrowsMut.length = w_r.activeBorrowsMut.length := by
    rcases hw with rfl | ⟨vh, u_sub, hlk, hup⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact Val.activeMut_of_update_eq hlk hup rfl rfl rfl rfl rfl
  exact Val.activeMut_of_update_eq hsub hupd hw_eq.1 hw_eq.2.1 hw_eq.2.2.1 hw_eq.2.2.2.1 hw_eq.2.2.2.2

theorem List.flatMap_set_eq_of_eq_bor {α β : Type} {xs : List α} {idx : Nat} {a a' : α} (f : α → List β)
    (hget : xs[idx]? = some a) (hf : f a' = f a) :
    (xs.set idx a').flatMap f = xs.flatMap f := by
  induction xs generalizing idx with
  | nil => simp at hget
  | cons x rest ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget; simp [hf]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hget
      simp [ih hget]

theorem applyAbsPermHLLC_congr_mutTyped {A₁ A₂ : RegionAbs} {vals₁ vals₂ : List Val} (ρ : HLLCEnv)
    (hid : A₁.absId = A₂.absId)
    (hl₁ : A₁.loansMutTyped = A₂.loansMutTyped)
    (hb₁ : A₁.borrowsMutTyped = A₂.borrowsMutTyped)
    (hl₂ : ({ A₁ with vals := vals₁ } : RegionAbs).loansMutTyped =
           ({ A₂ with vals := vals₂ } : RegionAbs).loansMutTyped)
    (hb₂ : ({ A₁ with vals := vals₁ } : RegionAbs).borrowsMutTyped =
           ({ A₂ with vals := vals₂ } : RegionAbs).borrowsMutTyped) :
    applyAbsPermHLLC A₁ vals₁ ρ = applyAbsPermHLLC A₂ vals₂ ρ := by
  unfold applyAbsPermHLLC; dsimp only
  rw [hl₂, hb₂, hid, hl₁, hb₁]

theorem sharedBorrow_updateAbsVals_slot_rel
    {R : Loan → Loan → Prop}
    {S_l : EnvState} {ρ_r : HLLCEnv} {Ω'_r : State} {A : RegionAbs} {vals' : List Val} {p : Place} {h_r : Hole}
    {v_r v'_r : Val} {ℓ_r : Loan}
    (hS_l : S_l.WF)
    (hA : S_l.Ω.findAbs? A.absId = some A)
    (hrel : StateRelEnv S_l { Ω := S_l.Ω.updateAbsVals A.absId vals', ρ := ρ_r })
    (hstep : State.ImmStepRel R S_l.Ω (S_l.Ω.updateAbsVals A.absId vals'))
    (hR_eq : ∀ {ℓ_l ℓ_b}, R ℓ_l ℓ_b → ℓ_l = ℓ_b)
    (hres_r : ResolvePlace (S_l.Ω.updateAbsVals A.absId vals') .imm p h_r)
    (hlook_r : (S_l.Ω.updateAbsVals A.absId vals').lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep (S_l.Ω.updateAbsVals A.absId vals') v_r v'_r ℓ_r)
    (hupd_r : (S_l.Ω.updateAbsVals A.absId vals').update h_r v'_r = some Ω'_r)
    (h_outside : ∀ h₀_r ℓ_b w_r w'_r ℓ Ω_a (x : Var) (hv_a? : Option HLLC.Val),
      S_l.Ω.lookup h₀_r = some (.loanShr ℓ_b w_r) →
      S_l.Ω.update h₀_r (.loanShr ℓ_b w'_r) = some Ω_a →
      Ω_a (.var x) = none →
      Ω_a.findAbs? A.absId = some A →
      ((w'_r = w_r ∨ ∃ vh u_sub, w_r.lookup vh = some u_sub ∧ w_r.update vh (.loanShr ℓ u_sub) = some w'_r) ∧
       (∀ ℓ₀ h_l0 u₀, S_l.Ω.lookup h_l0 = some (.loanShr ℓ₀ u₀) →
         ∃ h_l' u₀', Ω_a.lookup h_l' = some (.loanShr ℓ₀ u₀'))) →
      ∃ ρ_res,
        StateRelEnv { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? }
          { Ω := (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId vals', ρ := ρ_res } ∧
        AgreeSymBack ρ_r ρ_res)
    (h_inside : ∀ idx_r v₀_r vh₀ ℓ_b w_r,
      vals'[idx_r]? = some v₀_r →
      v₀_r.lookup vh₀ = some (.loanShr ℓ_b w_r) →
      ∃ idx_l v₀_l vh_l,
        A.vals[idx_l]? = some v₀_l ∧
        v₀_l.lookup vh_l = some (.loanShr ℓ_b w_r) ∧
        ∀ v₀'_l v₀'_r w'_r ℓ (x : Var) (hv_a? : Option HLLC.Val),
          v₀_l.update vh_l (.loanShr ℓ_b w'_r) = some v₀'_l →
          v₀_r.update vh₀ (.loanShr ℓ_b w'_r) = some v₀'_r →
          S_l.Ω.lookup ((Hole.abs A.absId idx_l).append vh_l) = some (.loanShr ℓ_b w_r) →
          S_l.Ω.update ((Hole.abs A.absId idx_l).append vh_l) (.loanShr ℓ_b w'_r) =
            some (S_l.Ω.updateAbsVals A.absId (A.vals.set idx_l v₀'_l)) →
          S_l.Ω (.var x) = none →
          ((w'_r = w_r ∨ ∃ vh u_sub, w_r.lookup vh = some u_sub ∧ w_r.update vh (.loanShr ℓ u_sub) = some w'_r) ∧
           (∀ ℓ₀ h_l0 u₀, S_l.Ω.lookup h_l0 = some (.loanShr ℓ₀ u₀) →
             ∃ h_l' u₀', (S_l.Ω.updateAbsVals A.absId (A.vals.set idx_l v₀'_l)).lookup h_l' =
               some (.loanShr ℓ₀ u₀'))) →
          ∃ ρ_res,
            StateRelEnv
              { Ω := (S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_l v₀'_l),
                ρ := S_l.ρ.setOpt (progVar x) hv_a? }
              { Ω := (S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (vals'.set idx_r v₀'_r),
                ρ := ρ_res } ∧
            AgreeSymBack ρ_r ρ_res) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace S_l.Ω .imm p h_l ∧
      S_l.Ω.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h_l v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ)
        (.borrowShr ℓ_r v_r.ty) { Ω := Ω'_r, ρ := ρ_r } := by
  let S_r : EnvState := { Ω := S_l.Ω.updateAbsVals A.absId vals', ρ := ρ_r }
  have hS_r : S_r.WF := hrel.preserves_wf hS_l
  refine sharedBorrow_reduce_to_loanShr (S_r := S_r) hS_l hrel hstep hres_r hlook_r himm_r hloan_r hupd_r ?_
  intro p₀ h₀_r ℓ_b w_r vh rfl hlook₀_r hlook_vh hlift
  by_cases habs_eq : h₀_r.absId? = some A.absId
  · rcases State.decompose_lookup hlook₀_r with
      ⟨_, _, vh₀, rfl, _, _⟩ | ⟨aId, idx_r, A', v₀_r, vh₀, rfl, hfind, hget_r, hsub_r⟩
    · rw [Hole.absId?_append'] at habs_eq; cases habs_eq
    · rw [Hole.absId?_append'] at habs_eq
      injection habs_eq with hEq_a; subst hEq_a
      rw [State.findAbs?_updateAbsVals_self hA] at hfind
      injection hfind with hEq_A; subst hEq_A
      have hres_any : ∀ h₀_l, S_l.Ω.lookup h₀_l = some (.loanShr ℓ_b w_r) →
          ResolvePlace S_l.Ω .imm p ((h₀_l.step .loanShr).append vh) := by
        rcases hlift with ⟨_, hnotAbs₀, _⟩ | ⟨ℓ_l, hR, hany⟩
        · rw [Hole.insideAbs_append] at hnotAbs₀; cases hnotAbs₀
        · have heq_ℓ := hR_eq hR; subst heq_ℓ; exact hany
      obtain ⟨idx_l, v₀_l, vh_l, hget_l, hsub_l, hrebuild⟩ := h_inside idx_r v₀_r vh₀ ℓ_b w_r hget_r hsub_r
      have hroot_l : S_l.Ω.lookup (.abs A.absId idx_l) = some v₀_l := by simp [State.lookup, hA, hget_l]
      have hlook₀_l : S_l.Ω.lookup ((Hole.abs A.absId idx_l).append vh_l) = some (.loanShr ℓ_b w_r) := by
        rw [State.lookup_append hroot_l vh_l, hsub_l]
      refine finish_sharedBorrow_loanShr_pair (S_r := S_r) hS_l hS_r hlook₀_l hlook₀_r hlook_vh
        (hres_any _ hlook₀_l) himm_r hloan_r hupd_r 0 ?_
      intro ℓ w'_r Ω_a Ω_b x hv_a? hupd_a hupd_b _ _ hx_a _ _ hcases
      dsimp only [S_r] at hupd_b ⊢
      obtain ⟨v₀'_l, hv₀'_l, _⟩ := Val.update_lookup_self v₀_l vh_l hsub_l (.loanShr ℓ_b w'_r)
      obtain ⟨v₀'_r, hv₀'_r, _⟩ := Val.update_lookup_self v₀_r vh₀ hsub_r (.loanShr ℓ_b w'_r)
      have hlt_l : idx_l < A.vals.length := (List.getElem?_eq_some_iff.mp hget_l).1
      have hlt_r : idx_r < vals'.length := (List.getElem?_eq_some_iff.mp hget_r).1
      have hupd_a_eq : S_l.Ω.update ((Hole.abs A.absId idx_l).append vh_l) (.loanShr ℓ_b w'_r) =
          some (S_l.Ω.updateAbsVals A.absId (A.vals.set idx_l v₀'_l)) := by
        rw [State.update_append hroot_l vh_l hv₀'_l]
        simp [State.update, hA, hlt_l]
      rw [hupd_a_eq] at hupd_a; injection hupd_a with hEq_a; subst hEq_a
      have hroot_r : (S_l.Ω.updateAbsVals A.absId vals').lookup (.abs A.absId idx_r) = some v₀_r := by
        simp [State.lookup, State.findAbs?_updateAbsVals_self hA, hget_r]
      have hupd_b_eq : (S_l.Ω.updateAbsVals A.absId vals').update ((Hole.abs A.absId idx_r).append vh₀)
          (.loanShr ℓ_b w'_r) = some (S_l.Ω.updateAbsVals A.absId (vals'.set idx_r v₀'_r)) := by
        rw [State.update_append hroot_r vh₀ hv₀'_r]
        simp [State.update, State.findAbs?_updateAbsVals_self hA, hlt_r, State.updateAbsVals_updateAbsVals]
      rw [hupd_b_eq] at hupd_b; injection hupd_b with hEq_b; subst hEq_b
      have hcases' :
          (w'_r = w_r ∨ ∃ vh u_sub, w_r.lookup vh = some u_sub ∧ w_r.update vh (.loanShr ℓ u_sub) = some w'_r) ∧
          (∀ ℓ₀ h_l0 u₀, S_l.Ω.lookup h_l0 = some (.loanShr ℓ₀ u₀) →
            ∃ h_l' u₀', (S_l.Ω.updateAbsVals A.absId (A.vals.set idx_l v₀'_l)).lookup h_l' =
              some (.loanShr ℓ₀ u₀')) := by
        rcases hcases with ⟨rfl, hEq_Ω, _⟩ | ⟨hw_upd, _, _, _⟩
        · exact ⟨Or.inl rfl, fun _ h_l0 u₀ hl0 => ⟨h_l0, u₀, hEq_Ω.symm ▸ hl0⟩⟩
        · refine ⟨Or.inr ⟨vh, v_r, hlook_vh, hw_upd⟩, fun _ _ _ hl0 => ?_⟩
          have hstep_l : S_l.Ω.lookup (((Hole.abs A.absId idx_l).append vh_l).step .loanShr) = some w_r := by
            simp [State.lookup, hlook₀_l]
          have hlook_hr : S_l.Ω.lookup ((((Hole.abs A.absId idx_l).append vh_l).step .loanShr).append vh) = some v_r := by
            rw [State.lookup_append hstep_l vh, hlook_vh]
          have hupd_hr : S_l.Ω.update ((((Hole.abs A.absId idx_l).append vh_l).step .loanShr).append vh)
              (.loanShr ℓ v_r) = some (S_l.Ω.updateAbsVals A.absId (A.vals.set idx_l v₀'_l)) := by
            rw [State.update_append hstep_l vh hw_upd]
            simpa [State.update, hlook₀_l] using hupd_a_eq
          exact State.exists_lookup_loanShr_of_update_loanShr' hl0 hlook_hr hupd_hr
      obtain ⟨ρ_res, hst, hag⟩ :=
        hrebuild v₀'_l v₀'_r w'_r ℓ x hv_a? hv₀'_l hv₀'_r hlook₀_l hupd_a_eq hx_a hcases'
      exact ⟨ρ_res, by simpa only [State.set_updateAbsVals] using hst, hag⟩
  · have hlook₀_l : S_l.Ω.lookup h₀_r = some (.loanShr ℓ_b w_r) := by
      rwa [State.lookup_updateAbsVals_ne_absId habs_eq] at hlook₀_r
    have hres_l : ResolvePlace S_l.Ω .imm p ((h₀_r.step .loanShr).append vh) := by
      rcases hlift with ⟨_, _, _, hsame⟩ | ⟨ℓ_l, hR, hany⟩
      · exact hsame ℓ_b hlook₀_l
      · have heq_ℓ := hR_eq hR; subst heq_ℓ; exact hany h₀_r hlook₀_l
    refine finish_sharedBorrow_loanShr_pair (S_r := S_r) hS_l hS_r hlook₀_l hlook₀_r hlook_vh
      hres_l himm_r hloan_r hupd_r 0 ?_
    intro ℓ w'_r Ω_a Ω_b x hv_a? hupd_a hupd_b _ _ hx_a _ _ hcases
    dsimp only [S_r] at hupd_b ⊢
    rw [State.update_updateAbsVals_ne_absId_map _ _ _ _ habs_eq, hupd_a] at hupd_b
    injection hupd_b with hEq_b; subst hEq_b
    have hA_a : Ω_a.findAbs? A.absId = some A :=
      (State.findAbs?_update_ne_absId habs_eq hupd_a).trans hA
    have hcases' :
        (w'_r = w_r ∨ ∃ vh u_sub, w_r.lookup vh = some u_sub ∧ w_r.update vh (.loanShr ℓ u_sub) = some w'_r) ∧
        (∀ ℓ₀ h_l0 u₀, S_l.Ω.lookup h_l0 = some (.loanShr ℓ₀ u₀) →
          ∃ h_l' u₀', Ω_a.lookup h_l' = some (.loanShr ℓ₀ u₀')) := by
      rcases hcases with ⟨rfl, rfl, _⟩ | ⟨hw_upd, _, _, _⟩
      · exact ⟨Or.inl rfl, fun _ h_l0 u₀ hl0 => ⟨h_l0, u₀, hl0⟩⟩
      · refine ⟨Or.inr ⟨vh, v_r, hlook_vh, hw_upd⟩, fun _ _ _ hl0 => ?_⟩
        have hstep_l : S_l.Ω.lookup (h₀_r.step .loanShr) = some w_r := by simp [State.lookup, hlook₀_l]
        have hlook_hr : S_l.Ω.lookup ((h₀_r.step .loanShr).append vh) = some v_r := by
          rw [State.lookup_append hstep_l vh, hlook_vh]
        have hupd_hr : S_l.Ω.update ((h₀_r.step .loanShr).append vh) (.loanShr ℓ v_r) = some Ω_a := by
          rw [State.update_append hstep_l vh hw_upd]
          simpa [State.update, hlook₀_l] using hupd_a
        exact State.exists_lookup_loanShr_of_update_loanShr' hl0 hlook_hr hupd_hr
    obtain ⟨ρ_res, hst, hag⟩ :=
      h_outside h₀_r ℓ_b w_r w'_r ℓ Ω_a x hv_a? hlook₀_l hupd_a hx_a hA_a hcases'
    exact ⟨ρ_res, by simpa only [State.set_updateAbsVals] using hst, hag⟩

/-- Conclusion shape of `sharedBorrow_preserves_holds` for a fixed pair of states `S_a ≤ S_b`. -/
abbrev SharedBorrowStepGoal (S_a S_b : EnvState) (p : Place) : Prop :=
  ∀ {Ω'_b : State} {h_b : Hole} {v_b v'_b : Val} {ℓ_b : Loan},
    ResolvePlace S_b.Ω .imm p h_b → S_b.Ω.lookup h_b = some v_b →
    v_b.canTakeImmBor = Bool.true → SharedLoanStep S_b.Ω v_b v'_b ℓ_b →
    S_b.Ω.update h_b v'_b = some Ω'_b →
    ∃ h_a v_a v'_a ℓ_a Ω'_a,
      ResolvePlace S_a.Ω .imm p h_a ∧ S_a.Ω.lookup h_a = some v_a ∧
      v_a.canTakeImmBor = Bool.true ∧ SharedLoanStep S_a.Ω v_a v'_a ℓ_a ∧
      S_a.Ω.update h_a v'_a = some Ω'_a ∧
      ValStateRelEnv (.borrowShr ℓ_a v_a.ty) (S_a.stepTo Ω'_a S_a.ρ)
        (.borrowShr ℓ_b v_b.ty) (S_b.stepTo Ω'_b S_b.ρ)

/-- Induction over `StateRelEnv` for `sharedBorrow_preserves_holds`. The 14 "base" constructors are
discharged inline; the 8 remaining ones are delegated to the per-constructor hypotheses
`h_*` (each proved by a standalone `sharedBorrow_*` lemma further below). -/
theorem sharedBorrow_preserves_base_priv
    {p : Place}
    (h_toAbs : ∀ {S_a : EnvState} {u : Unnamed} {v : Val} {As : List RegionAbs}
      {e_src : HLLC.Expr} {ρ_out : HLLCEnv},
      S_a.WF → S_a (.unnamed u) = some v → ToAbsSourceExpr S_a.Ω S_a.ρ u v e_src →
      ToAbsEnv e_src v As (S_a.ρ.erase (anonVar u)) 0 ρ_out → (As.map RegionAbs.absId).Nodup →
      (∀ A ∈ As, S_a.FreshAbsId A.absId) →
      SharedBorrowStepGoal S_a (S_a.stepTo ((S_a.Ω.erase (.unnamed u)).pushAbsList As) ρ_out) p)
    (h_mergeAbs : ∀ {S_a : EnvState} {A₀ A₁ A : RegionAbs} {ρ_out : HLLCEnv},
      S_a.WF → S_a.findAbs? A₀.absId = some A₀ → S_a.findAbs? A₁.absId = some A₁ →
      A₀.absId ≠ A₁.absId → MergeAbsEnv A₀ A₁ A S_a.ρ ρ_out →
      S_a.UniqueAbsAt A₀.absId → S_a.UniqueAbsAt A₁.absId →
      ((S_a.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId →
      (∀ ℓ : Loan, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
        ¬ ((S_a.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ) →
      (∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
        ((S_a.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false) →
      SharedBorrowStepGoal S_a
        (S_a.stepTo (((S_a.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ_out) p)
    (h_freshSharedLoan : ∀ {S_a : EnvState} {Ω_b : State} {h : Hole} {v : Val} {ℓ : Loan},
      S_a.WF → S_a.lookup h = some v → S_a.FreshLoan ℓ → S_a.Ω.update h (.loanShr ℓ v) = some Ω_b →
      (∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w) → h.UniqueAbsIn S_a.Ω → (∀ h', h ≠ .step h' .loanShr) →
      v.canTakeImmBor = Bool.true →
      SharedBorrowStepGoal S_a (S_a.stepTo Ω_b S_a.ρ) p)
    (h_reborrowSharedLoan : ∀ {S_a : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
      {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
      {hv? : Option HLLC.Val},
      S_a.WF → S_a.lookup h_loan = some (.loanShr ℓ₀ v) → SharedReborrowVal S_a.Ω v v_keep v_fresh splits →
      S_a.FreshLoan ℓ₁ → S_a.FreshAbsId absId → S_a.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁ →
      ¬ Ω₁.containsLoanShr ℓ₀ → RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂ → EvalHoleOrVal S_a.Ω S_a.ρ h_loan v hv? →
      (Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀)) → v.allLoansShr.Nodup →
      (∀ Ω_c, S_a.Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') →
      h_loan.UniqueAbsIn S_a.Ω →
      (∀ p ∈ splits, S_a.FreshLoan p.2) → (∀ p ∈ splits, p.2 ≠ ℓ₁) → (splits.map Prod.snd).Nodup →
      RewriteBorrowShrList splits Ω₂ Ω₃ →
      SharedBorrowStepGoal S_a (S_a.stepTo
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        ((bindValSymsOptEnv v_fresh hv? S_a.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) p)
    (h_absEndSharedLoan : ∀ {S_a : EnvState} {Ω_b : State} {h : Hole} {ℓ : Loan} {v : Val},
      S_a.WF → h.insideAbs = Bool.true → S_a.lookup h = some (.loanShr ℓ v) → ¬ S_a.Ω.containsBorrowShrRes ℓ →
      S_a.Ω.update h v = some Ω_b → Ω_b.FreshLoan ℓ → h.UniqueAbsIn S_a.Ω →
      SharedBorrowStepGoal S_a (S_a.stepTo Ω_b S_a.ρ) p)
    (h_reborrowSharedBorrow : ∀ {S_a : EnvState} {Ω₁ Ω₂ Ω_b : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan}
      {v v_keep v_fresh : Val} {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
      {hv? : Option HLLC.Val},
      S_a.WF → S_a.lookup h_loan = some (.loanShr ℓ₀ v) → SharedReborrowVal S_a.Ω v v_keep v_fresh splits →
      S_a.FreshLoan ℓ₁ → S_a.FreshAbsId absId → S_a.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁ →
      RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂ → EvalHoleOrVal S_a.Ω S_a.ρ h_loan v hv? → v.allLoansShr.Nodup →
      (∀ Ω_c, S_a.Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ') →
      h_loan.UniqueAbsIn S_a.Ω →
      (∀ p ∈ splits, S_a.FreshLoan p.2) → (∀ p ∈ splits, p.2 ≠ ℓ₁) → (splits.map Prod.snd).Nodup →
      RewriteBorrowShrList splits Ω₂ Ω_b →
      SharedBorrowStepGoal S_a (S_a.stepTo
        (Ω_b.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
        ((bindValSymsOptEnv v_fresh hv? S_a.ρ).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) p)
    (h_absDeconstructPair : ∀ {S_a : EnvState} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val},
      S_a.WF → S_a.findAbs? A.absId = some A → A.vals = pre ++ [.pair v₀ v₁] ++ suf →
      v₀.hasNoBorrows = Bool.true → v₁.hasNoBorrows = Bool.true → S_a.UniqueAbsAt A.absId →
      SharedBorrowStepGoal S_a (S_a.stepTo (S_a.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) S_a.ρ) p)
    (h_absDeconstructSum : ∀ {S_a : EnvState} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val},
      S_a.WF → S_a.findAbs? A.absId = some A → (w = .left v τ ∨ w = .right v τ) →
      A.vals = pre ++ [w] ++ suf → v.hasNoBorrows = Bool.true → S_a.UniqueAbsAt A.absId →
      SharedBorrowStepGoal S_a (S_a.stepTo (S_a.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)) S_a.ρ) p)
    {S_l S_r : EnvState} {Ω'_r : State} {h_r : Hole}
    {v_r v'_r : Val} {ℓ_r : Loan}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hres_r : ResolvePlace S_r.Ω .imm p h_r)
    (hlook_r : S_r.Ω.lookup h_r = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep S_r.Ω v_r v'_r ℓ_r)
    (hupd_r : S_r.Ω.update h_r v'_r = some Ω'_r) :
    ∃ h_l v_l v'_l ℓ_l Ω'_l,
      ResolvePlace S_l.Ω .imm p h_l ∧
      S_l.Ω.lookup h_l = some v_l ∧
      v_l.canTakeImmBor = Bool.true ∧
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h_l v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ)
        (.borrowShr ℓ_r v_r.ty) (S_r.stepTo Ω'_r S_r.ρ) := by
  induction hrel generalizing h_r v_r v'_r ℓ_r Ω'_r with
  | refl =>
    exact ⟨h_r, v_r, v'_r, ℓ_r, Ω'_r, hres_r, hlook_r, himm_r, hloan_r, hupd_r,
      ValStateRelEnv.refl (.borrowShr ℓ_r v_r.ty) _⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    have hS_r : EnvState.WF { Ω := Ω, ρ := ρ₁ } :=
      (StateRelEnv.envEquiv hsym habs hlive htmp).preserves_wf hS_l
    have hne_step := Hole.ne_step_loanShr_of_lookup_resolvePlace hS_l.wf_Ω hres_r hlook_r
    have huniq := hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_r
    obtain ⟨hwf₀, w, hlook_w, hty_w, huniq_w⟩ :=
      hloan_r.wf_and_lookup_uniq_env hS_l huniq hne_step hlook_r himm_r hupd_r
    obtain ⟨hwf₁, _, _, _, _⟩ :=
      hloan_r.wf_and_lookup_uniq_env hS_r huniq hne_step hlook_r himm_r hupd_r
    have hsym_imp : ∀ σ, ¬ Ω'_r.FreshSym σ → ¬ Ω.FreshSym σ := by
      rcases hloan_r with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl⟩
      · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook_r] at hupd_r
        injection hupd_r with hEq; subst hEq; exact fun _ h => h
      · exact fun _ hnot hf => hnot (hf.of_update_loanShr hlook_r hupd_r)
    exact ⟨h_r, v_r, v'_r, ℓ_r, Ω'_r, hres_r, hlook_r, himm_r, hloan_r, hupd_r,
      valStateRelEnv_mkBor_of_envEquiv true hwf₀ hwf₁ hlook_w huniq_w (hty_w ▸ .refl _)
        hsym habs hsym_imp (State.abs_map_absId_of_update_priv hupd_r)⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    have hS_m := h₁.preserves_wf hS_l
    obtain ⟨h_m, v_m, v'_m, ℓ_m, Ω'_m, hres_m, hlook_m, himm_m, hloan_m, hupd_m, hval₂⟩ :=
      ih₂ hS_m hres_r hlook_r himm_r hloan_r hupd_r
    obtain ⟨h_l, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_l, hloan_l, hupd_l, hval₁⟩ :=
      ih₁ hS_l hres_m hlook_m himm_m hloan_m hupd_m
    exact ⟨h_l, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_l, hloan_l, hupd_l,
      hval₁.trans hval₂ (hloan_m.exists_evalVal_mkBor_uniq_env hS_m
        (hS_m.wf_Ω.allUniqueAbs.uniqueAbsIn h_m)
        (Hole.ne_step_loanShr_of_lookup_resolvePlace hS_m.wf_Ω hres_m hlook_m)
        hlook_m himm_m hupd_m true v_m.ty)⟩
  | @clearAbs S_l A hA hempty huniq =>
    have hS_r := (StateRelEnv.clearAbs hA hempty huniq).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r
    change S_l.Ω.findAbs? A.absId = some A at hA
    change S_l.Ω.UniqueAbsAt A.absId at huniq
    have ⟨hne_abs, hres_l⟩ :=
      ResolvePlace.of_lookup_eq_on_prop (fun h' => h'.absId? ≠ some A.absId) hres_r
        (fun _ h => by cases h)
        (fun _ _ h => h)
        (fun h_loan _ _ hloan_r h_eq => by
          rcases State.decompose_lookup hloan_r with
            ⟨_, _, vh, rfl, _, _⟩ | ⟨aId, _, _, _, vh, rfl, hfind, _, _⟩
          · rw [Hole.absId?_append'] at h_eq; cases h_eq
          · rw [Hole.absId?_append'] at h_eq
            injection h_eq with hEq_a; subst hEq_a
            rw [State.findAbs?_removeAbs_self] at hfind; cases hfind)
        (fun _ hne => State.lookup_removeAbs_ne_absId _ _ hne)
    have hlook_eq : (S_l.Ω.removeAbs A.absId).lookup h_r = S_l.Ω.lookup h_r :=
      State.lookup_removeAbs_ne_absId _ _ hne_abs
    have hlook_l : S_l.Ω.lookup h_r = some v_r := hlook_eq.symm.trans hlook_r
    refine finish_sharedBorrow_same_hole hS_l hS_r hres_l hlook_l hlook_r hlook_eq himm_r hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hupd_a hupd_b _ _ _ _ _ _ _ _
    dsimp only [EnvState.stepTo] at hupd_b ⊢
    rw [State.update_removeAbs_ne_absId _ _ _ hne_abs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have hA_a : Ω_a.findAbs? A.absId = some A := (State.findAbs?_update_ne_absId hne_abs hupd_a).trans hA
    have hag := (AgreeExceptVar.refl x hv_a? S_l.ρ).erase_ne (progVar_ne_backVar x A.absId).symm
    exact ⟨_, StateRelEnv.clearAbs
      (S_l := { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      hA_a hempty ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)),
      hag.lookup?_symVar, hag.lookup?_backVar⟩
  | @freshSharedBorrow S_l h₀ ℓ₀ u u₀ τ₀ hv? hlook hfreshAnon heval hty =>
    have hS_r := (StateRelEnv.freshSharedBorrow hlook hfreshAnon heval hty).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h₀ = some (.loanShr ℓ₀ u) at hlook
    change S_l.Ω (.unnamed u₀) = none at hfreshAnon
    have ⟨hne_hu, hres_l⟩ :=
      ResolvePlace.of_lookup_eq_on_prop (fun h' => h'.root ≠ .id (.unnamed u₀)) hres_r
        (fun _ h => by cases h)
        (fun _ _ h => h)
        (fun h_loan _ _ hloan_r hr => by
          obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan
          rw [hr, Hole.ofRoot] at heq; rw [heq] at hloan_r
          have hroot_u : (S_l.Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).lookup (.id (.unnamed u₀)) =
              some (.borrowShr ℓ₀ τ₀) := State.set_self _ _ _
          rw [State.lookup_append hroot_u vh] at hloan_r
          obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hloan_r
          cases hEq)
        (fun _ hne => State.lookup_set_ne_root _ _ hne)
    have hlook_eq : (S_l.Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).lookup h_r = S_l.Ω.lookup h_r :=
      State.lookup_set_ne_root _ _ hne_hu
    have hlook_l : S_l.Ω.lookup h_r = some v_r := hlook_eq.symm.trans hlook_r
    refine finish_sharedBorrow_same_hole hS_l hS_r hres_l hlook_l hlook_r hlook_eq himm_r hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hupd_a hupd_b _ _ _ hwf_ax hx_a _ _ hcases
    dsimp only [EnvState.stepTo] at hupd_b ⊢
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have hloan_a : ∃ h₀' u', Ω_a.lookup h₀' = some (.loanShr ℓ₀ u') ∧ EqUpToRegions u'.ty u.ty := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
      · exact ⟨h₀, u, hlook, .refl _⟩
      · subst hw_eq
        exact State.exists_lookup_loanShr_ty_of_update_loanShr' hlook hlook_l hupd_a
    obtain ⟨h₀', u', hlook_a₀, hu'_ty⟩ := hloan_a
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a₀ hx_a
    have hfreshAnon_a : Ω_a (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd_a hne_hu, hfreshAnon]
    have hne_uv : Ident.unnamed u₀ ≠ .var x := fun h => Ident.noConfusion h
    have hlook_ax : (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty)).lookup h₀' = some (.loanShr ℓ₀ u') := by
      rw [State.lookup_set_ne_root _ _ hne, hlook_a₀]
    obtain ⟨hv?', heval'⟩ := EvalHoleOrVal.exists_of_wf hwf_ax h₀' fun _ hc =>
      containsBorrowShrRes_of_lookup hlook_ax (by simpa [Val.containsBorrowShrRes] using hc)
    rw [State.set_set_comm Ω_a _ _ hne_uv]
    exact ⟨_, StateRelEnv.freshSharedBorrow
      (S_l := { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      hlook_ax
      (by change (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty)) (.unnamed u₀) = none
          rw [State.set_ne _ _ hne_uv, hfreshAnon_a])
      heval' (hu'_ty.trans hty),
      (AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?).setOpt_anonVar u₀ hv? hv?'⟩
  | @anonValue S_l u₀ u hv? hfreshAnon hclear heval =>
    have hS_r := (StateRelEnv.anonValue hfreshAnon hclear heval).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r
    change S_l.Ω (.unnamed u₀) = none at hfreshAnon
    have ⟨hne_hu, hres_l⟩ :=
      ResolvePlace.of_lookup_eq_on_prop (fun h' => h'.root ≠ .id (.unnamed u₀)) hres_r
        (fun _ h => by cases h)
        (fun _ _ h => h)
        (fun h_loan ℓ' w' hloan_r hr => by
          obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan
          rw [hr, Hole.ofRoot] at heq; rw [heq] at hloan_r
          have hroot_u : (S_l.Ω.set (.unnamed u₀) u).lookup (.id (.unnamed u₀)) = some u :=
            State.set_self _ _ _
          rw [State.lookup_append hroot_u vh] at hloan_r
          have hcon := Val.containsLoan_of_lookup hloan_r
            (by simp [Val.containsLoan] : (Val.loanShr ℓ' w').containsLoan ℓ' = Bool.true)
          rw [Val.containsLoan_false_of_isAnonClearable hclear ℓ'] at hcon
          cases hcon)
        (fun _ hne => State.lookup_set_ne_root _ _ hne)
    have hlook_eq : (S_l.Ω.set (.unnamed u₀) u).lookup h_r = S_l.Ω.lookup h_r :=
      State.lookup_set_ne_root _ _ hne_hu
    have hlook_l : S_l.Ω.lookup h_r = some v_r := hlook_eq.symm.trans hlook_r
    refine finish_sharedBorrow_same_hole hS_l hS_r hres_l hlook_l hlook_r hlook_eq himm_r hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hupd_a hupd_b _ _ _ _ _ _ _ _
    dsimp only [EnvState.stepTo] at hupd_b ⊢
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have hfreshAnon_a : Ω_a (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd_a hne_hu, hfreshAnon]
    have hne_uv : Ident.unnamed u₀ ≠ .var x := fun h => Ident.noConfusion h
    rw [State.set_set_comm Ω_a u _ hne_uv]
    exact ⟨_, StateRelEnv.anonValue
      (S_l := { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      (by change (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty)) (.unnamed u₀) = none
          rw [State.set_ne _ _ hne_uv, hfreshAnon_a])
      hclear (EvalValDefault.of_isAnonClearable hclear heval),
      (AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?).setOpt_anonVar u₀ hv? hv?⟩
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    have hS_r := (StateRelEnv.substLoan hfresh hvalid).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r
    change S_l.Ω.FreshLoan ℓ_new at hfresh
    change S_l.Ω.ValidSubstLoan ℓ_old at hvalid
    have ⟨_, hres_l⟩ :=
      ResolvePlace.of_same_hole_imm (Ω_l := S_l.Ω) (fun _ => True) hres_r
        (fun _ => trivial) (fun _ _ _ => trivial)
        (fun x hx => by simp only [State.inDom, State.substLoan_apply] at hx ⊢; cases h : S_l.Ω (.var x) <;> simp_all)
        (fun h' v₀ v₁ _ hlook => by
          rw [State.lookup_substLoan_eq] at hlook
          cases hl : S_l.Ω.lookup h' with
          | none => simp [hl] at hlook
          | some u =>
            cases u <;> simp [hl, Val.substLoan] at hlook
            exact ⟨_, _, rfl, by rw [← hlook.1, Val.sizeof_substLoan]⟩)
        (fun h' v₀ τ₁ _ hlook => by
          rw [State.lookup_substLoan_eq] at hlook
          cases hl : S_l.Ω.lookup h' with
          | none => simp [hl] at hlook
          | some u =>
            cases u <;> simp [hl, Val.substLoan] at hlook
            rcases hlook with ⟨_, rfl⟩; exact ⟨_, rfl⟩)
        (fun h' v₁ τ₀ _ hlook => by
          rw [State.lookup_substLoan_eq] at hlook
          cases hl : S_l.Ω.lookup h' with
          | none => simp [hl] at hlook
          | some u =>
            cases u <;> simp [hl, Val.substLoan] at hlook
            rcases hlook with ⟨_, rfl⟩; exact ⟨_, rfl⟩)
        (fun h' ℓ v₀ _ hlook => by
          rw [State.lookup_substLoan_eq] at hlook
          cases hl : S_l.Ω.lookup h' with
          | none => simp [hl] at hlook
          | some u => cases u <;> simp [hl, Val.substLoan] at hlook; exact ⟨_, _, rfl⟩)
        (fun h_bor h_loan ℓ τ w _ hlook_bor hlook_loan => by
          rw [State.lookup_substLoan_eq] at hlook_bor hlook_loan
          cases hb : S_l.Ω.lookup h_bor with
          | none => simp [hb] at hlook_bor
          | some ub =>
            cases hl : S_l.Ω.lookup h_loan with
            | none => simp [hl] at hlook_loan
            | some ul =>
              cases ub <;> simp [hb, Val.substLoan] at hlook_bor
              cases ul <;> simp [hl, Val.substLoan] at hlook_loan
              rename_i ℓ₁ τ_b ℓ₂ w_l
              rcases hlook_bor with ⟨hlook_bor₁, rfl⟩
              have hne₁ : ℓ₁ ≠ ℓ_new := fun e => hfresh (e ▸ State.containsLoan_of_lookup_any hb (by simp [Val.containsLoan]))
              have hne₂ : ℓ₂ ≠ ℓ_new := fun e => hfresh (e ▸ State.containsLoan_of_lookup_any hl (by simp [Val.containsLoan]))
              have heq_12 : ℓ₁ = ℓ₂ := by
                have hmap := hlook_bor₁.trans hlook_loan.1.symm
                split at hmap <;> split at hmap
                · rename_i h₁ h₂; exact h₁.trans h₂.symm
                · exact False.elim (hne₂ hmap.symm)
                · exact False.elim (hne₁ hmap)
                · exact hmap
              subst heq_12
              exact ⟨trivial, ℓ₁, τ_b, w_l, rfl, rfl⟩)
        (fun h' ℓ v₀ _ hlook => by
          rw [State.lookup_substLoan_eq] at hlook
          cases hl : S_l.Ω.lookup h' with
          | none => simp [hl] at hlook
          | some u => cases u <;> simp [hl, Val.substLoan] at hlook; exact ⟨_, _, rfl⟩)
    have hlook_sub : (S_l.Ω.lookup h_r).map (Val.substLoan ℓ_new ℓ_old) = some v_r := by
      rw [← State.lookup_substLoan_eq, hlook_r]
    cases hlook_l : S_l.Ω.lookup h_r with
    | none => rw [hlook_l] at hlook_sub; cases hlook_sub
    | some v_l =>
      rw [hlook_l] at hlook_sub
      injection hlook_sub with hveq
      have himm_l : v_l.canTakeImmBor = Bool.true := by
        rw [← hveq, Val.canTakeImmBor_substLoan] at himm_r; exact himm_r
      obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
        shrResBorrow_substLoan_uniq_env true (τ_bor := v_l.ty) hS_l
          (hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_r)
          (hS_r.wf_Ω.allUniqueAbs.uniqueAbsIn h_r)
          (fun _ => Hole.ne_step_loanShr_of_lookup_resolvePlace hS_l.wf_Ω hres_l hlook_l)
          hfresh hvalid hlook_l hlook_r himm_l himm_r (.refl _) hloan_r hupd_r
      refine ⟨h_r, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_l, hloan_l, hupd_l, ?_⟩
      rwa [← hveq, Val.ty_substLoan]
  | @toSymbolic S_l Ω_r h₀ u σ₀ τ hv hlook hplain hfreshSym hupd heval hsize hty huniq =>
    let S_r : EnvState := S_l.stepTo Ω_r (S_l.ρ.set (symVar σ₀) hv)
    have hS_r : S_r.WF := (StateRelEnv.toSymbolic hlook hplain hfreshSym hupd heval hsize hty huniq).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h₀ = some u at hlook
    change S_l.Ω.FreshSym σ₀ at hfreshSym
    have hres_l : ResolvePlace S_l.Ω .imm p h_r :=
      ResolvePlace.of_update_atomic_not_borrowShr_imm hlook hupd hsize.symm
        (Val.isAtomic_sym σ₀ τ) (fun _ _ h => by cases h) hres_r
    have huniq_hr_l := hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_r
    have huniq_hr_r := hS_r.wf_Ω.allUniqueAbs.uniqueAbsIn h_r
    have hne_step_l : ∀ {u}, S_l.Ω.lookup h_r = some u → ∀ h', h_r ≠ .step h' .loanShr :=
      fun hlk => Hole.ne_step_loanShr_of_lookup_resolvePlace hS_l.wf_Ω hres_l hlk
    have hne_step_r : ∀ {u}, S_r.Ω.lookup h_r = some u → ∀ h', h_r ≠ .step h' .loanShr :=
      fun hlk => Hole.ne_step_loanShr_of_lookup_resolvePlace hS_r.wf_Ω hres_r hlk
    have hlook_sym_r : Ω_r.lookup h₀ = some (.sym σ₀ τ) := State.lookup_of_update hupd
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_r hlook_sym_r (Val.isAtomic_sym σ₀ τ) with
      ⟨vh, rfl⟩ | hdisj
    · cases hlook_l : S_l.Ω.lookup h_r with
      | none => rw [State.lookup_append_none hlook_l vh] at hlook; cases hlook
      | some v_l =>
        have hlook_vh : v_l.lookup vh = some u := by
          rw [← State.lookup_append hlook_l vh]; exact hlook
        obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd
        have hlook_r' : Ω_r.lookup h_r = some v_r' := State.lookup_of_update hΩ_upd
        rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
        have href₀ : Val.RefinesAtHole u (.sym σ₀ τ) :=
          ⟨hsize, fun _ => Val.hasOuterLoan_false_of_isPlainVal hplain,
            fun _ => Val.canTakeMutBor_of_isPlainVal hplain,
            fun _ => Val.canTakeImmBor_of_isPlainVal hplain, by nofun,
            fun _ => ⟨hplain, hty⟩, fun _ => Val.canBeRval_of_isPlainVal hplain, hty ▸ .refl _⟩
        have href_v := Val.RefinesAtHole.of_update hlook_vh hv_upd href₀
        have himm_l : v_l.canTakeImmBor = Bool.true := href_v.2.2.2.1 himm_r
        rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
        · obtain ⟨w_l, rfl⟩ := Val.loanShr_of_update_eq_loanShr' (u' := .sym σ₀ τ) hv_upd rfl (by rintro _ _ ⟨⟩)
          have hupd_self_r := State.update_self_of_lookup_uniqueAbsIn huniq_hr_r hlook_r'
          dsimp only [S_r, EnvState.stepTo] at hupd_self_r
          rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
          have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq_hr_l hlook_l
          have hval : ValStateRelEnv (.borrowShr ℓ_r w_l.ty) S_l (.borrowShr ℓ_r w_l.ty) S_r := by
            intro x hv_a? hv_b? hx_l hx_r hev_l hev_r
            change S_l.Ω (.var x) = none at hx_l; change Ω_r (.var x) = none at hx_r
            change EvalVal S_l.Ω S_l.ρ (mkBor true ℓ_r w_l.ty) hv_a? at hev_l
            change EvalVal Ω_r S_r.ρ (mkBor true ℓ_r w_l.ty) hv_b? at hev_r
            have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
            refine StateRelEnv.close_mkBor_uniq true hS_l hS_r hlook_l hlook_r' huniq_hr_l huniq_hr_r
              (.refl _) href_v.eqUpToRegions hx_l hx_r hev_l hev_r ?_
              ((AgreeExceptVar.refl x hv_a? S_l.ρ).set_ne (progVar_ne_symVar x σ₀).symm hv)
            exact StateRelEnv.toSymbolic
              (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_r w_l.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
              (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne, hlook])
              hplain (State.FreshSym.set_of_false hfreshSym (.var x) rfl)
              (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
              (heval.congr_isPlainVal hplain fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm hv_a?)
              hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
          exact ⟨h_r, .loanShr ℓ_r w_l, .loanShr ℓ_r w_l, ℓ_r, S_l.Ω, hres_l, hlook_l, himm_l,
            Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l,
            ValStateRelEnv.mkBor_congr true hval hS_r hlook_r' huniq_hr_r
              href_v.eqUpToRegions (.refl _) href_v.eqUpToRegions⟩
        · have hnot_u : ∀ ℓ₀ w, u ≠ .loanShr ℓ₀ w := by
            rintro ℓ₀ w rfl; simp [Val.isPlainVal] at hplain
          have hnot_l := Val.not_loanShr_of_update_non_here hlook_vh hv_upd hnot_u hnot_r
          obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
            finish_sharedLoan_fresh_uniq_env (S_r := S_r) true (τ_bor := v_l.ty) hS_l hS_r
              huniq_hr_l (hne_step_l hlook_l) huniq_hr_r (hne_step_r hlook_r')
              hlook_l hnot_l himm_l hlook_r' hnot_r himm_r (.refl _) href_v.eqUpToRegions hfresh_r hupd_r 0
              (fun ℓ hfl_l hfl_r _ Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hv_a? hv_b? hx'_l hx'_r hev_a hev_b => by
                change Ω'_l (.var x) = none at hx'_l; change Ω'_r_ℓ (.var x) = none at hx'_r
                change EvalVal Ω'_l S_l.ρ (mkBor true ℓ v_l.ty) hv_a? at hev_a
                change EvalVal Ω'_r_ℓ S_r.ρ (mkBor true ℓ v_l.ty) hv_b? at hev_b
                obtain ⟨v_r'', Ω_r_w, hv_upd', _, hlook_w, hupd_rw, hupd_w_step⟩ :=
                  State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
                dsimp only [S_r, EnvState.stepTo] at hupd_ℓ_r
                rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
                rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with hEq_Ω; subst hEq_Ω
                rw [hlook] at hlook_w
                have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
                have huniq_w : ((h_r.step .loanShr).append vh).UniqueAbsIn Ω'_l :=
                  (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)
                refine StateRelEnv.close_mkBor_uniq true
                  (hS_l.wrap_loanShr_uniq hlook_l hnot_l hfl_l hupd_ℓ_l huniq_hr_l (hne_step_l hlook_l) himm_l)
                  (hS_r.wrap_loanShr_uniq hlook_r' hnot_r hfl_r hupd_ℓ_r huniq_hr_r (hne_step_r hlook_r') himm_r)
                  (State.lookup_of_update hupd_ℓ_l) (State.lookup_of_update hupd_ℓ_r)
                  (huniq_hr_l.of_update hupd_ℓ_l) (huniq_hr_r.of_update hupd_ℓ_r)
                  (.refl _) href_v.eqUpToRegions hx'_l hx'_r hev_a hev_b ?_
                  ((AgreeExceptVar.refl x hv_a? S_l.ρ).set_ne (progVar_ne_symVar x σ₀).symm hv)
                exact StateRelEnv.toSymbolic
                  (S_l := { Ω := Ω'_l.set (.var x) (.borrowShr ℓ v_l.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
                  (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
                  hplain
                  (State.FreshSym.set_of_false (hfreshSym.of_update_loanShr hlook_l hupd_ℓ_l) (.var x) rfl)
                  (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
                  (heval.congr_isPlainVal hplain fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm hv_a?)
                  hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w))
          exact ⟨h_r, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_l, hloan_l, hupd_l,
            ValStateRelEnv.mkBor_congr true hval
              (hS_r.wrap_loanShr_uniq hlook_r' hnot_r hfresh_r hupd_r huniq_hr_r (hne_step_r hlook_r') himm_r)
              (State.lookup_of_update hupd_r) (huniq_hr_r.of_update hupd_r)
              href_v.eqUpToRegions (.refl _) href_v.eqUpToRegions⟩
    · have hlook_eq : Ω_r.lookup h_r = S_l.Ω.lookup h_r := State.lookup_of_update_disjoint hdisj hupd
      have hlook_l : S_l.Ω.lookup h_r = some v_r := hlook_eq.symm.trans hlook_r
      refine finish_sharedBorrow_same_hole (S_r := S_r) hS_l hS_r hres_l hlook_l hlook_r hlook_eq himm_r hloan_r hupd_r 0 ?_
      intro ℓ w Ω_a Ω_b x hv_a? hupd_a hupd_b _ _ _ _ hx_a _ _ hcases
      dsimp only [S_r, EnvState.stepTo] at hupd_b ⊢
      have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
        rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
      obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
      rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
      have hfs_a : Ω_a.FreshSym σ₀ := by
        rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _, _, _⟩
        · exact hfreshSym
        · exact hfreshSym.of_update_loanShr hlook_l hupd_a
      have hag := (AgreeExceptVar.refl x hv_a? S_l.ρ).set_ne (progVar_ne_symVar x σ₀).symm hv
      exact ⟨_, StateRelEnv.toSymbolic
        (S_l := { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
        hplain (State.FreshSym.set_of_false hfs_a (.var x) rfl)
        (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
        (heval.congr_isPlainVal hplain fun σ => HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm hv_a?)
        hsize hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a)),
        hag.lookup?_symVar, hag.lookup?_backVar⟩
  | @reborrowMutBorrow S_l Ω₁ h₀ ℓ₀ ℓ₁ u τ u₀ hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    let S_r : EnvState := S_l.stepTo (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
      (S_l.ρ.setOpt (anonVar u₀) hv?)
    have hS_r : S_r.WF :=
      (StateRelEnv.reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h₀ = some (.borrowMut ℓ₀ u) at hlook
    change S_l.Ω.FreshLoan ℓ₁ at hfreshLoan
    have hne_uv : ∀ x : Var, Ident.unnamed u₀ ≠ Ident.var x := fun _ e => by cases e
    have ⟨hne_hu, hres₁⟩ :=
      ResolvePlace.of_lookup_eq_on_prop (fun h' => h'.root ≠ .id (.unnamed u₀)) hres_r
        (fun _ h => by cases h)
        (fun _ _ h => h)
        (fun h_loan _ _ hloan_r hr => by
          obtain ⟨vh, heq⟩ := Hole.exists_root_append h_loan
          rw [hr, Hole.ofRoot] at heq; rw [heq] at hloan_r
          have hroot_u : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).lookup (.id (.unnamed u₀)) =
              some (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) := State.set_self _ _ _
          rw [State.lookup_append hroot_u vh] at hloan_r
          rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
          · simp [Val.lookup] at hloan_r
          · rw [Val.lookup_prepend] at hloan_r
            cases δ <;> simp [Val.lookup] at hloan_r
            obtain ⟨_, hEq⟩ := Val.lookup_eq_of_isAtomic (fun δ => by cases δ <;> rfl) hloan_r
            cases hEq)
        (fun _ hne => State.lookup_set_ne_root _ _ hne)
    have hres_l : ResolvePlace S_l.Ω .imm p h_r :=
      ResolvePlace.of_update_reborrowMutBorrow_imm hlook hupd hres₁
    have huniq_hr_l := hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_r
    have huniq_hr_r := hS_r.wf_Ω.allUniqueAbs.uniqueAbsIn h_r
    have hne_step_l : ∀ {u}, S_l.Ω.lookup h_r = some u → ∀ h', h_r ≠ .step h' .loanShr :=
      fun hlk => Hole.ne_step_loanShr_of_lookup_resolvePlace hS_l.wf_Ω hres_l hlk
    have hne_step_r : ∀ {u}, S_r.Ω.lookup h_r = some u → ∀ h', h_r ≠ .step h' .loanShr :=
      fun hlk => Hole.ne_step_loanShr_of_lookup_resolvePlace hS_r.wf_Ω hres_r hlk
    have hlook₁ : Ω₁.lookup h_r = some v_r := by
      rwa [State.lookup_set_ne_root _ _ hne_hu] at hlook_r
    by_cases hp : h_r.IsPrefixOf h₀
    · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
      cases hlook_l : S_l.Ω.lookup h_r with
      | none => rw [State.lookup_append_none hlook_l vh] at hlook; cases hlook
      | some v_l =>
        have hlook_vh : v_l.lookup vh = some (.borrowMut ℓ₀ u) := by
          rw [← State.lookup_append hlook_l vh]; exact hlook
        obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd
        have hlook₁' : Ω₁.lookup h_r = some v_r' := State.lookup_of_update hΩ_upd
        rw [hlook₁'] at hlook₁; injection hlook₁ with hveq; subst hveq
        have href₀ : Val.RefinesAtHole (.borrowMut ℓ₀ u) (.borrowMut ℓ₁ u) :=
          ⟨rfl, id, id, id, by nofun, by nofun, id, .refl _⟩
        have href_v := Val.RefinesAtHole.of_update hlook_vh hv_upd href₀
        have himm_l : v_l.canTakeImmBor = Bool.true := href_v.2.2.2.1 himm_r
        rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
        · obtain ⟨w_l, rfl⟩ := Val.loanShr_of_update_eq_loanShr' (u' := .borrowMut ℓ₁ u) hv_upd rfl (by rintro _ _ ⟨⟩)
          have hupd_self_r := State.update_self_of_lookup_uniqueAbsIn huniq_hr_r hlook_r
          dsimp only [S_r, EnvState.stepTo] at hupd_self_r
          rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
          have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq_hr_l hlook_l
          have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
            subst e
            have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
            simp [Val.containsLoan] at hc
          have hval : ValStateRelEnv (.borrowShr ℓ_r w_l.ty) S_l (.borrowShr ℓ_r w_l.ty) S_r :=
            fun x hv_a? hv_b? hx_l hx_r hev_l hev_r =>
              reborrowMutBorrow_bot true hS_l hS_r hlook_l hlook_r huniq_hr_l huniq_hr_r
                (.refl _) href_v.eqUpToRegions hx_l hx_r hev_l hev_r
                hlook hfreshLoan hne_1r hupd hfreshAnon hsize huniq (eqUpToRegions_stateValTy_iff.mp hty)
          exact ⟨h_r, .loanShr ℓ_r w_l, .loanShr ℓ_r w_l, ℓ_r, S_l.Ω, hres_l, hlook_l, himm_l,
            Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l,
            ValStateRelEnv.mkBor_congr true hval hS_r hlook_r huniq_hr_r
              href_v.eqUpToRegions (.refl _) href_v.eqUpToRegions⟩
        · have hnot_l := Val.not_loanShr_of_update_non_here hlook_vh hv_upd (by rintro _ _ ⟨⟩) hnot_r
          obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
            finish_sharedLoan_fresh_uniq_env (S_r := S_r) true (τ_bor := v_l.ty) hS_l hS_r
              huniq_hr_l (hne_step_l hlook_l) huniq_hr_r (hne_step_r hlook_r)
              hlook_l hnot_l himm_l hlook_r hnot_r himm_r (.refl _) href_v.eqUpToRegions hfresh_r hupd_r (ℓ₁ + 1)
              (fun ℓ hfl_l hfl_r hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hv_a? hv_b? hx'_l hx'_r hev_a hev_b => by
                change Ω'_l (.var x) = none at hx'_l; change Ω'_r_ℓ (.var x) = none at hx'_r
                change EvalVal Ω'_l S_l.ρ (mkBor true ℓ v_l.ty) hv_a? at hev_a
                change EvalVal Ω'_r_ℓ S_r.ρ (mkBor true ℓ v_l.ty) hv_b? at hev_b
                have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt hle
                obtain ⟨Ω₁_ℓ, hupd₁_ℓ, _⟩ := State.update_lookup_self hlook₁' (.loanShr ℓ v_r')
                have hupd_set_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update h_r (.loanShr ℓ v_r') =
                    some (Ω₁_ℓ.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
                  rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_ℓ]; rfl
                dsimp only [S_r, EnvState.stepTo] at hupd_ℓ_r
                rw [hupd_set_r] at hupd_ℓ_r; injection hupd_ℓ_r with hEq_r; subst hEq_r
                obtain ⟨v_r'', Ω₁_w, hv_upd', _, hlook_w, hupd_1w, hupd_w_step⟩ :=
                  State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
                rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
                rw [hupd₁_ℓ] at hupd_1w; injection hupd_1w with hEq_Ω; subst hEq_Ω
                rw [hlook] at hlook_w
                have huniq_w : ((h_r.step .loanShr).append vh).UniqueAbsIn Ω'_l :=
                  (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)
                have hfreshAnon_w : Ω₁_ℓ (.unnamed u₀) = none := by
                  rw [State.update_apply_ne_root hupd₁_ℓ hne_hu, hfreshAnon]
                exact reborrowMutBorrow_bot true
                  (hS_l.wrap_loanShr_uniq hlook_l hnot_l hfl_l hupd_ℓ_l huniq_hr_l (hne_step_l hlook_l) himm_l)
                  (hS_r.wrap_loanShr_uniq hlook_r hnot_r hfl_r hupd_set_r huniq_hr_r (hne_step_r hlook_r) himm_r)
                  (State.lookup_of_update hupd_ℓ_l) (State.lookup_of_update hupd_set_r)
                  (huniq_hr_l.of_update hupd_ℓ_l) (huniq_hr_r.of_update hupd_set_r)
                  (.refl _) href_v.eqUpToRegions hx'_l hx'_r hev_a hev_b
                  hlook_w (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
                  hne_1ℓ hupd_w_step hfreshAnon_w hsize huniq_w (eqUpToRegions_stateValTy_iff.mp hty))
          exact ⟨h_r, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_l, hloan_l, hupd_l,
            ValStateRelEnv.mkBor_congr true hval
              (hS_r.wrap_loanShr_uniq hlook_r hnot_r hfresh_r hupd_r huniq_hr_r (hne_step_r hlook_r) himm_r)
              (State.lookup_of_update hupd_r) (huniq_hr_r.of_update hupd_r)
              href_v.eqUpToRegions (.refl _) href_v.eqUpToRegions⟩
    · by_cases hp₀ : h₀.IsPrefixOf h_r
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp₀
        have hvh_ne : vh ≠ .here := fun e => hp (by subst e; exact Hole.isPrefixOf_refl _)
        obtain ⟨δ₀, vh', rfl⟩ : ∃ δ₀ vh', vh = Hole.ValHole.prepend δ₀ vh' := by
          rcases Hole.ValHole.cases_head vh with rfl | hh
          · exact False.elim (hvh_ne rfl)
          · exact hh
        have hlook₁_h₀ : Ω₁.lookup h₀ = some (.borrowMut ℓ₁ u) := State.lookup_of_update hupd
        have hlook₁_vh : (Val.borrowMut ℓ₁ u).lookup (Hole.ValHole.prepend δ₀ vh') = some v_r := by
          rw [← State.lookup_append hlook₁_h₀]; exact hlook₁
        rw [Val.lookup_prepend] at hlook₁_vh
        cases δ₀ <;> simp [Val.lookup] at hlook₁_vh
        have hlook_l : S_l.Ω.lookup (h₀.append (Hole.ValHole.prepend .borrowMut vh')) = some v_r := by
          rw [State.lookup_append hlook, Val.lookup_prepend]; simpa [Val.lookup] using hlook₁_vh
        rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
        · have hupd_self_r := State.update_self_of_lookup_uniqueAbsIn huniq_hr_r hlook_r
          dsimp only [S_r, EnvState.stepTo] at hupd_self_r
          rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
          have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq_hr_l hlook_l
          have hne_1r : ℓ₁ ≠ ℓ_r := fun e => by
            subst e
            have hc := Val.not_containsLoan_of_lookup_freshLoan hfreshLoan hlook_l
            simp [Val.containsLoan] at hc
          exact ⟨_, .loanShr ℓ_r w_r, .loanShr ℓ_r w_r, ℓ_r, S_l.Ω, hres_l, hlook_l, himm_r,
            Or.inl ⟨w_r, rfl, rfl⟩, hupd_self_l,
            fun x hv_a? hv_b? hx_l hx_r hev_l hev_r =>
              reborrowMutBorrow_bot true hS_l hS_r hlook_l hlook_r huniq_hr_l huniq_hr_r
                (.refl _) (.refl _) hx_l hx_r hev_l hev_r
                hlook hfreshLoan hne_1r hupd hfreshAnon hsize huniq (eqUpToRegions_stateValTy_iff.mp hty)⟩
        · obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
            finish_sharedLoan_fresh_uniq_env (S_r := S_r) true (τ_bor := v_r.ty) hS_l hS_r
              huniq_hr_l (hne_step_l hlook_l) huniq_hr_r (hne_step_r hlook_r)
              hlook_l hnot_r himm_r hlook_r hnot_r himm_r (.refl _) (.refl _) hfresh_r hupd_r (ℓ₁ + 1)
              (fun ℓ hfl_l hfl_r hle Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hv_a? hv_b? hx'_l hx'_r hev_a hev_b => by
                change Ω'_l (.var x) = none at hx'_l; change Ω'_r_ℓ (.var x) = none at hx'_r
                change EvalVal Ω'_l S_l.ρ (mkBor true ℓ v_r.ty) hv_a? at hev_a
                change EvalVal Ω'_r_ℓ S_r.ρ (mkBor true ℓ v_r.ty) hv_b? at hev_b
                have hne_1ℓ : ℓ₁ ≠ ℓ := Nat.ne_of_lt hle
                obtain ⟨u', hu'_upd, _⟩ := Val.update_lookup_self u vh' hlook₁_vh (.loanShr ℓ v_r)
                have hu'_sz : u'.sizeof = τ.sizeof :=
                  (Val.update_sizeof_eq hlook₁_vh hu'_upd rfl).trans hsize
                have hu'_ty : EqUpToRegions u'.ty τ :=
                  (Val.update_ty_eqUpToRegions hlook₁_vh hu'_upd (.refl _)).trans
                    (eqUpToRegions_stateValTy_iff.mp hty)
                have hlook_step_l : S_l.Ω.lookup (h₀.step .borrowMut) = some u := by simp [State.lookup, hlook]
                have hlook_step₁ : Ω₁.lookup (h₀.step .borrowMut) = some u := by simp [State.lookup, hlook₁_h₀]
                have hupd_l_eq : S_l.Ω.update h₀ (.borrowMut ℓ₀ u') = some Ω'_l := by
                  rw [Hole.append_prepend, State.update_append hlook_step_l vh' hu'_upd] at hupd_ℓ_l
                  simpa [State.update, hlook] using hupd_ℓ_l
                obtain ⟨Ω₁_ℓ, hupd₁_ℓ, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ v_r)
                have hupd_set_r : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update
                    (h₀.append (Hole.ValHole.prepend .borrowMut vh')) (.loanShr ℓ v_r) =
                    some (Ω₁_ℓ.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
                  rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_ℓ]; rfl
                dsimp only [S_r, EnvState.stepTo] at hupd_ℓ_r
                rw [hupd_set_r] at hupd_ℓ_r; injection hupd_ℓ_r with hEq_r; subst hEq_r
                have hupd₁_eq : Ω'_l.update h₀ (.borrowMut ℓ₁ u') = some Ω₁_ℓ := by
                  rw [Hole.append_prepend, State.update_append hlook_step₁ vh' hu'_upd] at hupd₁_ℓ
                  simp only [State.update, hlook₁_h₀] at hupd₁_ℓ
                  rw [State.update_idem hupd_l_eq, ← State.update_idem hupd]
                  exact hupd₁_ℓ
                have hlook'_h₀ : Ω'_l.lookup h₀ = some (.borrowMut ℓ₀ u') := State.lookup_of_update hupd_l_eq
                have hfreshAnon_ℓ : Ω₁_ℓ (.unnamed u₀) = none := by
                  rw [State.update_apply_ne_root hupd₁_ℓ hne_hu, hfreshAnon]
                exact reborrowMutBorrow_bot true
                  (hS_l.wrap_loanShr_uniq hlook_l hnot_r hfl_l hupd_ℓ_l huniq_hr_l (hne_step_l hlook_l) himm_r)
                  (hS_r.wrap_loanShr_uniq hlook_r hnot_r hfl_r hupd_set_r huniq_hr_r (hne_step_r hlook_r) himm_r)
                  (State.lookup_of_update hupd_ℓ_l) (State.lookup_of_update hupd_set_r)
                  (huniq_hr_l.of_update hupd_ℓ_l) (huniq_hr_r.of_update hupd_set_r)
                  (.refl _) (.refl _) hx'_l hx'_r hev_a hev_b
                  hlook'_h₀ (State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l hne_1ℓ hupd_ℓ_l)
                  hne_1ℓ hupd₁_eq hfreshAnon_ℓ hu'_sz (huniq.of_update hupd_ℓ_l) hu'_ty)
          exact ⟨_, v_r, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_r, hloan_l, hupd_l, hval⟩
      · have hdisj : h₀.Disjoint h_r := ⟨hp₀, hp⟩
        have hlook_eq : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).lookup h_r = S_l.Ω.lookup h_r := by
          rw [State.lookup_set_ne_root _ _ hne_hu, State.lookup_of_update_disjoint hdisj hupd]
        have hlook_l : S_l.Ω.lookup h_r = some v_r := hlook_eq.symm.trans hlook_r
        refine finish_sharedBorrow_same_hole (S_r := S_r) hS_l hS_r hres_l hlook_l hlook_r hlook_eq himm_r hloan_r hupd_r (ℓ₁ + 1) ?_
        intro ℓ w Ω_a Ω_b x hv_a? hupd_a hupd_b hlook_a _ _ hwf_ax hx_a _ _ hcases
        dsimp only [S_r, EnvState.stepTo] at hupd_b ⊢
        obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ w)
        have hupd_set_b : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).update h_r (.loanShr ℓ w) =
            some (Ω₁_b.set (.unnamed u₀) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) := by
          rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_b]; rfl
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
        have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
        have hfreshAnon_b : Ω₁_b (.unnamed u₀) = none := by
          rw [State.update_apply_ne_root hupd₁_b hne_hu, hfreshAnon]
        have hlook_mx : (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty)).lookup h₀ = some (.borrowMut ℓ₀ u) := by
          rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀]
        obtain ⟨hv?', heval'⟩ := EvalHoleOrVal.exists_of_wf hwf_ax h₀ fun _ hc =>
          containsBorrowShrRes_of_lookup hlook_mx (by simpa [Val.containsBorrowShrRes] using hc)
        rw [State.set_set_comm Ω₁_b _ _ (hne_uv x)]
        exact ⟨_, StateRelEnv.reborrowMutBorrow
          (S_l := { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
          hlook_mx
          (State.FreshLoan.set_of_false hfl_a (.var x) (by simp [Val.containsLoan, hne_1ℓ]))
          (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
          (by change (Ω₁_b.set (.var x) (.borrowShr ℓ v_r.ty)) (.unnamed u₀) = none
              rw [State.set_ne _ _ (hne_uv x), hfreshAnon_b])
          heval' hsize ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))
          (eqUpToRegions_stateValTy_iff.mpr (eqUpToRegions_stateValTy_iff.mp hty)),
          (AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?).setOpt_anonVar u₀ hv? hv?'⟩
  | @moveValue S_l Ω₁ h_mv v u₀ τ hv? ρ' hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    let S_r : EnvState := S_l.stepTo (Ω₁.set (.unnamed u₀) v) ρ'
    have hrel_step : StateRelEnv S_l S_r :=
      StateRelEnv.moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty
    have hS_r := hrel_step.preserves_wf hS_l
    dsimp only [S_r, EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h_mv = some v at hlook
    have hne_uv : ∀ x : Var, Ident.unnamed u₀ ≠ Ident.var x := fun _ e => by cases e
    refine sharedBorrow_reduce_to_loanShr (S_r := S_r) hS_l hrel_step
      (immStepRel_moveValue hlook hupd hsize) hres_r hlook_r himm_r hloan_r hupd_r ?_
    intro p₀ h₀_r ℓ_b w_r vh rfl hlook₀_r hlook_vh hlift
    dsimp only [S_r, EnvState.stepTo] at hlook₀_r hlift
    by_cases hroot_u : h₀_r.root = .id (.unnamed u₀)
    · have hres_any : ∀ h₀_l, S_l.Ω.lookup h₀_l = some (.loanShr ℓ_b w_r) →
          ResolvePlace S_l.Ω .imm p ((h₀_l.step .loanShr).append vh) := by
        rcases hlift with ⟨hroot_var, _⟩ | ⟨_, rfl, hany⟩
        · rw [hroot_u] at hroot_var; cases hroot_var
        · exact hany
      obtain ⟨vh₀, heq₀⟩ := Hole.exists_root_append h₀_r
      rw [hroot_u, Hole.ofRoot] at heq₀
      rw [heq₀] at hlook₀_r hupd_r
      have hset_u : (Ω₁.set (.unnamed u₀) v).lookup (.id (.unnamed u₀)) = some v :=
        State.set_self _ _ _
      have hlook_v : v.lookup vh₀ = some (.loanShr ℓ_b w_r) := by
        rw [← State.lookup_append hset_u vh₀]; exact hlook₀_r
      have hlook₀_l : S_l.Ω.lookup (h_mv.append vh₀) = some (.loanShr ℓ_b w_r) := by
        rw [State.lookup_append hlook vh₀, hlook_v]
      refine finish_sharedBorrow_loanShr_pair (S_r := S_r) hS_l hS_r hlook₀_l hlook₀_r hlook_vh
        (hres_any _ hlook₀_l) himm_r hloan_r hupd_r 0 ?_
      intro ℓ w'_r Ω_a Ω_b x hv_a? hupd_a hupd_b _ hwf_ax hx_a _ _ hcases
      dsimp only [S_r, EnvState.stepTo] at hupd_b ⊢
      obtain ⟨v', hv'_upd, _⟩ := Val.update_lookup_self v vh₀ hlook_v (.loanShr ℓ_b w'_r)
      have hupd_a0 : S_l.Ω.update h_mv v' = some Ω_a := by
        rwa [State.update_append hlook vh₀ hv'_upd] at hupd_a
      have hupd_b0 : (Ω₁.set (.unnamed u₀) v).update (.id (.unnamed u₀)) v' = some Ω_b := by
        rwa [State.update_append hset_u vh₀ hv'_upd] at hupd_b
      simp only [State.update, State.set_set_self, Option.some.injEq] at hupd_b0
      subst hupd_b0
      have hlook_a : Ω_a.lookup h_mv = some v' := State.lookup_of_update hupd_a0
      have hne_mv := State.root_ne_id_of_lookup_of_eq_none hlook_a hx_a
      have hupd_a_bot : Ω_a.update h_mv (.bot τ) = some Ω₁ := by
        rw [State.update_idem hupd_a0]; exact hupd
      have hsz_w : w'_r.sizeof = w_r.sizeof ∧ EqUpToRegions w'_r.ty w_r.ty := by
        rcases hcases with ⟨rfl, _⟩ | ⟨hw_upd, _, _, _⟩
        · exact ⟨rfl, .refl _⟩
        · exact ⟨Val.update_sizeof_eq hlook_vh hw_upd rfl,
            Val.update_ty_eqUpToRegions hlook_vh hw_upd (.refl _)⟩
      have hv'_sz : v'.sizeof = τ.sizeof :=
        (Val.update_sizeof_eq hlook_v hv'_upd hsz_w.1).trans hsize
      have hv'_ty : EqUpToRegions v'.ty τ :=
        (Val.update_ty_eqUpToRegions hlook_v hv'_upd hsz_w.2).trans (eqUpToRegions_stateValTy_iff.mp hty)
      have hm : MoveValueRel h_mv u₀ τ (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty))
          ((Ω₁.set (.var x) (.borrowShr ℓ v_r.ty)).set (.unnamed u₀) v') :=
        ⟨hnotInBor, hnotInAbs, v', Ω₁.set (.var x) (.borrowShr ℓ v_r.ty),
          by rw [State.lookup_set_ne_root _ _ hne_mv, hlook_a],
          Val.hasOuterLoan_update_loanShr hnoOuterLoan hlook_v hv'_upd,
          by rw [State.update_set_ne_root _ _ _ hne_mv, hupd_a_bot]; rfl,
          by rw [State.set_ne _ _ (hne_uv x), hfresh],
          hv'_sz, hv'_ty, rfl⟩
      obtain ⟨ρ_res, hstep, hsym, hback⟩ := MoveValueRel.exists_stateRelMEnv hwf_ax hm
      have hstep' := hstep.to_stateRelEnv
      dsimp only [EnvState.stepTo] at hstep' hsym hback
      rw [State.set_set_comm Ω₁ _ _ (hne_uv x).symm] at hstep'
      refine ⟨ρ_res, hstep', fun σ => ?_, fun a => ?_⟩
      · rw [hsym σ, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm, href.lookup?_symVar σ,
          HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u₀ σ).symm]
      · rw [hback a, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm, href.lookup?_backVar a,
          HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u₀ a).symm]
    · have hlook₁_0 : Ω₁.lookup h₀_r = some (.loanShr ℓ_b w_r) := by
        rwa [State.lookup_set_ne_root _ _ hroot_u] at hlook₀_r
      have hnotShr_mv : h_mv.insideSharedValue = Bool.false := by
        have key : ∀ (h : Hole), h.insideBorrowedValue = Bool.false → h.insideSharedValue = Bool.false := by
          intro h hb
          induction h with
          | id _ | abs _ _ => rfl
          | step _ δ ih =>
            cases δ <;> simp only [Hole.insideBorrowedValue, Hole.insideSharedValue,
              ValStep.isBorrowed, ValStep.isShared, Bool.false_or, Bool.true_or] at hb ⊢
            all_goals first | cases hb | exact ih hb
        exact key h_mv hnotInBor
      have hdisj : h_mv.Disjoint h₀_r :=
        Hole.disjoint_of_atomic_and_loanShr (State.lookup_of_update hupd)
          Val.isAtomic_bot (by intro h; cases h) hlook₁_0 hnotShr_mv
      have hlook₀_l : S_l.Ω.lookup h₀_r = some (.loanShr ℓ_b w_r) := by
        rwa [State.lookup_of_update_disjoint hdisj hupd] at hlook₁_0
      have hres_l : ResolvePlace S_l.Ω .imm p ((h₀_r.step .loanShr).append vh) := by
        rcases hlift with ⟨_, _, _, hsame⟩ | ⟨_, rfl, hany⟩
        · exact hsame ℓ_b hlook₀_l
        · exact hany h₀_r hlook₀_l
      refine finish_sharedBorrow_loanShr_pair (S_r := S_r) hS_l hS_r hlook₀_l hlook₀_r hlook_vh
        hres_l himm_r hloan_r hupd_r 0 ?_
      intro ℓ w'_r Ω_a Ω_b x hv_a? hupd_a hupd_b _ hwf_ax hx_a _ _ _
      dsimp only [S_r, EnvState.stepTo] at hupd_b ⊢
      obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁_0 (.loanShr ℓ_b w'_r)
      have hupd_set_b : (Ω₁.set (.unnamed u₀) v).update h₀_r (.loanShr ℓ_b w'_r) =
          some (Ω₁_b.set (.unnamed u₀) v) := by
        rw [State.update_set_ne_root _ _ _ hroot_u, hupd₁_b]; rfl
      rw [hupd_set_b] at hupd_b; injection hupd_b with hEq_b; subst hEq_b
      have hlook_a_mv : Ω_a.lookup h_mv = some v := by
        rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
      obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
      rw [hupd₁_b] at h₂; injection h₂ with hEq; subst hEq
      have hne_mv := State.root_ne_id_of_lookup_of_eq_none hlook_a_mv hx_a
      have hfresh_b : Ω₁_b (.unnamed u₀) = none := by
        rw [State.update_apply_ne_root hupd₁_b hroot_u, hfresh]
      have hm : MoveValueRel h_mv u₀ τ (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty))
          ((Ω₁_b.set (.var x) (.borrowShr ℓ v_r.ty)).set (.unnamed u₀) v) :=
        ⟨hnotInBor, hnotInAbs, v, Ω₁_b.set (.var x) (.borrowShr ℓ v_r.ty),
          by rw [State.lookup_set_ne_root _ _ hne_mv, hlook_a_mv], hnoOuterLoan,
          by rw [State.update_set_ne_root _ _ _ hne_mv, h₁]; rfl,
          by rw [State.set_ne _ _ (hne_uv x), hfresh_b],
          hsize, eqUpToRegions_stateValTy_iff.mp hty, rfl⟩
      obtain ⟨ρ_res, hstep, hsym, hback⟩ := MoveValueRel.exists_stateRelMEnv hwf_ax hm
      have hstep' := hstep.to_stateRelEnv
      dsimp only [EnvState.stepTo] at hstep' hsym hback
      rw [State.set_set_comm Ω₁_b _ _ (hne_uv x).symm] at hstep'
      refine ⟨ρ_res, hstep', fun σ => ?_, fun a => ?_⟩
      · rw [hsym σ, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm, href.lookup?_symVar σ,
          HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u₀ σ).symm]
      · rw [hback a, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm, href.lookup?_backVar a,
          HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u₀ a).symm]
  | @freshMutLoan S_l Ω₁ h_m v ℓ₀ τ u₀ hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    let S_r : EnvState := S_l.stepTo (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ v)) ρ'
    have hrel_step : StateRelEnv S_l S_r :=
      StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty
    have hS_r := hrel_step.preserves_wf hS_l
    dsimp only [S_r, EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h_m = some v at hlook
    change S_l.Ω.FreshLoan ℓ₀ at hfreshLoan
    have hne_uv : ∀ x : Var, Ident.unnamed u₀ ≠ Ident.var x := fun _ e => by cases e
    refine sharedBorrow_reduce_to_loanShr (S_r := S_r) hS_l hrel_step
      (immStepRel_freshMutLoan hlook hfreshLoan hupd hsize) hres_r hlook_r himm_r hloan_r hupd_r ?_
    intro p₀ h₀_r ℓ_b w_r vh rfl hlook₀_r hlook_vh hlift
    dsimp only [S_r, EnvState.stepTo] at hlook₀_r hlift
    by_cases hroot_u : h₀_r.root = .id (.unnamed u₀)
    · have hres_any : ∀ h₀_l, S_l.Ω.lookup h₀_l = some (.loanShr ℓ_b w_r) →
          ResolvePlace S_l.Ω .imm p ((h₀_l.step .loanShr).append vh) := by
        rcases hlift with ⟨hroot_var, _⟩ | ⟨_, ⟨rfl, _⟩, hany⟩
        · rw [hroot_u] at hroot_var; cases hroot_var
        · exact hany
      obtain ⟨vh₀, heq₀⟩ := Hole.exists_root_append h₀_r
      rw [hroot_u, Hole.ofRoot] at heq₀
      rw [heq₀] at hlook₀_r hupd_r
      have hset_u : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ v)).lookup (.id (.unnamed u₀)) =
          some (.borrowMut ℓ₀ v) := State.set_self _ _ _
      have hlook_bm : (Val.borrowMut ℓ₀ v).lookup vh₀ = some (.loanShr ℓ_b w_r) := by
        rw [← State.lookup_append hset_u vh₀]; exact hlook₀_r
      rcases Hole.ValHole.cases_head vh₀ with rfl | ⟨δ₀, vh₀', rfl⟩
      · simp [Val.lookup] at hlook_bm
      · rw [Val.lookup_prepend] at hlook_bm
        cases δ₀ <;> simp [Val.lookup] at hlook_bm
        have hlook₀_l : S_l.Ω.lookup (h_m.append vh₀') = some (.loanShr ℓ_b w_r) := by
          rw [State.lookup_append hlook vh₀', hlook_bm]
        refine finish_sharedBorrow_loanShr_pair (S_r := S_r) hS_l hS_r hlook₀_l hlook₀_r hlook_vh
          (hres_any _ hlook₀_l) himm_r hloan_r hupd_r (ℓ₀ + 1) ?_
        intro ℓ w'_r Ω_a Ω_b x hv_a? hupd_a hupd_b _ hwf_ax hx_a _ _ hcases
        dsimp only [S_r, EnvState.stepTo] at hupd_b hcases ⊢
        obtain ⟨hfl_a, hne_0ℓ⟩ :=
          freshLoan_and_ne_of_loanShr_pair_cases hfreshLoan hlook₀_l hlook_vh hupd_a hcases
        obtain ⟨v', hv'_upd, _⟩ := Val.update_lookup_self v vh₀' hlook_bm (.loanShr ℓ_b w'_r)
        have hupd_a0 : S_l.Ω.update h_m v' = some Ω_a := by
          rwa [State.update_append hlook vh₀' hv'_upd] at hupd_a
        have hstep_u : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ v)).lookup
            ((Hole.id (.unnamed u₀)).step .borrowMut) = some v := by
          simp [State.lookup]
        have hupd_b0 : Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ v') = Ω_b := by
          rw [Hole.append_prepend, State.update_append hstep_u vh₀' hv'_upd] at hupd_b
          simpa [State.update, hset_u, State.set_set_self] using hupd_b
        subst hupd_b0
        have hlook_a : Ω_a.lookup h_m = some v' := State.lookup_of_update hupd_a0
        have hne_m := State.root_ne_id_of_lookup_of_eq_none hlook_a hx_a
        have hupd_a_lm : Ω_a.update h_m (.loanMut ℓ₀ τ) = some Ω₁ := by
          rw [State.update_idem hupd_a0]; exact hupd
        have hsz_w : w'_r.sizeof = w_r.sizeof ∧ EqUpToRegions w'_r.ty w_r.ty := by
          rcases hcases with ⟨rfl, _⟩ | ⟨hw_upd, _, _, _⟩
          · exact ⟨rfl, .refl _⟩
          · exact ⟨Val.update_sizeof_eq hlook_vh hw_upd rfl,
              Val.update_ty_eqUpToRegions hlook_vh hw_upd (.refl _)⟩
        have hv'_sz : v'.sizeof = τ.sizeof :=
          (Val.update_sizeof_eq hlook_bm hv'_upd hsz_w.1).trans hsize
        have hv'_ty : EqUpToRegions v'.ty τ :=
          (Val.update_ty_eqUpToRegions hlook_bm hv'_upd hsz_w.2).trans (eqUpToRegions_stateValTy_iff.mp hty)
        have hm : FreshMutLoanRel h_m ℓ₀ τ u₀ (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty))
            ((Ω₁.set (.var x) (.borrowShr ℓ v_r.ty)).set (.unnamed u₀) (.borrowMut ℓ₀ v')) :=
          ⟨hnotInShr, hnotInAbs,
            State.FreshLoan.set_of_false hfl_a (.var x) (by simp [Val.containsLoan, hne_0ℓ]),
            v', Ω₁.set (.var x) (.borrowShr ℓ v_r.ty),
            by rw [State.lookup_set_ne_root _ _ hne_m, hlook_a],
            by rw [State.update_set_ne_root _ _ _ hne_m, hupd_a_lm]; rfl,
            by rw [State.set_ne _ _ (hne_uv x), hfreshAnon],
            hv'_sz, hv'_ty, rfl⟩
        obtain ⟨ρ_res, hstep, hsym, hback⟩ := FreshMutLoanRel.exists_stateRelMEnv hwf_ax hm
        have hstep' := hstep.to_stateRelEnv
        dsimp only [EnvState.stepTo] at hstep' hsym hback
        rw [State.set_set_comm Ω₁ _ _ (hne_uv x).symm] at hstep'
        refine ⟨ρ_res, hstep', fun σ => ?_, fun a => ?_⟩
        · rw [hsym σ, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm, href.lookup?_symVar σ,
            initFreshMutLoanRootEnv_lookup?_symVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u₀ σ).symm]
        · rw [hback a, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm, href.lookup?_backVar a,
            initFreshMutLoanRootEnv_lookup?_backVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u₀ a).symm]
    · have hlook₁_0 : Ω₁.lookup h₀_r = some (.loanShr ℓ_b w_r) := by
        rwa [State.lookup_set_ne_root _ _ hroot_u] at hlook₀_r
      have hdisj : h_m.Disjoint h₀_r :=
        Hole.disjoint_of_atomic_and_loanShr (State.lookup_of_update hupd)
          (Val.isAtomic_loanMut ℓ₀) (by intro h; cases h) hlook₁_0 hnotInShr
      have hlook₀_l : S_l.Ω.lookup h₀_r = some (.loanShr ℓ_b w_r) := by
        rwa [State.lookup_of_update_disjoint hdisj hupd] at hlook₁_0
      have hres_l : ResolvePlace S_l.Ω .imm p ((h₀_r.step .loanShr).append vh) := by
        rcases hlift with ⟨_, _, _, hsame⟩ | ⟨_, ⟨rfl, _⟩, hany⟩
        · exact hsame ℓ_b hlook₀_l
        · exact hany h₀_r hlook₀_l
      refine finish_sharedBorrow_loanShr_pair (S_r := S_r) hS_l hS_r hlook₀_l hlook₀_r hlook_vh
        hres_l himm_r hloan_r hupd_r (ℓ₀ + 1) ?_
      intro ℓ w'_r Ω_a Ω_b x hv_a? hupd_a hupd_b _ hwf_ax hx_a _ _ hcases
      dsimp only [S_r, EnvState.stepTo] at hupd_b hcases ⊢
      obtain ⟨hfl_a, hne_0ℓ⟩ :=
        freshLoan_and_ne_of_loanShr_pair_cases hfreshLoan hlook₀_l hlook_vh hupd_a hcases
      obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁_0 (.loanShr ℓ_b w'_r)
      have hupd_set_b : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ v)).update h₀_r (.loanShr ℓ_b w'_r) =
          some (Ω₁_b.set (.unnamed u₀) (.borrowMut ℓ₀ v)) := by
        rw [State.update_set_ne_root _ _ _ hroot_u, hupd₁_b]; rfl
      rw [hupd_set_b] at hupd_b; injection hupd_b with hEq_b; subst hEq_b
      have hlook_a_m : Ω_a.lookup h_m = some v := by
        rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
      obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
      rw [hupd₁_b] at h₂; injection h₂ with hEq; subst hEq
      have hne_m := State.root_ne_id_of_lookup_of_eq_none hlook_a_m hx_a
      have hfresh_b : Ω₁_b (.unnamed u₀) = none := by
        rw [State.update_apply_ne_root hupd₁_b hroot_u, hfreshAnon]
      have hm : FreshMutLoanRel h_m ℓ₀ τ u₀ (Ω_a.set (.var x) (.borrowShr ℓ v_r.ty))
          ((Ω₁_b.set (.var x) (.borrowShr ℓ v_r.ty)).set (.unnamed u₀) (.borrowMut ℓ₀ v)) :=
        ⟨hnotInShr, hnotInAbs,
          State.FreshLoan.set_of_false hfl_a (.var x) (by simp [Val.containsLoan, hne_0ℓ]),
          v, Ω₁_b.set (.var x) (.borrowShr ℓ v_r.ty),
          by rw [State.lookup_set_ne_root _ _ hne_m, hlook_a_m],
          by rw [State.update_set_ne_root _ _ _ hne_m, h₁]; rfl,
          by rw [State.set_ne _ _ (hne_uv x), hfresh_b],
          hsize, eqUpToRegions_stateValTy_iff.mp hty, rfl⟩
      obtain ⟨ρ_res, hstep, hsym, hback⟩ := FreshMutLoanRel.exists_stateRelMEnv hwf_ax hm
      have hstep' := hstep.to_stateRelEnv
      dsimp only [EnvState.stepTo] at hstep' hsym hback
      rw [State.set_set_comm Ω₁_b _ _ (hne_uv x).symm] at hstep'
      refine ⟨ρ_res, hstep', fun σ => ?_, fun a => ?_⟩
      · rw [hsym σ, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm, href.lookup?_symVar σ,
          initFreshMutLoanRootEnv_lookup?_symVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u₀ σ).symm]
      · rw [hback a, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm, href.lookup?_backVar a,
          initFreshMutLoanRootEnv_lookup?_backVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u₀ a).symm]
  | @absPerm S_l A vals' hA hperm huniq =>
    have hrel_step : StateRelEnv S_l (S_l.permAbsVals A vals') :=
      StateRelEnv.absPerm hA hperm huniq
    change S_l.Ω.findAbs? A.absId = some A at hA
    change S_l.Ω.UniqueAbsAt A.absId at huniq
    dsimp only [EnvState.permAbsVals, EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r ⊢
    refine sharedBorrow_updateAbsVals_slot_rel (ρ_r := applyAbsPermHLLC A vals' S_l.ρ) hS_l hA hrel_step
      (immStepRel_absPerm hA hperm) And.left hres_r hlook_r himm_r hloan_r hupd_r ?_ ?_
    · intro _ _ _ _ ℓ Ω_a x hv_a? _ hupd_a _ hA_a _
      have hag := applyAbsPermHLLC_agreeExceptVar A vals' (AgreeExceptVar.refl x hv_a? S_l.ρ)
      exact ⟨_, StateRelEnv.absPerm
        (S_l := { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        hA_a hperm ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)),
        hag.lookup?_symVar, hag.lookup?_backVar⟩
    · intro idx_r v₀_r vh₀ ℓ_b w_r hget_r hsub_r
      obtain ⟨idx_l, hget_l, hset_perm⟩ := State.perm_exists_index_of_getElem? hperm.symm hget_r
      refine ⟨idx_l, v₀_r, vh₀, hget_l, hsub_r, ?_⟩
      intro v₀'_l v₀'_r w'_r ℓ x hv_a? hv₀'_l hv₀'_r _ hupd_a _ hcases'
      rw [hv₀'_l] at hv₀'_r; injection hv₀'_r with hEq_v; subst hEq_v
      have hA' : ((S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_l v₀'_l)).findAbs? A.absId =
          some { A with vals := A.vals.set idx_l v₀'_l } :=
        State.findAbs?_updateAbsVals_self hA _
      have huniq' : ((S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_l v₀'_l)).UniqueAbsAt A.absId := by
        rw [← State.set_updateAbsVals]
        exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
      have hmut := Val.activeMut_of_loanShr_slot hsub_r hv₀'_l hcases'.1
      have hrho_eq : applyAbsPermHLLC { A with vals := A.vals.set idx_l v₀'_l } (vals'.set idx_r v₀'_l)
          (S_l.ρ.setOpt (progVar x) hv_a?) = applyAbsPermHLLC A vals' (S_l.ρ.setOpt (progVar x) hv_a?) :=
        applyAbsPermHLLC_congr_mutTyped _ rfl
          (List.flatMap_set_eq_of_eq_bor Val.activeLoansMutTyped hget_l hmut.2.2.1)
          (List.flatMap_set_eq_of_eq_bor Val.activeBorrowsMutTyped hget_l hmut.2.2.2.1)
          (List.flatMap_set_eq_of_eq_bor Val.activeLoansMutTyped hget_r hmut.2.2.1)
          (List.flatMap_set_eq_of_eq_bor Val.activeBorrowsMutTyped hget_r hmut.2.2.2.1)
      have hag := applyAbsPermHLLC_agreeExceptVar A vals' (AgreeExceptVar.refl x hv_a? S_l.ρ)
      have hst : StateRelEnv
          { Ω := (S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_l v₀'_l),
            ρ := S_l.ρ.setOpt (progVar x) hv_a? }
          { Ω := (S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (vals'.set idx_r v₀'_l),
            ρ := applyAbsPermHLLC { A with vals := A.vals.set idx_l v₀'_l } (vals'.set idx_r v₀'_l)
              (S_l.ρ.setOpt (progVar x) hv_a?) } := by
        simpa only [EnvState.permAbsVals, EnvState.stepTo, State.updateAbsVals_updateAbsVals] using
          StateRelEnv.absPerm
            (S_l := { Ω := (S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_l v₀'_l),
                      ρ := S_l.ρ.setOpt (progVar x) hv_a? })
            (A := { A with vals := A.vals.set idx_l v₀'_l })
            hA' (hset_perm v₀'_l).symm huniq'
      rw [hrho_eq] at hst
      exact ⟨_, hst, hag.lookup?_symVar, hag.lookup?_backVar⟩
  | @absClearValue S_l A v_clr pre suf hA hplain hvals huniq =>
    have hrel_step : StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ suf)) S_l.ρ) :=
      StateRelEnv.absClearValue hA hplain hvals huniq
    change S_l.Ω.findAbs? A.absId = some A at hA
    change S_l.Ω.UniqueAbsAt A.absId at huniq
    dsimp only [EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r ⊢
    refine sharedBorrow_updateAbsVals_slot_rel (ρ_r := S_l.ρ) hS_l hA hrel_step
      (immStepRel_absClearValue hA hvals) And.left hres_r hlook_r himm_r hloan_r hupd_r ?_ ?_
    · intro _ _ _ _ ℓ Ω_a x hv_a? _ hupd_a _ hA_a _
      exact ⟨_, StateRelEnv.absClearValue
        (S_l := { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        hA_a hplain hvals ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)),
        AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?⟩
    · intro idx_r v₀_r vh₀ ℓ_b w_r hget_r hsub_r
      by_cases hlt : idx_r < pre.length
      · have hget_pre : pre[idx_r]? = some v₀_r := by
          rwa [List.getElem?_append_left hlt] at hget_r
        have hget_l : A.vals[idx_r]? = some v₀_r := by
          rw [hvals, List.append_assoc, List.getElem?_append_left hlt, hget_pre]
        refine ⟨idx_r, v₀_r, vh₀, hget_l, hsub_r, ?_⟩
        intro v₀'_l v₀'_r w'_r ℓ x hv_a? hv₀'_l hv₀'_r _ hupd_a _ _
        rw [hv₀'_l] at hv₀'_r; injection hv₀'_r with hEq_v; subst hEq_v
        have hA' : ((S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_r v₀'_l)).findAbs? A.absId =
            some { A with vals := A.vals.set idx_r v₀'_l } :=
          State.findAbs?_updateAbsVals_self hA _
        have huniq' : ((S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_r v₀'_l)).UniqueAbsAt A.absId := by
          rw [← State.set_updateAbsVals]
          exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
        have hvals' : (A.vals.set idx_r v₀'_l) = (pre.set idx_r v₀'_l) ++ [v_clr] ++ suf := by
          rw [hvals, List.append_assoc, List.set_append_left _ _ hlt, ← List.append_assoc]
        have hrhs' : (pre ++ suf).set idx_r v₀'_l = (pre.set idx_r v₀'_l) ++ suf :=
          List.set_append_left _ _ hlt
        rw [hrhs']
        refine ⟨_, ?_, AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?⟩
        simpa only [EnvState.stepTo, State.updateAbsVals_updateAbsVals] using
          StateRelEnv.absClearValue
            (S_l := { Ω := (S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_r v₀'_l),
                      ρ := S_l.ρ.setOpt (progVar x) hv_a? })
            (A := { A with vals := A.vals.set idx_r v₀'_l })
            hA' hplain hvals' huniq'
      · have hge : pre.length ≤ idx_r := Nat.le_of_not_lt hlt
        have hget_suf : suf[idx_r - pre.length]? = some v₀_r := by
          rwa [List.getElem?_append_right hge] at hget_r
        have hge1 : (pre ++ [v_clr]).length ≤ idx_r + 1 := by simp; omega
        have hsub1 : (idx_r + 1) - (pre ++ [v_clr]).length = idx_r - pre.length := by simp
        have hget_l : A.vals[idx_r + 1]? = some v₀_r := by
          rw [hvals, List.getElem?_append_right hge1, hsub1, hget_suf]
        refine ⟨idx_r + 1, v₀_r, vh₀, hget_l, hsub_r, ?_⟩
        intro v₀'_l v₀'_r w'_r ℓ x hv_a? hv₀'_l hv₀'_r _ hupd_a _ _
        rw [hv₀'_l] at hv₀'_r; injection hv₀'_r with hEq_v; subst hEq_v
        have hA' : ((S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set (idx_r + 1) v₀'_l)).findAbs? A.absId =
            some { A with vals := A.vals.set (idx_r + 1) v₀'_l } :=
          State.findAbs?_updateAbsVals_self hA _
        have huniq' : ((S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set (idx_r + 1) v₀'_l)).UniqueAbsAt A.absId := by
          rw [← State.set_updateAbsVals]
          exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
        have hvals' : A.vals.set (idx_r + 1) v₀'_l = pre ++ [v_clr] ++ (suf.set (idx_r - pre.length) v₀'_l) := by
          rw [hvals, List.set_append_right _ _ hge1, hsub1]
        have hrhs' : (pre ++ suf).set idx_r v₀'_l = pre ++ (suf.set (idx_r - pre.length) v₀'_l) :=
          List.set_append_right _ _ hge
        rw [hrhs']
        refine ⟨_, ?_, AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?⟩
        simpa only [EnvState.stepTo, State.updateAbsVals_updateAbsVals] using
          StateRelEnv.absClearValue
            (S_l := { Ω := (S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set (idx_r + 1) v₀'_l),
                      ρ := S_l.ρ.setOpt (progVar x) hv_a? })
            (A := { A with vals := A.vals.set (idx_r + 1) v₀'_l })
            hA' hplain hvals' huniq'
  | @absEndDupSharedBorrow S_l A ℓ₀ τ₁ τ₂ pre suf hA hvals hloan_ex huniq =>
    have hrel_step : StateRelEnv S_l
        (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)) S_l.ρ) :=
      StateRelEnv.absEndDupSharedBorrow hA hvals hloan_ex huniq
    change S_l.Ω.findAbs? A.absId = some A at hA
    change S_l.Ω.UniqueAbsAt A.absId at huniq
    obtain ⟨h_l0, u₀, hlook_l0⟩ := hloan_ex
    change S_l.Ω.lookup h_l0 = some (.loanShr ℓ₀ u₀) at hlook_l0
    dsimp only [EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r ⊢
    refine sharedBorrow_updateAbsVals_slot_rel (ρ_r := S_l.ρ) hS_l hA hrel_step
      (immStepRel_absEndDupSharedBorrow hA hvals) And.left hres_r hlook_r himm_r hloan_r hupd_r ?_ ?_
    · intro _ _ _ _ ℓ Ω_a x hv_a? _ hupd_a hx_a hA_a ⟨_, hex_loan⟩
      obtain ⟨h_l', u₀', hlook_a₀⟩ := hex_loan ℓ₀ h_l0 u₀ hlook_l0
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a₀ hx_a
      exact ⟨_, StateRelEnv.absEndDupSharedBorrow
        (S_l := { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        hA_a hvals
        ⟨h_l', u₀', by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne, hlook_a₀]⟩
        ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)),
        AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?⟩
    · intro idx_r v₀_r vh₀ ℓ_b w_r hget_r hsub_r
      by_cases hlt : idx_r < pre.length
      · have hget_pre : pre[idx_r]? = some v₀_r := by
          rw [List.append_assoc, List.getElem?_append_left hlt] at hget_r; exact hget_r
        have hget_l : A.vals[idx_r]? = some v₀_r := by
          rw [hvals, List.append_assoc, List.getElem?_append_left hlt, hget_pre]
        refine ⟨idx_r, v₀_r, vh₀, hget_l, hsub_r, ?_⟩
        intro v₀'_l v₀'_r w'_r ℓ x hv_a? hv₀'_l hv₀'_r _ hupd_a hx_l ⟨_, hex_loan⟩
        rw [hv₀'_l] at hv₀'_r; injection hv₀'_r with hEq_v; subst hEq_v
        obtain ⟨h_l', u₀', hlook_a₀⟩ := hex_loan ℓ₀ h_l0 u₀ hlook_l0
        have hx_a : (S_l.Ω.updateAbsVals A.absId (A.vals.set idx_r v₀'_l)) (.var x) = none := hx_l
        have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a₀ hx_a
        have hA' : ((S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_r v₀'_l)).findAbs? A.absId =
            some { A with vals := A.vals.set idx_r v₀'_l } :=
          State.findAbs?_updateAbsVals_self hA _
        have huniq' : ((S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_r v₀'_l)).UniqueAbsAt A.absId := by
          rw [← State.set_updateAbsVals]
          exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
        have hvals' : A.vals.set idx_r v₀'_l = (pre.set idx_r v₀'_l) ++ [Val.borrowShr ℓ₀ τ₁, Val.borrowShr ℓ₀ τ₂] ++ suf := by
          rw [hvals, List.append_assoc, List.set_append_left _ _ hlt, ← List.append_assoc]
        have hrhs' : (pre ++ [Val.borrowShr ℓ₀ τ₁] ++ suf).set idx_r v₀'_l = (pre.set idx_r v₀'_l) ++ [Val.borrowShr ℓ₀ τ₁] ++ suf := by
          rw [List.append_assoc, List.set_append_left _ _ hlt, ← List.append_assoc]
        rw [hrhs']
        refine ⟨_, ?_, AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?⟩
        simpa only [EnvState.stepTo, State.updateAbsVals_updateAbsVals] using
          StateRelEnv.absEndDupSharedBorrow
            (S_l := { Ω := (S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set idx_r v₀'_l),
                      ρ := S_l.ρ.setOpt (progVar x) hv_a? })
            (A := { A with vals := A.vals.set idx_r v₀'_l })
            hA' hvals'
            ⟨h_l', u₀', by dsimp only [EnvState.lookup]; rw [← State.set_updateAbsVals, State.lookup_set_ne_root _ _ hne, hlook_a₀]⟩
            huniq'
      · by_cases heq_len : idx_r = pre.length
        · subst heq_len
          have hmid : (pre ++ [Val.borrowShr ℓ₀ τ₁] ++ suf)[pre.length]? = some (Val.borrowShr ℓ₀ τ₁) := by
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
            simp
          rw [hmid] at hget_r; injection hget_r with hEq_v; subst hEq_v
          obtain ⟨_, hEq_l⟩ := Val.lookup_eq_of_isAtomic (Val.isAtomic_borrowShr ℓ₀) hsub_r
          cases hEq_l
        · have hge_r : (pre ++ [Val.borrowShr ℓ₀ τ₁]).length ≤ idx_r := by simp; omega
          have hget_suf : suf[idx_r - (pre ++ [Val.borrowShr ℓ₀ τ₁]).length]? = some v₀_r := by
            rwa [List.getElem?_append_right hge_r] at hget_r
          have hge_l : (pre ++ [Val.borrowShr ℓ₀ τ₁, Val.borrowShr ℓ₀ τ₂]).length ≤ idx_r + 1 := by simp; omega
          have hsub_eq : (idx_r + 1) - (pre ++ [Val.borrowShr ℓ₀ τ₁, Val.borrowShr ℓ₀ τ₂]).length =
              idx_r - (pre ++ [Val.borrowShr ℓ₀ τ₁]).length := by simp
          have hget_l : A.vals[idx_r + 1]? = some v₀_r := by
            rw [hvals, List.getElem?_append_right hge_l, hsub_eq, hget_suf]
          refine ⟨idx_r + 1, v₀_r, vh₀, hget_l, hsub_r, ?_⟩
          intro v₀'_l v₀'_r w'_r ℓ x hv_a? hv₀'_l hv₀'_r _ hupd_a hx_l ⟨_, hex_loan⟩
          rw [hv₀'_l] at hv₀'_r; injection hv₀'_r with hEq_v; subst hEq_v
          obtain ⟨h_l', u₀', hlook_a₀⟩ := hex_loan ℓ₀ h_l0 u₀ hlook_l0
          have hx_a : (S_l.Ω.updateAbsVals A.absId (A.vals.set (idx_r + 1) v₀'_l)) (.var x) = none := hx_l
          have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a₀ hx_a
          have hA' : ((S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set (idx_r + 1) v₀'_l)).findAbs? A.absId =
              some { A with vals := A.vals.set (idx_r + 1) v₀'_l } :=
            State.findAbs?_updateAbsVals_self hA _
          have huniq' : ((S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set (idx_r + 1) v₀'_l)).UniqueAbsAt A.absId := by
            rw [← State.set_updateAbsVals]
            exact (State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a)
          have hvals' : A.vals.set (idx_r + 1) v₀'_l =
              pre ++ [Val.borrowShr ℓ₀ τ₁, Val.borrowShr ℓ₀ τ₂] ++ (suf.set (idx_r - (pre ++ [Val.borrowShr ℓ₀ τ₁]).length) v₀'_l) := by
            rw [hvals, List.set_append_right _ _ hge_l, hsub_eq]
          have hrhs' : (pre ++ [Val.borrowShr ℓ₀ τ₁] ++ suf).set idx_r v₀'_l =
              pre ++ [Val.borrowShr ℓ₀ τ₁] ++ (suf.set (idx_r - (pre ++ [Val.borrowShr ℓ₀ τ₁]).length) v₀'_l) :=
            List.set_append_right _ _ hge_r
          rw [hrhs']
          refine ⟨_, ?_, AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?⟩
          simpa only [EnvState.stepTo, State.updateAbsVals_updateAbsVals] using
            StateRelEnv.absEndDupSharedBorrow
              (S_l := { Ω := (S_l.Ω.set (.var x) (.borrowShr ℓ v_r.ty)).updateAbsVals A.absId (A.vals.set (idx_r + 1) v₀'_l),
                        ρ := S_l.ρ.setOpt (progVar x) hv_a? })
              (A := { A with vals := A.vals.set (idx_r + 1) v₀'_l })
              hA' hvals'
              ⟨h_l', u₀', by dsimp only [EnvState.lookup]; rw [← State.set_updateAbsVals, State.lookup_set_ne_root _ _ hne, hlook_a₀]⟩
              huniq'
  | toAbs hlook hsrc htoAbs hnodup hfresh =>
    exact h_toAbs hS_l hlook hsrc htoAbs hnodup hfresh hres_r hlook_r himm_r hloan_r hupd_r
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact h_mergeAbs hS_l hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hres_r hlook_r himm_r hloan_r hupd_r
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact h_freshSharedLoan hS_l hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan hres_r hlook_r himm_r hloan_r hupd_r
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact h_reborrowSharedLoan hS_l hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits hres_r hlook_r himm_r hloan_r hupd_r
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact h_absEndSharedLoan hS_l hinAbs hlook hnoBor hupd hfreshLoan huniq hres_r hlook_r himm_r hloan_r hupd_r
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact h_reborrowSharedBorrow hS_l hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits hres_r hlook_r himm_r hloan_r hupd_r
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact h_absDeconstructPair hS_l hA hvals hplain₀ hplain₁ huniq hres_r hlook_r himm_r hloan_r hupd_r
  | absDeconstructSum hA hw hvals hplain huniq =>
    exact h_absDeconstructSum hS_l hA hw hvals hplain huniq hres_r hlook_r himm_r hloan_r hupd_r
  | @botCongr S_l Ω_r h₀ τ₁ τ₂ hlook hupd hty huniq =>
    let S_r : EnvState := S_l.stepTo Ω_r S_l.ρ
    have hrel_step : StateRelEnv S_l S_r := StateRelEnv.botCongr hlook hupd hty huniq
    have hS_r := hrel_step.preserves_wf hS_l
    dsimp only [S_r, EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h₀ = some (.bot τ₁) at hlook
    change h₀.UniqueAbsIn S_l.Ω at huniq
    have hres_l : ResolvePlace S_l.Ω .imm p h_r :=
      ResolvePlace.of_update_atomic_not_borrowShr_imm hlook hupd
        (by simpa [Val.sizeof] using (sizeof_eq_of_eqUpToRegions hty).symm)
        Val.isAtomic_bot (fun _ _ h => by cases h) hres_r
    have hdisj : h₀.Disjoint h_r :=
      Hole.disjoint_of_canTakeImmBor_bad_atomic (State.lookup_of_update hupd)
        Val.isAtomic_bot rfl hlook_r himm_r
    have hlook_eq : Ω_r.lookup h_r = S_l.Ω.lookup h_r := State.lookup_of_update_disjoint hdisj hupd
    have hlook_l : S_l.Ω.lookup h_r = some v_r := hlook_eq.symm.trans hlook_r
    refine finish_sharedBorrow_same_hole (S_r := S_r) hS_l hS_r hres_l hlook_l hlook_r hlook_eq himm_r hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hupd_a hupd_b _ _ _ _ hx_a _ _ _
    dsimp only [S_r, EnvState.stepTo] at hupd_b ⊢
    have hlook_a_h₀ : Ω_a.lookup h₀ = some (.bot τ₁) := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    exact ⟨_, StateRelEnv.botCongr
      (S_l := { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a)),
      AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?⟩
  | @borrowCongr S_l Ω_r h₀ ℓ₀ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    let S_r : EnvState := S_l.stepTo Ω_r S_l.ρ
    have hrel_step : StateRelEnv S_l S_r := StateRelEnv.borrowCongr hv hlook hupd hty huniq
    have hS_r := hrel_step.preserves_wf hS_l
    dsimp only [S_r, EnvState.stepTo] at hres_r hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h₀ = some v₁ at hlook
    change h₀.UniqueAbsIn S_l.Ω at huniq
    have hres_l : ResolvePlace S_l.Ω .imm p h_r :=
      ResolvePlace.of_update_borrowCongr_imm hv hlook hupd hres_r
    have huniq_hr_l := hS_l.wf_Ω.allUniqueAbs.uniqueAbsIn h_r
    have huniq_hr_r := hS_r.wf_Ω.allUniqueAbs.uniqueAbsIn h_r
    have hne_step_l : ∀ {u}, S_l.Ω.lookup h_r = some u → ∀ h', h_r ≠ .step h' .loanShr :=
      fun hlk => Hole.ne_step_loanShr_of_lookup_resolvePlace hS_l.wf_Ω hres_l hlk
    have hne_step_r : ∀ {u}, S_r.Ω.lookup h_r = some u → ∀ h', h_r ≠ .step h' .loanShr :=
      fun hlk => Hole.ne_step_loanShr_of_lookup_resolvePlace hS_r.wf_Ω hres_r hlk
    have hatom₂ : v₂.IsAtomic := by
      rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Val.isAtomic_borrowShr ℓ₀
      · exact Val.isAtomic_borrowRes ℓ₀
    have hlook_v₂ : Ω_r.lookup h₀ = some v₂ := State.lookup_of_update hupd
    rcases Hole.prefix_or_disjoint_of_lookup_isAtomic hlook_r hlook_v₂ hatom₂ with
      ⟨vh, rfl⟩ | hdisj
    · cases hlook_l : S_l.Ω.lookup h_r with
      | none => rw [State.lookup_append_none hlook_l vh] at hlook; cases hlook
      | some v_l =>
        have hlook_vh : v_l.lookup vh = some v₁ := by
          rw [← State.lookup_append hlook_l vh]; exact hlook
        obtain ⟨v_r', hv_upd, hΩ_upd⟩ := State.update_append_inv hlook_l vh hupd
        have hlook_r' : Ω_r.lookup h_r = some v_r' := State.lookup_of_update hΩ_upd
        rw [hlook_r'] at hlook_r; injection hlook_r with hveq; subst hveq
        have href₀ : Val.RefinesAtHole v₁ v₂ := by
          rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨rfl, id, id, id, by nofun, by nofun, id,
              by simpa [Val.ty, Ty.eraseRegions, eqUpToRegions_iff_eraseRegions_eq] using hty⟩
        have href_v := Val.RefinesAtHole.of_update hlook_vh hv_upd href₀
        have himm_l : v_l.canTakeImmBor = Bool.true := href_v.2.2.2.1 himm_r
        have hnot_v₂ : ∀ ℓ' w, v₂ ≠ .loanShr ℓ' w := by
          rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rintro _ _ ⟨⟩
        have hnot_v₁ : ∀ ℓ' w, v₁ ≠ .loanShr ℓ' w := by
          rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rintro _ _ ⟨⟩
        rcases hloan_r with ⟨w_r, rfl, rfl⟩ | ⟨hnot_r, hfresh_r, rfl⟩
        · obtain ⟨w_l, rfl⟩ := Val.loanShr_of_update_eq_loanShr' hv_upd rfl hnot_v₂
          have hupd_self_r := State.update_self_of_lookup_uniqueAbsIn huniq_hr_r hlook_r'
          dsimp only [S_r, EnvState.stepTo] at hupd_self_r
          rw [hupd_self_r] at hupd_r; injection hupd_r with hEq; subst hEq
          have hupd_self_l := State.update_self_of_lookup_uniqueAbsIn huniq_hr_l hlook_l
          have hval : ValStateRelEnv (.borrowShr ℓ_r w_l.ty) S_l (.borrowShr ℓ_r w_l.ty) S_r := by
            intro x hv_a? hv_b? hx_l hx_r hev_l hev_r
            change S_l.Ω (.var x) = none at hx_l; change Ω_r (.var x) = none at hx_r
            change EvalVal S_l.Ω S_l.ρ (mkBor true ℓ_r w_l.ty) hv_a? at hev_l
            change EvalVal Ω_r S_r.ρ (mkBor true ℓ_r w_l.ty) hv_b? at hev_r
            have hne := State.root_ne_id_of_lookup_of_eq_none hlook hx_l
            refine StateRelEnv.close_mkBor_uniq true hS_l hS_r hlook_l hlook_r' huniq_hr_l huniq_hr_r
              (.refl _) href_v.eqUpToRegions hx_l hx_r hev_l hev_r ?_
              (AgreeExceptVar.refl x hv_a? S_l.ρ)
            exact StateRelEnv.borrowCongr
              (S_l := { Ω := S_l.Ω.set (.var x) (.borrowShr ℓ_r w_l.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
              hv
              (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne, hlook])
              (by rw [State.update_set_ne_root _ _ _ hne, hupd]; rfl)
              hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq)
          exact ⟨h_r, .loanShr ℓ_r w_l, .loanShr ℓ_r w_l, ℓ_r, S_l.Ω, hres_l, hlook_l, himm_l,
            Or.inl ⟨w_l, rfl, rfl⟩, hupd_self_l,
            ValStateRelEnv.mkBor_congr true hval hS_r hlook_r' huniq_hr_r
              href_v.eqUpToRegions (.refl _) href_v.eqUpToRegions⟩
        · have hnot_l := Val.not_loanShr_of_update_non_here hlook_vh hv_upd hnot_v₁ hnot_r
          obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
            finish_sharedLoan_fresh_uniq_env (S_r := S_r) true (τ_bor := v_l.ty) hS_l hS_r
              huniq_hr_l (hne_step_l hlook_l) huniq_hr_r (hne_step_r hlook_r')
              hlook_l hnot_l himm_l hlook_r' hnot_r himm_r (.refl _) href_v.eqUpToRegions hfresh_r hupd_r 0
              (fun ℓ hfl_l hfl_r _ Ω'_l Ω'_r_ℓ hupd_ℓ_l hupd_ℓ_r x hv_a? hv_b? hx'_l hx'_r hev_a hev_b => by
                change Ω'_l (.var x) = none at hx'_l; change Ω'_r_ℓ (.var x) = none at hx'_r
                change EvalVal Ω'_l S_l.ρ (mkBor true ℓ v_l.ty) hv_a? at hev_a
                change EvalVal Ω'_r_ℓ S_r.ρ (mkBor true ℓ v_l.ty) hv_b? at hev_b
                obtain ⟨v_r'', Ω_r_w, hv_upd', _, hlook_w, hupd_rw, hupd_w_step⟩ :=
                  State.wrapLoanShr_prefix_lookup_update ℓ hlook_l hupd_ℓ_l hupd
                dsimp only [S_r, EnvState.stepTo] at hupd_ℓ_r
                rw [hv_upd] at hv_upd'; injection hv_upd' with hEq_v; subst hEq_v
                rw [hupd_ℓ_r] at hupd_rw; injection hupd_rw with hEq_Ω; subst hEq_Ω
                rw [hlook] at hlook_w
                have hne_w := State.root_ne_id_of_lookup_of_eq_none hlook_w hx'_l
                have huniq_w : ((h_r.step .loanShr).append vh).UniqueAbsIn Ω'_l :=
                  (huniq.of_update hupd_ℓ_l).of_absId?_eq (by simp only [Hole.absId?_append']; rfl)
                refine StateRelEnv.close_mkBor_uniq true
                  (hS_l.wrap_loanShr_uniq hlook_l hnot_l hfl_l hupd_ℓ_l huniq_hr_l (hne_step_l hlook_l) himm_l)
                  (hS_r.wrap_loanShr_uniq hlook_r' hnot_r hfl_r hupd_ℓ_r huniq_hr_r (hne_step_r hlook_r') himm_r)
                  (State.lookup_of_update hupd_ℓ_l) (State.lookup_of_update hupd_ℓ_r)
                  (huniq_hr_l.of_update hupd_ℓ_l) (huniq_hr_r.of_update hupd_ℓ_r)
                  (.refl _) href_v.eqUpToRegions hx'_l hx'_r hev_a hev_b ?_
                  (AgreeExceptVar.refl x hv_a? S_l.ρ)
                exact StateRelEnv.borrowCongr
                  (S_l := { Ω := Ω'_l.set (.var x) (.borrowShr ℓ v_l.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
                  hv
                  (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne_w, hlook_w])
                  (by rw [State.update_set_ne_root _ _ _ hne_w, hupd_w_step]; rfl)
                  hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr huniq_w))
          exact ⟨h_r, v_l, v'_l, ℓ_l, Ω'_l, hres_l, hlook_l, himm_l, hloan_l, hupd_l,
            ValStateRelEnv.mkBor_congr true hval
              (hS_r.wrap_loanShr_uniq hlook_r' hnot_r hfresh_r hupd_r huniq_hr_r (hne_step_r hlook_r') himm_r)
              (State.lookup_of_update hupd_r) (huniq_hr_r.of_update hupd_r)
              href_v.eqUpToRegions (.refl _) href_v.eqUpToRegions⟩
    · have hlook_eq : Ω_r.lookup h_r = S_l.Ω.lookup h_r := State.lookup_of_update_disjoint hdisj hupd
      have hlook_l : S_l.Ω.lookup h_r = some v_r := hlook_eq.symm.trans hlook_r
      refine finish_sharedBorrow_same_hole (S_r := S_r) hS_l hS_r hres_l hlook_l hlook_r hlook_eq himm_r hloan_r hupd_r 0 ?_
      intro ℓ w Ω_a Ω_b x hv_a? hupd_a hupd_b _ _ _ _ hx_a _ _ _
      dsimp only [S_r, EnvState.stepTo] at hupd_b ⊢
      have hlook_a_h₀ : Ω_a.lookup h₀ = some v₁ := by
        rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
      obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
      rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
      have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
      exact ⟨_, StateRelEnv.borrowCongr
        (S_l := { Ω := Ω_a.set (.var x) (.borrowShr ℓ v_r.ty), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
        hv
        (by dsimp only [EnvState.lookup]; rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
        (by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
        hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a)),
        AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?⟩

theorem val_congr_of_lookup_update_priv {α : Type} {f : Val → α}
    (hcong : ∀ {a a'}, f a' = f a →
      (∀ b, f (.pair a' b) = f (.pair a b) ∧ f (.pair b a') = f (.pair b a)) ∧
      (∀ τ, f (.left a' τ) = f (.left a τ) ∧ f (.right a' τ) = f (.right a τ)) ∧
      (∀ ℓ', f (.borrowMut ℓ' a') = f (.borrowMut ℓ' a) ∧ f (.loanShr ℓ' a') = f (.loanShr ℓ' a)))
    {u s w u' : Val} {vh : ValHole}
    (hlook : u.lookup vh = some s) (hupd : u.update vh w = some u') (hfw : f w = f s) :
    f u' = f u := by
  induction vh generalizing s w u' with
  | here =>
    simp only [Val.lookup, Val.update, Option.some.injEq] at hlook hupd
    subst hlook hupd; exact hfw
  | step vh δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> simp only [Val.update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).1 v₁).1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).1 v₀).2
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.1 τ₁).1
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.1 τ₀).2
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.2 ℓ').1
    · split at hlook <;> try contradiction
      rename_i ℓ' v₀ hmatch; cases hlook; rw [hmatch] at hupd
      exact ih hmatch hupd ((hcong hfw).2.2 ℓ').2

theorem RegionAbs.map_set_vals_eq_self_priv {As : List RegionAbs} {absId : AbsId} {vals' : List Val}
    (hnotMem : absId ∉ As.map RegionAbs.absId) :
    As.map (fun C => if C.absId == absId then { C with vals := vals' } else C) = As := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnotMem ⊢
    have hne : (A.absId == absId) = Bool.false := beq_false_of_ne (Ne.symm hnotMem.1)
    rw [hne, ih hnotMem.2]
    rfl

theorem RegionAbs.map_absId_set_vals_priv (As : List RegionAbs) (absId : AbsId) (vals' : List Val) :
    (As.map (fun C => if C.absId == absId then { C with vals := vals' } else C)).map RegionAbs.absId =
      As.map RegionAbs.absId := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons, ih]
    split <;> rfl

theorem RegionAbs.flatMap_vals_getElem?_set_priv {As : List RegionAbs}
    (hnodup : (As.map RegionAbs.absId).Nodup)
    {idx : Nat} {u : Val} (hget : (As.flatMap RegionAbs.vals)[idx]? = some u) :
    ∃ B ∈ As, ∃ j, B.vals[j]? = some u ∧
      ∀ u', (As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set j u' } else C)).flatMap RegionAbs.vals =
        (As.flatMap RegionAbs.vals).set idx u' := by
  induction As generalizing idx with
  | nil => simp at hget
  | cons A As ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.flatMap_cons] at hget ⊢
    by_cases hlt : idx < A.vals.length
    · refine ⟨A, List.mem_cons_self .., idx, ?_, fun u' => ?_⟩
      · rwa [List.getElem?_append_left hlt] at hget
      · simp only [List.map_cons, beq_self_eq_true, ↓reduceIte,
          RegionAbs.map_set_vals_eq_self_priv hnodup.1, List.flatMap_cons]
        exact (List.set_append_left idx u' (s := A.vals) (t := As.flatMap RegionAbs.vals) hlt).symm
    · have hle : A.vals.length ≤ idx := by omega
      rw [List.getElem?_append_right hle] at hget
      obtain ⟨B, hB_mem, j, hBj, hset_tl⟩ := ih hnodup.2 hget
      have hne_AB : (A.absId == B.absId) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup.1 (hEq ▸ List.mem_map_of_mem hB_mem))
      refine ⟨B, List.mem_cons_of_mem _ hB_mem, j, hBj, fun u' => ?_⟩
      simp only [List.map_cons, hne_AB, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, hset_tl u']
      exact (List.set_append_right idx u' (s := A.vals) (t := As.flatMap RegionAbs.vals) hle).symm

end LeanDev.LLBCSharp
