/-
  Lifted `shrResBorrow_aux` / `shrResBorrow_preserves_holds` / `reservedBorrow_preserves_holds`:
  the `StateRelEnv`-induction engine for shared / reserved borrows at `.mut`-resolved places.
-/
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv.ToSymbolic
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv.BorrowCongr
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv.FreshSharedLoan
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv.ReborrowMutBorrow
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv.SubstLoan
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv.ReborrowSharedBorrow
import LeanDev.LLBCSharp.LLBCPlus.ReservedBorrowEnv.ReborrowSharedLoan

namespace LeanDev.LLBCSharp

/-- Core `StateRelEnv`-induction engine for `shrResBorrow_preserves_holds_env`. -/
theorem shrResBorrow_aux_env
    (isShr : Bool) {τ_bor : Ty}
    {S_l S_r : EnvState} (hrel : StateRelEnv S_l S_r)
    {x_p : Var} {h : Hole}
    (hroot : h.root = .id (.var x_p))
    (hnotAbs : h.insideAbs = Bool.false)
    (hnotShr : h.insideSharedValue = Bool.false)
    (hS_l : S_l.WF)
    {v_l v_r v'_r : Val} {ℓ_r : Loan} {Ω'_r : State}
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (hlook_r : S_r.Ω.lookup h = some v_r)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hty_bor : EqUpToRegions τ_bor v_l.ty)
    (hloan_r : SharedLoanStep S_r.Ω v_r v'_r ℓ_r)
    (hupd_r : S_r.Ω.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h v'_l = some Ω'_l ∧
      ValStateRelEnv (mkBor isShr ℓ_l τ_bor) (S_l.stepTo Ω'_l S_l.ρ)
                     (mkBor isShr ℓ_r τ_bor) (S_r.stepTo Ω'_r S_r.ρ) := by
  have hne_uv : ∀ (u₀ : Unnamed) (x : Var), Ident.unnamed u₀ ≠ Ident.var x := fun _ _ e => by cases e
  induction hrel generalizing v_l v_r v'_r ℓ_r Ω'_r with
  | refl S =>
    rw [hlook_l] at hlook_r; injection hlook_r with hveq; subst hveq
    exact ⟨v'_r, ℓ_r, Ω'_r, hloan_r, hupd_r, ValStateRelEnv.refl _ _⟩
  | @envEquiv Ω ρ₀ ρ₁ hsym habs hlive htmp =>
    change Ω.lookup h = some v_l at hlook_l
    change Ω.lookup h = some v_r at hlook_r
    change SharedLoanStep Ω v_r v'_r ℓ_r at hloan_r
    change Ω.update h v'_r = some Ω'_r at hupd_r
    rw [hlook_l] at hlook_r; injection hlook_r with hveq; subst hveq
    have hS_r : EnvState.WF { Ω := Ω, ρ := ρ₁ } :=
      (StateRelEnv.envEquiv hsym habs hlive htmp).preserves_wf hS_l
    obtain ⟨hwf₀, w, hlook_w, hw_ty⟩ := hloan_r.wf_and_lookup_env hS_l hnotAbs hnotShr hlook_l himm_l hupd_r
    obtain ⟨hwf₁, _, _, _⟩ := hloan_r.wf_and_lookup_env hS_r hnotAbs hnotShr hlook_l himm_l hupd_r
    refine ⟨v'_r, ℓ_r, Ω'_r, hloan_r, hupd_r, fun x hv_a? hv_b? hx_a hx_b hev_a hev_b => ?_⟩
    change Ω'_r (.var x) = none at hx_a hx_b
    change EvalVal Ω'_r ρ₀ (mkBor isShr ℓ_r τ_bor) hv_a? at hev_a
    change EvalVal Ω'_r ρ₁ (mkBor isShr ℓ_r τ_bor) hv_b? at hev_b
    have hty_w : EqUpToRegions τ_bor w.ty := hw_ty ▸ hty_bor
    have hwf₀' := hwf₀.set_fresh_mkBor isShr hx_a (hwf₀.findSharedLoanVal?_of_lookup_loanShr hlook_w hnotAbs) hty_w hev_a
    have hwf₁' := hwf₁.set_fresh_mkBor isShr hx_b (hwf₁.findSharedLoanVal?_of_lookup_loanShr hlook_w hnotAbs) hty_w hev_b
    refine StateRelEnv.of_wf_sym_abs rfl hwf₀' hwf₁' (fun σ hnot => ?_) (fun B hB f₀ f₁ hf₀ hf₁ => ?_)
    · dsimp only [EnvState.stepTo] at hnot ⊢
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm,
        HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
      have hnot' : ¬ Ω.FreshSym σ := by
        intro hf; apply hnot
        intro hc
        rcases EnvState.containsSym_set hc with hc | hΩ'
        · rw [mkBor_containsSym] at hc; cases hc
        · rcases hloan_r with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l] at hupd_r
            injection hupd_r with hEq; subst hEq; exact hf hΩ'
          · rcases EnvState.containsSym_of_update hupd_r hΩ' with hw | hΩ''
            · exact hf (EnvState.containsSym_of_lookup hlook_l (by simpa [Val.containsSym] using hw))
            · exact hf hΩ''
      obtain ⟨hv, h₀, h₁⟩ := hsym σ hnot'
      rw [h₀, h₁]
    · dsimp only [EnvState.stepTo] at hB hf₀ hf₁ ⊢
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x B.absId).symm] at hf₀ hf₁
      have hB' : B ∈ Ω.abs := by
        rw [State.set_abs] at hB
        rcases hloan_r with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook_l] at hupd_r
          injection hupd_r with hEq; subst hEq; exact hB
        · rwa [State.update_abs_eq_of_not_insideAbs hnotAbs hupd_r] at hB
      obtain ⟨x₀, b₀, x₁, b₁, g₀, g₁, hcl⟩ := habs B hB'
      rw [g₀] at hf₀; rw [g₁] at hf₁
      injection hf₀ with e₀; injection hf₁ with e₁; subst e₀; subst e₁
      exact hcl
  | @trans S_a S_mid S_b h₁ h₂ ih₁ ih₂ =>
    obtain ⟨v_mid, hlook_mid, href_mid⟩ := h₂.lookup_refinesAtHole hroot hnotShr hlook_r
    obtain ⟨v_l', hlook_l', href_l⟩ := h₁.lookup_refinesAtHole hroot hnotShr hlook_mid
    change S_a.Ω.lookup h = some v_l' at hlook_l'
    rw [hlook_l] at hlook_l'; injection hlook_l' with hveq; subst hveq
    have himm_mid : v_mid.canTakeImmBor = Bool.true := href_mid.2.2.2.1 himm_r
    have hwf_mid := h₁.preserves_wf hS_l
    have hty_mid : EqUpToRegions τ_bor v_mid.ty := hty_bor.trans href_l.eqUpToRegions
    obtain ⟨v'_mid, ℓ_mid, Ω'_mid, hloan_mid, hupd_mid, hval₂⟩ :=
      ih₂ hwf_mid hlook_mid hlook_r himm_mid himm_r hty_mid hloan_r hupd_r
    obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval₁⟩ :=
      ih₁ hS_l hlook_l hlook_mid himm_l himm_mid hty_bor hloan_mid hupd_mid
    exact ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval₁.trans hval₂
      (hloan_mid.exists_evalVal_mkBor_env hwf_mid hnotAbs hnotShr hlook_mid himm_mid hupd_mid isShr τ_bor)⟩
  | @toSymbolic S_l Ω_r h₀ u σ₀ τ hv hlook hplain hfreshSym hupd heval hsize hty huniq =>
    exact shrResBorrow_toSymbolic_env isShr hS_l hroot hnotAbs hnotShr hlook hplain hfreshSym hupd heval
      hsize hty huniq hlook_l hlook_r himm_l himm_r hty_bor hloan_r hupd_r
  | @freshSharedLoan S_l Ω_r h₀ u ℓ₀ hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact shrResBorrow_freshSharedLoan_env isShr hS_l hroot hnotAbs hnotShr hlook hfreshLoan hupd
      hnotLoanShr huniq hnotStepShr hcan hlook_l hlook_r himm_l himm_r hty_bor hloan_r hupd_r
  | @reborrowMutBorrow S_l Ω₁ h₀ ℓ₀ ℓ₁ u τ u₀ hv? hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    exact shrResBorrow_reborrowMutBorrow_env isShr hS_l hroot hnotAbs hnotShr hlook hfreshLoan hupd
      hfreshAnon heval hsize huniq hty hlook_l hlook_r himm_l himm_r hty_bor hloan_r hupd_r
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ w v_keep v_fresh splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact shrResBorrow_reborrowSharedLoan_env isShr hS_l hroot hnotAbs hnotShr hlook hpart hfreshLoan
      hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits
      hnodupSplits hrewSplits hlook_l hlook_r himm_l himm_r hty_bor hloan_r hupd_r
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ w v_keep v_fresh splits absId regions hv?
      hlook hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq
      hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact shrResBorrow_reborrowSharedBorrow_env isShr hS_l hroot hnotAbs hnotShr hlook hpart hfreshLoan
      hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits
      hnodupSplits hrewSplits hlook_l hlook_r himm_l himm_r hty_bor hloan_r hupd_r
  | @substLoan S_l ℓ_new ℓ_old hfresh hvalid =>
    exact shrResBorrow_substLoan_env isShr hS_l hroot hnotAbs hnotShr hfresh hvalid
      hlook_l hlook_r himm_l himm_r hty_bor hloan_r hupd_r
  | @borrowCongr S_l Ω_r h₀ ℓ₀ τ₁ τ₂ v₁ v₂ hv hlook hupd hty huniq =>
    exact shrResBorrow_borrowCongr_env isShr hS_l hroot hnotAbs hnotShr hv hlook hupd hty huniq
      hlook_l hlook_r himm_l himm_r hty_bor hloan_r hupd_r
  | @clearAbs S_l A hA hempty huniq =>
    have hS_r := (StateRelEnv.clearAbs hA hempty huniq).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.findAbs? A.absId = some A at hA
    change S_l.Ω.UniqueAbsAt A.absId at huniq
    have hlook_eq : (S_l.Ω.removeAbs A.absId).lookup h = S_l.Ω.lookup h :=
      State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b _
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    rw [State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = S_l.Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    have hstep := StateRelEnv.clearAbs
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      hA_a hempty ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
    exact StateRelEnv.close_mkBor isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep ((AgreeExceptVar.refl x hv_a? S_l.ρ).erase_ne (progVar_ne_backVar x A.absId).symm)
  | @absPerm S_l A vals' hA hperm huniq =>
    have hS_r := (StateRelEnv.absPerm hA hperm huniq).preserves_wf hS_l
    dsimp only [EnvState.permAbsVals, EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.findAbs? A.absId = some A at hA
    change S_l.Ω.UniqueAbsAt A.absId at huniq
    have hlook_eq : (S_l.Ω.updateAbsVals A.absId vals').lookup h = S_l.Ω.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b _
    dsimp only [EnvState.permAbsVals, EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = S_l.Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    have hstep := StateRelEnv.absPerm
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      hA_a hperm ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
    exact StateRelEnv.close_mkBor isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep (applyAbsPermHLLC_agreeExceptVar A vals' (AgreeExceptVar.refl x hv_a? S_l.ρ))
  | @absClearValue S_l A u pre suf hA hplain hvals huniq =>
    have hS_r := (StateRelEnv.absClearValue hA hplain hvals huniq).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.findAbs? A.absId = some A at hA
    change S_l.Ω.UniqueAbsAt A.absId at huniq
    have hlook_eq : (S_l.Ω.updateAbsVals A.absId (pre ++ suf)).lookup h = S_l.Ω.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b _
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = S_l.Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    have hstep := StateRelEnv.absClearValue
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      hA_a hplain hvals ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
    exact StateRelEnv.close_mkBor_same_ρ isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep
  | @absDeconstructPair S_l A v₀ v₁ pre suf hA hvals hplain₀ hplain₁ huniq =>
    have hS_r := (StateRelEnv.absDeconstructPair hA hvals hplain₀ hplain₁ huniq).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.findAbs? A.absId = some A at hA
    change S_l.Ω.UniqueAbsAt A.absId at huniq
    have hlook_eq : (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)).lookup h = S_l.Ω.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b _
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = S_l.Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    have hstep := StateRelEnv.absDeconstructPair
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      hA_a hvals hplain₀ hplain₁ ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
    exact StateRelEnv.close_mkBor_same_ρ isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep
  | @absDeconstructSum S_l A u v₀ τ pre suf hA hw hvals hplain huniq =>
    have hS_r := (StateRelEnv.absDeconstructSum hA hw hvals hplain huniq).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.findAbs? A.absId = some A at hA
    change S_l.Ω.UniqueAbsAt A.absId at huniq
    have hlook_eq : (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀] ++ suf)).lookup h = S_l.Ω.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b _
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = S_l.Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    have hstep := StateRelEnv.absDeconstructSum
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      hA_a hw hvals hplain ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
    exact StateRelEnv.close_mkBor_same_ρ isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep
  | @absEndDupSharedBorrow S_l A ℓ₀ τ₁ τ₂ pre suf hA hvals hloan_ex huniq =>
    have hS_r := (StateRelEnv.absEndDupSharedBorrow hA hvals hloan_ex huniq).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.findAbs? A.absId = some A at hA
    change S_l.Ω.UniqueAbsAt A.absId at huniq
    have hlook_eq : (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ₀ τ₁] ++ suf)).lookup h = S_l.Ω.lookup h :=
      State.lookup_updateAbsVals_not_insideAbs_priv _ _ _ hnotAbs
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b hcases
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    rw [State.update_updateAbsVals_not_insideAbs_priv _ _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = S_l.Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA_a : Ω_a.findAbs? A.absId = some A := by simp [State.findAbs?, habs_a] at hA ⊢; exact hA
    obtain ⟨h_l0, u₀, hlook_l0⟩ := hloan_ex
    change S_l.Ω.lookup h_l0 = some (.loanShr ℓ₀ u₀) at hlook_l0
    have hloan_a : ∃ h_l' u₀', Ω_a.lookup h_l' = some (.loanShr ℓ₀ u₀') := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
      · exact ⟨h_l0, u₀, hlook_l0⟩
      · subst hw_eq
        exact State.exists_lookup_loanShr_of_update_loanShr' hlook_l0 hlook_l hupd_a
    obtain ⟨h_l', u₀', hlook_a₀⟩ := hloan_a
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a₀ hx_a
    have hstep := StateRelEnv.absEndDupSharedBorrow
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      hA_a hvals ⟨h_l', u₀', by
        change (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)).lookup h_l' = some (.loanShr ℓ₀ u₀')
        rw [State.lookup_set_ne_root _ _ hne, hlook_a₀]⟩
      ((State.uniqueAbsAt_set _ _ _ _).mpr (huniq.of_update hupd_a))
    exact StateRelEnv.close_mkBor_same_ρ isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep
  | @botCongr S_l Ω_r h₀ τ₁ τ₂ hlook hupd hty huniq =>
    have hS_r := (StateRelEnv.botCongr hlook hupd hty huniq).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h₀ = some (.bot τ₁) at hlook
    change h₀.UniqueAbsIn S_l.Ω at huniq
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_canTakeImmBor_bad_atomic (State.lookup_of_update hupd)
        Val.isAtomic_bot rfl hlook_r himm_r
    have hlook_eq : Ω_r.lookup h = S_l.Ω.lookup h := State.lookup_of_update_disjoint hdisj hupd
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b _
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    have hlook_a_h₀ : Ω_a.lookup h₀ = some (.bot τ₁) := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    have hstep := StateRelEnv.botCongr
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      (by change (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)).lookup h₀ = some (.bot τ₁)
          rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      (by change (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)).update h₀ (.bot τ₂) = some (Ω_b.set (.var x) (mkBor isShr ℓ τ_bor))
          rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      hty ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))
    exact StateRelEnv.close_mkBor_same_ρ isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep
  | @absEndSharedLoan S_l Ω_r h₀ ℓ₀ u hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hS_r := (StateRelEnv.absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h₀ = some (.loanShr ℓ₀ u) at hlook
    change h₀.UniqueAbsIn S_l.Ω at huniq
    have hdisj : h₀.Disjoint h := by
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hin := Hole.insideAbs_append_eq h₀ vh
        rw [hinAbs, hnotAbs] at hin; cases hin
      · obtain ⟨vh, rfl⟩ := Hole.isPrefixOf_iff_append.mp hp
        have hout := Hole.insideAbs_append_eq h vh
        rw [hnotAbs, hinAbs] at hout; cases hout
    have hlook_eq : Ω_r.lookup h = S_l.Ω.lookup h := State.lookup_of_update_disjoint hdisj hupd
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r (ℓ₀ + 1) ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b hcases
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    have hlook_a_h₀ : Ω_a.lookup h₀ = some (.loanShr ℓ₀ u) := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd_b] at h₂; injection h₂ with hEq; subst hEq
    have hfl_b : Ω_b.FreshLoan ℓ₀ := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨hw_eq, hle, _, _⟩
      · exact hfreshLoan
      · subst hw_eq
        have hlook_rw : Ω_r.lookup h = some w := hlook_eq.trans hlook_l
        exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_rw (Nat.ne_of_lt hle) hupd_b
    have hne_0ℓ : ℓ₀ ≠ ℓ := fun e => by
      subst e
      have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_b hlook_b
      simp [Val.containsLoan] at hc
    have hnoBor_a : ¬ Ω_a.containsBorrowShrRes ℓ₀ := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
      · exact hnoBor
      · subst hw_eq
        exact State.not_containsBorrowShrRes_of_update_loanShr hnoBor hlook_l hupd_a
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    have hstep := StateRelEnv.absEndSharedLoan
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? }) hinAbs
      (by change (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)).lookup h₀ = some (.loanShr ℓ₀ u)
          rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀])
      (State.not_containsBorrowShrRes_set_of_false hnoBor_a (.var x) (by simp [hne_0ℓ]))
      (by change (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)).update h₀ u = some (Ω_b.set (.var x) (mkBor isShr ℓ τ_bor))
          rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl)
      (State.FreshLoan.set_of_false hfl_b (.var x) (by simp [hne_0ℓ]))
      ((Hole.uniqueAbsIn_set _ _ _ _).mpr (huniq.of_update hupd_a))
    exact StateRelEnv.close_mkBor_same_ρ isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep
  | @anonValue S_l u₀ u hv? hfreshAnon hclear heval =>
    have hS_r := (StateRelEnv.anonValue hfreshAnon hclear heval).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω (.unnamed u₀) = none at hfreshAnon
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook_eq : (S_l.Ω.set (.unnamed u₀) u).lookup h = S_l.Ω.lookup h :=
      State.lookup_set_ne_root _ _ hne_hu
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b _
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have hfreshAnon_a : Ω_a (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd_a hne_hu, hfreshAnon]
    have hstep := StateRelEnv.anonValue
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      (by change (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)) (.unnamed u₀) = none
          rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_a])
      hclear (EvalValDefault.of_isAnonClearable hclear heval)
    dsimp only [EnvState.stepTo] at hstep
    rw [State.set_set_comm Ω_a _ _ (Ne.symm (hne_uv u₀ x))] at hstep
    exact StateRelEnv.close_mkBor isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep ((AgreeExceptVar.refl x hv_a? S_l.ρ).setOpt_ne (progVar_ne_anonVar x u₀).symm hv?)
  | @freshSharedBorrow S_l h₀ ℓ₀ u u₀ τ₀ hv? hlook hfreshAnon heval hty =>
    have hS_r := (StateRelEnv.freshSharedBorrow hlook hfreshAnon heval hty).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h₀ = some (.loanShr ℓ₀ u) at hlook
    change S_l.Ω (.unnamed u₀) = none at hfreshAnon
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook_eq : (S_l.Ω.set (.unnamed u₀) (.borrowShr ℓ₀ τ₀)).lookup h = S_l.Ω.lookup h :=
      State.lookup_set_ne_root _ _ hne_hu
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b hcases
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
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
    have hwf_ax := hwf_a.set_fresh_mkBor isShr hx_a (hwf_a.findSharedLoanVal?_of_lookup_loanShr hlook_a hnotAbs) hty_w hev_a
    have hlook_ax : (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)).lookup h₀' = some (.loanShr ℓ₀ u') := by
      rw [State.lookup_set_ne_root _ _ hne, hlook_a₀]
    obtain ⟨hv?', heval'⟩ := EvalHoleOrVal.exists_of_wf hwf_ax h₀' fun _ hc =>
      containsBorrowShrRes_of_lookup hlook_ax (by simpa [Val.containsBorrowShrRes] using hc)
    have hstep := StateRelEnv.freshSharedBorrow
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      hlook_ax
      (by change (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)) (.unnamed u₀) = none
          rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_a])
      heval' (hu'_ty.trans hty)
    dsimp only [EnvState.stepTo] at hstep
    rw [State.set_set_comm Ω_a _ _ (Ne.symm (hne_uv u₀ x))] at hstep
    exact StateRelEnv.close_mkBor_symBack isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep ((AgreeSymBack.setOpt_progVar S_l.ρ x hv_a?).setOpt_anonVar u₀ hv? hv?')
  | @moveValue S_l Ω₁ h₀ u u₀ τ hv? ρ' hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon heval href hsize hnotBot hty =>
    have hS_r := (StateRelEnv.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfreshAnon heval href hsize hnotBot hty).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h₀ = some u at hlook
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook₁ : Ω₁.lookup h = some v_r := by
      rwa [State.lookup_set_ne_root _ _ hne_hu] at hlook_r
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_canTakeImmBor_bad_atomic (State.lookup_of_update hupd)
        Val.isAtomic_bot rfl hlook₁ himm_r
    have hlook_eq : (Ω₁.set (.unnamed u₀) u).lookup h = S_l.Ω.lookup h := by
      rw [State.lookup_set_ne_root _ _ hne_hu, State.lookup_of_update_disjoint hdisj hupd]
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b _
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ w)
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_b] at hupd_b
    injection hupd_b with hEq_b; subst hEq_b
    have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd₁_b] at h₂; injection h₂ with hEq; subst hEq
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    have hfreshAnon_b : Ω₁_b (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd₁_b hne_hu, hfreshAnon]
    have hwf_ax := hwf_a.set_fresh_mkBor isShr hx_a (hwf_a.findSharedLoanVal?_of_lookup_loanShr hlook_a hnotAbs) hty_w hev_a
    have hm : MoveValueRel h₀ u₀ τ (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor))
        ((Ω₁_b.set (.var x) (mkBor isShr ℓ τ_bor)).set (.unnamed u₀) u) :=
      ⟨hnotInBor, hnotInAbs, u, Ω₁_b.set (.var x) (mkBor isShr ℓ τ_bor),
        by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀], hnoOuter,
        by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl,
        by rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_b],
        hsize, eqUpToRegions_stateValTy_iff.mp hty, rfl⟩
    obtain ⟨ρ_r, hstep, hsym, hback⟩ := MoveValueRel.exists_stateRelMEnv hwf_ax hm
    have hstep' := hstep.to_stateRelEnv
    dsimp only [EnvState.stepTo] at hstep' hsym hback
    rw [State.set_set_comm Ω₁_b _ _ (Ne.symm (hne_uv u₀ x))] at hstep'
    refine StateRelEnv.close_mkBor_symBack isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep' ⟨fun σ => ?_, fun a => ?_⟩
    · rw [hsym σ, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm, href.lookup?_symVar σ,
        HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u₀ σ).symm]
    · rw [hback a, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm, href.lookup?_backVar a,
        HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u₀ a).symm]
  | @freshMutLoan S_l Ω₁ h₀ u ℓ₀ τ u₀ hv? ρ' hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    have hS_r := (StateRelEnv.freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.lookup h₀ = some u at hlook
    change S_l.Ω.FreshLoan ℓ₀ at hfreshLoan
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook₁ : Ω₁.lookup h = some v_r := by
      rwa [State.lookup_set_ne_root _ _ hne_hu] at hlook_r
    have hdisj : h₀.Disjoint h :=
      Hole.disjoint_of_canTakeImmBor_bad_atomic (State.lookup_of_update hupd)
        (Val.isAtomic_loanMut ℓ₀) rfl hlook₁ himm_r
    have hlook_eq : (Ω₁.set (.unnamed u₀) (.borrowMut ℓ₀ u)).lookup h = S_l.Ω.lookup h := by
      rw [State.lookup_set_ne_root _ _ hne_hu, State.lookup_of_update_disjoint hdisj hupd]
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r (ℓ₀ + 1) ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b hcases
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    obtain ⟨Ω₁_b, hupd₁_b, _⟩ := State.update_lookup_self hlook₁ (.loanShr ℓ w)
    rw [State.update_set_ne_root _ _ _ hne_hu, hupd₁_b] at hupd_b
    injection hupd_b with hEq_b; subst hEq_b
    have hlook_a_h₀ : Ω_a.lookup h₀ = some u := by
      rw [State.lookup_of_update_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a, hlook]
    obtain ⟨Ω_ab, h₁, h₂⟩ := State.update_comm_of_disjoint (Hole.disjoint_symm.mp hdisj) hupd_a hupd
    rw [hupd₁_b] at h₂; injection h₂ with hEq; subst hEq
    have hfl_a : Ω_a.FreshLoan ℓ₀ := by
      rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, hle, _, _⟩
      · exact hfreshLoan
      · subst hw_eq
        exact State.freshLoan_of_update_loanShr_ne hfreshLoan hlook_l (Nat.ne_of_lt hle) hupd_a
    have hne_0ℓ : ℓ₀ ≠ ℓ := fun e => by
      subst e
      have hc := Val.not_containsLoan_of_lookup_freshLoan hfl_a hlook_a
      simp [Val.containsLoan] at hc
    have hne := State.root_ne_id_of_lookup_of_eq_none hlook_a_h₀ hx_a
    have hfreshAnon_b : Ω₁_b (.unnamed u₀) = none := by
      rw [State.update_apply_ne_root hupd₁_b hne_hu, hfreshAnon]
    have hwf_ax := hwf_a.set_fresh_mkBor isShr hx_a (hwf_a.findSharedLoanVal?_of_lookup_loanShr hlook_a hnotAbs) hty_w hev_a
    have hm : FreshMutLoanRel h₀ ℓ₀ τ u₀ (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor))
        ((Ω₁_b.set (.var x) (mkBor isShr ℓ τ_bor)).set (.unnamed u₀) (.borrowMut ℓ₀ u)) :=
      ⟨hnotInShr, hnotInAbs,
        State.FreshLoan.set_of_false hfl_a (.var x) (by simp [hne_0ℓ]),
        u, Ω₁_b.set (.var x) (mkBor isShr ℓ τ_bor),
        by rw [State.lookup_set_ne_root _ _ hne, hlook_a_h₀],
        by rw [State.update_set_ne_root _ _ _ hne, h₁]; rfl,
        by rw [State.set_ne _ _ (hne_uv u₀ x), hfreshAnon_b],
        hsize, eqUpToRegions_stateValTy_iff.mp hty, rfl⟩
    obtain ⟨ρ_r, hstep, hsym, hback⟩ := FreshMutLoanRel.exists_stateRelMEnv hwf_ax hm
    have hstep' := hstep.to_stateRelEnv
    dsimp only [EnvState.stepTo] at hstep' hsym hback
    rw [State.set_set_comm Ω₁_b _ _ (Ne.symm (hne_uv u₀ x))] at hstep'
    refine StateRelEnv.close_mkBor_symBack isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep' ⟨fun σ => ?_, fun a => ?_⟩
    · rw [hsym σ, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm, href.lookup?_symVar σ,
        initFreshMutLoanRootEnv_lookup?_symVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u₀ σ).symm]
    · rw [hback a, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x a).symm, href.lookup?_backVar a,
        initFreshMutLoanRootEnv_lookup?_backVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u₀ a).symm]
  | @toAbs S_l u₀ u As e_src ρ_out hu hsrc hto hnodup hfresh =>
    have hS_r := (StateRelEnv.toAbs hu hsrc hto hnodup hfresh).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω (.unnamed u₀) = some u at hu
    have hne_hu : h.root ≠ .id (.unnamed u₀) := by rw [hroot]; intro e; cases e
    have hlook_eq : ((S_l.Ω.erase (.unnamed u₀)).pushAbsList As).lookup h = S_l.Ω.lookup h := by
      rw [State.lookup_pushAbsList_of_not_insideAbs_env _ _ hnotAbs, State.lookup_erase_ne_root_priv _ hne_hu]
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b _
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    rw [State.update_pushAbsList_of_not_insideAbs_env _ _ _ hnotAbs,
        State.update_erase_ne_root_priv _ _ hne_hu, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have hcomm : ((Ω_a.erase (.unnamed u₀)).pushAbsList As).set (.var x) (mkBor isShr ℓ τ_bor) =
        (((Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)).erase (.unnamed u₀)).pushAbsList As) := by
      apply State.ext
      · intro id'
        simp only [State.set_apply, State.pushAbsList_apply, State.erase_apply]
        by_cases h₁ : id' == .var x <;> by_cases h₂ : id' == .unnamed u₀
        · have e₁ := eq_of_beq h₁; subst e₁; simp at h₂
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
      · rfl
    have hu_a : Ω_a (.unnamed u₀) = some u := by
      rw [State.update_apply_ne_root hupd_a hne_hu, hu]
    have hsrc' : ToAbsSourceExpr (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)) (S_l.ρ.setOpt (progVar x) hv_a?) u₀ u e_src := by
      cases hsrc with
      | bound hb => exact .bound ((HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_anonVar x u₀).symm hv_a?).trans hb)
      | unbound hbot hn => exact .unbound hbot ((HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_anonVar x u₀).symm hv_a?).trans hn)
    have he_src : e_src.hasVar (progVar x) = Bool.false := by
      cases hsrc <;> rfl
    obtain ⟨ρ_out', hto', hag⟩ := ToAbsEnv.agreeExceptVar he_src
      ((AgreeExceptVar.refl x hv_a? S_l.ρ).erase_ne (progVar_ne_anonVar x u₀).symm) hto
    have hstep := StateRelEnv.toAbs
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      (by change (Ω_a.set (.var x) (mkBor isShr ℓ τ_bor)) (.unnamed u₀) = some u
          rw [State.set_ne _ _ (hne_uv u₀ x), hu_a])
      hsrc' hto' hnodup
      (fun A hA => ((hfresh A hA).of_update_priv hupd_a).set (.var x) (mkBor isShr ℓ τ_bor))
    dsimp only [EnvState.stepTo] at hstep
    rw [← hcomm] at hstep
    exact StateRelEnv.close_mkBor isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
      hev_a hev_b hstep hag
  | @mergeAbs S_l A₀ A₁ A ρ_out hA₀ hA₁ hne_abs hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    have hS_r := (StateRelEnv.mergeAbs hA₀ hA₁ hne_abs hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut).preserves_wf hS_l
    dsimp only [EnvState.stepTo] at hlook_r hloan_r hupd_r
    change S_l.Ω.findAbs? A₀.absId = some A₀ at hA₀
    change S_l.Ω.findAbs? A₁.absId = some A₁ at hA₁
    change S_l.Ω.UniqueAbsAt A₀.absId at huniq₀
    change S_l.Ω.UniqueAbsAt A₁.absId at huniq₁
    have hlook_eq : (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A).lookup h = S_l.Ω.lookup h := by
      rw [State.lookup_pushAbs_of_not_insideAbs_env _ _ hnotAbs,
          State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs,
          State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs]
    refine finish_shrResBorrow_disjoint_env isShr hS_l hS_r hnotAbs hnotShr hlook_l hlook_r hlook_eq himm_r
      hty_bor hloan_r hupd_r 0 ?_
    intro ℓ w Ω_a Ω_b x hv_a? hv_b? hupd_a hupd_b hlook_a hlook_b hwf_a hwf_b hty_w hx_a hx_b hev_a hev_b hcases
    dsimp only [EnvState.stepTo] at hupd_b hwf_b hev_b ⊢
    rw [State.update_pushAbs_of_not_insideAbs_env _ _ _ hnotAbs,
        State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs,
        State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a] at hupd_b
    injection hupd_b with hEq; subst hEq
    have habs_a : Ω_a.abs = S_l.Ω.abs := State.update_abs_eq_of_not_insideAbs hnotAbs hupd_a
    have hA₀_a : Ω_a.findAbs? A₀.absId = some A₀ := by simp [State.findAbs?, habs_a] at hA₀ ⊢; exact hA₀
    have hA₁_a : Ω_a.findAbs? A₁.absId = some A₁ := by simp [State.findAbs?, habs_a] at hA₁ ⊢; exact hA₁
    have huniq₀_a : Ω_a.UniqueAbsAt A₀.absId := huniq₀.of_update hupd_a
    have huniq₁_a : Ω_a.UniqueAbsAt A₁.absId := huniq₁.of_update hupd_a
    have hfreshAbs_a : ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by
      simpa [State.FreshAbsId, State.containsAbsId, State.removeAbs, habs_a] using hfreshAbs
    obtain ⟨ρ_out', hmerge', hag⟩ := MergeAbsEnv.agreeExceptVar (AgreeExceptVar.refl x hv_a? S_l.ρ) hmerge
    have hstep := StateRelEnv.mergeAbs
      (S_l := { Ω := Ω_a.set (.var x) (mkBor isShr ℓ τ_bor), ρ := S_l.ρ.setOpt (progVar x) hv_a? })
      hA₀_a hA₁_a hne_abs hmerge'
      ((State.uniqueAbsAt_set _ _ _ _).mpr huniq₀_a)
      ((State.uniqueAbsAt_set _ _ _ _).mpr huniq₁_a)
      hfreshAbs_a ?_ ?_
    · exact StateRelEnv.close_mkBor isShr hwf_a hwf_b hlook_a hlook_b hnotAbs hnotAbs hty_w hty_w hx_a hx_b
        hev_a hev_b hstep hag
    · intro ℓ' h₁ h₂
      have hno_rem : ¬ ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ' := by
        rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, hfl_l, _⟩
        · exact hnoDupShr ℓ' h₁ h₂
        · subst hw_eq
          have hne_ℓ : ℓ' ≠ ℓ := fun e => by
            subst e
            exact hfl_l (State.containsLoan_of_containsBorrowShrRes_priv
              (Or.inr ⟨A₁, List.mem_of_find?_eq_some hA₁, h₁⟩))
          have hupd_rem : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).update h (.loanShr ℓ w) =
              some ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId) := by
            rw [State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs,
                State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a]; rfl
          have hlook_rem : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).lookup h = some w := by
            rw [State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs,
                State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs, hlook_l]
          exact State.not_containsLoanShr_of_update_loanShr_ne (hnoDupShr ℓ' h₁ h₂) hlook_rem hne_ℓ hupd_rem
      exact State.not_containsLoanShr_set_of_false hno_rem (.var x) (by cases isShr <;> rfl)
    · intro ℓ' h₁ h₂
      obtain ⟨hfl_rem, hA_no⟩ := hnoDupMut ℓ' h₁ h₂
      have hshr_a : Ω_a.containsLoanShr ℓ :=
        (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.AnyValTree.of_lookup hlook_a (by simp [Val.treeSum, fLoanShr]))
      have hlm_a : Ω_a.containsLoanMut ℓ' :=
        Or.inr ⟨A₀, List.mem_of_find?_eq_some hA₀_a, h₁⟩
      have hne_ℓ : ℓ' ≠ ℓ := fun e => (hwf_a.wf_Ω.noMixedLoans ℓ hshr_a).1 (e ▸ hlm_a)
      have hfl_rem_a : ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ' := by
        rcases hcases with ⟨rfl, _⟩ | ⟨hw_eq, _, _, _⟩
        · exact hfl_rem
        · subst hw_eq
          have hupd_rem : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).update h (.loanShr ℓ w) =
              some ((Ω_a.removeAbs A₀.absId).removeAbs A₁.absId) := by
            rw [State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs,
                State.update_removeAbs_of_not_insideAbs _ _ _ hnotAbs, hupd_a]; rfl
          have hlook_rem : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).lookup h = some w := by
            rw [State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs,
                State.lookup_removeAbs_of_not_insideAbs _ _ hnotAbs, hlook_l]
          exact State.freshLoan_of_update_loanShr_ne hfl_rem hlook_rem hne_ℓ hupd_rem
      exact ⟨State.FreshLoan.set_of_false hfl_rem_a (.var x) (by simp [hne_ℓ]), hA_no⟩

/-- Preserves `StateRelEnv` across shared / reserved borrow evaluation (`mkBor isShr`) at a
`.mut`-resolved place (lifted `shrResBorrow_preserves_holds`). -/
theorem shrResBorrow_preserves_holds_env
    (isShr : Bool)
    {S_l S_r : EnvState} {Ω'_r : State} {p : Place} {h : Hole}
    {v_l v_r v'_r : Val} {ℓ_r : Loan}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hres_l : ResolvePlace S_l.Ω .mut p h)
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (hlook_r : S_r.Ω.lookup h = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStep S_r.Ω v_r v'_r ℓ_r)
    (hupd_r : S_r.Ω.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStep S_l.Ω v_l v'_l ℓ_l ∧
      S_l.Ω.update h v'_l = some Ω'_l ∧
      ValStateRelEnv (mkBor isShr ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ)
                     (mkBor isShr ℓ_r v_r.ty) (S_r.stepTo Ω'_r S_r.ρ) := by
  obtain ⟨hroot, hnotAbs, hnotShr, _, _⟩ := ResolvePlace.root_and_flags_of_ne_imm hres_l (by decide)
  obtain ⟨v_l', hlook_l', href⟩ := hrel.lookup_refinesAtHole hroot hnotShr hlook_r
  change S_l.Ω.lookup h = some v_l' at hlook_l'
  rw [hlook_l] at hlook_l'; injection hlook_l' with hveq; subst hveq
  obtain ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, hval⟩ :=
    shrResBorrow_aux_env isShr (τ_bor := v_l.ty) hrel hroot hnotAbs hnotShr hS_l hlook_l hlook_r himm_l himm_r
      (.refl _) hloan_r hupd_r
  refine ⟨v'_l, ℓ_l, Ω'_l, hloan_l, hupd_l, ?_⟩
  -- adjust the right-hand borrow type `v_l.ty ↦ v_r.ty` (equal up to regions) via `borrowCongr`
  obtain ⟨hwf_r', w_r, hlook_w, _⟩ :=
    hloan_r.wf_and_lookup_env (hrel.preserves_wf hS_l) hnotAbs hnotShr hlook_r himm_r hupd_r
  have hty := href.eqUpToRegions
  refine hval.trans ?_ (hloan_r.exists_evalVal_mkBor_env (hrel.preserves_wf hS_l) hnotAbs hnotShr hlook_r himm_r hupd_r isShr v_l.ty)
  intro x hv₀? hv₁? hx₀ hx₁ hev₀ hev₁
  change Ω'_r (.var x) = none at hx₀ hx₁
  change EvalVal Ω'_r S_r.ρ (mkBor isShr ℓ_r v_l.ty) hv₀? at hev₀
  change EvalVal Ω'_r S_r.ρ (mkBor isShr ℓ_r v_r.ty) hv₁? at hev₁
  have hlook_x : (Ω'_r.set (.var x) (mkBor isShr ℓ_r v_l.ty)).lookup (.id (.var x)) =
      some (mkBor isShr ℓ_r v_l.ty) := by simp [State.lookup]
  have hupd_x : (Ω'_r.set (.var x) (mkBor isShr ℓ_r v_l.ty)).update (.id (.var x)) (mkBor isShr ℓ_r v_r.ty) =
      some (Ω'_r.set (.var x) (mkBor isShr ℓ_r v_r.ty)) := by simp [State.update, State.set_set_self]
  have hstep : StateRelEnv
      { Ω := Ω'_r.set (.var x) (mkBor isShr ℓ_r v_l.ty), ρ := S_r.ρ.setOpt (progVar x) hv₀? }
      { Ω := Ω'_r.set (.var x) (mkBor isShr ℓ_r v_r.ty), ρ := S_r.ρ.setOpt (progVar x) hv₀? } := by
    cases isShr
    · exact StateRelEnv.borrowCongr (Or.inr ⟨rfl, rfl⟩) hlook_x hupd_x hty trivial
    · exact StateRelEnv.borrowCongr (Or.inl ⟨rfl, rfl⟩) hlook_x hupd_x hty trivial
  have hfind := hwf_r'.findSharedLoanVal?_of_lookup_loanShr hlook_w hnotAbs
  have hty_w : w_r.ty = v_r.ty := by
    rcases hloan_r with ⟨w, rfl, rfl⟩ | ⟨_, _, rfl⟩
    · rw [State.update_self_of_lookup_not_insideAbs hnotAbs hlook_r] at hupd_r
      have hΩ := Option.some.inj hupd_r; subst hΩ
      rw [hlook_r] at hlook_w
      show w_r.ty = w.ty
      exact (congrArg Val.ty (Val.loanShr.inj (Option.some.inj hlook_w)).2).symm
    · rw [State.lookup_of_update hupd_r] at hlook_w
      exact (congrArg Val.ty (Val.loanShr.inj (Option.some.inj hlook_w)).2).symm
  exact hstep.close_except_var
    (hwf_r'.set_fresh_mkBor isShr hx₀ hfind (hty_w ▸ hty) hev₀)
    (hwf_r'.set_fresh_mkBor isShr hx₁ hfind (hty_w ▸ EqUpToRegions.refl _) hev₁)
    (AgreeExceptVar.refl x hv₀? S_r.ρ)

/-- Lifted `reservedBorrow_preserves_holds`: preservation of `StateRelEnv` across `E-ReservedBorrow`. -/
theorem reservedBorrow_preserves_holds_env
    {S_l S_r : EnvState} {Ω'_r : State} {p : Place} {h : Hole}
    {v_l v_r v'_r : Val} {ℓ_r : Loan}
    (hS_l : S_l.WF)
    (hrel : StateRelEnv S_l S_r)
    (hres_l : ResolvePlace S_l.Ω .mut p h)
    (hlook_l : S_l.Ω.lookup h = some v_l)
    (himm_l : v_l.canTakeImmBor = Bool.true)
    (hlook_r : S_r.Ω.lookup h = some v_r)
    (himm_r : v_r.canTakeImmBor = Bool.true)
    (hloan_r : SharedLoanStepEnv S_r v_r v'_r ℓ_r)
    (hupd_r : S_r.Ω.update h v'_r = some Ω'_r) :
    ∃ v'_l ℓ_l Ω'_l,
      SharedLoanStepEnv S_l v_l v'_l ℓ_l ∧
      S_l.Ω.update h v'_l = some Ω'_l ∧
      ValStateRelEnv (.borrowRes ℓ_l v_l.ty) (S_l.stepTo Ω'_l S_l.ρ)
                     (.borrowRes ℓ_r v_r.ty) (S_r.stepTo Ω'_r S_r.ρ) :=
  shrResBorrow_preserves_holds_env false hS_l hrel hres_l hlook_l himm_l hlook_r himm_r hloan_r hupd_r

end LeanDev.LLBCSharp
