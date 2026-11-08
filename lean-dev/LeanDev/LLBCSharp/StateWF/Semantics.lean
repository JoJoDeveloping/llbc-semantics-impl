/-
  Preservation and Inhabitation of `State.WF` and `EnvState.WF` for HLLC-Translating
  and Bundled `EnvState` Semantics.
-/
import LeanDev.LLBCSharp.StateWF.SemanticsBase
import LeanDev.LLBCSharp.StateWF.Refinement
import LeanDev.LLBCSharp.StateWF.SemanticsCoherent

namespace LeanDev.LLBCSharp

/-! ## Preservation and Inhabitation for HLLC-Translating and Bundled `EnvState` Semantics -/

theorem freshSym_of_isZeroOf_countSym {Ω : State} {σ : SymId}
    (hz : IsZeroOf (Val.countSym σ) Ω) : Ω.FreshSym σ := by
  rintro (⟨id, v, hg, hcon⟩ | ⟨A, hA, hcon⟩)
  · have hpos := (Val.containsSym_iff_countSym_pos (v := v) (σ := σ)).mp hcon
    have h0 := hz.1 id v hg
    omega
  · have hpos := (RegionAbs.containsSym_iff_countSym_pos (A := A) (σ := σ)).mp hcon
    have h0 : listSumCnt (Val.countSym σ) A.vals = 0 :=
      (list_sum_eq_zero_iff.mp hz.2) _ (List.mem_map.mpr ⟨A, hA, rfl⟩)
    change 1 ≤ listSumCnt (Val.countSym σ) A.vals at hpos
    omega

theorem EvalOp.freshSym_imp {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hΩ : Ω.AllUniqueAbs) {σ : SymId}
    (hf : Ω.FreshSym σ) : Ω'.FreshSym σ :=
  freshSym_of_isZeroOf_countSym (heval.isZeroOf_countSym hΩ (isZeroOf_countSym_of_freshSym hf))

theorem EvalOp.abs_eq {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hΩ : Ω.AllUniqueAbs) : Ω'.abs = Ω.abs := by
  induction heval with
  | @move Ω_st Ω_fin p h v_m hres hlook _ hupd _ =>
    have hadd := valStepAdditive_countSym 0
    have huniq := hΩ.uniqueAbsIn h
    have hin : h.insideAbs = Bool.false := hres.insideAbs_false_of_ne_imm (by decide)
    obtain ⟨hf, _⟩ := state_update_cnt_balance hadd hlook hupd huniq
    obtain ⟨id, v₀, v₀', _, rfl, _, _⟩ := hf hin
    exact State.set_abs ..
  | copy _ _ | const _ => rfl
  | sumLeft _ ih | sumRight _ ih => exact ih hΩ
  | @pair _ Ω_mid _ _ _ _ _ heval_a _ _ ih₀ ih₁ =>
    exact (ih₁ (heval_a.preserves_allUniqueAbs hΩ)).trans (ih₀ hΩ)

/-- Bundled reflexive-transitive reorganization `ReorgStarEnv` preserves `EnvState.WF`. -/
theorem ReorgStarEnv.preserves_wf {m : SymMode} {S S' : EnvState}
    (hS : S.WF) (hreorg : ReorgStarEnv m S S') : S'.WF := by
  induction hreorg with
  | refl _ => exact hS
  | step hhead _ ih => exact ih (hhead.preserves_wf hS)

/-- Bundled variable initialization `InitVarsEnv` preserves `EnvState.WF`. -/
theorem InitVarsEnv.preserves_wf {S S' : EnvState} {vars : List (Var × Ty)}
    (hS : S.WF) (hinit : InitVarsEnv S vars S') : S'.WF := by
  induction hinit with
  | nil _ => exact hS
  | cons hfresh _ ih =>
    exact ih (hS.set_bot _ _ fun _ hw _ => by cases hfresh.symm.trans hw)

/-- Initializing local variables from `EnvState.empty` yields a well-formed bundled state (Inhabitation). -/
theorem InitVarsEnv.empty_wf {vars : List (Var × Ty)} {S' : EnvState}
    (hinit : InitVarsEnv EnvState.empty vars S') : S'.WF :=
  InitVarsEnv.preserves_wf EnvState.WF.empty hinit

/-- Bundled argument passing `PassArgsEnv` preserves `EnvState.WF`. -/
theorem PassArgsEnv.preserves_wf {m : SymMode} {S₀ S₂ : EnvState} {params : List (Var × Ty)} {args : List Operand}
    (hS : S₀.WF) (hpass : PassArgsEnv m S₀ params args S₂) : S₂.WF := by
  induction hpass with
  | nil _ => exact hS
  | @cons _ S₁ _ x _ _ _ _ v hv? hop heval hfresh _ _ _ ih =>
    obtain ⟨hS₁, hv, hev⟩ := hop.evalVal_some hS
    cases heval.det hev
    have hfresh' : S₁.Ω (.var x) = none := hfresh
    have hno_shr := (EvalRval.op hop.toEvalOp).no_loanShr_and_clean
    have hf_eq : ∀ ℓ, (S₁.Ω.set (.var x) v).findSharedLoanVal? ℓ = S₁.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => State.findSharedLoanVal?_eq_of_set_no_loanShr (hS₁.uniqueLoanShr ℓ)
        (fun _ hw => by cases hfresh'.symm.trans hw) (hno_shr.1 ℓ)
    refine ih ⟨{ sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
                 no_tmp := HLLCEnv.noTmpVars_setOpt hS₁.toRhoWF.no_tmp (progVar_ne_tmpVar x) (some hv) },
      (EvalOp.preserves_wf hS.wf_Ω hop.toEvalOp).2 (.var x) hfresh',
      fun ℓ => (hS₁.uniqueLoanShr ℓ).of_set_zero_general (.var x)
        (Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_shr.1 ℓ)),
      hS₁.loanShrClean.of_set_zero_general (.var x) hno_shr.2.1,
      EnvState.ValCoherent.set_ident hS₁.val_coherent (fun ℓ _ => hf_eq ℓ) fun _ =>
        ⟨hv, rfl, EvalValWithPrev.of_evalVal_some (hev.congr_findSharedLoanVal?_eq hf_eq) (some hv)⟩⟩
    · dsimp only [EnvState.stepTo] at hnot ⊢
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
      rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hv_c | hΩ₁
      · exact (hop.preserves_rhoWF_and_sym_bound hS.toRhoWF).2.2 σ hv_c
      · exact hS₁.toRhoWF.sym_bound σ fun hf => hf hΩ₁
    · dsimp only [EnvState.stepTo] at hA ⊢
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x A.absId).symm]
      exact hS₁.toRhoWF.abs_bound A hA

/-- Bundled variable dropping `DropVarsEnv` preserves `EnvState.WF`. -/
theorem DropVarsEnv.preserves_wf {m : SymMode} {S S' : EnvState} {vars : List (Var × Ty)}
    (hS : S.WF) (hdrop : DropVarsEnv m S vars S') : S'.WF := by
  induction hdrop with
  | nil _ => exact hS
  | @cons S₀ _ Ω₁ x τ _ h v_p u hv_p? hres hlook _ hupd hfresh heval _ _ ih =>
    cases hres
    have hfresh₀ : S₀.Ω (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
    have hwf_set := State.WF.of_assign_write
      (hS.wf_Ω.set_bot (.unnamed u) τ fun _ hw _ => by rw [hfresh₀] at hw; cases hw)
      hlook hupd hfresh
    obtain ⟨hu_set, hz_set, hf_eq⟩ := assign_write_loanShr
      hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean hlook hupd hfresh rfl (fun _ => rfl) rfl
    have hx_bot : (Ω₁.set (.unnamed u) v_p) (.var x) = some (.bot τ) := by
      simp only [State.update, Option.some.injEq] at hupd; subst hupd
      rw [State.set_ne _ _ fun hc => Ident.noConfusion hc, State.set_self]
    have hS_mid : (S₀.stepTo (Ω₁.set (.unnamed u) v_p) (S₀.ρ.setOpt (anonVar u) hv_p?)).WF := by
      refine ⟨{ sym_bound := fun σ hnot => ?_, abs_bound := fun B hB => ?_,
                no_tmp := HLLCEnv.noTmpVars_setOpt hS.toRhoWF.no_tmp (anonVar_ne_tmpVar u) hv_p? },
        hwf_set, hu_set, hz_set, fun id' w hg hnb => ?_⟩
      · dsimp only [EnvState.stepTo] at hnot ⊢
        rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm]
        rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hvp | hΩ₁
        · exact hS.toRhoWF.sym_bound σ fun hf => hf (EnvState.containsSym_of_lookup hlook hvp)
        · rcases EnvState.containsSym_of_update hupd hΩ₁ with hb | hΩ₀
          · simp [Val.containsSym] at hb
          · exact hS.toRhoWF.sym_bound σ fun hf => hf hΩ₀
      · dsimp only [EnvState.stepTo] at hB ⊢
        rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm]
        obtain ⟨A, hA, hid⟩ := EnvState.abs_of_update hupd hB
        exact hid ▸ hS.toRhoWF.abs_bound A hA
      · dsimp [EnvState.stepTo] at hg ⊢
        have hsym_u : ∀ σ, (S₀.ρ.setOpt (anonVar u) hv_p?).lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ) :=
          fun σ => HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (anonVar_ne_symVar u σ).symm hv_p?
        by_cases hu_id : id' = .unnamed u
        · subst hu_id; rw [State.set_self] at hg; cases hg
          obtain ⟨hv_p, rfl, hevp⟩ := hS.evalHoleOrVal_not_insideAbs rfl hlook (fun _ _ => hnb) heval
          exact ⟨hv_p, by simp [HLLCEnv.setOpt, identToHLLC],
            (hevp.congr_findSharedLoanVal?_eq hf_eq).congr_sym_all hsym_u⟩
        · by_cases hx_id : id' = .var x
          · subst hx_id; rw [hx_bot] at hg; cases hg; simp [Val.isBot] at hnb
          · rw [State.set_ne _ _ hu_id] at hg
            simp only [State.update, Option.some.injEq] at hupd; subst hupd
            rw [State.set_ne _ _ hx_id] at hg
            obtain ⟨hv, hlook_ρ, hev⟩ := hS.val_coherent id' w hg hnb
            exact ⟨hv, (HLLCEnv.lookup?_setOpt_of_ne S₀.ρ (fun he => hu_id (identToHLLC_inj.mp he)) _).trans hlook_ρ,
              (hev.congr_findSharedLoanVal?_eq hf_eq).congr_sym_all hsym_u⟩
    exact ih (hS_mid.erase_var_bot hx_bot)

/-- Bundled return value popping `PopReturnEnv` preserves `EnvState.WF`. -/
theorem PopReturnEnv.preserves_wf {m : SymMode} {S₀ S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hS : S₀.WF) (hpop : PopReturnEnv m S₀ retVar retTy dest S') : S'.WF := by
  cases hpop with
  | @mk S₁ Ω₂ _ _ _ h v_ret v_p u ρ' hmove hres hlook _ hupd hfresh hwrite _ _ _ =>
    obtain ⟨hS₁, hv_ret, hev_ret⟩ := hmove.evalVal_some hS
    have hbot_ret : S₁.Ω (.var retVar) = some (.bot retTy) := by
      rcases hmove.toEvalOp with ⟨hres_r, _, _, hupd_r, _⟩
      cases hres_r; simp only [State.update, Option.some.injEq] at hupd_r
      rw [← hupd_r]; exact State.set_self ..
    have hS_er := hS₁.erase_var_bot hbot_ret
    have hfresh' : (S₁.Ω.erase (.var retVar)) (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
    have hfresh₁ : S₁.Ω (.unnamed u) = none := by simpa [State.erase_apply] using hfresh'
    have hret_set : (S₁.Ω.set (.unnamed u) v_ret) (.var retVar) = some (.bot retTy) := by
      rwa [State.set_ne _ _ fun hc => Ident.noConfusion hc]
    have hwf₁ : ((S₁.Ω.set (.unnamed u) v_ret).erase (.var retVar)).WF :=
      ((EvalOp.preserves_wf hS.wf_Ω hmove.toEvalOp).2 (.unnamed u) hfresh₁).erase (.var retVar)
        (fun w hw _ => by rw [hret_set] at hw; cases hw; exact ⟨rfl, rfl⟩)
    have hcomm : (S₁.Ω.set (.unnamed u) v_ret).erase (.var retVar) =
        (S₁.Ω.erase (.var retVar)).set (.unnamed u) v_ret := by
      ext id
      · simp only [State.erase_apply, State.set_apply]
        by_cases h₁ : id == .var retVar <;> by_cases h₂ : id == .unnamed u
        · have e₁ := eq_of_beq h₁; have e₂ := eq_of_beq h₂; subst e₁; cases e₂
        · simp [h₁, h₂]
        · simp [h₁, h₂]
        · simp [h₁, h₂]
      · rfl
    rw [hcomm] at hwf₁
    have hf_er : ∀ ℓ, (S₁.Ω.erase (.var retVar)).findSharedLoanVal? ℓ = S₁.Ω.findSharedLoanVal? ℓ :=
      fun ℓ => State.findSharedLoanVal?_eq_of_erase_no_loanShr (hS₁.uniqueLoanShr ℓ)
        (fun w hw => by rw [hbot_ret] at hw; cases hw; rfl)
    exact assign_write_wf (S₁ := S₁.stepTo (S₁.Ω.erase (.var retVar)) (S₁.ρ.erase (progVar retVar)))
      hS_er hres hlook hupd hfresh hwrite hwf₁
      (EvalRval.op hmove.toEvalOp).no_loanShr_and_clean.1
      (fun σ hc => by simpa [(progVar_ne_symVar retVar σ).symm] using
        (hmove.preserves_rhoWF_and_sym_bound hS.toRhoWF).2.2 σ hc)
      ⟨hv_ret, (hev_ret.congr_findSharedLoanVal?_eq hf_er).congr_sym_all
        fun σ => by simp [EnvState.stepTo, (progVar_ne_symVar retVar σ).symm]⟩

/-- Bundled step-indexed statement evaluation `StepEvalStmtEnv` preserves `EnvState.WF`. -/
theorem StepEvalStmtEnv.preserves_wf {m : SymMode} {prog : Prog} {n : Nat} {S S' : EnvState}
    {s : Stmt} {r : Outcome}
    (hS : S.WF) (heval : StepEvalStmtEnv m prog n S s (.done r S')) : S'.WF := by
  generalize hres : StepResultEnv.done r S' = res at heval
  induction heval generalizing r S' with
  | zero | seqDiv | loopDiv | callDiv => cases hres
  | reorg hreorg _ ih => exact ih (hreorg.preserves_wf hS) hres
  | postReorg _ hreorg ih => cases hres; exact hreorg.preserves_wf (ih hS rfl)
  | skip | output | ret | panic | brk | cont => cases hres; exact hS
  | seqUnit _ _ ih₀ ih₁ => exact ih₁ (ih₀ hS rfl) hres
  | seqPropagate _ _ ih₀ => cases hres; exact ih₀ hS rfl
  | ifTrue hcond _ ih | ifFalse hcond _ ih => exact ih (hcond.preserves_wf hS) hres
  | matchSum _ _ _ ih => exact ih hS hres
  | assign hrv hres_p hlook _ hupd hfresh hwrite _ _ _ =>
    cases hres
    obtain ⟨hS₁, hv_ex⟩ := hrv.evalVal_some hS
    exact assign_write_wf hS₁ hres_p hlook hupd hfresh hwrite
      ((EvalRval.preserves_wf hS.wf_Ω hrv.toEvalRval).2 (.unnamed _) (State.update_eq_none_of_eq_none hupd hfresh))
      hrv.toEvalRval.no_loanShr_and_clean.1
      (hrv.preserves_rhoWF_and_sym_bound hS.toRhoWF).2 hv_ex
  | loopBreakInner _ ih | loopBreakOuter _ ih | loopContinueOuter _ ih | loopPanic _ ih | loopReturn _ ih =>
    cases hres; exact ih hS rfl
  | loopContinueInner _ _ ih₁ ih₂ => exact ih₂ (ih₁ hS rfl) hres
  | callRet _ hargs hinit _ hdrop hpop ih =>
    cases hres
    exact hpop.preserves_wf (hdrop.preserves_wf (ih (hinit.preserves_wf (hargs.preserves_wf hS)) rfl))
  | callPanic _ hargs hinit _ ih =>
    cases hres
    exact ih (hinit.preserves_wf (hargs.preserves_wf hS)) rfl

end LeanDev.LLBCSharp
