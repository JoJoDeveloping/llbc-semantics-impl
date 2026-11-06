/-
  Preservation and Inhabitation of `State.WF` and `EnvState.WF` for HLLC-Translating
  and Bundled `EnvState` Semantics.
-/
import LeanDev.LLBCSharp.StateWF.Semantics
import LeanDev.LLBCSharp.HLLC.StateWF.Refinement
import LeanDev.LLBCSharp.HLLC.EquivHLLC

namespace LeanDev.LLBCSharp

/-! ## Preservation and Inhabitation for HLLC-Translating and Bundled `EnvState` Semantics -/

/-- Mode-indexed HLLC-translating reorganization `ReorgHLLCM` preserves `State.WF`. -/
theorem ReorgHLLCM.preserves_wf {m : SymMode} {Ω Ω' : State} {k e : HLLC.Expr}
    (hΩ : Ω.WF) (hreorg : ReorgHLLCM m Ω Ω' k e) : Ω'.WF :=
  Reorg.preserves_wf hΩ hreorg.toReorg

/-- Default (`llbcSharp`) HLLC-translating reorganization `ReorgHLLC` preserves `State.WF`. -/
theorem ReorgHLLC.preserves_wf {Ω Ω' : State} {k e : HLLC.Expr}
    (hΩ : Ω.WF) (hreorg : ReorgHLLC Ω Ω' k e) : Ω'.WF :=
  Reorg.preserves_wf hΩ hreorg.toReorg

/-- Reflexive-transitive reorganization `ReorgStar` preserves `State.WF`. -/
theorem ReorgStar.preserves_wf {m : SymMode} {Ω Ω' : State}
    (hΩ : Ω.WF) (hreorg : ReorgStar m Ω Ω') : Ω'.WF := by
  induction hreorg with
  | refl => exact hΩ
  | step h₁ _ ih => exact ih (Reorg.preserves_wf hΩ h₁)

/-- Initializing local variables from `State.empty` yields a well-formed state (Inhabitation). -/
theorem InitVars.empty_wf {vars : List (Var × Ty)} {Ω' : State}
    (hinit : InitVars State.empty vars Ω') : Ω'.WF :=
  InitVars.preserves_wf State.WF.empty hinit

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

/-- Bundled operand evaluation `EvalOpEnv` preserves `EnvState.WF`. -/
theorem EvalOpEnv.preserves_wf {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (hS : S.WF) (heval : EvalOpEnv m S op v S') : S'.WF :=
  ⟨heval.preserves_rhoWF hS.toRhoWF, (EvalOp.preserves_wf hS.wf_Ω heval.toEvalOp).1⟩

/-- Bundled reorganization `ReorgEnv` preserves `EnvState.WF`. -/
theorem ReorgEnv.preserves_wf {m : SymMode} {S S' : EnvState}
    (hS : S.WF) (hreorg : ReorgEnv m S S') : S'.WF :=
  ⟨hreorg.preserves_rhoWF hS.toRhoWF, Reorg.preserves_wf hS.wf_Ω hreorg.toReorg⟩

/-- Bundled reflexive-transitive reorganization `ReorgStarEnv` preserves `EnvState.WF`. -/
theorem ReorgStarEnv.preserves_wf {m : SymMode} {S S' : EnvState}
    (hS : S.WF) (hreorg : ReorgStarEnv m S S') : S'.WF :=
  ⟨hreorg.preserves_rhoWF hS.toRhoWF, ReorgStar.preserves_wf hS.wf_Ω hreorg.toReorgStar⟩

/-- Bundled variable initialization `InitVarsEnv` preserves `EnvState.WF`. -/
theorem InitVarsEnv.preserves_wf {S S' : EnvState} {vars : List (Var × Ty)}
    (hS : S.WF) (hinit : InitVarsEnv S vars S') : S'.WF :=
  ⟨hinit.preserves_rhoWF hS.toRhoWF, InitVars.preserves_wf hS.wf_Ω hinit.toInitVars⟩

/-- Initializing local variables from `EnvState.empty` yields a well-formed bundled state (Inhabitation). -/
theorem InitVarsEnv.empty_wf {vars : List (Var × Ty)} {S' : EnvState}
    (hinit : InitVarsEnv EnvState.empty vars S') : S'.WF :=
  InitVarsEnv.preserves_wf EnvState.WF.empty hinit

/-- Bundled argument passing `PassArgsEnv` preserves `EnvState.WF`. -/
theorem PassArgsEnv.preserves_wf {m : SymMode} {S₀ S₂ : EnvState} {params : List (Var × Ty)} {args : List Operand}
    (hS : S₀.WF) (hpass : PassArgsEnv m S₀ params args S₂) : S₂.WF :=
  ⟨hpass.preserves_rhoWF hS.toRhoWF, PassArgs.preserves_wf hS.wf_Ω hpass.toPassArgs⟩

/-- Bundled variable dropping `DropVarsEnv` preserves `EnvState.WF`. -/
theorem DropVarsEnv.preserves_wf {m : SymMode} {S S' : EnvState} {vars : List (Var × Ty)}
    (hS : S.WF) (hdrop : DropVarsEnv m S vars S') : S'.WF :=
  ⟨hdrop.preserves_rhoWF hS.toRhoWF, DropVars.preserves_wf hS.wf_Ω hdrop.toDropVars⟩

/-- Bundled return value popping `PopReturnEnv` preserves `EnvState.WF`. -/
theorem PopReturnEnv.preserves_wf {m : SymMode} {S₀ S' : EnvState} {retVar : Var} {retTy : Ty} {dest : Place}
    (hS : S₀.WF) (hpop : PopReturnEnv m S₀ retVar retTy dest S') : S'.WF :=
  ⟨hpop.preserves_rhoWF hS.toRhoWF, PopReturn.preserves_wf hS.wf_Ω hpop.toPopReturn⟩

/-- Bundled step-indexed statement evaluation `StepEvalStmtEnv` preserves `EnvState.WF`. -/
theorem StepEvalStmtEnv.preserves_wf {m : SymMode} {prog : Prog} {n : Nat} {S S' : EnvState}
    {s : Stmt} {r : Outcome}
    (hS : S.WF) (heval : StepEvalStmtEnv m prog n S s (.done r S')) : S'.WF := by
  have hstep := heval.toStepEvalStmt
  simp only [StepResultEnv.toStepResult_done] at hstep
  exact ⟨heval.preserves_rhoWF hS.toRhoWF, StepEvalStmt.preserves_wf hS.wf_Ω hstep⟩

end LeanDev.LLBCSharp
