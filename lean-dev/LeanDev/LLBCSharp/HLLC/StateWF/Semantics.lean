/-
  Preservation and Inhabitation of `State.WF` and `EnvState.WF` for HLLC-Translating
  and Bundled `EnvState` Semantics.
-/
import LeanDev.LLBCSharp.StateWF.Semantics
import LeanDev.LLBCSharp.HLLC.StateWF.Refinement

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
    (hS : S.WF) (heval : EvalOpEnv m S op v S') : S'.WF := by
  have hop := heval.toEvalOp
  have hρ := heval.ρ_eq
  have hΩ' := (EvalOp.preserves_wf hS.wf_Ω hop).1
  refine ⟨⟨?_, ?_, hρ ▸ hS.no_tmp⟩, hΩ'⟩
  · intro σ hnot
    rw [hρ]
    exact hS.sym_bound σ (fun hf => hnot (hop.freshSym_imp hS.wf_Ω.allUniqueAbs hf))
  · intro A hA
    rw [hρ]
    rw [hop.abs_eq hS.wf_Ω.allUniqueAbs] at hA
    exact hS.abs_bound A hA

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
  generalize hres : StepResultEnv.done r S' = res at heval
  induction heval generalizing r S' with
  | zero => cases hres
  | reorg hreorg _ ih => exact ih (hreorg.preserves_wf hS) hres
  | postReorg _ hreorg ih =>
    cases hres
    exact hreorg.preserves_wf (ih hS rfl)
  | skip => cases hres; exact hS
  | seqUnit _ _ ih₀ ih₁ => exact ih₁ (ih₀ hS rfl) hres
  | seqPropagate _ _ ih₀ => cases hres; exact ih₀ hS rfl
  | seqDiv => cases hres
  | ifTrue hcond _ ih => exact ih (hcond.preserves_wf hS) hres
  | ifFalse hcond _ ih => exact ih (hcond.preserves_wf hS) hres
  | matchSum _ _ _ ih => exact ih hS hres
  | output => cases hres; exact hS
  | assign hrv hres_p hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    cases hres
    have hno' := hrv.ρ_eq ▸ hS.no_tmp
    exact ⟨EnvState.rhoWF_stepTo _ _ (HLLCEnv.noTmpVars_applyAssignWriteEnv (HLLCEnv.noTmpVars_bindRvalSymsEnv hno')),
      StepEvalStmt.preserves_wf hS.wf_Ω
        (.assign (prog := prog) (n := 0) hrv.toEvalRval hres_p hlook hoverwrite hupd hfresh hsize_p hsize_v)⟩
  | ret | panic | brk | cont => cases hres; exact hS
  | loopBreakInner _ ih | loopBreakOuter _ ih | loopContinueOuter _ ih | loopPanic _ ih | loopReturn _ ih =>
    cases hres; exact ih hS rfl
  | loopContinueInner _ _ ih₁ ih₂ => exact ih₂ (ih₁ hS rfl) hres
  | loopDiv => cases hres
  | callRet _ hargs hinit _ hdrop hpop ih =>
    cases hres
    exact hpop.preserves_wf
      (hdrop.preserves_wf
        (ih (hinit.preserves_wf (hargs.preserves_wf hS)) rfl))
  | callPanic _ hargs hinit _ ih =>
    cases hres
    exact ih (hinit.preserves_wf (hargs.preserves_wf hS)) rfl
  | callDiv => cases hres

end LeanDev.LLBCSharp
