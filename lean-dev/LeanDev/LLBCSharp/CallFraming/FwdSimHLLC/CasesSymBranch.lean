/-
  HLLC-tracking call-framed forward simulation: the symbolic branching cases
  (`ifSymbolic`, `matchSymbolic`) of `SymEvalStmtHLLC`.
-/
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.Core

namespace LeanDev.LLBCSharp

/-! ## Local helpers (re-proved from private lemmas of `ForwardSimulation.lean`) -/

private theorem Val.containsSymWithTy_false_of_isConcrete {v : Val}
    (hc : v.isConcrete = Bool.true) (σ : SymId) (τ : Ty) :
    v.containsSymWithTy σ τ = Bool.false := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
  | sym _ _ => simp [Val.isConcrete] at hc
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih (by simpa [Val.isConcrete] using hc)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isConcrete, Bool.and_eq_true] at hc
    simp [Val.containsSymWithTy, ih₀ hc.1, ih₁ hc.2]

private theorem EnvState.SemWF.of_isConcrete_wf {S : EnvState} (prog : HLLC.Prog)
    (hc : S.isConcrete) (hwf : S.WF) : S.SemWF prog where
  wf := hwf
  sym_wt σ τ hs := by
    rcases hs with ⟨id, v, hg, hcon⟩ | ⟨A, hA, _⟩
    · rw [Val.containsSymWithTy_false_of_isConcrete (hc.2 id v hg) σ τ] at hcon; cases hcon
    · rw [hc.1] at hA; cases hA
  abs_wt A hA := by rw [hc.1] at hA; cases hA

/-! ## `ifSymbolic` -/

theorem fwdSimHLLC_ifSymbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
    {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
    (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
    (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ K₀ e₀)
    (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ K₁ e₁)
    (htys : Ω.envTypesPreserved Ω' = Bool.true)
    (ih₀ : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub (Ω'.substSym σ .true) s₀ S₀ K₀ e₀)
    (ih₁ : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub (Ω'.substSym σ .false) s₁ S₁ K₁ e₁) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.ite op s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
      (.ite (translateOperand Ω op) e₀ e₁) := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hprog := progWellTyped_of_borrowChecksHLLC hbc
  have hprog_fo := progFirstOrder_of_borrowChecksHLLC hbc
  have hsig := progSigsMatch_of_forall₂_borrowChecksHLLC hbc
  have heval : SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
      (.ite (translateOperand Ω op) e₀ e₁) := .ifSymbolic hcond hsym heval₀ heval₁ htys
  -- HLLC side: framed operand evaluation
  have hcond_u : EvalOp .llbcSharp S_fr.Ω op (v.applySubst sub) (Ω_f.union (Ω'.applySubst sub)) := by
    rw [hctx.Ω_eq]; exact hcond.frame_applySubst_of_callFrame hcall hctx.dom hctx.inv
  obtain ⟨ρ'_fr, hcond_env⟩ := hcond_u.exists_env hctx.sem.wf.toRhoWF
  have hsym_u : (v.applySubst sub).stripLoans = .sym (sub.sym σ) .bool := by
    rw [Val.stripLoans_applySubst, hsym]; rfl
  -- LLBC+ side
  obtain ⟨S₁_l, S'_l, hreorg_l, hbranch⟩ := ifSymbolic_preserves hctx.conc hctx.wf hctx.rel hcond_env hsym_u
  have hS₁_l := hreorg_l.isConcrete hctx.conc
  have hS₁_wf := (hreorg_l.preserves_semWF (.of_isConcrete_wf [] hctx.conc hctx.wf)).wf
  apply FramedSimStepOutcomeHLLC.of_reorgStar hreorg_l
  -- typing facts at the post-operand HLLC state
  have hS'_sem : (S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).SemWF prog_hllc :=
    (hcond_env.preserves_semWF_and_out_wt hctx.sem.toSemWF).1
  have hS'_envWT : (S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).EnvWT :=
    envWT_of_framed_envTypesPreserved hctx.sem.env_wt hcond_env.lookup?_ident hctx.Ω_eq rfl hcall.inj htys
      hcond.isSome_and_notBot
  have hrefl := hctx.sem.typedEvalEquiv_refl hprog hprog_fo
    ((heval.preserves_synthCont hsynth).applySubst hcall.inj) (hctx.contWellTyped_fr hcall.inj hsig heval hK)
  have hback : ∀ (b : Val) (B : RegionAbs), B ∈ Ω_f.abs →
      ((S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).substSymEnv (sub.sym σ) b).ρ.lookup? (backVar B.absId) =
        S_fr.ρ.lookup? (backVar B.absId) := fun b B _ => by
    rw [EnvState.substSymEnv_ρ, HLLCEnv.lookup?_erase, ite_eq_right (symVar_ne_backVar (sub.sym σ) B.absId).symm]
    exact hcond_env.lookup?_backVar B.absId
  have hΩ_sub : ∀ b : Val,
      ((S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).substSymEnv (sub.sym σ) (b.applySubst sub)).Ω =
        Ω_f.union ((Ω'.substSym σ b).applySubst sub) := fun b =>
    (State.union_substSym_right (hcall.freshSym σ) (b.applySubst sub)).trans
      (congrArg Ω_f.union (State.substSym_applySubst hcall.inj Ω' σ b))
  rcases hbranch with ⟨hlk_t, hcond_t, hrel_t⟩ | ⟨hlk_f, hcond_f, hrel_f⟩
  · -- true branch
    have hsem_t : ((S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).substSymEnv (sub.sym σ) .true).TypedSemWF
        prog_hllc :=
      ⟨hrel_t.preserves_semWF (.of_isConcrete_wf prog_hllc (hcond_t.to_llbc_of_isConcrete hS₁_l).2.1
          (hcond_t.preserves_wf hS₁_wf)),
       ifSymbolic_envWT true hS'_sem hS'_envWT hlk_t⟩
    have hctx_t : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S'_l
        ((S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).substSymEnv (sub.sym σ) .true) (Ω'.substSym σ .true) :=
      ⟨(hcond_t.to_llbc_of_isConcrete hS₁_l).2.1, hcond_t.preserves_wf hS₁_wf,
       fun x => (State.substSym_apply_eq_none_iff Ω' σ .true (.var x)).trans ((hcond.var_none_iff x).trans (hctx.dom x)),
       fun ℓ hnf => (ExtBorrowInv.of_evalOp hcond (hctx.inv ℓ hnf)).of_substSym rfl, hΩ_sub .true, hsem_t, hrel_t⟩
    have hK₀ := hK.append_left'
    have hstep : ExactStepEquiv prog_hllc
        (((HLLC.Expr.ite (translateOperand Ω op) e₀ e₁).applySubst sub).substMany S_fr.ρ)
        ((e₀.applySubst sub).substMany
          ((S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).substSymEnv (sub.sym σ) .true).ρ) :=
      ifSymbolic_framed_stepEquiv prog_hllc (e₀ := e₀) (e₁ := e₁) hcall hord hctx.dom hctx.Ω_eq hctx.sem.wf true
        hcond_env hsym_u hlk_t hsem_t.wf (hctx_t.contWellTyped_fr hcall.inj hsig heval₀ hK₀)
    exact (((ih₀ τ_out S'_l _ hctx_t hK₀ (synthConts_append_left hsynth)).append_left.map_expr
      (TypedEvalEquiv.of_refl_and_stepEquiv hrefl hstep) (hback .true)).map_stmt fun _ h => .ifTrue hcond_t h)
  · -- false branch
    have hsem_f : ((S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).substSymEnv (sub.sym σ) .false).TypedSemWF
        prog_hllc :=
      ⟨hrel_f.preserves_semWF (.of_isConcrete_wf prog_hllc (hcond_f.to_llbc_of_isConcrete hS₁_l).2.1
          (hcond_f.preserves_wf hS₁_wf)),
       ifSymbolic_envWT false hS'_sem hS'_envWT hlk_f⟩
    have hctx_f : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S'_l
        ((S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).substSymEnv (sub.sym σ) .false) (Ω'.substSym σ .false) :=
      ⟨(hcond_f.to_llbc_of_isConcrete hS₁_l).2.1, hcond_f.preserves_wf hS₁_wf,
       fun x => (State.substSym_apply_eq_none_iff Ω' σ .false (.var x)).trans ((hcond.var_none_iff x).trans (hctx.dom x)),
       fun ℓ hnf => (ExtBorrowInv.of_evalOp hcond (hctx.inv ℓ hnf)).of_substSym rfl, hΩ_sub .false, hsem_f, hrel_f⟩
    have hK₁ := hK.append_right' heval₀.length_eq
    have hstep : ExactStepEquiv prog_hllc
        (((HLLC.Expr.ite (translateOperand Ω op) e₀ e₁).applySubst sub).substMany S_fr.ρ)
        ((e₁.applySubst sub).substMany
          ((S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).substSymEnv (sub.sym σ) .false).ρ) :=
      ifSymbolic_framed_stepEquiv prog_hllc (e₀ := e₀) (e₁ := e₁) hcall hord hctx.dom hctx.Ω_eq hctx.sem.wf false
        hcond_env hsym_u hlk_f hsem_f.wf (hctx_f.contWellTyped_fr hcall.inj hsig heval₁ hK₁)
    exact (((ih₁ τ_out S'_l _ hctx_f hK₁ (synthConts_append_right hsynth)).append_right heval₀.length_eq).map_expr
      (TypedEvalEquiv.of_refl_and_stepEquiv hrefl hstep) (hback .false)).map_stmt fun _ h => .ifFalse hcond_f h

/-! ## `matchSymbolic` -/

theorem fwdSimHLLC_matchSymbolic {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
    {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
    (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
    (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ e₀)
    (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ e₁)
    (ih₀ : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ e₀)
    (ih₁ : FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ e₁) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
      (.matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁) := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hprog := progWellTyped_of_borrowChecksHLLC hbc
  have hprog_fo := progFirstOrder_of_borrowChecksHLLC hbc
  have hsig := progSigsMatch_of_forall₂_borrowChecksHLLC hbc
  have heval : SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
      (.matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁) :=
    .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁
  -- HLLC side: the framed scrutinee read
  have hread_u : ReadPlace S_fr.Ω .imm p (v.applySubst sub) := by
    rw [hctx.Ω_eq]; exact (hread.applySubst_idVar hcall.inj hcall.var_eq).frame_left (hcall.disjoint hctx.dom)
  have hsym_u : (v.applySubst sub).stripLoans = .sym (sub.sym σ) (.sum τ₀ τ₁) := by
    rw [Val.stripLoans_applySubst, hsym]; rfl
  have hfresh_u : ∀ σ', Ω.FreshSym σ' → S_fr.FreshSym (sub.sym σ') := fun σ' hf => by
    show S_fr.Ω.FreshSym _
    rw [hctx.Ω_eq]; exact State.FreshSym.union (hcall.freshSym σ') (hf.applySubst hcall.inj)
  -- LLBC+ side
  obtain ⟨S₁_l, v_l, hreorg_l, hread_l, hbranch⟩ :=
    matchSymbolic_preserves (s₀ := s₀) (s₁ := s₁) hctx.conc hctx.wf hctx.rel hread_u hsym_u (hfresh_u σ₀ hfresh₀)
      (hfresh_u σ₁ hfresh₁)
  have hS₁_l := hreorg_l.isConcrete hctx.conc
  have hS₁_wf := (hreorg_l.preserves_semWF (.of_isConcrete_wf [] hctx.conc hctx.wf)).wf
  apply FramedSimStepOutcomeHLLC.of_reorgStar hreorg_l
  -- shared HLLC bookkeeping
  have hcon_σ : S_fr.Ω.containsSymWithTy (sub.sym σ) (.sum τ₀ τ₁) := by
    cases hread_u with
    | mk _ hlook _ => exact State.containsSymWithTy_of_lookup hlook (Val.stripLoans_containsSymWithTy hsym_u)
  have hrefl := hctx.sem.typedEvalEquiv_refl hprog hprog_fo
    ((heval.preserves_synthCont hsynth).applySubst hcall.inj) (hctx.contWellTyped_fr hcall.inj hsig heval hK)
  have hback : ∀ (w : Val) (σ' : SymId) (hv : HLLC.Val) (B : RegionAbs), B ∈ Ω_f.abs →
      (S_fr.substSymBindEnv (sub.sym σ) w (sub.sym σ') hv).ρ.lookup? (backVar B.absId) =
        S_fr.ρ.lookup? (backVar B.absId) := fun w σ' hv B _ => by
    rw [EnvState.substSymBindEnv_ρ, HLLCEnv.lookup?_set, ite_eq_right (symVar_ne_backVar (sub.sym σ') B.absId).symm,
      HLLCEnv.lookup?_erase, ite_eq_right (symVar_ne_backVar (sub.sym σ) B.absId).symm]
  have hΩ_sub : ∀ w : Val, S_fr.Ω.substSym (sub.sym σ) (w.applySubst sub) =
      Ω_f.union ((Ω.substSym σ w).applySubst sub) := fun w => by
    rw [hctx.Ω_eq, State.union_substSym_right (hcall.freshSym σ), State.substSym_applySubst hcall.inj]
  rcases hbranch with ⟨hv₀, hlk₀, hbranch_l, hrel_l⟩ | ⟨hv₁, hlk₁, hbranch_r, hrel_r⟩
  · -- left branch
    have hsem_l : (S_fr.substSymBindEnv (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) (sub.sym σ₀) hv₀).TypedSemWF
        prog_hllc :=
      ⟨hrel_l.preserves_semWF (.of_isConcrete_wf prog_hllc hS₁_l hS₁_wf),
       matchSymbolic_envWT hctx.sem.wf.wf_Ω hctx.sem.env_wt hcon_σ rfl rfl⟩
    have hctx_l : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S₁_l
        (S_fr.substSymBindEnv (sub.sym σ) (.left (.sym (sub.sym σ₀) τ₀) τ₁) (sub.sym σ₀) hv₀)
        (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) :=
      ⟨hS₁_l, hS₁_wf, fun x => (State.substSym_apply_eq_none_iff Ω σ _ (.var x)).trans (hctx.dom x),
       fun ℓ hnf => (hctx.inv ℓ hnf).of_substSym rfl, hΩ_sub (.left (.sym σ₀ τ₀) τ₁), hsem_l, hrel_l⟩
    have hK₀ := hK.append_left'
    have hstep := matchSymbolic_left_framed_stepEquiv prog_hllc (σ₁ := σ₁) (e₁ := e₁) hcall hord hctx.dom hctx.Ω_eq
      hctx.sem.wf hread_u hsym_u hlk₀ hsem_l.wf (hctx_l.contWellTyped_fr hcall.inj hsig heval₀ hK₀)
    exact (((ih₀ τ_out S₁_l _ hctx_l hK₀ (synthConts_append_left hsynth)).append_left.map_expr
      (TypedEvalEquiv.of_refl_and_stepEquiv hrefl hstep) (hback _ _ _)).map_stmt
      fun _ h => .matchSum hread_l hbranch_l h)
  · -- right branch
    have hsem_r : (S_fr.substSymBindEnv (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) (sub.sym σ₁) hv₁).TypedSemWF
        prog_hllc :=
      ⟨hrel_r.preserves_semWF (.of_isConcrete_wf prog_hllc hS₁_l hS₁_wf),
       matchSymbolic_envWT hctx.sem.wf.wf_Ω hctx.sem.env_wt hcon_σ rfl rfl⟩
    have hctx_r : FramedHLLCCtx prog_hllc Ω_f Ω_init sub S₁_l
        (S_fr.substSymBindEnv (sub.sym σ) (.right (.sym (sub.sym σ₁) τ₁) τ₀) (sub.sym σ₁) hv₁)
        (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) :=
      ⟨hS₁_l, hS₁_wf, fun x => (State.substSym_apply_eq_none_iff Ω σ _ (.var x)).trans (hctx.dom x),
       fun ℓ hnf => (hctx.inv ℓ hnf).of_substSym rfl, hΩ_sub (.right (.sym σ₁ τ₁) τ₀), hsem_r, hrel_r⟩
    have hK₁ := hK.append_right' heval₀.length_eq
    have hstep := matchSymbolic_right_framed_stepEquiv prog_hllc (σ₀ := σ₀) (e₀ := e₀) hcall hord hctx.dom hctx.Ω_eq
      hctx.sem.wf hread_u hsym_u hlk₁ hsem_r.wf (hctx_r.contWellTyped_fr hcall.inj hsig heval₁ hK₁)
    exact (((ih₁ τ_out S₁_l _ hctx_r hK₁ (synthConts_append_right hsynth)).append_right heval₀.length_eq).map_expr
      (TypedEvalEquiv.of_refl_and_stepEquiv hrefl hstep) (hback _ _ _)).map_stmt
      fun _ h => .matchSum hread_l hbranch_r h

end LeanDev.LLBCSharp
