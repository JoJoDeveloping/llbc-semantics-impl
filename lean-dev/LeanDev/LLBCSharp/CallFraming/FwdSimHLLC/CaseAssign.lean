/-
  `assign` case of the HLLC-tracking call-framed forward simulation (`fwdSimHLLC_assign`).
-/
import LeanDev.LLBCSharp.CallFraming.FwdSimHLLC.Core

namespace LeanDev.LLBCSharp

/-! ## 1. Local helpers -/

/-- Semantic well-formedness of a concrete `WF` state (no symbols, no abstractions). -/
private theorem semWF_of_isConcrete_wf (prog_hllc : HLLC.Prog) {S : EnvState}
    (hc : S.isConcrete) (hwf : S.WF) : S.SemWF prog_hllc := by
  refine ⟨hwf, fun σ τ h => ?_, fun A hA => by rw [hc.1] at hA; nomatch hA⟩
  rcases h with ⟨id, w, hg, hs⟩ | ⟨A, hA, _, _, _⟩
  · have hno : ∀ {u : Val}, u.isConcrete = Bool.true → u.containsSymWithTy σ τ = Bool.true → False := by
      intro u; induction u <;> simp_all [Val.isConcrete, Val.containsSymWithTy]
    exact False.elim (hno (hc.2 id w hg) hs)
  · rw [hc.1] at hA; nomatch hA

/-- Rvalue results have no dead leaves, also after an identifier substitution. -/
private theorem Val.hasNoDeadLeaves_applySubst_of_hasNoBotLoanMutIgnored (sub : IdSubst) {v : Val}
    (h : v.hasNoBotLoanMutIgnored = Bool.true) : (v.applySubst sub).hasNoDeadLeaves = Bool.true := by
  induction v <;> simp_all [Val.applySubst, Val.hasNoDeadLeaves, Val.hasNoBotLoanMutIgnored]

/-- `EvalRvalEnv` preserves semantic well-formedness. -/
private theorem EvalRvalEnv.preserves_semWF {prog_hllc : HLLC.Prog} {m : SymMode} {S S' : EnvState}
    {rv : Rval} {v : Val} (hS : S.SemWF prog_hllc) (hrv : EvalRvalEnv m S rv v S') : S'.SemWF prog_hllc := by
  have hwf' := hrv.preserves_wf hS.wf
  cases hrv with
  | op h | unOpNeg h | unOpNot h => exact (h.preserves_semWF_and_out_wt hS).1
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact (h₁.preserves_semWF_and_out_wt (h₀.preserves_semWF_and_out_wt hS).1).1
  | @unOpNegSym S₁ _ _ σ' _ h hfr | @unOpNotSym S₁ _ _ σ' _ h hfr =>
    have hS₁ := (h.preserves_semWF_and_out_wt hS).1
    refine ⟨hwf', fun σ τ hc => ?_, fun A hA => ?_⟩
    · have hne : symVar σ ≠ symVar σ' := fun he =>
        hfr (symVar_inj.mp he ▸ State.containsSym_of_containsSymWithTy hc)
      obtain ⟨w, hlk, hty⟩ := hS₁.sym_wt σ τ hc
      exact ⟨w, by dsimp only [EnvState.stepTo]; simp only [HLLCEnv.lookup?_set, hne, ↓reduceIte]; exact hlk, hty⟩
    · obtain ⟨f, hlk, hf⟩ := hS₁.abs_wt A hA
      exact ⟨f, by dsimp only [EnvState.stepTo]; simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar σ' A.absId).symm, ↓reduceIte]; exact hlk, hf⟩
  | @binOpArithSym S₁ S₂ _ _ _ _ _ σ' _ _ _ _ h₀ h₁ _ _ _ hfr _ _
  | @binOpCmpSym S₁ S₂ _ _ _ _ _ σ' _ _ _ _ h₀ h₁ _ _ _ hfr _ _ =>
    have hS₂ := (h₁.preserves_semWF_and_out_wt (h₀.preserves_semWF_and_out_wt hS).1).1
    refine ⟨hwf', fun σ τ hc => ?_, fun A hA => ?_⟩
    · have hne : symVar σ ≠ symVar σ' := fun he =>
        hfr (symVar_inj.mp he ▸ State.containsSym_of_containsSymWithTy hc)
      obtain ⟨w, hlk, hty⟩ := hS₂.sym_wt σ τ hc
      exact ⟨w, by dsimp only [EnvState.stepTo]; simp only [HLLCEnv.lookup?_set, hne, ↓reduceIte]; exact hlk, hty⟩
    · obtain ⟨f, hlk, hf⟩ := hS₂.abs_wt A hA
      exact ⟨f, by dsimp only [EnvState.stepTo]; simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar σ' A.absId).symm, ↓reduceIte]; exact hlk, hf⟩
  | mutBorrow hres hlook _ _ hupd _ _ =>
    refine ⟨hwf', fun σ τ hc => ?_, fun A hA => ?_⟩
    · rcases State.containsSymWithTy_of_update hlook hupd hc with h₀ | hbot
      · exact hS.sym_wt σ τ h₀
      · simp [Val.containsSymWithTy] at hbot
    · dsimp only [EnvState.stepTo] at hA ⊢
      rw [State.update_abs_eq_of_not_insideAbs (hres.insideAbs_false_of_ne_imm (by decide)) hupd] at hA
      exact hS.abs_wt A hA
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd; cases hupd; exact hS
    · exact (StateRelEnv.freshSharedLoan hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
        (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
          (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl)) hvalid).preserves_semWF hS
  | @reservedBorrow _ _ h _ _ _ hres hlook hvalid hloan hupd =>
    have huniq := hS.wf.wf_Ω.allUniqueAbs.uniqueAbsIn h
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd; cases hupd; exact hS
    · exact (StateRelEnv.freshSharedLoan hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
        (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
          (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl)) hvalid).preserves_semWF hS

/-- Total existence of `ApplyAssignWriteEnv` after evaluating an rvalue `EvalRvalEnv` from a `WF` state. -/
private theorem ApplyAssignWriteEnv.exists_of_evalRval
    {m : SymMode} {S₀ S' : EnvState} {Ω'' : State} {p : Place} {rv : Rval}
    {h : Hole} {v v_p : Val} {u : Unnamed}
    (hS₀ : S₀.WF) (hrv : EvalRvalEnv m S₀ rv v S')
    (hres : ResolvePlace S'.Ω .mut p h) (hlook : S'.Ω.lookup h = some v_p)
    (hupd : S'.Ω.update h v = some Ω'') (hfresh : Ω'' (.unnamed u) = none) :
    ∃ ρ', ApplyAssignWriteEnv S'.Ω Ω'' p h v_p u S'.ρ ρ' := by
  obtain ⟨hS', _⟩ := hrv.evalVal_some hS₀
  have hfresh₁ : S'.Ω (.unnamed u) = none := State.update_eq_none_of_eq_none hupd hfresh
  have hwf₁ : (S'.Ω.set (.unnamed u) v).WF :=
    (EvalRval.preserves_wf hS₀.wf_Ω hrv.toEvalRval).2 (.unnamed u) hfresh₁
  have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
  have hnotShr := hres.insideSharedValue_false_of_ne_imm (by decide)
  have hno_shr := hrv.toEvalRval.no_loanShr_and_clean.1
  have hWF_fin : (Ω''.set (.unnamed u) v_p).WF :=
    State.WF.of_assign_write hwf₁ hlook hupd hfresh
      (Or.inr (ResolvePlace.ne_step_loanShr_of_mut hres)) hnotAbs hnotShr
  obtain ⟨hu_fin, _, hf_eq⟩ := assign_write_loanShr hS'.wf_Ω.allUniqueAbs hS'.uniqueLoanShr
    hS'.loanShrClean hlook hupd hfresh hnotShr
    (fun ℓ => Val.countLoanShr_eq_zero_of_containsLoanShr_false (hno_shr ℓ))
    (Val.badLoanShrClean_eq_zero_of_no_loanShr hno_shr)
  have href_ex : ∀ ρ_in : HLLCEnv, (∀ σ, ρ_in.lookup? (symVar σ) = S'.ρ.lookup? (symVar σ)) →
      ∃ ρ', RefreshIdentEnv (Ω''.set (.unnamed u) v_p) (.var p.rootVar) ρ_in ρ' :=
    fun ρ_in hsym => RefreshIdentEnv.exists _ _ ρ_in (fun w hw _ =>
      EvalValWithPrev.exists ρ_in w _ (fun ℓ hc => by
        have hbor := containsBorrowShrRes_of_lookup (h := .id (.var p.rootVar)) hw hc
        obtain ⟨z, hf₂⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hu_fin ℓ)
          (hWF_fin.borrowShrResHasLoan ℓ hbor)
        obtain ⟨hv_z, hev₁⟩ := hS'.evalVal_of_findSharedLoanVal? ((hf_eq ℓ).symm.trans hf₂)
        exact ⟨z, some hv_z, hf₂, (hev₁.congr_findSharedLoanVal?_eq hf_eq).congr_sym_all hsym⟩))
  cases hb : v_p.isBot with
  | true =>
    obtain ⟨ρ', href⟩ := href_ex S'.ρ (fun _ => rfl)
    exact ⟨ρ', .isBot hb href⟩
  | false =>
    obtain ⟨hv_p?, hev_vp⟩ := hS'.exists_evalHoleOrVal h v_p
      (fun _ hc => containsBorrowShrRes_of_lookup hlook hc)
    obtain ⟨ρ', href⟩ := href_ex (S'.ρ.setOpt (anonVar u) hv_p?)
      (fun σ => HLLCEnv.lookup?_setOpt_of_ne S'.ρ (anonVar_ne_symVar u σ).symm hv_p?)
    exact ⟨ρ', .notBot hb hev_vp href⟩

/-- Concrete `LLBC+` simulation of a symbolic assignment step (`EvalRvalEnv` + `AssignWriteEnv`). -/
private theorem sim_assign_preserves {S_l S_r S'_r : EnvState} {Ω''_r : State} {p : Place} {rv : Rval}
    {h_r : Hole} {v_r v_p_r : Val} {u_r : Unnamed} {ρ'_r : HLLCEnv}
    (hS_l : S_l.isConcrete) (hS_wf : S_l.WF) (hrel : StateRelEnv S_l S_r)
    (hrv : EvalRvalEnv .llbcSharp S_r rv v_r S'_r)
    (hres : ResolvePlace S'_r.Ω .mut p h_r) (hlook : S'_r.Ω.lookup h_r = some v_p_r)
    (hoverwrite : v_p_r.canOverwriteInAssign = Bool.true) (hupd : S'_r.Ω.update h_r v_r = some Ω''_r)
    (hfresh : Ω''_r (.unnamed u_r) = none)
    (hwrite : ApplyAssignWriteEnv S'_r.Ω Ω''_r p h_r v_p_r u_r S'_r.ρ ρ'_r)
    (hsize_p : v_p_r.sizeof = p.ty.sizeof) (hsize_v : v_r.sizeof = p.ty.sizeof)
    (hty_bor : h_r.insideBorrowedValue = Bool.true → EqUpToRegions v_r.ty v_p_r.ty) :
    ∃ S'_l Ω''_l h_l v_l v_p_l u_l ρ'_l,
      EvalRvalEnv .llbcPlus S_l rv v_l S'_l ∧
      ResolvePlace S'_l.Ω .mut p h_l ∧ S'_l.Ω.lookup h_l = some v_p_l ∧
      v_p_l.canOverwriteInAssign = Bool.true ∧ S'_l.Ω.update h_l v_l = some Ω''_l ∧
      Ω''_l (.unnamed u_l) = none ∧
      ApplyAssignWriteEnv S'_l.Ω Ω''_l p h_l v_p_l u_l S'_l.ρ ρ'_l ∧
      v_p_l.sizeof = p.ty.sizeof ∧ v_l.sizeof = p.ty.sizeof ∧
      (h_l.insideBorrowedValue = Bool.true → EqUpToRegions v_l.ty v_p_l.ty) ∧
      StateRelEnv (S'_l.stepTo (Ω''_l.set (.unnamed u_l) v_p_l) ρ'_l)
        (S'_r.stepTo (Ω''_r.set (.unnamed u_r) v_p_r) ρ'_r) := by
  have hrv_p := EvalRvalEnv.llbcPlus_iff_llbcSharp.mpr hrv
  obtain ⟨v_l, S'_l, hrv_l, hval_rel⟩ := EvalRvalEnv.preserves_rel hS_l hS_wf hrel hrv_p
  obtain ⟨hS'_wf, _, hev_l⟩ := hrv_l.evalVal_some hS_wf
  obtain ⟨_, _, hev_r⟩ := hrv_p.evalVal_some (hrel.preserves_wf hS_wf)
  have hwrite_r : AssignWriteEnv _ _ _ _ :=
    .mk hres hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor
  obtain ⟨_, hwrite_l, hrel_out⟩ :=
    AssignWriteEnv.preserves_rel hS'_wf hval_rel hwrite_r hrv_p.toEvalRval.canBeRval_true ⟨_, hev_l⟩ ⟨_, hev_r⟩
  cases hwrite_l with
  | mk hres_l hlook_l hover_l hupd_l hfresh_l hwrite_l' hsize_p_l hsize_v_l hty_bor_l =>
    exact ⟨S'_l, _, _, v_l, _, _, _, hrv_l, hres_l, hlook_l, hover_l,
      hupd_l, hfresh_l, hwrite_l', hsize_p_l, hsize_v_l, hty_bor_l, hrel_out⟩

/-! ## 2. The `assign` case -/

theorem fwdSimHLLC_assign {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : List.Forall₂ (BorrowChecksHLLC prog prog_hllc) prog prog_hllc) {k : Nat}
    {Ω_f Ω_init : State} {sub : IdSubst} (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {k_e : HLLC.Expr}
    {tmpIdx : Nat}
    (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'')
    (hfresh : Ω'' (.unnamed u) = none) (hsize_p : v_p.sizeof = p.ty.sizeof) (hsize_v : v.sizeof = p.ty.sizeof)
    (htys_rv : Ω.envTypesPreserved Ω' = Bool.true) (hty_v : EqUpToRegions (stateValTy Ω' v) p.ty)
    (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTySharp (stateValTy Ω' v_p) = eraseTySharp p.ty)
    (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v.ty v_p.ty) :
    FwdSimHLLCGoal prog prog_hllc (k + 1) Ω_f Ω_init sub Ω (.assign p rv) [(.unit, Ω''.set (.unnamed u) v_p)] [k_e]
      (applyAssignHLLC Ω p rv v v_p u k_e tmpIdx) := by
  intro τ_out S_l S_fr hctx hK hsynth
  have hprog := progWellTyped_of_borrowChecksHLLC hbc
  have hprog_fo := progFirstOrder_of_borrowChecksHLLC hbc
  have hsig := progSigsMatch_of_forall₂_borrowChecksHLLC hbc
  have heval : SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) [(.unit, Ω''.set (.unnamed u) v_p)] [k_e]
      (applyAssignHLLC Ω p rv v v_p u k_e tmpIdx) :=
    .assign hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v htys_rv hty_v hty_p hty_bor
  have hS_fr_wf : S_fr.WF := hctx.sem.wf
  -- HLLC-tracked side: framed rvalue evaluation and assignment write
  have hrv_u : EvalRval .llbcSharp S_fr.Ω rv (v.applySubst sub) (Ω_f.union (Ω'.applySubst sub)) := by
    rw [hctx.Ω_eq]; exact hrv.frame_applySubst_of_callFrame hcall hctx.dom hctx.inv
  obtain ⟨ρ'_fr, hrv_env⟩ := hrv_u.exists_env hS_fr_wf.toRhoWF
  have hdisj' := hcall.disjoint (fun x => (hrv.var_none_iff x).trans (hctx.dom x))
  have hres_u := (hres.applySubst_idVar hcall.inj hcall.var_eq).frame_left hdisj'
  have hlook_sub := State.lookup_applySubst_of_eq hcall.inj hlook
  have hlook_u := State.lookup_union_right hdisj' hlook_sub
  have hupd_u := State.update_union_right hdisj' hlook_sub (State.update_applySubst hcall.inj hupd)
  have hfresh_u : (Ω_f.union (Ω''.applySubst sub)) (.unnamed (sub.unnamed u)) = none :=
    (State.union_apply_of_left_none (hcall.freshUnnamed u)).trans
      ((State.applySubst_apply hcall.inj Ω'' (.unnamed u)).trans (by rw [hfresh]; rfl))
  have hover_u : (v_p.applySubst sub).canOverwriteInAssign = Bool.true := by simpa using hoverwrite
  obtain ⟨ρ'_out, hwrite_u⟩ :=
    ApplyAssignWriteEnv.exists_of_evalRval hS_fr_wf hrv_env hres_u hlook_u hupd_u hfresh_u
  -- concrete `LLBC+` side
  obtain ⟨S'_l, Ω''_l, h_l, v_l, v_p_l, u_l, ρ'_l, hrv_l, hres_l, hlook_l, hover_l, hupd_l, hfresh_l, hwrite_l,
      hsize_p_l, hsize_v_l, hty_bor_l, hrel_fin⟩ :=
    sim_assign_preserves hctx.conc hctx.wf hctx.rel hrv_env hres_u hlook_u hover_u hupd_u hfresh_u hwrite_u
      (by simpa using hsize_p) (by simpa using hsize_v)
      (fun hb => by simpa [Val.applySubst_ty] using hty_bor (by simpa using hb))
  have heval_l : StepEvalStmtEnv .llbcPlus prog (k + 1) S_l (.assign p rv)
      (.done .unit (S'_l.stepTo (Ω''_l.set (.unnamed u_l) v_p_l) ρ'_l)) :=
    .assign hrv_l hres_l hlook_l hover_l hupd_l hfresh_l hwrite_l hsize_p_l hsize_v_l hty_bor_l
  have hS_post_l : (S'_l.stepTo (Ω''_l.set (.unnamed u_l) v_p_l) ρ'_l).isConcrete :=
    (heval_l.to_llbc_of_isConcrete hctx.conc).1 _ _ rfl
  have hS_post_wf := heval_l.preserves_wf hctx.wf
  -- HLLC post state bookkeeping
  have hΩ_fin : (Ω_f.union (Ω''.applySubst sub)).set (.unnamed (sub.unnamed u)) (v_p.applySubst sub) =
      Ω_f.union ((Ω''.set (.unnamed u) v_p).applySubst sub) :=
    (State.union_set_right _ _ _ _).symm.trans
      (congrArg Ω_f.union (State.applySubst_set hcall.inj Ω'' (.unnamed u) v_p).symm)
  have hsem_post := hrel_fin.preserves_semWF (semWF_of_isConcrete_wf prog_hllc hS_post_l hS_post_wf)
  have hsem' : (S_fr.stepTo (Ω_f.union (Ω'.applySubst sub)) ρ'_fr).TypedSemWF prog_hllc :=
    ⟨hrv_env.preserves_semWF hctx.sem.toSemWF,
     envWT_of_framed_envTypesPreserved hctx.sem.env_wt hrv_env.lookup?_ident hctx.Ω_eq rfl hcall.inj htys_rv
       hrv.isSome_and_notBot⟩
  have hnd_new : (v.applySubst sub).hasNoDeadLeaves = Bool.true :=
    Val.hasNoDeadLeaves_applySubst_of_hasNoBotLoanMutIgnored sub hrv.hasNoBotLoanMutIgnored
  have hty_eq : ((v_p.applySubst sub).isBot = Bool.false ∨ ∀ x, h.applySubst sub ≠ .id x) →
      eraseTySharp (v.applySubst sub).ty = eraseTySharp (v_p.applySubst sub).ty := by
    intro hcase
    have hc' : v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id := by
      rcases hcase with hb | hne
      · exact Or.inl (by simpa using hb)
      · exact Or.inr (fun id heq => hne (sub.applyIdent id) (by rw [heq]; rfl))
    have h1 := eraseTySharp_eq_of_eqUpToRegions hty_v
    have h2 := hty_p hc'
    simp only [stateValTy_eq, eraseTySharp_eraseRegions] at h1 h2
    rw [Val.applySubst_ty, Val.applySubst_ty]; exact h1.trans h2.symm
  have henv_post := overwrite_and_save_envWT hsem' hsem_post hres_u hlook_u hover_u hupd_u hnd_new hty_eq hwrite_u
  have hk_post : ContWellTyped prog_hllc
      ((Ω_f.union (Ω''.applySubst sub)).set (.unnamed (sub.unnamed u)) (v_p.applySubst sub))
      (k_e.applySubst sub) τ_out := by
    rw [hΩ_fin]; exact hK.head'.frame_applySubst hcall.inj Ω_f
  have hstep := applyAssignHLLC_framed_stepEquiv prog_hllc (tmpIdx := tmpIdx) hcall hord hctx.dom hctx.Ω_eq hctx.sem.toSemWF
    hrv_env hres_u hlook_u hover_u hupd_u hfresh_u hwrite_u hsem_post.wf hk_post
  have hteq := TypedEvalEquiv.of_refl_and_stepEquiv
    (hctx.sem.typedEvalEquiv_refl hprog hprog_fo ((heval.preserves_synthCont hsynth).applySubst hcall.inj)
      (hctx.contWellTyped_fr hcall.inj hsig heval hK)) hstep
  have hback : ∀ B ∈ Ω_f.abs, ρ'_out.lookup? (backVar B.absId) = S_fr.ρ.lookup? (backVar B.absId) :=
    fun B _ => (hwrite_u.lookup?_backVar B.absId).trans (hrv_env.lookup?_backVar B.absId)
  exact Or.inr (Or.inr ⟨.unit, _, 0, by simp, by simp, _, by decide, rfl, heval_l, hΩ_fin,
    ⟨hsem_post, henv_post⟩, hrel_fin, hback, hteq⟩)

end LeanDev.LLBCSharp
