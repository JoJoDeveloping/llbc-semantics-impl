import LeanDev.LLBCSharp.StateWF.Semantics
import LeanDev.LLBCSharp.HLLC.TypingHLLC
import LeanDev.LLBCSharp.HLLC.BridgeEvalEquiv

namespace LeanDev.LLBCSharp

/-! ## 1. Semantic Well-Formedness (`EnvState.SemWF`) and Core Typing Helpers -/

/-- Semantic well-formedness invariant on bundled `(Ω, ρ)` states for Layer A HLLC bridges:
    combines `S.WF` (environment/value/shared-loan coherence and `NoTmpVars`) with closed HLLC
    value typing on symbolic bindings and total typed pure evaluation on region abstraction closures. -/
structure EnvState.SemWF (_prog_hllc : HLLC.Prog) (S : EnvState) : Prop where
  wf : S.WF
  sym_wt : ∀ σ τ, S.Ω.containsSymWithTy σ τ →
    ∃ hv, S.ρ.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ)
  abs_wt : ∀ A ∈ S.Ω.abs,
    ∃ f, S.ρ.lookup? (backVar A.absId) = some f ∧
      ClosureSemWF (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys) f

open scoped Classical in
/-- Filter out all `tmpVar idx` bindings from an HLLC typing environment `Γ`. -/
noncomputable def stripTmpVarsTyEnv (Γ : HLLC.TyEnv) : HLLC.TyEnv :=
  Γ.filter (fun p => decide (∀ idx, p.1 ≠ tmpVar idx))

theorem lookup?_stripTmpVarsTyEnv_tmpVar (Γ : HLLC.TyEnv) (idx : Nat) :
    HLLC.TyEnv.lookup? (stripTmpVarsTyEnv Γ) (tmpVar idx) = none := by
  classical
  induction Γ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, τ⟩
    simp only [stripTmpVarsTyEnv, List.filter_cons] at ih ⊢
    by_cases hy : ∀ j, y ≠ tmpVar j
    · simp only [decide_eq_true hy, ↓reduceIte]
      rw [HLLC.TyEnv.lookup?_cons_ne (hy idx)]
      exact ih
    · simp only [decide_eq_false hy]; exact ih

theorem lookup?_stripTmpVarsTyEnv_of_ne_tmpVar (Γ : HLLC.TyEnv) {x : Var}
    (hne : ∀ idx, x ≠ tmpVar idx) :
    HLLC.TyEnv.lookup? (stripTmpVarsTyEnv Γ) x = HLLC.TyEnv.lookup? Γ x := by
  classical
  induction Γ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, τ⟩
    simp only [stripTmpVarsTyEnv, List.filter_cons] at ih ⊢
    by_cases hy : ∀ j, y ≠ tmpVar j
    · simp only [decide_eq_true hy, ↓reduceIte, HLLC.TyEnv.lookup?]
      by_cases hxy : y = x
      · simp [hxy]
      · simp [hxy, ih]
    · simp only [Classical.not_forall, Classical.not_not] at hy
      obtain ⟨j, rfl⟩ := hy
      have hj : ¬ ∀ j', tmpVar j ≠ tmpVar j' := fun hall => hall j rfl
      simp only [decide_eq_false hj, Bool.false_eq_true, ↓reduceIte]
      rw [HLLC.TyEnv.lookup?_cons_ne (hne j).symm]
      exact ih

theorem EnvWellTypedWith.stripTmpVars {Ω : State} {Γ : HLLC.TyEnv} {L : Loan → HLLC.Ty} {rank : Loan → Nat}
    (hw : EnvWellTypedWith Ω Γ L rank) :
    EnvWellTypedWith Ω (stripTmpVarsTyEnv Γ) L rank where
  env_wt id v hg hb := by
    rw [lookup?_stripTmpVarsTyEnv_of_ne_tmpVar Γ (identToHLLC_ne_tmpVar id)]
    exact hw.env_wt id v hg hb
  sym_wt σ τ hs := by
    rw [lookup?_stripTmpVarsTyEnv_of_ne_tmpVar Γ (symVar_ne_tmpVar σ)]
    exact hw.sym_wt σ τ hs
  abs_wt A hA := by
    rw [lookup?_stripTmpVarsTyEnv_of_ne_tmpVar Γ (backVar_ne_tmpVar A.absId)]
    exact hw.abs_wt A hA
  shr_wt := hw.shr_wt
  bor_wt := hw.bor_wt

/-- Any expression polymorphic over all `EnvWellTyped Ω Γ` (when `∃ Γ, EnvWellTyped Ω Γ`) contains no free `tmpVar`s. -/
theorem exprNoTmpVars_of_forall_envWellTyped_hasType {prog_hllc : HLLC.Prog} {Ω : State}
    {e : HLLC.Expr} {τ : HLLC.Ty}
    (hwt_ex : ∃ Γ, EnvWellTyped Ω Γ)
    (ht : ∀ Γ, EnvWellTyped Ω Γ → HLLC.HasType prog_hllc Γ e τ) :
    ExprNoTmpVars e := by
  obtain ⟨Γ, L, rank, hw⟩ := hwt_ex
  exact HasType.exprNoTmpVars (ht (stripTmpVarsTyEnv Γ) ⟨L, rank, hw.stripTmpVars⟩)
    (lookup?_stripTmpVarsTyEnv_tmpVar Γ)

/-- 3-line type preservation for `HLLC.StepEval` via `HLLC.type_safety` + `HLLC.StepEval.deterministic`. -/
theorem stepEval_valHasType {prog : HLLC.Prog} (hprog : HLLC.ProgWellTyped prog)
    {n : Nat} {e : HLLC.Expr} {v : HLLC.Val} {τ : HLLC.Ty}
    (ht : HLLC.HasType prog [] e τ) (hev : HLLC.StepEval prog n e (.val v)) :
    HLLC.ValHasType prog v τ := by
  obtain ⟨res, hstep, hres_ty⟩ := HLLC.type_safety hprog n ht
  cases HLLC.StepEval.deterministic hev hstep
  cases hres_ty with | val hv => exact hv

/-! ## 2. Value & Hole Evaluation Typing and Pure `StepEval` Bridges -/

theorem eqUpToRegions_of_badBorrowShrResTy_zero {v : Val} {ℓ : Loan} {τ_b τ_ref : Ty}
    (hz : v.badBorrowShrResTy ℓ τ_ref = 0)
    (hcon : v.containsBorrowShrResWithTy ℓ τ_b = Bool.true) :
    EqUpToRegions τ_b τ_ref := by
  induction v with
  | borrowShr ℓ' τ | borrowRes ℓ' τ =>
    simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at hcon
    rcases hcon with ⟨rfl, rfl⟩
    simp only [Val.badBorrowShrResTy, beq_self_eq_true, Bool.true_and] at hz
    exact Classical.byContradiction fun hnot => by simp [hnot] at hz
  | left u _ ih | right u _ ih | borrowMut _ u ih | loanShr _ u ih =>
    exact ih (by simpa [Val.badBorrowShrResTy] using hz) (by simpa [Val.containsBorrowShrResWithTy] using hcon)
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.badBorrowShrResTy] at hz
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at hcon
    rcases hcon with h₀ | h₁
    · exact ih₀ (by omega) h₀
    · exact ih₁ (by omega) h₁
  | lit _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [Val.containsBorrowShrResWithTy] at hcon

theorem eqUpToRegions_of_containsBorrowShrResWithTy {Ω : State} (hΩ : Ω.WF)
    {ℓ : Loan} {τ_b : Ty} {w : Val}
    (hbor : Ω.containsBorrowShrResWithTy ℓ τ_b)
    (hfind : Ω.findSharedLoanVal? ℓ = some w) :
    EqUpToRegions w.ty τ_b := by
  obtain ⟨τ_ref, hz_l, hz_b⟩ := hΩ.sharedLoansTyped ℓ
  have hw_ref : EqUpToRegions w.ty τ_ref := eqUpToRegions_of_findSharedLoanVal? hz_l hfind
  have hτ_ref : EqUpToRegions τ_b τ_ref := by
    rcases hbor with ⟨id, v, hg, hbv⟩ | ⟨A, hA, u, hu, hbu⟩
    · exact eqUpToRegions_of_badBorrowShrResTy_zero (hz_b.1 id v hg) hbv
    · have hAz : listSumCnt (Val.badBorrowShrResTy ℓ τ_ref) A.vals = 0 :=
        list_sum_eq_zero_iff.mp hz_b.2 _ (List.mem_map_of_mem hA)
      exact eqUpToRegions_of_badBorrowShrResTy_zero
        (list_sum_eq_zero_iff.mp hAz _ (List.mem_map_of_mem hu)) hbu
  exact hw_ref.trans hτ_ref.symm

theorem evalLit_valHasType (prog : HLLC.Prog) (l : Lit) :
    HLLC.ValHasType prog (.lit (evalLit l)) (eraseTySharp (Val.lit l).ty) := by
  cases l
  · exact .litBool _
  · exact .litInt _
  · exact .litUnit

theorem EnvState.SemWF.valHasType_of_evalVal {prog_hllc : HLLC.Prog} {S : EnvState}
    (hS : S.SemWF prog_hllc) {v : Val} {hv? : Option HLLC.Val} {hv : HLLC.Val}
    (hev : EvalVal S.Ω S.ρ v hv?) (hhv : hv? = some hv)
    (hsym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true → S.Ω.containsSymWithTy σ τ)
    (hbor : ∀ ℓ τ_b, v.containsBorrowShrResWithTy ℓ τ_b = Bool.true →
      ∀ w, S.Ω.findSharedLoanVal? ℓ = some w → EqUpToRegions w.ty τ_b) :
    HLLC.ValHasType [] hv (eraseTySharp v.ty) := by
  induction hev generalizing hv with
  | lit l => injection hhv with h; subst h; exact evalLit_valHasType [] l
  | sym σ τ =>
    obtain ⟨hv', hlook, hty⟩ := hS.sym_wt σ τ (hsym σ τ (by simp [Val.containsSymWithTy]))
    rw [hlook] at hhv; injection hhv with h; subst h; exact hty
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv
    exact .pair
      (ih₀ rfl (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
        (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
      (ih₁ rfl (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
        (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
  | @left _ τ hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv; exact .inl (ih rfl hsym hbor)
  | @right _ τ hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv; exact .inr (ih rfl hsym hbor)
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hhv hsym hbor
  | @borrowShr ℓ τ w _ hfind _ ih | @borrowRes ℓ τ w _ hfind _ ih =>
    have hcon_w : S.Ω.containsLoanShrWithVal ℓ w := State.findSharedLoanVal?_some_implies hfind
    have hw_ty : eraseTySharp w.ty = eraseTySharp τ :=
      eraseTySharp_eq_of_eqUpToRegions (hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy]) w hfind)
    dsimp only [Val.ty]
    exact hw_ty ▸ ih hhv
      (fun σ' τ' hs => by
        rcases hcon_w with ⟨id, z, hg, hls⟩ | ⟨A, hA, z, hz, hls⟩
        · exact .inl ⟨id, z, hg, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩
        · exact .inr ⟨A, hA, z, hz, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩)
      (fun ℓ' τ' hb w' hf' => eqUpToRegions_of_containsBorrowShrResWithTy hS.wf.wf_Ω
        (by rcases hcon_w with ⟨id, z, hg, hls⟩ | ⟨A, hA, z, hz, hls⟩
            · exact .inl ⟨id, z, hg, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩
            · exact .inr ⟨A, hA, z, hz, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩) hf')
  | bot _ | loanMut _ _ | ignored _ => cases hhv

theorem EnvState.SemWF.valHasType_of_evalValDefault {prog_hllc : HLLC.Prog} {S : EnvState}
    (hS : S.SemWF prog_hllc) {v : Val} {hv? : Option HLLC.Val} {hv : HLLC.Val}
    (hev : EvalValDefault S.Ω S.ρ v hv?) (hhv : hv? = some hv)
    (hsym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true → S.Ω.containsSymWithTy σ τ)
    (hbor : ∀ ℓ τ_b, v.containsBorrowShrResWithTy ℓ τ_b = Bool.true →
      ∀ w, S.Ω.findSharedLoanVal? ℓ = some w → EqUpToRegions w.ty τ_b) :
    HLLC.ValHasType [] hv (eraseTySharp v.ty) := by
  induction hev generalizing hv with
  | lit l => injection hhv with h; subst h; exact evalLit_valHasType [] l
  | sym σ τ =>
    obtain ⟨hv', hlook, hty⟩ := hS.sym_wt σ τ (hsym σ τ (by simp [Val.containsSymWithTy]))
    rw [hlook] at hhv; injection hhv with h; subst h; exact hty
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv
    exact .pair
      (ih₀ rfl (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
        (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
      (ih₁ rfl (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
        (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
  | @left _ τ hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv; exact .inl (ih rfl hsym hbor)
  | @right _ τ hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv; exact .inr (ih rfl hsym hbor)
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hhv hsym hbor
  | @borrowShr ℓ τ w _ hfind _ ih | @borrowRes ℓ τ w _ hfind _ ih =>
    have hcon_w : S.Ω.containsLoanShrWithVal ℓ w := State.findSharedLoanVal?_some_implies hfind
    have hw_ty : eraseTySharp w.ty = eraseTySharp τ :=
      eraseTySharp_eq_of_eqUpToRegions (hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy]) w hfind)
    dsimp only [Val.ty]
    exact hw_ty ▸ ih hhv
      (fun σ' τ' hs => by
        rcases hcon_w with ⟨id, z, hg, hls⟩ | ⟨A, hA, z, hz, hls⟩
        · exact .inl ⟨id, z, hg, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩
        · exact .inr ⟨A, hA, z, hz, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩)
      (fun ℓ' τ' hb w' hf' => eqUpToRegions_of_containsBorrowShrResWithTy hS.wf.wf_Ω
        (by rcases hcon_w with ⟨id, z, hg, hls⟩ | ⟨A, hA, z, hz, hls⟩
            · exact .inl ⟨id, z, hg, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩
            · exact .inr ⟨A, hA, z, hz, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩) hf')
  | bot τ | loanMut _ τ | ignored τ =>
    injection hhv with h; subst h; exact defaultHLLCVal_hasType [] τ

theorem EnvState.SemWF.valHasType_of_evalValWithPrev_noDeadLeaves {prog_hllc : HLLC.Prog} {S : EnvState}
    (hS : S.SemWF prog_hllc) {v : Val} {prev? hv? : Option HLLC.Val} {hv : HLLC.Val}
    (hev : EvalValWithPrev S.Ω S.ρ v prev? hv?) (hhv : hv? = some hv)
    (hnd : v.hasNoDeadLeaves = Bool.true)
    (hsym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true → S.Ω.containsSymWithTy σ τ)
    (hbor : ∀ ℓ τ_b, v.containsBorrowShrResWithTy ℓ τ_b = Bool.true →
      ∀ w, S.Ω.findSharedLoanVal? ℓ = some w → EqUpToRegions w.ty τ_b) :
    HLLC.ValHasType [] hv (eraseTySharp v.ty) := by
  induction hev generalizing hv with
  | lit l _ => injection hhv with h; subst h; exact evalLit_valHasType [] l
  | sym σ τ _ =>
    obtain ⟨hv', hlook, hty⟩ := hS.sym_wt σ τ (hsym σ τ (by simp [Val.containsSymWithTy]))
    rw [hlook] at hhv; injection hhv with h; subst h; exact hty
  | @pair _ _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    simp only [Val.hasNoDeadLeaves, Bool.and_eq_true] at hnd
    cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv
    exact .pair
      (ih₀ rfl hnd.1 (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
        (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
      (ih₁ rfl hnd.2 (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
        (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
  | @left _ τ _ hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv; exact .inl (ih rfl hnd hsym hbor)
  | @right _ τ _ hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv; exact .inr (ih rfl hnd hsym hbor)
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hhv hnd hsym hbor
  | @borrowShr ℓ τ _ w _ hfind hev_w | @borrowRes ℓ τ _ w _ hfind hev_w =>
    have hcon_w : S.Ω.containsLoanShrWithVal ℓ w := State.findSharedLoanVal?_some_implies hfind
    have hw_ty : eraseTySharp w.ty = eraseTySharp τ :=
      eraseTySharp_eq_of_eqUpToRegions (hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy]) w hfind)
    dsimp only [Val.ty]
    exact hw_ty ▸ hS.valHasType_of_evalVal hev_w hhv
      (fun σ' τ' hs => by
        rcases hcon_w with ⟨id, z, hg, hls⟩ | ⟨A, hA, z, hz, hls⟩
        · exact .inl ⟨id, z, hg, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩
        · exact .inr ⟨A, hA, z, hz, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩)
      (fun ℓ' τ' hb w' hf' => eqUpToRegions_of_containsBorrowShrResWithTy hS.wf.wf_Ω
        (by rcases hcon_w with ⟨id, z, hg, hls⟩ | ⟨A, hA, z, hz, hls⟩
            · exact .inl ⟨id, z, hg, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩
            · exact .inr ⟨A, hA, z, hz, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩) hf')
  | bot _ _ | loanMut _ _ _ | ignored _ _ => simp [Val.hasNoDeadLeaves] at hnd

theorem TranslateValHLLC.stepEval_of_evalValDefault (prog : HLLC.Prog) {Ω : State} {ρ : HLLCEnv}
    {v : Val} {e : HLLC.Expr} {hv? : Option HLLC.Val} {hv : HLLC.Val}
    (htr : TranslateValHLLC Ω v e) (hev : EvalValDefault Ω ρ v hv?) (hhv : hv? = some hv) :
    HLLC.StepEval prog 1 (e.substMany ρ) (.val hv) ∧ (∀ x, (e.substMany ρ).hasVar x = Bool.false) := by
  induction htr generalizing hv? hv with
  | lit l =>
    cases hev; injection hhv with h; subst h; rw [Expr.substMany_val]
    exact ⟨.val 0 _, fun _ => rfl⟩
  | sym σ τ =>
    cases hev
    rw [Expr.substMany_var, hhv]
    exact ⟨.val 0 _, fun _ => rfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases hev with
    | @pair _ _ hv₀? hv₁? g₀ g₁ =>
      cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hhv
      subst hhv
      obtain ⟨s₀, c₀⟩ := ih₀ g₀ rfl
      obtain ⟨s₁, c₁⟩ := ih₁ g₁ rfl
      rw [Expr.substMany_pair]
      exact ⟨.pairVal s₀ s₁, fun x => by simp [HLLC.Expr.hasVar, c₀ x, c₁ x]⟩
  | left _ _ ih =>
    cases hev with
    | @left _ _ hv₀? g₀ =>
      cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
      subst hhv; obtain ⟨s₀, c₀⟩ := ih g₀ rfl; rw [Expr.substMany_inl]
      exact ⟨.inlVal s₀, fun x => by simpa [HLLC.Expr.hasVar] using c₀ x⟩
  | right _ _ ih =>
    cases hev with
    | @right _ _ hv₀? g₀ =>
      cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
      subst hhv; obtain ⟨s₀, c₀⟩ := ih g₀ rfl; rw [Expr.substMany_inr]
      exact ⟨.inrVal s₀, fun x => by simpa [HLLC.Expr.hasVar] using c₀ x⟩
  | borrowMut _ _ ih => cases hev with | borrowMut _ g => exact ih g hhv
  | loanShr _ _ ih => cases hev with | loanShr _ g => exact ih g hhv
  | borrowShr _ hf _ ih =>
    cases hev with | borrowShr _ hf' g => rw [hf] at hf'; cases hf'; exact ih g hhv
  | borrowRes _ hf _ ih =>
    cases hev with | borrowRes _ hf' g => rw [hf] at hf'; cases hf'; exact ih g hhv
  | bot τ | loanMut _ τ | ignored τ =>
    cases hev; injection hhv with h; subst h; rw [Expr.substMany_val]
    exact ⟨.val 0 _, fun _ => rfl⟩

theorem holeToExprHLLC_stepEval_of_evalHolePrev? (prog : HLLC.Prog) {ρ : HLLCEnv}
    {h : Hole} {hv : HLLC.Val}
    (hep : evalHolePrev? ρ h = some hv) :
    ∃ e, holeToExprHLLC h = some e ∧
      HLLC.StepEval prog 1 (e.substMany ρ) (.val hv) ∧
      (∀ x, (e.substMany ρ).hasVar x = Bool.false) := by
  induction h generalizing hv with
  | id id =>
    simp only [evalHolePrev?] at hep
    refine ⟨.var (identToHLLC id), rfl, ?_, ?_⟩ <;> rw [Expr.substMany_var, hep]
    · exact .val 0 _
    · exact fun _ => rfl
  | abs _ _ => simp [evalHolePrev?] at hep
  | step h₀ δ ih =>
    cases δ <;> simp only [evalHolePrev?] at hep
    · cases hp : evalHolePrev? ρ h₀ with
      | none => simp [hp, fstHLLCOpt] at hep
      | some w =>
        rw [hp] at hep; cases w <;> simp only [fstHLLCOpt, reduceCtorEq, Option.some.injEq] at hep
        subst hep; obtain ⟨e₀, he₀, hs₀, hc₀⟩ := ih hp
        exact ⟨.fst e₀, by simp [holeToExprHLLC, he₀],
          by rw [Expr.substMany_fst]; exact .fstVal hs₀,
          fun x => by rw [Expr.substMany_fst]; simpa [HLLC.Expr.hasVar] using hc₀ x⟩
    · cases hp : evalHolePrev? ρ h₀ with
      | none => simp [hp, sndHLLCOpt] at hep
      | some w =>
        rw [hp] at hep; cases w <;> simp only [sndHLLCOpt, reduceCtorEq, Option.some.injEq] at hep
        subst hep; obtain ⟨e₀, he₀, hs₀, hc₀⟩ := ih hp
        exact ⟨.snd e₀, by simp [holeToExprHLLC, he₀],
          by rw [Expr.substMany_snd]; exact .sndVal hs₀,
          fun x => by rw [Expr.substMany_snd]; simpa [HLLC.Expr.hasVar] using hc₀ x⟩
    · cases hp : evalHolePrev? ρ h₀ with
      | none => simp [hp, inlPrevHLLCOpt] at hep
      | some w =>
        rw [hp] at hep; cases w <;> simp only [inlPrevHLLCOpt, reduceCtorEq, Option.some.injEq] at hep
        subst hep; obtain ⟨e₀, he₀, hs₀, hc₀⟩ := ih hp
        have htv : (HLLC.Expr.var (tmpVar 0)).substMany (ρ.erase (tmpVar 0)) = .var (tmpVar 0) := by
          rw [Expr.substMany_var, HLLCEnv.lookup?_erase]; simp
        refine ⟨.matchSum e₀ (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic,
          by simp [holeToExprHLLC, he₀], ?_, ?_⟩
        · rw [Expr.substMany_matchSum, htv, Expr.substMany_panic]
          exact .matchInl hs₀ (by simp only [HLLC.Expr.subst, beq_self_eq_true, ↓reduceIte]; exact .val 0 _)
        · intro x; rw [Expr.substMany_matchSum, htv, Expr.substMany_panic]
          by_cases hx : tmpVar 0 = x
          · subst hx; simp [HLLC.Expr.hasVar, hc₀]
          · simp [HLLC.Expr.hasVar, hc₀ x]
    · cases hp : evalHolePrev? ρ h₀ with
      | none => simp [hp, inrPrevHLLCOpt] at hep
      | some w =>
        rw [hp] at hep; cases w <;> simp only [inrPrevHLLCOpt, reduceCtorEq, Option.some.injEq] at hep
        subst hep; obtain ⟨e₀, he₀, hs₀, hc₀⟩ := ih hp
        have htv : (HLLC.Expr.var (tmpVar 0)).substMany (ρ.erase (tmpVar 0)) = .var (tmpVar 0) := by
          rw [Expr.substMany_var, HLLCEnv.lookup?_erase]; simp
        refine ⟨.matchSum e₀ (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)),
          by simp [holeToExprHLLC, he₀], ?_, ?_⟩
        · rw [Expr.substMany_matchSum, Expr.substMany_panic, htv]
          exact .matchInr hs₀ (by simp only [HLLC.Expr.subst, beq_self_eq_true, ↓reduceIte]; exact .val 0 _)
        · intro x; rw [Expr.substMany_matchSum, Expr.substMany_panic, htv]
          by_cases hx : tmpVar 0 = x
          · subst hx; simp [HLLC.Expr.hasVar, hc₀]
          · simp [HLLC.Expr.hasVar, hc₀ x]
    · obtain ⟨e₀, he₀, hs₀, hc₀⟩ := ih hep
      exact ⟨e₀, by simp [holeToExprHLLC, he₀], hs₀, hc₀⟩
    · obtain ⟨e₀, he₀, hs₀, hc₀⟩ := ih hep
      exact ⟨e₀, by simp [holeToExprHLLC, he₀], hs₀, hc₀⟩

theorem holeUpdateExprHLLC_stepEval_of_holeUpdateVal? {prog : HLLC.Prog} {n : Nat} {ρ : HLLCEnv}
    {h : Hole} {e_rhs : HLLC.Expr} {hv_rhs : HLLC.Val} {id_root : Ident} {hv_upd : HLLC.Val}
    (hn : 1 ≤ n)
    (hval : holeUpdateVal? ρ h hv_rhs = some (id_root, hv_upd))
    (hrhs : HLLC.StepEval prog n (e_rhs.substMany ρ) (.val hv_rhs)) :
    ∃ e_upd, holeUpdateExprHLLC h e_rhs = some (identToHLLC id_root, e_upd) ∧
      HLLC.StepEval prog n (e_upd.substMany ρ) (.val hv_upd) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction h generalizing e_rhs hv_rhs with
  | id x =>
    simp only [holeUpdateVal?, Option.some.injEq, Prod.mk.injEq] at hval
    rcases hval with ⟨rfl, rfl⟩
    exact ⟨e_rhs, rfl, hrhs⟩
  | abs _ _ => simp [holeUpdateVal?] at hval
  | step h₀ δ ih =>
    cases δ <;> simp only [holeUpdateVal?] at hval
    · cases hp : evalHolePrev? ρ h₀ with
      | none => simp [hp] at hval
      | some w =>
        rw [hp] at hval; cases w <;> simp only [reduceCtorEq] at hval
        obtain ⟨e₀, he₀, hs₀, _⟩ := holeToExprHLLC_stepEval_of_evalHolePrev? prog hp
        simp only [holeUpdateExprHLLC, he₀]
        refine ih hval ?_
        rw [Expr.substMany_pair, Expr.substMany_snd]
        exact .pairVal hrhs (.sndVal (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun))
    · cases hp : evalHolePrev? ρ h₀ with
      | none => simp [hp] at hval
      | some w =>
        rw [hp] at hval; cases w <;> simp only [reduceCtorEq] at hval
        obtain ⟨e₀, he₀, hs₀, _⟩ := holeToExprHLLC_stepEval_of_evalHolePrev? prog hp
        simp only [holeUpdateExprHLLC, he₀]
        refine ih hval ?_
        rw [Expr.substMany_pair, Expr.substMany_fst]
        exact .pairVal (.fstVal (HLLC.StepEval.mono_fuel (by omega) hs₀ nofun)) hrhs
    · exact ih hval (by rw [Expr.substMany_inl]; exact .inlVal hrhs)
    · exact ih hval (by rw [Expr.substMany_inr]; exact .inrVal hrhs)
    · exact ih hval hrhs
    · exact ih hval hrhs

private theorem lookup?_symVar_of_evalValWithPrev_stripLoans {Ω : State} {ρ : HLLCEnv}
    {v : Val} {prev? hv? : Option HLLC.Val} {σ : SymId} {τ : Ty}
    (hev : EvalValWithPrev Ω ρ v prev? hv?)
    (hstrip : v.stripLoans = .sym σ τ ∨ ∃ ℓ, v.stripLoans = .borrowMut ℓ (.sym σ τ)) :
    ρ.lookup? (symVar σ) = hv? := by
  induction v generalizing prev? hv? with
  | sym σ' τ' =>
    rcases hstrip with hs | ⟨_, hs⟩
    · simp only [Val.stripLoans, Val.sym.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
      cases hev; rfl
    · simp [Val.stripLoans] at hs
  | borrowMut ℓ' u _ =>
    rcases hstrip with hs | ⟨_, hs⟩
    · simp [Val.stripLoans] at hs
    · simp only [Val.stripLoans, Val.borrowMut.injEq] at hs; rcases hs with ⟨rfl, rfl⟩
      cases hev with | borrowMut _ g => cases g; rfl
  | loanShr _ u ih =>
    cases hev with | loanShr _ g => exact ih g (by simpa [Val.stripLoans] using hstrip)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | pair _ _ | left _ _ | right _ _ | ignored _ =>
    rcases hstrip with hs | ⟨_, hs⟩ <;> simp [Val.stripLoans] at hs

theorem HoleOrValToExprHLLC.stepEval_of_lookup (prog : HLLC.Prog) {S : EnvState}
    (hS : S.WF) {h : Hole} {v : Val} {e : HLLC.Expr} {hv? : Option HLLC.Val}
    (hnotInAbs : h.insideAbs = Bool.false)
    (hlook : S.Ω.lookup h = some v)
    (hnotRootBot : ∀ id, h = .id id → v.isBot = Bool.false)
    (htr : HoleOrValToExprHLLC S.Ω h v e)
    (heval : EvalHoleOrVal S.Ω S.ρ h v hv?) :
    ∃ hv, hv? = some hv ∧ HLLC.StepEval prog 1 (e.substMany S.ρ) (.val hv) ∧
      (∀ x, (e.substMany S.ρ).hasVar x = Bool.false) ∧
      EvalValWithPrev S.Ω S.ρ v (some hv) (some hv) := by
  obtain ⟨hv, hhv, hevp_hv⟩ := hS.evalHoleOrVal_not_insideAbs hnotInAbs hlook hnotRootBot heval
  subst hhv
  cases htr with
  | noneHole hnone htr_v =>
    cases heval with
    | someHole hs _ => rw [hs] at hnone; cases hnone
    | noneHole _ hevd =>
      obtain ⟨hs, hc⟩ := htr_v.stepEval_of_evalValDefault prog hevd rfl
      exact ⟨hv, rfl, hs, hc, hevp_hv⟩
  | someHole hsome =>
    cases heval with
    | noneHole hn _ => rw [hsome] at hn; cases hn
    | someHole _ hevp =>
      obtain ⟨hv', hep, hevp'⟩ := hS.evalHolePrev?_of_lookup hnotInAbs hlook hnotRootBot
      rw [hep] at hevp; cases hevp.det hevp'
      obtain ⟨e_h, he_h, hs_h, hc_h⟩ := holeToExprHLLC_stepEval_of_evalHolePrev? prog hep
      dsimp [holeToExprStateHLLC] at hsome; rw [hlook, Option.map_some] at hsome
      generalize hstrip : v.stripLoans = w at hsome
      cases w with
      | sym σ τ =>
        injection hsome with he; subst he
        have hlk := lookup?_symVar_of_evalValWithPrev_stripLoans hevp (.inl hstrip)
        rw [Expr.substMany_var, hlk]; exact ⟨hv, rfl, .val 0 _, fun _ => rfl, hevp_hv⟩
      | borrowMut ℓ' u =>
        cases u with
        | sym σ τ =>
          injection hsome with he; subst he
          have hlk := lookup?_symVar_of_evalValWithPrev_stripLoans hevp (.inr ⟨ℓ', hstrip⟩)
          rw [Expr.substMany_var, hlk]; exact ⟨hv, rfl, .val 0 _, fun _ => rfl, hevp_hv⟩
        | _ => rw [he_h] at hsome; injection hsome with he; subst he; exact ⟨hv, rfl, hs_h, hc_h, hevp_hv⟩
      | bot _ | loanMut _ _ => cases hsome
      | _ => rw [he_h] at hsome; injection hsome with he; subst he; exact ⟨hv, rfl, hs_h, hc_h, hevp_hv⟩

theorem HoleOrValToExprHLLC.stepEval_of_lookup_borrowMut (prog : HLLC.Prog) {S : EnvState}
    (hS : S.WF) {h : Hole} {ℓ₀ : Loan} {v : Val} {e : HLLC.Expr} {hv? : Option HLLC.Val}
    (hnotInAbs : h.insideAbs = Bool.false)
    (hlook : S.Ω.lookup h = some (.borrowMut ℓ₀ v))
    (htr : HoleOrValToExprHLLC S.Ω h v e)
    (heval : EvalHoleOrVal S.Ω S.ρ h v hv?) :
    ∃ hv, hv? = some hv ∧ HLLC.StepEval prog 1 (e.substMany S.ρ) (.val hv) ∧
      (∀ x, (e.substMany S.ρ).hasVar x = Bool.false) ∧
      EvalValWithPrev S.Ω S.ρ v (some hv) (some hv) := by
  obtain ⟨hv, hhv, hevp_hv⟩ := hS.evalHoleOrVal_borrowMut_not_insideAbs hnotInAbs hlook heval
  subst hhv
  cases htr with
  | noneHole hnone _ =>
    cases heval with
    | someHole hs _ => rw [hs] at hnone; cases hnone
    | noneHole _ _ =>
      obtain ⟨e_h, he_h⟩ := holeToExprHLLC_ne_none hnotInAbs
      dsimp [holeToExprStateHLLC] at hnone; rw [hlook, Option.map_some] at hnone
      cases v <;> simp [Val.stripLoans, he_h] at hnone
  | someHole hsome =>
    cases heval with
    | noneHole hn _ => rw [hsome] at hn; cases hn
    | someHole _ hevp =>
      obtain ⟨hv', hep, hevp'⟩ := hS.evalHolePrev?_of_lookup (h := .step h .borrowMut) (v := v)
        hnotInAbs (by simp [State.lookup, hlook]) (fun _ hc => by cases hc)
      change evalHolePrev? S.ρ h = some hv' at hep
      rw [hep] at hevp; cases hevp.det hevp'
      obtain ⟨e_h, he_h, hs_h, hc_h⟩ := holeToExprHLLC_stepEval_of_evalHolePrev? prog hep
      dsimp [holeToExprStateHLLC] at hsome; rw [hlook, Option.map_some] at hsome
      cases v with
      | sym σ τ =>
        injection hsome with he; subst he
        have hlk := lookup?_symVar_of_evalValWithPrev_stripLoans hevp (.inl rfl)
        rw [Expr.substMany_var, hlk]; exact ⟨hv, rfl, .val 0 _, fun _ => rfl, hevp_hv⟩
      | _ =>
        simp only [Val.stripLoans] at hsome; rw [he_h] at hsome
        injection hsome with he; subst he; exact ⟨hv, rfl, hs_h, hc_h, hevp_hv⟩

/-! ## 3. Closure Total Pure Evaluation & Typing (`ClosureSemWF` Constructors) -/

theorem HLLCEnv.lookup?_setList_of_not_mem (ρ : HLLCEnv) (bs : List (Var × HLLC.Val)) {x : Var}
    (hnot : x ∉ bs.map Prod.fst) : (ρ.setList bs).lookup? x = ρ.lookup? x := by
  induction bs generalizing ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    dsimp only [HLLCEnv.setList]
    rw [ih _ hnot.2, HLLCEnv.lookup?_set]; simp [hnot.1]

theorem HLLCEnv.lookup?_setList_zip_nodup (ρ : HLLCEnv) {xs : List Var} {vs : List HLLC.Val}
    (hnodup : xs.Nodup) {x : Var} {v : HLLC.Val} (hmem : (x, v) ∈ xs.zip vs) :
    (ρ.setList (xs.zip vs)).lookup? x = some v := by
  induction xs generalizing ρ vs with
  | nil => cases hmem
  | cons y ys ih =>
    cases vs with
    | nil => cases hmem
    | cons w ws =>
      rw [List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hmem with hEq | htl
      · injection hEq with hx hv; subst hx hv
        have hnot : x ∉ (ys.zip ws).map Prod.fst := fun hm => by
          obtain ⟨⟨x', _⟩, hmem', rfl⟩ := List.mem_map.mp hm
          exact hnodup.1 (List.of_mem_zip hmem').1
        dsimp only [List.zip_cons_cons, HLLCEnv.setList]
        rw [HLLCEnv.lookup?_setList_of_not_mem _ _ hnot, HLLCEnv.lookup?_set]; simp
      · exact ih (ρ.set y w) hnodup.2 htl

theorem lookupLoanExpr_stepEval {table : List ((Loan × HLLC.Ty) × HLLC.Expr)} {ρ : HLLCEnv}
    (htable : ∀ q e, (q, e) ∈ table →
      ∃ hv, HLLC.StepEval [] 1 (e.substMany ρ) (.val hv) ∧ HLLC.ValHasType [] hv q.2)
    (p : Loan × HLLC.Ty) :
    ∃ hv, HLLC.StepEval [] 1 ((lookupLoanExpr table p).substMany ρ) (.val hv) ∧
      HLLC.ValHasType [] hv p.2 := by
  unfold lookupLoanExpr
  induction table with
  | nil =>
    simp only [List.findSome?_nil, Expr.substMany_val]
    exact ⟨_, .val 0 _, defaultValOfHLLCTy_hasType [] p.2⟩
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    simp only [List.findSome?_cons]
    by_cases hqp : q == p
    · cases eq_of_beq hqp; simp only [beq_self_eq_true, ↓reduceIte]
      exact htable p e (.head _)
    · simp only [hqp, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q' e' hm => htable q' e' (.tail _ hm))

theorem lookupLoanVarExpr_stepEval {table : List ((Loan × HLLC.Ty) × Var)} {ρ : HLLCEnv}
    (htable : ∀ q x, (q, x) ∈ table → ∃ hv, ρ.lookup? x = some hv ∧ HLLC.ValHasType [] hv q.2)
    (p : Loan × HLLC.Ty) :
    ∃ hv, HLLC.StepEval [] 1 ((lookupLoanVarExpr table p).substMany ρ) (.val hv) ∧
      HLLC.ValHasType [] hv p.2 := by
  refine lookupLoanExpr_stepEval (fun q e hm => ?_) p
  obtain ⟨⟨q', x⟩, hm', hEq⟩ := List.mem_map.mp hm
  injection hEq with hq he; subst hq he
  obtain ⟨hv, hlk, hty⟩ := htable q' x hm'
  exact ⟨hv, by rw [Expr.substMany_var, hlk]; exact .val 0 _, hty⟩

theorem mkTupleExpr_stepEval_of_forall {α : Type _} (xs : List α) (f : α → HLLC.Expr)
    (g : α → HLLC.Ty) {ρ : HLLCEnv}
    (h : ∀ a ∈ xs, ∃ hv, HLLC.StepEval [] 1 ((f a).substMany ρ) (.val hv) ∧ HLLC.ValHasType [] hv (g a)) :
    ∃ vs, HLLC.StepEval [] 1 ((mkTupleExpr (xs.map f)).substMany ρ) (.val (mkTupleVal vs)) ∧
      List.Forall₂ (HLLC.ValHasType []) vs (xs.map g) := by
  rw [substMany_mkTupleExpr, List.map_map]
  suffices h₂ : ∃ vs, List.Forall₂ (fun e v => HLLC.StepEval [] 1 e (.val v))
      (xs.map ((fun x => x.substMany ρ) ∘ f)) vs ∧ List.Forall₂ (HLLC.ValHasType []) vs (xs.map g) by
    obtain ⟨vs, hs, ht⟩ := h₂
    exact ⟨vs, stepEval_mkTupleExpr hs, ht⟩
  induction xs with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons a rest ih =>
    obtain ⟨hv, hs_a, ht_a⟩ := h a (.head _)
    obtain ⟨vs, hs_r, ht_r⟩ := ih (fun x hx => h x (.tail _ hx))
    exact ⟨hv :: vs, .cons hs_a hs_r, .cons ht_a ht_r⟩

theorem ClosureSemWF.unit_lam (x : Var) : ClosureSemWF .unit .unit (.lam x (.val (.lit .unit))) :=
  ⟨⟨x, _, rfl⟩, fun arg _ =>
    ⟨.lit .unit, .val (.appVal (.val 1 _) (.val 1 _) (by simp [HLLC.Expr.subst]; exact .val 0 _)), .litUnit⟩⟩

theorem ClosureSemWF.id_lam (x : Var) (τ : HLLC.Ty) : ClosureSemWF τ τ (.lam x (.var x)) :=
  ⟨⟨x, _, rfl⟩, fun arg harg =>
    ⟨arg, .val (.appVal (.val 1 _) (.val 1 _) (by simp [HLLC.Expr.subst]; exact .val 0 _)), harg⟩⟩

theorem ClosureSemWF.of_letTuple_lam {loanTys : List HLLC.Ty} {τ_ret : HLLC.Ty}
    (hnofn : hllcTyHasNoFn τ_ret = Bool.true)
    (param : Var) (xs : List Var) (body : HLLC.Expr) (tmpBase : Nat)
    (hlen : xs.length = loanTys.length)
    (hxs : ∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j)
    (hbody_param : body.hasVar param = Bool.false)
    (hbody_tmp : ∀ j, tmpBase ≤ j → body.hasVar (tmpVar j) = Bool.false)
    (heval : ∀ lvs : List HLLC.Val, List.Forall₂ (HLLC.ValHasType []) lvs loanTys →
      ∃ out, EvalPureHLLC (body.substMany (HLLCEnv.setList [] (xs.zip lvs))) (some out) ∧
        HLLC.ValHasType [] out τ_ret) :
    ClosureSemWF (mkTupleTy loanTys) τ_ret (.lam param (letTuple xs (.var param) body tmpBase)) := by
  refine ⟨⟨param, _, rfl⟩, fun arg harg => ?_⟩
  obtain ⟨lvs, rfl, hlvs⟩ := exists_of_valHasType_mkTupleTy loanTys harg
  obtain ⟨out, hpure, hout_ty⟩ := heval lvs hlvs
  have hnolam := valHasType_hasNoLam_of_hasNoFn hout_ty hnofn
  have hlen_lvs : xs.length = lvs.length := hlen.trans hlvs.length_eq.symm
  have hsub_eq : (letTuple xs (.var param) body tmpBase).subst param (mkTupleVal lvs) =
      (letTuple xs (.var param) body tmpBase).substMany (HLLCEnv.set [] param (mkTupleVal lvs)) := rfl
  have heq₁ := EvalEquiv.substMany_letTuple (prog := []) xs lvs
    (e_tup := .var param) (body := body) (ρ := HLLCEnv.set [] param (mkTupleVal lvs)) (tmpBase := tmpBase)
    (by rw [Expr.substMany_var, HLLCEnv.lookup?_set]; simp; exact .val 0 _) hlen_lvs hxs hbody_tmp
  have heq₂ : body.substMany (HLLCEnv.setList (HLLCEnv.set [] param (mkTupleVal lvs)) (xs.zip lvs)) =
      body.substMany (HLLCEnv.setList [] (xs.zip lvs)) := by
    refine Expr.substMany_congr_lookup (fun y hy => HLLCEnv.lookup?_setList_congr ?_)
    have hyp : y ≠ param := fun h => by subst h; rw [hbody_param] at hy; cases hy
    rw [HLLCEnv.lookup?_set]; simp [hyp]
  rw [heq₂] at heq₁
  have hpure' := (heq₁.evalPureHLLC_some_iff_of_hasNoLam hnolam).mpr hpure
  cases hpure' with | @val m _ hstep =>
  rw [← hsub_eq] at hstep
  exact ⟨out, .val (.appVal (.val m _) (.val m _) hstep), hout_ty⟩

theorem substMany_letTuple_of_noTmpVars {ρ : HLLCEnv} (hno : ρ.NoTmpVars) :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat),
      (∀ x ∈ xs, ∃ j, x = tmpVar j) →
      (letTuple xs e_tup body tmpBase).substMany ρ =
        letTuple xs (e_tup.substMany ρ) (body.substMany ρ) tmpBase
  | [], e_tup, body, tmpBase, _ => by
    simp [letTuple, Expr.substMany_letIn, Expr.substMany_erase_tmpVar hno]
  | [x], e_tup, body, _, hxs => by
    obtain ⟨j, rfl⟩ := hxs x (.head _)
    simp [letTuple, Expr.substMany_letIn, Expr.substMany_erase_tmpVar hno]
  | x :: x₁ :: rx, e_tup, body, tmpBase, hxs => by
    obtain ⟨j, rfl⟩ := hxs x (.head _)
    dsimp [letTuple]
    rw [Expr.substMany_letIn, Expr.substMany_erase_tmpVar hno,
        Expr.substMany_letIn, Expr.substMany_erase_tmpVar hno,
        Expr.substMany_fst, Expr.substMany_var, hno tmpBase,
        substMany_letTuple_of_noTmpVars hno (x₁ :: rx) _ body (tmpBase + 1)
          (fun y hy => hxs y (.tail _ hy)),
        Expr.substMany_snd, Expr.substMany_var, hno tmpBase]

theorem substMany_lookupLoanExpr_eq {table : List ((Loan × HLLC.Ty) × HLLC.Expr)} {ρ : HLLCEnv}
    (ht : ∀ q e, (q, e) ∈ table → e.substMany ρ = e) (p : Loan × HLLC.Ty) :
    (lookupLoanExpr table p).substMany ρ = lookupLoanExpr table p := by
  unfold lookupLoanExpr
  induction table with
  | nil => simp [Expr.substMany_val]
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    simp only [List.findSome?_cons]
    by_cases hqp : (q == p) = Bool.true
    · simp only [hqp, ↓reduceIte]; exact ht q e (.head _)
    · simp only [Bool.not_eq_true] at hqp
      simp only [hqp, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q' e' hm => ht q' e' (.tail _ hm))

theorem hasVar_lookupLoanExpr_false {table : List ((Loan × HLLC.Ty) × HLLC.Expr)} {x : Var}
    (ht : ∀ q e, (q, e) ∈ table → e.hasVar x = Bool.false) (p : Loan × HLLC.Ty) :
    (lookupLoanExpr table p).hasVar x = Bool.false := by
  unfold lookupLoanExpr
  induction table with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩
    simp only [List.findSome?_cons]
    by_cases hqp : (q == p) = Bool.true
    · simp only [hqp, ↓reduceIte]; exact ht q e (.head _)
    · simp only [Bool.not_eq_true] at hqp
      simp only [hqp, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q' e' hm => ht q' e' (.tail _ hm))

theorem hasVar_mkTupleExpr_false {es : List HLLC.Expr} {x : Var}
    (h : ∀ e ∈ es, e.hasVar x = Bool.false) :
    (mkTupleExpr es).hasVar x = Bool.false := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases rest with
    | nil => exact h e (.head _)
    | cons e₁ r => simp [mkTupleExpr, HLLC.Expr.hasVar, h e (.head _), ih (fun u hu => h u (.tail _ hu))]

theorem nodup_map_tmpVar_range (base n : Nat) :
    ((List.range n).map (fun j => tmpVar (base + j))).Nodup := by
  induction n generalizing base with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.nodup_cons]
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨i, _, hEq⟩ := List.mem_map.mp hm
      simp only [Function.comp_apply] at hEq
      have hnum := tmpVar_inj.mp hEq
      omega
    · have heq : ((fun j => tmpVar (base + j)) ∘ Nat.succ) = (fun j => tmpVar (base + 1 + j)) := by
        funext j; exact congrArg tmpVar (by omega)
      rw [heq]; exact ih (base + 1)

theorem zip_loanVars_htable {loans : List (Loan × HLLC.Ty)} {xs : List Var}
    {lvs : List HLLC.Val} (ρ : HLLCEnv)
    (hnodup : xs.Nodup) (hlen : xs.length = loans.length)
    (hlvs : List.Forall₂ (HLLC.ValHasType []) lvs (loans.map Prod.snd)) :
    ∀ q x, (q, x) ∈ loans.zip xs →
      ∃ w, (ρ.setList (xs.zip lvs)).lookup? x = some w ∧ HLLC.ValHasType [] w q.2 := by
  induction loans generalizing xs lvs ρ with
  | nil => intro _ _ hm; cases hm
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons y ys =>
      cases hlvs with
      | cons hw hlvs_tl =>
        have hnodup' := hnodup
        rw [List.nodup_cons] at hnodup
        intro q x hm
        rcases List.mem_cons.mp hm with hEq | htl
        · injection hEq with hq hx; subst hq hx
          exact ⟨_, HLLCEnv.lookup?_setList_zip_nodup ρ hnodup' (.head _), hw⟩
        · exact ih (ρ.set y _) hnodup.2 (Nat.succ.inj hlen) hlvs_tl q x htl

theorem ClosureSemWF.evalPure_app_expr {τ_arg τ_ret : HLLC.Ty} {f arg : HLLC.Val}
    {e : HLLC.Expr} {m : Nat}
    (hf : ClosureSemWF τ_arg τ_ret f)
    (he : HLLC.StepEval [] m e (.val arg))
    (harg : HLLC.ValHasType [] arg τ_arg) :
    ∃ out, EvalPureHLLC (.app (.val f) e) (some out) ∧ HLLC.ValHasType [] out τ_ret := by
  obtain ⟨⟨px, bx, rfl⟩, hf_tot⟩ := hf
  obtain ⟨out, hpure_out, hout_ty⟩ := hf_tot arg harg
  cases hpure_out with | val hs_app =>
  cases hs_app with
  | appVal hs_fn hs_arg hs_body =>
    cases hs_fn; cases hs_arg
    have ⟨nf, hs_b⟩ : ∃ nf, HLLC.StepEval [] nf (bx.subst px arg) (.val out) := ⟨_, hs_body⟩
    exact ⟨out, .val (.appVal (n := m + nf) (.val _ _)
      (HLLC.StepEval.mono_fuel (by omega) he nofun)
      (HLLC.StepEval.mono_fuel (by omega) hs_b nofun)), hout_ty⟩
  | appAbortFn hs_fn hab => cases hs_fn; cases hab
  | appAbortArg _ hs_arg hab => cases hs_arg; cases hab

theorem mkReorgEndMutClosureBody_closureSemWF {absId : AbsId} {A A' : RegionAbs} {ℓ : Loan} {τ : Ty}
    {hv : HLLC.Val} {ρ : HLLCEnv} {f_A : HLLC.Val} {τ_ret : HLLC.Ty}
    (hnofn : hllcTyHasNoFn τ_ret = Bool.true)
    (hno : ρ.NoTmpVars)
    (hlook : ρ.lookup? (backVar absId) = some f_A)
    (hf : ClosureSemWF (mkTupleTy A.loanMutTys) τ_ret f_A)
    (hhv : HLLC.ValHasType [] hv (eraseTySharp τ)) :
    ClosureSemWF (mkTupleTy A'.loanMutTys) τ_ret
      (.lam (tmpVar 0) ((mkReorgEndMutClosureBody absId A A' ℓ τ (.val hv)).substMany ρ)) := by
  let m' := A'.numLoansMut
  let remVars := (List.range m').map (fun j => tmpVar (1 + j))
  let remTable := (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, HLLC.Expr.var x))
  let fullTable := ((ℓ, eraseTySharp τ), HLLC.Expr.val hv) :: remTable
  let fullArgs := A.loansMutTyped.map (lookupLoanExpr fullTable)
  have hrem_tmp : ∀ x ∈ remVars, ∃ j, x = tmpVar j := fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + j, rfl⟩
  have hft_sub : ∀ q e, (q, e) ∈ fullTable → e.substMany ρ = e := by
    intro q e hm; rcases List.mem_cons.mp hm with hEq | htl
    · injection hEq with _ he; subst he; exact Expr.substMany_val hv ρ
    · obtain ⟨⟨_, x⟩, hxz, hEq⟩ := List.mem_map.mp htl; injection hEq with _ he; subst he
      obtain ⟨j, rfl⟩ := hrem_tmp x (List.of_mem_zip hxz).2
      rw [Expr.substMany_var, hno j]
  have hbody_eq : (mkReorgEndMutClosureBody absId A A' ℓ τ (.val hv)).substMany ρ =
      letTuple remVars (.var (tmpVar 0)) (.app (.val f_A) (mkTupleExpr fullArgs)) (1 + m') := by
    unfold mkReorgEndMutClosureBody
    rw [substMany_letTuple_of_noTmpVars hno remVars _ _ (1 + m') hrem_tmp,
        Expr.substMany_var, hno 0, Expr.substMany_app, Expr.substMany_var, hlook,
        substMany_mkTupleExpr, List.map_map]
    congr 2; congr 1
    exact List.map_congr_left (fun p _ => substMany_lookupLoanExpr_eq hft_sub p)
  rw [hbody_eq]
  have hft_notmp : ∀ idx, (idx = 0 ∨ 1 + m' ≤ idx) → ∀ q e, (q, e) ∈ fullTable → e.hasVar (tmpVar idx) = Bool.false := by
    intro idx hidx q e hm; rcases List.mem_cons.mp hm with hEq | htl
    · injection hEq with _ he; subst he; rfl
    · obtain ⟨⟨_, x⟩, hxz, hEq⟩ := List.mem_map.mp htl; injection hEq with _ he; subst he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2
      have hlt := List.mem_range.mp hj
      exact beq_false_of_ne (fun hE => by have := tmpVar_inj.mp hE; omega)
  refine ClosureSemWF.of_letTuple_lam hnofn (tmpVar 0) remVars _ (1 + m')
    (by simp [remVars, m'])
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (by simp only [HLLC.Expr.hasVar, Bool.false_or]; exact hasVar_mkTupleExpr_false (fun e he => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanExpr_false (hft_notmp 0 (.inl rfl)) p))
    (fun j hj => by simp only [HLLC.Expr.hasVar, Bool.false_or]; exact hasVar_mkTupleExpr_false (fun e he => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanExpr_false (hft_notmp j (.inr hj)) p))
    (fun lvs hlvs => ?_)
  let ρ_in := HLLCEnv.setList [] (remVars.zip lvs)
  have hzt := zip_loanVars_htable [] (nodup_map_tmpVar_range 1 m') (by simp [m']) hlvs
  have hft_ev : ∀ q e, (q, e) ∈ fullTable → ∃ w, HLLC.StepEval [] 1 (e.substMany ρ_in) (.val w) ∧ HLLC.ValHasType [] w q.2 := by
    intro q e hm; rcases List.mem_cons.mp hm with hEq | htl
    · injection hEq with hq he; subst hq he; rw [Expr.substMany_val]; exact ⟨hv, .val 0 _, hhv⟩
    · obtain ⟨⟨q', x⟩, hxz, hEq⟩ := List.mem_map.mp htl; injection hEq with hq he; subst hq he
      obtain ⟨w, hlk, hw⟩ := hzt q' x hxz
      exact ⟨w, by rw [Expr.substMany_var, hlk]; exact .val 0 _, hw⟩
  obtain ⟨vs, hs_tup, hvs_ty⟩ := mkTupleExpr_stepEval_of_forall A.loansMutTyped (lookupLoanExpr fullTable) Prod.snd
    (fun p _ => lookupLoanExpr_stepEval hft_ev p)
  rw [Expr.substMany_app, Expr.substMany_val]
  exact hf.evalPure_app_expr hs_tup (valHasType_mkTupleVal hvs_ty)

theorem hasVar_letTuple_false {z : Var} :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat),
      e_tup.hasVar z = Bool.false → body.hasVar z = Bool.false →
      (letTuple xs e_tup body tmpBase).hasVar z = Bool.false
  | [], e_tup, body, tmpBase, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | [x], e_tup, body, _, he, hb => by simp [letTuple, HLLC.Expr.hasVar, he, hb]
  | x :: x₁ :: rx, e_tup, body, tmpBase, he, hb => by
    dsimp [letTuple]; simp only [HLLC.Expr.hasVar, he, Bool.false_or]
    by_cases htz : (tmpVar tmpBase != z) = Bool.true
    · have htz_eq : (tmpVar tmpBase == z) = Bool.false := by simpa [bne] using htz
      simp only [htz, Bool.true_and, htz_eq, Bool.false_or]
      rw [hasVar_letTuple_false (x₁ :: rx) _ body (tmpBase + 1) (by simp [HLLC.Expr.hasVar, htz_eq]) hb]
      simp
    · simp only [Bool.not_eq_true] at htz; simp [htz]

theorem hasVar_lookupLoanVarExpr_false {table : List ((Loan × HLLC.Ty) × Var)} {z : Var}
    (ht : ∀ q x, (q, x) ∈ table → x ≠ z) (p : Loan × HLLC.Ty) :
    (lookupLoanVarExpr table p).hasVar z = Bool.false := by
  refine hasVar_lookupLoanExpr_false (fun q e hm => ?_) p
  obtain ⟨⟨q', x⟩, hm', hEq⟩ := List.mem_map.mp hm; injection hEq with hq he; subst hq he
  exact beq_false_of_ne (ht q' x hm')

theorem substMany_lookupLoanVarExpr_of_noTmpVars {table : List ((Loan × HLLC.Ty) × Var)} {ρ : HLLCEnv}
    (hno : ρ.NoTmpVars) (ht : ∀ q x, (q, x) ∈ table → ∃ j, x = tmpVar j) (p : Loan × HLLC.Ty) :
    (lookupLoanVarExpr table p).substMany ρ = lookupLoanVarExpr table p := by
  refine substMany_lookupLoanExpr_eq (fun q e hm => ?_) p
  obtain ⟨⟨q', x⟩, hm', hEq⟩ := List.mem_map.mp hm; injection hEq with hq he; subst hq he
  obtain ⟨j, rfl⟩ := ht q' x hm'; rw [Expr.substMany_var, hno j]

theorem evalPure_substMany_letTuple {xs : List Var} {loanTys : List HLLC.Ty} {τ_ret : HLLC.Ty}
    {e_tup body : HLLC.Expr} {ρ : HLLCEnv} {tmpBase : Nat}
    (hnofn : hllcTyHasNoFn τ_ret = Bool.true)
    (hlen : xs.length = loanTys.length)
    (hxs : ∀ x ∈ xs, ∀ j, tmpBase ≤ j → x ≠ tmpVar j)
    (hbody_tmp : ∀ j, tmpBase ≤ j → body.hasVar (tmpVar j) = Bool.false)
    (htup : ∃ lvs, EvalPureHLLC (e_tup.substMany ρ) (some (mkTupleVal lvs)) ∧
      List.Forall₂ (HLLC.ValHasType []) lvs loanTys)
    (hbody : ∀ lvs, List.Forall₂ (HLLC.ValHasType []) lvs loanTys →
      ∃ out, EvalPureHLLC (body.substMany (ρ.setList (xs.zip lvs))) (some out) ∧
        HLLC.ValHasType [] out τ_ret) :
    ∃ out, EvalPureHLLC ((letTuple xs e_tup body tmpBase).substMany ρ) (some out) ∧
      HLLC.ValHasType [] out τ_ret := by
  obtain ⟨lvs, ⟨hs_tup⟩, hlvs⟩ := htup
  obtain ⟨out, hpure_b, hout_ty⟩ := hbody lvs hlvs
  have hnolam := valHasType_hasNoLam_of_hasNoFn hout_ty hnofn
  have heq := EvalEquiv.substMany_letTuple (prog := []) xs lvs hs_tup (hlen.trans hlvs.length_eq.symm) hxs hbody_tmp
  exact ⟨out, (heq.evalPureHLLC_some_iff_of_hasNoLam hnolam).mpr hpure_b, hout_ty⟩

theorem activeBorrowsMutTyped_hasNoFn (v : Val) {p : Loan × HLLC.Ty}
    (hp : p ∈ v.activeBorrowsMutTyped) : hllcTyHasNoFn p.2 = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => cases hp
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih hp
  | pair _ _ ihl ihr =>
    rcases List.mem_append.mp hp with hl | hr
    · exact ihl hl
    · exact ihr hr
  | borrowMut _ w =>
    simp only [Val.activeBorrowsMutTyped, List.mem_singleton] at hp; subst hp
    exact eraseTySharp_hasNoFn w.ty

theorem borrowMutTys_hasNoFn (A : RegionAbs) :
    hllcTyHasNoFn (mkTupleTy A.borrowMutTys) = Bool.true := by
  refine mkTupleTy_hasNoFn (fun τ hτ => ?_)
  obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hτ
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hm
  exact activeBorrowsMutTyped_hasNoFn v hv

theorem applyAbsPermHLLC_closureSemWF {A : RegionAbs} {vals' : List Val} {ρ : HLLCEnv} {f_A : HLLC.Val}
    (hno : ρ.NoTmpVars) (hlook : ρ.lookup? (backVar A.absId) = some f_A)
    (hf : ClosureSemWF (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys) f_A) :
    let A' : RegionAbs := { A with vals := vals' }
    ∃ f', (applyAbsPermHLLC A vals' ρ).lookup? (backVar A.absId) = some f' ∧
      ClosureSemWF (mkTupleTy A'.loanMutTys) (mkTupleTy A'.borrowMutTys) f' := by
  intro A'
  let m' := A'.loansMutTyped.length; let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let inTable' := A'.loansMutTyped.zip inVars'; let outTable := A.borrowsMutTyped.zip outVars
  let argsForA := A.loansMutTyped.map (lookupLoanVarExpr inTable')
  let outExprs' := A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)
  let tmpScratch := 1 + m' + n + 1
  let body := letTuple inVars' (.var (tmpVar 0))
    (letTuple outVars (.app (.var (backVar A.absId)) (mkTupleExpr argsForA))
      (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch
  refine ⟨.lam (tmpVar 0) (body.substMany ρ),
    by dsimp only [applyAbsPermHLLC]; rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ?_⟩
  have hin_tmp : ∀ x ∈ inVars', ∃ j, x = tmpVar j := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + i, rfl⟩
  have hout_tmp : ∀ x ∈ outVars, ∃ j, x = tmpVar j := fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m' + i, rfl⟩
  have hin_ne : ∀ idx, (idx = 0 ∨ tmpScratch ≤ idx) → ∀ q x, (q, x) ∈ inTable' → x ≠ tmpVar idx := fun idx hidx _ x hxz hE => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega
  have hout_ne : ∀ idx, (idx = 0 ∨ tmpScratch ≤ idx) → ∀ q x, (q, x) ∈ outTable → x ≠ tmpVar idx := fun idx hidx _ x hxz hE => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega
  have hargs_sub : (mkTupleExpr argsForA).substMany ρ = mkTupleExpr argsForA := by
    rw [substMany_mkTupleExpr, List.map_map]; congr 1
    exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun _ x hxz => hin_tmp x (List.of_mem_zip hxz).2) p)
  have hout_sub : (mkTupleExpr outExprs').substMany ρ = mkTupleExpr outExprs' := by
    rw [substMany_mkTupleExpr, List.map_map]; congr 1
    exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun _ x hxz => hout_tmp x (List.of_mem_zip hxz).2) p)
  have hsub : (letTuple inVars' (.var (tmpVar 0)) (letTuple outVars (.app (.var (backVar A.absId)) (mkTupleExpr argsForA))
      (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch).substMany ρ =
      letTuple inVars' (.var (tmpVar 0)) (letTuple outVars (.app (.val f_A) (mkTupleExpr argsForA))
      (mkTupleExpr outExprs') (tmpScratch + inVars'.length)) tmpScratch := by
    rw [substMany_letTuple_of_noTmpVars hno inVars' _ _ tmpScratch hin_tmp, Expr.substMany_var, hno 0,
        substMany_letTuple_of_noTmpVars hno outVars _ _ _ hout_tmp, Expr.substMany_app, Expr.substMany_var, hlook,
        hargs_sub, hout_sub]
  rw [hsub]
  have hnofn' := borrowMutTys_hasNoFn A'
  refine ClosureSemWF.of_letTuple_lam hnofn' (tmpVar 0) inVars' _ tmpScratch
    (by simp [inVars', m', RegionAbs.loanMutTys])
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (hasVar_letTuple_false _ _ _ _ (by simp only [HLLC.Expr.hasVar, Bool.false_or]; exact hasVar_mkTupleExpr_false (fun e he => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (hin_ne 0 (.inl rfl)) p))
      (hasVar_mkTupleExpr_false (fun e he => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (hout_ne 0 (.inl rfl)) p)))
    (fun j hj => hasVar_letTuple_false _ _ _ _ (by simp only [HLLC.Expr.hasVar, Bool.false_or]; exact hasVar_mkTupleExpr_false (fun e he => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (hin_ne j (.inr hj)) p))
      (hasVar_mkTupleExpr_false (fun e he => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (hout_ne j (.inr hj)) p)))
    (fun lvs hlvs => ?_)
  let ρ_in := HLLCEnv.setList [] (inVars'.zip lvs)
  have hzt_in := zip_loanVars_htable [] (nodup_map_tmpVar_range 1 m') (by simp [m']) hlvs
  obtain ⟨vs_arg, hs_arg, hvs_arg⟩ := mkTupleExpr_stepEval_of_forall A.loansMutTyped (lookupLoanVarExpr inTable') Prod.snd
    (fun p _ => lookupLoanVarExpr_stepEval hzt_in p)
  obtain ⟨out_A, hpure_A, hout_A_ty⟩ := hf.evalPure_app_expr hs_arg (valHasType_mkTupleVal hvs_arg)
  obtain ⟨bvs, rfl, hbvs⟩ := exists_of_valHasType_mkTupleTy A.borrowMutTys hout_A_ty
  refine evalPure_substMany_letTuple hnofn' (by simp [outVars, n, RegionAbs.borrowMutTys])
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (fun j hj => hasVar_mkTupleExpr_false (fun e he => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (hout_ne j (.inr (by omega))) p))
    ⟨bvs, by rw [Expr.substMany_app, Expr.substMany_val]; exact hpure_A, hbvs⟩ (fun bvs' hbvs' => ?_)
  have hzt_out := zip_loanVars_htable ρ_in (nodup_map_tmpVar_range (1 + m') n) (by simp [n]) hbvs'
  obtain ⟨vs_out, hs_out, hvs_out⟩ := mkTupleExpr_stepEval_of_forall A'.borrowsMutTyped (lookupLoanVarExpr outTable) Prod.snd
    (fun p _ => lookupLoanVarExpr_stepEval hzt_out p)
  exact ⟨mkTupleVal vs_out, .val hs_out, valHasType_mkTupleVal hvs_out⟩

theorem applyMergeAbsHLLC_closureSemWF {A₀ A₁ A : RegionAbs} {ρ : HLLCEnv} {f₀ f₁ : HLLC.Val}
    (hno : ρ.NoTmpVars)
    (hlk₀ : ρ.lookup? (backVar A₀.absId) = some f₀)
    (hlk₁ : ρ.lookup? (backVar A₁.absId) = some f₁)
    (hf₀ : ClosureSemWF (mkTupleTy A₀.loanMutTys) (mkTupleTy A₀.borrowMutTys) f₀)
    (hf₁ : ClosureSemWF (mkTupleTy A₁.loanMutTys) (mkTupleTy A₁.borrowMutTys) f₁) :
    ∃ f_m, (applyMergeAbsHLLC A₀ A₁ A ρ).lookup? (backVar A.absId) = some f_m ∧
      ClosureSemWF (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys) f_m := by
  let m := A.numLoansMut; let m₁ := A₁.numLoansMut
  let n₀ := A₀.numBorrowsMut; let n₁ := A₁.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let inTable := A.loansMutTyped.zip inVars
  let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
  let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
  let argsFor₁ := A₁.loansMutTyped.map (lookupLoanVarExpr inTable)
  let argsFor₀ := A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))
  let mergedOutExprs := A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  let body := letTuple inVars (.var (tmpVar 0))
    (letTuple outVars₁ (.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁))
      (letTuple outVars₀ (.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀))
        (mkTupleExpr mergedOutExprs) (tmpScratch + inVars.length + outVars₁.length))
      (tmpScratch + inVars.length)) tmpScratch
  refine ⟨.lam (tmpVar 0) (body.substMany ρ),
    by dsimp only [applyMergeAbsHLLC]; rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ?_⟩
  have hin_rng : ∀ q x, (q, x) ∈ inTable → ∃ k, 1 ≤ k ∧ k < 1 + m ∧ x = tmpVar k := fun _ x hxz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; exact ⟨1 + i, by omega, by omega, rfl⟩
  have ho₁_rng : ∀ q x, (q, x) ∈ outTable₁ → ∃ k, 1 + m ≤ k ∧ k < 1 + m + n₁ ∧ x = tmpVar k := fun _ x hxz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; exact ⟨1 + m + i, by omega, by omega, rfl⟩
  have ho₀_rng : ∀ q x, (q, x) ∈ outTable₀ → ∃ k, 1 + m + n₁ ≤ k ∧ k < 1 + m + n₁ + n₀ ∧ x = tmpVar k := fun _ x hxz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; exact ⟨1 + m + n₁ + i, by omega, by omega, rfl⟩
  have ha₁_sub : (mkTupleExpr argsFor₁).substMany ρ = mkTupleExpr argsFor₁ := by
    rw [substMany_mkTupleExpr, List.map_map]; congr 1
    exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun q x h => by obtain ⟨k, _, _, hk⟩ := hin_rng q x h; exact ⟨k, hk⟩) p)
  have ha₀_sub : (mkTupleExpr argsFor₀).substMany ρ = mkTupleExpr argsFor₀ := by
    rw [substMany_mkTupleExpr, List.map_map]; congr 1
    exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun q x h => by
      rcases List.mem_append.mp h with h₁ | hi
      · obtain ⟨k, _, _, hk⟩ := ho₁_rng q x h₁; exact ⟨k, hk⟩
      · obtain ⟨k, _, _, hk⟩ := hin_rng q x hi; exact ⟨k, hk⟩) p)
  have hm_sub : (mkTupleExpr mergedOutExprs).substMany ρ = mkTupleExpr mergedOutExprs := by
    rw [substMany_mkTupleExpr, List.map_map]; congr 1
    exact List.map_congr_left (fun p _ => substMany_lookupLoanVarExpr_of_noTmpVars hno (fun q x h => by
      rcases List.mem_append.mp h with h₀ | h₁
      · obtain ⟨k, _, _, hk⟩ := ho₀_rng q x h₀; exact ⟨k, hk⟩
      · obtain ⟨k, _, _, hk⟩ := ho₁_rng q x h₁; exact ⟨k, hk⟩) p)
  have hsub : body.substMany ρ = letTuple inVars (.var (tmpVar 0))
      (letTuple outVars₁ (.app (.val f₁) (mkTupleExpr argsFor₁))
        (letTuple outVars₀ (.app (.val f₀) (mkTupleExpr argsFor₀))
          (mkTupleExpr mergedOutExprs) (tmpScratch + inVars.length + outVars₁.length))
        (tmpScratch + inVars.length)) tmpScratch := by
    dsimp only [body]
    rw [substMany_letTuple_of_noTmpVars hno inVars _ _ _ (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + i, rfl⟩),
        Expr.substMany_var, hno 0,
        substMany_letTuple_of_noTmpVars hno outVars₁ _ _ _ (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m + i, rfl⟩),
        Expr.substMany_app, Expr.substMany_var, hlk₁, ha₁_sub,
        substMany_letTuple_of_noTmpVars hno outVars₀ _ _ _ (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + m + n₁ + i, rfl⟩),
        Expr.substMany_app, Expr.substMany_var, hlk₀, ha₀_sub, hm_sub]
  rw [hsub]
  have hnofn := borrowMutTys_hasNoFn A
  have h_hv : ∀ idx, (idx = 0 ∨ tmpScratch ≤ idx) →
      (mkTupleExpr argsFor₁).hasVar (tmpVar idx) = Bool.false ∧
      (mkTupleExpr argsFor₀).hasVar (tmpVar idx) = Bool.false ∧
      (mkTupleExpr mergedOutExprs).hasVar (tmpVar idx) = Bool.false := fun idx hidx => by
    refine ⟨hasVar_mkTupleExpr_false (fun e he => ?_), hasVar_mkTupleExpr_false (fun e he => ?_), hasVar_mkTupleExpr_false (fun e he => ?_)⟩
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (fun q x h hE => by obtain ⟨k, _, _, rfl⟩ := hin_rng q x h; have := tmpVar_inj.mp hE; omega) p
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (fun q x h hE => by
        rcases List.mem_append.mp h with h₁ | hi
        · obtain ⟨k, _, _, rfl⟩ := ho₁_rng q x h₁; have := tmpVar_inj.mp hE; omega
        · obtain ⟨k, _, _, rfl⟩ := hin_rng q x hi; have := tmpVar_inj.mp hE; omega) p
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; exact hasVar_lookupLoanVarExpr_false (fun q x h hE => by
        rcases List.mem_append.mp h with h₀ | h₁
        · obtain ⟨k, _, _, rfl⟩ := ho₀_rng q x h₀; have := tmpVar_inj.mp hE; omega
        · obtain ⟨k, _, _, rfl⟩ := ho₁_rng q x h₁; have := tmpVar_inj.mp hE; omega) p
  refine ClosureSemWF.of_letTuple_lam hnofn (tmpVar 0) inVars _ tmpScratch (by simp [inVars, m])
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (by obtain ⟨h₁, h₀, hm'⟩ := h_hv 0 (.inl rfl)
        exact hasVar_letTuple_false _ _ _ _ (by simp [HLLC.Expr.hasVar, h₁]) (hasVar_letTuple_false _ _ _ _ (by simp [HLLC.Expr.hasVar, h₀]) hm'))
    (fun j hj => by obtain ⟨h₁, h₀, hm'⟩ := h_hv j (.inr hj)
                    exact hasVar_letTuple_false _ _ _ _ (by simp [HLLC.Expr.hasVar, h₁]) (hasVar_letTuple_false _ _ _ _ (by simp [HLLC.Expr.hasVar, h₀]) hm'))
    (fun lvs hlvs => ?_)
  let ρ_in := HLLCEnv.setList [] (inVars.zip lvs)
  have hzt_in := zip_loanVars_htable [] (nodup_map_tmpVar_range 1 m) (by simp [m]) hlvs
  obtain ⟨vs₁, hs₁, hvs₁⟩ := mkTupleExpr_stepEval_of_forall A₁.loansMutTyped (lookupLoanVarExpr inTable) Prod.snd (fun p _ => lookupLoanVarExpr_stepEval hzt_in p)
  obtain ⟨out₁, hp₁, hout₁_ty⟩ := hf₁.evalPure_app_expr hs₁ (valHasType_mkTupleVal hvs₁)
  obtain ⟨bvs₁_init, rfl, hbvs₁_init⟩ := exists_of_valHasType_mkTupleTy A₁.borrowMutTys hout₁_ty
  refine evalPure_substMany_letTuple hnofn (by simp [outVars₁, n₁])
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (fun j hj => by obtain ⟨_, h₀, hm'⟩ := h_hv j (.inr (by omega)); exact hasVar_letTuple_false _ _ _ _ (by simp [HLLC.Expr.hasVar, h₀]) hm')
    ⟨bvs₁_init, by rw [Expr.substMany_app, Expr.substMany_val]; exact hp₁, hbvs₁_init⟩ (fun bvs₁ hbvs₁ => ?_)
  let ρ₁ := ρ_in.setList (outVars₁.zip bvs₁)
  have hzt_o₁ := zip_loanVars_htable ρ_in (nodup_map_tmpVar_range (1 + m) n₁) (by simp [n₁]) hbvs₁
  have hzt_in₁ : ∀ q x, (q, x) ∈ outTable₁ ++ inTable → ∃ w, ρ₁.lookup? x = some w ∧ HLLC.ValHasType [] w q.2 := fun q x hm' => by
    rcases List.mem_append.mp hm' with h₁ | hi
    · exact hzt_o₁ q x h₁
    · obtain ⟨w, hlk, hw⟩ := hzt_in q x hi; obtain ⟨k, _, hk, rfl⟩ := hin_rng q x hi
      refine ⟨w, ?_, hw⟩
      rw [HLLCEnv.lookup?_setList_of_not_mem _ _ (fun hz => ?_), hlk]
      obtain ⟨⟨_, _⟩, hzb, hE⟩ := List.mem_map.mp hz; obtain ⟨i, _, hE'⟩ := List.mem_map.mp (List.of_mem_zip hzb).1
      dsimp at hE; have hnum := tmpVar_inj.mp (hE'.trans hE); omega
  obtain ⟨vs₀, hs₀, hvs₀⟩ := mkTupleExpr_stepEval_of_forall A₀.loansMutTyped (lookupLoanVarExpr (outTable₁ ++ inTable)) Prod.snd (fun p _ => lookupLoanVarExpr_stepEval hzt_in₁ p)
  obtain ⟨out₀, hp₀, hout₀_ty⟩ := hf₀.evalPure_app_expr hs₀ (valHasType_mkTupleVal hvs₀)
  obtain ⟨bvs₀_init, rfl, hbvs₀_init⟩ := exists_of_valHasType_mkTupleTy A₀.borrowMutTys hout₀_ty
  refine evalPure_substMany_letTuple hnofn (by simp [outVars₀, n₀])
    (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
    (fun j hj => (h_hv j (.inr (by omega))).2.2)
    ⟨bvs₀_init, by rw [Expr.substMany_app, Expr.substMany_val]; exact hp₀, hbvs₀_init⟩ (fun bvs₀ hbvs₀ => ?_)
  let ρ₀ := ρ₁.setList (outVars₀.zip bvs₀)
  have hzt_o₀ := zip_loanVars_htable ρ₁ (nodup_map_tmpVar_range (1 + m + n₁) n₀) (by simp [n₀]) hbvs₀
  have hzt_m : ∀ q x, (q, x) ∈ outTable₀ ++ outTable₁ → ∃ w, ρ₀.lookup? x = some w ∧ HLLC.ValHasType [] w q.2 := fun q x hm' => by
    rcases List.mem_append.mp hm' with h₀ | h₁
    · exact hzt_o₀ q x h₀
    · obtain ⟨w, hlk, hw⟩ := hzt_o₁ q x h₁; obtain ⟨k, _, hk, rfl⟩ := ho₁_rng q x h₁
      refine ⟨w, ?_, hw⟩
      rw [HLLCEnv.lookup?_setList_of_not_mem _ _ (fun hz => ?_), hlk]
      obtain ⟨⟨_, _⟩, hzb, hE⟩ := List.mem_map.mp hz; obtain ⟨i, _, hE'⟩ := List.mem_map.mp (List.of_mem_zip hzb).1
      dsimp at hE; have hnum := tmpVar_inj.mp (hE'.trans hE); omega
  obtain ⟨vsm, hsm, hvsm⟩ := mkTupleExpr_stepEval_of_forall A.borrowsMutTyped (lookupLoanVarExpr (outTable₀ ++ outTable₁)) Prod.snd (fun p _ => lookupLoanVarExpr_stepEval hzt_m p)
  exact ⟨mkTupleVal vsm, .val hsm, valHasType_mkTupleVal hvsm⟩

/-- Values whose only non-concrete holes are `.loanMut` (no `.bot` or `.ignored`). -/
def Val.hasOnlyLoanMutHoles : Val → Bool
  | .bot _ | .ignored _ => Bool.false
  | .lit _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.hasOnlyLoanMutHoles
  | .pair v₀ v₁ => v₀.hasOnlyLoanMutHoles && v₁.hasOnlyLoanMutHoles

theorem Val.hasOnlyLoanMutHoles_of_hasNoBorrowsOrBot {v : Val}
    (h : v.hasNoBorrowsOrBot = Bool.true) : v.hasOnlyLoanMutHoles = Bool.true := by
  induction v <;> simp_all [Val.hasNoBorrowsOrBot, Val.hasOnlyLoanMutHoles]

theorem Val.hasOnlyLoanMutHoles_of_canTakeImmBor {v : Val}
    (h : v.canTakeImmBor = Bool.true) : v.hasOnlyLoanMutHoles = Bool.true := by
  induction v <;> simp_all [Val.canTakeImmBor, Val.hasOnlyLoanMutHoles]

theorem Val.hasNoDeadLeaves_of_hasOnlyLoanMutHoles_empty {v : Val}
    (ho : v.hasOnlyLoanMutHoles = Bool.true) (he : v.activeLoansMut.isEmpty = Bool.true) :
    v.hasNoDeadLeaves = Bool.true := by
  induction v with
  | lit _ | borrowShr _ _ | borrowRes _ _ | sym _ _ => rfl
  | bot _ | ignored _ => simp [Val.hasOnlyLoanMutHoles] at ho
  | loanMut _ _ => simp [Val.activeLoansMut] at he
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih ho he
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.hasOnlyLoanMutHoles, Bool.and_eq_true] at ho
    obtain ⟨he₀, he₁⟩ := List.append_eq_nil_iff.mp (List.isEmpty_iff.mp he)
    simp [Val.hasNoDeadLeaves, ih₀ ho.1 (List.isEmpty_iff.mpr he₀), ih₁ ho.2 (List.isEmpty_iff.mpr he₁)]

private theorem hasVar_matchSum_tmp0_l {e : HLLC.Expr} {z : Var} (he : e.hasVar z = Bool.false) :
    (HLLC.Expr.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic).hasVar z = Bool.false := by
  simp only [HLLC.Expr.hasVar, he, Bool.false_or, Bool.and_false, Bool.or_false]
  by_cases hz : (tmpVar 0 == z) = Bool.true <;> simp [bne, hz]

private theorem hasVar_matchSum_tmp0_r {e : HLLC.Expr} {z : Var} (he : e.hasVar z = Bool.false) :
    (HLLC.Expr.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))).hasVar z = Bool.false := by
  simp only [HLLC.Expr.hasVar, he, Bool.false_or, Bool.and_false]
  by_cases hz : (tmpVar 0 == z) = Bool.true <;> simp [bne, hz]

theorem hasVar_reconstructBorrowedVal_false {table : List ((Loan × HLLC.Ty) × Var)} {z : Var}
    (ht : ∀ q x, (q, x) ∈ table → x ≠ z) :
    ∀ (v : Val) (e_u : HLLC.Expr), e_u.hasVar z = Bool.false →
      (reconstructBorrowedVal v e_u table).hasVar z = Bool.false
  | .loanMut ℓ τ, _, _ => hasVar_lookupLoanVarExpr_false ht (ℓ, eraseTySharp τ)
  | .pair v₀ v₁, e_u, he => by
    unfold reconstructBorrowedVal; split
    · exact he
    · simp [HLLC.Expr.hasVar, hasVar_reconstructBorrowedVal_false ht v₀ (.fst e_u) he,
            hasVar_reconstructBorrowedVal_false ht v₁ (.snd e_u) he]
  | .left v _, e_u, he => by
    unfold reconstructBorrowedVal; split
    · exact he
    · exact hasVar_reconstructBorrowedVal_false ht v _ (hasVar_matchSum_tmp0_l he)
  | .right v _, e_u, he => by
    unfold reconstructBorrowedVal; split
    · exact he
    · exact hasVar_reconstructBorrowedVal_false ht v _ (hasVar_matchSum_tmp0_r he)
  | .borrowMut _ v, e_u, he | .loanShr _ v, e_u, he => hasVar_reconstructBorrowedVal_false ht v e_u he
  | .lit _, _, he | .bot _, _, he | .borrowShr _ _, _, he | .borrowRes _ _, _, he
  | .sym _ _, _, he | .ignored _, _, he => he

theorem hasVar_extractBorrowsMutExprs_false {table : List ((Loan × HLLC.Ty) × Var)} {z : Var}
    (ht : ∀ q x, (q, x) ∈ table → x ≠ z) :
    ∀ (v : Val) (e_u : HLLC.Expr), e_u.hasVar z = Bool.false →
      ∀ e ∈ extractBorrowsMutExprs v e_u table, e.hasVar z = Bool.false
  | .borrowMut _ w, e_u, he, e, hm => by
    simp only [extractBorrowsMutExprs, List.mem_singleton] at hm; subst hm
    exact hasVar_reconstructBorrowedVal_false ht w e_u he
  | .pair v₀ v₁, e_u, he, e, hm => by
    rcases List.mem_append.mp hm with h₀ | h₁
    · exact hasVar_extractBorrowsMutExprs_false ht v₀ (.fst e_u) he e h₀
    · exact hasVar_extractBorrowsMutExprs_false ht v₁ (.snd e_u) he e h₁
  | .left v _, e_u, he, e, hm =>
    hasVar_extractBorrowsMutExprs_false ht v _ (hasVar_matchSum_tmp0_l he) e hm
  | .right v _, e_u, he, e, hm =>
    hasVar_extractBorrowsMutExprs_false ht v _ (hasVar_matchSum_tmp0_r he) e hm
  | .loanShr _ v, e_u, he, e, hm => hasVar_extractBorrowsMutExprs_false ht v e_u he e hm
  | .lit _, _, _, _, hm | .bot _, _, _, _, hm | .loanMut _ _, _, _, _, hm
  | .borrowShr _ _, _, _, _, hm | .borrowRes _ _, _, _, _, hm | .sym _ _, _, _, _, hm
  | .ignored _, _, _, _, hm => by cases hm

private theorem stepEval_matchSum_tmp0_l {e_u : HLLC.Expr} {ρ_in : HLLCEnv} {hv : HLLC.Val}
    (he_u : HLLC.StepEval [] 1 (e_u.substMany ρ_in) (.val (.inl hv))) :
    HLLC.StepEval [] 1
      ((HLLC.Expr.matchSum e_u (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic).substMany ρ_in) (.val hv) := by
  rw [Expr.substMany_matchSum, Expr.substMany_var, Expr.substMany_panic]
  simp only [HLLCEnv.lookup?_erase, ↓reduceIte]
  exact .matchInl he_u (by simp [HLLC.Expr.subst]; exact .val 0 _)

private theorem stepEval_matchSum_tmp0_r {e_u : HLLC.Expr} {ρ_in : HLLCEnv} {hv : HLLC.Val}
    (he_u : HLLC.StepEval [] 1 (e_u.substMany ρ_in) (.val (.inr hv))) :
    HLLC.StepEval [] 1
      ((HLLC.Expr.matchSum e_u (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))).substMany ρ_in) (.val hv) := by
  rw [Expr.substMany_matchSum, Expr.substMany_panic, Expr.substMany_var]
  simp only [HLLCEnv.lookup?_erase, ↓reduceIte]
  exact .matchInr he_u (by simp [HLLC.Expr.subst]; exact .val 0 _)

theorem reconstructBorrowedVal_stepEval {prog_hllc : HLLC.Prog} {S : EnvState} (hS : S.SemWF prog_hllc)
    {v : Val} {prev? hv? : Option HLLC.Val} {hv : HLLC.Val} {e_u : HLLC.Expr}
    {table : List ((Loan × HLLC.Ty) × Var)} {ρ_in : HLLCEnv}
    (hevp : EvalValWithPrev S.Ω S.ρ v prev? hv?) (hhv : hv? = some hv)
    (ho : v.hasOnlyLoanMutHoles = Bool.true)
    (hsym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true → S.Ω.containsSymWithTy σ τ)
    (hbor : ∀ ℓ τ_b, v.containsBorrowShrResWithTy ℓ τ_b = Bool.true →
      ∀ w, S.Ω.findSharedLoanVal? ℓ = some w → EqUpToRegions w.ty τ_b)
    (he_u : HLLC.StepEval [] 1 (e_u.substMany ρ_in) (.val hv))
    (htable : ∀ q x, (q, x) ∈ table → ∃ w, ρ_in.lookup? x = some w ∧ HLLC.ValHasType [] w q.2) :
    ∃ out, HLLC.StepEval [] 1 ((reconstructBorrowedVal v e_u table).substMany ρ_in) (.val out) ∧
      HLLC.ValHasType [] out (eraseTySharp v.ty) := by
  induction hevp generalizing hv e_u with
  | bot _ _ | ignored _ _ => simp [Val.hasOnlyLoanMutHoles] at ho
  | loanMut ℓ τ _ => exact lookupLoanVarExpr_stepEval htable (ℓ, eraseTySharp τ)
  | lit l p => exact ⟨hv, he_u, hS.valHasType_of_evalValWithPrev_noDeadLeaves (.lit l p) hhv rfl hsym hbor⟩
  | sym σ τ p => exact ⟨hv, he_u, hS.valHasType_of_evalValWithPrev_noDeadLeaves (.sym σ τ p) hhv rfl hsym hbor⟩
  | borrowShr τ p hf gw => exact ⟨hv, he_u, hS.valHasType_of_evalValWithPrev_noDeadLeaves (.borrowShr τ p hf gw) hhv rfl hsym hbor⟩
  | borrowRes τ p hf gw => exact ⟨hv, he_u, hS.valHasType_of_evalValWithPrev_noDeadLeaves (.borrowRes τ p hf gw) hhv rfl hsym hbor⟩
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hhv ho hsym hbor he_u
  | @pair v₀ v₁ _ hv₀? hv₁? g₀ g₁ ih₀ ih₁ =>
    have ho' := ho; simp only [Val.hasOnlyLoanMutHoles, Bool.and_eq_true] at ho'
    unfold reconstructBorrowedVal; split
    · rename_i hemp
      exact ⟨hv, he_u, hS.valHasType_of_evalValWithPrev_noDeadLeaves (.pair g₀ g₁) hhv
        (Val.hasNoDeadLeaves_of_hasOnlyLoanMutHoles_empty ho hemp) hsym hbor⟩
    · cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hhv; subst hhv
      obtain ⟨o₀, hs₀, ht₀⟩ := ih₀ (e_u := .fst e_u) rfl ho'.1 (fun σ τ h => hsym σ τ (by simp [Val.containsSymWithTy, h]))
        (fun ℓ τ h => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, h])) (by rw [Expr.substMany_fst]; exact .fstVal he_u)
      obtain ⟨o₁, hs₁, ht₁⟩ := ih₁ (e_u := .snd e_u) rfl ho'.2 (fun σ τ h => hsym σ τ (by simp [Val.containsSymWithTy, h]))
        (fun ℓ τ h => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, h])) (by rw [Expr.substMany_snd]; exact .sndVal he_u)
      rw [Expr.substMany_pair]; exact ⟨.pair o₀ o₁, .pairVal hs₀ hs₁, .pair ht₀ ht₁⟩
  | @left v₀ τ₁ _ hv₀? g₀ ih =>
    unfold reconstructBorrowedVal; split
    · rename_i hemp
      exact ⟨hv, he_u, hS.valHasType_of_evalValWithPrev_noDeadLeaves (.left τ₁ g₀) hhv
        (Val.hasNoDeadLeaves_of_hasOnlyLoanMutHoles_empty ho hemp) hsym hbor⟩
    · cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv; subst hhv
      obtain ⟨o₀, hs₀, ht₀⟩ := ih rfl ho hsym hbor (stepEval_matchSum_tmp0_l he_u)
      rw [Expr.substMany_inl]; exact ⟨.inl o₀, .inlVal hs₀, .inl ht₀⟩
  | @right v₀ τ₀ _ hv₀? g₀ ih =>
    unfold reconstructBorrowedVal; split
    · rename_i hemp
      exact ⟨hv, he_u, hS.valHasType_of_evalValWithPrev_noDeadLeaves (.right τ₀ g₀) hhv
        (Val.hasNoDeadLeaves_of_hasOnlyLoanMutHoles_empty ho hemp) hsym hbor⟩
    · cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv; subst hhv
      obtain ⟨o₀, hs₀, ht₀⟩ := ih rfl ho hsym hbor (stepEval_matchSum_tmp0_r he_u)
      rw [Expr.substMany_inr]; exact ⟨.inr o₀, .inrVal hs₀, .inr ht₀⟩

theorem extractBorrowsMutExprs_stepEval {prog_hllc : HLLC.Prog} {S : EnvState} (hS : S.SemWF prog_hllc)
    {v : Val} {prev? hv? : Option HLLC.Val} {hv : HLLC.Val} {e_u : HLLC.Expr}
    {table : List ((Loan × HLLC.Ty) × Var)} {ρ_in : HLLCEnv}
    (hevp : EvalValWithPrev S.Ω S.ρ v prev? hv?) (hhv : hv? = some hv)
    (ho : v.hasOnlyLoanMutHoles = Bool.true)
    (hsym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true → S.Ω.containsSymWithTy σ τ)
    (hbor : ∀ ℓ τ_b, v.containsBorrowShrResWithTy ℓ τ_b = Bool.true →
      ∀ w, S.Ω.findSharedLoanVal? ℓ = some w → EqUpToRegions w.ty τ_b)
    (he_u : HLLC.StepEval [] 1 (e_u.substMany ρ_in) (.val hv))
    (htable : ∀ q x, (q, x) ∈ table → ∃ w, ρ_in.lookup? x = some w ∧ HLLC.ValHasType [] w q.2) :
    ∃ outs, List.Forall₂ (fun e w => HLLC.StepEval [] 1 (e.substMany ρ_in) (.val w))
        (extractBorrowsMutExprs v e_u table) outs ∧
      List.Forall₂ (HLLC.ValHasType []) outs (v.activeBorrowsMutTyped.map Prod.snd) := by
  induction hevp generalizing hv e_u with
  | lit _ _ | bot _ _ | loanMut _ _ _ | borrowShr _ _ _ _ | borrowRes _ _ _ _ | sym _ _ _ | ignored _ _ =>
    exact ⟨[], .nil, .nil⟩
  | borrowMut _ gw =>
    obtain ⟨out, hs, ht⟩ := reconstructBorrowedVal_stepEval hS gw hhv ho hsym hbor he_u htable
    exact ⟨[out], .cons hs .nil, .cons ht .nil⟩
  | loanShr _ _ ih => exact ih hhv ho hsym hbor he_u
  | @pair _ _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    simp only [Val.hasOnlyLoanMutHoles, Bool.and_eq_true] at ho
    cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hhv; subst hhv
    obtain ⟨o₀, hs₀, ht₀⟩ := ih₀ (e_u := .fst e_u) rfl ho.1 (fun σ τ h => hsym σ τ (by simp [Val.containsSymWithTy, h]))
      (fun ℓ τ h => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, h])) (by rw [Expr.substMany_fst]; exact .fstVal he_u)
    obtain ⟨o₁, hs₁, ht₁⟩ := ih₁ (e_u := .snd e_u) rfl ho.2 (fun σ τ h => hsym σ τ (by simp [Val.containsSymWithTy, h]))
      (fun ℓ τ h => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, h])) (by rw [Expr.substMany_snd]; exact .sndVal he_u)
    rw [Val.activeBorrowsMutTyped, List.map_append]
    exact ⟨o₀ ++ o₁, hs₀.append hs₁, ht₀.append ht₁⟩
  | @left _ _ _ hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv; subst hhv
    exact ih rfl ho hsym hbor (stepEval_matchSum_tmp0_l he_u)
  | @right _ _ _ hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv; subst hhv
    exact ih rfl ho hsym hbor (stepEval_matchSum_tmp0_r he_u)

theorem ClosureSemWF.unit_lam_any (τ_arg : HLLC.Ty) (x : Var) :
    ClosureSemWF τ_arg .unit (.lam x (.val (.lit .unit))) :=
  ⟨⟨x, _, rfl⟩, fun _ _ =>
    ⟨.lit .unit, .val (.appVal (.val 1 _) (.val 1 _) (by simp [HLLC.Expr.subst]; exact .val 0 _)), .litUnit⟩⟩

theorem activeLoansBorrows_eq_nil_of_isPlainVal {v : Val} (hp : v.isPlainVal = Bool.true) :
    v.activeLoansMutTyped = [] ∧ v.activeBorrowsMutTyped = [] := by
  induction v <;> simp_all [Val.isPlainVal, Val.activeLoansMutTyped, Val.activeBorrowsMutTyped]

theorem activeBorrowsMutTyped_eq_nil_of_hasNoBorrowsOrBot {v : Val} (h : v.hasNoBorrowsOrBot = Bool.true) :
    v.activeBorrowsMutTyped = [] := by
  induction v <;> simp_all [Val.hasNoBorrowsOrBot, Val.activeBorrowsMutTyped]

theorem toAbs_activeBorrowsMutTyped_eq_nil {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (hnb : v.hasNoBorrowsOrBot = Bool.true) :
    (As.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMutTyped = [] := by
  induction hto with
  | empty _ | mutLoan _ _ _ _ => rfl
  | plain _ _ hp => simp [(activeLoansBorrows_eq_nil_of_isPlainVal hp).2]
  | sharedBorrow _ _ _ _ | mutBorrow _ _ _ _ _ _ _ => simp [Val.hasNoBorrowsOrBot] at hnb
  | sharedLoan _ _ _ w =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Val.activeBorrowsMutTyped]
    exact activeBorrowsMutTyped_eq_nil_of_hasNoBorrowsOrBot hnb
  | sumLeft _ ih | sumRight _ ih => exact ih hnb
  | pair _ _ _ ihl ihr =>
    simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hnb
    simp [List.flatMap_append, ihl hnb.1, ihr hnb.2]

private theorem forall2_stepEval_substMany_map {es : List HLLC.Expr} {outs : List HLLC.Val} {ρ_in : HLLCEnv}
    (h : List.Forall₂ (fun e u => HLLC.StepEval [] 1 (e.substMany ρ_in) (.val u)) es outs) :
    List.Forall₂ (fun e u => HLLC.StepEval [] 1 e (.val u)) (es.map (fun e => e.substMany ρ_in)) outs := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons hd ih

theorem ToAbsEnv.preserves_closureSemWF {prog_hllc : HLLC.Prog} {S : EnvState} (hS : S.SemWF prog_hllc)
    {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs} {ρ ρ_out : HLLCEnv} {idx : Nat}
    {prev? hv? : Option HLLC.Val} {hv : HLLC.Val}
    (hto : ToAbsEnv e_u v As ρ idx ρ_out) (he_u : e_u = .val hv)
    (hevp : EvalValWithPrev S.Ω S.ρ v prev? hv?) (hhv : hv? = some hv)
    (hclean : v.badLoanShrClean = 0)
    (hsym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true → S.Ω.containsSymWithTy σ τ)
    (hbor : ∀ ℓ τ_b, v.containsBorrowShrResWithTy ℓ τ_b = Bool.true →
      ∀ w, S.Ω.findSharedLoanVal? ℓ = some w → EqUpToRegions w.ty τ_b) :
    (∀ x, (∀ a ∈ As.map RegionAbs.absId, x ≠ backVar a) → ρ_out.lookup? x = ρ.lookup? x) ∧
    (∀ A ∈ As, ∃ f, ρ_out.lookup? (backVar A.absId) = some f ∧
      ClosureSemWF (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys) f) := by
  induction hto generalizing prev? hv? hv with
  | empty _ => exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
  | plain absId regions hp =>
    obtain ⟨hl, hb⟩ := activeLoansBorrows_eq_nil_of_isPlainVal hp
    refine ⟨fun x hx => by rw [HLLCEnv.lookup?_set]; simp [hx absId (.head _)], fun A hA => ?_⟩
    simp only [List.mem_singleton] at hA; subst hA
    refine ⟨_, by rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ?_⟩
    simp only [RegionAbs.loanMutTys, RegionAbs.loansMutTyped, RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, List.flatMap_cons, List.flatMap_nil, hl, hb]
    exact ClosureSemWF.unit_lam_any .unit _
  | sharedBorrow absId regions ℓ τ =>
    refine ⟨fun x hx => by rw [HLLCEnv.lookup?_set]; simp [hx absId (.head _)], fun A hA => ?_⟩
    simp only [List.mem_singleton] at hA; subst hA
    exact ⟨_, by rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ClosureSemWF.unit_lam_any .unit _⟩
  | mutLoan absId regions ℓ τ =>
    refine ⟨fun x hx => by rw [HLLCEnv.lookup?_set]; simp [hx absId (.head _)], fun A hA => ?_⟩
    simp only [List.mem_singleton] at hA; subst hA
    exact ⟨_, by rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ClosureSemWF.unit_lam_any _ _⟩
  | sumLeft _ ih =>
    subst he_u; cases hevp with | @left _ _ _ hv₀? g₀ =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv; subst hhv
    exact ih rfl g₀ rfl hclean hsym hbor
  | sumRight _ ih =>
    subst he_u; cases hevp with | @right _ _ _ hv₀? g₀ =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv; subst hhv
    exact ih rfl g₀ rfl hclean hsym hbor
  | pair _ _ hdisj ihl ihr =>
    subst he_u; cases hevp with | @pair _ _ _ hv₀? hv₁? g₀ g₁ =>
    cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hhv; subst hhv
    simp only [Val.badLoanShrClean, Nat.add_eq_zero_iff] at hclean
    obtain ⟨hfr_l, hcl_l⟩ := ihl rfl g₀ rfl hclean.1 (fun σ τ h => hsym σ τ (by simp [Val.containsSymWithTy, h])) (fun ℓ τ h => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, h]))
    obtain ⟨hfr_r, hcl_r⟩ := ihr rfl g₁ rfl hclean.2 (fun σ τ h => hsym σ τ (by simp [Val.containsSymWithTy, h])) (fun ℓ τ h => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, h]))
    refine ⟨fun x hx => ?_, fun A hA => ?_⟩
    · rw [List.map_append] at hx
      exact (hfr_r x fun a ha => hx a (List.mem_append_right _ ha)).trans (hfr_l x fun a ha => hx a (List.mem_append_left _ ha))
    rcases List.mem_append.mp hA with hl | hr
    · obtain ⟨f, hlk, hf⟩ := hcl_l A hl
      have hne_r : ∀ a ∈ List.map RegionAbs.absId _, backVar A.absId ≠ backVar a := fun a ha hEq =>
        hdisj A.absId (List.mem_map.mpr ⟨A, hl, rfl⟩) (by simpa [backVar_inj.mp hEq] using ha)
      exact ⟨f, (hfr_r _ hne_r).trans hlk, hf⟩
    · exact hcl_r A hr
  | @sharedLoan _ absId regions ℓ w _ idx =>
    subst he_u; cases hevp with | loanShr _ gw =>
    simp only [Val.badLoanShrClean, Nat.add_eq_zero_iff] at hclean
    have ho := Val.hasOnlyLoanMutHoles_of_canTakeImmBor (Val.badInShared_eq_zero_iff_canTakeImmBor.mp hclean.1)
    refine ⟨fun x hx => by unfold applyToAbsSharedLoanEnv; rw [HLLCEnv.lookup?_set]; simp [hx absId (.head _)], fun A hA => ?_⟩
    simp only [List.mem_singleton] at hA; subst hA
    let loansTyped := w.activeLoansMutTyped; let q := loansTyped.length
    let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i)); let table := loansTyped.zip loanVars
    refine ⟨.lam (tmpVar idx) (letTuple loanVars (.var (tmpVar idx)) (mkTupleExpr (extractBorrowsMutExprs w ((HLLC.Expr.val hv).substMany _) table)) (idx + 1 + q)),
      by dsimp only [applyToAbsSharedLoanEnv]; rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ?_⟩
    rw [Expr.substMany_val]
    have ht_ne : ∀ idx', (idx' = idx ∨ idx + 1 + q ≤ idx') → ∀ p x, (p, x) ∈ table → x ≠ tmpVar idx' := fun idx' hidx _ x hxz hE => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega
    refine ClosureSemWF.of_letTuple_lam (borrowMutTys_hasNoFn _) (tmpVar idx) loanVars _ (idx + 1 + q)
      (by simp [loanVars, q, loansTyped, RegionAbs.loanMutTys, RegionAbs.loansMutTyped, Val.activeLoansMutTyped])
      (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
      (hasVar_mkTupleExpr_false (hasVar_extractBorrowsMutExprs_false (ht_ne idx (.inl rfl)) w (.val hv) rfl))
      (fun j hj => hasVar_mkTupleExpr_false (hasVar_extractBorrowsMutExprs_false (ht_ne j (.inr hj)) w (.val hv) rfl))
      (fun lvs hlvs => ?_)
    have hzt := zip_loanVars_htable (loans := loansTyped) [] (nodup_map_tmpVar_range (idx + 1) q) (by simp [q])
      (by simpa [loansTyped, RegionAbs.loanMutTys, RegionAbs.loansMutTyped, Val.activeLoansMutTyped] using hlvs)
    obtain ⟨outs, hs_outs, ht_outs⟩ := extractBorrowsMutExprs_stepEval hS gw hhv ho hsym hbor (by rw [Expr.substMany_val]; exact .val 0 _) hzt
    rw [substMany_mkTupleExpr]
    exact ⟨mkTupleVal outs, .val (stepEval_mkTupleExpr (forall2_stepEval_substMany_map hs_outs)),
      valHasType_mkTupleVal (by simpa [RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, Val.activeBorrowsMutTyped] using ht_outs)⟩
  | @mutBorrow _ ℓ w As_in absId regions τ _ idx hnoBorBot hinner _ _ hty =>
    subst he_u hty; cases hevp with | borrowMut _ gw =>
    have ho := Val.hasOnlyLoanMutHoles_of_hasNoBorrowsOrBot hnoBorBot
    have hnil_bor := toAbs_activeBorrowsMutTyped_eq_nil hinner hnoBorBot
    refine ⟨fun x hx => by unfold applyToAbsMutBorrowEnv; rw [HLLCEnv.lookup?_set]; simp [hx absId (.head _)], fun A hA => ?_⟩
    simp only [List.mem_singleton] at hA; subst hA
    let loansTyped := (As_in.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped; let q := loansTyped.length
    let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i)); let table := loansTyped.zip loanVars
    refine ⟨.lam (tmpVar idx) (letTuple loanVars (.var (tmpVar idx)) (reconstructBorrowedVal w ((HLLC.Expr.val hv).substMany _) table) (idx + 1 + q)),
      by dsimp only [applyToAbsMutBorrowEnv]; rw [HLLCEnv.lookup?_set]; simp only [↓reduceIte]; rfl, ?_⟩
    rw [Expr.substMany_val]
    have ht_ne : ∀ idx', (idx' = idx ∨ idx + 1 + q ≤ idx') → ∀ p x, (p, x) ∈ table → x ≠ tmpVar idx' := fun idx' hidx _ x hxz hE => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.of_mem_zip hxz).2; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega
    refine ClosureSemWF.of_letTuple_lam (borrowMutTys_hasNoFn _) (tmpVar idx) loanVars _ (idx + 1 + q)
      (by simp [loanVars, q, loansTyped, RegionAbs.loanMutTys, RegionAbs.loansMutTyped, Val.activeLoansMutTyped])
      (fun x hx j hj hE => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; have := List.mem_range.mp hi; have := tmpVar_inj.mp hE; omega)
      (hasVar_reconstructBorrowedVal_false (ht_ne idx (.inl rfl)) w (.val hv) rfl)
      (fun j hj => hasVar_reconstructBorrowedVal_false (ht_ne j (.inr hj)) w (.val hv) rfl)
      (fun lvs hlvs => ?_)
    have hzt := zip_loanVars_htable (loans := loansTyped) [] (nodup_map_tmpVar_range (idx + 1) q) (by simp [q])
      (by simpa [loansTyped, RegionAbs.loanMutTys, RegionAbs.loansMutTyped, Val.activeLoansMutTyped] using hlvs)
    obtain ⟨out, hs_out, ht_out⟩ := reconstructBorrowedVal_stepEval hS gw hhv ho hsym hbor (by rw [Expr.substMany_val]; exact .val 0 _) hzt
    exact ⟨out, .val hs_out, by simpa [RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, Val.activeBorrowsMutTyped, hnil_bor, mkTupleTy, Val.ty] using ht_out⟩

theorem EnvState.SemWF.empty (prog_hllc : HLLC.Prog) : EnvState.empty.SemWF prog_hllc where
  wf := EnvState.WF.empty
  sym_wt _ _ hs := by
    rcases hs with ⟨_, _, hg, _⟩ | ⟨_, hA, _⟩
    · simp [EnvState.empty] at hg
    · simp [EnvState.empty] at hA
  abs_wt _ hA := by simp [EnvState.empty] at hA

theorem EnvState.SemWF.set_bot {prog_hllc : HLLC.Prog} {S : EnvState} (hS : S.SemWF prog_hllc)
    (id : Ident) (τ : Ty)
    (hnoLoans : ∀ w, S.Ω id = some w → ∀ ℓ, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    (S.set id (.bot τ)).SemWF prog_hllc where
  wf := hS.wf.set_bot id τ hnoLoans
  sym_wt σ τ_s hs := by
    rcases hs with ⟨id', v, hg, hc⟩ | ⟨A, hA, z, hz, hc⟩
    · by_cases he : id' = id
      · subst he; change (S.Ω.set id' (.bot τ)) id' = some v at hg; rw [State.set_self] at hg; cases hg; cases hc
      · change (S.Ω.set id (.bot τ)) id' = some v at hg; rw [State.set_ne _ _ he] at hg
        exact hS.sym_wt σ τ_s (.inl ⟨id', v, hg, hc⟩)
    · exact hS.sym_wt σ τ_s (.inr ⟨A, hA, z, hz, hc⟩)
  abs_wt A hA := hS.abs_wt A hA

theorem InitVarsEnv.preserves_semWF {prog_hllc : HLLC.Prog} {S S' : EnvState} {vars : List (Var × Ty)}
    (hS : S.SemWF prog_hllc) (hinit : InitVarsEnv S vars S') : S'.SemWF prog_hllc := by
  induction hinit with
  | nil _ => exact hS
  | cons hfresh _ ih => exact ih (hS.set_bot _ _ fun _ hw _ => by cases hfresh.symm.trans hw)

end LeanDev.LLBCSharp
