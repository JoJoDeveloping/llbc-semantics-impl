import LeanDev.LLBCSharp.HLLC.BridgeReorg
import LeanDev.LLBCSharp.HLLC.BridgeStmt
import LeanDev.LLBCSharp.HLLC.BridgeFrameRel
import LeanDev.LLBCSharp.SubstAndFrame.Frame
import LeanDev.LLBCSharp.Reorg.Base
import LeanDev.LLBCSharp.StateWF.Semantics

namespace LeanDev.LLBCSharp

/-! ## 1. Program-Parameterized Typed Logical Relations (`TypedProgValRel`, `TypedEvalEquiv`) -/

abbrev TypedProgValRel := ProgValRel

theorem TypedProgValRel.symm {prog τ v₀ v₁} (h : TypedProgValRel prog τ v₀ v₁) :
    TypedProgValRel prog τ v₁ v₀ := ProgValRel.symm h
theorem TypedProgValRel.trans {prog τ v₀ v₁ v₂} (h₀ : TypedProgValRel prog τ v₀ v₁)
    (h₁ : TypedProgValRel prog τ v₁ v₂) : TypedProgValRel prog τ v₀ v₂ := ProgValRel.trans h₀ h₁
theorem TypedProgValRel.eq_and_hasType_of_hasNoFn {prog τ v₀ v₁} (h : TypedProgValRel prog τ v₀ v₁)
    (hnf : hllcTyHasNoFn τ = Bool.true) : v₀ = v₁ ∧ HLLC.ValHasType [] v₀ τ ∧ HLLC.ValHasType prog v₀ τ :=
  ProgValRel.eq_and_hasType_of_hasNoFn h hnf
theorem TypedProgValRel.of_valHasType_firstOrder {prog} (hprog : HLLC.ProgWellTyped prog) {τ v}
    (hfo : hllcTyFirstOrder τ = Bool.true) (hv : HLLC.ValHasType prog v τ) : TypedProgValRel prog τ v v :=
  ProgValRel.of_valHasType_firstOrder hprog hfo hv
theorem TypedProgValRel.refl_of_hasNoFn {prog τ v} (hv : HLLC.ValHasType prog v τ)
    (hnf : hllcTyHasNoFn τ = Bool.true) : TypedProgValRel prog τ v v := ProgValRel.refl_of_hasNoFn hv hnf
theorem TypedProgValRel.of_closureSemWF {prog τ_arg τ_ret f₀ f₁}
    (harg_nf : hllcTyHasNoFn τ_arg = Bool.true) (hret_nf : hllcTyHasNoFn τ_ret = Bool.true)
    (hwf : ClosureSemWF τ_arg τ_ret f₀) (hlam₁ : ∃ x₁ b₁, f₁ = .lam x₁ b₁) (hcl : ClosureEquiv f₀ f₁) :
    TypedProgValRel prog (.fn τ_arg τ_ret) f₀ f₁ := ProgValRel.of_closureSemWF harg_nf hret_nf hwf hlam₁ hcl
theorem TypedProgValRel.refl_of_hasNoLam {prog τ v} (hv : HLLC.ValHasType prog v τ)
    (hnl : hllcValHasNoLam v = Bool.true) : TypedProgValRel prog τ v v := ProgValRel.refl_of_hasNoLam hv hnl
theorem TypedProgValRel.refl_of_valSynthLams {prog τ v} (hv : HLLC.ValHasType prog v τ)
    (hs : ValSynthLams v = Bool.true) : TypedProgValRel prog τ v v := ProgValRel.refl_of_valSynthLams hv hs

structure TypedEvalEquiv (prog : HLLC.Prog) (τ : HLLC.Ty) (e₀ e₁ : HLLC.Expr) : Prop where
  panic_iff : (∃ m, HLLC.StepEval prog m e₀ .panic) ↔ (∃ m, HLLC.StepEval prog m e₁ .panic)
  val_fwd : ∀ m₀ v₀, HLLC.StepEval prog m₀ e₀ (.val v₀) →
    ∃ m₁ v₁, HLLC.StepEval prog m₁ e₁ (.val v₁) ∧ TypedProgValRel prog τ v₀ v₁
  val_bwd : ∀ m₁ v₁, HLLC.StepEval prog m₁ e₁ (.val v₁) →
    ∃ m₀ v₀, HLLC.StepEval prog m₀ e₀ (.val v₀) ∧ TypedProgValRel prog τ v₀ v₁

theorem TypedEvalEquiv.symm {prog τ e₀ e₁} (h : TypedEvalEquiv prog τ e₀ e₁) : TypedEvalEquiv prog τ e₁ e₀ where
  panic_iff := h.panic_iff.symm
  val_fwd m₁ v₁ hev := let ⟨m₀, v₀, hev₀, hr⟩ := h.val_bwd m₁ v₁ hev; ⟨m₀, v₀, hev₀, hr.symm⟩
  val_bwd m₀ v₀ hev := let ⟨m₁, v₁, hev₁, hr⟩ := h.val_fwd m₀ v₀ hev; ⟨m₁, v₁, hev₁, hr.symm⟩

theorem TypedEvalEquiv.trans {prog τ e₀ e₁ e₂}
    (h₀ : TypedEvalEquiv prog τ e₀ e₁) (h₁ : TypedEvalEquiv prog τ e₁ e₂) : TypedEvalEquiv prog τ e₀ e₂ where
  panic_iff := h₀.panic_iff.trans h₁.panic_iff
  val_fwd m₀ v₀ hev₀ := by
    obtain ⟨m₁, v₁, hev₁, hr₀⟩ := h₀.val_fwd m₀ v₀ hev₀
    obtain ⟨m₂, v₂, hev₂, hr₁⟩ := h₁.val_fwd m₁ v₁ hev₁
    exact ⟨m₂, v₂, hev₂, hr₀.trans hr₁⟩
  val_bwd m₂ v₂ hev₂ := by
    obtain ⟨m₁, v₁, hev₁, hr₁⟩ := h₁.val_bwd m₂ v₂ hev₂
    obtain ⟨m₀, v₀, hev₀, hr₀⟩ := h₀.val_bwd m₁ v₁ hev₁
    exact ⟨m₀, v₀, hev₀, hr₀.trans hr₁⟩

/-! ## 2. `TypedEvalEquiv` from `StepEquiv` -/

/-! ## 3. `ClosedSim` Fundamental Evaluation Theorem for `TypedProgValRel` -/

theorem ClosedSim.typedEvalEquiv {prog LB e₀ e₁ τ m} (hLB : LamSimSpec prog LB)
    (h : ClosedSim prog LB [] e₀ e₁ τ m) : TypedEvalEquiv prog τ e₀ e₁ := by
  have h' : ClosedSim prog LB [] e₁ e₀ τ m := h.symm hLB
  refine ⟨⟨fun ⟨n₀, hp₀⟩ => ?_, fun ⟨n₁, hp₁⟩ => ?_⟩, fun n₀ v₀ hv₀ => ?_, fun n₁ v₁ hv₁ => ?_⟩
  · obtain ⟨m₁, _, hp₁, hr⟩ := h.stepEval hLB n₀ e₀ hp₀ nofun
    obtain ⟨_, rfl⟩ := hr.eq_panic_of_abort trivial nofun; exact ⟨m₁ + 1, hp₁⟩
  · obtain ⟨m₀, _, hp₀, hr⟩ := h'.stepEval hLB n₁ e₁ hp₁ nofun
    obtain ⟨_, rfl⟩ := hr.eq_panic_of_abort trivial nofun; exact ⟨m₀ + 1, hp₀⟩
  · obtain ⟨m₁, _, hv₁, hr⟩ := h.stepEval hLB n₀ e₀ hv₀ nofun
    obtain ⟨v₁, rfl, hrel, _⟩ := hr.val_inv; exact ⟨m₁ + 1, v₁, hv₁, hrel⟩
  · obtain ⟨m₀, _, hv₀, hr⟩ := h'.stepEval hLB n₁ e₁ hv₁ nofun
    obtain ⟨v₀, rfl, hrel, _⟩ := hr.val_inv; exact ⟨m₀ + 1, v₀, hv₀, hrel.symm⟩

abbrev TypedProgLamSim := ProgLamSim
abbrev lamSimSpec_typedProg := @lamSimSpec_prog

/-- Calls in a first-order well-typed program return `ProgValRel`-reflexive values. -/
theorem progValRel_call_of_firstOrder {prog : HLLC.Prog} (hprog : HLLC.ProgWellTyped prog)
    (hprog_fo : ∀ fd ∈ prog,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {fn fd vs n v} (hfind : prog.findFun? fn = some fd)
    (hvs : List.Forall₂ (fun τ w => ProgValRel prog τ w w) (fd.params.map Prod.snd) vs)
    (hbody : HLLC.StepEval prog n (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (.val v)) :
    ProgValRel prog fd.retTy v v := by
  obtain ⟨hp_nf, hret_fo⟩ := hprog_fo fd (List.mem_of_find?_eq_some hfind)
  have hargs_ty := argsHaveType_map_val
    (fun τ hτ => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ; exact hp_nf p hp) hvs
  have hlen : fd.params.length = vs.length := by have := hvs.length_eq; simpa using this
  exact .of_valHasType_firstOrder hprog hret_fo (stepEval_valHasType hprog (.call hfind hargs_ty)
    (.callVal (stepEvalArgs_map_val prog n vs) hfind hlen hbody))

/-- `TypedEvalEquiv` continuation congruence for `SynthCont` continuations (including `.call` and `.loop`)
when region-abstraction closures are related by `TypedProgValRel` (or `ClosureEquiv`). -/
theorem typedEvalEquiv_of_synthCont {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {S₀ S₁ : EnvState} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hS₀ : S₀.SemWF prog_hllc) (hΩ_eq : S₀.Ω = S₁.Ω)
    (hk : SynthCont k) (hwt : ContWellTyped prog_hllc S₀.Ω k τ_out)
    (hlive : ∀ id w, S₀.Ω id = some w → w.isBot = Bool.false →
      ∃ hv, S₀.ρ.lookup? (identToHLLC id) = some hv ∧ S₁.ρ.lookup? (identToHLLC id) = some hv ∧
        HLLC.ValHasType prog_hllc hv (eraseTySharp w.ty))
    (hsym : ∀ σ τ_s, S₀.Ω.containsSymWithTy σ τ_s →
      ∃ hv, S₀.ρ.lookup? (symVar σ) = some hv ∧ S₁.ρ.lookup? (symVar σ) = some hv)
    (habs : ∀ A ∈ S₀.Ω.abs, ∃ f₀ f₁,
      S₀.ρ.lookup? (backVar A.absId) = some f₀ ∧
      S₁.ρ.lookup? (backVar A.absId) = some f₁ ∧
      TypedProgValRel prog_hllc A.backFnTy f₀ f₁) :
    TypedEvalEquiv prog_hllc τ_out (k.substMany S₀.ρ) (k.substMany S₁.ρ) := by
  have hopen : ClosedSim prog_hllc (TypedProgLamSim prog_hllc) (canonicalMaskEnv S₀.Ω) k k τ_out .any :=
    hk.synth.to_closedSim (fun hc hb htb => hb.to_closedSim_empty (hc.cons _ _ _) htb)
      (progValRel_call_of_firstOrder hprog hprog_fo) (canonicalMaskEnv_compat S₀.Ω)
      (by rw [canonicalMaskEnv_toTyEnv]; exact hwt (canonicalTyEnv S₀.Ω) hS₀.wf.wf_Ω.canonicalEnvWellTyped)
  have hρ : GenEnvSim prog_hllc (canonicalMaskEnv S₀.Ω) [] S₀.ρ S₁.ρ := by
    intro x₀ x₁ τ m hlk
    obtain ⟨rfl, hc⟩ := canonicalMaskEnv_relVar_cases hlk
    rcases hc with
      ⟨id, w, hg, hb, rfl, rfl, rfl⟩ | ⟨σ, τ_s, hc, rfl, rfl, rfl⟩ | ⟨A, hA, rfl, rfl, rfl⟩
    · obtain ⟨hv, h₀, h₁, hty⟩ := hlive id w hg hb
      exact .inr ⟨hv, hv, h₀, h₁,
        .of_valHasType_firstOrder hprog (hllcTyFirstOrder_of_hasNoFn (eraseTySharp_hasNoFn w.ty)) hty, rfl⟩
    · obtain ⟨hv, h₀, h₁⟩ := hsym σ τ_s hc
      obtain ⟨hv', h₀', hty⟩ := hS₀.sym_wt σ τ_s hc; rw [h₀] at h₀'; injection h₀' with he; subst he
      exact .inr ⟨hv, hv, h₀, h₁,
        .refl_of_hasNoFn (valHasType_weaken_noFn hty (eraseTySharp_hasNoFn τ_s)) (eraseTySharp_hasNoFn τ_s), rfl⟩
    · obtain ⟨f₀, f₁, h₀, h₁, hrel⟩ := habs A hA
      exact .inr ⟨f₀, f₁, h₀, h₁, hrel, trivial⟩
  let _ := hΩ_eq
  exact (hopen.substMany lamSimSpec_typedProg hρ).typedEvalEquiv lamSimSpec_typedProg

/-! ## 4. Typed Semantic Well-Formedness (`EnvWT`, `TypedSemWF`) -/

private theorem sharedReborrowVal_fresh_sym_t {Ω : State} {v vk vf : Val} {splits : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v vk vf splits) {σ : SymId} (hs : vf.containsSym σ = Bool.true) :
    Ω.FreshSym σ := by
  induction h with
  | lit _ | borrowShr _ _ => simp [Val.containsSym] at hs
  | @sym _ σ₀ _ _ hfresh _ _ => simp only [Val.containsSym, beq_iff_eq] at hs; subst hs; exact hfresh
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih hs
  | pair _ _ _ iha ihb => simp only [Val.containsSym, Bool.or_eq_true] at hs; exact hs.elim iha ihb

theorem TypedEvalEquiv.of_refl_and_stepEquiv {prog : HLLC.Prog} {τ : HLLC.Ty} {e₀ e₁ : HLLC.Expr}
    (hrefl : TypedEvalEquiv prog τ e₀ e₀) (hstep : StepEquiv prog e₀ e₁) :
    TypedEvalEquiv prog τ e₀ e₁ where
  panic_iff := ⟨fun ⟨m, hp⟩ => hstep.1 m .panic nofun hp, fun ⟨m, hp⟩ => hstep.2 m .panic nofun hp⟩
  val_fwd m₀ v₀ hv₀ := by
    obtain ⟨_, v₀', hv₀', hr⟩ := hrefl.val_fwd m₀ v₀ hv₀
    cases stepEval_det_nondiv hv₀ hv₀' nofun nofun
    obtain ⟨m₁, hv₁⟩ := hstep.1 m₀ (.val v₀) nofun hv₀
    exact ⟨m₁, v₀, hv₁, hr⟩
  val_bwd m₁ v₁ hv₁ := by
    obtain ⟨m₀, hv₀⟩ := hstep.2 m₁ (.val v₁) nofun hv₁
    obtain ⟨_, v₀', hv₀', hr⟩ := hrefl.val_fwd m₀ v₁ hv₀
    cases stepEval_det_nondiv hv₀ hv₀' nofun nofun
    exact ⟨m₀, v₁, hv₀, hr⟩

/-- Closed value well-typedness on all non-`.bot` identifier bindings in `S.ρ` (including dead `.loanMut` leaves). -/
def EnvState.EnvWT (S : EnvState) : Prop :=
  ∀ id w, S.Ω id = some w → w.isBot = Bool.false →
    ∃ hv, S.ρ.lookup? (identToHLLC id) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp w.ty)

/-- Full typed semantic well-formedness (`SemWF` + `EnvWT` on non-`.bot` identifier bindings). -/
structure EnvState.TypedSemWF (prog_hllc : HLLC.Prog) (S : EnvState) : Prop extends S.SemWF prog_hllc where
  env_wt : S.EnvWT

theorem EnvState.TypedSemWF.typedEvalEquiv_refl {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {S : EnvState} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hS : S.TypedSemWF prog_hllc) (hk : SynthCont k) (hwt : ContWellTyped prog_hllc S.Ω k τ_out) :
    TypedEvalEquiv prog_hllc τ_out (k.substMany S.ρ) (k.substMany S.ρ) := by
  refine typedEvalEquiv_of_synthCont hprog hprog_fo hS.toSemWF rfl hk hwt
    (fun id w hg hb => ?_)
    (fun σ τ_s hc => by obtain ⟨hv, hlk, _⟩ := hS.sym_wt σ τ_s hc; exact ⟨hv, hlk, hlk⟩)
    (fun A hA => ?_)
  · obtain ⟨hv, hlk, hty⟩ := hS.env_wt id w hg hb
    exact ⟨hv, hlk, hlk, valHasType_weaken_noFn hty (eraseTySharp_hasNoFn w.ty)⟩
  · obtain ⟨f, hlk, hf⟩ := hS.abs_wt A hA
    obtain ⟨x, b, rfl⟩ := hf.1
    exact ⟨_, _, hlk, hlk,
      .of_closureSemWF (loanMutTys_hasNoFn A) (borrowMutTys_hasNoFn A) hf ⟨x, b, rfl⟩ (.refl _)⟩


/-! ## 5. Synthesized Continuation Preservation (`SynthCont`) -/

/-- Parametric mask-indexed continuation synthesis predicate generalizing `SynthCont` (`m = .any`). -/
def SynthContMask (m : ValMask) (e : HLLC.Expr) : Prop :=
  (∀ M, EnvMaskClean M → SynthExpr M e m) ∧ ExprNoTmpVars e

theorem SynthContMask.to_synthCont {e : HLLC.Expr} (h : SynthContMask .any e) : SynthCont e :=
  ⟨h.1 [] .nil, h.2⟩

theorem SynthCont.to_synthContMask {e : HLLC.Expr} (h : SynthCont e) : SynthContMask .any e :=
  ⟨fun _ hc => h.lift hc, h.no_tmp⟩

private theorem val_activeLoansMutTyped_hasNoFn (v : Val) :
    ∀ p ∈ v.activeLoansMutTyped, hllcTyHasNoFn p.2 = Bool.true := by
  induction v with
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => nofun
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ =>
    intro p hp; rcases List.mem_append.mp hp with h₀ | h₁; exact ih₀ p h₀; exact ih₁ p h₁
  | loanMut _ τ => intro p hp; rcases List.mem_singleton.mp hp with rfl; exact eraseTySharp_hasNoFn τ

private theorem regionAbs_loansMutTyped_hasNoFn (A : RegionAbs) :
    ∀ p ∈ A.loansMutTyped, hllcTyHasNoFn p.2 = Bool.true := by
  intro p hp; obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hp
  exact val_activeLoansMutTyped_hasNoFn v p hv

private theorem mkTupleExpr_hasVar_false {es : List HLLC.Expr} {z : Var}
    (h : ∀ e ∈ es, e.hasVar z = Bool.false) : (mkTupleExpr es).hasVar z = Bool.false := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    cases rest with
    | nil => exact h e List.mem_cons_self
    | cons _ _ =>
      simp [mkTupleExpr, HLLC.Expr.hasVar, h e List.mem_cons_self,
        ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

private theorem lookupLoanExpr_hasVar_false {table : List ((Loan × HLLC.Ty) × HLLC.Expr)}
    {p : Loan × HLLC.Ty} {z : Var} (ht : ∀ q e, (q, e) ∈ table → e.hasVar z = Bool.false) :
    (lookupLoanExpr table p).hasVar z = Bool.false := by
  unfold lookupLoanExpr
  induction table with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q, e⟩; simp only [List.findSome?_cons]
    by_cases hqp : (q == p) = Bool.true
    · simp only [hqp, ↓reduceIte]; exact ht q e List.mem_cons_self
    · simp only [Bool.not_eq_true] at hqp; simp only [hqp, Bool.false_eq_true, ↓reduceIte]
      exact ih fun q' e' hm => ht q' e' (List.mem_cons_of_mem _ hm)

private theorem lookupLoanVarExpr_synthLamBody {M : List (Var × ValMask)}
    {table : List ((Loan × HLLC.Ty) × Var)} {p : Loan × HLLC.Ty}
    (ht : ∀ q x, (q, x) ∈ table → lookupMask M x = .eq) (hnf : hllcTyHasNoFn p.2 = Bool.true) :
    SynthLamBody M (lookupLoanVarExpr table p) :=
  SynthLamBody.lookupLoanExpr (fun _ _ hm => by
    obtain ⟨⟨q₀, x₀⟩, hmem, hpair⟩ := List.mem_map.mp hm
    injection hpair with hq hx; subst hq; subst hx
    exact .var (ht q₀ x₀ hmem)) hnf

private theorem lookupLoanVarExpr_hasVar_false {table : List ((Loan × HLLC.Ty) × Var)}
    {p : Loan × HLLC.Ty} {z : Var} (ht : ∀ q x, (q, x) ∈ table → x ≠ z) :
    (lookupLoanVarExpr table p).hasVar z = Bool.false :=
  lookupLoanExpr_hasVar_false fun _ _ hm => by
    obtain ⟨⟨q₀, x₀⟩, hmem, hpair⟩ := List.mem_map.mp hm
    injection hpair with hq hx; subst hq; subst hx
    exact beq_eq_false_iff_ne.mpr (ht q₀ x₀ hmem)

private theorem bindValSyms_synthExpr (v : Val) :
    ∀ {M : List (Var × ValMask)} {e k : HLLC.Expr} {m : ValMask},
      EnvMaskClean M → SynthExpr M e .eq →
      (∀ M', EnvMaskClean M' →
        (∀ z, (∀ σ, z ≠ symVar σ) → lookupMask M' z = lookupMask M z) → SynthExpr M' k m) →
      SynthExpr M (bindValSyms v e k) m := by
  induction v with
  | sym σ _ =>
    intro M e k m hc he hk
    exact .letIn he (hk _ (hc.cons_eq _) fun z hz => lookupMask_cons_ne (hz σ).symm _ _)
  | pair v₀ v₁ ih₀ ih₁ =>
    intro M e k m hc he hk
    refine ih₀ hc (.fst (he.mono_mask fun v₀ _ h => by subst h; cases v₀ <;> trivial) (.refl .eq))
      fun M₁ hc₁ hm₁ => ?_
    have hmr : ∀ x, e.hasVar x = Bool.true → MaskRefines (lookupMask M₁ x) (lookupMask M x) := by
      intro x _
      by_cases hs : ∃ σ, x = symVar σ
      · obtain ⟨σ, rfl⟩ := hs
        rw [hc₁.toMaskEnvClean.2 σ, hc.toMaskEnvClean.2 σ]; exact .inl rfl
      · rw [hm₁ x fun σ h => hs ⟨σ, h⟩]; exact .inl rfl
    exact ih₁ hc₁ (.snd ((he.congr_maskRefines hmr).mono_mask
      fun v₀ _ h => by subst h; cases v₀ <;> trivial) (.refl .eq))
      fun M₂ hc₂ hm₂ => hk M₂ hc₂ fun z hz => (hm₂ z hz).trans (hm₁ z hz)
  | left v _ ih =>
    intro M e k m hc he hk
    exact ih hc (.matchSum (he.mono_mask .eq_sum) (.var (by simp; exact .refl .eq)) .panic) hk
  | right v _ ih =>
    intro M e k m hc he hk
    exact ih hc (.matchSum (he.mono_mask .eq_sum) .panic (.var (by simp; exact .refl .eq))) hk
  | borrowMut _ v ih | loanShr _ v ih => intro _ _ _ _ hc he hk; exact ih hc he hk
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro M _ _ _ hc _ hk; exact hk M hc fun _ _ => rfl

private theorem matchProjLeft_hasVar_tmpVar_false {e : HLLC.Expr} {idx j : Nat}
    (he : e.hasVar (tmpVar j) = Bool.false) :
    (HLLC.Expr.matchSum e (tmpVar idx) (.var (tmpVar idx)) (tmpVar idx) .panic).hasVar (tmpVar j) = Bool.false := by
  by_cases hj : tmpVar idx = tmpVar j <;> simp [HLLC.Expr.hasVar, hj, he]

private theorem matchProjRight_hasVar_tmpVar_false {e : HLLC.Expr} {idx j : Nat}
    (he : e.hasVar (tmpVar j) = Bool.false) :
    (HLLC.Expr.matchSum e (tmpVar idx) .panic (tmpVar idx) (.var (tmpVar idx))).hasVar (tmpVar j) = Bool.false := by
  by_cases hj : tmpVar idx = tmpVar j <;> simp [HLLC.Expr.hasVar, hj, he]

private theorem bindValSyms_hasVar_tmpVar_false (v : Val) :
    ∀ {e k : HLLC.Expr} {j : Nat},
      e.hasVar (tmpVar j) = Bool.false → k.hasVar (tmpVar j) = Bool.false →
      (bindValSyms v e k).hasVar (tmpVar j) = Bool.false := by
  induction v with
  | sym _ _ => intro e k j he hk; simp [bindValSyms, HLLC.Expr.hasVar, he, hk]
  | pair v₀ v₁ ih₀ ih₁ => intro e k j he hk; exact ih₀ he (ih₁ he hk)
  | left v _ ih => intro e k j he hk; exact ih (matchProjLeft_hasVar_tmpVar_false he) hk
  | right v _ ih => intro e k j he hk; exact ih (matchProjRight_hasVar_tmpVar_false he) hk
  | borrowMut _ _ ih | loanShr _ _ ih => intro _ _ _ he hk; exact ih he hk
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ _ hk; exact hk

theorem SynthCont.of_finalContHLLC (fd : FunDecl) (absIds : List AbsId) :
    SynthCont (finalContHLLC fd absIds) := by
  let e_ret := if fd.retTy == .unit then HLLC.Expr.val (.lit .unit) else .var (progVar fd.retVar)
  have he_ret : SynthCont e_ret := by
    dsimp only [e_ret]; split
    · exact ⟨SynthExpr.val (m := .any) rfl trivial, fun _ => rfl⟩
    · exact ⟨.var (.any _), fun j => by simp [HLLC.Expr.hasVar, progVar_ne_tmpVar _ j]⟩
  have hbacks : ∀ ids : List AbsId, SynthCont (mkTupleExpr (ids.map (fun id => HLLC.Expr.var (backVar id)))) := by
    intro ids; induction ids with
    | nil => exact ⟨SynthExpr.val (m := .any) rfl trivial, fun _ => rfl⟩
    | cons a rest ih =>
      cases rest with
      | nil => exact ⟨.var (.any _), fun j => by simp [mkTupleExpr, HLLC.Expr.hasVar, backVar_ne_tmpVar a j]⟩
      | cons b rs =>
        refine ⟨.pair (.var (.any _)) ih.synth (fun _ _ _ _ _ _ => trivial), fun j => ?_⟩
        have htl := ih.no_tmp j
        simp only [List.map_cons, mkTupleExpr, HLLC.Expr.hasVar] at htl ⊢
        simp [backVar_ne_tmpVar a j, htl]
  dsimp only [finalContHLLC]
  split
  · generalize hbe : List.map (fun id => HLLC.Expr.var (backVar id)) absIds = backExprs
    cases backExprs with
    | nil => exact he_ret
    | cons hd tl =>
      have hb := hbe ▸ hbacks absIds
      have hret_j : ∀ j, (if fd.retTy == .unit then HLLC.Expr.val (.lit .unit) else .var (progVar fd.retVar)).hasVar (tmpVar j) = Bool.false :=
        he_ret.no_tmp
      refine ⟨.pair he_ret.synth hb.synth (fun _ _ _ _ _ _ => trivial), fun j => ?_⟩
      simp only [HLLC.Expr.hasVar, hret_j j, hb.no_tmp j, Bool.false_or]
  · exact he_ret

private theorem reconstructBorrowedVal_synthLamBody (v : Val) :
    ∀ {M : List (Var × ValMask)} {e_u : HLLC.Expr} {table : List ((Loan × HLLC.Ty) × Var)},
      SynthLamBody M e_u → (∀ q x, (q, x) ∈ table → lookupMask M x = .eq) →
      SynthLamBody M (reconstructBorrowedVal v e_u table) := by
  induction v with
  | loanMut ℓ τ => intro _ _ _ _ ht; exact lookupLoanVarExpr_synthLamBody ht (eraseTySharp_hasNoFn τ)
  | pair v₀ v₁ ih₀ ih₁ =>
    intro _ _ _ he ht; dsimp only [reconstructBorrowedVal]; split
    · exact he
    · exact .pair (ih₀ (.fst he) ht) (ih₁ (.snd he) ht)
  | left v _ ih =>
    intro _ _ _ he ht; dsimp only [reconstructBorrowedVal]; split
    · exact he
    · exact .inl (ih (.matchSum 0 0 he (.var (by simp)) .panic) ht)
  | right v _ ih =>
    intro _ _ _ he ht; dsimp only [reconstructBorrowedVal]; split
    · exact he
    · exact .inr (ih (.matchSum 0 0 he .panic (.var (by simp))) ht)
  | borrowMut _ _ ih | loanShr _ _ ih => intro _ _ _ he ht; exact ih he ht
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => intro _ _ _ he _; exact he

private theorem reconstructBorrowedVal_hasVar_tmpVar_false (v : Val) :
    ∀ {e_u : HLLC.Expr} {table : List ((Loan × HLLC.Ty) × Var)} {j : Nat},
      e_u.hasVar (tmpVar j) = Bool.false → (∀ q x, (q, x) ∈ table → x ≠ tmpVar j) →
      (reconstructBorrowedVal v e_u table).hasVar (tmpVar j) = Bool.false := by
  induction v with
  | loanMut _ _ => intro _ _ _ _ ht; exact lookupLoanVarExpr_hasVar_false ht
  | pair v₀ v₁ ih₀ ih₁ =>
    intro _ _ _ he ht; dsimp only [reconstructBorrowedVal]; split
    · exact he
    · simp only [HLLC.Expr.hasVar, ih₀ (e_u := .fst _) he ht, ih₁ (e_u := .snd _) he ht, Bool.false_or]
  | left v _ ih =>
    intro _ _ _ he ht; dsimp only [reconstructBorrowedVal]; split
    · exact he
    · exact ih (matchProjLeft_hasVar_tmpVar_false he) ht
  | right v _ ih =>
    intro _ _ _ he ht; dsimp only [reconstructBorrowedVal]; split
    · exact he
    · exact ih (matchProjRight_hasVar_tmpVar_false he) ht
  | borrowMut _ _ ih | loanShr _ _ ih => intro _ _ _ he ht; exact ih he ht
  | lit _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => intro _ _ _ he _; exact he

private theorem extractBorrowsMutExprs_synthLamBody (v : Val) :
    ∀ {M : List (Var × ValMask)} {e_u : HLLC.Expr} {table : List ((Loan × HLLC.Ty) × Var)},
      SynthLamBody M e_u → (∀ q x, (q, x) ∈ table → lookupMask M x = .eq) →
      ∀ e ∈ extractBorrowsMutExprs v e_u table, SynthLamBody M e := by
  induction v with
  | borrowMut _ w =>
    intro _ _ _ he ht _ hm; rcases List.mem_singleton.mp hm with rfl
    exact reconstructBorrowedVal_synthLamBody w he ht
  | pair v₀ v₁ ih₀ ih₁ =>
    intro _ _ _ he ht e hm; rcases List.mem_append.mp hm with h₀ | h₁
    · exact ih₀ (.fst he) ht e h₀
    · exact ih₁ (.snd he) ht e h₁
  | left _ _ ih => intro _ _ _ he ht; exact ih (.matchSum 0 0 he (.var (by simp)) .panic) ht
  | right _ _ ih => intro _ _ _ he ht; exact ih (.matchSum 0 0 he .panic (.var (by simp))) ht
  | loanShr _ _ ih => intro _ _ _ he ht; exact ih he ht
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => nofun

private theorem extractBorrowsMutExprs_hasVar_tmpVar_false (v : Val) :
    ∀ {e_u : HLLC.Expr} {table : List ((Loan × HLLC.Ty) × Var)} {j : Nat},
      e_u.hasVar (tmpVar j) = Bool.false → (∀ q x, (q, x) ∈ table → x ≠ tmpVar j) →
      ∀ e ∈ extractBorrowsMutExprs v e_u table, e.hasVar (tmpVar j) = Bool.false := by
  induction v with
  | borrowMut _ w =>
    intro _ _ _ he ht _ hm; rcases List.mem_singleton.mp hm with rfl
    exact reconstructBorrowedVal_hasVar_tmpVar_false w he ht
  | pair v₀ v₁ ih₀ ih₁ =>
    intro _ _ _ he ht e hm; rcases List.mem_append.mp hm with h₀ | h₁
    · exact ih₀ (e_u := .fst _) he ht e h₀
    · exact ih₁ (e_u := .snd _) he ht e h₁
  | left _ _ ih => intro _ _ _ he ht; exact ih (matchProjLeft_hasVar_tmpVar_false he) ht
  | right _ _ ih => intro _ _ _ he ht; exact ih (matchProjRight_hasVar_tmpVar_false he) ht
  | loanShr _ _ ih => intro _ _ _ he ht; exact ih he ht
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => nofun

private theorem mem_zip_snd {α β : Type} {xs : List α} {bs : List β} {a : α} {b : β}
    (h : (a, b) ∈ xs.zip bs) : b ∈ bs := by
  induction xs generalizing bs with
  | nil => cases h
  | cons _ _ ih =>
    cases bs with
    | nil => cases h
    | cons _ _ =>
      rcases List.mem_cons.mp h with heq | htl
      · cases heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih htl)

private theorem ToAbsHLLC.synthExpr {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {k k_out : HLLC.Expr} {idx : Nat} {m : ValMask} (hto : ToAbsHLLC e_u v As k idx k_out)
    (he_idx : ∀ t, idx ≤ t → e_u.hasVar (tmpVar t) = Bool.false)
    {M : List (Var × ValMask)} (hc : EnvMaskClean M) (he : SynthLamBody M e_u)
    (hk : ∀ M', EnvMaskClean M' →
      (∀ j < idx, lookupMask M' (tmpVar j) = lookupMask M (tmpVar j)) → SynthExpr M' k m) :
    SynthExpr M k_out m := by
  induction hto generalizing M with
  | empty _ => exact hk M hc fun _ _ => rfl
  | plain a _ _ | sharedBorrow a _ _ _ | mutLoan a _ _ _ =>
    exact .letIn (SynthExpr.val (m := .any) (by simp [ValSynthLams, hllcValHasNoLam]) trivial)
      (hk _ (hc.cons_backVar a) fun j _ => lookupMask_cons_ne (backVar_ne_tmpVar a j) _ _)
  | @sumLeft _ _ _ _ _ _ idx' _ ih =>
    refine .letIn (SynthLamBody.matchSum (idx' + 1) (idx' + 1) he (.var (by simp)) .panic).to_synthExpr
      (ih (fun t ht => by simp [HLLC.Expr.hasVar, tmpVar_inj]; omega) (hc.cons_eq _) (.var (by simp))
        fun M' hc' hlt' => hk M' hc' fun j hj => (hlt' j (by omega)).trans
          (lookupMask_cons_ne (by simp [tmpVar_inj]; omega) _ _))
  | @sumRight _ _ _ _ _ _ idx' _ ih =>
    refine .letIn (SynthLamBody.matchSum (idx' + 1) (idx' + 1) he .panic (.var (by simp))).to_synthExpr
      (ih (fun t ht => by simp [HLLC.Expr.hasVar, tmpVar_inj]; omega) (hc.cons_eq _) (.var (by simp))
        fun M' hc' hlt' => hk M' hc' fun j hj => (hlt' j (by omega)).trans
          (lookupMask_cons_ne (by simp [tmpVar_inj]; omega) _ _))
  | @pair e_u' _ _ _ _ _ _ _ idx' _ _ _ ih_l ih_r =>
    have he₁ : SynthLamBody ((tmpVar idx', .eq) :: M) e_u' := he.congr_maskRefines fun x hx => by
      by_cases h : tmpVar idx' = x
      · subst h; rw [he_idx idx' (Nat.le_refl _)] at hx; cases hx
      · rw [lookupMask_cons_ne h]; exact .inl rfl
    refine .letIn (SynthLamBody.fst he).to_synthExpr (.letIn (SynthLamBody.snd he₁).to_synthExpr
      (ih_l (fun t ht => by simp [HLLC.Expr.hasVar, tmpVar_inj]; omega)
        ((hc.cons_eq _).cons_eq _) (.var (by rw [lookupMask_cons_ne (by simp [tmpVar_inj])]; simp))
        fun M' hc' hlt' => ih_r (fun t ht => by simp [HLLC.Expr.hasVar, tmpVar_inj]; omega) hc'
          (.var (by rw [hlt' (idx' + 1) (by omega)]; simp))
          fun M'' hc'' hlt'' => hk M'' hc'' fun j hj =>
            (hlt'' j (by omega)).trans ((hlt' j (by omega)).trans
              ((lookupMask_cons_ne (by simp [tmpVar_inj]; omega) _ _).trans
                (lookupMask_cons_ne (by simp [tmpVar_inj]; omega) _ _)))))
  | @sharedLoan e_u' absId _ _ v' _ idx' =>
    have he₀ : SynthLamBody ((tmpVar idx', .eq) :: M) e_u' := he.congr_maskRefines fun x hx => by
      by_cases h : tmpVar idx' = x; (subst h; rw [he_idx idx' (Nat.le_refl _)] at hx; cases hx)
      rw [lookupMask_cons_ne h]; exact .inl rfl
    have hlv : (List.range v'.activeLoansMutTyped.length).map (fun i => tmpVar (idx' + 1 + i)) =
        ((List.range v'.activeLoansMutTyped.length).map (idx' + 1 + ·)).map tmpVar := by simp [List.map_map]
    refine .letIn (.lam (by
      rw [hlv]
      exact SynthLamBody.letTuple_tmpVars _ _ (.var (by simp)) fun M' hm' hj' =>
        SynthLamBody.mkTupleExpr (extractBorrowsMutExprs_synthLamBody v' (he₀.mono_eq hm') fun q x hqx => by
          obtain ⟨k_idx, hk_idx, rfl⟩ := List.mem_map.mp (mem_zip_snd hqx)
          exact hj' k_idx hk_idx)) (.refl .any))
      (hk _ (hc.cons_backVar absId) fun j _ => lookupMask_cons_ne (backVar_ne_tmpVar absId j) _ _)
  | @mutBorrow e_u' _ v' As' absId _ _ _ idx' _ _ _ _ _ =>
    have he₀ : SynthLamBody ((tmpVar idx', .eq) :: M) e_u' := he.congr_maskRefines fun x hx => by
      by_cases h : tmpVar idx' = x; (subst h; rw [he_idx idx' (Nat.le_refl _)] at hx; cases hx)
      rw [lookupMask_cons_ne h]; exact .inl rfl
    let q := ((As'.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped).length
    have hlv : (List.range q).map (fun i => tmpVar (idx' + 1 + i)) =
        ((List.range q).map (idx' + 1 + ·)).map tmpVar := by simp [List.map_map]
    refine .letIn (.lam (by
      rw [hlv]
      exact SynthLamBody.letTuple_tmpVars _ _ (.var (by simp)) fun M' hm' hj' =>
        reconstructBorrowedVal_synthLamBody v' (he₀.mono_eq hm') fun _ x hqx => by
          obtain ⟨k_idx, hk_idx, rfl⟩ := List.mem_map.mp (mem_zip_snd hqx)
          exact hj' k_idx hk_idx) (.refl .any))
      (hk _ (hc.cons_backVar absId) fun j _ => lookupMask_cons_ne (backVar_ne_tmpVar absId j) _ _)

private theorem ToAbsHLLC.hasVar_tmpVar_false {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {k k_out : HLLC.Expr} {idx j : Nat} (hto : ToAbsHLLC e_u v As k idx k_out)
    (he : e_u.hasVar (tmpVar j) = Bool.false) (hk : k.hasVar (tmpVar j) = Bool.false) :
    k_out.hasVar (tmpVar j) = Bool.false := by
  induction hto with
  | empty _ => exact hk
  | plain a _ _ | sharedBorrow a _ _ _ | mutLoan a _ _ _ =>
    simp [HLLC.Expr.hasVar, hk]
  | @sumLeft _ _ _ _ _ _ idx' _ ih =>
    by_cases hj : tmpVar idx' = tmpVar j
    · by_cases hj₁ : tmpVar (idx' + 1) = tmpVar j <;> simp [HLLC.Expr.hasVar, hj, hj₁, he]
    · by_cases hj₁ : tmpVar (idx' + 1) = tmpVar j <;>
        simp [HLLC.Expr.hasVar, hj₁, he, ih (by simp [HLLC.Expr.hasVar, hj]) hk]
  | @sumRight _ _ _ _ _ _ idx' _ ih =>
    by_cases hj : tmpVar idx' = tmpVar j
    · by_cases hj₁ : tmpVar (idx' + 1) = tmpVar j <;> simp [HLLC.Expr.hasVar, hj, hj₁, he]
    · by_cases hj₁ : tmpVar (idx' + 1) = tmpVar j <;>
        simp [HLLC.Expr.hasVar, hj₁, he, ih (by simp [HLLC.Expr.hasVar, hj]) hk]
  | @pair _ _ _ _ _ _ _ _ idx' _ _ _ ih_l ih_r =>
    by_cases hj₀ : tmpVar idx' = tmpVar j
    · simp [HLLC.Expr.hasVar, hj₀, he]
    · by_cases hj₁ : tmpVar (idx' + 1) = tmpVar j
      · simp [HLLC.Expr.hasVar, hj₁, he]
      · simp [HLLC.Expr.hasVar, he,
          ih_l (by simp [HLLC.Expr.hasVar, hj₀]) (ih_r (by simp [HLLC.Expr.hasVar, hj₁]) hk)]
  | @sharedLoan _ absId _ _ v' _ idx' =>
    dsimp only [synthesizeToAbsSharedLoan]
    by_cases hj : tmpVar idx' = tmpVar j
    · simp [HLLC.Expr.hasVar, hj, hk]
    · simp only [HLLC.Expr.hasVar, hk, Bool.and_false, Bool.or_false, Bool.and_eq_false_imp]
      intro _
      refine letTuple_hasVar_false _ _ _ _ (by simp [HLLC.Expr.hasVar, hj]) ?_
      by_cases hm : tmpVar j ∈ (List.range v'.activeLoansMutTyped.length).map (fun i => tmpVar (idx' + 1 + i))
      · exact .inl hm
      · exact .inr (mkTupleExpr_hasVar_false (extractBorrowsMutExprs_hasVar_tmpVar_false v' he
          fun _ _ hqx heq => hm (heq ▸ mem_zip_snd hqx)))
  | @mutBorrow _ _ v' As' absId _ _ _ idx' _ _ _ _ _ =>
    dsimp only [synthesizeToAbsMutBorrow]
    by_cases hj : tmpVar idx' = tmpVar j
    · simp [HLLC.Expr.hasVar, hj, hk]
    · simp only [HLLC.Expr.hasVar, hk, Bool.and_false, Bool.or_false, Bool.and_eq_false_imp]
      intro _
      let q := ((As'.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped).length
      refine letTuple_hasVar_false _ _ _ _ (by simp [HLLC.Expr.hasVar, hj]) ?_
      by_cases hm : tmpVar j ∈ (List.range q).map (fun i => tmpVar (idx' + 1 + i))
      · exact .inl hm
      · exact .inr (reconstructBorrowedVal_hasVar_tmpVar_false v' he
          fun _ _ hqx heq => hm (heq ▸ mem_zip_snd hqx))

private theorem regionAbs_borrowsMutTyped_hasNoFn (A : RegionAbs) :
    ∀ p ∈ A.borrowsMutTyped, hllcTyHasNoFn p.2 = Bool.true := by
  have hv : ∀ (v : Val) p, p ∈ v.activeBorrowsMutTyped → hllcTyHasNoFn p.2 = Bool.true := by
    intro v; induction v with
    | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => nofun
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
    | pair _ _ ih₀ ih₁ =>
      intro p hp; rcases List.mem_append.mp hp with h₀ | h₁; exact ih₀ p h₀; exact ih₁ p h₁
    | borrowMut _ w _ => intro p hp; rcases List.mem_singleton.mp hp with rfl; exact eraseTySharp_hasNoFn w.ty
  intro p hp; obtain ⟨v, _, hvp⟩ := List.mem_flatMap.mp hp; exact hv v p hvp

private theorem HoleOrValToExprHLLC.noTmpVars {Ω : State} {h : Hole} {v : Val} {e : HLLC.Expr}
    (htr : HoleOrValToExprHLLC Ω h v e) : ExprNoTmpVars e := by
  cases htr with
  | someHole hs => exact holeToExprStateHLLC_noTmpVars hs
  | noneHole _ ht => exact ht.noTmpVars

private theorem zip_tmpVar_mask_eq {α : Type} {xs : List α} {js : List Nat} {M : List (Var × ValMask)}
    (hj : ∀ j ∈ js, lookupMask M (tmpVar j) = .eq) {a : α} {x : Var} (hm : (a, x) ∈ xs.zip (js.map tmpVar)) :
    lookupMask M x = .eq := by
  obtain ⟨j, hjm, rfl⟩ := List.mem_map.mp (mem_zip_snd hm); exact hj j hjm

private theorem synthesizeMergeAbsCont_synthContMask (A₀ A₁ A : RegionAbs) {k : HLLC.Expr} {m : ValMask}
    (hk : SynthContMask m k) : SynthContMask m (synthesizeMergeAbsCont A₀ A₁ A k) := by
  unfold synthesizeMergeAbsCont
  let inIdx := (List.range A.numLoansMut).map (1 + ·)
  let outIdx₁ := (List.range A₁.numBorrowsMut).map (1 + A.numLoansMut + ·)
  let outIdx₀ := (List.range A₀.numBorrowsMut).map (1 + A.numLoansMut + A₁.numBorrowsMut + ·)
  have hi : (List.range A.numLoansMut).map (fun i => tmpVar (1 + i)) = inIdx.map tmpVar := by simp [inIdx, List.map_map]
  have ho₁ : (List.range A₁.numBorrowsMut).map (fun i => tmpVar (1 + A.numLoansMut + i)) = outIdx₁.map tmpVar := by simp [outIdx₁, List.map_map]
  have ho₀ : (List.range A₀.numBorrowsMut).map (fun i => tmpVar (1 + A.numLoansMut + A₁.numBorrowsMut + i)) = outIdx₀.map tmpVar := by simp [outIdx₀, List.map_map]
  refine ⟨fun M hc => .letIn (.lam (by
    rw [hi, ho₁, ho₀]
    refine SynthLamBody.letTuple_tmpVars _ _ (.var (by simp)) fun M₁ _ hj_in =>
      SynthLamBody.letTuple_tmpVars _ _ (.appBack A₁.absId (.mkTupleExpr fun e he => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact lookupLoanVarExpr_synthLamBody (fun _ _ h => zip_tmpVar_mask_eq hj_in h)
          (regionAbs_loansMutTyped_hasNoFn A₁ p hp))) fun M₂ hm₂ hj_o₁ =>
        SynthLamBody.letTuple_tmpVars _ _ (.appBack A₀.absId (.mkTupleExpr fun e he => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
          exact lookupLoanVarExpr_synthLamBody (fun _ _ h => by
            rcases List.mem_append.mp h with h₁ | h₂
            · exact zip_tmpVar_mask_eq hj_o₁ h₁
            · exact hm₂ _ (zip_tmpVar_mask_eq hj_in h₂))
            (regionAbs_loansMutTyped_hasNoFn A₀ p hp))) fun M₃ hm₃ hj_o₀ =>
          .mkTupleExpr fun e he => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
            exact lookupLoanVarExpr_synthLamBody (fun _ _ h => by
              rcases List.mem_append.mp h with h₀ | h₁
              · exact zip_tmpVar_mask_eq hj_o₀ h₀
              · exact hm₃ _ (zip_tmpVar_mask_eq hj_o₁ h₁))
              (regionAbs_borrowsMutTyped_hasNoFn A p hp)) (.refl .any))
    (hk.1 _ (hc.cons_backVar A.absId)), fun j => ?_⟩
  by_cases hj0 : tmpVar 0 = tmpVar j
  · simp [HLLC.Expr.hasVar, hj0, hk.2 j]
  · simp only [HLLC.Expr.hasVar, hk.2 j, Bool.and_false, Bool.or_false, Bool.and_eq_false_imp]
    intro _
    refine letTuple_hasVar_false _ _ _ _ (by simp [HLLC.Expr.hasVar, hj0]) ?_
    by_cases h_in : tmpVar j ∈ (List.range A.numLoansMut).map (fun i => tmpVar (1 + i))
    · exact .inl h_in
    · right; refine letTuple_hasVar_false _ _ _ _ (by
        simp only [HLLC.Expr.hasVar]; rw [beq_eq_false_iff_ne.mpr (backVar_ne_tmpVar A₁.absId j), Bool.false_or]
        exact mkTupleExpr_hasVar_false fun e he => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
          exact lookupLoanVarExpr_hasVar_false fun _ _ h heq => h_in (heq ▸ mem_zip_snd h)) ?_
      by_cases h_o₁ : tmpVar j ∈ (List.range A₁.numBorrowsMut).map (fun i => tmpVar (1 + A.numLoansMut + i))
      · exact .inl h_o₁
      · right; refine letTuple_hasVar_false _ _ _ _ (by
          simp only [HLLC.Expr.hasVar]; rw [beq_eq_false_iff_ne.mpr (backVar_ne_tmpVar A₀.absId j), Bool.false_or]
          exact mkTupleExpr_hasVar_false fun e he => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
            exact lookupLoanVarExpr_hasVar_false fun _ _ h heq => by
              rcases List.mem_append.mp h with h₁ | h₂
              · exact h_o₁ (heq ▸ mem_zip_snd h₁)
              · exact h_in (heq ▸ mem_zip_snd h₂)) ?_
        by_cases h_o₀ : tmpVar j ∈ (List.range A₀.numBorrowsMut).map (fun i => tmpVar (1 + A.numLoansMut + A₁.numBorrowsMut + i))
        · exact .inl h_o₀
        · right; exact mkTupleExpr_hasVar_false fun e he => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
            exact lookupLoanVarExpr_hasVar_false fun _ _ h heq => by
              rcases List.mem_append.mp h with h₀ | h₁
              · exact h_o₀ (heq ▸ mem_zip_snd h₀)
              · exact h_o₁ (heq ▸ mem_zip_snd h₁)

private theorem synthesizeAbsPermCont_synthContMask (A : RegionAbs) (vals' : List Val) {k : HLLC.Expr} {m : ValMask}
    (hk : SynthContMask m k) : SynthContMask m (synthesizeAbsPermCont A vals' k) := by
  unfold synthesizeAbsPermCont
  let A' : RegionAbs := { A with vals := vals' }
  let inIdx := (List.range A'.loansMutTyped.length).map (1 + ·)
  let outIdx := (List.range A.borrowsMutTyped.length).map (1 + A'.loansMutTyped.length + ·)
  have hi : (List.range A'.loansMutTyped.length).map (fun i => tmpVar (1 + i)) = inIdx.map tmpVar := by simp [inIdx, List.map_map]
  have ho : (List.range A.borrowsMutTyped.length).map (fun i => tmpVar (1 + A'.loansMutTyped.length + i)) = outIdx.map tmpVar := by simp [outIdx, List.map_map]
  refine ⟨fun M hc => .letIn (.lam (by
    rw [hi, ho]
    refine SynthLamBody.letTuple_tmpVars _ _ (.var (by simp)) fun M₁ _ hj_in =>
      SynthLamBody.letTuple_tmpVars _ _ (.appBack A.absId (.mkTupleExpr fun e he => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact lookupLoanVarExpr_synthLamBody (fun _ _ h => zip_tmpVar_mask_eq hj_in h)
          (regionAbs_loansMutTyped_hasNoFn A p hp))) fun M₂ _ hj_out =>
        .mkTupleExpr fun e he => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
          exact lookupLoanVarExpr_synthLamBody (fun _ _ h => zip_tmpVar_mask_eq hj_out h)
            (regionAbs_borrowsMutTyped_hasNoFn A' p hp)) (.refl .any))
    (hk.1 _ (hc.cons_backVar A.absId)), fun j => ?_⟩
  by_cases hj0 : tmpVar 0 = tmpVar j
  · simp [HLLC.Expr.hasVar, hj0, hk.2 j]
  · simp only [HLLC.Expr.hasVar, hk.2 j, Bool.and_false, Bool.or_false, Bool.and_eq_false_imp]
    intro _
    refine letTuple_hasVar_false _ _ _ _ (by simp [HLLC.Expr.hasVar, hj0]) ?_
    by_cases h_in : tmpVar j ∈ (List.range A'.loansMutTyped.length).map (fun i => tmpVar (1 + i))
    · exact .inl h_in
    · right; refine letTuple_hasVar_false _ _ _ _ (by
        simp only [HLLC.Expr.hasVar]; rw [beq_eq_false_iff_ne.mpr (backVar_ne_tmpVar A.absId j), Bool.false_or]
        exact mkTupleExpr_hasVar_false fun e he => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
          exact lookupLoanVarExpr_hasVar_false fun _ _ h heq => h_in (heq ▸ mem_zip_snd h)) ?_
      by_cases h_out : tmpVar j ∈ (List.range A.borrowsMutTyped.length).map (fun i => tmpVar (1 + A'.loansMutTyped.length + i))
      · exact .inl h_out
      · right; exact mkTupleExpr_hasVar_false fun e he => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
          exact lookupLoanVarExpr_hasVar_false fun _ _ h heq => h_out (heq ▸ mem_zip_snd h)

theorem StateRelHLLC.preserves_synthContMask {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr} {m : ValMask}
    (hrel : StateRelHLLC Ω₀ Ω₁ k₁ k₀) (hk₁ : SynthContMask m k₁) : SynthContMask m k₀ := by
  induction hrel with
  | refl _ _ | clearAbs _ _ _ | freshSharedLoan _ _ _ _ _ _ _
  | absEndSharedLoan _ _ _ _ _ _ | absEndDupSharedBorrow _ _ _ _
  | absClearValue _ _ _ _ | absDeconstructPair _ _ _ _ _
  | absDeconstructSum _ _ _ _ _ | substLoan _ _ | botCongr _ _ _ _ | borrowCongr _ _ _ _ => exact hk₁
  | trans _ _ ih₀₁ ih₁₂ => exact ih₀₁ (ih₁₂ hk₁)
  | @toSymbolic _ _ _ _ σ _ _ _ _ _ _ _ he _ _ _ =>
    exact ⟨fun M hc => .letIn (he.synthLamBody hc.toMaskEnvClean).to_synthExpr (hk₁.1 _ (hc.cons_eq _)),
      fun j => by simp [HLLC.Expr.hasVar, he.noTmpVars j, hk₁.2 j]⟩
  | @moveValue _ _ _ _ u _ _ _ _ _ _ _ _ _ he _ _ _
  | @reborrowMutBorrow _ _ _ _ _ _ _ u _ _ _ _ _ _ he _ _ _
  | @freshSharedBorrow _ _ _ _ u _ _ _ _ _ he _ =>
    exact ⟨fun M hc => .letIn (he.synthLamBody hc.toMaskEnvClean).to_synthExpr (hk₁.1 _ (hc.cons_eq _)),
      fun j => by simp [HLLC.Expr.hasVar, he.noTmpVars j, hk₁.2 j]⟩
  | @anonValue _ u _ _ _ _ _ he =>
    exact ⟨fun M hc => .letIn (he.synthLamBody hc.toMaskEnvClean).to_synthExpr (hk₁.1 _ (hc.cons_eq _)),
      fun j => by simp [HLLC.Expr.hasVar, he.noTmpVars j, hk₁.2 j]⟩
  | @freshMutLoan _ _ h_hole v_f _ τ u _ _ _ _ _ _ he _ _ _ _ =>
    refine ⟨fun M hc => .letIn (he.synthLamBody hc.toMaskEnvClean).to_synthExpr ?_, fun j => ?_⟩
    · cases h_hole with
      | id id_root =>
        dsimp only; split
        · exact .letIn (SynthExpr.val (m := .eq) (valSynthLams_of_hasNoLam _ (defaultHLLCVal_hasNoLam τ)) rfl)
            (hk₁.1 _ ((hc.cons_eq _).cons_eq _))
        · exact hk₁.1 _ (hc.cons_eq _)
      | _ => exact hk₁.1 _ (hc.cons_eq _)
    · cases h_hole with
      | id id_root =>
        dsimp only; split
        · simp [HLLC.Expr.hasVar, he.noTmpVars j, hk₁.2 j]
        · simp [HLLC.Expr.hasVar, he.noTmpVars j, hk₁.2 j]
      | _ => simp [HLLC.Expr.hasVar, he.noTmpVars j, hk₁.2 j]
  | @toAbs _ u _ _ _ _ _ htoAbs _ _ =>
    exact ⟨fun M hc => htoAbs.synthExpr (fun _ _ => by simp [HLLC.Expr.hasVar, anonVar_ne_tmpVar u])
        hc (.var (hc.toMaskEnvClean.1 (.unnamed u))) (fun M' hc' _ => hk₁.1 M' hc'),
      fun j => htoAbs.hasVar_tmpVar_false (by simp [HLLC.Expr.hasVar, anonVar_ne_tmpVar u j]) (hk₁.2 j)⟩
  | mergeAbs _ _ _ hmerge _ _ _ _ _ =>
    cases hmerge with | mk _ => exact synthesizeMergeAbsCont_synthContMask _ _ _ hk₁
  | @reborrowSharedLoan _ _ _ _ _ _ _ _ _ v_fr _ absId _ _ _ _ _ _ _ _ _ _ he _ _ _ _ _ _ _ _
  | @reborrowSharedBorrow _ _ _ _ _ _ _ _ _ v_fr _ absId _ _ _ _ _ _ _ _ _ he _ _ _ _ _ _ _ =>
    exact ⟨fun M hc => bindValSyms_synthExpr v_fr hc (he.synthLamBody hc.toMaskEnvClean).to_synthExpr
        (fun M' hc' _ => .letIn (SynthExpr.val (m := .any) rfl trivial) (hk₁.1 _ (hc'.cons_backVar absId))),
      fun j => bindValSyms_hasVar_tmpVar_false v_fr (he.noTmpVars j)
        (by simp [HLLC.Expr.hasVar, hk₁.2 j])⟩
  | absPerm _ _ _ => exact synthesizeAbsPermCont_synthContMask _ _ hk₁

theorem StateRelHLLC.preserves_synthCont {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (hrel : StateRelHLLC Ω₀ Ω₁ k₁ k₀) (hk₁ : SynthCont k₁) : SynthCont k₀ :=
  (hrel.preserves_synthContMask hk₁.to_synthContMask).to_synthCont

private theorem BindShrReleasesHLLC.noTmpVars {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k e : HLLC.Expr}
    (hshr : BindShrReleasesHLLC Ω_rem shrPairs k e) (hk : ExprNoTmpVars k) : ExprNoTmpVars e := by
  induction hshr with
  | nil _ => exact hk
  | cons he _ ih => intro j; simp [HLLC.Expr.hasVar, he.noTmpVars j, (ih hk) j]

private theorem applyReorgEndMut_synthContMask (Ω : State) (h_loan h_borrow : Hole)
    {k : HLLC.Expr} {m : ValMask} (hk : SynthContMask m k) :
    SynthContMask m (applyReorgEndMut Ω h_loan h_borrow k) := by
  unfold applyReorgEndMut
  cases hsome : holeToExprStateHLLC Ω h_borrow with
  | none => exact hk
  | some e_v =>
    have he_nt := holeToExprStateHLLC_noTmpVars hsome
    dsimp only; split
    · rename_i _ absId _ _
      split
      · rename_i _ _ _ A ℓ τ _ v _ _ _
        cases h1 : Ω.update h_borrow (.bot (.refMut 0 v.ty)) with
        | none => exact hk
        | some Ω₁ =>
          dsimp only
          cases h2 : Ω₁.update h_loan v with
          | none => exact hk
          | some Ω' =>
            dsimp only
            cases h3 : Ω'.findAbs? absId with
            | none => exact hk
            | some A' =>
              dsimp only
              let remIdx := (List.range A'.numLoansMut).map (1 + ·)
              have hr : (List.range A'.numLoansMut).map (fun j => tmpVar (1 + j)) = remIdx.map tmpVar := by
                simp [remIdx, List.map_map]
              refine ⟨fun M hc => .letIn (.lam (by
                rw [hr]
                refine SynthLamBody.letTuple_tmpVars _ _ (.var (by simp)) fun M₁ hm₁ hj_rem =>
                  .appBack absId (.mkTupleExpr fun e he => ?_)
                obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
                refine SynthLamBody.lookupLoanExpr (fun _ e_t hmt => ?_) (regionAbs_loansMutTyped_hasNoFn A p hp)
                rcases List.mem_cons.mp hmt with hhd | htl
                · injection hhd with _ heq; subst heq
                  exact (holeToExprStateHLLC_synthLamBody (hc.cons_tmpVar 0 .eq).toMaskEnvClean hsome).mono_eq hm₁
                · obtain ⟨⟨_, x₀⟩, hxz, hp'⟩ := List.mem_map.mp htl
                  injection hp' with _ heq; subst heq
                  exact .var (zip_tmpVar_mask_eq hj_rem hxz)) (.refl .any))
                (hk.1 _ (hc.cons_backVar absId)), fun j => ?_⟩
              by_cases hj0 : tmpVar 0 = tmpVar j
              · simp [HLLC.Expr.hasVar, hj0, hk.2 j]
              · simp only [HLLC.Expr.hasVar, hk.2 j, Bool.and_false, Bool.or_false, Bool.and_eq_false_imp]
                intro _
                refine letTuple_hasVar_false _ _ _ _ (by simp [HLLC.Expr.hasVar, hj0]) ?_
                by_cases h_in : tmpVar j ∈ (List.range A'.numLoansMut).map (fun i => tmpVar (1 + i))
                · exact .inl h_in
                · right
                  simp only [HLLC.Expr.hasVar]; rw [beq_eq_false_iff_ne.mpr (backVar_ne_tmpVar absId j), Bool.false_or]
                  refine mkTupleExpr_hasVar_false fun e he => ?_
                  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
                  refine lookupLoanExpr_hasVar_false fun _ e_t hmt => ?_
                  rcases List.mem_cons.mp hmt with hhd | htl
                  · injection hhd with _ heq; subst heq; exact he_nt j
                  · obtain ⟨⟨_, x₀⟩, hxz, hp'⟩ := List.mem_map.mp htl
                    injection hp' with _ heq; subst heq
                    exact beq_eq_false_iff_ne.mpr fun hE => h_in (hE ▸ mem_zip_snd hxz)
      · exact hk
    · cases hupd : holeUpdateExprHLLC h_loan e_v with
      | none => exact hk
      | some pair =>
        rcases pair with ⟨x_root, e_upd⟩
        exact ⟨fun M hc => .letIn
            (holeUpdateExprHLLC_synthExpr hc.toMaskEnvClean
              (holeToExprStateHLLC_synthLamBody hc.toMaskEnvClean hsome).to_synthExpr hupd).2
            (hk.1 _ (hc.cons_eq _)),
          fun j => by simp [HLLC.Expr.hasVar, holeUpdateExprHLLC_noTmpVars he_nt hupd j, hk.2 j]⟩

private theorem applyReorgEndAbs_synthContMask (A : RegionAbs) (pairs : List (Unnamed × SymId × Ty))
    {k_shr : HLLC.Expr} {m : ValMask} (hk : SynthContMask m k_shr) :
    SynthContMask m (applyReorgEndAbs A pairs k_shr) := by
  have halias : SynthContMask m (pairs.foldr (fun (u, σ, _) acc => HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr) := by
    induction pairs with
    | nil => exact hk
    | cons hd tl ih =>
      rcases hd with ⟨u, σ, _⟩
      exact ⟨fun M hc => .letIn (.var (hc.toMaskEnvClean.2 σ ▸ .refl .eq)) (ih.1 _ (hc.cons_eq _)),
        fun j => by simp [HLLC.Expr.hasVar, symVar_ne_tmpVar σ j, ih.2 j]⟩
  refine ⟨fun M hc => SynthExpr.letTuple_eq _ 1 hc (SynthLamBody.appBack A.absId (.val rfl)).to_synthExpr halias.1,
    fun j => letTuple_hasVar_false _ _ _ 1 ?_ (.inr (halias.2 j))⟩
  simp [HLLC.Expr.hasVar, backVar_ne_tmpVar A.absId j]

theorem ReorgHLLCM.preserves_synthContMask {m_mode : SymMode} {Ω₀ Ω₁ : State} {k e : HLLC.Expr} {m : ValMask}
    (hreorg : ReorgHLLCM m_mode Ω₀ Ω₁ k e) (hk : SynthContMask m k) : SynthContMask m e := by
  induction hreorg with
  | endSharedReservedBorrow _ _ _ _ _ _ | endSharedLoan _ _ _ _ _ | activateReserved _ _ _ _ _ _ _ _ _ _ _ _ _ | none =>
    exact hk
  | seq _ _ ih₁ ih₂ => exact ih₁ (ih₂ hk)
  | endMutBorrow => exact applyReorgEndMut_synthContMask _ _ _ hk
  | @expandPair Ω _ h _ σ₀ σ₁ _ _ _ _ _ _ _ _ _ =>
    unfold applyReorgExpandPair
    have hs : ∀ M, MaskEnvClean M → SynthLamBody M ((holeToExprStateHLLC Ω h).getD (.val (.lit .unit))) := by
      intro M hc; cases hh : holeToExprStateHLLC Ω h with
      | none => exact .val rfl
      | some eh => exact holeToExprStateHLLC_synthLamBody hc hh
    have hnt : ExprNoTmpVars ((holeToExprStateHLLC Ω h).getD (.val (.lit .unit))) := by
      cases hh : holeToExprStateHLLC Ω h with
      | none => exact fun _ => rfl
      | some eh => exact holeToExprStateHLLC_noTmpVars hh
    exact ⟨fun M hc => .letIn (SynthLamBody.fst (hs M hc.toMaskEnvClean)).to_synthExpr
        (.letIn (SynthLamBody.snd (hs _ (hc.cons_eq _).toMaskEnvClean)).to_synthExpr
          (hk.1 _ ((hc.cons_eq _).cons_eq _))),
      fun j => by simp [HLLC.Expr.hasVar, hnt j, hk.2 j]⟩
  | endAbstraction _ _ _ hshr _ =>
    exact applyReorgEndAbs_synthContMask _ _ ⟨fun _ hc => hshr.synthExpr hc hk.1, hshr.noTmpVars hk.2⟩

theorem ReorgHLLCM.preserves_synthCont {m_mode : SymMode} {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLCM m_mode Ω₀ Ω₁ k e) (hk : SynthCont k) : SynthCont e :=
  (hreorg.preserves_synthContMask hk.to_synthContMask).to_synthCont

theorem ReorgHLLC.preserves_synthCont {Ω₀ Ω₁ : State} {k e : HLLC.Expr}
    (hreorg : ReorgHLLC Ω₀ Ω₁ k e) (hk : SynthCont k) : SynthCont e :=
  ReorgHLLCM.preserves_synthCont hreorg hk

private theorem translatePlace_synthLamBody {M : List (Var × ValMask)} (hc : MaskEnvClean M)
    (Ω : State) (p : Place) : SynthLamBody M (translatePlace Ω p) := by
  induction p with
  | var x _ => exact .var (hc.1 (.var x))
  | deref _ ih => exact ih
  | proj p δ ih =>
    cases δ <;> dsimp only [translatePlace]
    · exact .fst ih
    · exact .snd ih
    · cases readPlace? Ω .imm (.proj p .left) with
      | none => exact .matchSum 0 0 ih (.var (by simp)) .panic
      | some v =>
        dsimp only; split
        · exact .var (hc.2 _)
        · exact .matchSum 0 0 ih (.var (by simp)) .panic
    · cases readPlace? Ω .imm (.proj p .right) with
      | none => exact .matchSum 0 0 ih .panic (.var (by simp))
      | some v =>
        dsimp only; split
        · exact .var (hc.2 _)
        · exact .matchSum 0 0 ih .panic (.var (by simp))

private theorem translatePlace_noTmpVars (Ω : State) (p : Place) :
    ExprNoTmpVars (translatePlace Ω p) := by
  induction p with
  | var x _ => intro j; simp [translatePlace, HLLC.Expr.hasVar, progVar_ne_tmpVar x j]
  | deref _ ih => exact ih
  | proj p δ ih =>
    intro j; cases δ <;> dsimp only [translatePlace]
    · exact ih j
    · exact ih j
    · cases readPlace? Ω .imm (.proj p .left) with
      | none => exact matchProjLeft_hasVar_tmpVar_false (ih j)
      | some v =>
        dsimp only; split
        · simp [HLLC.Expr.hasVar, symVar_ne_tmpVar _ j]
        · exact matchProjLeft_hasVar_tmpVar_false (ih j)
    · cases readPlace? Ω .imm (.proj p .right) with
      | none => exact matchProjRight_hasVar_tmpVar_false (ih j)
      | some v =>
        dsimp only; split
        · simp [HLLC.Expr.hasVar, symVar_ne_tmpVar _ j]
        · exact matchProjRight_hasVar_tmpVar_false (ih j)

private theorem translatePlaceUpdate_synthLamBody {M : List (Var × ValMask)} (hc : MaskEnvClean M)
    (Ω : State) (p : Place) : ∀ {v : HLLC.Expr}, SynthLamBody M v →
      SynthLamBody M (translatePlaceUpdate Ω p v) := by
  induction p with
  | var _ _ => intro _ hv; exact hv
  | deref _ ih => intro _ hv; exact ih hv
  | proj p δ ih =>
    intro _ hv; cases δ <;> dsimp only [translatePlaceUpdate]
    · exact ih (.pair hv (.snd (translatePlace_synthLamBody hc Ω p)))
    · exact ih (.pair (.fst (translatePlace_synthLamBody hc Ω p)) hv)
    · exact ih (.inl hv)
    · exact ih (.inr hv)

private theorem translatePlaceUpdate_hasVar_tmpVar_false (Ω : State) (p : Place) :
    ∀ {v : HLLC.Expr} {j : Nat}, v.hasVar (tmpVar j) = Bool.false →
      (translatePlaceUpdate Ω p v).hasVar (tmpVar j) = Bool.false := by
  induction p with
  | var _ _ => intro _ _ hv; exact hv
  | deref _ ih => intro _ _ hv; exact ih hv
  | proj p δ ih =>
    intro _ j hv; cases δ <;> dsimp only [translatePlaceUpdate]
    · exact ih (by simp [HLLC.Expr.hasVar, hv, translatePlace_noTmpVars Ω p j])
    · exact ih (by simp [HLLC.Expr.hasVar, translatePlace_noTmpVars Ω p j, hv])
    · exact ih hv
    · exact ih hv

private theorem translateOperand_synthLamBody {M : List (Var × ValMask)} (hc : MaskEnvClean M)
    (Ω : State) (op : Operand) : SynthLamBody M (translateOperand Ω op) := by
  induction op with
  | move p | copy p => exact translatePlace_synthLamBody hc Ω p
  | lit l => cases l <;> exact .val rfl
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁

private theorem translateOperand_noTmpVars (Ω : State) (op : Operand) :
    ExprNoTmpVars (translateOperand Ω op) := by
  induction op with
  | move p | copy p => exact translatePlace_noTmpVars Ω p
  | lit l => cases l <;> exact fun _ => rfl
  | left _ _ ih | right _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => intro j; simp [translateOperand, HLLC.Expr.hasVar, ih₀ j, ih₁ j]

private theorem translateRval_synthLamBody {M : List (Var × ValMask)} (hc : MaskEnvClean M)
    (Ω : State) (rv : Rval) : SynthLamBody M (translateRval Ω rv) := by
  cases rv with
  | op op => exact translateOperand_synthLamBody hc Ω op
  | unop _ op => exact .unop (translateOperand_synthLamBody hc Ω op)
  | binop _ op₀ op₁ =>
    exact .binop (translateOperand_synthLamBody hc Ω op₀) (translateOperand_synthLamBody hc Ω op₁)
  | mutBorrow p | sharedBorrow p | reservedBorrow p | rawPtr p =>
    exact translatePlace_synthLamBody hc Ω p

private theorem translateRval_noTmpVars (Ω : State) (rv : Rval) :
    ExprNoTmpVars (translateRval Ω rv) := by
  cases rv with
  | op op => exact translateOperand_noTmpVars Ω op
  | unop _ op => exact translateOperand_noTmpVars Ω op
  | binop _ op₀ op₁ =>
    intro j; simp [translateRval, HLLC.Expr.hasVar, translateOperand_noTmpVars Ω op₀ j,
      translateOperand_noTmpVars Ω op₁ j]
  | mutBorrow p | sharedBorrow p | reservedBorrow p | rawPtr p =>
    exact translatePlace_noTmpVars Ω p

private theorem letTuple_eq_keep (xs : List Var) :
    ∀ {M : List (Var × ValMask)} {e_tup body : HLLC.Expr} {m : ValMask} (tmpBase : Nat),
      EnvMaskClean M → SynthExpr M e_tup .eq →
      (∀ M', EnvMaskClean M' →
        (∀ z, (∀ x ∈ xs, x ≠ z) → (∀ k, tmpVar (tmpBase + k) ≠ z) → lookupMask M' z = lookupMask M z) →
        SynthExpr M' body m) →
      SynthExpr M (letTuple xs e_tup body tmpBase) m := by
  induction xs with
  | nil =>
    intro M _ _ _ tmpBase hc he hb
    exact .letIn he (hb _ (hc.cons_eq _) fun z _ ht => lookupMask_cons_ne (by simpa using ht 0) _ _)
  | cons x rest ih =>
    intro M _ _ _ tmpBase hc he hb
    cases rest with
    | nil =>
      exact .letIn he (hb _ (hc.cons_eq _) fun z hx _ => lookupMask_cons_ne (hx x List.mem_cons_self) _ _)
    | cons r rs =>
      have hfst : SynthExpr ((tmpVar tmpBase, .eq) :: M) (.fst (.var (tmpVar tmpBase))) .eq :=
        .fst (.var (by simp; exact fun v₀ _ h => by subst h; cases v₀ <;> trivial)) (.refl .eq)
      have hsnd : SynthExpr ((x, .eq) :: (tmpVar tmpBase, .eq) :: M) (.snd (.var (tmpVar tmpBase))) .eq :=
        .snd (.var (by rw [lookupMask_cons_eq_of_eq (by simp)]; exact fun v₀ _ h => by subst h; cases v₀ <;> trivial))
          (.refl .eq)
      refine .letIn he (.letIn hfst (ih (tmpBase + 1) ((hc.cons_eq _).cons_eq _) hsnd fun M' hc' hm' =>
        hb M' hc' fun z hx ht => (hm' z (fun y hy => hx y (.tail _ hy))
          fun k => by simpa [Nat.add_assoc, Nat.add_comm 1 k] using ht (k + 1)).trans ?_))
      rw [lookupMask_cons_ne (hx x List.mem_cons_self), lookupMask_cons_ne (by simpa using ht 0)]

private theorem letTuple_tmp0_synthExpr {M : List (Var × ValMask)} {bs : List Var}
    {e_tup body : HLLC.Expr} {m : ValMask} (hc : EnvMaskClean M) (he : SynthExpr M e_tup .eq)
    (hbs : ∀ b ∈ bs, b ≠ tmpVar 0)
    (hb : ∀ M', EnvMaskClean M' → lookupMask M' (tmpVar 0) = .eq → SynthExpr M' body m) :
    SynthExpr M (letTuple (tmpVar 0 :: bs) e_tup body 1) m := by
  cases bs with
  | nil => exact .letIn he (hb _ (hc.cons_eq _) (by simp))
  | cons b₀ br =>
    have hfst : SynthExpr ((tmpVar 1, .eq) :: M) (.fst (.var (tmpVar 1))) .eq :=
      .fst (.var (by simp; exact fun v₀ _ h => by subst h; cases v₀ <;> trivial)) (.refl .eq)
    have hsnd : SynthExpr ((tmpVar 0, .eq) :: (tmpVar 1, .eq) :: M) (.snd (.var (tmpVar 1))) .eq :=
      .snd (.var (by rw [lookupMask_cons_eq_of_eq (by simp)]; exact fun v₀ _ h => by subst h; cases v₀ <;> trivial))
        (.refl .eq)
    refine .letIn he (.letIn hfst (letTuple_eq_keep (b₀ :: br) 2 ((hc.cons_eq _).cons_eq _) hsnd
      fun M' hc' hm' => hb M' hc' ?_))
    rw [hm' (tmpVar 0) hbs fun k hk => by have := tmpVar_inj.mp hk; omega]; simp

private theorem hasVar_letIn_eq (z y : Var) (a b : HLLC.Expr) :
    (HLLC.Expr.letIn y a b).hasVar z = (a.hasVar z || (y != z && b.hasVar z)) := rfl

private theorem applyAssignHLLC_synthContMask (Ω : State) (p : Place) (rv : Rval)
    (v v_p : Val) (u : Unnamed) {k : HLLC.Expr} {m : ValMask} {tmpIdx : Nat} (hk : SynthContMask m k) :
    SynthContMask m (applyAssignHLLC Ω p rv v v_p u k tmpIdx) := by
  unfold applyAssignHLLC; dsimp only
  have hkeval : SynthContMask m
      (.letIn (tmpAssnVar tmpIdx) (translateRval Ω rv)
        (match rv with
        | .op _ | .unop _ _ | .binop _ _ _ =>
          bindValSyms v (.var (tmpAssnVar tmpIdx)) (.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpAssnVar tmpIdx))) k)
        | _ => .letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpAssnVar tmpIdx))) k)) := by
    refine ⟨fun M hc => .letIn (translateRval_synthLamBody hc.toMaskEnvClean Ω rv).to_synthExpr ?_, fun j => ?_⟩
    · have kupd : ∀ {M'}, EnvMaskClean M' → lookupMask M' (tmpAssnVar tmpIdx) = .eq →
          SynthExpr M' (.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpAssnVar tmpIdx))) k) m :=
        fun hc' hlk => .letIn (translatePlaceUpdate_synthLamBody hc'.toMaskEnvClean Ω p (.var hlk)).to_synthExpr
          (hk.1 _ (hc'.cons_eq _))
      cases rv with
      | op _ | unop _ _ | binop _ _ _ =>
        refine bindValSyms_synthExpr v (hc.cons_eq _) (.var (by simp; exact .refl .eq)) fun M' hc' hm' =>
          kupd hc' ((hm' (tmpAssnVar tmpIdx) fun σ h => (symVar_ne_tmpAssnVar σ tmpIdx h.symm)).trans (by simp))
      | mutBorrow _ | sharedBorrow _ | reservedBorrow _ | rawPtr _ =>
        exact kupd (hc.cons_eq _) (by simp)
    · have htrv := translateRval_noTmpVars Ω rv j
      have hj : tmpAssnVar tmpIdx ≠ tmpVar j := (tmpVar_ne_tmpAssnVar j tmpIdx).symm
      have hvar_tmp : (HLLC.Expr.var (tmpAssnVar tmpIdx)).hasVar (tmpVar j) = Bool.false := beq_eq_false_iff_ne.mpr hj
      have hkupd : (HLLC.Expr.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var (tmpAssnVar tmpIdx))) k).hasVar
          (tmpVar j) = Bool.false := by
        simp [HLLC.Expr.hasVar, translatePlaceUpdate_hasVar_tmpVar_false Ω p hvar_tmp, hk.2 j]
      cases rv with
      | op _ | unop _ _ | binop _ _ _ =>
        rw [hasVar_letIn_eq, htrv, bindValSyms_hasVar_tmpVar_false v hvar_tmp hkupd]; simp
      | mutBorrow _ | sharedBorrow _ | reservedBorrow _ | rawPtr _ =>
        rw [hasVar_letIn_eq, htrv, hkupd]; simp
  split
  · exact hkeval
  · exact ⟨fun M hc => .letIn (translatePlace_synthLamBody hc.toMaskEnvClean Ω p).to_synthExpr
      (hkeval.1 _ (hc.cons_eq _)),
      fun j => by
        rw [hasVar_letIn_eq, translatePlace_noTmpVars Ω p j, Bool.false_or]
        exact Bool.and_eq_false_imp.mpr fun _ => hkeval.2 j⟩

private theorem translateOperandList_synthExprArgs {M : List (Var × ValMask)} (hc : MaskEnvClean M)
    (Ω : State) : ∀ args : List Operand, SynthExprArgs M (args.map (translateOperand Ω))
  | [] => .nil
  | op :: rest => .cons (translateOperand_synthLamBody hc Ω op).to_synthExpr
      (translateOperandList_synthExprArgs hc Ω rest)

private theorem translateOperandList_hasVar_false (Ω : State) :
    ∀ (args : List Operand) (j : Nat),
      HLLC.Expr.hasVarList (tmpVar j) (args.map (translateOperand Ω)) = Bool.false
  | [], _ => rfl
  | op :: rest, j => by
    simp [HLLC.Expr.hasVarList, translateOperand_noTmpVars Ω op j, translateOperandList_hasVar_false Ω rest j]

private theorem applyCallSymbolicHLLC_synthContMask (Ω : State) (dest : Place) (fnName : FunName)
    (args : List Operand) (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
    {k : HLLC.Expr} {m : ValMask} (hk : SynthContMask m k) :
    SynthContMask m (applyCallSymbolicHLLC Ω dest fnName args fd As v_out v_p u k) := by
  unfold applyCallSymbolicHLLC buildCallExpr; dsimp only
  let hasMut := fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  let k_backs := if hasMut then k else As.foldr (fun A acc =>
      HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k
  have hk_backs : SynthContMask m k_backs := by
    dsimp only [k_backs]; split
    · exact hk
    · induction As with
      | nil => exact hk
      | cons A rest ih =>
        exact ⟨fun M hc => .letIn (SynthExpr.val (m := .any)
            (defaultValOfHLLCTy_hasNoLam (borrowMutTys_hasNoFn A)) trivial)
          (ih.1 _ (hc.cons_backVar A.absId)),
          fun j => by simp [HLLC.Expr.hasVar, ih.2 j]⟩
  let backVars := if hasMut then As.map (fun A => backVar A.absId) else []
  have hbs : ∀ b ∈ backVars, b ≠ tmpVar 0 := by
    dsimp only [backVars]; split
    · intro b hb; obtain ⟨A, _, rfl⟩ := List.mem_map.mp hb; exact backVar_ne_tmpVar A.absId 0
    · nofun
  have hk_call : SynthContMask m (letTuple (tmpVar 0 :: backVars)
      (.call fnName (args.map (translateOperand Ω)))
      (bindValSyms (v_out.expandShrLoans As) (.var (tmpVar 0))
        (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω dest (.var (tmpVar 0))) k_backs)) 1) := by
    refine ⟨fun M hc => letTuple_tmp0_synthExpr hc
        (.call (translateOperandList_synthExprArgs hc.toMaskEnvClean Ω args) (.refl .eq)) hbs
        fun M₁ hc₁ hm₀ => bindValSyms_synthExpr _ hc₁ (.var (hm₀ ▸ .refl .eq)) fun M₂ hc₂ hm₂ =>
          .letIn (translatePlaceUpdate_synthLamBody hc₂.toMaskEnvClean Ω dest
            (.var ((hm₂ (tmpVar 0) fun σ h => symVar_ne_tmpVar σ 0 h.symm).trans hm₀))).to_synthExpr
            (hk_backs.1 _ (hc₂.cons_eq _)),
      fun j => letTuple_hasVar_false _ _ _ 1
        (by simp [HLLC.Expr.hasVar, translateOperandList_hasVar_false Ω args j]) ?_⟩
    by_cases hj : tmpVar 0 = tmpVar j
    · exact .inl (hj ▸ List.mem_cons_self)
    · right
      have hvar0 : (HLLC.Expr.var (tmpVar 0)).hasVar (tmpVar j) = Bool.false := beq_eq_false_iff_ne.mpr hj
      refine bindValSyms_hasVar_tmpVar_false _ hvar0 ?_
      simp [HLLC.Expr.hasVar, translatePlaceUpdate_hasVar_tmpVar_false Ω dest hvar0, hk_backs.2 j]
  split
  · exact hk_call
  · exact ⟨fun M hc => .letIn (translatePlace_synthLamBody hc.toMaskEnvClean Ω dest).to_synthExpr
      (hk_call.1 _ (hc.cons_eq _)),
      fun j => by dsimp only [HLLC.Expr.hasVar]; rw [translatePlace_noTmpVars Ω dest j, hk_call.2 j]; simp⟩

private def tupleMask : List Var → ValMask
  | [] => .eq
  | [x] => defaultVarMask x
  | x :: rest => .pair (defaultVarMask x) (tupleMask rest)

private theorem EnvMaskClean.cons_default {M : List (Var × ValMask)} (hc : EnvMaskClean M) (y : Var) :
    EnvMaskClean ((y, defaultVarMask y) :: M) := fun x hx => by
  by_cases h : y = x
  · subst h; simp [MaskRefines]
  · rw [lookupMask_cons_ne h]; exact hc x hx

private theorem loopAccVars_ne_tmpVar (Ω : State) : ∀ x ∈ Ω.loopAccVars, ∀ j, x ≠ tmpVar j := by
  intro x hx j; unfold State.loopAccVars at hx
  simp only [List.mem_append, List.mem_filterMap, List.mem_map, Prod.exists] at hx
  rcases hx with ((⟨id, v, _, hif⟩ | ⟨σ, _, rfl⟩) | ⟨A, _, rfl⟩)
  · split at hif; cases hif; injection hif with h'; exact h' ▸ identToHLLC_ne_tmpVar id j
  · exact symVar_ne_tmpVar σ j
  · exact backVar_ne_tmpVar A.absId j

private theorem SynthExpr.letTuple_tupleMask (xs : List Var) :
    ∀ {M : List (Var × ValMask)} {e_tup body : HLLC.Expr} {m : ValMask} (tmpBase : Nat),
      (∀ x ∈ xs, ∀ j, x ≠ tmpVar j) → EnvMaskClean M → SynthExpr M e_tup (tupleMask xs) →
      (∀ M', EnvMaskClean M' → SynthExpr M' body m) →
      SynthExpr M (letTuple xs e_tup body tmpBase) m := by
  induction xs with
  | nil => intro _ _ _ _ _ _ hc he hb; exact .letIn he (hb _ (hc.cons_eq _))
  | cons x rest ih =>
    intro M _ _ _ tmpBase hxs hc he hb
    cases rest with
    | nil => exact .letIn he (hb _ (hc.cons_default x))
    | cons r rs =>
      have hfst : SynthExpr ((tmpVar tmpBase, tupleMask (x :: r :: rs)) :: M)
          (.fst (.var (tmpVar tmpBase))) (defaultVarMask x) :=
        .fst (.var (by
          simp only [lookupMask_cons_self]
          intro v₀ v₁ h
          (cases v₀ <;> cases v₁ <;> dsimp only [tupleMask, ValMask.Holds] at h ⊢ <;> try trivial)
          exact ⟨h.1, trivial⟩)) (.refl _)
      have hsnd : SynthExpr ((x, defaultVarMask x) :: (tmpVar tmpBase, tupleMask (x :: r :: rs)) :: M)
          (.snd (.var (tmpVar tmpBase))) (tupleMask (r :: rs)) :=
        .snd (.var (by
          rw [lookupMask_cons_ne (hxs x List.mem_cons_self tmpBase), lookupMask_cons_self]
          intro v₀ v₁ h
          (cases v₀ <;> cases v₁ <;> dsimp only [tupleMask, ValMask.Holds] at h ⊢ <;> try trivial)
          exact ⟨trivial, h.2⟩)) (.refl _)
      exact .letIn he (.letIn hfst (ih (tmpBase + 1) (fun y hy => hxs y (.tail _ hy))
        ((hc.cons_tmpVar tmpBase _).cons_default x) hsnd hb))

private theorem accTupleExpr_synthContMask (xs : List Var) (hxs : ∀ x ∈ xs, ∀ j, x ≠ tmpVar j) :
    SynthContMask (tupleMask xs) (accTupleExpr xs) := by
  unfold accTupleExpr
  induction xs with
  | nil => exact ⟨fun _ _ => SynthExpr.val (m := .eq) rfl rfl, fun _ => rfl⟩
  | cons x rest ih =>
    cases rest with
    | nil =>
      exact ⟨fun M hc => .var (hc x (hxs x List.mem_cons_self)).sub,
        fun j => by simp [mkTupleExpr, HLLC.Expr.hasVar, hxs x List.mem_cons_self j]⟩
    | cons r rs =>
      have ihr := ih fun y hy => hxs y (.tail _ hy)
      refine ⟨fun M hc => .pair (.var (hc x (hxs x List.mem_cons_self)).sub) (ihr.1 M hc)
        (fun _ _ _ _ h₀ h₁ => ⟨h₀, h₁⟩), fun j => ?_⟩
      have htl := ihr.2 j
      simp only [List.map_cons, mkTupleExpr, HLLC.Expr.hasVar] at htl ⊢
      simp [hxs x List.mem_cons_self j, htl]

private def sumExitMask : List ValMask → ValMask
  | [] => .any
  | [m₀] => m₀
  | m₀ :: rest => .sum m₀ (sumExitMask rest)

private theorem sumInj_synthContMask (ms : List ValMask) :
    ∀ {j : Nat} (hj : j < ms.length) {e : HLLC.Expr},
      SynthContMask (ms[j]'hj) e → SynthContMask (sumExitMask ms) (sumInj j ms.length e) := by
  induction ms with
  | nil => intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | cons m₀ rest ih =>
    intro j hj e he
    cases rest with
    | nil =>
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; simpa [sumInj, sumExitMask] using he
    | cons m₁ rs =>
      have hlen : ¬ ((m₀ :: m₁ :: rs).length ≤ 1) := by simp
      cases j with
      | zero =>
        simp only [sumInj, hlen, ↓reduceIte, sumExitMask]
        exact ⟨fun M hc => .inl (he.1 M hc) (fun _ _ h => h), he.2⟩
      | succ j' =>
        simp only [sumInj, List.length_cons, Nat.add_sub_cancel, sumExitMask]
        have ihr := ih (j := j') (by simp at hj ⊢; omega) (by simpa using he)
        exact ⟨fun M hc => .inr (ihr.1 M hc) (fun _ _ h => h), ihr.2⟩

private theorem bindExitVars_cons_ne_nil (vss : List (List Var)) (k : HLLC.Expr)
    (ks : List HLLC.Expr) (d : Nat) : bindExitVars vss (k :: ks) d ≠ [] := by
  cases ks <;> simp [bindExitVars]

private theorem matchExit_bindExitVars_synthExpr (K_exit : List HLLC.Expr) :
    ∀ (exitVarsList : List (List Var)) (d : Nat) {M : List (Var × ValMask)} {m : ValMask},
      exitVarsList.length = K_exit.length →
      (∀ vs ∈ exitVarsList, ∀ x ∈ vs, ∀ j, x ≠ tmpVar j) →
      (∀ k ∈ K_exit, SynthContMask m k) →
      EnvMaskClean M →
      lookupMask M (exitScrutVar d) = sumExitMask (exitVarsList.map tupleMask) →
      SynthExpr M (matchExit (.var (exitScrutVar d)) (bindExitVars exitVarsList K_exit d) d) m := by
  induction K_exit with
  | nil => intro _ _ _ _ _ _ _ _ _; exact .panic
  | cons k₀ ks ih =>
    intro exitVarsList d M m hlen hvs hk hc hlk
    cases exitVarsList with
    | nil => cases hlen
    | cons vs₀ vss =>
      cases ks with
      | nil =>
        cases vss with
        | nil =>
          dsimp only [bindExitVars, List.headD_cons, matchExit]
          simp only [List.map_cons, List.map_nil, sumExitMask] at hlk
          exact SynthExpr.letTuple_tupleMask vs₀ 1 (hvs vs₀ List.mem_cons_self) hc
            (.var (hlk ▸ .refl _)) (hk k₀ List.mem_cons_self).1
        | cons _ _ => simp at hlen
      | cons k₁ ks' =>
        cases vss with
        | nil => simp at hlen
        | cons vs₁ vss' =>
          dsimp only [bindExitVars, List.headD_cons, List.tailD_cons]
          cases hbe : bindExitVars (vs₁ :: vss') (k₁ :: ks') (d + 1) with
          | nil => exact False.elim (bindExitVars_cons_ne_nil _ _ _ _ hbe)
          | cons b₁ bs =>
            dsimp only [matchExit]; rw [← hbe]
            simp only [List.map_cons, sumExitMask] at hlk
            refine .matchSum (.var (by rw [hlk]; exact .refl _))
              (SynthExpr.letTuple_tupleMask vs₀ 1 (hvs vs₀ List.mem_cons_self)
                (hc.cons_tmpVar (100 + 2 * d) _) (.var (by simp; exact .refl _))
                (hk k₀ List.mem_cons_self).1)
              (ih (vs₁ :: vss') (d + 1) (by simp at hlen ⊢; exact hlen)
                (fun vs hm => hvs vs (.tail _ hm)) (fun k hm => hk k (.tail _ hm))
                (hc.cons_tmpVar (100 + 2 * d + 1) _) (by simp [exitScrutVar]))

private theorem matchExit_bindExitVars_hasVar_false (K_exit : List HLLC.Expr) :
    ∀ (exitVarsList : List (List Var)) (d j : Nat),
      exitScrutVar d ≠ tmpVar j →
      (∀ k ∈ K_exit, k.hasVar (tmpVar j) = Bool.false) →
      (matchExit (.var (exitScrutVar d)) (bindExitVars exitVarsList K_exit d) d).hasVar (tmpVar j) =
        Bool.false := by
  induction K_exit with
  | nil => intro _ _ _ _ _; rfl
  | cons k₀ ks ih =>
    intro exitVarsList d j hsc hk
    cases ks with
    | nil =>
      dsimp only [bindExitVars, matchExit]
      exact letTuple_hasVar_false _ _ _ 1
        (show (HLLC.Expr.var (exitScrutVar d)).hasVar (tmpVar j) = Bool.false from beq_eq_false_iff_ne.mpr hsc)
        (.inr (hk k₀ List.mem_cons_self))
    | cons k₁ ks' =>
      dsimp only [bindExitVars]
      cases hbe : bindExitVars (exitVarsList.tailD []) (k₁ :: ks') (d + 1) with
      | nil => exact False.elim (bindExitVars_cons_ne_nil _ _ _ _ hbe)
      | cons b₁ bs =>
        dsimp only [matchExit, HLLC.Expr.hasVar]; rw [← hbe, beq_eq_false_iff_ne.mpr hsc, Bool.false_or]
        have hl : (tmpVar (100 + 2 * d) != tmpVar j &&
            (letTuple (exitVarsList.headD []) (.var (tmpVar (100 + 2 * d))) k₀ 1).hasVar (tmpVar j)) =
            Bool.false := by
          by_cases h0 : tmpVar (100 + 2 * d) = tmpVar j
          · rw [h0]; simp
          · rw [letTuple_hasVar_false _ _ _ 1
              (show (HLLC.Expr.var (tmpVar (100 + 2 * d))).hasVar (tmpVar j) = Bool.false from beq_eq_false_iff_ne.mpr h0)
              (.inr (hk k₀ List.mem_cons_self)), Bool.and_false]
        have hr : (tmpVar (100 + 2 * d + 1) != tmpVar j &&
            (matchExit (.var (tmpVar (100 + 2 * d + 1))) (bindExitVars (exitVarsList.tailD []) (k₁ :: ks') (d + 1))
              (d + 1)).hasVar (tmpVar j)) = Bool.false := by
          by_cases h1 : tmpVar (100 + 2 * d + 1) = tmpVar j
          · rw [h1]; simp
          · have hi : (matchExit (.var (tmpVar (100 + 2 * d + 1)))
                (bindExitVars (exitVarsList.tailD []) (k₁ :: ks') (d + 1)) (d + 1)).hasVar (tmpVar j) = Bool.false :=
              ih (exitVarsList.tailD []) (d + 1) j h1 (fun k hm => hk k (.tail _ hm))
            rw [hi, Bool.and_false]
        rw [hl, hr]; rfl

private theorem buildLoopExpr_synthContMask (accVars : List Var) (exitVarsList : List (List Var))
    {e_body : HLLC.Expr} {K_exit : List HLLC.Expr} {m : ValMask}
    (hacc : ∀ x ∈ accVars, ∀ j, x ≠ tmpVar j)
    (hvs : ∀ vs ∈ exitVarsList, ∀ x ∈ vs, ∀ j, x ≠ tmpVar j)
    (hlen : exitVarsList.length = K_exit.length)
    (hbody : SynthContMask (.sum (tupleMask accVars) (sumExitMask (exitVarsList.map tupleMask))) e_body)
    (hk : ∀ k ∈ K_exit, SynthContMask m k) :
    SynthContMask m (buildLoopExpr accVars exitVarsList e_body K_exit) := by
  refine ⟨fun M hc => .letIn
      (.loop ((accTupleExpr_synthContMask accVars hacc).1 M hc)
        (SynthExpr.letTuple_tupleMask accVars 1 hacc (hc.cons_tmpVar 0 _)
          (.var (by simp; exact .refl _)) hbody.1))
      (matchExit_bindExitVars_synthExpr K_exit exitVarsList 0 hlen hvs hk
        (hc.cons_tmpVar 99 _) (by simp [exitScrutVar])),
    fun j => ?_⟩
  have hloop : (HLLC.Expr.loop (accTupleExpr accVars) (tmpVar 0)
      (letTuple accVars (.var (tmpVar 0)) e_body 1)).hasVar (tmpVar j) = Bool.false := by
    dsimp only [HLLC.Expr.hasVar]; rw [(accTupleExpr_synthContMask accVars hacc).2 j, Bool.false_or]
    by_cases h0 : tmpVar 0 = tmpVar j
    · rw [h0]; simp
    · rw [letTuple_hasVar_false accVars (.var (tmpVar 0)) e_body 1
        (show (HLLC.Expr.var (tmpVar 0)).hasVar (tmpVar j) = Bool.false from beq_eq_false_iff_ne.mpr h0)
        (.inr (hbody.2 j)), Bool.and_false]
  unfold buildLoopExpr; rw [hasVar_letIn_eq, hloop, Bool.false_or]
  by_cases h99 : tmpVar 99 = tmpVar j
  · rw [h99]; simp
  · exact Bool.and_eq_false_imp.mpr fun _ =>
      matchExit_bindExitVars_hasVar_false K_exit exitVarsList 0 j h99 (fun k hm => (hk k hm).2 j)

private theorem forall_mem_cons_of {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y :=
  fun _ hm => (List.mem_cons.mp hm).elim (fun h => h ▸ hx) (hxs _)

private theorem forall_mem_nil_of {α : Type} {P : α → Prop} : ∀ y ∈ ([] : List α), P y :=
  fun _ hm => nomatch hm

mutual

theorem SymEvalStmtHLLC.preserves_synthContMask {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr} {m : ValMask}
    (h : SymEvalStmtHLLC prog prog_hllc Ω s S K e) (hk : ∀ k ∈ K, SynthContMask m k) :
    SynthContMask m e :=
  match h with
  | .reorg hreorg heval => hreorg.preserves_synthContMask (SymEvalStmtHLLC.preserves_synthContMask heval hk)
  | .skip _ _ | .output _ _ | .ret _ _ | .brk _ _ _ | .cont _ _ _ => hk _ List.mem_cons_self
  | .panic _ _ => ⟨fun _ _ => .panic, fun _ => rfl⟩
  | .seq heval₀ hcont =>
    SymEvalStmtHLLC.preserves_synthContMask heval₀ (SymEvalContHLLC.preserves_synthContMask hcont hk)
  | .ifTrue _ heval _ | .ifFalse _ heval _ | .matchSum _ _ heval =>
    SymEvalStmtHLLC.preserves_synthContMask heval hk
  | .ifSymbolic (op := op) _ _ heval₀ heval₁ _ =>
    let ih₀ := SymEvalStmtHLLC.preserves_synthContMask heval₀ fun k hm => hk k (List.mem_append_left _ hm)
    let ih₁ := SymEvalStmtHLLC.preserves_synthContMask heval₁ fun k hm => hk k (List.mem_append_right _ hm)
    ⟨fun M hc => .ite ((translateOperand_synthLamBody hc.toMaskEnvClean _ op).to_synthExpr.mono_mask (.any _))
        (ih₀.1 M hc) (ih₁.1 M hc),
      fun j => by simp [HLLC.Expr.hasVar, translateOperand_noTmpVars _ op j, ih₀.2 j, ih₁.2 j]⟩
  | .matchSymbolic (p := p) _ _ _ _ heval₀ heval₁ =>
    let ih₀ := SymEvalStmtHLLC.preserves_synthContMask heval₀ fun k hm => hk k (List.mem_append_left _ hm)
    let ih₁ := SymEvalStmtHLLC.preserves_synthContMask heval₁ fun k hm => hk k (List.mem_append_right _ hm)
    ⟨fun M hc => .matchSum ((translatePlace_synthLamBody hc.toMaskEnvClean _ p).to_synthExpr.mono_mask .eq_sum)
        (ih₀.1 _ (hc.cons_eq _)) (ih₁.1 _ (hc.cons_eq _)),
      fun j => by simp [HLLC.Expr.hasVar, translatePlace_noTmpVars _ p j, ih₀.2 j, ih₁.2 j]⟩
  | .assign _ _ _ _ _ _ _ _ _ _ _ _ => applyAssignHLLC_synthContMask _ _ _ _ _ _ (hk _ List.mem_cons_self)
  | .callSymbolic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    applyCallSymbolicHLLC_synthContMask _ _ _ _ _ _ _ _ _ (hk _ List.mem_cons_self)
  | .loop hbody hcont =>
    SymEvalStmtHLLC.preserves_synthContMask hbody (SymEvalLoopContHLLC.preserves_synthContMask hcont hk)
  | .join heval hlen₀ hlen hjoin _ =>
    SymEvalStmtHLLC.preserves_synthContMask heval fun _ hm =>
      let ⟨i, hi, heq⟩ := List.getElem_of_mem hm
      let ⟨j, hj, _, hrel⟩ := hjoin i (by omega)
      heq ▸ hrel.preserves_synthContMask (hk _ (List.getElem_mem (by omega)))
  | .postReorg heval hlen₀ hlen hreorg _ =>
    SymEvalStmtHLLC.preserves_synthContMask heval fun _ hm =>
      let ⟨i, hi, heq⟩ := List.getElem_of_mem hm
      let ⟨j, hj, _, hr⟩ := hreorg i (by omega)
      heq ▸ hr.preserves_synthContMask (hk _ (List.getElem_mem (by omega)))
  | .loopFixpoint (Ω_inv := Ω_inv) (S_exit := S_exit) hinit hbody hlen_body hinv _ hcont =>
    let hk_exit := SymEvalLoopContHLLC.preserves_synthContMask hcont hk
    let hbody_m : ∀ kb ∈ _, SynthContMask
        (.sum (tupleMask Ω_inv.loopAccVars) (sumExitMask ((S_exit.map fun (p : Outcome × State) => p.2.loopAccVars).map tupleMask))) kb :=
      fun _ hm =>
        let ⟨i, hi, heq⟩ := List.getElem_of_mem hm
        match hinv i (by omega) with
        | .inl ⟨_, hrel⟩ =>
          let ha := accTupleExpr_synthContMask _ (loopAccVars_ne_tmpVar Ω_inv)
          heq ▸ hrel.preserves_synthContMask ⟨fun M hc => .inl (ha.1 M hc) (fun _ _ h => h), ha.2⟩
        | .inr ⟨j, hj, _, hk_eq⟩ =>
          let hs := sumInj_synthContMask ((S_exit.map fun (p : Outcome × State) => p.2.loopAccVars).map tupleMask) (by simpa using hj)
            (by simpa using accTupleExpr_synthContMask _ (loopAccVars_ne_tmpVar (S_exit[j]'hj).2))
          heq ▸ hk_eq ▸ ⟨fun M hc => .inr (by simpa using hs.1 M hc) (fun _ _ h => h),
            fun t => by dsimp only [HLLC.Expr.hasVar]; simpa using hs.2 t⟩
    hinit.preserves_synthContMask (buildLoopExpr_synthContMask _ _ (loopAccVars_ne_tmpVar Ω_inv)
      (fun vs hvs => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hvs; exact loopAccVars_ne_tmpVar p.2)
      (by simp [hcont.length_eq.1]) (SymEvalStmtHLLC.preserves_synthContMask hbody hbody_m) hk_exit)

theorem SymEvalContHLLC.preserves_synthContMask {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {K K₀ : List HLLC.Expr} {m : ValMask}
    (h : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) (hk : ∀ k ∈ K, SynthContMask m k) :
    ∀ k₀ ∈ K₀, SynthContMask m k₀ :=
  match h with
  | .nil _ => forall_mem_nil_of
  | .consUnit heval₁ hrest =>
    forall_mem_cons_of
      (SymEvalStmtHLLC.preserves_synthContMask heval₁ fun k hmk => hk k (List.mem_append_left _ hmk))
      (SymEvalContHLLC.preserves_synthContMask hrest fun k hmk => hk k (List.mem_append_right _ hmk))
  | .consNonUnit _ hrest =>
    forall_mem_cons_of (hk _ List.mem_cons_self)
      (SymEvalContHLLC.preserves_synthContMask hrest fun k hmk => hk k (.tail _ hmk))

theorem SymEvalLoopContHLLC.preserves_synthContMask {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr} {m : ValMask}
    (h : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit) (hk : ∀ k ∈ K, SynthContMask m k) :
    ∀ k₀ ∈ K_exit, SynthContMask m k₀ :=
  match h with
  | .nil _ => forall_mem_nil_of
  | .consBreakInner hrest | .consBreakOuter hrest | .consContinueOuter hrest
  | .consPanic hrest | .consReturn hrest =>
    forall_mem_cons_of (hk _ List.mem_cons_self)
      (SymEvalLoopContHLLC.preserves_synthContMask hrest fun k hmk => hk k (.tail _ hmk))
  | .consContinueInner hloop hrest =>
    forall_mem_cons_of
      (SymEvalStmtHLLC.preserves_synthContMask hloop fun k hmk => hk k (List.mem_append_left _ hmk))
      (SymEvalLoopContHLLC.preserves_synthContMask hrest fun k hmk => hk k (List.mem_append_right _ hmk))

end

theorem SymEvalStmtHLLC.preserves_synthCont {prog : Prog} {prog_hllc : HLLC.Prog}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : SymEvalStmtHLLC prog prog_hllc Ω s S K e) (hk : ∀ k ∈ K, SynthCont k) :
    SynthCont e :=
  (h.preserves_synthContMask fun k hm => (hk k hm).to_synthContMask).to_synthCont

theorem SynthCont.of_initSymWrapHLLC (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val)
    (As : List RegionAbs) {e_body : HLLC.Expr} (he : SynthCont e_body) :
    SynthCont (initSymWrapHLLC fd absIds paramVals As e_body) := by
  unfold initSymWrapHLLC
  have hw : SynthContMask .any (absIds.foldr (fun absId acc =>
      HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) e_body) := by
    induction absIds with
    | nil => exact he.to_synthContMask
    | cons a rest ih =>
      exact ⟨fun M hc => .letIn (SynthExpr.val (m := .any) (by simp [ValSynthLams]) trivial)
          (ih.1 _ (hc.cons_backVar a)),
        fun j => by simp [HLLC.Expr.hasVar, ih.2 j]⟩
  suffices hs : ∀ ps : List (Var × Val), SynthContMask .any (ps.foldr (fun (x, vp) acc =>
      bindValSyms (vp.expandShrLoans As) (.var (progVar x)) acc) _) from
    (hs _).to_synthCont
  intro ps; induction ps with
  | nil => exact hw
  | cons p rest ih =>
    rcases p with ⟨x, vp⟩
    exact ⟨fun M hc => bindValSyms_synthExpr _ hc (.var (hc.toMaskEnvClean.1 (.var x) ▸ .refl .eq))
        (fun M' hc' _ => ih.1 M' hc'),
      fun j => bindValSyms_hasVar_tmpVar_false _ (by simp [HLLC.Expr.hasVar, progVar_ne_tmpVar x j]) (ih.2 j)⟩

private theorem beq_applyHLLCVar {sub : IdSubst} (hinj : sub.Injective) (x y : Var) :
    (sub.applyHLLCVar x == sub.applyHLLCVar y) = (x == y) := by
  by_cases h : x = y
  · subst h; simp
  · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr fun hc => h (hinj.applyHLLCVar hc)]

private theorem defaultVarMask_applyHLLCVar (sub : IdSubst) (s : Var) :
    defaultVarMask (sub.applyHLLCVar s) = defaultVarMask s := by
  have hv : "v_".toList = ['v', '_'] := rfl
  have hu : "_unnamed_".toList = ['_', 'u', 'n', 'n', 'a', 'm', 'e', 'd', '_'] := rfl
  have hs_p : "_sym_".toList = ['_', 's', 'y', 'm', '_'] := rfl
  have hb : "_back_".toList = ['_', 'b', 'a', 'c', 'k', '_'] := rfl
  unfold IdSubst.applyHLLCVar; dsimp only; rw [hv, hu, hs_p, hb]
  split
  · rename_i h₁; rw [defaultVarMask_progVar]; unfold defaultVarMask
    cases hl : s.toList with
    | nil => simp [hl] at h₁
    | cons c cs =>
      simp only [hl, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h₁
      rcases h₁ with ⟨rfl, _⟩; rfl
  · split
    · rename_i h₂; rw [defaultVarMask_anonVar]; unfold defaultVarMask
      cases hl : s.toList with
      | nil => simp [hl] at h₂
      | cons c cs =>
        cases cs with
        | nil => simp [hl, List.isPrefixOf] at h₂
        | cons c₁ cs₁ =>
          simp only [hl, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h₂
          rcases h₂ with ⟨⟨rfl, rfl, _⟩, _⟩; rfl
    · split
      · rename_i h₃; rw [defaultVarMask_symVar]; unfold defaultVarMask
        cases hl : s.toList with
        | nil => simp [hl] at h₃
        | cons c cs =>
          cases cs with
          | nil => simp [hl, List.isPrefixOf] at h₃
          | cons c₁ cs₁ =>
            simp only [hl, List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h₃
            rcases h₃ with ⟨⟨rfl, rfl, _⟩, _⟩; rfl
      · split
        · rename_i h₄; rw [defaultVarMask_backVar]; simp only [Bool.and_eq_true] at h₄
          unfold defaultVarMask; simp [h₄.1]
        · rfl

private theorem lookupMask_map_applyHLLCVar {sub : IdSubst} (hinj : sub.Injective)
    (M : List (Var × ValMask)) (x : Var) :
    lookupMask (M.map fun p => (sub.applyHLLCVar p.1, p.2)) (sub.applyHLLCVar x) = lookupMask M x := by
  induction M with
  | nil => exact defaultVarMask_applyHLLCVar sub x
  | cons hd tl ih =>
    simp only [List.map_cons, lookupMask, beq_applyHLLCVar hinj]
    split
    · rfl
    · exact ih

theorem IdSubst.applyHLLCVar_of_isTmpVarName (sub : IdSubst) {x : Var} (h : isTmpVarName x = Bool.true) :
    sub.applyHLLCVar x = x := by
  unfold isTmpVarName at h
  obtain ⟨rest, hrest⟩ := List.isPrefixOf_iff_prefix.mp h
  have hv : "v_".toList = ['v', '_'] := rfl
  have hu : "_unnamed_".toList = ['_', 'u', 'n', 'n', 'a', 'm', 'e', 'd', '_'] := rfl
  have hs : "_sym_".toList = ['_', 's', 'y', 'm', '_'] := rfl
  have hb : "_back_".toList = ['_', 'b', 'a', 'c', 'k', '_'] := rfl
  unfold IdSubst.applyHLLCVar; dsimp only
  rw [hv, hu, hs, hb, ← hrest]
  simp [List.isPrefixOf]

private theorem hllcValHasNoLam_renameVars_eq (f : Var → Var) :
    ∀ {v : HLLC.Val}, hllcValHasNoLam v = Bool.true → v.renameVars f = v
  | .lit _, _ => rfl
  | .pair a b, h => by
    simp only [hllcValHasNoLam, Bool.and_eq_true] at h
    simp only [HLLC.Val.renameVars, hllcValHasNoLam_renameVars_eq f h.1, hllcValHasNoLam_renameVars_eq f h.2]
  | .inl _, h => congrArg HLLC.Val.inl (hllcValHasNoLam_renameVars_eq f h)
  | .inr _, h => congrArg HLLC.Val.inr (hllcValHasNoLam_renameVars_eq f h)
  | .lam _ _, h => by cases h

/-- Synthesized literal values only contain `tmpVar`-bound lambdas, so every `IdSubst` fixes them. -/
theorem valSynthLams_renameVars_eq (sub : IdSubst) :
    ∀ {v : HLLC.Val}, ValSynthLams v = Bool.true → v.renameVars sub.applyHLLCVar = v
  | .lit _, _ => rfl
  | .pair a b, h => by
    simp only [ValSynthLams, Bool.and_eq_true] at h
    simp only [HLLC.Val.renameVars, valSynthLams_renameVars_eq sub h.1, valSynthLams_renameVars_eq sub h.2]
  | .inl _, h => congrArg HLLC.Val.inl (valSynthLams_renameVars_eq sub h)
  | .inr _, h => congrArg HLLC.Val.inr (valSynthLams_renameVars_eq sub h)
  | .lam x b, h => by
    cases b with
    | val w =>
      simp only [ValSynthLams, Bool.and_eq_true] at h
      simp only [HLLC.Val.renameVars, HLLC.Expr.renameVars, IdSubst.applyHLLCVar_of_isTmpVarName sub h.1,
        hllcValHasNoLam_renameVars_eq _ h.2]
    | var y =>
      simp only [ValSynthLams, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hx, rfl⟩ := h
      simp only [HLLC.Val.renameVars, HLLC.Expr.renameVars, IdSubst.applyHLLCVar_of_isTmpVarName sub hx]
    | _ => simp [ValSynthLams] at h

private theorem SynthLamBody.renameVars_applyHLLCVar {sub : IdSubst} (hinj : sub.Injective)
    {M : List (Var × ValMask)} {e : HLLC.Expr} (h : SynthLamBody M e) :
    SynthLamBody (M.map fun p => (sub.applyHLLCVar p.1, p.2)) (e.renameVars sub.applyHLLCVar) := by
  induction h with
  | val hw => exact .val (by rw [valSynthLams_renameVars_eq sub hw]; exact hw)
  | var hx => exact .var ((lookupMask_map_applyHLLCVar hinj _ _).trans hx)
  | panic => exact .panic
  | unop _ ih => exact .unop ih
  | binop _ _ iha ihb => exact .binop iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | ite _ _ _ ihc iht ihf => exact .ite ihc iht ihf
  | letIn j _ _ iha ihb =>
    simp only [List.map_cons, IdSubst.applyHLLCVar_tmpVar] at ihb
    simpa only [HLLC.Expr.renameVars, IdSubst.applyHLLCVar_tmpVar] using SynthLamBody.letIn j iha ihb
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr =>
    simp only [List.map_cons, IdSubst.applyHLLCVar_tmpVar] at ihl ihr
    simpa only [HLLC.Expr.renameVars, IdSubst.applyHLLCVar_tmpVar] using SynthLamBody.matchSum j₀ j₁ ihs ihl ihr
  | appBack a _ iha =>
    simpa only [HLLC.Expr.renameVars, IdSubst.applyHLLCVar_backVar] using SynthLamBody.appBack (sub.absId a) iha

private theorem ValMask.Holds.renameVars_refl (sub : IdSubst) (m : ValMask) :
    ∀ {v : HLLC.Val}, m.Holds v v → m.Holds (v.renameVars sub.applyHLLCVar) (v.renameVars sub.applyHLLCVar) := by
  induction m with
  | eq => intro _ _; rfl
  | any => intro _ _; trivial
  | bound => intro _ h; cases h
  | pair m₀ m₁ ih₀ ih₁ =>
    intro v h; cases v <;> try trivial
    exact ⟨ih₀ h.1, ih₁ h.2⟩
  | sum m₀ m₁ ih₀ ih₁ =>
    intro v h; cases v <;> try trivial
    · exact ih₀ h
    · exact ih₁ h

mutual
  private theorem SynthExpr.renameVars_applyHLLCVar {sub : IdSubst} (hinj : sub.Injective) :
      ∀ {M : List (Var × ValMask)} {e : HLLC.Expr} {m : ValMask},
        SynthExpr M e m → SynthExpr (M.map fun p => (sub.applyHLLCVar p.1, p.2)) (e.renameVars sub.applyHLLCVar) m
    | _, _, _, .val hv hmh => .val (by rw [valSynthLams_renameVars_eq sub hv]; exact hv) (hmh.renameVars_refl sub _)
    | _, _, _, .var hsub => .var (by rw [lookupMask_map_applyHLLCVar hinj]; exact hsub)
    | _, _, _, .panic => .panic
    | _, _, _, .unop he hsub => .unop (he.renameVars_applyHLLCVar hinj) hsub
    | _, _, _, .binop ha hb hsub => .binop (ha.renameVars_applyHLLCVar hinj) (hb.renameVars_applyHLLCVar hinj) hsub
    | _, _, _, .pair ha hb hsub => .pair (ha.renameVars_applyHLLCVar hinj) (hb.renameVars_applyHLLCVar hinj) hsub
    | _, _, _, .fst he hsub => .fst (he.renameVars_applyHLLCVar hinj) hsub
    | _, _, _, .snd he hsub => .snd (he.renameVars_applyHLLCVar hinj) hsub
    | _, _, _, .inl he hsub => .inl (he.renameVars_applyHLLCVar hinj) hsub
    | _, _, _, .inr he hsub => .inr (he.renameVars_applyHLLCVar hinj) hsub
    | _, _, _, .ite hc ht hf => .ite (hc.renameVars_applyHLLCVar hinj) (ht.renameVars_applyHLLCVar hinj) (hf.renameVars_applyHLLCVar hinj)
    | _, _, _, .letIn ha hb => .letIn (ha.renameVars_applyHLLCVar hinj) (hb.renameVars_applyHLLCVar hinj)
    | _, _, _, .matchSum hs hl hr => .matchSum (hs.renameVars_applyHLLCVar hinj) (hl.renameVars_applyHLLCVar hinj) (hr.renameVars_applyHLLCVar hinj)
    | _, _, _, .loop hi hb => .loop (hi.renameVars_applyHLLCVar hinj) (hb.renameVars_applyHLLCVar hinj)
    | _, _, _, .app hf ha hsub => .app (hf.renameVars_applyHLLCVar hinj) (ha.renameVars_applyHLLCVar hinj) hsub
    | _, _, _, @SynthExpr.lam _ idx _ _ hb hsub => by
      have ihb := hb.renameVars_applyHLLCVar hinj
      simp only [List.map_cons, IdSubst.applyHLLCVar_tmpVar] at ihb
      simpa only [HLLC.Expr.renameVars, IdSubst.applyHLLCVar_tmpVar] using SynthExpr.lam ihb hsub
    | _, _, _, .call ha hsub => .call (ha.renameVars_applyHLLCVar hinj) hsub

  private theorem SynthExprArgs.renameVars_applyHLLCVar {sub : IdSubst} (hinj : sub.Injective) :
      ∀ {M : List (Var × ValMask)} {es : List HLLC.Expr},
        SynthExprArgs M es →
          SynthExprArgs (M.map fun p => (sub.applyHLLCVar p.1, p.2))
            (HLLC.Expr.renameVarsList sub.applyHLLCVar es)
    | _, [], .nil => .nil
    | _, _ :: _, .cons he hes => .cons (he.renameVars_applyHLLCVar hinj) (hes.renameVars_applyHLLCVar hinj)
end

mutual
  private theorem hasVar_renameVars_applyHLLCVar {sub : IdSubst} (hinj : sub.Injective) (z : Var) :
      ∀ e : HLLC.Expr, (e.renameVars sub.applyHLLCVar).hasVar (sub.applyHLLCVar z) = e.hasVar z
    | .val _ | .panic => rfl
    | .var x => beq_applyHLLCVar hinj x z
    | .unop _ e | .fst e | .snd e | .inl e | .inr e => hasVar_renameVars_applyHLLCVar hinj z e
    | .binop _ a b | .pair a b | .app a b => by
      simp [HLLC.Expr.renameVars, HLLC.Expr.hasVar,
        hasVar_renameVars_applyHLLCVar hinj z a, hasVar_renameVars_applyHLLCVar hinj z b]
    | .ite c t f => by
      simp [HLLC.Expr.renameVars, HLLC.Expr.hasVar,
        hasVar_renameVars_applyHLLCVar hinj z c, hasVar_renameVars_applyHLLCVar hinj z t, hasVar_renameVars_applyHLLCVar hinj z f]
    | .letIn x a b | .loop a x b => by
      simp [HLLC.Expr.renameVars, HLLC.Expr.hasVar, bne, beq_applyHLLCVar hinj,
        hasVar_renameVars_applyHLLCVar hinj z a, hasVar_renameVars_applyHLLCVar hinj z b]
    | .matchSum s x₀ l x₁ r => by
      simp [HLLC.Expr.renameVars, HLLC.Expr.hasVar, bne, beq_applyHLLCVar hinj,
        hasVar_renameVars_applyHLLCVar hinj z s, hasVar_renameVars_applyHLLCVar hinj z l, hasVar_renameVars_applyHLLCVar hinj z r]
    | .lam x b => by
      simp [HLLC.Expr.renameVars, HLLC.Expr.hasVar, bne, beq_applyHLLCVar hinj,
        hasVar_renameVars_applyHLLCVar hinj z b]
    | .call _ args => hasVarList_renameVars_applyHLLCVar hinj z args

  private theorem hasVarList_renameVars_applyHLLCVar {sub : IdSubst} (hinj : sub.Injective) (z : Var) :
      ∀ es : List HLLC.Expr,
        HLLC.Expr.hasVarList (sub.applyHLLCVar z) (HLLC.Expr.renameVarsList sub.applyHLLCVar es) =
          HLLC.Expr.hasVarList z es
    | [] => rfl
    | e :: es => by
      dsimp only [HLLC.Expr.renameVarsList, HLLC.Expr.hasVarList]
      rw [hasVar_renameVars_applyHLLCVar hinj z e, hasVarList_renameVars_applyHLLCVar hinj z es]
end

theorem SynthCont.applySubst {sub : IdSubst} (hinj : sub.Injective) {e : HLLC.Expr}
    (he : SynthCont e) : SynthCont (e.applySubst sub) :=
  ⟨he.synth.renameVars_applyHLLCVar hinj, fun j => by
    have h := hasVar_renameVars_applyHLLCVar hinj (tmpVar j) e
    rw [IdSubst.applyHLLCVar_tmpVar] at h
    exact h.trans (he.no_tmp j)⟩

/-! ### Renaming invariance of synthesized expressions via paired `ClosedSim` -/

/-- Rename the right-hand binders of a paired mask environment. -/
def MaskTyEnv.mapRight (f : Var → Var) (Δ : MaskTyEnv) : MaskTyEnv :=
  Δ.map fun e => (e.1, f e.2.1, e.2.2)

theorem MaskTyEnv.lookupLeftIdx?_mapRight (f : Var → Var) (Δ : MaskTyEnv) (x : Var) :
    MaskTyEnv.lookupLeftIdx? (MaskTyEnv.mapRight f Δ) x = MaskTyEnv.lookupLeftIdx? Δ x := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih =>
    obtain ⟨y₀, y₁, τ, m⟩ := e
    change (if y₀ == x then _ else (MaskTyEnv.lookupLeftIdx? (MaskTyEnv.mapRight f Δ) x).map _) = _
    rw [ih]; rfl

theorem MaskTyEnv.lookupRightIdx?_mapRight {f : Var → Var} (hf : Function.Injective f) (Δ : MaskTyEnv)
    (x : Var) : MaskTyEnv.lookupRightIdx? (MaskTyEnv.mapRight f Δ) (f x) = MaskTyEnv.lookupRightIdx? Δ x := by
  induction Δ with
  | nil => rfl
  | cons e Δ ih =>
    obtain ⟨y₀, y₁, τ, m⟩ := e
    change (if f y₁ == f x then _ else (MaskTyEnv.lookupRightIdx? (MaskTyEnv.mapRight f Δ) (f x)).map _) =
      (if y₁ == x then _ else (MaskTyEnv.lookupRightIdx? Δ x).map _)
    rw [ih]
    by_cases h : y₁ = x
    · subst h; simp
    · simp [h, hf.ne h]

theorem MaskTyEnv.RelVar.mapRight {f : Var → Var} (hf : Function.Injective f) {Δ : MaskTyEnv}
    {x₀ x₁ : Var} {τ : HLLC.Ty} {m : ValMask} (h : MaskTyEnv.RelVar Δ x₀ x₁ τ m) :
    MaskTyEnv.RelVar (Δ.mapRight f) x₀ (f x₁) τ m :=
  let ⟨k, hl, hr⟩ := h
  ⟨k, (MaskTyEnv.lookupLeftIdx?_mapRight f Δ x₀).trans hl, (MaskTyEnv.lookupRightIdx?_mapRight hf Δ x₁).trans hr⟩

theorem SynthLamBody.to_closedSim_applySubst {prog : HLLC.Prog} {sub : IdSubst} (hinj : sub.Injective)
    {Δ : MaskTyEnv} {M : List (Var × ValMask)} {e : HLLC.Expr} {τ : HLLC.Ty}
    (hs : SynthLamBody M e) (hc : MaskEnvCompat Δ M) (ht : HLLC.HasType prog Δ.toTyEnv e τ) :
    ClosedSim prog (fun _ _ _ _ => False) (Δ.mapRight sub.applyHLLCVar)
      e (e.renameVars sub.applyHLLCVar) τ .eq := by
  have hf := hinj.applyHLLCVar
  induction hs generalizing Δ τ with
  | val hw =>
    cases ht with | val hv =>
      show ClosedSim _ _ _ (.val _) (.val (HLLC.Val.renameVars _ _)) _ _
      rw [valSynthLams_renameVars_eq sub hw]; exact .val (ProgValRel.refl_of_valSynthLams hv hw) rfl
  | var hm => cases ht with | var hlk => exact .var ((hc _ _ hlk).mapRight hf) (hm ▸ .refl .eq)
  | panic => exact .panic
  | unop _ ih => cases ht with | unop hte hop => exact .unop ((ih hc hte).mono_mask (.any _)) hop (.refl .eq)
  | binop _ _ iha ihb =>
    cases ht with | binop hta htb hop =>
      exact .binop ((iha hc hta).mono_mask (.any _)) ((ihb hc htb).mono_mask (.any _)) hop (.refl .eq)
  | pair _ _ iha ihb =>
    cases ht with | pair hta htb => exact .pair (iha hc hta) (ihb hc htb) (fun _ _ _ _ h₀ h₁ => h₀ ▸ h₁ ▸ rfl)
  | fst _ ih =>
    cases ht with | fst hte =>
      exact .fst ((ih hc hte).mono_mask fun v₀ _ h => by subst h; cases v₀ <;> trivial) (.refl .eq)
  | snd _ ih =>
    cases ht with | snd hte =>
      exact .snd ((ih hc hte).mono_mask fun v₀ _ h => by subst h; cases v₀ <;> trivial) (.refl .eq)
  | inl _ ih => cases ht with | inl hte => exact .inl (ih hc hte) (fun _ _ h₀ => h₀ ▸ rfl)
  | inr _ ih => cases ht with | inr hte => exact .inr (ih hc hte) (fun _ _ h₁ => h₁ ▸ rfl)
  | ite _ _ _ ihc iht ihf =>
    cases ht with | ite htc htt htf => exact .ite ((ihc hc htc).mono_mask (.any _)) (iht hc htt) (ihf hc htf)
  | letIn j _ _ iha ihb => cases ht with | letIn hta htb => exact .letIn (iha hc hta) (ihb (hc.cons _ _ _) htb)
  | matchSum j₀ j₁ _ _ _ ihs ihl ihr =>
    cases ht with | matchSum hts htl htr =>
      exact .matchSum ((ihs hc hts).mono_mask .eq_sum) (ihl (hc.cons _ _ _) htl) (ihr (hc.cons _ _ _) htr)
  | appBack a _ iha =>
    cases ht with | app htf hta => cases htf with | var hlk =>
      exact .app (.var ((hc _ _ hlk).mapRight hf) (.any _)) (iha hc hta) (.refl .eq)

mutual
  /-- A synthesized expression is `ClosedSim`-related to its renaming by any injective `IdSubst`. -/
  theorem SynthExpr.to_closedSim_applySubst {prog : HLLC.Prog} {sub : IdSubst} (hinj : sub.Injective)
      (hcall : ∀ {fn fd vs k v}, prog.findFun? fn = some fd →
        List.Forall₂ (fun τ w => ProgValRel prog τ w w) (fd.params.map Prod.snd) vs →
        HLLC.StepEval prog k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (.val v) →
        ProgValRel prog fd.retTy v v)
      {Δ : MaskTyEnv} {M : List (Var × ValMask)} {e : HLLC.Expr} {τ : HLLC.Ty} {m : ValMask}
      (hs : SynthExpr M e m) (hc : MaskEnvCompat Δ M) (ht : HLLC.HasType prog Δ.toTyEnv e τ) :
      ClosedSim prog (ProgLamSim prog) (Δ.mapRight sub.applyHLLCVar)
        e (e.renameVars sub.applyHLLCVar) τ m := by
    cases hs with
    | val hvl hm =>
      cases ht with | val hv =>
        show ClosedSim _ _ _ (.val _) (.val (HLLC.Val.renameVars _ _)) _ _
        rw [valSynthLams_renameVars_eq sub hvl]; exact .val (ProgValRel.refl_of_valSynthLams hv hvl) hm
    | var hsub => cases ht with | var hlk => exact .var ((hc _ _ hlk).mapRight hinj.applyHLLCVar) hsub
    | panic => exact .panic
    | unop he hsub =>
      cases ht with | unop hte hop => exact .unop (he.to_closedSim_applySubst hinj hcall hc hte) hop hsub
    | binop ha hb hsub =>
      cases ht with | binop hta htb hop =>
        exact .binop (ha.to_closedSim_applySubst hinj hcall hc hta) (hb.to_closedSim_applySubst hinj hcall hc htb)
          hop hsub
    | pair ha hb hsub =>
      cases ht with | pair hta htb =>
        exact .pair (ha.to_closedSim_applySubst hinj hcall hc hta) (hb.to_closedSim_applySubst hinj hcall hc htb) hsub
    | fst he hsub => cases ht with | fst hte => exact .fst (he.to_closedSim_applySubst hinj hcall hc hte) hsub
    | snd he hsub => cases ht with | snd hte => exact .snd (he.to_closedSim_applySubst hinj hcall hc hte) hsub
    | inl he hsub => cases ht with | inl hte => exact .inl (he.to_closedSim_applySubst hinj hcall hc hte) hsub
    | inr he hsub => cases ht with | inr hte => exact .inr (he.to_closedSim_applySubst hinj hcall hc hte) hsub
    | ite hcd htr hfl =>
      cases ht with | ite htc htt htf =>
        exact .ite (hcd.to_closedSim_applySubst hinj hcall hc htc)
          (htr.to_closedSim_applySubst hinj hcall hc htt) (hfl.to_closedSim_applySubst hinj hcall hc htf)
    | letIn ha hb =>
      cases ht with | letIn hta htb =>
        exact .letIn (ha.to_closedSim_applySubst hinj hcall hc hta)
          (hb.to_closedSim_applySubst hinj hcall (hc.cons _ _ _) htb)
    | matchSum hsc hl hr =>
      cases ht with | matchSum hts htl htr =>
        exact .matchSum (hsc.to_closedSim_applySubst hinj hcall hc hts)
          (hl.to_closedSim_applySubst hinj hcall (hc.cons _ _ _) htl)
          (hr.to_closedSim_applySubst hinj hcall (hc.cons _ _ _) htr)
    | loop hi hb =>
      cases ht with | loop hti htb =>
        exact .loop (hi.to_closedSim_applySubst hinj hcall hc hti)
          (hb.to_closedSim_applySubst hinj hcall (hc.cons _ _ _) htb)
    | app hf ha hsub =>
      cases ht with | app htf hta =>
        exact .app (hf.to_closedSim_applySubst hinj hcall hc htf) (ha.to_closedSim_applySubst hinj hcall hc hta) hsub
    | lam hb hsub =>
      cases ht with | lam htb => exact .lam (hb.to_closedSim_applySubst hinj (hc.cons _ _ _) htb) hsub
    | call ha hsub =>
      cases ht with | call hfind htargs =>
        exact .call hfind rfl (fun _ _ _ hvs hst => hcall hfind hvs hst)
          (ha.to_closedSim_applySubst hinj hcall hc htargs) hsub

  theorem SynthExprArgs.to_closedSim_applySubst {prog : HLLC.Prog} {sub : IdSubst} (hinj : sub.Injective)
      (hcall : ∀ {fn fd vs k v}, prog.findFun? fn = some fd →
        List.Forall₂ (fun τ w => ProgValRel prog τ w w) (fd.params.map Prod.snd) vs →
        HLLC.StepEval prog k (fd.body.substMany ((fd.params.map Prod.fst).zip vs)) (.val v) →
        ProgValRel prog fd.retTy v v)
      {Δ : MaskTyEnv} {M : List (Var × ValMask)} {es : List HLLC.Expr} {τs : List HLLC.Ty}
      (hs : SynthExprArgs M es) (hc : MaskEnvCompat Δ M) (ht : HLLC.ArgsHaveType prog Δ.toTyEnv es τs) :
      ClosedSimArgs prog (ProgLamSim prog) (Δ.mapRight sub.applyHLLCVar)
        es (HLLC.Expr.renameVarsList sub.applyHLLCVar es) τs := by
    cases hs with
    | nil => cases ht; exact .nil
    | cons he hes =>
      cases ht with | cons hte htes =>
        exact .cons (he.to_closedSim_applySubst hinj hcall hc hte) (hes.to_closedSim_applySubst hinj hcall hc htes)
end

/-- Diagonal mask environment for function parameters. -/
def paramMaskEnv (params : List (Var × HLLC.Ty)) : MaskTyEnv :=
  params.map fun p => (p.1, p.1, p.2, defaultVarMask p.1)

theorem paramMaskEnv_toTyEnv (params : List (Var × HLLC.Ty)) :
    MaskTyEnv.toTyEnv (paramMaskEnv params) = params := by
  induction params with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨x, τ⟩; exact congrArg ((x, τ) :: ·) ih

theorem paramMaskEnv_compat (params : List (Var × HLLC.Ty)) : MaskEnvCompat (paramMaskEnv params) [] := by
  intro x τ hlk
  rw [paramMaskEnv_toTyEnv] at hlk
  refine MaskTyEnv.relVar_of_lookup?_diag (fun e he => ?_) ?_
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; rfl
  · induction params with
    | nil => cases hlk
    | cons p ps ih =>
      rcases p with ⟨y, τ_y⟩
      dsimp only [HLLC.TyEnv.lookup?] at hlk
      change (if y == x then some (τ_y, defaultVarMask y) else MaskTyEnv.lookup? (paramMaskEnv ps) x) = _
      split at hlk
      · rename_i heq; injection hlk with hτ; subst hτ; cases eq_of_beq heq; simp
      · rename_i hne; simp only [hne]; exact ih hlk

theorem paramMaskEnv_genEnvSim {prog : HLLC.Prog} (hprog : HLLC.ProgWellTyped prog) (f : Var → Var) :
    ∀ {params : List (Var × HLLC.Ty)} {hvs : List HLLC.Val},
      (∀ p ∈ params, hllcTyHasNoFn p.2 = Bool.true) →
      List.Forall₂ (HLLC.ValHasType prog) hvs (params.map Prod.snd) →
      GenEnvSim prog (MaskTyEnv.mapRight f (paramMaskEnv params)) []
        ((params.map Prod.fst).zip hvs) ((params.map fun p => f p.1).zip hvs)
  | [], [], _, _ => fun _ _ _ _ h => absurd h MaskTyEnv.relVar_nil
  | [], _ :: _, _, hrel => by cases hrel
  | _ :: _, [], _, hrel => by cases hrel
  | (y, τ_y) :: ps, hv :: hs, hnf, hrel => by
    cases hrel with | cons hty hrest =>
    intro x₀ x₁ τ m h
    change MaskTyEnv.RelVar ((y, f y, τ_y, defaultVarMask y) :: MaskTyEnv.mapRight f (paramMaskEnv ps))
      x₀ x₁ τ m at h
    rcases MaskTyEnv.relVar_cons.mp h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hne₀, hne₁, h'⟩
    · refine .inr ⟨hv, hv, by simp [HLLCEnv.lookup?], by simp [HLLCEnv.lookup?],
        .of_valHasType_firstOrder hprog (hllcTyFirstOrder_of_hasNoFn (hnf _ List.mem_cons_self)) hty, ?_⟩
      unfold defaultVarMask; split <;> trivial
    · rcases paramMaskEnv_genEnvSim hprog f (fun p hp => hnf p (.tail _ hp)) hrest x₀ x₁ τ m h' with
        ⟨_, _, h''⟩ | ⟨w₀, w₁, h₀, h₁, hr, hm⟩
      · exact absurd h'' MaskTyEnv.relVar_nil
      · exact .inr ⟨w₀, w₁, by simp [HLLCEnv.lookup?, hne₀, h₀], by simp [HLLCEnv.lookup?, hne₁, h₁], hr, hm⟩

/-- Renaming invariance: a synthesized well-typed body evaluated on first-order arguments is
`TypedEvalEquiv` to its `applySubst` renaming evaluated on the renamed parameters. -/
theorem SynthExpr.typedEvalEquiv_applySubst_substMany {prog : HLLC.Prog} (hprog : HLLC.ProgWellTyped prog)
    (hprog_fo : ∀ fd ∈ prog,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {sub : IdSubst} (hinj : sub.Injective) {params : List (Var × HLLC.Ty)} {body : HLLC.Expr} {τ : HLLC.Ty}
    (hs : SynthExpr [] body .any) (ht : HLLC.HasType prog params body τ)
    (hnf : ∀ p ∈ params, hllcTyHasNoFn p.2 = Bool.true) {hvs : List HLLC.Val}
    (hvs_wt : List.Forall₂ (HLLC.ValHasType prog) hvs (params.map Prod.snd)) :
    TypedEvalEquiv prog τ (body.substMany ((params.map Prod.fst).zip hvs))
      ((body.applySubst sub).substMany ((params.map fun p => sub.applyHLLCVar p.1).zip hvs)) :=
  ((hs.to_closedSim_applySubst hinj (progValRel_call_of_firstOrder hprog hprog_fo) (paramMaskEnv_compat params)
    (by rw [paramMaskEnv_toTyEnv]; exact ht)).substMany lamSimSpec_prog
    (paramMaskEnv_genEnvSim hprog sub.applyHLLCVar hnf hvs_wt)).typedEvalEquiv lamSimSpec_prog

/-! ## 6. Vertical `ReorgHLLCM` / `ReorgHLLC` Evaluation Bridge (`ReorgHLLCM.typedEval_hllc`) -/

theorem TypedEvalEquiv.trans_stepEquiv {prog : HLLC.Prog} {τ : HLLC.Ty} {e₀ e₁ e₂ : HLLC.Expr}
    (h₀ : TypedEvalEquiv prog τ e₀ e₁) (hs : StepEquiv prog e₁ e₂) :
    TypedEvalEquiv prog τ e₀ e₂ where
  panic_iff := h₀.panic_iff.trans ⟨fun ⟨m, hp⟩ => hs.1 m .panic nofun hp, fun ⟨m, hp⟩ => hs.2 m .panic nofun hp⟩
  val_fwd m₀ v₀ hv₀ := by
    obtain ⟨m₁, v₁, hv₁, hr⟩ := h₀.val_fwd m₀ v₀ hv₀
    obtain ⟨m₂, hv₂⟩ := hs.1 m₁ (.val v₁) nofun hv₁
    exact ⟨m₂, v₁, hv₂, hr⟩
  val_bwd m₂ v₂ hv₂ := by
    obtain ⟨m₁, hv₁⟩ := hs.2 m₂ (.val v₂) nofun hv₂
    exact h₀.val_bwd m₁ v₂ hv₁

private theorem exists_mkTupleVal_of_valHasType_mkTupleTy :
    ∀ (τs : List HLLC.Ty) {hv : HLLC.Val},
      HLLC.ValHasType [] hv (mkTupleTy τs) →
      ∃ vs : List HLLC.Val, vs.length = τs.length ∧ hv = mkTupleVal vs
  | [], _, ht => by cases ht; exact ⟨[], rfl, rfl⟩
  | [_], hv, _ => ⟨[hv], rfl, rfl⟩
  | τ₀ :: τ₁ :: rest, _, ht => by
    cases ht with
    | pair ha hb =>
      rename_i a b
      obtain ⟨vs_tl, hlen, rfl⟩ := exists_mkTupleVal_of_valHasType_mkTupleTy (τ₁ :: rest) hb
      cases vs_tl with
      | nil => simp at hlen
      | cons v₁ vs' => exact ⟨a :: v₁ :: vs', congrArg Nat.succ hlen, rfl⟩

private theorem foldr_anonAlias_stepEquiv (prog : HLLC.Prog) (k_shr : HLLC.Expr) :
    ∀ (pairs : List (Unnamed × SymId × Ty)) (vs : List HLLC.Val) (ρ_syn ρ_sem : HLLCEnv),
      pairs.length = vs.length →
      (∀ pv ∈ pairs.zip vs, ρ_syn.lookup? (symVar pv.1.2.1) = some pv.2) →
      (∀ x, (∀ p ∈ pairs, x ≠ symVar p.2.1) → ρ_syn.lookup? x = ρ_sem.lookup? x) →
      StepEquiv prog
        ((pairs.foldr (fun (u, σ, _) acc => HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr).substMany ρ_syn)
        (k_shr.substMany (bindReleaseTupleEnv ρ_sem pairs (some (mkTupleVal vs))))
  | [], [], ρ_syn, ρ_sem, _, _, hkeep =>
    StepEquiv.of_eq (Expr.substMany_congr_lookup fun x _ => hkeep x nofun)
  | [(u, σ, τ)], [v], ρ_syn, ρ_sem, _, hsym, hkeep => by
    have hlk : ρ_syn.lookup? (symVar σ) = some v := hsym ((u, σ, τ), v) List.mem_cons_self
    have hstep : StepEquiv prog
        ((HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) k_shr).substMany ρ_syn)
        (k_shr.substMany (ρ_syn.set (anonVar u) v)) :=
      StepEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_var, hlk]; exact .val 0 _)
    refine hstep.trans (.of_eq (Expr.substMany_congr_lookup fun x _ => ?_))
    dsimp [bindReleaseTupleEnv, mkTupleVal]
    by_cases hu : x = anonVar u
    · subst hu; simp
    · by_cases hs : x = symVar σ
      · subst hs; simp [hlk]
      · simp [hu, hs, hkeep x fun _ hp => by rcases List.mem_singleton.mp hp with rfl; exact hs]
  | (u, σ, τ) :: p₁ :: rest, v :: v₁ :: vrest, ρ_syn, ρ_sem, hlen, hsym, hkeep => by
    have hlk : ρ_syn.lookup? (symVar σ) = some v := hsym ((u, σ, τ), v) List.mem_cons_self
    have hstep : StepEquiv prog
        ((HLLC.Expr.letIn (anonVar u) (.var (symVar σ))
          ((p₁ :: rest).foldr (fun (u', σ', _) acc => HLLC.Expr.letIn (anonVar u') (.var (symVar σ')) acc) k_shr)).substMany ρ_syn)
        (((p₁ :: rest).foldr (fun (u', σ', _) acc => HLLC.Expr.letIn (anonVar u') (.var (symVar σ')) acc) k_shr).substMany
          (ρ_syn.set (anonVar u) v)) :=
      StepEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_var, hlk]; exact .val 0 _)
    refine hstep.trans (foldr_anonAlias_stepEquiv prog k_shr (p₁ :: rest) (v₁ :: vrest)
      (ρ_syn.set (anonVar u) v) ((ρ_sem.set (symVar σ) v).set (anonVar u) v)
      (Nat.succ.inj hlen)
      (fun pv hpv => by
        rw [HLLCEnv.lookup?_set]; simp [(anonVar_ne_symVar u pv.1.2.1).symm, hsym pv (.tail _ hpv)])
      fun x hx => ?_)
    by_cases hu : x = anonVar u
    · subst hu; simp
    · by_cases hs : x = symVar σ
      · subst hs; simp [hlk]
      · simp [hu, hs, hkeep x fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hs) (hx p)]
  | [], _ :: _, _, _, hlen, _, _ | _ :: _, [], _, _, hlen, _, _
  | [_], _ :: _ :: _, _, _, hlen, _, _ | _ :: _ :: _, [_], _, _, hlen, _, _ => by simp at hlen

private theorem TranslateValHLLC.hasVar_backVar_false {Ω : State} {v : Val} {e : HLLC.Expr}
    (htr : TranslateValHLLC Ω v e) (a : AbsId) : e.hasVar (backVar a) = Bool.false := by
  induction htr with
  | lit _ | bot _ | loanMut _ _ | ignored _ => rfl
  | sym σ _ => exact beq_false_of_ne (symVar_ne_backVar σ a)
  | pair _ _ ih₀ ih₁ => simp [HLLC.Expr.hasVar, ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih
  | borrowShr _ _ _ ih | borrowRes _ _ _ ih => simpa [HLLC.Expr.hasVar] using ih

private theorem BindShrReleasesHLLC.hasVar_backVar_false {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k k_shr : HLLC.Expr}
    (hshr : BindShrReleasesHLLC Ω_rem shrPairs k k_shr) {a : AbsId}
    (hk : k.hasVar (backVar a) = Bool.false) : k_shr.hasVar (backVar a) = Bool.false := by
  induction hshr with
  | nil _ => exact hk
  | cons he _ ih => simp [HLLC.Expr.hasVar, he.hasVar_backVar_false a, ih hk]

private theorem BindShrReleasesHLLC.stepEquiv_env (prog : HLLC.Prog) {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k k_shr : HLLC.Expr} {ρ_in ρ_out : HLLCEnv}
    (hshr : BindShrReleasesHLLC Ω_rem shrPairs k k_shr)
    (henv : BindShrReleasesEnv Ω_rem shrPairs ρ_in ρ_out)
    (hsome : ∀ p ∈ shrPairs, ∀ ρ_cur : HLLCEnv,
      (∀ σ, ρ_cur.lookup? (symVar σ) = ρ_in.lookup? (symVar σ)) →
      ∃ hv, EvalVal Ω_rem ρ_cur (.borrowShr p.2.1 p.2.2) (some hv)) :
    StepEquiv prog (k_shr.substMany ρ_in) (k.substMany ρ_out) := by
  induction hshr generalizing ρ_in with
  | nil _ => cases henv; exact .refl prog _
  | @cons u ℓ τ rest _ k_rest e_shr he _ ih =>
    cases henv with
    | cons heval hrest_env =>
      obtain ⟨hv, heval_some⟩ := hsome (u, ℓ, τ) List.mem_cons_self ρ_in fun _ => rfl
      cases heval.det heval_some
      have hs := (he.stepEval_of_evalValDefault prog (EvalValDefault.of_evalVal_some heval_some) rfl).1
      exact (StepEquiv.substMany_letIn_of_stepEval_val hs).trans (ih hrest_env
        (fun p hp ρ_cur hsym_cur => hsome p (.tail _ hp) ρ_cur fun σ =>
          (hsym_cur σ).trans (by simp [(anonVar_ne_symVar u σ).symm])))

private theorem ReleaseAbsValsHLLC.borrowMut_tys_eq_t {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
    ((vs.flatMap Val.activeBorrowsMutTyped).map Prod.snd) = pairs.map (fun p => eraseTySharp p.2.2) := by
  induction hrel with
  | nil _ => rfl
  | plain hplain _ ih =>
    simpa [Val.activeBorrowsMutTyped_eq_nil_of_hasNoBorrows (hasNoBorrows_of_hasNoLoansOrBorrows hplain)] using ih
  | sharedBorrow _ _ ih => simpa [Val.activeBorrowsMutTyped] using ih
  | @mutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ hty _ ih => simp [Val.activeBorrowsMutTyped, hty, ih]

private theorem applyReorgEndAbs_stepEquiv {prog_hllc : HLLC.Prog} {S : EnvState} {Ω' : State}
    {A : RegionAbs} {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {k k_shr : HLLC.Expr} {ρ' : HLLCEnv} {τ_out : HLLC.Ty}
    (hS : S.SemWF prog_hllc) (hS' : (S.stepTo Ω' ρ').SemWF prog_hllc)
    (hA : S.Ω.findAbs? A.absId = some A)
    (hrel : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
    (hshr : BindShrReleasesHLLC (S.Ω.removeAbs A.absId) shrPairs k k_shr)
    (happly : ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ pairs shrPairs ρ')
    (hk : SynthCont k) (hwt : ContWellTyped prog_hllc Ω' k τ_out) :
    StepEquiv prog_hllc (k.substMany ρ') ((applyReorgEndAbs A pairs k_shr).substMany S.ρ) := by
  obtain ⟨hlm, hmem_shr, _, hnd_s, hfr_s, _, _⟩ := hrel.struct_props
  cases happly with | @mk hv_out? ρ' heval hshr_env =>
  obtain ⟨f_A, hlk_A, hf_A⟩ := hS.abs_wt A (List.mem_of_find?_eq_some hA)
  have hlm_ty : mkTupleTy A.loanMutTys = .unit := by simp [RegionAbs.loanMutTys, RegionAbs.loansMutTyped, hlm, mkTupleTy]
  have hbm_ty : mkTupleTy A.borrowMutTys = mkTupleTy (pairs.map (fun p => eraseTySharp p.2.2)) := by
    simp [RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, hrel.borrowMut_tys_eq_t]
  obtain ⟨hv_out, hpure_A, hwt_out⟩ := hf_A.2 (.lit .unit) (hlm_ty.symm ▸ .litUnit)
  rw [Expr.substMany_app, Expr.substMany_var, hlk_A, Expr.substMany_val] at heval
  cases heval.det hpure_A
  obtain ⟨vs, hvs_len, rfl⟩ := exists_mkTupleVal_of_valHasType_mkTupleTy _ (hbm_ty ▸ hwt_out)
  cases hpure_A with | @val m₀ _ hs_pure =>
  have hcall_ev : HLLC.StepEval prog_hllc m₀
      (((HLLC.Expr.app (.var (backVar A.absId)) (.val (.lit .unit)))).substMany S.ρ) (.val (mkTupleVal vs)) := by
    rw [Expr.substMany_app, Expr.substMany_var, hlk_A, Expr.substMany_val]
    exact HLLC.StepEval.prog_weaken_empty (prog := prog_hllc) hs_pure
  let symVars := pairs.map (fun (_, σ, _) => symVar σ)
  have hsym_nd : symVars.Nodup := by
    have hmap : symVars = (pairs.map (fun p => p.2.1)).map symVar := by simp [symVars, List.map_map]
    rw [hmap]; exact List.Pairwise.map symVar (fun _ _ h => mt symVar_inj.mp h) hnd_s
  have hk_shr_nt : ExprNoTmpVars k_shr := hshr.noTmpVars hk.no_tmp
  have halias_nt : ∀ j, 1 ≤ j →
      (pairs.foldr (fun (u, σ, _) acc => HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr).hasVar
        (tmpVar j) = Bool.false := fun j _ => by
    have h0 := hk_shr_nt j
    have haux : ∀ ps : List (Unnamed × SymId × Ty),
        (ps.foldr (fun (u, σ, _) acc => HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr).hasVar
          (tmpVar j) = Bool.false := by
      intro ps; induction ps with
      | nil => exact h0
      | cons p _ ih => rcases p with ⟨u, σ, _⟩; simp [HLLC.Expr.hasVar, beq_false_of_ne (symVar_ne_tmpVar σ j), ih]
    exact haux pairs
  have h₁ := StepEquiv.substMany_letTuple (prog := prog_hllc) symVars vs hcall_ev
    (by simp [symVars, hvs_len])
    (fun x hx j _ => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; exact symVar_ne_tmpVar p.2.1 j)
    halias_nt
  have hzip_sym : ∀ (ps : List (Unnamed × SymId × Ty)) (ws : List HLLC.Val),
      (ps.map (fun (_, σ, _) => symVar σ)).zip ws = (ps.zip ws).map (fun q => (symVar q.1.2.1, q.2)) := by
    intro ps; induction ps with
    | nil => simp
    | cons _ _ ih => intro ws; cases ws <;> simp [ih]
  have hmem_zip : ∀ (ps : List (Unnamed × SymId × Ty)) (ws : List HLLC.Val) (q : (Unnamed × SymId × Ty) × HLLC.Val),
      q ∈ ps.zip ws → q.1 ∈ ps := by
    intro ps; induction ps with
    | nil => simp
    | cons _ _ ih => intro ws q hq; cases ws with | nil => cases hq | cons _ _ => rcases List.mem_cons.mp hq with rfl | hr; exact List.mem_cons_self; exact .tail _ (ih _ _ hr)
  have h₂ := foldr_anonAlias_stepEquiv prog_hllc k_shr pairs vs (S.ρ.setList (symVars.zip vs)) S.ρ
    (by simp [hvs_len])
    (fun pv hpv => by
      have hm : (symVar pv.1.2.1, pv.2) ∈ symVars.zip vs := by
        dsimp [symVars]; rw [hzip_sym]; exact List.mem_map.mpr ⟨pv, hpv, rfl⟩
      exact HLLCEnv.lookup?_setList_zip_nodup S.ρ hsym_nd hm)
    (fun x hx => HLLCEnv.lookup?_setList_of_not_mem S.ρ _ fun hmem => by
      dsimp [symVars] at hmem; rw [hzip_sym, List.map_map] at hmem
      obtain ⟨pv, hpv, heq⟩ := List.mem_map.mp hmem
      exact hx pv.1 (hmem_zip _ _ _ hpv) heq.symm)
  have hk_noA : k.hasVar (backVar A.absId) = Bool.false := by
    cases h : k.hasVar (backVar A.absId)
    · rfl
    · exfalso
      rcases hwt.hasVar_imp_live hS'.wf.wf_Ω h with ⟨id, _, _, _, he⟩ | ⟨σ, _, he⟩ | ⟨B, hB, he⟩
      · exact identToHLLC_ne_backVar id A.absId he.symm
      · exact symVar_ne_backVar σ A.absId he.symm
      · rw [EnvState.Ω_stepTo, hrel.abs_eq] at hB
        exact (bne_iff_ne.mp (List.mem_filter.mp hB).2) (backVar_inj.mp he).symm
  let ρ_sem₁ := bindReleaseTupleEnv (S.ρ.erase (backVar A.absId)) pairs (some (mkTupleVal vs))
  have h₂_eq : k_shr.substMany (bindReleaseTupleEnv S.ρ pairs (some (mkTupleVal vs))) = k_shr.substMany ρ_sem₁ := by
    refine Expr.substMany_congr_lookup fun x hx => ?_
    have hneA : x ≠ backVar A.absId := fun hE => by subst hE; rw [hshr.hasVar_backVar_false hk_noA] at hx; cases hx
    have haux : ∀ (ρ₀ ρ₁ : HLLCEnv) (ps : List (Unnamed × SymId × Ty)) (w? : Option HLLC.Val),
        ρ₀.lookup? x = ρ₁.lookup? x →
        (bindReleaseTupleEnv ρ₀ ps w?).lookup? x = (bindReleaseTupleEnv ρ₁ ps w?).lookup? x := by
      intro ρ₀ ρ₁ ps w? heq
      induction ps generalizing ρ₀ ρ₁ w? with
      | nil => exact heq
      | cons p rest ih =>
        rcases p with ⟨u, σ, τ⟩
        have hstep (v : HLLC.Val) :
            (((ρ₀.set (symVar σ) v).set (anonVar u) v).lookup? x) =
              (((ρ₁.set (symVar σ) v).set (anonVar u) v).lookup? x) := by
          by_cases hu : x = anonVar u
          · subst hu; simp
          · by_cases hs : x = symVar σ
            · subst hs; simp
            · simp [hu, hs, heq]
        cases rest with
        | nil => exact hstep _
        | cons _ _ =>
          match w? with
          | some (.pair v₀ vr) => exact ih _ _ (some vr) (hstep v₀)
          | some (.lit _) | some (.inl _) | some (.inr _) | some (.lam _ _) | none =>
            exact ih _ _ none (hstep _)
    exact haux S.ρ (S.ρ.erase (backVar A.absId)) pairs (some (mkTupleVal vs))
      (by rw [HLLCEnv.lookup?_erase]; simp [hneA])
  let Ω_rem := S.Ω.removeAbs A.absId
  have hf_rem : ∀ ℓ, Ω_rem.findSharedLoanVal? ℓ = S.Ω.findSharedLoanVal? ℓ := fun ℓ =>
    findSharedLoanVal?_removeAbs_no_loanShr hS.wf.wf_Ω.allUniqueAbs hS.wf.uniqueLoanShr hA
      (fun z hz => hrel.vals_countLoanShr_zero hz ℓ)
  have hsym_mid : ∀ σ, ¬ Ω_rem.FreshSym σ → ρ_sem₁.lookup? (symVar σ) = S.ρ.lookup? (symVar σ) := fun σ hnot => by
    have haux : ∀ (ρ₀ : HLLCEnv) (ps : List (Unnamed × SymId × Ty)) (w? : Option HLLC.Val),
        (∀ p ∈ ps, p.2.1 ≠ σ) → (bindReleaseTupleEnv ρ₀ ps w?).lookup? (symVar σ) = ρ₀.lookup? (symVar σ) := by
      intro ρ₀ ps w? hne; induction ps generalizing ρ₀ w? with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨u, σ', τ⟩
        have hstep (v : HLLC.Val) : (((ρ₀.set (symVar σ') v).set (anonVar u) v).lookup? (symVar σ)) = ρ₀.lookup? (symVar σ) := by
          rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]
          simp [(anonVar_ne_symVar u σ).symm, mt symVar_inj.mp (hne _ List.mem_cons_self).symm]
        cases rest with
        | nil => exact hstep _
        | cons _ _ =>
          match w? with
          | some (.pair v₀ vr) => exact (ih _ (some vr) fun q hq => hne q (.tail _ hq)).trans (hstep v₀)
          | some (.lit _) | some (.inl _) | some (.inr _) | some (.lam _ _) | none =>
            exact (ih _ none fun q hq => hne q (.tail _ hq)).trans (hstep _)
    exact (haux _ _ _ fun p hp he => hnot (he ▸ hfr_s p hp)).trans
      (by rw [HLLCEnv.lookup?_erase]; simp [symVar_ne_backVar σ A.absId])
  have h₃ := hshr.stepEquiv_env prog_hllc hshr_env fun p hp ρ_cur hsym_cur => by
    have hbsr : S.Ω.containsBorrowShrRes p.2.1 := .inr ⟨A, List.mem_of_find?_eq_some hA,
      List.any_eq_true.mpr ⟨.borrowShr p.2.1 p.2.2, hmem_shr p hp, by simp [Val.containsBorrowShrRes]⟩⟩
    obtain ⟨w_ℓ, hf_ℓ⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr
      (hS.wf.uniqueLoanShr p.2.1) (hS.wf.wf_Ω.borrowShrResHasLoan p.2.1 hbsr)
    obtain ⟨hv_ℓ, hev_ℓ⟩ := hS.wf.evalVal_of_findSharedLoanVal? hf_ℓ
    have hsym_shr : ∀ ℓ' w' σ, S.Ω.findSharedLoanVal? ℓ' = some w' → w'.containsSym σ = Bool.true →
        ρ_cur.lookup? (symVar σ) = S.ρ.lookup? (symVar σ) :=
      fun ℓ' w' σ hf' hc' => (hsym_cur σ).trans (hsym_mid σ fun hfr =>
        hfr (EnvState.containsSym_of_findSharedLoanVal? ((hf_rem ℓ').trans hf') hc'))
    exact ⟨hv_ℓ, .borrowShr p.2.2 ((hf_rem p.2.1).trans hf_ℓ)
      (hev_ℓ.congr_find_and_sym hf_rem (hsym_shr p.2.1 w_ℓ · hf_ℓ) hsym_shr)⟩
  exact ((h₁.trans (h₂_eq ▸ h₂)).trans h₃).symm

private def eraseLetTupleVars : List Var → Nat → HLLCEnv → HLLCEnv
  | [], tmpBase, ρ => ρ.erase (tmpVar tmpBase)
  | [x], _, ρ => ρ.erase x
  | x :: x₁ :: rx, tmpBase, ρ =>
      eraseLetTupleVars (x₁ :: rx) (tmpBase + 1) ((ρ.erase (tmpVar tmpBase)).erase x)

private theorem substMany_letTuple_eraseLetTupleVars :
    ∀ (xs : List Var) (e_tup body : HLLC.Expr) (tmpBase : Nat) (ρ : HLLCEnv),
      (letTuple xs e_tup body tmpBase).substMany ρ =
        letTuple xs (e_tup.substMany ρ) (body.substMany (eraseLetTupleVars xs tmpBase ρ)) tmpBase
  | [], e_tup, body, tmpBase, ρ => by simp [letTuple, eraseLetTupleVars, Expr.substMany_letIn]
  | [x], e_tup, body, tmpBase, ρ => by simp [letTuple, eraseLetTupleVars, Expr.substMany_letIn]
  | x :: x₁ :: rx, e_tup, body, tmpBase, ρ => by
    let t := tmpVar tmpBase
    have ht₁ : (ρ.erase t).lookup? t = none := by simp [HLLCEnv.lookup?_erase]
    have ht₂ : ((ρ.erase t).erase x).lookup? t = none := by
      rw [HLLCEnv.lookup?_erase]; split <;> first | rfl | exact ht₁
    have ih := substMany_letTuple_eraseLetTupleVars (x₁ :: rx) (.snd (.var t)) body (tmpBase + 1)
      ((ρ.erase t).erase x)
    rw [show (HLLC.Expr.snd (.var t)).substMany ((ρ.erase t).erase x) = .snd (.var t) by
      rw [Expr.substMany_snd, Expr.substMany_var, ht₂]] at ih
    dsimp [letTuple, eraseLetTupleVars, t]
    rw [Expr.substMany_letIn, Expr.substMany_letIn, Expr.substMany_fst, Expr.substMany_var, ht₁, ih]

private theorem lookup?_eraseLetTupleVars_of_not_tmp :
    ∀ (xs : List Var) (tmpBase : Nat) (ρ : HLLCEnv) {y : Var},
      (∀ x ∈ xs, ∃ j, x = tmpVar j) → (∀ j, y ≠ tmpVar j) →
      (eraseLetTupleVars xs tmpBase ρ).lookup? y = ρ.lookup? y
  | [], tmpBase, ρ, _, _, hnt => by simp [eraseLetTupleVars, hnt tmpBase]
  | [x], _, ρ, _, hxs, hnt => by
    obtain ⟨j, rfl⟩ := hxs x List.mem_cons_self; simp [eraseLetTupleVars, hnt j]
  | x :: x₁ :: rx, tmpBase, ρ, _, hxs, hnt => by
    dsimp [eraseLetTupleVars]
    rw [lookup?_eraseLetTupleVars_of_not_tmp (x₁ :: rx) (tmpBase + 1) _
      (fun z hz => hxs z (.tail _ hz)) hnt]
    obtain ⟨j, rfl⟩ := hxs x List.mem_cons_self
    simp [hnt j, hnt tmpBase]

private theorem substMany_mkTupleExpr_map (ρ : HLLCEnv) :
    ∀ es : List HLLC.Expr, (mkTupleExpr es).substMany ρ = mkTupleExpr (es.map (·.substMany ρ))
  | [] => Expr.substMany_val _ _
  | [_] => rfl
  | e₀ :: e₁ :: rest => by
    dsimp [mkTupleExpr]
    rw [Expr.substMany_pair, substMany_mkTupleExpr_map ρ (e₁ :: rest)]
    rfl

private theorem mkReorgEndMutClosureBody_closureEquiv
    {absId : AbsId} {A A' : RegionAbs} {ℓ : Loan} {τ : Ty}
    {e_v : HLLC.Expr} {hv f_A : HLLC.Val} {ρ : HLLCEnv}
    (hno_tmp : ρ.NoTmpVars) (hlk_A : ρ.lookup? (backVar absId) = some f_A)
    (he_nt : ExprNoTmpVars e_v)
    (hs : HLLC.StepEval [] 1 (e_v.substMany ρ) (.val hv))
    (hc : ∀ x, (e_v.substMany ρ).hasVar x = Bool.false) :
    ClosureEquiv
      (.lam (tmpVar 0) ((mkReorgEndMutClosureBody absId A A' ℓ τ (.val hv)).substMany ρ))
      (.lam (tmpVar 0) ((mkReorgEndMutClosureBody absId A A' ℓ τ e_v).substMany ρ)) := by
  let m' := A'.numLoansMut
  let remVars := (List.range m').map (fun j => tmpVar (1 + j))
  let ρ_b := eraseLetTupleVars remVars (1 + m') ρ
  have hrem_tmp : ∀ x ∈ remVars, ∃ j, x = tmpVar j := fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact ⟨1 + j, rfl⟩
  have hlk_bA : ρ_b.lookup? (backVar absId) = some f_A :=
    (lookup?_eraseLetTupleVars_of_not_tmp remVars (1 + m') ρ hrem_tmp (backVar_ne_tmpVar absId)).trans hlk_A
  have ht0 : (HLLC.Expr.var (tmpVar 0)).substMany ρ = .var (tmpVar 0) := by
    rw [Expr.substMany_var, hno_tmp 0]
  unfold mkReorgEndMutClosureBody; dsimp only
  rw [substMany_letTuple_eraseLetTupleVars, substMany_letTuple_eraseLetTupleVars, ht0,
    Expr.substMany_app, Expr.substMany_app, Expr.substMany_var, hlk_bA,
    substMany_mkTupleExpr_map, substMany_mkTupleExpr_map]
  refine AppOnlySim.closureEquiv_lam (tmpVar 0)
    (AppOnlySim.letTuple remVars (1 + m') (.refl _) (.appClosure (ClosureEquiv.refl _) (.mkTupleExpr ?_)))
  have hpt : ∀ q : Loan × HLLC.Ty, AppOnlySim
      ((lookupLoanExpr (((ℓ, eraseTySharp τ), .val hv) ::
        (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, HLLC.Expr.var x))) q).substMany ρ_b)
      ((lookupLoanExpr (((ℓ, eraseTySharp τ), e_v) ::
        (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, HLLC.Expr.var x))) q).substMany ρ_b) := fun q => by
    dsimp only [lookupLoanExpr, List.findSome?_cons]
    by_cases hq : ((ℓ, eraseTySharp τ) == q) = Bool.true
    · simp only [hq, ↓reduceIte, Expr.substMany_val]
      have hev_eq : e_v.substMany ρ_b = e_v.substMany ρ := Expr.substMany_congr_lookup fun y hy =>
        lookup?_eraseLetTupleVars_of_not_tmp remVars (1 + m') ρ hrem_tmp fun j hE => by
          subst hE; rw [he_nt j] at hy; cases hy
      rw [hev_eq]
      exact .pureClosed (fun _ => rfl) hc (.val (.val 0 hv)) (.val hs)
    · simp only [Bool.not_eq_true] at hq; simp only [hq]
      exact .refl _
  induction A.loansMutTyped with
  | nil => exact .nil
  | cons q qs ih => exact .cons (hpt q) ih

private theorem exists_get_of_update_rootIdent? {Ω Ω' : State} {id_r : Ident}
    {h : Hole} {w : Val} (hr : h.rootIdent? = some id_r) (hu : Ω.update h w = some Ω') :
    ∃ v₂, Ω' id_r = some v₂ := by
  induction h generalizing w with
  | id x =>
    simp only [Hole.rootIdent?, State.update, Option.some.injEq] at hr hu
    subst hr; subst hu; exact ⟨w, State.set_self _ _ _⟩
  | abs _ _ => simp [Hole.rootIdent?] at hr
  | step h₀ δ ih =>
    cases δ <;> dsimp [State.update] at hu <;>
      (cases hl : Ω.lookup h₀ with
       | none => rw [hl] at hu; cases hu
       | some u => rw [hl] at hu; cases u <;> dsimp only at hu <;> first | exact ih hr hu | cases hu)

private theorem root_id_of_not_abs {h : Hole}
    (hnot : ∀ absId idx, h.root ≠ .abs absId idx) :
    ∃ id_r, h.root = .id id_r ∧ h.rootIdent? = some id_r := by
  induction h with
  | id x => exact ⟨x, rfl, rfl⟩
  | abs a i => exact False.elim (hnot a i rfl)
  | step _ _ ih => exact ih hnot

private theorem insideAbs_of_root_abs_priv {h : Hole} {a : AbsId} {i : Nat}
    (hr : h.root = .abs a i) : h.insideAbs = Bool.true := by
  induction h with
  | id _ => cases hr
  | abs _ _ => rfl
  | step _ _ ih => exact ih hr

private theorem applyReorgEndMut_stepOrSim
    {prog_hllc : HLLC.Prog} {S : EnvState} {Ω₁ Ω' : State}
    {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {ρ' : HLLCEnv} {k : HLLC.Expr}
    (hS : S.SemWF prog_hllc)
    (hloan : S.Ω.lookup h_loan = some (.loanMut ℓ τ))
    (hbor : S.Ω.lookup h_borrow = some (.borrowMut ℓ v))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hupd₁ : S.Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan v = some Ω')
    (huniq : h_loan.UniqueAbsIn S.Ω)
    (happly : ApplyReorgEndMutEnv S.Ω Ω' h_loan h_borrow ℓ τ v S.ρ ρ') :
    StepEquiv prog_hllc (k.substMany ρ') ((applyReorgEndMut S.Ω h_loan h_borrow k).substMany S.ρ) ∨
      ∃ absId f_sem f_syn,
        ρ' = S.ρ.set (backVar absId) f_sem ∧
        ((∃ x₁ b₁, f_syn = .lam x₁ b₁) ∧ ClosureEquiv f_sem f_syn) ∧
        StepEquiv prog_hllc ((applyReorgEndMut S.Ω h_loan h_borrow k).substMany S.ρ)
          (k.substMany (S.ρ.set (backVar absId) f_syn)) := by
  have ⟨e_v, hsome⟩ : ∃ e_v, holeToExprStateHLLC S.Ω h_borrow = some e_v := by
    cases h : holeToExprStateHLLC S.Ω h_borrow with
    | some e_v => exact ⟨e_v, rfl⟩
    | none =>
      obtain ⟨e_h, he_h⟩ := holeToExprHLLC_ne_none hnotInAbs
      dsimp [holeToExprStateHLLC] at h; rw [hbor, Option.map_some] at h
      cases v <;> simp [Val.stripLoans, he_h] at h
  obtain ⟨hlook₁, _, _, _, _, hf₁, hf₂⟩ := reorg_endMutBorrow_loanShr
    hS.wf.wf_Ω.allUniqueAbs hS.wf.uniqueLoanShr hS.wf.loanShrClean hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
  have habs₁ : Ω₁.abs = S.Ω.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd₁
  cases happly with
  | envRoot hnotAbs heval =>
    obtain ⟨id_root, hroot_id, hrootIdent⟩ := root_id_of_not_abs hnotAbs
    obtain ⟨v₂, hv₂⟩ := exists_get_of_update_rootIdent? hrootIdent hupd₂
    obtain ⟨hv, rfl, hs_ev, _, hevp_hv⟩ :=
      HoleOrValToExprHLLC.stepEval_of_lookup_borrowMut prog_hllc hS.wf hnotInAbs hbor (.someHole hsome) heval
    have hvc₁ : EnvState.ValCoherent { Ω := Ω₁, ρ := S.ρ } :=
      valCoherent_of_hole_update_bot hS.wf.val_coherent hbor hupd₁
        (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' _ => hf₁ ℓ')
    have hshr₂ : SharedLoansEvalPreserved { Ω := Ω₁, ρ := S.ρ } { Ω := Ω', ρ := S.ρ } :=
      SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' _ => hf₂ ℓ'
    obtain ⟨hv_upd, hhu, _⟩ := holeUpdateVal?_of_hole_update (S₁ := { Ω := Ω₁, ρ := S.ρ }) (ρ₂ := S.ρ)
      hvc₁ hrootIdent hlook₁ hupd₂ hv₂ hshr₂ (fun _ _ => rfl)
      (hevp_hv.congr_findSharedLoanVal?_eq fun ℓ' => (hf₂ ℓ').trans (hf₁ ℓ'))
    obtain ⟨e_upd, hhu_e, hs_upd⟩ := holeUpdateExprHLLC_stepEval_of_holeUpdateVal? (Nat.le_refl 1) hhu hs_ev
    left
    unfold applyReorgEndMut; rw [hsome, hroot_id]; dsimp only; rw [hhu_e]
    simp only [applyHoleUpdateEnv, Option.bind_some, hhu]
    exact (StepEquiv.substMany_letIn_of_stepEval_val hs_upd).symm
  | @absNone absId _ hroot hnone =>
    have habsId : h_loan.absId? = some absId := by rw [Hole.absId?_eq_root_absId?, hroot]; rfl
    rcases State.update_decomp hlook₁ hupd₂ with ⟨hna, _⟩ | ⟨_, absId', A, idx, _, rn, habsId', hfind₁, _, _, rfl, _⟩
    · rw [insideAbs_of_root_abs_priv hroot] at hna; cases hna
    · cases habsId'.symm.trans habsId
      have hfind : S.Ω.findAbs? absId = some A := by simpa [State.findAbs?, habs₁] using hfind₁
      have hA_id : A.absId = absId := eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hfind)
      have hfind' : (Ω₁.updateAbsVals absId (A.vals.set idx rn)).findAbs? absId = some { A with vals := A.vals.set idx rn } := by
        have hf : Ω₁.findAbs? A.absId = some A := hA_id ▸ hfind₁
        simpa [hA_id] using State.findAbs?_updateAbsVals_self hf (A.vals.set idx rn)
      exfalso; rcases hnone with hn | hn <;> simp [hfind, hfind'] at hn
  | @absSome absId _ A A' hv? e_tr hroot hA hA' heval htr =>
    obtain ⟨hv, rfl, hs_empty, hc_ev, _⟩ :=
      HoleOrValToExprHLLC.stepEval_of_lookup_borrowMut [] hS.wf hnotInAbs hbor (.someHole hsome) heval
    have hA_id : A.absId = absId := eq_of_beq (List.find?_some (p := fun (C : RegionAbs) => C.absId == absId) hA)
    obtain ⟨f_A, hlk_A, _⟩ := hS.abs_wt A (List.mem_of_find?_eq_some hA)
    rw [hA_id] at hlk_A
    right
    refine ⟨absId, _, _, rfl, ⟨⟨_, _, rfl⟩,
      mkReorgEndMutClosureBody_closureEquiv hS.wf.no_tmp hlk_A (holeToExprStateHLLC_noTmpVars hsome) hs_empty hc_ev⟩, ?_⟩
    simp only [applyReorgEndMut, hsome, hroot, hA, hloan, hbor, hupd₁, hupd₂, hA']
    exact StepEquiv.substMany_letIn_of_stepEval_val
      (by rw [Expr.substMany_lam, Expr.substMany_erase_tmpVar hS.wf.no_tmp]; exact .lam 0 _ _)

private theorem activateReserved_lookup?_eq
    {S₀ : EnvState} {Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty}
    {v : Val} {ρ' : HLLCEnv} (hS : S₀.WF)
    (hloan : S₀.Ω.lookup h_loan = some (.loanShr ℓ v))
    (hbor : S₀.Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
    (hloanNotAbs : h_loan.insideAbs = Bool.false)
    (hborNotAbs : h_borrow.insideAbs = Bool.false)
    (hvalid : v.canEndMutBor = Bool.true)
    (hnotInShr : h_loan.insideSharedValue = Bool.false)
    (hclear₁ : S₀.Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
    (hclear₂ : Ω₁.update h_loan v = some Ω₂)
    (hnoLoan : Ω₂.FreshLoan ℓ)
    (hupd₁ : S₀.Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
    (href : RefreshHoleRootEnv Ω' h_borrow S₀.ρ ρ') :
    ∀ x, ρ'.lookup? x = S₀.ρ.lookup? x := by
  obtain ⟨hdisj, hlook₃, _, _, _, _, hf₃, hf'⟩ := reorg_activateReserved_loanShr
    hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂
  have hf₀ : S₀.Ω.findSharedLoanVal? ℓ = some v :=
    State.findSharedLoanVal?_of_lookup_loanShr (hS.uniqueLoanShr ℓ) hloan
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)
  obtain ⟨hv_v, hev_v⟩ := hS.evalVal_of_findSharedLoanVal? hf₀
  have hvc₃ : EnvState.ValCoherent { Ω := Ω₃, ρ := S₀.ρ } :=
    valCoherent_of_hole_update_same hS.val_coherent hbor hupd₁
      (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' _ => hf₃ ℓ')
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) fun _ _ _ hevp => by
        cases hevp with | borrowRes _ _ hf_b hw_b =>
          cases hf₀.symm.trans hf_b; cases hev_v.det hw_b
          exact EvalValWithPrev.of_evalVal_some (.borrowMut ℓ (hev_v.congr_findSharedLoanVal?_eq hf₃)) (some hv_v)
  obtain ⟨Ω_mid, hm₁, hm₂⟩ := State.update_comm_of_disjoint hdisj.symm hclear₂
    ((State.update_idem hclear₁ _).trans hupd₁)
  have hnot_bsr₃ : ¬ Ω₃.containsBorrowShrRes ℓ := fun hbsr₃ => by
    have hm := State.AnyValTree.to_update_le hlook₃ hm₂
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs) (by simp [Val.treeSum, fBorShrRes])
      ((State.containsBorrowShrRes_iff_anyValTree _ ℓ).mp hbsr₃)
    have h₂ : Ω₂.AnyValTree (fBorShrRes ℓ) := by
      rcases State.AnyValTree.of_update hm₁ hm with h₂ | hv
      · exact h₂
      · exact State.AnyValTree.of_lookup (State.lookup_of_update hclear₂) (by simpa [Val.treeSum, fBorShrRes] using hv)
    have hle : ∀ u : Val, u.treeSum (fBorShrRes ℓ) ≤ u.treeSum (fLoanAny ℓ) := fun u => by
      induction u <;> simp only [Val.treeSum, fBorShrRes, fLoanAny] <;> omega
    exact hnoLoan ((State.containsLoan_iff_anyValTree _ ℓ).mpr
      (h₂.imp (fun ⟨i, u, hi, hp⟩ => ⟨i, u, hi, Nat.le_trans hp (hle u)⟩)
              (fun ⟨B, hB, u, hu, hp⟩ => ⟨B, hB, u, hu, Nat.le_trans hp (hle u)⟩)))
  have hvc' := valCoherent_of_hole_update_same (S₁ := { Ω := Ω₃, ρ := S₀.ρ })
    hvc₃ hlook₃ hupd₂
    (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' hb =>
      hf' ℓ' fun he => hnot_bsr₃ (he ▸ hb))
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) fun hv_u _ _ _ => .loanMut ℓ τ (some hv_u)
  exact href.lookup?_eq_of_valCoherent hvc'

private theorem ReorgHLLCM.liftSim
    {prog_hllc : HLLC.Prog} {m : SymMode} {τ_out : HLLC.Ty}
    (Inv : EnvState → Prop) (Rel : HLLC.Expr → HLLC.Expr → Prop)
    (hSem : ∀ {S}, Inv S → S.SemWF prog_hllc)
    (hPres : ∀ {S S'}, Inv S → ReorgEnv m S S' → Inv S')
    (hTrans : ∀ {a b c}, Rel a b → Rel b c → Rel a c)
    (hStep : ∀ {S' : EnvState} {k e₀ : HLLC.Expr},
      Inv S' → SynthCont k → ContWellTyped prog_hllc S'.Ω k τ_out →
      StepEquiv prog_hllc (k.substMany S'.ρ) e₀ → Rel (k.substMany S'.ρ) e₀)
    (hPure : ∀ {S : EnvState} {Ω' : State} {k e₀ : HLLC.Expr} {absId : AbsId} {f_sem f_syn : HLLC.Val},
      Inv { Ω := Ω', ρ := S.ρ.set (backVar absId) f_sem } →
      SynthCont k → ContWellTyped prog_hllc Ω' k τ_out →
        ((∃ x₁ b₁, f_syn = .lam x₁ b₁) ∧ ClosureEquiv f_sem f_syn) →
      StepEquiv prog_hllc e₀ (k.substMany (S.ρ.set (backVar absId) f_syn)) →
      Rel (k.substMany (S.ρ.set (backVar absId) f_sem)) e₀)
    {Ω₀ Ω' : State} {k e : HLLC.Expr} (hreorg : ReorgHLLCM m Ω₀ Ω' k e)
    {S : EnvState} (hΩ : S.Ω = Ω₀) (hInv : Inv S)
    (hk : SynthCont k) (hwt : ContWellTyped prog_hllc Ω' k τ_out) :
    ∃ S' : EnvState, S'.Ω = Ω' ∧ Inv S' ∧ ReorgEnv m S S' ∧
      Rel (k.substMany S'.ρ) (e.substMany S.ρ) := by
  induction hreorg generalizing S with
  | none =>
    rcases S with ⟨_, ρ_S⟩; dsimp only at hΩ; subst hΩ
    exact ⟨_, rfl, hInv, .none, hStep hInv hk hwt (.refl _ _)⟩
  | seq h₁ h₂ ih₁ ih₂ =>
    obtain ⟨S₁, hΩ₁, hInv₁, hr₁, hrel₁⟩ :=
      ih₁ hΩ hInv (h₂.preserves_synthCont hk) (fun _ hw₁ => reorgHLLCM_hasType h₂ hwt hw₁)
    obtain ⟨S₂, hΩ₂, hInv₂, hr₂, hrel₂⟩ := ih₂ hΩ₁ hInv₁ hk hwt
    exact ⟨S₂, hΩ₂, hInv₂, .seq hr₁ hr₂, hTrans hrel₂ hrel₁⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    rcases S with ⟨_, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hr := ReorgEnv.endSharedReservedBorrow (S := { Ω := _, ρ := ρ_S }) (m := m) hlook hv hnotInBor hnotInAbs hloan hupd
    exact ⟨_, rfl, hPres hInv hr, hr, hStep (hPres hInv hr) hk hwt (.refl _ _)⟩
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    rcases S with ⟨_, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hr := ReorgEnv.endSharedLoan (S := { Ω := _, ρ := ρ_S }) (m := m) hlook hnoBor hupd hfres_abs huniq
    exact ⟨_, rfl, hPres hInv hr, hr, hStep (hPres hInv hr) hk hwt (.refl _ _)⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty =>
    rcases S with ⟨_, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hS := hSem hInv
    obtain ⟨ρ', href, hr⟩ := ReorgEnv.exists_activateReserved_of_wf (m := m) hS.wf
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty
    have heq : ∀ k₀ : HLLC.Expr, k₀.substMany ρ' = k₀.substMany ρ_S := fun k₀ =>
      Expr.substMany_congr_lookup fun x _ => activateReserved_lookup?_eq hS.wf
        hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href x
    exact ⟨_, rfl, hPres hInv hr, hr, hStep (hPres hInv hr) hk hwt (heq _ ▸ .refl _ _)⟩
  | @expandPair _ _ h σ σ₀ σ₁ τ₀ τ₁ k_r hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    rcases S with ⟨Ω_S, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hS := hSem hInv
    have hcon := State.containsSymWithTy_of_lookup hlook
      (by simp [Val.containsSymWithTy] : (Val.sym σ (.pair τ₀ τ₁)).containsSymWithTy σ (.pair τ₀ τ₁) = Bool.true)
    obtain ⟨hv_p, hlk_σ, hwt_p⟩ := hS.sym_wt σ (.pair τ₀ τ₁) hcon
    cases hwt_p; rename_i hv₀ hv₁ _ _
    have hr := ReorgEnv.expandPair (S := { Ω := Ω_S, ρ := ρ_S }) (m := m) hm hlook hlk_σ hfresh₀ hfresh₁ hne hupd huniq
    have he_h : (holeToExprStateHLLC Ω_S h).getD (.val (.lit .unit)) = .var (symVar σ) := by
      simp [holeToExprStateHLLC, hlook, Val.stripLoans]
    have hne_σ₀ : symVar σ ≠ symVar σ₀ := mt symVar_inj.mp fun hE =>
      hfresh₀ (hE ▸ State.containsSym_of_containsSymWithTy hcon)
    have hs₁ : StepEquiv prog_hllc ((applyReorgExpandPair Ω_S h σ₀ σ₁ k_r).substMany ρ_S)
        ((HLLC.Expr.letIn (symVar σ₁) (.snd (.var (symVar σ))) k_r).substMany (ρ_S.set (symVar σ₀) hv₀)) := by
      unfold applyReorgExpandPair; rw [he_h]
      exact StepEquiv.substMany_letIn_of_stepEval_val
        (by rw [Expr.substMany_fst, Expr.substMany_var, hlk_σ]; exact .fstVal (.val 0 _))
    have hs₂ : StepEquiv prog_hllc
        ((HLLC.Expr.letIn (symVar σ₁) (.snd (.var (symVar σ))) k_r).substMany (ρ_S.set (symVar σ₀) hv₀))
        (k_r.substMany ((ρ_S.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁)) :=
      StepEquiv.substMany_letIn_of_stepEval_val (by
        rw [Expr.substMany_snd, Expr.substMany_var, HLLCEnv.lookup?_set]
        simp only [hne_σ₀, ↓reduceIte, hlk_σ]; exact .sndVal (.val 0 _))
    exact ⟨_, rfl, hPres hInv hr, hr, hStep (hPres hInv hr) hk hwt (hs₁.trans hs₂).symm⟩
  | endAbstraction hm hA hrel hshr huniq =>
    rcases S with ⟨_, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hS := hSem hInv
    obtain ⟨ρ', happly⟩ := ApplyReleaseAbsValsEnv.exists_of_wf hS.wf hA hrel
    have hr := ReorgEnv.endAbstraction (S := { Ω := _, ρ := ρ_S }) (m := m) hm hA hrel happly huniq
    exact ⟨_, rfl, hPres hInv hr, hr,
      hStep (hPres hInv hr) hk hwt (applyReorgEndAbs_stepEquiv hS (hSem (hPres hInv hr)) hA hrel hshr happly hk hwt)⟩
  | @endMutBorrow _ Ω₁ Ω_r h_loan h_borrow ℓ τ v k_r hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty =>
    rcases S with ⟨Ω_S, ρ_S⟩; dsimp only at hΩ; subst hΩ
    have hS := hSem hInv
    obtain ⟨ρ', happly⟩ := ApplyReorgEndMutEnv.exists_of_wf hS.wf Ω_r h_loan τ hbor
    have hr := ReorgEnv.endMutBorrow (S := { Ω := Ω_S, ρ := ρ_S }) (m := m)
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty
    rcases applyReorgEndMut_stepOrSim hS hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq happly with
      hstep | ⟨absId, f_sem, f_syn, rfl, hfn, hstep⟩
    · exact ⟨_, rfl, hPres hInv hr, hr, hStep (hPres hInv hr) hk hwt hstep⟩
    · exact ⟨_, rfl, hPres hInv hr, hr, hPure (S := { Ω := Ω_S, ρ := ρ_S }) (hPres hInv hr) hk hwt hfn hstep⟩

/-! ## 7. `EnvWT` & `TypedSemWF` Preservation and `TypedEvalEquiv` Bridges -/

theorem EnvState.EnvWT.empty : EnvState.empty.EnvWT :=
  fun _ _ hg _ => by simp [EnvState.empty] at hg

theorem EnvState.TypedSemWF.empty (prog_hllc : HLLC.Prog) : EnvState.empty.TypedSemWF prog_hllc :=
  ⟨EnvState.SemWF.empty prog_hllc, EnvState.EnvWT.empty⟩

theorem EnvState.SemWF.valHasType_id_of_noDeadLeaves {prog_hllc : HLLC.Prog} {S : EnvState}
    (hS : S.SemWF prog_hllc) {id : Ident} {w : Val}
    (hg : S.Ω id = some w) (hnb : w.isBot = Bool.false) (hnd : w.hasNoDeadLeaves = Bool.true) :
    ∃ hv, S.ρ.lookup? (identToHLLC id) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp w.ty) := by
  obtain ⟨hv, hlk, hevp⟩ := hS.wf.val_coherent id w hg hnb
  exact ⟨hv, hlk, hS.valHasType_of_evalValWithPrev_noDeadLeaves hevp rfl hnd
    (fun σ τ_s hs => .inl ⟨id, w, hg, hs⟩)
    (fun ℓ τ_b hb w' hf => eqUpToRegions_of_containsBorrowShrResWithTy hS.wf.wf_Ω (.inl ⟨id, w, hg, hb⟩) hf)⟩

theorem EnvState.SemWF.envWT_of_noDeadLeaves {prog_hllc : HLLC.Prog} {S : EnvState}
    (hS : S.SemWF prog_hllc)
    (hnd : ∀ id w, S.Ω id = some w → w.isBot = Bool.false → w.hasNoDeadLeaves = Bool.true) :
    S.EnvWT :=
  fun id w hg hnb => hS.valHasType_id_of_noDeadLeaves hg hnb (hnd id w hg hnb)

theorem EnvState.TypedSemWF.of_noDeadLeaves {prog_hllc : HLLC.Prog} {S : EnvState}
    (hS : S.SemWF prog_hllc)
    (hnd : ∀ id w, S.Ω id = some w → w.isBot = Bool.false → w.hasNoDeadLeaves = Bool.true) :
    S.TypedSemWF prog_hllc :=
  ⟨hS, hS.envWT_of_noDeadLeaves hnd⟩

private theorem valHasType_of_evalVal_raw {Ω : State} {ρ : HLLCEnv}
    (hΩ : Ω.WF)
    (hsym_wt : ∀ σ τ, Ω.containsSymWithTy σ τ →
      ∃ hv, ρ.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ))
    {v : Val} {hv? : Option HLLC.Val} {hv : HLLC.Val}
    (hev : EvalVal Ω ρ v hv?) (hhv : hv? = some hv)
    (hsym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true → Ω.containsSymWithTy σ τ)
    (hbor : ∀ ℓ τ_b, v.containsBorrowShrResWithTy ℓ τ_b = Bool.true →
      ∀ w, Ω.findSharedLoanVal? ℓ = some w → EqUpToRegions w.ty τ_b) :
    HLLC.ValHasType [] hv (eraseTySharp v.ty) := by
  induction hev generalizing hv with
  | lit l => injection hhv with h; subst h; exact evalLit_valHasType [] l
  | sym σ τ =>
    obtain ⟨hv', hlk, hty⟩ := hsym_wt σ τ (hsym σ τ (by simp [Val.containsSymWithTy]))
    rw [hlk] at hhv; injection hhv with h; exact h ▸ hty
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv
    exact .pair (ih₀ rfl (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
                  (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
                (ih₁ rfl (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
                  (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
  | @left _ _ hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv; exact .inl (ih rfl hsym hbor)
  | @right _ _ hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv; exact .inr (ih rfl hsym hbor)
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hhv hsym hbor
  | @borrowShr ℓ τ w _ hfind _ ih | @borrowRes ℓ τ w _ hfind _ ih =>
    have hcon_w := State.findSharedLoanVal?_some_implies hfind
    have hw_ty := eraseTySharp_eq_of_eqUpToRegions (hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy]) w hfind)
    dsimp only [Val.ty]
    exact hw_ty ▸ ih hhv
      (fun σ' τ' hs => hcon_w.imp (fun ⟨id, z, hg, hls⟩ => ⟨id, z, hg, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩)
        (fun ⟨A, hA, z, hz, hls⟩ => ⟨A, hA, z, hz, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩))
      (fun ℓ' τ' hb w' hf' => eqUpToRegions_of_containsBorrowShrResWithTy hΩ
        (hcon_w.imp (fun ⟨id, z, hg, hls⟩ => ⟨id, z, hg, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩)
          (fun ⟨A, hA, z, hz, hls⟩ => ⟨A, hA, z, hz, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩)) hf')
  | bot _ | loanMut _ _ | ignored _ => cases hhv

private theorem valHasType_of_evalValWithPrev_raw {Ω : State} {ρ : HLLCEnv}
    (hΩ : Ω.WF)
    (hsym_wt : ∀ σ τ, Ω.containsSymWithTy σ τ →
      ∃ hv, ρ.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ))
    {v : Val} {prev? hv? : Option HLLC.Val} {hv : HLLC.Val}
    (hev : EvalValWithPrev Ω ρ v prev? hv?) (hhv : hv? = some hv)
    (hprev : ∀ p, prev? = some p → HLLC.ValHasType [] p (eraseTySharp v.ty))
    (hsym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true → Ω.containsSymWithTy σ τ)
    (hbor : ∀ ℓ τ_b, v.containsBorrowShrResWithTy ℓ τ_b = Bool.true →
      ∀ w, Ω.findSharedLoanVal? ℓ = some w → EqUpToRegions w.ty τ_b) :
    HLLC.ValHasType [] hv (eraseTySharp v.ty) := by
  induction hev generalizing hv with
  | lit l _ => injection hhv with h; subst h; exact evalLit_valHasType [] l
  | sym σ τ _ =>
    obtain ⟨hv', hlk, hty⟩ := hsym_wt σ τ (hsym σ τ (by simp [Val.containsSymWithTy]))
    rw [hlk] at hhv; injection hhv with h; exact h ▸ hty
  | @pair _ _ pv hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases hv₀? <;> cases hv₁? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv
    refine .pair (ih₀ rfl (fun p₀ hp₀ => ?_) (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
                    (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
                 (ih₁ rfl (fun p₁ hp₁ => ?_) (fun σ τ hs => hsym σ τ (by simp [Val.containsSymWithTy, hs]))
                    (fun ℓ τ hb => hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy, hb])))
    · match pv with
      | some (.pair q₀ _) => injection hp₀ with he; subst he; cases hprev _ rfl with | pair t₀ _ => exact t₀
      | some (.lit _) | some (.inl _) | some (.inr _) | some (.lam _ _) | none => cases hp₀
    · match pv with
      | some (.pair _ q₁) => injection hp₁ with he; subst he; cases hprev _ rfl with | pair _ t₁ => exact t₁
      | some (.lit _) | some (.inl _) | some (.inr _) | some (.lam _ _) | none => cases hp₁
  | @left _ _ pv hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv; refine .inl (ih rfl (fun p₀ hp₀ => ?_) hsym hbor)
    match pv with
    | some (.inl q₀) => injection hp₀ with he; subst he; cases hprev _ rfl with | inl t₀ => exact t₀
    | some (.lit _) | some (.pair _ _) | some (.inr _) | some (.lam _ _) | none => cases hp₀
  | @right _ _ pv hv₀? _ ih =>
    cases hv₀? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hhv
    subst hhv; refine .inr (ih rfl (fun p₁ hp₁ => ?_) hsym hbor)
    match pv with
    | some (.inr q₁) => injection hp₁ with he; subst he; cases hprev _ rfl with | inr t₁ => exact t₁
    | some (.lit _) | some (.pair _ _) | some (.inl _) | some (.lam _ _) | none => cases hp₁
  | borrowMut _ _ ih | loanShr _ _ ih => exact ih hhv hprev hsym hbor
  | @borrowShr ℓ τ _ w _ hfind hev_w | @borrowRes ℓ τ _ w _ hfind hev_w =>
    have hcon_w := State.findSharedLoanVal?_some_implies hfind
    have hw_ty := eraseTySharp_eq_of_eqUpToRegions (hbor ℓ τ (by simp [Val.containsBorrowShrResWithTy]) w hfind)
    dsimp only [Val.ty]
    exact hw_ty ▸ valHasType_of_evalVal_raw hΩ hsym_wt hev_w hhv
      (fun σ' τ' hs => hcon_w.imp (fun ⟨id, z, hg, hls⟩ => ⟨id, z, hg, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩)
        (fun ⟨A, hA, z, hz, hls⟩ => ⟨A, hA, z, hz, Val.containsSymWithTy_of_containsLoanShrWithVal hls hs⟩))
      (fun ℓ' τ' hb w' hf' => eqUpToRegions_of_containsBorrowShrResWithTy hΩ
        (hcon_w.imp (fun ⟨id, z, hg, hls⟩ => ⟨id, z, hg, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩)
          (fun ⟨A, hA, z, hz, hls⟩ => ⟨A, hA, z, hz, Val.containsBorrowShrResWithTy_of_containsLoanShrWithVal hls hb⟩)) hf')
  | bot _ _ | loanMut _ _ _ => exact hprev hv hhv
  | ignored _ _ => cases hhv

theorem EnvState.SemWF.valHasType_of_evalValWithPrev {prog_hllc : HLLC.Prog} {S : EnvState}
    (hS : S.SemWF prog_hllc) {v : Val} {prev? hv? : Option HLLC.Val} {hv : HLLC.Val}
    (hev : EvalValWithPrev S.Ω S.ρ v prev? hv?) (hhv : hv? = some hv)
    (hprev : ∀ p, prev? = some p → HLLC.ValHasType [] p (eraseTySharp v.ty))
    (hsym : ∀ σ τ, v.containsSymWithTy σ τ = Bool.true → S.Ω.containsSymWithTy σ τ)
    (hbor : ∀ ℓ τ_b, v.containsBorrowShrResWithTy ℓ τ_b = Bool.true →
      ∀ w, S.Ω.findSharedLoanVal? ℓ = some w → EqUpToRegions w.ty τ_b) :
    HLLC.ValHasType [] hv (eraseTySharp v.ty) :=
  valHasType_of_evalValWithPrev_raw hS.wf.wf_Ω hS.sym_wt hev hhv hprev hsym hbor

theorem EnvState.EnvWT.valHasType_of_evalHolePrev? {S : EnvState} (henv : S.EnvWT)
    {h : Hole} {u : Val} {q : HLLC.Val}
    (hlook : S.Ω.lookup h = some u) (hnb : ∀ x, h = .id x → u.isBot = Bool.false)
    (hevp : evalHolePrev? S.ρ h = some q) :
    HLLC.ValHasType [] q (eraseTySharp u.ty) := by
  induction h generalizing u q with
  | id x =>
    obtain ⟨hv, hlk, hty⟩ := henv x u hlook (hnb x rfl)
    dsimp [evalHolePrev?] at hevp; rw [hlk] at hevp; injection hevp with he; exact he ▸ hty
  | abs _ _ => cases hevp
  | step hp δ ih =>
    cases hlp : S.Ω.lookup hp with
    | none => cases δ <;> simp [State.lookup, hlp] at hlook
    | some p₁ =>
      cases δ <;> dsimp [State.lookup, evalHolePrev?] at hlook hevp <;> rw [hlp] at hlook <;>
        cases p₁ <;> dsimp only at hlook <;> try contradiction
      · cases hlook; match hqp : evalHolePrev? S.ρ hp with
        | some (.pair _ _) =>
          rw [hqp] at hevp; injection hevp with he; subst he
          cases ih hlp (fun _ _ => rfl) hqp with | pair t₀ _ => exact t₀
        | some (.lit _) | some (.inl _) | some (.inr _) | some (.lam _ _) | none => rw [hqp] at hevp; cases hevp
      · cases hlook; match hqp : evalHolePrev? S.ρ hp with
        | some (.pair _ _) =>
          rw [hqp] at hevp; injection hevp with he; subst he
          cases ih hlp (fun _ _ => rfl) hqp with | pair _ t₁ => exact t₁
        | some (.lit _) | some (.inl _) | some (.inr _) | some (.lam _ _) | none => rw [hqp] at hevp; cases hevp
      · cases hlook; match hqp : evalHolePrev? S.ρ hp with
        | some (.inl _) =>
          rw [hqp] at hevp; injection hevp with he; subst he
          cases ih hlp (fun _ _ => rfl) hqp with | inl t₀ => exact t₀
        | some (.lit _) | some (.pair _ _) | some (.inr _) | some (.lam _ _) | none => rw [hqp] at hevp; cases hevp
      · cases hlook; match hqp : evalHolePrev? S.ρ hp with
        | some (.inr _) =>
          rw [hqp] at hevp; injection hevp with he; subst he
          cases ih hlp (fun _ _ => rfl) hqp with | inr t₁ => exact t₁
        | some (.lit _) | some (.pair _ _) | some (.inl _) | some (.lam _ _) | none => rw [hqp] at hevp; cases hevp
      · cases hlook; simpa [Val.ty, eraseTySharp] using ih hlp (fun _ _ => rfl) hevp
      · cases hlook; simpa [Val.ty, eraseTySharp] using ih hlp (fun _ _ => rfl) hevp

theorem EnvState.TypedSemWF.valHasType_of_evalHoleOrVal {prog_hllc : HLLC.Prog} {S : EnvState}
    (hS : S.TypedSemWF prog_hllc) {h : Hole} {u v : Val} {hv : HLLC.Val}
    (hlook : S.Ω.lookup h = some u)
    (hu : u = v ∨ (∃ ℓ, u = .borrowMut ℓ v) ∨ (∃ ℓ, u = .loanShr ℓ v))
    (heval : EvalHoleOrVal S.Ω S.ρ h v (some hv)) :
    HLLC.ValHasType [] hv (eraseTySharp v.ty) := by
  have hsym : ∀ σ τ_s, v.containsSymWithTy σ τ_s = Bool.true → S.Ω.containsSymWithTy σ τ_s :=
    fun σ τ_s hs => State.containsSymWithTy_of_lookup hlook
      (by rcases hu with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simpa [Val.containsSymWithTy] using hs)
  have hbor : ∀ ℓ τ_b, v.containsBorrowShrResWithTy ℓ τ_b = Bool.true →
      ∀ w, S.Ω.findSharedLoanVal? ℓ = some w → EqUpToRegions w.ty τ_b :=
    fun ℓ τ_b hb w hf => eqUpToRegions_of_containsBorrowShrResWithTy hS.wf.wf_Ω
      (State.containsBorrowShrResWithTy_of_lookup hlook
        (by rcases hu with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simpa [Val.containsBorrowShrResWithTy] using hb)) hf
  cases heval with
  | noneHole _ hevd => exact hS.valHasType_of_evalValDefault hevd rfl hsym hbor
  | someHole hsome hevp =>
    have hnb : ∀ x, h = .id x → u.isBot = Bool.false := fun x hx => by
      subst hx; cases hb : u.isBot; rfl
      cases u <;> simp only [Val.isBot, Bool.false_eq_true] at hb
      simp [holeToExprStateHLLC, hlook, Val.stripLoans] at hsome
    have huty : eraseTySharp u.ty = eraseTySharp v.ty := by
      rcases hu with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    exact hS.valHasType_of_evalValWithPrev hevp rfl
      (fun q hq => huty ▸ hS.env_wt.valHasType_of_evalHolePrev? hlook hnb hq) hsym hbor

theorem env_ty_of_update {Ω Ω' : State} {h : Hole} {u w_new w' : Val} {id : Ident}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w_new = some Ω')
    (hty : eraseTySharp w_new.ty = eraseTySharp u.ty)
    (hnb_new : ∀ x, h = .id x → w_new.isBot = Bool.false → u.isBot = Bool.false)
    (hg' : Ω' id = some w') (hnb' : w'.isBot = Bool.false) :
    ∃ w, Ω id = some w ∧ w.isBot = Bool.false ∧ eraseTySharp w'.ty = eraseTySharp w.ty := by
  induction h generalizing u w_new with
  | id x =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd; subst hupd
    by_cases he : id = x
    · subst he; rw [State.set_self] at hg'; cases hg'; exact ⟨u, hlook, hnb_new id rfl hnb', hty⟩
    · rw [State.set_ne _ _ he] at hg'; exact ⟨w', hg', hnb', rfl⟩
  | abs _ _ =>
    dsimp [State.update] at hupd; split at hupd <;> try contradiction
    split at hupd <;> try contradiction
    cases hupd; exact ⟨w', hg', hnb', rfl⟩
  | step h₀ δ ih =>
    cases δ <;> dsimp [State.lookup, State.update] at hlook hupd <;>
      (cases hl₀ : Ω.lookup h₀ with
       | none => rw [hl₀] at hupd; cases hupd
       | some u₀ =>
         rw [hl₀] at hlook hupd; cases u₀ <;> dsimp only at hlook hupd <;> try contradiction
         cases hlook
         exact ih hl₀ hupd (by simp [Val.ty, hty]) (fun _ _ _ => rfl))

theorem holeUpdateVal?_valHasType {Ω₁ Ω' : State} {ρ : HLLCEnv}
    (henv₁ : EnvState.EnvWT { Ω := Ω₁, ρ := ρ })
    {h : Hole} {u w_new w' : Val} {id_root : Ident} {rhs hv_upd : HLLC.Val}
    (hlook : Ω₁.lookup h = some u) (hupd : Ω₁.update h w_new = some Ω')
    (hty : eraseTySharp w_new.ty = eraseTySharp u.ty)
    (hhu : holeUpdateVal? ρ h rhs = some (id_root, hv_upd))
    (hrhs : HLLC.ValHasType [] rhs (eraseTySharp w_new.ty))
    (hg' : Ω' id_root = some w') :
    HLLC.ValHasType [] hv_upd (eraseTySharp w'.ty) := by
  induction h generalizing u w_new rhs with
  | id x =>
    simp only [State.update, holeUpdateVal?, Option.some.injEq, Prod.mk.injEq] at hupd hhu
    rcases hhu with ⟨rfl, rfl⟩; subst hupd; rw [State.set_self] at hg'; cases hg'; exact hrhs
  | abs _ _ => cases hhu
  | step hp δ ih =>
    cases hlp : Ω₁.lookup hp with
    | none => cases δ <;> simp [State.lookup, hlp] at hlook
    | some p₁ =>
      cases δ <;> dsimp [State.lookup, State.update] at hlook hupd <;> rw [hlp] at hlook hupd <;>
        cases p₁ <;> dsimp only at hlook hupd <;> try contradiction
      · cases hlook; dsimp [holeUpdateVal?] at hhu
        match hqp : evalHolePrev? ρ hp with
        | some (.pair _ _) =>
          rw [hqp] at hhu
          cases henv₁.valHasType_of_evalHolePrev? hlp (fun _ _ => rfl) hqp with
          | pair _ t₁ => exact ih hlp hupd (by simp [Val.ty, hty]) hhu (.pair hrhs t₁)
        | some (.lit _) | some (.inl _) | some (.inr _) | some (.lam _ _) | none => rw [hqp] at hhu; cases hhu
      · cases hlook; dsimp [holeUpdateVal?] at hhu
        match hqp : evalHolePrev? ρ hp with
        | some (.pair _ _) =>
          rw [hqp] at hhu
          cases henv₁.valHasType_of_evalHolePrev? hlp (fun _ _ => rfl) hqp with
          | pair t₀ _ => exact ih hlp hupd (by simp [Val.ty, hty]) hhu (.pair t₀ hrhs)
        | some (.lit _) | some (.inl _) | some (.inr _) | some (.lam _ _) | none => rw [hqp] at hhu; cases hhu
      · cases hlook; exact ih hlp hupd (by simp [Val.ty, hty]) hhu (.inl hrhs)
      · cases hlook; exact ih hlp hupd (by simp [Val.ty, hty]) hhu (.inr hrhs)
      · cases hlook; exact ih hlp hupd (by simp [Val.ty, hty]) hhu hrhs
      · cases hlook; exact ih hlp hupd (by simp [Val.ty, hty]) hhu hrhs

theorem RefreshIdentEnv.preserves_envWT {Ω_upd : State} {id₀ : Ident} {ρ₀ ρ' : HLLCEnv}
    (href : RefreshIdentEnv Ω_upd id₀ ρ₀ ρ')
    (henv₀ : EnvState.EnvWT { Ω := Ω_upd, ρ := ρ₀ })
    (hΩ : Ω_upd.WF)
    (hsym_wt : ∀ σ τ, Ω_upd.containsSymWithTy σ τ →
      ∃ hv, ρ₀.lookup? (symVar σ) = some hv ∧ HLLC.ValHasType [] hv (eraseTySharp τ)) :
    EnvState.EnvWT { Ω := Ω_upd, ρ := ρ' } := by
  cases href with
  | inactive _ => exact henv₀
  | @active w hv? hlook hnotBot heval =>
    cases hv? with
    | none => exact henv₀
    | some hv =>
      intro id w' hg' hnb'
      by_cases he : id = id₀
      · subst he; rw [hlook] at hg'; cases hg'
        refine ⟨hv, by simp [HLLCEnv.setOpt], valHasType_of_evalValWithPrev_raw hΩ hsym_wt heval rfl
          (fun p hp => ?_) (fun σ τ hs => .inl ⟨id, w, hlook, hs⟩)
          (fun ℓ τ_b hb w'' hf => eqUpToRegions_of_containsBorrowShrResWithTy hΩ (.inl ⟨id, w, hlook, hb⟩) hf)⟩
        obtain ⟨q, hq, hqt⟩ := henv₀ id w hlook hnotBot
        rw [hq] at hp; injection hp with hp'; exact hp' ▸ hqt
      · rw [HLLCEnv.lookup?_setOpt_of_ne ρ₀ (fun hc => he (identToHLLC_inj.mp hc)) (some hv)]
        exact henv₀ id w' hg' hnb'

private theorem releaseAbsVals_id_inv {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {id : Ident} {w' : Val} (hg' : Ω' id = some w') :
    w'.hasNoDeadLeaves = Bool.true ∨
      (Ω id = some w' ∧ (∀ p ∈ pairs, id ≠ .unnamed p.1) ∧ (∀ p ∈ shrPairs, id ≠ .unnamed p.1)) := by
  induction hrel with
  | nil _ => exact .inr ⟨hg', nofun, nofun⟩
  | plain _ _ ih => exact ih hg'
  | @sharedBorrow _ _ _ _ _ u _ _ _ _ ih =>
    rcases ih hg' with hnd | ⟨hset, hp, hs⟩
    · exact .inl hnd
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hset; cases hset; exact .inl rfl
      · rw [State.set_ne _ _ he] at hset
        exact .inr ⟨hset, hp, fun p hm => (List.mem_cons.mp hm).elim (fun h => h ▸ he) (hs p)⟩
  | @mutBorrow _ _ _ _ _ u _ _ _ _ _ _ _ _ _ _ ih =>
    rcases ih hg' with hnd | ⟨hset, hp, hs⟩
    · exact .inl hnd
    · by_cases he : id = .unnamed u
      · subst he; rw [State.set_self] at hset; cases hset; exact .inl rfl
      · rw [State.set_ne _ _ he] at hset
        exact .inr ⟨hset, fun p hm => (List.mem_cons.mp hm).elim (fun h => h ▸ he) (hp p), hs⟩

private theorem applyReleaseAbsValsEnv_lookup?_ident {Ω_rem : State} {absId : AbsId} {ρ ρ' : HLLCEnv}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {id : Ident}
    (happly : ApplyReleaseAbsValsEnv Ω_rem absId ρ pairs shrPairs ρ')
    (hp : ∀ p ∈ pairs, id ≠ .unnamed p.1) (hs : ∀ p ∈ shrPairs, id ≠ .unnamed p.1) :
    ρ'.lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id) := by
  cases happly with | mk _ hshr =>
  have h₁ : ∀ {ρ₀ ρ_o sp}, BindShrReleasesEnv Ω_rem sp ρ₀ ρ_o →
      (∀ p ∈ sp, id ≠ .unnamed p.1) → ρ_o.lookup? (identToHLLC id) = ρ₀.lookup? (identToHLLC id) := by
    intro _ _ _ hb hsp; induction hb with
    | nil _ => rfl
    | @cons u _ _ _ _ _ hv? _ _ ih =>
      exact (ih fun p hm => hsp p (.tail _ hm)).trans
        (HLLCEnv.lookup?_setOpt_of_ne _ (fun hc => hsp _ List.mem_cons_self (identToHLLC_inj.mp hc)) hv?)
  have h₂ : ∀ (ρ₀ : HLLCEnv) (ps : List (Unnamed × SymId × Ty)) (w? : Option HLLC.Val),
      (∀ p ∈ ps, id ≠ .unnamed p.1) →
      (bindReleaseTupleEnv ρ₀ ps w?).lookup? (identToHLLC id) = ρ₀.lookup? (identToHLLC id) := by
    intro ρ₀ ps w? hps; induction ps generalizing ρ₀ w? with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨u, σ, τ⟩
      have hst (v : HLLC.Val) : (((ρ₀.set (symVar σ) v).set (anonVar u) v).lookup? (identToHLLC id)) = ρ₀.lookup? (identToHLLC id) := by
        rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set]
        simp [show identToHLLC id ≠ anonVar u from fun hc => hps _ List.mem_cons_self (identToHLLC_inj.mp hc),
              identToHLLC_ne_symVar id σ]
      cases rest with
      | nil => exact hst _
      | cons _ _ =>
        match w? with
        | some (.pair v₀ vr) => exact (ih _ (some vr) fun q hq => hps q (.tail _ hq)).trans (hst v₀)
        | some (.lit _) | some (.inl _) | some (.inr _) | some (.lam _ _) | none =>
          exact (ih _ none fun q hq => hps q (.tail _ hq)).trans (hst _)
  exact (h₁ hshr hs).trans ((h₂ _ _ _ hp).trans (by rw [HLLCEnv.lookup?_erase]; simp [identToHLLC_ne_backVar id absId]))

theorem ReorgEnv.preserves_typedSemWF {prog_hllc : HLLC.Prog} {m : SymMode} {S S' : EnvState}
    (hreorg : ReorgEnv m S S') (hS : S.TypedSemWF prog_hllc) : S'.TypedSemWF prog_hllc := by
  induction hreorg with
  | none => exact hS
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hS)
  | @endSharedReservedBorrow S₀ Ω' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    refine ⟨(ReorgEnv.endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd (m := m)).preserves_semWF hS.toSemWF,
      fun id w' hg' hnb' => ?_⟩
    obtain ⟨w, hg, hnb, heq⟩ := env_ty_of_update hlook hupd rfl (fun _ _ hb => False.elim (by cases hb)) hg' hnb'
    obtain ⟨hv₀, hlk, hwt⟩ := hS.env_wt id w hg hnb; exact ⟨hv₀, hlk, heq ▸ hwt⟩
  | @endSharedLoan S₀ Ω' h ℓ v hlook hnoBor hupd hfres_abs huniq =>
    refine ⟨(ReorgEnv.endSharedLoan hlook hnoBor hupd hfres_abs huniq (m := m)).preserves_semWF hS.toSemWF,
      fun id w' hg' hnb' => ?_⟩
    obtain ⟨w, hg, hnb, heq⟩ := env_ty_of_update hlook hupd rfl (fun _ _ _ => rfl) hg' hnb'
    obtain ⟨hv₀, hlk, hwt⟩ := hS.env_wt id w hg hnb; exact ⟨hv₀, hlk, heq ▸ hwt⟩
  | @activateReserved S₀ Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ τ_b v ρ' hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty =>
    have hS' := (ReorgEnv.activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href hsize hty (m := m)).preserves_semWF hS.toSemWF
    obtain ⟨_, hlook₃, _⟩ := reorg_activateReserved_loanShr hS.wf.wf_Ω.allUniqueAbs hS.wf.uniqueLoanShr hS.wf.loanShrClean
      hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hupd₁ hupd₂
    have hty_bm : EqUpToRegions v.ty τ_b := eqUpToRegions_of_containsBorrowShrResWithTy hS.wf.wf_Ω
      (State.containsBorrowShrResWithTy_of_lookup hbor (by simp [Val.containsBorrowShrResWithTy]))
      (State.findSharedLoanVal?_of_lookup_loanShr (hS.wf.uniqueLoanShr ℓ) hloan (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs))
    refine ⟨hS', fun id w' hg' hnb' => ?_⟩
    rw [EnvState.ρ_stepTo, activateReserved_lookup?_eq hS.wf hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ href]
    obtain ⟨w₃, hg₃, hnb₃, heq₂⟩ := env_ty_of_update hlook₃ hupd₂
      (by simpa [Val.ty, stateValTy, eraseTySharp_eraseRegions] using (eraseTySharp_eq_of_eqUpToRegions hty).symm)
      (fun _ _ _ => rfl) hg' hnb'
    obtain ⟨w₀, hg₀, hnb₀, heq₁⟩ := env_ty_of_update hbor hupd₁
      (by simpa [Val.ty, eraseTySharp] using eraseTySharp_eq_of_eqUpToRegions hty_bm)
      (fun _ _ _ => rfl) hg₃ hnb₃
    obtain ⟨hv₀, hlk, hwt⟩ := hS.env_wt id w₀ hg₀ hnb₀; exact ⟨hv₀, hlk, heq₂ ▸ heq₁ ▸ hwt⟩
  | @expandPair S₀ Ω' h σ σ₀ σ₁ τ₀ τ₁ hv₀ hv₁ hm hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq =>
    refine ⟨(ReorgEnv.expandPair hm hlook hlook_ρ hfresh₀ hfresh₁ hne hupd huniq (m := m)).preserves_semWF hS.toSemWF,
      fun id w' hg' hnb' => ?_⟩
    obtain ⟨w, hg, hnb, heq⟩ := env_ty_of_update hlook hupd rfl (fun _ _ _ => rfl) hg' hnb'
    obtain ⟨hv_id, hlk, hwt⟩ := hS.env_wt id w hg hnb
    exact ⟨hv_id, by simp [EnvState.stepTo, identToHLLC_ne_symVar id, hlk], heq ▸ hwt⟩
  | @endAbstraction S₀ Ω' A pairs shrPairs ρ' hm hA hrel happly huniq =>
    have hS' := (ReorgEnv.endAbstraction hm hA hrel happly huniq (m := m)).preserves_semWF hS.toSemWF
    refine ⟨hS', fun id w' hg' hnb' => ?_⟩
    rcases releaseAbsVals_id_inv hrel hg' with hnd | ⟨hg_rem, hp, hs⟩
    · exact hS'.valHasType_id_of_noDeadLeaves hg' hnb' hnd
    · rw [EnvState.ρ_stepTo, applyReleaseAbsValsEnv_lookup?_ident happly hp hs]
      exact hS.env_wt id w' hg_rem hnb'
  | @endMutBorrow S₀ Ω₁ Ω' h_loan h_borrow ℓ τ v ρ' hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty =>
    have hS' := (ReorgEnv.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ happly hsize hplain_abs huniq hty (m := m)).preserves_semWF hS.toSemWF
    obtain ⟨hlook₁, _, _, _, _, hf₁, hf₂⟩ := reorg_endMutBorrow_loanShr hS.wf.wf_Ω.allUniqueAbs hS.wf.uniqueLoanShr hS.wf.loanShrClean
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ huniq
    have hty_v : eraseTySharp v.ty = eraseTySharp (Val.loanMut ℓ τ).ty := by
      simpa [Val.ty, stateValTy, eraseTySharp_eraseRegions] using eraseTySharp_eq_of_eqUpToRegions hty
    have henv₁ : EnvState.EnvWT { Ω := Ω₁, ρ := S₀.ρ } := fun id w₁ hg₁ hnb₁ => by
      obtain ⟨w₀, hg₀, hnb₀, heq₀⟩ := env_ty_of_update hbor hupd₁ rfl (fun _ _ hb => False.elim (by cases hb)) hg₁ hnb₁
      obtain ⟨hv₀, hlk, hwt⟩ := hS.env_wt id w₀ hg₀ hnb₀; exact ⟨hv₀, hlk, heq₀ ▸ hwt⟩
    refine ⟨hS', fun id w' hg' hnb' => ?_⟩
    cases happly with
    | absSome _ _ _ _ _ =>
      obtain ⟨w₁, hg₁, hnb₁, heq₂⟩ := env_ty_of_update hlook₁ hupd₂ hty_v (fun _ _ _ => rfl) hg' hnb'
      obtain ⟨hv₀, hlk, hwt⟩ := henv₁ id w₁ hg₁ hnb₁
      exact ⟨hv₀, by simp [EnvState.stepTo, identToHLLC_ne_backVar id, hlk], heq₂ ▸ hwt⟩
    | absNone _ _ =>
      obtain ⟨w₁, hg₁, hnb₁, heq₂⟩ := env_ty_of_update hlook₁ hupd₂ hty_v (fun _ _ _ => rfl) hg' hnb'
      obtain ⟨hv₀, hlk, hwt⟩ := henv₁ id w₁ hg₁ hnb₁; exact ⟨hv₀, hlk, heq₂ ▸ hwt⟩
    | envRoot hnotAbs heval =>
      have ⟨e_v, hsome⟩ : ∃ e_v, holeToExprStateHLLC S₀.Ω h_borrow = some e_v := by
        cases h : holeToExprStateHLLC S₀.Ω h_borrow with
        | some e_v => exact ⟨e_v, rfl⟩
        | none =>
          obtain ⟨e_h, he_h⟩ := holeToExprHLLC_ne_none hnotInAbs
          dsimp [holeToExprStateHLLC] at h; dsimp [EnvState.lookup] at hbor; rw [hbor, Option.map_some] at h
          cases v <;> simp [Val.stripLoans, he_h] at h
      obtain ⟨id_root, _, hrootIdent⟩ := root_id_of_not_abs hnotAbs
      obtain ⟨v₂, hv₂⟩ := exists_get_of_update_rootIdent? hrootIdent hupd₂
      obtain ⟨hv, rfl, _, _, hevp_hv⟩ :=
        HoleOrValToExprHLLC.stepEval_of_lookup_borrowMut prog_hllc hS.wf hnotInAbs hbor (.someHole hsome) heval
      have hvc₁ := valCoherent_of_hole_update_bot hS.wf.val_coherent hbor hupd₁
        (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' _ => hf₁ ℓ')
      obtain ⟨hv_upd, hhu, _⟩ := holeUpdateVal?_of_hole_update (S₁ := { Ω := Ω₁, ρ := S₀.ρ }) (ρ₂ := S₀.ρ)
        hvc₁ hrootIdent hlook₁ hupd₂ hv₂
        (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun _ _ => rfl) fun ℓ' _ => hf₂ ℓ')
        (fun _ _ => rfl) (hevp_hv.congr_findSharedLoanVal?_eq fun ℓ' => (hf₂ ℓ').trans (hf₁ ℓ'))
      simp only [EnvState.ρ_stepTo, applyHoleUpdateEnv, Option.bind_some, hhu]
      by_cases he : id = id_root
      · subst he
        exact ⟨hv_upd, by simp, holeUpdateVal?_valHasType henv₁ hlook₁ hupd₂ hty_v hhu
          (hS.valHasType_of_evalHoleOrVal hbor (.inr (.inl ⟨ℓ, rfl⟩)) heval) hg'⟩
      · obtain ⟨w₁, hg₁, hnb₁, heq₂⟩ := env_ty_of_update hlook₁ hupd₂ hty_v (fun _ _ _ => rfl) hg' hnb'
        obtain ⟨hv₀, hlk, hwt⟩ := henv₁ id w₁ hg₁ hnb₁
        exact ⟨hv₀, by simp [show identToHLLC id ≠ identToHLLC id_root from mt identToHLLC_inj.mp he, hlk], heq₂ ▸ hwt⟩

theorem ReorgStarEnv.preserves_typedSemWF {prog_hllc : HLLC.Prog} {m : SymMode} {S S' : EnvState}
    (h : ReorgStarEnv m S S') (hS : S.TypedSemWF prog_hllc) : S'.TypedSemWF prog_hllc := by
  induction h with
  | refl _ => exact hS
  | step hhead _ ih => exact ih (hhead.preserves_typedSemWF hS)

theorem ReorgHLLCM.typedEval_hllc {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {m : SymMode} {S : EnvState} {Ω' : State} {k e : HLLC.Expr} {τ_out : HLLC.Ty}
    (hS : S.TypedSemWF prog_hllc)
    (hreorg : ReorgHLLCM m S.Ω Ω' k e)
    (hk : SynthCont k)
    (hwt : ContWellTyped prog_hllc Ω' k τ_out) :
    ∃ S' : EnvState, S'.Ω = Ω' ∧ S'.TypedSemWF prog_hllc ∧ ReorgEnv m S S' ∧
      TypedEvalEquiv prog_hllc τ_out (k.substMany S'.ρ) (e.substMany S.ρ) :=
  hreorg.liftSim (fun S₀ => S₀.TypedSemWF prog_hllc) (TypedEvalEquiv prog_hllc τ_out)
    (fun h => h.toSemWF) (fun h hr => hr.preserves_typedSemWF h) (fun h₁ h₂ => h₁.trans h₂)
    (fun hInv' hk₁ hwt₁ hs => TypedEvalEquiv.of_refl_and_stepEquiv (hInv'.typedEvalEquiv_refl hprog hprog_fo hk₁ hwt₁) hs)
    (fun {S₀ Ω₁ k₁ _ absId f_sem f_syn} hInv' hk₁ hwt₁ hfn hstep => by
      refine (typedEvalEquiv_of_synthCont (S₁ := { Ω := Ω₁, ρ := S₀.ρ.set (backVar absId) f_syn })
        hprog hprog_fo hInv'.toSemWF rfl hk₁ hwt₁ ?_ ?_ ?_).trans_stepEquiv hstep.symm
      · intro id w hg hnb
        obtain ⟨hv, hlk, hty⟩ := hInv'.env_wt id w hg hnb
        rw [HLLCEnv.lookup?_set] at hlk; simp only [identToHLLC_ne_backVar id absId, ↓reduceIte] at hlk
        exact ⟨hv, by simp [identToHLLC_ne_backVar id absId, hlk], by simp [identToHLLC_ne_backVar id absId, hlk],
          valHasType_weaken_noFn hty (eraseTySharp_hasNoFn w.ty)⟩
      · intro σ τ_s hc
        obtain ⟨hv, hlk, _⟩ := hInv'.sym_wt σ τ_s hc
        rw [HLLCEnv.lookup?_set] at hlk; simp only [symVar_ne_backVar σ absId, ↓reduceIte] at hlk
        exact ⟨hv, by simp [symVar_ne_backVar σ absId, hlk], by simp [symVar_ne_backVar σ absId, hlk]⟩
      · intro B hB
        obtain ⟨f_B, hlk_B, hf_B⟩ := hInv'.abs_wt B hB
        by_cases hBe : B.absId = absId
        · subst hBe; simp only [HLLCEnv.lookup?_set, ↓reduceIte, Option.some.injEq] at hlk_B; subst hlk_B
          exact ⟨f_sem, f_syn, by simp, by simp,
            .of_closureSemWF (loanMutTys_hasNoFn B) (borrowMutTys_hasNoFn B) hf_B hfn.1 hfn.2⟩
        · rw [HLLCEnv.lookup?_set] at hlk_B; simp only [mt backVar_inj.mp hBe, ↓reduceIte] at hlk_B
          obtain ⟨x, b, rfl⟩ := hf_B.1
          exact ⟨_, _, by simp [mt backVar_inj.mp hBe, hlk_B], by simp [mt backVar_inj.mp hBe, hlk_B],
            .of_closureSemWF (loanMutTys_hasNoFn B) (borrowMutTys_hasNoFn B) hf_B ⟨x, b, rfl⟩ (.refl _)⟩)
    rfl hS hk hwt

theorem ReorgHLLC.typedEval_hllc {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {S : EnvState} {Ω' : State} {k e : HLLC.Expr} {τ_out : HLLC.Ty}
    (hS : S.TypedSemWF prog_hllc) (hreorg : ReorgHLLC S.Ω Ω' k e)
    (hk : SynthCont k) (hwt : ContWellTyped prog_hllc Ω' k τ_out) :
    ∃ S' : EnvState, S'.Ω = Ω' ∧ S'.TypedSemWF prog_hllc ∧ ReorgEnv .llbcSharp S S' ∧
      TypedEvalEquiv prog_hllc τ_out (k.substMany S'.ρ) (e.substMany S.ρ) :=
  ReorgHLLCM.typedEval_hllc hprog hprog_fo hS hreorg hk hwt

theorem ReorgHLLCM.typedEval_hllc_of_callFrame_framed {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {sub : IdSubst} {Ω_init Ω_f Ω₀ Ω₁ : State} {m : SymMode} {k e : HLLC.Expr} {τ_out : HLLC.Ty} {S_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    (hreorg : ReorgHLLCM m Ω₀ Ω₁ k e)
    (hdom : ∀ x : Var, Ω₀ (.var x) = Option.none ↔ Ω_init (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₀.applySubst sub))
    (hsem : S_fr.TypedSemWF prog_hllc) (hk : SynthCont k)
    (hwt_fr : ContWellTyped prog_hllc (Ω_f.union (Ω₁.applySubst sub)) (k.applySubst sub) τ_out) :
    ∃ S'_fr : EnvState, S'_fr.Ω = Ω_f.union (Ω₁.applySubst sub) ∧ S'_fr.TypedSemWF prog_hllc ∧
      ReorgEnv m S_fr S'_fr ∧
      TypedEvalEquiv prog_hllc τ_out ((k.applySubst sub).substMany S'_fr.ρ) ((e.applySubst sub).substMany S_fr.ρ) :=
  (hΩ ▸ hreorg.frame_applySubst_of_callFrame_wf hcall hord hdom hinv hΩ hsem.wf).typedEval_hllc
    hprog hprog_fo hsem (hk.applySubst hcall.inj) hwt_fr

theorem ReorgHLLCM.typedEval_hllc_of_callFrame {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {sub : IdSubst} {Ω_init Ω_f Ω₀ Ω₁ : State} {m : SymMode} {k e : HLLC.Expr} {τ_out : HLLC.Ty} {S_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    (hreorg : ReorgHLLCM m Ω₀ Ω₁ k e)
    (hdom : ∀ x : Var, Ω₀ (.var x) = Option.none ↔ Ω_init (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₀)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₀.applySubst sub))
    (hsem : S_fr.TypedSemWF prog_hllc) (hk : SynthCont k) (hwt : ContWellTyped prog_hllc Ω₁ k τ_out) :
    ∃ S'_fr : EnvState, S'_fr.Ω = Ω_f.union (Ω₁.applySubst sub) ∧ S'_fr.TypedSemWF prog_hllc ∧
      ReorgEnv m S_fr S'_fr ∧
      TypedEvalEquiv prog_hllc τ_out ((k.applySubst sub).substMany S'_fr.ρ) ((e.applySubst sub).substMany S_fr.ρ) :=
  ReorgHLLCM.typedEval_hllc_of_callFrame_framed hprog hprog_fo hcall hord hreorg hdom hinv hΩ hsem hk
    (hwt.frame_applySubst hcall.inj Ω_f)

theorem lookup?_bindValSymsEnv_ident (v : Val) (hv : HLLC.Val) (ρ : HLLCEnv) (id : Ident) :
    (bindValSymsEnv v hv ρ).lookup? (identToHLLC id) = ρ.lookup? (identToHLLC id) := by
  induction v generalizing hv ρ with
  | sym σ _ => simp [bindValSymsEnv, identToHLLC_ne_symVar id σ]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv with
    | pair hv₀ hv₁ => exact (ih₁ hv₁ _).trans (ih₀ hv₀ ρ)
    | _ => exact (ih₁ _ _).trans (ih₀ _ ρ)
  | left v _ ih => cases hv with | inl hv' => exact ih hv' ρ | _ => exact ih _ ρ
  | right v _ ih => cases hv with | inr hv' => exact ih hv' ρ | _ => exact ih _ ρ
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv ρ
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

private theorem sharedReborrowVal_ty {Ω : State} {v vk vf : Val} {sp : List (Loan × Loan)}
    (h : SharedReborrowVal Ω v vk vf sp) : vk.ty = v.ty ∧ vf.ty = v.ty := by
  induction h <;> simp_all [Val.ty]

private theorem rewriteBorrowShr_env_ty {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShr ℓ₀ ℓ₁ Ω₀ Ω₁) {id : Ident} {w₁ : Val}
    (hg₁ : Ω₁ id = some w₁) (hnb₁ : w₁.isBot = Bool.false) :
    ∃ w₀, Ω₀ id = some w₀ ∧ w₀.isBot = Bool.false ∧ eraseTySharp w₁.ty = eraseTySharp w₀.ty := by
  induction h generalizing w₁ with
  | refl => exact ⟨w₁, hg₁, hnb₁, rfl⟩
  | step _ hlook hupd _ ih =>
    obtain ⟨wm, hgm, hnbm, heqm⟩ := env_ty_of_update hlook hupd rfl (fun _ _ _ => rfl) hg₁ hnb₁
    obtain ⟨w₀, hg₀, hnb₀, heq₀⟩ := ih hgm hnbm; exact ⟨w₀, hg₀, hnb₀, heqm.trans heq₀⟩

private theorem rewriteBorrowShrRes_env_ty {ℓ₀ ℓ₁ : Loan} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₀ Ω₁) {id : Ident} {w₁ : Val}
    (hg₁ : Ω₁ id = some w₁) (hnb₁ : w₁.isBot = Bool.false) :
    ∃ w₀, Ω₀ id = some w₀ ∧ w₀.isBot = Bool.false ∧ eraseTySharp w₁.ty = eraseTySharp w₀.ty := by
  induction h generalizing w₁ with
  | refl => exact ⟨w₁, hg₁, hnb₁, rfl⟩
  | stepShr _ hlook hupd _ ih | stepRes _ hlook hupd _ ih =>
    obtain ⟨wm, hgm, hnbm, heqm⟩ := env_ty_of_update hlook hupd rfl (fun _ _ _ => rfl) hg₁ hnb₁
    obtain ⟨w₀, hg₀, hnb₀, heq₀⟩ := ih hgm hnbm; exact ⟨w₀, hg₀, hnb₀, heqm.trans heq₀⟩

private theorem rewriteBorrowShrList_env_ty {sp : List (Loan × Loan)} {Ω₀ Ω₁ : State}
    (h : RewriteBorrowShrList sp Ω₀ Ω₁) {id : Ident} {w₁ : Val}
    (hg₁ : Ω₁ id = some w₁) (hnb₁ : w₁.isBot = Bool.false) :
    ∃ w₀, Ω₀ id = some w₀ ∧ w₀.isBot = Bool.false ∧ eraseTySharp w₁.ty = eraseTySharp w₀.ty := by
  induction h generalizing w₁ with
  | nil _ => exact ⟨w₁, hg₁, hnb₁, rfl⟩
  | cons hs _ ih =>
    obtain ⟨wm, hgm, hnbm, heqm⟩ := ih hg₁ hnb₁
    obtain ⟨w₀, hg₀, hnb₀, heq₀⟩ := rewriteBorrowShr_env_ty hs hgm hnbm
    exact ⟨w₀, hg₀, hnb₀, heqm.trans heq₀⟩

private theorem val_substLoan_ty_isBot (ℓ₁ ℓ₀ : Loan) (u : Val) :
    (u.substLoan ℓ₁ ℓ₀).ty = u.ty ∧ (u.substLoan ℓ₁ ℓ₀).isBot = u.isBot := by
  induction u <;> simp_all [Val.substLoan, Val.ty, Val.isBot]

private theorem StateRelHLLC.typedStepEquiv_aux
    {prog_hllc : HLLC.Prog} {Ω₁ Ω₂ : State} {k₂ k₁ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hrel : StateRelHLLC Ω₁ Ω₂ k₂ k₁) {ρ₁ : HLLCEnv}
    (hS₁ : EnvState.TypedSemWF prog_hllc { Ω := Ω₁, ρ := ρ₁ })
    (hk₂ : ContWellTyped prog_hllc Ω₂ k₂ τ_out) :
    ∃ ρ₂ : HLLCEnv,
      EnvState.TypedSemWF prog_hllc { Ω := Ω₂, ρ := ρ₂ } ∧
      StateRelEnv { Ω := Ω₁, ρ := ρ₁ } { Ω := Ω₂, ρ := ρ₂ } ∧
      StepEquiv prog_hllc (k₂.substMany ρ₂) (k₁.substMany ρ₁) := by
  induction hrel generalizing ρ₁ with
  | refl _ _ => exact ⟨ρ₁, hS₁, .refl _, .refl _ _⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
    obtain ⟨ρ_mid, hS_mid, hrel₀₁, heq₀₁⟩ := ih₀₁ hS₁ (fun Γ₁ hw₁ => stateRelHLLC_hasType h₁₂ hk₂ hw₁)
    obtain ⟨ρ₂, hS₂, hrel₁₂, heq₁₂⟩ := ih₁₂ hS_mid hk₂
    exact ⟨ρ₂, hS₂, .trans hrel₀₁ hrel₁₂, heq₁₂.trans heq₀₁⟩
  | @toSymbolic Ω_l Ω_r h v σ τ k_r e_v hlook hplain hfresh hupd he hsize hty huniq =>
    obtain ⟨hno, hnob⟩ := plainVal_no_bot_bor hplain
    obtain ⟨hv, hev⟩ := hS₁.wf.evalVal_some hno
      (fun σ' hs => hS₁.wf.sym_bound σ' (fun hf => hf (EnvState.containsSym_of_lookup hlook hs)))
      (fun ℓ hb => by rw [hnob ℓ] at hb; cases hb)
    have hs := he.stepEval_of_evalVal prog_hllc hS₁.wf hlook (.inl rfl) hev
    have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ } { Ω := Ω_r, ρ := ρ₁.set (symVar σ) hv } :=
      .toSymbolic (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hplain hfresh hupd hev hsize hty huniq
    refine ⟨_, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre,
      (StepEquiv.substMany_letIn_of_stepEval_val hs).symm⟩
    obtain ⟨w, hg, hnb, heq⟩ := env_ty_of_update hlook hupd (by simp [Val.ty, hty])
      (fun _ _ _ => by cases v <;> simp_all [Val.isPlainVal, Val.isBot]) hg' hnb'
    obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w hg hnb
    exact ⟨hv₀, by simp [identToHLLC_ne_symVar id σ, hlk], heq ▸ hwt⟩
  | @moveValue Ω_l Ω_m h v u τ k_r e_v hlook hnoOuter hnotBor hnotAbs hupd hfresh he hsize hnotBot hty =>
    obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h _ (fun ℓ hb => containsBorrowShrRes_of_lookup hlook hb)
    obtain ⟨hv, rfl, hs, _, _⟩ := he.stepEval_of_lookup prog_hllc hS₁.wf hnotAbs hlook (fun _ _ => hnotBot) heval
    have hnotShr : h.insideSharedValue = Bool.false := by
      clear hlook hnotAbs hupd he heval
      induction h with
      | id _ | abs _ _ => rfl
      | step _ δ ih => cases δ <;> simp_all [Hole.insideBorrowedValue, Hole.insideSharedValue, ValStep.isBorrowed, ValStep.isShared]
    obtain ⟨ρ₂, href, hlk_eq⟩ := RefreshHoleRootEnv.exists_relocate hS₁.wf hlook hnotShr (fun _ _ => hnotBot) hupd hfresh
      (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ => rfl) (fun hv_u => .bot τ (some hv_u))
    have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ } { Ω := Ω_m.set (.unnamed u) v, ρ := ρ₂ } :=
      .moveValue (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hnoOuter hnotBor hnotAbs hupd hfresh heval href hsize hnotBot hty
    have hk_eq : k_r.substMany ρ₂ = k_r.substMany (ρ₁.set (anonVar u) hv) := Expr.substMany_congr_lookup fun x _ => hlk_eq x
    refine ⟨ρ₂, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre,
      hk_eq ▸ (StepEquiv.substMany_letIn_of_stepEval_val hs).symm⟩
    rw [hlk_eq (identToHLLC id)]
    by_cases he_id : id = .unnamed u
    · subst he_id; rw [State.set_self] at hg'; cases hg'
      exact ⟨hv, by simp [identToHLLC], hS₁.valHasType_of_evalHoleOrVal hlook (.inl rfl) heval⟩
    · rw [State.set_ne _ _ he_id] at hg'
      obtain ⟨w, hg, hnb, heq⟩ := env_ty_of_update hlook hupd
        (by simpa [Val.ty, stateValTy, eraseTySharp_eraseRegions] using (eraseTySharp_eq_of_eqUpToRegions hty).symm)
        (fun _ _ hb => False.elim (by cases hb)) hg' hnb'
      obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w hg hnb
      exact ⟨hv₀, by simp [show identToHLLC id ≠ anonVar u from fun hc => he_id (identToHLLC_inj.mp hc), hlk], heq ▸ hwt⟩
  | @toAbs Ω_l u v As k_r k_l hlook htoAbs hnodup hfresh =>
    cases hbot : v.isBot with
    | false =>
      obtain ⟨hv_u, hlk_u, hevp_u⟩ := hS₁.wf.val_coherent (.unnamed u) v hlook hbot
      dsimp only [identToHLLC] at hlk_u
      obtain ⟨ρ₂, ρ_run_out, htoEnv, heq_ev, _, hkeep⟩ :=
        htoAbs.stepEquiv_hllc prog_hllc ρ₁ (ρ₁.erase (anonVar u)) hevp_u
          (by rw [Expr.substMany_var, hlk_u]) (fun m _ => beq_false_of_ne (anonVar_ne_tmpVar u m))
      have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ } { Ω := (Ω_l.erase (.unnamed u)).pushAbsList As, ρ := ρ₂ } :=
        .toAbs (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook (.bound hlk_u) htoEnv hnodup hfresh
      have hS₂ := hre.preserves_semWF hS₁.toSemWF
      have hto_id : ∀ {e_s v' As' ρ₀ idx ρ_o}, ToAbsEnv e_s v' As' ρ₀ idx ρ_o →
          ∀ id, ρ_o.lookup? (identToHLLC id) = ρ₀.lookup? (identToHLLC id) := by
        intro _ _ _ _ _ _ ht id; induction ht with
        | empty _ => rfl
        | plain a _ _ | sharedBorrow a _ _ _ | mutLoan a _ _ _ => simp [identToHLLC_ne_backVar id a]
        | sharedLoan a _ _ _ => dsimp [applyToAbsSharedLoanEnv]; simp [identToHLLC_ne_backVar id a]
        | mutBorrow a _ _ _ _ _ _ => dsimp [applyToAbsMutBorrowEnv]; simp [identToHLLC_ne_backVar id a]
        | sumLeft _ ih | sumRight _ ih => exact ih
        | pair _ _ _ ihl ihr => exact ihr.trans ihl
      have hid_eq : ∀ id w, ((Ω_l.erase (.unnamed u)).pushAbsList As) id = some w →
          ρ₂.lookup? (identToHLLC id) = ρ₁.lookup? (identToHLLC id) ∧ Ω_l id = some w := fun id w hg => by
        have hne : id ≠ .unnamed u := fun he => by subst he; rw [State.pushAbsList_apply, State.erase_self] at hg; cases hg
        rw [State.pushAbsList_apply, State.erase_ne _ hne] at hg
        exact ⟨(hto_id htoEnv id).trans
          (by rw [HLLCEnv.lookup?_erase]; simp [show identToHLLC id ≠ anonVar u from fun hc => hne (identToHLLC_inj.mp hc)]), hg⟩
      have hk_eq : k_r.substMany ρ₂ = k_r.substMany ρ_run_out :=
        hk₂.substMany_eq_of_live_eq hS₂.wf.wf_Ω
          (fun id w hg _ => by
            have hne : id ≠ .unnamed u := fun he => by subst he; rw [State.pushAbsList_apply, State.erase_self] at hg; cases hg
            exact (hkeep _ (identToHLLC_ne_tmpVar id) (by rw [HLLCEnv.lookup?_erase]; simp [show identToHLLC id ≠ anonVar u from fun hc => hne (identToHLLC_inj.mp hc)])).symm)
          (fun σ _ => (hkeep _ (symVar_ne_tmpVar σ) (by rw [HLLCEnv.lookup?_erase]; simp [(anonVar_ne_symVar u σ).symm])).symm)
          (fun B _ => (hkeep _ (backVar_ne_tmpVar B.absId) (by rw [HLLCEnv.lookup?_erase]; simp [(anonVar_ne_backVar u B.absId).symm])).symm)
      exact ⟨ρ₂, ⟨hS₂, fun id w hg hnb => by obtain ⟨hr, hg₀⟩ := hid_eq id w hg; rw [hr]; exact hS₁.env_wt id w hg₀ hnb⟩,
        hre, hk_eq ▸ heq_ev.symm⟩
    | true =>
      cases v <;> simp only [Val.isBot, Bool.false_eq_true] at hbot; rename_i τ₀
      cases htoAbs with
      | plain _ _ hp => simp [Val.isPlainVal] at hp
      | empty hp =>
        have ⟨e_s, hs_u⟩ : ∃ e_s, ToAbsSourceExpr Ω_l ρ₁ u (.bot τ₀) e_s :=
          match hlk : ρ₁.lookup? (anonVar u) with | some _ => ⟨_, .bound hlk⟩ | none => ⟨_, .unbound rfl hlk⟩
        have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ } { Ω := (Ω_l.erase (.unnamed u)).pushAbsList [], ρ := ρ₁.erase (anonVar u) } :=
          .toAbs (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hs_u (.empty hp) hnodup hfresh
        have hS₂ := hre.preserves_semWF hS₁.toSemWF
        have hk_eq : k_r.substMany (ρ₁.erase (anonVar u)) = k_r.substMany ρ₁ :=
          hk₂.substMany_eq_of_live_eq hS₂.wf.wf_Ω
            (fun id _ hg _ => by
              have hne : id ≠ .unnamed u := fun he => by subst he; rw [State.pushAbsList_apply, State.erase_self] at hg; cases hg
              rw [HLLCEnv.lookup?_erase]; simp [show identToHLLC id ≠ anonVar u from fun hc => hne (identToHLLC_inj.mp hc)])
            (fun σ _ => by rw [HLLCEnv.lookup?_erase]; simp [(anonVar_ne_symVar u σ).symm])
            (fun B _ => by rw [HLLCEnv.lookup?_erase]; simp [(anonVar_ne_backVar u B.absId).symm])
        refine ⟨_, ⟨hS₂, fun id w hg hnb => ?_⟩, hre, hk_eq ▸ .refl _ _⟩
        have hne : id ≠ .unnamed u := fun he => by subst he; rw [State.pushAbsList_apply, State.erase_self] at hg; cases hg
        rw [State.pushAbsList_apply, State.erase_ne _ hne] at hg
        rw [HLLCEnv.lookup?_erase]; simp only [show identToHLLC id ≠ anonVar u from fun hc => hne (identToHLLC_inj.mp hc), ↓reduceIte]
        exact hS₁.env_wt id w hg hnb
  | @mergeAbs Ω_l A₀ A₁ A k_r k_l hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    cases hmerge with | mk hm =>
    have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ }
        { Ω := ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A, ρ := applyMergeAbsHLLC A₀ A₁ A ρ₁ } :=
      .mergeAbs (S_l := { Ω := Ω_l, ρ := ρ₁ }) hA₀ hA₁ hne (.mk hm) huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
    have hS₂ := hre.preserves_semWF hS₁.toSemWF
    have heq₁ : StepEquiv prog_hllc ((synthesizeMergeAbsCont A₀ A₁ A k_r).substMany ρ₁) (k_r.substMany (ρ₁.set (backVar A.absId) _)) :=
      StepEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_lam, Expr.substMany_erase_tmpVar hS₁.wf.no_tmp]; exact .lam 0 _ _)
    have hk_eq : k_r.substMany (applyMergeAbsHLLC A₀ A₁ A ρ₁) = k_r.substMany (ρ₁.set (backVar A.absId) _) :=
      hk₂.substMany_eq_of_live_eq hS₂.wf.wf_Ω
        (fun id _ _ _ => by dsimp [applyMergeAbsHLLC]; rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]; simp [identToHLLC_ne_backVar id])
        (fun σ _ => by dsimp [applyMergeAbsHLLC]; rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]; simp [symVar_ne_backVar σ])
        (fun B hB => by
          dsimp [applyMergeAbsHLLC]; rcases List.mem_append.mp hB with hB_rem | hBA
          · simp only [State.removeAbs, List.mem_filter] at hB_rem
            rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
            split <;> first | rfl | simp [mt backVar_inj.mp (bne_iff_ne.mp hB_rem.2), mt backVar_inj.mp (bne_iff_ne.mp hB_rem.1.2)]
          · simp only [List.mem_singleton] at hBA; subst hBA; simp)
    refine ⟨_, ⟨hS₂, fun id w hg hnb => ?_⟩, hre, hk_eq ▸ heq₁.symm⟩
    dsimp [applyMergeAbsHLLC]; rw [HLLCEnv.lookup?_set, HLLCEnv.lookup?_erase, HLLCEnv.lookup?_erase]
    simp only [identToHLLC_ne_backVar id, ↓reduceIte]; exact hS₁.env_wt id w hg hnb
  | @clearAbs Ω_l A k_r hA hempty huniq =>
    have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ } { Ω := Ω_l.removeAbs A.absId, ρ := ρ₁.erase (backVar A.absId) } :=
      .clearAbs (S_l := { Ω := Ω_l, ρ := ρ₁ }) hA hempty huniq
    have hS₂ := hre.preserves_semWF hS₁.toSemWF
    have hk_eq : k_r.substMany (ρ₁.erase (backVar A.absId)) = k_r.substMany ρ₁ :=
      hk₂.substMany_eq_of_live_eq hS₂.wf.wf_Ω
        (fun id _ _ _ => by rw [HLLCEnv.lookup?_erase]; simp [identToHLLC_ne_backVar id])
        (fun σ _ => by rw [HLLCEnv.lookup?_erase]; simp [symVar_ne_backVar σ])
        (fun B hB => by simp only [State.removeAbs, List.mem_filter] at hB; rw [HLLCEnv.lookup?_erase]; simp [mt backVar_inj.mp (bne_iff_ne.mp hB.2)])
    refine ⟨_, ⟨hS₂, fun id w hg hnb => ?_⟩, hre, hk_eq ▸ .refl _ _⟩
    rw [HLLCEnv.lookup?_erase]; simp only [identToHLLC_ne_backVar id, ↓reduceIte]; exact hS₁.env_wt id w hg hnb
  | @freshMutLoan Ω_l Ω_m h v ℓ τ u k_r e_v hlook hfreshLoan hupd hfreshAnon he hsize hnotInShr hnotInAbs hty =>
    by_cases hrb : ∃ id_r, h = .id id_r ∧ v.isBot = Bool.true
    · obtain ⟨id_r, rfl, hbot⟩ := hrb; cases v <;> simp only [Val.isBot, Bool.false_eq_true] at hbot; rename_i τ₀
      simp only [State.update, Option.some.injEq] at hupd; subst hupd
      have hnone_h : holeToExprStateHLLC Ω_l (.id id_r) = Option.none := by dsimp [holeToExprStateHLLC]; rw [hlook]; rfl
      have he_eq : e_v = .val (defaultHLLCVal τ₀) := by
        cases he with | someHole hs => rw [hnone_h] at hs; cases hs | noneHole _ ht => cases ht; rfl
      subst he_eq
      have hne_ru : id_r ≠ .unnamed u := fun hc => by subst hc; rw [State.set_self] at hfreshAnon; cases hfreshAnon
      let ρ_mid := (ρ₁.set (anonVar u) (defaultHLLCVal τ₀)).set (identToHLLC id_r) (defaultHLLCVal τ)
      have hw_r : ((Ω_l.set id_r (.loanMut ℓ τ)).set (.unnamed u) (.borrowMut ℓ (.bot τ₀))) id_r = some (.loanMut ℓ τ) := by
        rw [State.set_ne _ _ hne_ru, State.set_self]
      have hlk_r : ρ_mid.lookup? (identToHLLC id_r) = some (defaultHLLCVal τ) := by simp [ρ_mid]
      have href : RefreshHoleRootEnv ((Ω_l.set id_r (.loanMut ℓ τ)).set (.unnamed u) (.borrowMut ℓ (.bot τ₀)))
          (.id id_r) (initFreshMutLoanRootEnv (.id id_r) (.bot τ₀) τ (ρ₁.setOpt (anonVar u) (some (defaultHLLCVal τ₀))))
          (ρ_mid.set (identToHLLC id_r) (defaultHLLCVal τ)) :=
        .someRoot rfl (.active hw_r rfl (by change EvalValWithPrev _ ρ_mid _ (ρ_mid.lookup? _) _; rw [hlk_r]; exact .loanMut ℓ τ _))
      have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ }
          { Ω := (Ω_l.set id_r (.loanMut ℓ τ)).set (.unnamed u) (.borrowMut ℓ (.bot τ₀)), ρ := ρ_mid.set (identToHLLC id_r) (defaultHLLCVal τ) } :=
        .freshMutLoan (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hfreshLoan rfl hfreshAnon (.noneHole hnone_h (.bot τ₀)) href hsize hnotInShr hnotInAbs hty
      have hk_eq : k_r.substMany (ρ_mid.set (identToHLLC id_r) (defaultHLLCVal τ)) = k_r.substMany ρ_mid :=
        Expr.substMany_congr_lookup fun x _ => by rw [HLLCEnv.lookup?_set]; split; (rename_i heq; subst heq; exact hlk_r.symm); rfl
      refine ⟨_, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre,
        hk_eq ▸ ((StepEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _)).trans
          (StepEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _))).symm⟩
      by_cases he_u : id = .unnamed u
      · subst he_u; rw [State.set_self] at hg'; cases hg'
        have hne_ur : identToHLLC (.unnamed u) ≠ identToHLLC id_r := mt identToHLLC_inj.mp hne_ru.symm
        have hne_ur' : anonVar u ≠ identToHLLC id_r := hne_ur
        exact ⟨defaultHLLCVal τ₀,
          by change (ρ_mid.set (identToHLLC id_r) (defaultHLLCVal τ)).lookup? (anonVar u) = _; simp [ρ_mid, hne_ur'],
          defaultHLLCVal_hasType [] τ₀⟩
      · rw [State.set_ne _ _ he_u] at hg'
        by_cases he_r : id = id_r
        · subst he_r; rw [State.set_self] at hg'; cases hg'; exact ⟨defaultHLLCVal τ, by simp [ρ_mid], defaultHLLCVal_hasType [] τ⟩
        · rw [State.set_ne _ _ he_r] at hg'; obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w' hg' hnb'
          exact ⟨hv₀, by simp [ρ_mid, mt identToHLLC_inj.mp he_r, show identToHLLC id ≠ anonVar u from fun hc => he_u (identToHLLC_inj.mp hc), hlk], hwt⟩
    · have hnotRootBot : ∀ id_r, h = .id id_r → v.isBot = Bool.false := fun id_r he_id => by
        cases hb : v.isBot; rfl; exact False.elim (hrb ⟨id_r, he_id, hb⟩)
      obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h _ (fun ℓ' hb => containsBorrowShrRes_of_lookup hlook hb)
      obtain ⟨hv, rfl, hs, _, _⟩ := he.stepEval_of_lookup prog_hllc hS₁.wf hnotInAbs hlook hnotRootBot heval
      obtain ⟨ρ₂, href, hlk_eq⟩ := RefreshHoleRootEnv.exists_relocate (S := { Ω := Ω_l, ρ := ρ₁ }) (v_new := .borrowMut ℓ v) (hv := hv)
        hS₁.wf hlook hnotInShr hnotRootBot hupd hfreshAnon (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ => rfl) (fun hv_u => .loanMut ℓ τ (some hv_u))
      have hinit_eq : initFreshMutLoanRootEnv h v τ (ρ₁.setOpt (anonVar u) (some hv)) = ρ₁.set (anonVar u) hv := by
        cases h with | id id_r => simp [initFreshMutLoanRootEnv, hnotRootBot id_r rfl, HLLCEnv.setOpt] | step _ _ => rfl | abs _ _ => rfl
      have hre : StateRelEnv { Ω := Ω_l, ρ := ρ₁ } { Ω := Ω_m.set (.unnamed u) (.borrowMut ℓ v), ρ := ρ₂ } :=
        .freshMutLoan (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hfreshLoan hupd hfreshAnon heval (hinit_eq.symm ▸ href) hsize hnotInShr hnotInAbs hty
      have hk_eq : k_r.substMany ρ₂ = k_r.substMany (ρ₁.set (anonVar u) hv) := Expr.substMany_congr_lookup fun x _ => hlk_eq x
      refine ⟨ρ₂, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, ?_⟩
      · rw [hlk_eq (identToHLLC id)]
        by_cases he_id : id = .unnamed u
        · subst he_id; rw [State.set_self] at hg'; cases hg'
          exact ⟨hv, by simp [identToHLLC], hS₁.valHasType_of_evalHoleOrVal (v := v) hlook (.inl rfl) heval⟩
        · rw [State.set_ne _ _ he_id] at hg'
          obtain ⟨w, hg, hnb, heq⟩ := env_ty_of_update hlook hupd
            (by simpa [Val.ty, stateValTy, eraseTySharp_eraseRegions] using (eraseTySharp_eq_of_eqUpToRegions hty).symm)
            (fun x hx _ => hnotRootBot x hx) hg' hnb'
          obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w hg hnb
          exact ⟨hv₀, by simp [show identToHLLC id ≠ anonVar u from fun hc => he_id (identToHLLC_inj.mp hc), hlk], heq ▸ hwt⟩
      · cases h with
        | id id_r => simp only [hnotRootBot id_r rfl, Bool.false_eq_true, ↓reduceIte]; exact hk_eq ▸ (StepEquiv.substMany_letIn_of_stepEval_val hs).symm
        | step _ _ | abs _ _ => exact hk_eq ▸ (StepEquiv.substMany_letIn_of_stepEval_val hs).symm
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    have hre := StateRelEnv.freshSharedLoan (S_l := { Ω := _, ρ := ρ₁ }) hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
    refine ⟨ρ₁, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, .refl _ _⟩
    obtain ⟨w, hg, hnb, heq⟩ := env_ty_of_update hlook hupd rfl (fun _ _ _ => Val.isBot_false_of_canTakeImmBor hcan) hg' hnb'
    obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w hg hnb; exact ⟨hv₀, hlk, heq ▸ hwt⟩
  | @reborrowMutBorrow Ω_l Ω_m h ℓ₀ ℓ₁ v τ u k_r e_v hlook hfreshLoan hupd hfreshAnon he hsize huniq hty =>
    obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h _ (fun ℓ' hb => containsBorrowShrRes_of_lookup hlook (by simpa [Val.containsBorrowShrRes] using hb))
    obtain ⟨hv, rfl, hs⟩ := he.stepEval_of_lookup_borrowMut_any prog_hllc hS₁.wf hlook heval
    have hre := StateRelEnv.reborrowMutBorrow (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty
    refine ⟨_, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, (StepEquiv.substMany_letIn_of_stepEval_val hs).symm⟩
    by_cases he_id : id = .unnamed u
    · subst he_id; rw [State.set_self] at hg'; cases hg'
      have hty_eq : eraseTySharp v.ty = eraseTySharp (Val.borrowMut ℓ₀ (.loanMut ℓ₁ τ)).ty := by
        simpa [Val.ty, eraseTySharp, stateValTy, eraseTySharp_eraseRegions] using eraseTySharp_eq_of_eqUpToRegions hty
      exact ⟨hv, by simp [identToHLLC], hty_eq ▸ hS₁.valHasType_of_evalHoleOrVal (v := v) hlook (.inr (.inl ⟨ℓ₀, rfl⟩)) heval⟩
    · rw [State.set_ne _ _ he_id] at hg'
      obtain ⟨w, hg, hnb, heq⟩ := env_ty_of_update hlook hupd (by simp [Val.ty]) (fun _ _ _ => rfl) hg' hnb'
      obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w hg hnb
      exact ⟨hv₀, by simp [show identToHLLC id ≠ anonVar u from fun hc => he_id (identToHLLC_inj.mp hc), hlk], heq ▸ hwt⟩
  | @freshSharedBorrow Ω_l h ℓ v u τ k_r e_v hlook hfreshAnon he hty =>
    have hf := State.findSharedLoanVal?_of_lookup_loanShr (hS₁.wf.uniqueLoanShr ℓ) hlook (hS₁.wf.wf_Ω.allUniqueAbs.uniqueAbsIn h)
    obtain ⟨hv, hev_v⟩ := hS₁.wf.evalVal_of_findSharedLoanVal? hf
    obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h _ (fun ℓ' hb => containsBorrowShrRes_of_findSharedLoanVal? hf hb)
    cases EvalHoleOrVal.of_evalVal_some hev_v heval
    have hs := he.stepEval_of_evalVal prog_hllc hS₁.wf hlook (.inr ⟨ℓ, rfl⟩) hev_v
    have hre := StateRelEnv.freshSharedBorrow (S_l := { Ω := Ω_l, ρ := ρ₁ }) hlook hfreshAnon heval hty
    refine ⟨_, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, (StepEquiv.substMany_letIn_of_stepEval_val hs).symm⟩
    by_cases he_id : id = .unnamed u
    · subst he_id; rw [State.set_self] at hg'; cases hg'
      have hty_eq : eraseTySharp v.ty = eraseTySharp (Val.borrowShr ℓ τ).ty := by
        simpa [Val.ty, eraseTySharp, stateValTy, eraseTySharp_eraseRegions] using eraseTySharp_eq_of_eqUpToRegions hty
      exact ⟨hv, by simp [identToHLLC], hty_eq ▸ hS₁.valHasType_of_evalHoleOrVal hlook (.inr (.inr ⟨ℓ, rfl⟩)) heval⟩
    · rw [State.set_ne _ _ he_id] at hg'; obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w' hg' hnb'
      exact ⟨hv₀, by simp [show identToHLLC id ≠ anonVar u from fun hc => he_id (identToHLLC_inj.mp hc), hlk], hwt⟩
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    have hre := StateRelEnv.absEndSharedLoan (S_l := { Ω := _, ρ := ρ₁ }) hinAbs hlook hnoBor hupd hfreshLoan huniq
    refine ⟨ρ₁, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, .refl _ _⟩
    obtain ⟨w, hg, hnb, heq⟩ := env_ty_of_update hlook hupd rfl (fun _ _ _ => rfl) hg' hnb'
    obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w hg hnb; exact ⟨hv₀, hlk, heq ▸ hwt⟩
  | absEndDupSharedBorrow hA hvals hloan huniq =>
    have hre := StateRelEnv.absEndDupSharedBorrow (S_l := { Ω := _, ρ := ρ₁ }) hA hvals hloan huniq
    exact ⟨ρ₁, ⟨hre.preserves_semWF hS₁.toSemWF, hS₁.env_wt⟩, hre, .refl _ _⟩
  | absClearValue hA hplain hvals huniq =>
    have hre := StateRelEnv.absClearValue (S_l := { Ω := _, ρ := ρ₁ }) hA hplain hvals huniq
    exact ⟨ρ₁, ⟨hre.preserves_semWF hS₁.toSemWF, hS₁.env_wt⟩, hre, .refl _ _⟩
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    have hre := StateRelEnv.absDeconstructPair (S_l := { Ω := _, ρ := ρ₁ }) hA hvals hplain₀ hplain₁ huniq
    exact ⟨ρ₁, ⟨hre.preserves_semWF hS₁.toSemWF, hS₁.env_wt⟩, hre, .refl _ _⟩
  | absDeconstructSum hA hw hvals hplain huniq =>
    have hre := StateRelEnv.absDeconstructSum (S_l := { Ω := _, ρ := ρ₁ }) hA hw hvals hplain huniq
    exact ⟨ρ₁, ⟨hre.preserves_semWF hS₁.toSemWF, hS₁.env_wt⟩, hre, .refl _ _⟩
  | substLoan hfresh hvalid =>
    have hre := StateRelEnv.substLoan (S_l := { Ω := _, ρ := ρ₁ }) hfresh hvalid
    refine ⟨ρ₁, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, .refl _ _⟩
    simp only [State.substLoan_apply, Option.map_eq_some_iff] at hg'
    obtain ⟨w, hg, rfl⟩ := hg'; obtain ⟨hty_w, hbot_w⟩ := val_substLoan_ty_isBot _ _ w
    obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w hg (hbot_w ▸ hnb'); exact ⟨hv₀, hlk, hty_w.symm ▸ hwt⟩
  | botCongr hlook hupd hty huniq =>
    have hre := StateRelEnv.botCongr (S_l := { Ω := _, ρ := ρ₁ }) hlook hupd hty huniq
    refine ⟨ρ₁, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, .refl _ _⟩
    obtain ⟨w, hg, hnb, heq⟩ := env_ty_of_update hlook hupd (eraseTySharp_eq_of_eqUpToRegions hty).symm
      (fun _ _ hb => False.elim (by cases hb)) hg' hnb'
    obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w hg hnb; exact ⟨hv₀, hlk, heq ▸ hwt⟩
  | borrowCongr hv hlook hupd hty huniq =>
    have hre := StateRelEnv.borrowCongr (S_l := { Ω := _, ρ := ρ₁ }) hv hlook hupd hty huniq
    refine ⟨ρ₁, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, .refl _ _⟩
    obtain ⟨w, hg, hnb, heq⟩ := env_ty_of_update hlook hupd
      (by rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [Val.ty, eraseTySharp] using (eraseTySharp_eq_of_eqUpToRegions hty).symm)
      (fun _ _ _ => by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl) hg' hnb'
    obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w hg hnb; exact ⟨hv₀, hlk, heq ▸ hwt⟩
  | @reborrowSharedLoan Ω_l Ω_m₁ Ω_m₂ Ω_m₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r e_v
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew he hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS₁.wf.uniqueLoanShr ℓ₀) hlook huniq
    obtain ⟨hv_v, hev_v⟩ := hS₁.wf.evalVal_of_findSharedLoanVal? hf₀
    obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h_loan _ (fun ℓ' hb => containsBorrowShrRes_of_findSharedLoanVal? hf₀ hb)
    cases EvalHoleOrVal.of_evalVal_some hev_v heval
    have hs := he.stepEval_of_evalVal prog_hllc hS₁.wf hlook (.inr ⟨ℓ₀, rfl⟩) hev_v
    have hre := StateRelEnv.reborrowSharedLoan (S_l := { Ω := Ω_l, ρ := ρ₁ }) (regions := regions)
      hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    have heq₁ := StepEquiv.substMany_bindValSyms (v := v_fresh)
      (k := .letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r) hs (hpart.valLiveAgree_fresh hev_v)
      (fun σ hσ => he.hasVar_freshSym hlook (sharedReborrowVal_fresh_sym_t hpart (Val.containsSym_iff_mem_allSyms.mpr hσ))
        (fun σ' hs' hfs => hfs (EnvState.containsSym_of_findSharedLoanVal? hf₀ hs')))
    have heq₂ : StepEquiv prog_hllc
        ((HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r).substMany (bindValSymsEnv v_fresh hv_v ρ₁))
        (k_r.substMany ((bindValSymsEnv v_fresh hv_v ρ₁).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
      StepEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _)
    refine ⟨_, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, (heq₁.trans heq₂).symm⟩
    obtain ⟨w₂, hg₂, hnb₂, heq_sp⟩ := rewriteBorrowShrList_env_ty hrewSplits hg' hnb'
    obtain ⟨w₁, hg₁, hnb₁, heq_rw⟩ := rewriteBorrowShrRes_env_ty hrew hg₂ hnb₂
    obtain ⟨w₀, hg₀, hnb₀, heq_up⟩ := env_ty_of_update hlook hupd (by simp [Val.ty, (sharedReborrowVal_ty hpart).2]) (fun _ _ _ => rfl) hg₁ hnb₁
    obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w₀ hg₀ hnb₀
    exact ⟨hv₀, by dsimp [bindValSymsOptEnv]; simp [identToHLLC_ne_backVar id absId, lookup?_bindValSymsEnv_ident, hlk], heq_sp ▸ heq_rw ▸ heq_up ▸ hwt⟩
  | @reborrowSharedBorrow Ω_l Ω_m₁ Ω_m₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions k_r e_v
      hloan hpart hfreshLoan hfreshAbs hupd hrew he hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    have hf₀ := State.findSharedLoanVal?_of_lookup_loanShr (hS₁.wf.uniqueLoanShr ℓ₀) hloan huniq
    obtain ⟨hv_v, hev_v⟩ := hS₁.wf.evalVal_of_findSharedLoanVal? hf₀
    obtain ⟨hv?, heval⟩ := hS₁.wf.exists_evalHoleOrVal h_loan _ (fun ℓ' hb => containsBorrowShrRes_of_findSharedLoanVal? hf₀ hb)
    cases EvalHoleOrVal.of_evalVal_some hev_v heval
    have hs := he.stepEval_of_evalVal prog_hllc hS₁.wf hloan (.inr ⟨ℓ₀, rfl⟩) hev_v
    have hre := StateRelEnv.reborrowSharedBorrow (S_l := { Ω := Ω_l, ρ := ρ₁ }) (regions := regions)
      hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
    have heq₁ := StepEquiv.substMany_bindValSyms (v := v_fresh)
      (k := .letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r) hs (hpart.valLiveAgree_fresh hev_v)
      (fun σ hσ => he.hasVar_freshSym hloan (sharedReborrowVal_fresh_sym_t hpart (Val.containsSym_iff_mem_allSyms.mpr hσ))
        (fun σ' hs' hfs => hfs (EnvState.containsSym_of_findSharedLoanVal? hf₀ hs')))
    have heq₂ : StepEquiv prog_hllc
        ((HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r).substMany (bindValSymsEnv v_fresh hv_v ρ₁))
        (k_r.substMany ((bindValSymsEnv v_fresh hv_v ρ₁).set (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit))))) :=
      StepEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_val]; exact .val 0 _)
    refine ⟨_, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, (heq₁.trans heq₂).symm⟩
    obtain ⟨w₂, hg₂, hnb₂, heq_sp⟩ := rewriteBorrowShrList_env_ty hrewSplits hg' hnb'
    obtain ⟨w₁, hg₁, hnb₁, heq_rw⟩ := rewriteBorrowShr_env_ty hrew hg₂ hnb₂
    obtain ⟨w₀, hg₀, hnb₀, heq_up⟩ := env_ty_of_update hloan hupd (by simp [Val.ty, (sharedReborrowVal_ty hpart).1]) (fun _ _ _ => rfl) hg₁ hnb₁
    obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w₀ hg₀ hnb₀
    exact ⟨hv₀, by dsimp [bindValSymsOptEnv]; simp [identToHLLC_ne_backVar id absId, lookup?_bindValSymsEnv_ident, hlk], heq_sp ▸ heq_rw ▸ heq_up ▸ hwt⟩
  | @anonValue Ω_l u v k_r e_v hfreshAnon hclear he =>
    obtain ⟨hnosym, hnob⟩ := isAnonClearable_no_sym_bor hclear
    obtain ⟨hv, hevd⟩ := hS₁.wf.evalValDefault_some (v := v)
      (fun σ hs => by rw [hnosym σ] at hs; cases hs) (fun ℓ hb => by rw [hnob ℓ] at hb; cases hb)
    obtain ⟨hs, _⟩ := he.stepEval_of_evalValDefault prog_hllc hevd rfl
    have hre := StateRelEnv.anonValue (S_l := { Ω := Ω_l, ρ := ρ₁ }) hfreshAnon hclear hevd
    refine ⟨_, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, (StepEquiv.substMany_letIn_of_stepEval_val hs).symm⟩
    by_cases he_id : id = .unnamed u
    · subst he_id; rw [State.set_self] at hg'; cases hg'
      have hnob_ty : ∀ (z : Val) ℓ' τ_b, z.isAnonClearable = Bool.true → z.containsBorrowShrResWithTy ℓ' τ_b = Bool.false := by
        intro z; induction z <;> simp_all [Val.isAnonClearable, Val.containsBorrowShrResWithTy]
      exact ⟨hv, by simp [identToHLLC], hS₁.valHasType_of_evalValDefault hevd rfl
        (fun σ _ hs => False.elim (by have := Val.containsSym_of_containsSymWithTy hs; rw [hnosym σ] at this; cases this))
        (fun ℓ' τ_b hb _ _ => False.elim (by rw [hnob_ty v ℓ' τ_b hclear] at hb; cases hb))⟩
    · rw [State.set_ne _ _ he_id] at hg'; obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w' hg' hnb'
      exact ⟨hv₀, by simp [show identToHLLC id ≠ anonVar u from fun hc => he_id (identToHLLC_inj.mp hc), hlk], hwt⟩
  | @absPerm Ω_l A vals' k_r hA hperm huniq =>
    have hre := StateRelEnv.absPerm (S_l := { Ω := Ω_l, ρ := ρ₁ }) hA hperm huniq
    have heq : StepEquiv prog_hllc ((synthesizeAbsPermCont A vals' k_r).substMany ρ₁) (k_r.substMany (applyAbsPermHLLC A vals' ρ₁)) :=
      StepEquiv.substMany_letIn_of_stepEval_val (by rw [Expr.substMany_lam, Expr.substMany_erase_tmpVar hS₁.wf.no_tmp]; exact .lam 0 _ _)
    refine ⟨_, ⟨hre.preserves_semWF hS₁.toSemWF, fun id w' hg' hnb' => ?_⟩, hre, heq.symm⟩
    obtain ⟨hv₀, hlk, hwt⟩ := hS₁.env_wt id w' hg' hnb'
    exact ⟨hv₀, by dsimp [applyAbsPermHLLC]; simp [identToHLLC_ne_backVar id A.absId, hlk], hwt⟩

theorem StateRelHLLC.typedStepEquiv
    {prog_hllc : HLLC.Prog} {S₁ : EnvState} {Ω₂ : State} {k₂ k₁ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hS₁ : S₁.TypedSemWF prog_hllc)
    (hrel : StateRelHLLC S₁.Ω Ω₂ k₂ k₁)
    (hk₂ : ContWellTyped prog_hllc Ω₂ k₂ τ_out) :
    ∃ S₂ : EnvState, S₂.Ω = Ω₂ ∧ S₂.TypedSemWF prog_hllc ∧ StateRelEnv S₁ S₂ ∧
      StepEquiv prog_hllc (k₂.substMany S₂.ρ) (k₁.substMany S₁.ρ) := by
  rcases S₁ with ⟨Ω₁, ρ₁⟩
  obtain ⟨ρ₂, hS₂, hre, heq⟩ := hrel.typedStepEquiv_aux hS₁ hk₂
  exact ⟨{ Ω := Ω₂, ρ := ρ₂ }, rfl, hS₂, hre, heq⟩

theorem StateRelHLLC.typedEval_hllc {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {S₁ : EnvState} {Ω₂ : State} {k₂ k₁ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hS₁ : S₁.TypedSemWF prog_hllc)
    (hrel : StateRelHLLC S₁.Ω Ω₂ k₂ k₁)
    (hk₂ : SynthCont k₂)
    (hwt₂ : ContWellTyped prog_hllc Ω₂ k₂ τ_out) :
    ∃ S₂ : EnvState, S₂.Ω = Ω₂ ∧ S₂.TypedSemWF prog_hllc ∧ StateRelEnv S₁ S₂ ∧
      TypedEvalEquiv prog_hllc τ_out (k₂.substMany S₂.ρ) (k₁.substMany S₁.ρ) := by
  obtain ⟨S₂, hΩ₂, hS₂, hre, hstep⟩ := hrel.typedStepEquiv hS₁ hwt₂
  exact ⟨S₂, hΩ₂, hS₂, hre,
    TypedEvalEquiv.of_refl_and_stepEquiv (hS₂.typedEvalEquiv_refl hprog hprog_fo hk₂ (hΩ₂.symm ▸ hwt₂)) hstep⟩

theorem StateRelHLLC.typedEval_hllc_of_callFrame_framed {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {sub : IdSubst} {Ω_init Ω_f Ω₁ Ω₂ : State} {k₂ k₁ : HLLC.Expr} {τ_out : HLLC.Ty} {S_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    (hrel : StateRelHLLC Ω₁ Ω₂ k₂ k₁)
    (hdom : ∀ x : Var, Ω₁ (.var x) = Option.none ↔ Ω_init (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₁)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₁.applySubst sub))
    (hsem : S_fr.TypedSemWF prog_hllc) (hk₂ : SynthCont k₂)
    (hwt₂_fr : ContWellTyped prog_hllc (Ω_f.union (Ω₂.applySubst sub)) (k₂.applySubst sub) τ_out) :
    ∃ S'_fr : EnvState, S'_fr.Ω = Ω_f.union (Ω₂.applySubst sub) ∧ S'_fr.TypedSemWF prog_hllc ∧
      StateRelEnv S_fr S'_fr ∧
      TypedEvalEquiv prog_hllc τ_out ((k₂.applySubst sub).substMany S'_fr.ρ) ((k₁.applySubst sub).substMany S_fr.ρ) :=
  (hΩ ▸ hrel.frame_applySubst_of_callFrame hcall hord hdom hinv
    (hΩ ▸ hsem.wf.wf_Ω.allUniqueAbs) (hΩ ▸ hsem.wf.uniqueLoanShr)).typedEval_hllc
    hprog hprog_fo hsem (hk₂.applySubst hcall.inj) hwt₂_fr

theorem StateRelHLLC.typedEval_hllc_of_callFrame {prog_hllc : HLLC.Prog}
    (hprog : HLLC.ProgWellTyped prog_hllc)
    (hprog_fo : ∀ fd ∈ prog_hllc,
      (∀ p ∈ fd.params, hllcTyHasNoFn p.2 = Bool.true) ∧ hllcTyFirstOrder fd.retTy = Bool.true)
    {sub : IdSubst} {Ω_init Ω_f Ω₁ Ω₂ : State} {k₂ k₁ : HLLC.Expr} {τ_out : HLLC.Ty} {S_fr : EnvState}
    (hcall : CallFrameSubst sub Ω_init Ω_f) (hord : sub.OrderPreserving)
    (hrel : StateRelHLLC Ω₁ Ω₂ k₂ k₁)
    (hdom : ∀ x : Var, Ω₁ (.var x) = Option.none ↔ Ω_init (.var x) = Option.none)
    (hinv : ∀ ℓ, ¬ Ω_f.FreshLoan (sub.loan ℓ) → ExtBorrowInv ℓ Ω₁)
    (hΩ : S_fr.Ω = Ω_f.union (Ω₁.applySubst sub))
    (hsem : S_fr.TypedSemWF prog_hllc) (hk₂ : SynthCont k₂) (hwt₂ : ContWellTyped prog_hllc Ω₂ k₂ τ_out) :
    ∃ S'_fr : EnvState, S'_fr.Ω = Ω_f.union (Ω₂.applySubst sub) ∧ S'_fr.TypedSemWF prog_hllc ∧
      StateRelEnv S_fr S'_fr ∧
      TypedEvalEquiv prog_hllc τ_out ((k₂.applySubst sub).substMany S'_fr.ρ) ((k₁.applySubst sub).substMany S_fr.ρ) :=
  StateRelHLLC.typedEval_hllc_of_callFrame_framed hprog hprog_fo hcall hord hrel hdom hinv hΩ hsem hk₂
    (hwt₂.frame_applySubst hcall.inj Ω_f)

end LeanDev.LLBCSharp
