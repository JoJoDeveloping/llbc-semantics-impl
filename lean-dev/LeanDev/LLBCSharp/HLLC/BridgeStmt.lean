import LeanDev.LLBCSharp.HLLC.BridgeRefinement
import LeanDev.LLBCSharp.SubstAndFrame.Frame
import LeanDev.LLBCSharp.SubstAndFrame.SubstPreservation

/-!
# Framed HLLC Statement & Place/Operand/Rvalue Evaluation Bridges

This module proves:
1. `HasType.renameVars` and `ContWellTyped.frame_applySubst` (transporting continuation typing
   from `Ω` to `Ω_f.union (Ω.applySubst sub)`).
2. Framed `HLLC.StepEval` evaluation of `translatePlace`, `translatePlaceUpdate`,
   `translateOperand`, and `translateRval` on bundled `EnvState.WF` states.
3. Statement-level `EvalEquiv` / `StepEval` bridges for `ifTrue`, `ifFalse`, `ifSymbolic`,
   `matchSymbolic`, and `assign` (`applyAssignHLLC`).
-/

namespace LeanDev.LLBCSharp

/-! ## 1. `HasType.renameVars` and `ContWellTyped.frame_applySubst` -/

private theorem tyEnv_lookup?_map_inj {f : Var → Var} (hf : Function.Injective f)
    (Γ : HLLC.TyEnv) (x : Var) :
    HLLC.TyEnv.lookup? (Γ.map (fun (y, τ) => (f y, τ))) (f x) = HLLC.TyEnv.lookup? Γ x := by
  induction Γ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, τ⟩
    simp only [List.map_cons, HLLC.TyEnv.lookup?]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hfne : f y ≠ f x := fun h => hyx (hf h)
      simp [beq_false_of_ne hyx, beq_false_of_ne hfne, ih]

mutual
  theorem ValHasType.renameVars {prog : HLLC.Prog} {f : Var → Var} (hf : Function.Injective f) :
      ∀ {v : HLLC.Val} {τ : HLLC.Ty},
        HLLC.ValHasType prog v τ → HLLC.ValHasType prog (v.renameVars f) τ
    | _, _, .litBool b => .litBool b
    | _, _, .litInt n => .litInt n
    | _, _, .litUnit => .litUnit
    | _, _, .pair h₀ h₁ => .pair (ValHasType.renameVars hf h₀) (ValHasType.renameVars hf h₁)
    | _, _, .inl h => .inl (ValHasType.renameVars hf h)
    | _, _, .inr h => .inr (ValHasType.renameVars hf h)
    | _, _, .lam hb => .lam (HasType.renameVars hf hb)

  theorem HasType.renameVars {prog : HLLC.Prog} {f : Var → Var} (hf : Function.Injective f) :
      ∀ {Γ : HLLC.TyEnv} {e : HLLC.Expr} {τ : HLLC.Ty},
        HLLC.HasType prog Γ e τ →
        HLLC.HasType prog (Γ.map (fun (y, t) => (f y, t))) (e.renameVars f) τ
    | _, _, _, .val hv => .val (ValHasType.renameVars hf hv)
    | _, _, _, .var hlk => .var ((tyEnv_lookup?_map_inj hf _ _).trans hlk)
    | _, _, _, .unop he hop => .unop (HasType.renameVars hf he) hop
    | _, _, _, .binop h₀ h₁ hop => .binop (HasType.renameVars hf h₀) (HasType.renameVars hf h₁) hop
    | _, _, _, .pair h₀ h₁ => .pair (HasType.renameVars hf h₀) (HasType.renameVars hf h₁)
    | _, _, _, .fst he => .fst (HasType.renameVars hf he)
    | _, _, _, .snd he => .snd (HasType.renameVars hf he)
    | _, _, _, .inl he => .inl (HasType.renameVars hf he)
    | _, _, _, .inr he => .inr (HasType.renameVars hf he)
    | _, _, _, .matchSum he h₀ h₁ =>
      .matchSum (HasType.renameVars hf he) (HasType.renameVars hf h₀) (HasType.renameVars hf h₁)
    | _, _, _, .ite hc ht he =>
      .ite (HasType.renameVars hf hc) (HasType.renameVars hf ht) (HasType.renameVars hf he)
    | _, _, _, .letIn h₁ h₂ => .letIn (HasType.renameVars hf h₁) (HasType.renameVars hf h₂)
    | _, _, _, .lam hb => .lam (HasType.renameVars hf hb)
    | _, _, _, .app hf_e ha => .app (HasType.renameVars hf hf_e) (HasType.renameVars hf ha)
    | _, _, _, .call hfind hargs => .call hfind (ArgsHaveType.renameVars hf hargs)
    | _, _, _, .loop hi hb => .loop (HasType.renameVars hf hi) (HasType.renameVars hf hb)
    | _, _, _, .panic => .panic

  theorem ArgsHaveType.renameVars {prog : HLLC.Prog} {f : Var → Var} (hf : Function.Injective f) :
      ∀ {Γ : HLLC.TyEnv} {es : List HLLC.Expr} {τs : List HLLC.Ty},
        HLLC.ArgsHaveType prog Γ es τs →
        HLLC.ArgsHaveType prog (Γ.map (fun (y, t) => (f y, t))) (HLLC.Expr.renameVarsList f es) τs
    | _, _, _, .nil => .nil
    | _, _, _, .cons he hes => .cons (HasType.renameVars hf he) (ArgsHaveType.renameVars hf hes)
end

private noncomputable def preimageVar? (f : Var → Var) (y : Var) : Option Var :=
  open Classical in
  if h : ∃ x, f x = y then some (Classical.choose h) else none

private noncomputable def pullbackTyEnv (f : Var → Var) (Γ' : HLLC.TyEnv) : HLLC.TyEnv :=
  Γ'.filterMap (fun (y, τ) => (preimageVar? f y).map (·, τ))

private theorem pullbackTyEnv_cons (f : Var → Var) (y : Var) (τ : HLLC.Ty) (tl : HLLC.TyEnv) :
    pullbackTyEnv f ((y, τ) :: tl) =
      match preimageVar? f y with
      | some x => (x, τ) :: pullbackTyEnv f tl
      | none => pullbackTyEnv f tl := by
  simp only [pullbackTyEnv, List.filterMap_cons]
  cases preimageVar? f y <;> rfl

private theorem lookup?_pullbackTyEnv {f : Var → Var} (hf : Function.Injective f)
    (Γ' : HLLC.TyEnv) (x : Var) :
    HLLC.TyEnv.lookup? (pullbackTyEnv f Γ') x = HLLC.TyEnv.lookup? Γ' (f x) := by
  induction Γ' with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨y, τ⟩
    rw [pullbackTyEnv_cons]
    by_cases hfx : y = f x
    · subst hfx
      have hex : ∃ z, f z = f x := ⟨x, rfl⟩
      have hchoose : Classical.choose hex = x := hf (Classical.choose_spec hex)
      simp [preimageVar?, hex, hchoose, HLLC.TyEnv.lookup?]
    · by_cases hex : ∃ z, f z = y
      · have hne : Classical.choose hex ≠ x :=
          fun h => hfx ((Classical.choose_spec hex).symm.trans (congrArg f h))
        simp [preimageVar?, hex, HLLC.TyEnv.lookup?, beq_false_of_ne hne, beq_false_of_ne hfx, ih]
      · simp [preimageVar?, hex, HLLC.TyEnv.lookup?, beq_false_of_ne hfx, ih]

private theorem lookup?_map_pullbackTyEnv_none {f : Var → Var} (tl : HLLC.TyEnv) {y : Var}
    (hex : ¬∃ x, f x = y) :
    HLLC.TyEnv.lookup? ((pullbackTyEnv f tl).map (fun (x, τ) => (f x, τ))) y = none := by
  induction (pullbackTyEnv f tl) with
  | nil => rfl
  | cons p ps ihp =>
    rcases p with ⟨x, t⟩
    have heq : f x ≠ y := fun h => hex ⟨x, h⟩
    simp [List.map_cons, HLLC.TyEnv.lookup?, beq_false_of_ne heq, ihp]

private theorem tyEnv_sub_map_pullbackTyEnv (f : Var → Var) (Γ' : HLLC.TyEnv) :
    TyEnv.Sub ((pullbackTyEnv f Γ').map (fun (x, τ) => (f x, τ))) Γ' := by
  intro z τ hlk
  induction Γ' with
  | nil => simp [pullbackTyEnv] at hlk
  | cons hd tl ih =>
    rcases hd with ⟨y, τ₀⟩
    rw [pullbackTyEnv_cons] at hlk
    by_cases hex : ∃ x, f x = y
    · have hspec : f (Classical.choose hex) = y := Classical.choose_spec hex
      simp only [preimageVar?, hex, ↓reduceDIte, List.map_cons, HLLC.TyEnv.lookup?, hspec] at hlk
      simp only [HLLC.TyEnv.lookup?]
      by_cases hyz : y = z
      · subst hyz; simpa using hlk
      · simp only [beq_false_of_ne hyz] at hlk ⊢
        exact ih hlk
    · simp only [preimageVar?, hex, ↓reduceDIte] at hlk
      have hyz : y ≠ z := by
        rintro rfl
        rw [lookup?_map_pullbackTyEnv_none tl hex] at hlk
        cases hlk
      simp only [HLLC.TyEnv.lookup?, beq_false_of_ne hyz]
      exact ih hlk

private theorem Val.ty_applySubst_eq (sub : IdSubst) (v : Val) :
    (v.applySubst sub).ty = v.ty := by
  induction v <;> simp [Val.applySubst, Val.ty, *]

private theorem Val.activeLoansMutTyped_snd_applySubst (sub : IdSubst) (v : Val) :
    ((v.applySubst sub).activeLoansMutTyped).map Prod.snd = v.activeLoansMutTyped.map Prod.snd := by
  simp [List.map_map, Function.comp_def]

private theorem Val.activeBorrowsMutTyped_snd_applySubst (sub : IdSubst) (v : Val) :
    ((v.applySubst sub).activeBorrowsMutTyped).map Prod.snd = v.activeBorrowsMutTyped.map Prod.snd := by
  simp [List.map_map, Function.comp_def]

private theorem RegionAbs.backFnTy_applySubst (sub : IdSubst) (A : RegionAbs) :
    (A.applySubst sub).backFnTy = A.backFnTy := by
  simp only [RegionAbs.backFnTy, RegionAbs.loanMutTys, RegionAbs.loansMutTyped,
    RegionAbs.borrowMutTys, RegionAbs.borrowsMutTyped, RegionAbs.applySubst_vals]
  have hl : ∀ vs : List Val,
      ((vs.map (Val.applySubst sub)).flatMap Val.activeLoansMutTyped).map Prod.snd =
        (vs.flatMap Val.activeLoansMutTyped).map Prod.snd := by
    intro vs; induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append]
      rw [Val.activeLoansMutTyped_snd_applySubst, ih]
  have hb : ∀ vs : List Val,
      ((vs.map (Val.applySubst sub)).flatMap Val.activeBorrowsMutTyped).map Prod.snd =
        (vs.flatMap Val.activeBorrowsMutTyped).map Prod.snd := by
    intro vs; induction vs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append]
      rw [Val.activeBorrowsMutTyped_snd_applySubst, ih]
  rw [hl, hb]

private theorem Val.containsSymWithTy_applySubst (sub : IdSubst) {v : Val} {σ : SymId} {τ : Ty}
    (h : v.containsSymWithTy σ τ = Bool.true) :
    (v.applySubst sub).containsSymWithTy (sub.sym σ) τ = Bool.true := by
  induction v with
  | sym σ' τ' =>
    simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [Val.applySubst, Val.containsSymWithTy]
  | pair a b iha ihb =>
    simp only [Val.containsSymWithTy, Bool.or_eq_true] at h
    simp only [Val.applySubst, Val.containsSymWithTy, Bool.or_eq_true]
    exact h.imp iha ihb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | _ => simp [Val.containsSymWithTy] at h

private theorem Val.containsLoanShrWithVal_applySubst (sub : IdSubst) {v w : Val} {ℓ : Loan}
    (h : v.containsLoanShrWithVal ℓ w = Bool.true) :
    (v.applySubst sub).containsLoanShrWithVal (sub.loan ℓ) (w.applySubst sub) = Bool.true := by
  induction v with
  | loanShr ℓ' u ih =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Val.applySubst, Val.containsLoanShrWithVal, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases h with ⟨rfl, rfl⟩ | hu
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (ih hu)
  | pair a b iha ihb =>
    simp only [Val.containsLoanShrWithVal, Bool.or_eq_true] at h
    simp only [Val.applySubst, Val.containsLoanShrWithVal, Bool.or_eq_true]
    exact h.imp iha ihb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih h
  | _ => simp [Val.containsLoanShrWithVal] at h

private theorem Val.containsBorrowShrResWithTy_applySubst (sub : IdSubst) {v : Val} {ℓ : Loan} {τ : Ty}
    (h : v.containsBorrowShrResWithTy ℓ τ = Bool.true) :
    (v.applySubst sub).containsBorrowShrResWithTy (sub.loan ℓ) τ = Bool.true := by
  induction v with
  | borrowShr ℓ' τ' | borrowRes ℓ' τ' =>
    simp only [Val.containsBorrowShrResWithTy, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [Val.applySubst, Val.containsBorrowShrResWithTy]
  | pair a b iha ihb =>
    simp only [Val.containsBorrowShrResWithTy, Bool.or_eq_true] at h
    simp only [Val.applySubst, Val.containsBorrowShrResWithTy, Bool.or_eq_true]
    exact h.imp iha ihb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | _ => simp [Val.containsBorrowShrResWithTy] at h

theorem EnvWellTyped.pullback_frame_applySubst {sub : IdSubst} (hinj : sub.Injective)
    {Ω_f Ω : State} {Γ' : HLLC.TyEnv}
    (hw' : EnvWellTyped (Ω_f.union (Ω.applySubst sub)) Γ') :
    EnvWellTyped Ω (pullbackTyEnv sub.applyHLLCVar Γ') := by
  obtain ⟨L', rank', hw⟩ := hw'
  refine ⟨fun ℓ => L' (sub.loan ℓ), fun ℓ => rank' (sub.loan ℓ), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro id v hget hnb
    have hget_sub : (Ω.applySubst sub) (sub.applyIdent id) = some (v.applySubst sub) := by
      simpa [hget] using Ω.applySubst_apply hinj id
    have hget_u := State.union_apply_of_right_some (Ω₁ := Ω_f) hget_sub
    have hnb_sub : (v.applySubst sub).isBot = Bool.false := by simpa using hnb
    rw [lookup?_pullbackTyEnv hinj.applyHLLCVar, IdSubst.applyHLLCVar_identToHLLC,
        hw.env_wt _ _ hget_u hnb_sub, valHLLCTy_eq_eraseTySharp_ty, valHLLCTy_eq_eraseTySharp_ty,
        Val.ty_applySubst_eq]
  · intro σ τ hsym
    rw [lookup?_pullbackTyEnv hinj.applyHLLCVar, IdSubst.applyHLLCVar_symVar]
    apply hw.sym_wt
    rcases hsym with ⟨id, v, hget, hv⟩ | ⟨A, hA, v, hvA, hv⟩
    · have hget_sub : (Ω.applySubst sub) (sub.applyIdent id) = some (v.applySubst sub) := by
        simpa [hget] using Ω.applySubst_apply hinj id
      exact Or.inl ⟨_, _, State.union_apply_of_right_some hget_sub, Val.containsSymWithTy_applySubst sub hv⟩
    · exact Or.inr ⟨A.applySubst sub, List.mem_append_right _ (List.mem_map_of_mem hA),
        v.applySubst sub, List.mem_map_of_mem hvA, Val.containsSymWithTy_applySubst sub hv⟩
  · intro A hA
    rw [lookup?_pullbackTyEnv hinj.applyHLLCVar, IdSubst.applyHLLCVar_backVar]
    have hmem : A.applySubst sub ∈ (Ω_f.union (Ω.applySubst sub)).abs :=
      List.mem_append_right _ (List.mem_map_of_mem hA)
    simpa [RegionAbs.backFnTy_applySubst] using hw.abs_wt (A.applySubst sub) hmem
  · intro ℓ w hls
    have hls_u : (Ω_f.union (Ω.applySubst sub)).containsLoanShrWithVal (sub.loan ℓ) (w.applySubst sub) := by
      rcases hls with ⟨id, v, hget, hv⟩ | ⟨A, hA, v, hvA, hv⟩
      · have hget_sub : (Ω.applySubst sub) (sub.applyIdent id) = some (v.applySubst sub) := by
          simpa [hget] using Ω.applySubst_apply hinj id
        exact Or.inl ⟨_, _, State.union_apply_of_right_some hget_sub, Val.containsLoanShrWithVal_applySubst sub hv⟩
      · exact Or.inr ⟨A.applySubst sub, List.mem_append_right _ (List.mem_map_of_mem hA),
          v.applySubst sub, List.mem_map_of_mem hvA, Val.containsLoanShrWithVal_applySubst sub hv⟩
    rw [hw.shr_wt _ _ hls_u, valHLLCTy_eq_eraseTySharp_ty, valHLLCTy_eq_eraseTySharp_ty, Val.ty_applySubst_eq]
  · intro ℓ τ hbor
    apply hw.bor_wt
    rcases hbor with ⟨id, v, hget, hv⟩ | ⟨A, hA, v, hvA, hv⟩
    · have hget_sub : (Ω.applySubst sub) (sub.applyIdent id) = some (v.applySubst sub) := by
        simpa [hget] using Ω.applySubst_apply hinj id
      exact Or.inl ⟨_, _, State.union_apply_of_right_some hget_sub, Val.containsBorrowShrResWithTy_applySubst sub hv⟩
    · exact Or.inr ⟨A.applySubst sub, List.mem_append_right _ (List.mem_map_of_mem hA),
        v.applySubst sub, List.mem_map_of_mem hvA, Val.containsBorrowShrResWithTy_applySubst sub hv⟩

theorem ContWellTyped.frame_applySubst {prog_hllc : HLLC.Prog} {sub : IdSubst}
    (hinj : sub.Injective) (Ω_f : State) {Ω : State} {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hwt : ContWellTyped prog_hllc Ω k τ_out) :
    ContWellTyped prog_hllc (Ω_f.union (Ω.applySubst sub)) (k.applySubst sub) τ_out := by
  intro Γ' hw'
  have h0 := hwt (pullbackTyEnv sub.applyHLLCVar Γ') (EnvWellTyped.pullback_frame_applySubst hinj hw')
  exact HasType.weaken (HasType.renameVars hinj.applyHLLCVar h0)
    (tyEnv_sub_map_pullbackTyEnv sub.applyHLLCVar Γ')

/-! ## 2. Framed Place, Place-Update, Operand, and Rvalue Big-Step Evaluation -/

theorem ResolvePlace.to_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace Ω k p h) : ResolvePlace Ω .imm p h := by
  refine @ResolvePlace.rec Ω
    (fun _ p h _ => ResolvePlace Ω .imm p h)
    (fun _ p h _ => ResolvePlaceIn Ω .imm p h)
    (fun hdom => .base hdom)
    (fun _ hl ih => .projPairFst ih hl)
    (fun _ hl hsz ih => .projPairSnd ih hl hsz)
    (fun _ hl ih => .projSumLeft ih hl)
    (fun _ hl ih => .projSumRight ih hl)
    (fun _ _ hl ih => .derefMutBorrow (Or.inl rfl) ih hl)
    (fun _ hl hln ih => .derefSharedBorrow ih hl hln)
    (fun _ ih => .sub ih)
    (fun _ hl ih => .sharedLoan ih hl)
    k p h hres

private theorem ResolvePlaceIn.exists_resolvePlace_stripLoans {Ω : State} {p : Place} :
    ∀ {h : Hole} {v : Val}, ResolvePlaceIn Ω .imm p h → Ω.lookup h = some v →
      ∃ h₀ v₀, ResolvePlace Ω .imm p h₀ ∧ Ω.lookup h₀ = some v₀ ∧ v₀.stripLoans = v.stripLoans
  | _, v, .sub hr, hlook => ⟨_, v, hr, hlook, rfl⟩
  | _, v, .sharedLoan hp hl₀, hlook => by
    simp only [State.lookup, hl₀, Option.some.injEq] at hlook; subst hlook
    obtain ⟨h₀, v₀, hr₀, hl₀', hst⟩ := hp.exists_resolvePlace_stripLoans hl₀
    exact ⟨h₀, v₀, hr₀, hl₀', hst⟩

theorem ResolvePlace.stripLoans_det {Ω : State} (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr) :
    ∀ {p : Place} {h₁ h₂ : Hole} {v₁ v₂ : Val},
      ResolvePlace Ω .imm p h₁ → Ω.lookup h₁ = some v₁ →
      ResolvePlace Ω .imm p h₂ → Ω.lookup h₂ = some v₂ →
      v₁.stripLoans = v₂.stripLoans
  | .var _ _, _, _, _, _, .base _, hl₁, .base _, hl₂ => by
    rw [hl₁] at hl₂; cases hl₂; rfl
  | .proj p₀ .fst, _, _, _, _, .projPairFst hp₁ hl₁', hl₁, .projPairFst hp₂ hl₂', hl₂ => by
    simp only [State.lookup, hl₁', hl₂', Option.some.injEq] at hl₁ hl₂; subst hl₁ hl₂
    obtain ⟨_, _, hr₁, hlk₁, hst₁⟩ := hp₁.exists_resolvePlace_stripLoans hl₁'
    obtain ⟨_, _, hr₂, hlk₂, hst₂⟩ := hp₂.exists_resolvePlace_stripLoans hl₂'
    have heq := (hst₁.symm.trans (ResolvePlace.stripLoans_det hall huniq hr₁ hlk₁ hr₂ hlk₂)).trans hst₂
    injection heq with hEq _; rw [hEq]
  | .proj p₀ .snd, _, _, _, _, .projPairSnd hp₁ hl₁' _, hl₁, .projPairSnd hp₂ hl₂' _, hl₂ => by
    simp only [State.lookup, hl₁', hl₂', Option.some.injEq] at hl₁ hl₂; subst hl₁ hl₂
    obtain ⟨_, _, hr₁, hlk₁, hst₁⟩ := hp₁.exists_resolvePlace_stripLoans hl₁'
    obtain ⟨_, _, hr₂, hlk₂, hst₂⟩ := hp₂.exists_resolvePlace_stripLoans hl₂'
    have heq := (hst₁.symm.trans (ResolvePlace.stripLoans_det hall huniq hr₁ hlk₁ hr₂ hlk₂)).trans hst₂
    injection heq with _ hEq; rw [hEq]
  | .proj p₀ .left, _, _, _, _, .projSumLeft hp₁ hl₁', hl₁, .projSumLeft hp₂ hl₂', hl₂ => by
    simp only [State.lookup, hl₁', hl₂', Option.some.injEq] at hl₁ hl₂; subst hl₁ hl₂
    obtain ⟨_, _, hr₁, hlk₁, hst₁⟩ := hp₁.exists_resolvePlace_stripLoans hl₁'
    obtain ⟨_, _, hr₂, hlk₂, hst₂⟩ := hp₂.exists_resolvePlace_stripLoans hl₂'
    have heq := (hst₁.symm.trans (ResolvePlace.stripLoans_det hall huniq hr₁ hlk₁ hr₂ hlk₂)).trans hst₂
    injection heq with hEq _; rw [hEq]
  | .proj p₀ .right, _, _, _, _, .projSumRight hp₁ hl₁', hl₁, .projSumRight hp₂ hl₂', hl₂ => by
    simp only [State.lookup, hl₁', hl₂', Option.some.injEq] at hl₁ hl₂; subst hl₁ hl₂
    obtain ⟨_, _, hr₁, hlk₁, hst₁⟩ := hp₁.exists_resolvePlace_stripLoans hl₁'
    obtain ⟨_, _, hr₂, hlk₂, hst₂⟩ := hp₂.exists_resolvePlace_stripLoans hl₂'
    have heq := (hst₁.symm.trans (ResolvePlace.stripLoans_det hall huniq hr₁ hlk₁ hr₂ hlk₂)).trans hst₂
    injection heq with hEq _; rw [hEq]
  | .deref p₀, h₁, h₂, v₁, v₂, hres₁, hl₁, hres₂, hl₂ => by
    match hres₁, hres₂ with
    | .derefMutBorrow _ hp₁ hl₁', .derefMutBorrow _ hp₂ hl₂' =>
      simp only [State.lookup, hl₁', hl₂', Option.some.injEq] at hl₁ hl₂; subst hl₁ hl₂
      obtain ⟨_, _, hr₁, hlk₁, hst₁⟩ := hp₁.exists_resolvePlace_stripLoans hl₁'
      obtain ⟨_, _, hr₂, hlk₂, hst₂⟩ := hp₂.exists_resolvePlace_stripLoans hl₂'
      have heq := (hst₁.symm.trans (ResolvePlace.stripLoans_det hall huniq hr₁ hlk₁ hr₂ hlk₂)).trans hst₂
      injection heq with _ hEq; rw [hEq]
    | .derefMutBorrow _ hp₁ hl₁', .derefSharedBorrow hp₂ hl₂' _ =>
      obtain ⟨_, _, hr₁, hlk₁, hst₁⟩ := hp₁.exists_resolvePlace_stripLoans hl₁'
      obtain ⟨_, _, hr₂, hlk₂, hst₂⟩ := hp₂.exists_resolvePlace_stripLoans hl₂'
      have heq := (hst₁.symm.trans (ResolvePlace.stripLoans_det hall huniq hr₁ hlk₁ hr₂ hlk₂)).trans hst₂
      cases heq
    | .derefSharedBorrow hp₁ hl₁' _, .derefMutBorrow _ hp₂ hl₂' =>
      obtain ⟨_, _, hr₁, hlk₁, hst₁⟩ := hp₁.exists_resolvePlace_stripLoans hl₁'
      obtain ⟨_, _, hr₂, hlk₂, hst₂⟩ := hp₂.exists_resolvePlace_stripLoans hl₂'
      have heq := (hst₁.symm.trans (ResolvePlace.stripLoans_det hall huniq hr₁ hlk₁ hr₂ hlk₂)).trans hst₂
      cases heq
    | .derefSharedBorrow hp₁ hl₁' (ℓ := ℓ₁) hln₁, .derefSharedBorrow hp₂ hl₂' hln₂ =>
      rw [hln₁] at hl₁; rw [hln₂] at hl₂; cases hl₁; cases hl₂
      obtain ⟨_, _, hr₁, hlk₁, hst₁⟩ := hp₁.exists_resolvePlace_stripLoans hl₁'
      obtain ⟨_, _, hr₂, hlk₂, hst₂⟩ := hp₂.exists_resolvePlace_stripLoans hl₂'
      have heq := (hst₁.symm.trans (ResolvePlace.stripLoans_det hall huniq hr₁ hlk₁ hr₂ hlk₂)).trans hst₂
      injection heq with hℓ _
      subst hℓ
      have hf₁ := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ₁) hln₁ (hall.uniqueAbsIn h₁)
      have hf₂ := State.findSharedLoanVal?_of_lookup_loanShr (huniq ℓ₁) hln₂ (hall.uniqueAbsIn h₂)
      rw [hf₁] at hf₂; injection hf₂ with hw; rw [hw]

/-- Unified hole-value HLLC evaluation invariant covering both environment holes (`h.insideAbs = false`,
    allowing dead `.bot` leaves via `evalHolePrev?`) and abstraction holes (`h.insideAbs = true`). -/
def HoleValEvaluates (S : EnvState) (h : Hole) (v : Val) (hv : HLLC.Val) : Prop :=
  (h.insideAbs = Bool.false → evalHolePrev? S.ρ h = some hv ∧ EvalValWithPrev S.Ω S.ρ v (some hv) (some hv)) ∧
  (h.insideAbs = Bool.true → EvalVal S.Ω S.ρ v (some hv))

private theorem HoleValEvaluates.step_pair {S : EnvState} {h : Hole} {v₀ v₁ : Val} {hv : HLLC.Val}
    (hhv : HoleValEvaluates S h (.pair v₀ v₁) hv) :
    ∃ hv₀ hv₁, hv = .pair hv₀ hv₁ ∧
      HoleValEvaluates S (.step h .fst) v₀ hv₀ ∧
      HoleValEvaluates S (.step h .snd) v₁ hv₁ := by
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨hep, hevp⟩ := hhv.1 hin
    generalize hout : (some hv : Option HLLC.Val) = out at hevp
    cases hevp with
    | @pair _ _ _ a? b? h₀ h₁ =>
      cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      refine ⟨_, _, rfl, ?_, ?_⟩
      · exact ⟨fun _ => ⟨by simp [evalHolePrev?, hep, fstHLLCOpt], h₀⟩, fun hc => by simp [Hole.insideAbs, hin] at hc⟩
      · exact ⟨fun _ => ⟨by simp [evalHolePrev?, hep, sndHLLCOpt], h₁⟩, fun hc => by simp [Hole.insideAbs, hin] at hc⟩
  | true =>
    have hev := hhv.2 hin
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @pair _ _ a? b? h₀ h₁ =>
      cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      refine ⟨_, _, rfl, ?_, ?_⟩
      · exact ⟨fun hc => by simp [Hole.insideAbs, hin] at hc, fun _ => h₀⟩
      · exact ⟨fun hc => by simp [Hole.insideAbs, hin] at hc, fun _ => h₁⟩

private theorem HoleValEvaluates.step_left {S : EnvState} {h : Hole} {v : Val} {τ₁ : Ty} {hv : HLLC.Val}
    (hhv : HoleValEvaluates S h (.left v τ₁) hv) :
    ∃ hv₀, hv = .inl hv₀ ∧ HoleValEvaluates S (.step h .left) v hv₀ := by
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨hep, hevp⟩ := hhv.1 hin
    generalize hout : (some hv : Option HLLC.Val) = out at hevp
    cases hevp with
    | @left _ _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact ⟨_, rfl, fun _ => ⟨by simp [evalHolePrev?, hep, inlPrevHLLCOpt], h₀⟩,
        fun hc => by simp [Hole.insideAbs, hin] at hc⟩
  | true =>
    have hev := hhv.2 hin
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @left _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact ⟨_, rfl, fun hc => by simp [Hole.insideAbs, hin] at hc, fun _ => h₀⟩

private theorem HoleValEvaluates.step_right {S : EnvState} {h : Hole} {v : Val} {τ₀ : Ty} {hv : HLLC.Val}
    (hhv : HoleValEvaluates S h (.right v τ₀) hv) :
    ∃ hv₀, hv = .inr hv₀ ∧ HoleValEvaluates S (.step h .right) v hv₀ := by
  cases hin : h.insideAbs with
  | false =>
    obtain ⟨hep, hevp⟩ := hhv.1 hin
    generalize hout : (some hv : Option HLLC.Val) = out at hevp
    cases hevp with
    | @right _ _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact ⟨_, rfl, fun _ => ⟨by simp [evalHolePrev?, hep, inrPrevHLLCOpt], h₀⟩,
        fun hc => by simp [Hole.insideAbs, hin] at hc⟩
  | true =>
    have hev := hhv.2 hin
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with
    | @right _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      exact ⟨_, rfl, fun hc => by simp [Hole.insideAbs, hin] at hc, fun _ => h₀⟩

private theorem HoleValEvaluates.step_borrowMut {S : EnvState} {h : Hole} {ℓ : Loan} {v : Val} {hv : HLLC.Val}
    (hhv : HoleValEvaluates S h (.borrowMut ℓ v) hv) :
    HoleValEvaluates S (.step h .borrowMut) v hv := by
  refine ⟨fun hin => ?_, fun hin => ?_⟩
  · obtain ⟨hep, hevp⟩ := hhv.1 hin
    cases hevp with | borrowMut _ h₀ => exact ⟨hep, h₀⟩
  · have hev := hhv.2 hin
    cases hev with | borrowMut _ h₀ => exact h₀

private theorem HoleValEvaluates.step_loanShr {S : EnvState} {h : Hole} {ℓ : Loan} {v : Val} {hv : HLLC.Val}
    (hhv : HoleValEvaluates S h (.loanShr ℓ v) hv) :
    HoleValEvaluates S (.step h .loanShr) v hv := by
  refine ⟨fun hin => ?_, fun hin => ?_⟩
  · obtain ⟨hep, hevp⟩ := hhv.1 hin
    cases hevp with | loanShr _ h₀ => exact ⟨hep, h₀⟩
  · have hev := hhv.2 hin
    cases hev with | loanShr _ h₀ => exact h₀

private theorem HoleValEvaluates.deref_sharedBorrow {S : EnvState} (hS : S.WF)
    {h₀ h_loan : Hole} {ℓ : Loan} {τ_b : Ty} {v_loan : Val} {hv : HLLC.Val}
    (hhv₀ : HoleValEvaluates S h₀ (.borrowShr ℓ τ_b) hv)
    (hloan : S.Ω.lookup h_loan = some (.loanShr ℓ v_loan)) :
    HoleValEvaluates S h_loan (.loanShr ℓ v_loan) hv := by
  have ⟨w, hf_w, hev_w⟩ : ∃ w, S.Ω.findSharedLoanVal? ℓ = some w ∧ EvalVal S.Ω S.ρ w (some hv) := by
    cases hin : h₀.insideAbs with
    | false =>
      have hevp := (hhv₀.1 hin).2
      cases hevp with | borrowShr _ _ hf hev => exact ⟨_, hf, hev⟩
    | true =>
      have hev := hhv₀.2 hin
      cases hev with | borrowShr _ hf hev => exact ⟨_, hf, hev⟩
  have hf_l := State.findSharedLoanVal?_of_lookup_loanShr (hS.uniqueLoanShr ℓ) hloan
    (hS.wf_Ω.allUniqueAbs.uniqueAbsIn h_loan)
  rw [hf_l] at hf_w; injection hf_w with hw; subst hw
  have hev_loan : EvalVal S.Ω S.ρ (.loanShr ℓ _) (some hv) := .loanShr ℓ hev_w
  refine ⟨fun hin => ?_, fun _ => hev_loan⟩
  obtain ⟨hv_l, hep_l, hevp_l⟩ := hS.evalHolePrev?_of_lookup hin hloan (fun _ _ => rfl)
  have hEq := hevp_l.det (EvalValWithPrev.of_evalVal_some hev_loan _)
  injection hEq with hEq'; subst hEq'
  exact ⟨hep_l, hevp_l⟩

private theorem HoleValEvaluates.lookup?_symVar_of_stripLoans {S : EnvState} {h : Hole} {v : Val}
    {σ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hhv : HoleValEvaluates S h v hv) (hst : v.stripLoans = .sym σ τ) :
    S.ρ.lookup? (symVar σ) = some hv := by
  have haux_prev : ∀ u prev? out, EvalValWithPrev S.Ω S.ρ u prev? out → out = some hv →
      u.stripLoans = .sym σ τ → S.ρ.lookup? (symVar σ) = some hv := by
    intro u prev? out hev hout hs
    induction hev with
    | sym σ' _ _ =>
      simp only [Val.stripLoans, Val.sym.injEq] at hs; rcases hs with ⟨rfl, _⟩
      exact hout
    | loanShr _ _ ih => exact ih hout hs
    | _ => simp [Val.stripLoans] at hs
  cases hin : h.insideAbs with
  | false => exact haux_prev v (some hv) (some hv) (hhv.1 hin).2 rfl hst
  | true => exact haux_prev v none (some hv) (EvalValWithPrev.of_evalVal_some (hhv.2 hin) none) rfl hst

private theorem ResolvePlaceIn.to_imm {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlaceIn Ω k p h) : ResolvePlaceIn Ω .imm p h := by
  cases hres with
  | sub hr => exact .sub hr.to_imm
  | sharedLoan hp hl => exact .sharedLoan hp hl

private theorem translatePlace_projLeft_cases (Ω_c : State) (p₀ : Place) :
    (∃ w σ τ_s, readPlace? Ω_c .imm (.proj p₀ .left) = some w ∧ w.stripLoans = .sym σ τ_s ∧
      translatePlace Ω_c (.proj p₀ .left) = .var (symVar σ)) ∨
    translatePlace Ω_c (.proj p₀ .left) =
      .matchSum (translatePlace Ω_c p₀) (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic := by
  dsimp only [translatePlace]
  cases hrd : readPlace? Ω_c .imm (.proj p₀ .left) with
  | none => exact Or.inr rfl
  | some w =>
    cases hst : w.stripLoans <;> simp [hst]

private theorem translatePlace_projRight_cases (Ω_c : State) (p₀ : Place) :
    (∃ w σ τ_s, readPlace? Ω_c .imm (.proj p₀ .right) = some w ∧ w.stripLoans = .sym σ τ_s ∧
      translatePlace Ω_c (.proj p₀ .right) = .var (symVar σ)) ∨
    translatePlace Ω_c (.proj p₀ .right) =
      .matchSum (translatePlace Ω_c p₀) (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)) := by
  dsimp only [translatePlace]
  cases hrd : readPlace? Ω_c .imm (.proj p₀ .right) with
  | none => exact Or.inr rfl
  | some w =>
    cases hst : w.stripLoans <;> simp [hst]

theorem translatePlace_stepEval_of_resolvePlace (prog_hllc : HLLC.Prog) {S : EnvState} (hS : S.WF)
    {Ω_c : State} (hread_c : ∀ p' w, ReadPlace Ω_c .imm p' w → ReadPlace S.Ω .imm p' w)
    {k : Cap} {p : Place} {h : Hole} {v : Val}
    (hres : ResolvePlace S.Ω k p h) (hlook : S.Ω.lookup h = some v)
    (hnotRootBot : ∀ id, h = .id id → v.isBot = Bool.false) :
    ∃ hv, HLLC.StepEval prog_hllc 1 ((translatePlace Ω_c p).substMany S.ρ) (.val hv) ∧
      HoleValEvaluates S h v hv := by
  refine (@ResolvePlace.rec S.Ω
    (fun k p h _ => ∀ v, S.Ω.lookup h = some v → (∀ id, h = .id id → v.isBot = Bool.false) →
      ∃ hv, HLLC.StepEval prog_hllc 1 ((translatePlace Ω_c p).substMany S.ρ) (.val hv) ∧
        HoleValEvaluates S h v hv)
    (fun k p h _ => ∀ v, S.Ω.lookup h = some v → (∀ id, h = .id id → v.isBot = Bool.false) →
      ∃ hv, HLLC.StepEval prog_hllc 1 ((translatePlace Ω_c p).substMany S.ρ) (.val hv) ∧
        HoleValEvaluates S h v hv)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres) v hlook hnotRootBot
  · intro _ x τ _ v hl hnb
    obtain ⟨hv, hl_ρ, hev⟩ := hS.val_coherent (.var x) v hl (hnb (.var x) rfl)
    exact ⟨hv, by dsimp [translatePlace]; rw [Expr.substMany_var, show progVar x = identToHLLC (.var x) from rfl, hl_ρ]; exact .val 0 _,
      fun _ => ⟨hl_ρ, hev⟩, fun hc => by cases hc⟩
  · intro _ p₀ h₀ v₀ v₁ _ hl₀ ih v hl _
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨_, hs_p, hhv_p⟩ := ih _ hl₀ (fun _ _ => rfl)
    obtain ⟨hv₀, _, rfl, hhv₀, _⟩ := hhv_p.step_pair
    exact ⟨hv₀, by dsimp [translatePlace]; rw [Expr.substMany_fst]; exact .fstVal hs_p, hhv₀⟩
  · intro _ p₀ h₀ v₀ v₁ _ hl₀ _ ih v hl _
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨_, hs_p, hhv_p⟩ := ih _ hl₀ (fun _ _ => rfl)
    obtain ⟨_, hv₁, rfl, _, hhv₁⟩ := hhv_p.step_pair
    exact ⟨hv₁, by dsimp [translatePlace]; rw [Expr.substMany_snd]; exact .sndVal hs_p, hhv₁⟩
  · intro _ p₀ h₀ v₀ τ₁ hp₀ hl₀ ih v hl _
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨_, hs_p, hhv_p⟩ := ih _ hl₀ (fun _ _ => rfl)
    obtain ⟨hv₀, rfl, hhv₀⟩ := hhv_p.step_left
    refine ⟨hv₀, ?_, hhv₀⟩
    rcases translatePlace_projLeft_cases Ω_c p₀ with ⟨w, σ, τ_s, hrd, hw_st, htr⟩ | htr
    · cases hread_c _ _ (readPlace_of_readPlace? hrd) with
      | mk hres_imm hlk_imm _ =>
        have hst := ResolvePlace.stripLoans_det hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr
          (.projSumLeft hp₀.to_imm hl₀) (by dsimp [State.lookup]; rw [hl₀]) hres_imm hlk_imm
        rw [hw_st] at hst
        rw [htr, Expr.substMany_var, hhv₀.lookup?_symVar_of_stripLoans hst]
        exact .val 0 hv₀
    · have ht0 : (S.ρ.erase (tmpVar 0)).lookup? (tmpVar 0) = none := by simp
      rw [htr, Expr.substMany_matchSum, Expr.substMany_var, ht0, Expr.substMany_panic]
      exact .matchInl hs_p (by simp [HLLC.Expr.subst]; exact .val 0 hv₀)
  · intro _ p₀ h₀ v₀ τ₀ hp₀ hl₀ ih v hl _
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨_, hs_p, hhv_p⟩ := ih _ hl₀ (fun _ _ => rfl)
    obtain ⟨hv₀, rfl, hhv₀⟩ := hhv_p.step_right
    refine ⟨hv₀, ?_, hhv₀⟩
    rcases translatePlace_projRight_cases Ω_c p₀ with ⟨w, σ, τ_s, hrd, hw_st, htr⟩ | htr
    · cases hread_c _ _ (readPlace_of_readPlace? hrd) with
      | mk hres_imm hlk_imm _ =>
        have hst := ResolvePlace.stripLoans_det hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr
          (.projSumRight hp₀.to_imm hl₀) (by dsimp [State.lookup]; rw [hl₀]) hres_imm hlk_imm
        rw [hw_st] at hst
        rw [htr, Expr.substMany_var, hhv₀.lookup?_symVar_of_stripLoans hst]
        exact .val 0 hv₀
    · have ht0 : (S.ρ.erase (tmpVar 0)).lookup? (tmpVar 0) = none := by simp
      rw [htr, Expr.substMany_matchSum, Expr.substMany_var, ht0, Expr.substMany_panic]
      exact .matchInr hs_p (by simp [HLLC.Expr.subst]; exact .val 0 hv₀)
  · intro _ p₀ h₀ ℓ v₀ _ _ hl₀ ih v hl _
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨hv₀, hs_p, hhv_p⟩ := ih _ hl₀ (fun _ _ => rfl)
    exact ⟨hv₀, hs_p, hhv_p.step_borrowMut⟩
  · intro p₀ h₀ h_loan ℓ τ_b v_loan _ hl₀ hln ih v hl _
    rw [hln] at hl; injection hl with hv; subst hv
    obtain ⟨hv₀, hs_p, hhv_p⟩ := ih _ hl₀ (fun _ _ => rfl)
    exact ⟨hv₀, hs_p, hhv_p.deref_sharedBorrow hS hln⟩
  · intro _ _ _ _ ih v hl hnb; exact ih v hl hnb
  · intro _ h₀ ℓ v₀ _ hl₀ ih v hl _
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨hv₀, hs_p, hhv_p⟩ := ih _ hl₀ (fun _ _ => rfl)
    exact ⟨hv₀, hs_p, hhv_p.step_loanShr⟩

/-- Whether `v` is neither `.bot` nor `.loanMut`. -/
def Val.notBotOrLoanMut : Val → Bool
  | .bot _ | .loanMut _ _ => Bool.false
  | _ => Bool.true

theorem Val.isBot_false_of_notBotOrLoanMut {v : Val} (h : v.notBotOrLoanMut = Bool.true) :
    v.isBot = Bool.false := by
  cases v <;> simp_all [Val.notBotOrLoanMut, Val.isBot]

/-- Consistency of `Ω_c`'s `.sym` sum-projection optimization with current state `Ω`. -/
def SymProjConsistent (Ω_c Ω : State) : Prop :=
  ∀ p' w σ τ_s h' u',
    ReadPlace Ω_c .imm p' w → w.stripLoans = .sym σ τ_s →
    ResolvePlace Ω .imm p' h' → Ω.lookup h' = some u' →
    u'.notBotOrLoanMut = Bool.true → u'.stripLoans = .sym σ τ_s

theorem SymProjConsistent.of_read_sub {Ω_c Ω : State} (hall : Ω.AllUniqueAbs) (huniq : Ω.UniqueLoanShr)
    (hread_c : ∀ p' w, ReadPlace Ω_c .imm p' w → ReadPlace Ω .imm p' w) :
    SymProjConsistent Ω_c Ω := by
  intro p' w σ τ_s h' u' hrd hw hres' hlk' _
  cases hread_c p' w hrd with
  | mk hres_c hlk_c _ =>
    exact (ResolvePlace.stripLoans_det hall huniq hres' hlk' hres_c hlk_c).trans hw

private theorem containsSym_of_stripLoans_sym {v : Val} {σ : SymId} {τ : Ty}
    (hst : v.stripLoans = .sym σ τ) : v.containsSym σ = Bool.true := by
  induction v with
  | sym σ' _ =>
    simp only [Val.stripLoans, Val.sym.injEq] at hst; rcases hst with ⟨rfl, _⟩
    simp [Val.containsSym]
  | loanShr _ _ ih => exact ih hst
  | _ => simp [Val.stripLoans] at hst

theorem translatePlace_stepEval_of_symProjConsistent (prog_hllc : HLLC.Prog) {S : EnvState} (hS : S.WF)
    {Ω_c : State} (hsym_c : SymProjConsistent Ω_c S.Ω)
    {ρ_eval : HLLCEnv}
    (hid_eq : ∀ x, ρ_eval.lookup? (progVar x) = S.ρ.lookup? (progVar x))
    (hsym_eq : ∀ σ, ¬ S.Ω.FreshSym σ → ρ_eval.lookup? (symVar σ) = S.ρ.lookup? (symVar σ))
    {k : Cap} {p : Place} {h : Hole} {v : Val}
    (hres : ResolvePlace S.Ω k p h) (hlook : S.Ω.lookup h = some v)
    (hnb : v.notBotOrLoanMut = Bool.true) :
    ∃ hv, HLLC.StepEval prog_hllc 1 ((translatePlace Ω_c p).substMany ρ_eval) (.val hv) ∧
      HoleValEvaluates S h v hv := by
  refine (@ResolvePlace.rec S.Ω
    (fun k p h _ => ∀ v, S.Ω.lookup h = some v → v.notBotOrLoanMut = Bool.true →
      ∃ hv, HLLC.StepEval prog_hllc 1 ((translatePlace Ω_c p).substMany ρ_eval) (.val hv) ∧
        HoleValEvaluates S h v hv)
    (fun k p h _ => ∀ v, S.Ω.lookup h = some v → v.notBotOrLoanMut = Bool.true →
      ∃ hv, HLLC.StepEval prog_hllc 1 ((translatePlace Ω_c p).substMany ρ_eval) (.val hv) ∧
        HoleValEvaluates S h v hv)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres) v hlook hnb
  · intro _ x τ _ v hl hnb_v
    obtain ⟨hv, hl_ρ, hev⟩ := hS.val_coherent (.var x) v hl (Val.isBot_false_of_notBotOrLoanMut hnb_v)
    refine ⟨hv, ?_, fun _ => ⟨hl_ρ, hev⟩, fun hc => by cases hc⟩
    dsimp [translatePlace]
    rw [Expr.substMany_var, hid_eq x, show progVar x = identToHLLC (.var x) from rfl, hl_ρ]
    exact .val 0 _
  · intro _ p₀ h₀ v₀ v₁ _ hl₀ ih v hl _
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨_, hs_p, hhv_p⟩ := ih _ hl₀ rfl
    obtain ⟨hv₀, _, rfl, hhv₀, _⟩ := hhv_p.step_pair
    exact ⟨hv₀, by dsimp [translatePlace]; rw [Expr.substMany_fst]; exact .fstVal hs_p, hhv₀⟩
  · intro _ p₀ h₀ v₀ v₁ _ hl₀ _ ih v hl _
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨_, hs_p, hhv_p⟩ := ih _ hl₀ rfl
    obtain ⟨_, hv₁, rfl, _, hhv₁⟩ := hhv_p.step_pair
    exact ⟨hv₁, by dsimp [translatePlace]; rw [Expr.substMany_snd]; exact .sndVal hs_p, hhv₁⟩
  · intro _ p₀ h₀ v₀ τ₁ hp₀ hl₀ ih v hl hnb_v
    have hlk_step : S.Ω.lookup (.step h₀ .left) = some v₀ := by dsimp [State.lookup]; rw [hl₀]
    rw [hlk_step] at hl; injection hl with hv; subst hv
    obtain ⟨_, hs_p, hhv_p⟩ := ih _ hl₀ rfl
    obtain ⟨hv₀, rfl, hhv₀⟩ := hhv_p.step_left
    refine ⟨hv₀, ?_, hhv₀⟩
    rcases translatePlace_projLeft_cases Ω_c p₀ with ⟨w, σ, τ_s, hrd, hw_st, htr⟩ | htr
    · have hst := hsym_c _ w σ τ_s _ v₀ (readPlace_of_readPlace? hrd) hw_st
        (.projSumLeft hp₀.to_imm hl₀) hlk_step hnb_v
      have hnotFresh : ¬ S.Ω.FreshSym σ :=
        fun hf => hf (EnvState.containsSym_of_lookup hlk_step (containsSym_of_stripLoans_sym hst))
      rw [htr, Expr.substMany_var, hsym_eq σ hnotFresh, hhv₀.lookup?_symVar_of_stripLoans hst]
      exact .val 0 hv₀
    · have ht0 : (ρ_eval.erase (tmpVar 0)).lookup? (tmpVar 0) = none := by simp
      rw [htr, Expr.substMany_matchSum, Expr.substMany_var, ht0, Expr.substMany_panic]
      exact .matchInl hs_p (by simp [HLLC.Expr.subst]; exact .val 0 hv₀)
  · intro _ p₀ h₀ v₀ τ₀ hp₀ hl₀ ih v hl hnb_v
    have hlk_step : S.Ω.lookup (.step h₀ .right) = some v₀ := by dsimp [State.lookup]; rw [hl₀]
    rw [hlk_step] at hl; injection hl with hv; subst hv
    obtain ⟨_, hs_p, hhv_p⟩ := ih _ hl₀ rfl
    obtain ⟨hv₀, rfl, hhv₀⟩ := hhv_p.step_right
    refine ⟨hv₀, ?_, hhv₀⟩
    rcases translatePlace_projRight_cases Ω_c p₀ with ⟨w, σ, τ_s, hrd, hw_st, htr⟩ | htr
    · have hst := hsym_c _ w σ τ_s _ v₀ (readPlace_of_readPlace? hrd) hw_st
        (.projSumRight hp₀.to_imm hl₀) hlk_step hnb_v
      have hnotFresh : ¬ S.Ω.FreshSym σ :=
        fun hf => hf (EnvState.containsSym_of_lookup hlk_step (containsSym_of_stripLoans_sym hst))
      rw [htr, Expr.substMany_var, hsym_eq σ hnotFresh, hhv₀.lookup?_symVar_of_stripLoans hst]
      exact .val 0 hv₀
    · have ht0 : (ρ_eval.erase (tmpVar 0)).lookup? (tmpVar 0) = none := by simp
      rw [htr, Expr.substMany_matchSum, Expr.substMany_var, ht0, Expr.substMany_panic]
      exact .matchInr hs_p (by simp [HLLC.Expr.subst]; exact .val 0 hv₀)
  · intro _ p₀ h₀ ℓ v₀ _ _ hl₀ ih v hl _
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨hv₀, hs_p, hhv_p⟩ := ih _ hl₀ rfl
    exact ⟨hv₀, hs_p, hhv_p.step_borrowMut⟩
  · intro p₀ h₀ h_loan ℓ τ_b v_loan _ hl₀ hln ih v hl _
    rw [hln] at hl; injection hl with hv; subst hv
    obtain ⟨hv₀, hs_p, hhv_p⟩ := ih _ hl₀ rfl
    exact ⟨hv₀, hs_p, hhv_p.deref_sharedBorrow hS hln⟩
  · intro _ _ _ _ ih v hl hnb_v; exact ih v hl hnb_v
  · intro _ h₀ ℓ v₀ _ hl₀ ih v hl _
    simp only [State.lookup, hl₀, Option.some.injEq] at hl; subst hl
    obtain ⟨hv₀, hs_p, hhv_p⟩ := ih _ hl₀ rfl
    exact ⟨hv₀, hs_p, hhv_p.step_loanShr⟩

private inductive ValBotStep : Val → Val → Prop where
  | refl (v : Val) : ValBotStep v v
  | bot (v : Val) (τ : Ty) (hsz : v.sizeof = τ.sizeof) : ValBotStep v (.bot τ)
  | loanMut (v : Val) (ℓ : Loan) (τ : Ty) (hsz : v.sizeof = τ.sizeof) : ValBotStep v (.loanMut ℓ τ)
  | pair {a₀ a₁ b₀ b₁ : Val} (h₀ : ValBotStep a₀ a₁) (h₁ : ValBotStep b₀ b₁) :
      ValBotStep (.pair a₀ b₀) (.pair a₁ b₁)
  | left {a₀ a₁ : Val} (τ₁ : Ty) (h : ValBotStep a₀ a₁) : ValBotStep (.left a₀ τ₁) (.left a₁ τ₁)
  | right {a₀ a₁ : Val} (τ₀ : Ty) (h : ValBotStep a₀ a₁) : ValBotStep (.right a₀ τ₀) (.right a₁ τ₀)
  | borrowMut (ℓ : Loan) {a₀ a₁ : Val} (h : ValBotStep a₀ a₁) :
      ValBotStep (.borrowMut ℓ a₀) (.borrowMut ℓ a₁)

private theorem ValBotStep.sizeof_eq {u₀ u₁ : Val} (h : ValBotStep u₀ u₁) : u₀.sizeof = u₁.sizeof := by
  induction h <;> simp_all [Val.sizeof]

private theorem ValBotStep.notBotOrLoanMut_back {u₀ u₁ : Val} (h : ValBotStep u₀ u₁)
    (hnb : u₁.notBotOrLoanMut = Bool.true) : u₀.notBotOrLoanMut = Bool.true := by
  cases h <;> simp_all [Val.notBotOrLoanMut]

private theorem ValBotStep.stripLoans_sym {u₀ u₁ : Val} {σ : SymId} {τ_s : Ty}
    (h : ValBotStep u₀ u₁) (hst : u₀.stripLoans = .sym σ τ_s)
    (hnb : u₁.notBotOrLoanMut = Bool.true) : u₁.stripLoans = .sym σ τ_s := by
  cases h with
  | refl => exact hst
  | bot | loanMut => simp [Val.notBotOrLoanMut] at hnb
  | pair | left | right | borrowMut => simp [Val.stripLoans] at hst

private theorem hole_update_valBotStep {Ω Ω' : State} {h_m : Hole} {v_m w_new : Val}
    (hna : h_m.insideAbs = Bool.false) (hns : h_m.insideSharedValue = Bool.false)
    (hlook : Ω.lookup h_m = some v_m) (hupd : Ω.update h_m w_new = some Ω')
    (hw : ValBotStep v_m w_new) :
    Ω'.abs = Ω.abs ∧
    ∀ id, (Ω id = none ∧ Ω' id = none) ∨ ∃ u₀ u₁, Ω id = some u₀ ∧ Ω' id = some u₁ ∧ ValBotStep u₀ u₁ := by
  refine ⟨State.update_abs_eq_of_not_insideAbs hna hupd, ?_⟩
  induction h_m generalizing v_m w_new Ω' with
  | id id₀ =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd; subst hupd
    intro id; by_cases he : id = id₀
    · subst he; exact Or.inr ⟨v_m, w_new, hlook, State.set_self .., hw⟩
    · rw [State.set_ne _ _ he]
      cases hg : Ω id with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some w => exact Or.inr ⟨w, w, rfl, rfl, .refl w⟩
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h₀ δ ih =>
    simp only [Hole.insideAbs] at hna
    cases δ <;> simp only [Hole.insideSharedValue, ValStep.isShared, Bool.false_or] at hns <;>
      simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i a b hp; injection hlook with hv; subst hv; simp only [hp] at hupd
      exact ih hna hns hp hupd (.pair hw (.refl b))
    · split at hlook <;> try contradiction
      rename_i a b hp; injection hlook with hv; subst hv; simp only [hp] at hupd
      exact ih hna hns hp hupd (.pair (.refl a) hw)
    · split at hlook <;> try contradiction
      rename_i a τ₁ hp; injection hlook with hv; subst hv; simp only [hp] at hupd
      exact ih hna hns hp hupd (.left τ₁ hw)
    · split at hlook <;> try contradiction
      rename_i a τ₀ hp; injection hlook with hv; subst hv; simp only [hp] at hupd
      exact ih hna hns hp hupd (.right τ₀ hw)
    · split at hlook <;> try contradiction
      rename_i ℓ a hp; injection hlook with hv; subst hv; simp only [hp] at hupd
      exact ih hna hns hp hupd (.borrowMut ℓ hw)
    · cases hns

private theorem valBotStep_lookup_back {Ω Ω' : State}
    (habs : Ω'.abs = Ω.abs)
    (henv : ∀ id, (Ω id = none ∧ Ω' id = none) ∨ ∃ u₀ u₁, Ω id = some u₀ ∧ Ω' id = some u₁ ∧ ValBotStep u₀ u₁)
    {h : Hole} {u₁ : Val} (hlook : Ω'.lookup h = some u₁) :
    ∃ u₀, Ω.lookup h = some u₀ ∧ ValBotStep u₀ u₁ := by
  induction h generalizing u₁ with
  | id id =>
    rcases henv id with ⟨_, hn⟩ | ⟨u₀, w₁, hg₀, hg₁, hb⟩
    · rw [State.lookup, hn] at hlook; cases hlook
    · rw [State.lookup, hg₁] at hlook; injection hlook with he; subst he; exact ⟨u₀, hg₀, hb⟩
  | abs absId idx =>
    exact ⟨u₁, by simpa [State.lookup, State.findAbs?, habs] using hlook, .refl u₁⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i a₁ b₁ hp₁; injection hlook with he; subst he
      obtain ⟨w₀, hl₀, hb⟩ := ih hp₁
      cases hb with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | pair ha _ => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i a₁ b₁ hp₁; injection hlook with he; subst he
      obtain ⟨w₀, hl₀, hb⟩ := ih hp₁
      cases hb with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | pair _ hb₁ => exact ⟨_, by simp [State.lookup, hl₀], hb₁⟩
    · split at hlook <;> try contradiction
      rename_i a₁ τ₁ hp₁; injection hlook with he; subst he
      obtain ⟨w₀, hl₀, hb⟩ := ih hp₁
      cases hb with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | left _ ha => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i a₁ τ₀ hp₁; injection hlook with he; subst he
      obtain ⟨w₀, hl₀, hb⟩ := ih hp₁
      cases hb with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | right _ ha => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i ℓ a₁ hp₁; injection hlook with he; subst he
      obtain ⟨w₀, hl₀, hb⟩ := ih hp₁
      cases hb with
      | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩
      | borrowMut _ ha => exact ⟨_, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i ℓ a₁ hp₁; injection hlook with he; subst he
      obtain ⟨w₀, hl₀, hb⟩ := ih hp₁
      cases hb with | refl => exact ⟨_, by simp [State.lookup, hl₀], .refl _⟩

private theorem valBotStep_resolvePlace_back {Ω Ω' : State}
    (habs : Ω'.abs = Ω.abs)
    (henv : ∀ id, (Ω id = none ∧ Ω' id = none) ∨ ∃ u₀ u₁, Ω id = some u₀ ∧ Ω' id = some u₁ ∧ ValBotStep u₀ u₁)
    {k : Cap} {p : Place} {h : Hole} (hres : ResolvePlace Ω' k p h) :
    ResolvePlace Ω k p h := by
  refine @ResolvePlace.rec Ω'
    (fun k p h _ => ResolvePlace Ω k p h)
    (fun k p h _ => ResolvePlaceIn Ω k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro _ x _ hdom
    simp only [State.inDom, Option.isSome_iff_exists] at hdom
    obtain ⟨u₁, hu₁⟩ := hdom
    obtain ⟨u₀, hu₀, _⟩ := valBotStep_lookup_back habs henv (h := .id (.var x)) hu₁
    exact .base (Option.isSome_iff_exists.mpr ⟨u₀, hu₀⟩)
  · intro _ _ _ _ _ _ hl ih
    obtain ⟨w₀, hl₀, hb⟩ := valBotStep_lookup_back habs henv hl
    cases hb <;> exact .projPairFst ih hl₀
  · intro _ _ _ _ _ _ hl hsz ih
    obtain ⟨w₀, hl₀, hb⟩ := valBotStep_lookup_back habs henv hl
    cases hb with
    | refl => exact .projPairSnd ih hl₀ hsz
    | pair ha _ => exact .projPairSnd ih hl₀ (ha.sizeof_eq.trans hsz)
  · intro _ _ _ _ _ _ hl ih
    obtain ⟨w₀, hl₀, hb⟩ := valBotStep_lookup_back habs henv hl
    cases hb <;> exact .projSumLeft ih hl₀
  · intro _ _ _ _ _ _ hl ih
    obtain ⟨w₀, hl₀, hb⟩ := valBotStep_lookup_back habs henv hl
    cases hb <;> exact .projSumRight ih hl₀
  · intro _ _ _ _ _ hk _ hl ih
    obtain ⟨w₀, hl₀, hb⟩ := valBotStep_lookup_back habs henv hl
    cases hb <;> exact .derefMutBorrow hk ih hl₀
  · intro _ _ _ _ _ _ _ hl hln ih
    obtain ⟨_, hl₀, hb⟩ := valBotStep_lookup_back habs henv hl
    obtain ⟨_, hln₀, hbl⟩ := valBotStep_lookup_back habs henv hln
    cases hb; cases hbl; exact .derefSharedBorrow ih hl₀ hln₀
  · intro _ _ _ _ ih; exact .sub ih
  · intro _ _ _ _ _ hl ih
    obtain ⟨_, hl₀, hb⟩ := valBotStep_lookup_back habs henv hl
    cases hb; exact .sharedLoan ih hl₀

theorem SymProjConsistent.of_move {Ω_c Ω Ω' : State} {p_m : Place} {h_m : Hole} {v_m : Val}
    (hsym_c : SymProjConsistent Ω_c Ω)
    (hres_m : ResolvePlace Ω .mov p_m h_m)
    (hlook_m : Ω.lookup h_m = some v_m)
    (hupd_m : Ω.update h_m (.bot p_m.ty) = some Ω')
    (hsz_m : v_m.sizeof = p_m.ty.sizeof) :
    SymProjConsistent Ω_c Ω' := by
  have hna := hres_m.insideAbs_false_of_ne_imm (by decide)
  have hns := hres_m.insideSharedValue_false_of_ne_imm (by decide)
  obtain ⟨habs, henv⟩ := hole_update_valBotStep hna hns hlook_m hupd_m (.bot v_m p_m.ty hsz_m)
  intro p' w σ τ_s h' u' hrd hw hres' hlk' hnb'
  obtain ⟨u₀, hlk₀, hb⟩ := valBotStep_lookup_back habs henv hlk'
  have hres₀ := valBotStep_resolvePlace_back habs henv hres'
  have hst₀ := hsym_c p' w σ τ_s h' u₀ hrd hw hres₀ hlk₀ (hb.notBotOrLoanMut_back hnb')
  exact hb.stripLoans_sym hst₀ hnb'

theorem SymProjConsistent.of_mutBorrow {Ω_c Ω Ω' : State} {p_m : Place} {h_m : Hole}
    {v_m : Val} {ℓ : Loan} {τ : Ty}
    (hsym_c : SymProjConsistent Ω_c Ω)
    (hres_m : ResolvePlace Ω .mut p_m h_m)
    (hlook_m : Ω.lookup h_m = some v_m)
    (hupd_m : Ω.update h_m (.loanMut ℓ τ) = some Ω')
    (hsz_m : v_m.sizeof = τ.sizeof) :
    SymProjConsistent Ω_c Ω' := by
  have hna := hres_m.insideAbs_false_of_ne_imm (by decide)
  have hns := hres_m.insideSharedValue_false_of_ne_imm (by decide)
  obtain ⟨habs, henv⟩ := hole_update_valBotStep hna hns hlook_m hupd_m (.loanMut v_m ℓ τ hsz_m)
  intro p' w σ τ_s h' u' hrd hw hres' hlk' hnb'
  obtain ⟨u₀, hlk₀, hb⟩ := valBotStep_lookup_back habs henv hlk'
  have hres₀ := valBotStep_resolvePlace_back habs henv hres'
  exact hb.stripLoans_sym (hsym_c p' w σ τ_s h' u₀ hrd hw hres₀ hlk₀ (hb.notBotOrLoanMut_back hnb')) hnb'

private inductive ValWrapLoan (ℓ₀ : Loan) : Val → Val → Prop where
  | refl (v : Val) : ValWrapLoan ℓ₀ v v
  | wrap {a₀ a₁ : Val} (hnb : a₀.notBotOrLoanMut = Bool.true) (h : ValWrapLoan ℓ₀ a₀ a₁) :
      ValWrapLoan ℓ₀ a₀ (.loanShr ℓ₀ a₁)
  | pair {a₀ a₁ b₀ b₁ : Val} (h₀ : ValWrapLoan ℓ₀ a₀ a₁) (h₁ : ValWrapLoan ℓ₀ b₀ b₁) :
      ValWrapLoan ℓ₀ (.pair a₀ b₀) (.pair a₁ b₁)
  | left {a₀ a₁ : Val} (τ₁ : Ty) (h : ValWrapLoan ℓ₀ a₀ a₁) : ValWrapLoan ℓ₀ (.left a₀ τ₁) (.left a₁ τ₁)
  | right {a₀ a₁ : Val} (τ₀ : Ty) (h : ValWrapLoan ℓ₀ a₀ a₁) : ValWrapLoan ℓ₀ (.right a₀ τ₀) (.right a₁ τ₀)
  | borrowMut (ℓ : Loan) {a₀ a₁ : Val} (h : ValWrapLoan ℓ₀ a₀ a₁) :
      ValWrapLoan ℓ₀ (.borrowMut ℓ a₀) (.borrowMut ℓ a₁)
  | loanShr (ℓ : Loan) {a₀ a₁ : Val} (h : ValWrapLoan ℓ₀ a₀ a₁) :
      ValWrapLoan ℓ₀ (.loanShr ℓ a₀) (.loanShr ℓ a₁)

private theorem ValWrapLoan.sizeof_eq {ℓ₀ : Loan} {u₀ u₁ : Val} (h : ValWrapLoan ℓ₀ u₀ u₁) :
    u₀.sizeof = u₁.sizeof := by
  induction h <;> simp_all [Val.sizeof]

private theorem ValWrapLoan.notBotOrLoanMut_back {ℓ₀ : Loan} {u₀ u₁ : Val} (h : ValWrapLoan ℓ₀ u₀ u₁)
    (hnb : u₁.notBotOrLoanMut = Bool.true) : u₀.notBotOrLoanMut = Bool.true := by
  cases h <;> simp_all [Val.notBotOrLoanMut]

private theorem ValWrapLoan.stripLoans_sym {ℓ₀ : Loan} {u₀ u₁ : Val} {σ : SymId} {τ_s : Ty}
    (h : ValWrapLoan ℓ₀ u₀ u₁) (hst : u₀.stripLoans = .sym σ τ_s) : u₁.stripLoans = .sym σ τ_s := by
  induction h with
  | refl => exact hst
  | wrap _ _ ih | loanShr _ _ ih => simp [Val.stripLoans, ih hst]
  | pair | left | right | borrowMut => simp [Val.stripLoans] at hst

private theorem hole_update_valWrapLoan {Ω Ω' : State} {h_m : Hole} {v_m w_new : Val} {ℓ₀ : Loan}
    (hlook : Ω.lookup h_m = some v_m) (hupd : Ω.update h_m w_new = some Ω')
    (hw : ValWrapLoan ℓ₀ v_m w_new) :
    (∀ id, (Ω id = none ∧ Ω' id = none) ∨ ∃ u₀ u₁, Ω id = some u₀ ∧ Ω' id = some u₁ ∧ ValWrapLoan ℓ₀ u₀ u₁) ∧
    (∀ a idx u₁, Ω'.lookup (.abs a idx) = some u₁ → ∃ u₀, Ω.lookup (.abs a idx) = some u₀ ∧ ValWrapLoan ℓ₀ u₀ u₁) := by
  induction h_m generalizing v_m w_new Ω' with
  | id id₀ =>
    simp only [State.lookup, State.update, Option.some.injEq] at hlook hupd; subst hupd
    refine ⟨fun id => ?_, fun a idx u₁ hl => ⟨u₁, by simpa [State.lookup, State.findAbs?] using hl, .refl u₁⟩⟩
    by_cases he : id = id₀
    · subst he; exact Or.inr ⟨v_m, w_new, hlook, State.set_self .., hw⟩
    · rw [State.set_ne _ _ he]
      cases Ω id with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some w => exact Or.inr ⟨w, w, rfl, rfl, .refl w⟩
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hfind : Ω.findAbs? absId with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind] at hlook hupd
      split at hupd <;> try contradiction
      rename_i hlt; simp only [Option.some.injEq] at hupd; subst hupd
      refine ⟨fun id => ?_, fun a idx' u₁ hl => ?_⟩
      · cases hg : Ω id with
        | none => exact Or.inl ⟨rfl, hg⟩
        | some w => exact Or.inr ⟨w, w, rfl, hg, .refl w⟩
      · by_cases ha : a = absId
        · subst ha
          simp only [State.lookup, State.findAbs?_updateAbsVals_self hfind] at hl
          by_cases hi : idx = idx'
          · subst hi; rw [List.getElem?_set_self hlt, Option.some.injEq] at hl; subst hl
            exact ⟨v_m, by simp [State.lookup, hfind, hlook], hw⟩
          · rw [List.getElem?_set_ne hi] at hl
            exact ⟨u₁, by simp [State.lookup, hfind, hl], .refl u₁⟩
        · exact ⟨u₁, by simpa [State.lookup, State.findAbs?_updateAbsVals_ne Ω ha] using hl, .refl u₁⟩
  | step h₀ δ ih =>
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd
    · split at hlook <;> try contradiction
      rename_i a b hp; injection hlook with hv; subst hv; simp only [hp] at hupd
      exact ih hp hupd (.pair hw (.refl b))
    · split at hlook <;> try contradiction
      rename_i a b hp; injection hlook with hv; subst hv; simp only [hp] at hupd
      exact ih hp hupd (.pair (.refl a) hw)
    · split at hlook <;> try contradiction
      rename_i a τ₁ hp; injection hlook with hv; subst hv; simp only [hp] at hupd
      exact ih hp hupd (.left τ₁ hw)
    · split at hlook <;> try contradiction
      rename_i a τ₀ hp; injection hlook with hv; subst hv; simp only [hp] at hupd
      exact ih hp hupd (.right τ₀ hw)
    · split at hlook <;> try contradiction
      rename_i ℓ a hp; injection hlook with hv; subst hv; simp only [hp] at hupd
      exact ih hp hupd (.borrowMut ℓ hw)
    · split at hlook <;> try contradiction
      rename_i ℓ a hp; injection hlook with hv; subst hv; simp only [hp] at hupd
      exact ih hp hupd (.loanShr ℓ hw)

private theorem valWrapLoan_lookup_back {Ω Ω' : State} {ℓ₀ : Loan}
    (henv : ∀ id, (Ω id = none ∧ Ω' id = none) ∨ ∃ u₀ u₁, Ω id = some u₀ ∧ Ω' id = some u₁ ∧ ValWrapLoan ℓ₀ u₀ u₁)
    (habs : ∀ a idx u₁, Ω'.lookup (.abs a idx) = some u₁ → ∃ u₀, Ω.lookup (.abs a idx) = some u₀ ∧ ValWrapLoan ℓ₀ u₀ u₁)
    {h : Hole} {u₁ : Val} (hlook : Ω'.lookup h = some u₁) :
    ∃ h₀ u₀, Ω.lookup h₀ = some u₀ ∧ ValWrapLoan ℓ₀ u₀ u₁ := by
  induction h generalizing u₁ with
  | id id =>
    rcases henv id with ⟨_, hn⟩ | ⟨u₀, w₁, hg₀, hg₁, hb⟩
    · rw [State.lookup, hn] at hlook; cases hlook
    · rw [State.lookup, hg₁] at hlook; injection hlook with he; subst he; exact ⟨.id id, u₀, hg₀, hb⟩
  | abs a idx =>
    obtain ⟨u₀, hl₀, hb⟩ := habs a idx u₁ hlook
    exact ⟨.abs a idx, u₀, hl₀, hb⟩
  | step h' δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i a₁ b₁ hp₁; injection hlook with he; subst he
      obtain ⟨h₀, w₀, hl₀, hb⟩ := ih hp₁
      cases hb with
      | refl => exact ⟨.step h₀ .fst, _, by simp [State.lookup, hl₀], .refl _⟩
      | pair ha _ => exact ⟨.step h₀ .fst, _, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i a₁ b₁ hp₁; injection hlook with he; subst he
      obtain ⟨h₀, w₀, hl₀, hb⟩ := ih hp₁
      cases hb with
      | refl => exact ⟨.step h₀ .snd, _, by simp [State.lookup, hl₀], .refl _⟩
      | pair _ hb₁ => exact ⟨.step h₀ .snd, _, by simp [State.lookup, hl₀], hb₁⟩
    · split at hlook <;> try contradiction
      rename_i a₁ τ₁ hp₁; injection hlook with he; subst he
      obtain ⟨h₀, w₀, hl₀, hb⟩ := ih hp₁
      cases hb with
      | refl => exact ⟨.step h₀ .left, _, by simp [State.lookup, hl₀], .refl _⟩
      | left _ ha => exact ⟨.step h₀ .left, _, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i a₁ τ₀ hp₁; injection hlook with he; subst he
      obtain ⟨h₀, w₀, hl₀, hb⟩ := ih hp₁
      cases hb with
      | refl => exact ⟨.step h₀ .right, _, by simp [State.lookup, hl₀], .refl _⟩
      | right _ ha => exact ⟨.step h₀ .right, _, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i ℓ a₁ hp₁; injection hlook with he; subst he
      obtain ⟨h₀, w₀, hl₀, hb⟩ := ih hp₁
      cases hb with
      | refl => exact ⟨.step h₀ .borrowMut, _, by simp [State.lookup, hl₀], .refl _⟩
      | borrowMut _ ha => exact ⟨.step h₀ .borrowMut, _, by simp [State.lookup, hl₀], ha⟩
    · split at hlook <;> try contradiction
      rename_i ℓ a₁ hp₁; injection hlook with he; subst he
      obtain ⟨h₀, w₀, hl₀, hb⟩ := ih hp₁
      cases hb with
      | refl => exact ⟨.step h₀ .loanShr, _, by simp [State.lookup, hl₀], .refl _⟩
      | wrap _ ha => exact ⟨h₀, w₀, hl₀, ha⟩
      | loanShr _ ha => exact ⟨.step h₀ .loanShr, _, by simp [State.lookup, hl₀], ha⟩

private theorem valWrapLoan_resolvePlace_back {Ω Ω' : State} {ℓ₀ : Loan} (hfresh : Ω.FreshLoan ℓ₀)
    (henv : ∀ id, (Ω id = none ∧ Ω' id = none) ∨ ∃ u₀ u₁, Ω id = some u₀ ∧ Ω' id = some u₁ ∧ ValWrapLoan ℓ₀ u₀ u₁)
    (habs : ∀ a idx u₁, Ω'.lookup (.abs a idx) = some u₁ → ∃ u₀, Ω.lookup (.abs a idx) = some u₀ ∧ ValWrapLoan ℓ₀ u₀ u₁)
    {p : Place} {h : Hole} {u₁ : Val}
    (hres : ResolvePlace Ω' .imm p h) (hlook : Ω'.lookup h = some u₁) :
    ∃ h₀ u₀, ResolvePlace Ω .imm p h₀ ∧ Ω.lookup h₀ = some u₀ ∧ ValWrapLoan ℓ₀ u₀ u₁ := by
  refine (@ResolvePlace.rec Ω'
    (fun k p h _ => k = .imm → ∀ u₁, Ω'.lookup h = some u₁ →
      ∃ h₀ u₀, ResolvePlace Ω .imm p h₀ ∧ Ω.lookup h₀ = some u₀ ∧ ValWrapLoan ℓ₀ u₀ u₁)
    (fun k p h _ => k = .imm → ∀ u₁, Ω'.lookup h = some u₁ →
      ∃ h₀ u₀, ResolvePlaceIn Ω .imm p h₀ ∧ Ω.lookup h₀ = some u₀ ∧ ValWrapLoan ℓ₀ u₀ u₁)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ .imm p h hres) rfl u₁ hlook
  · intro _ x _ _ _ u₁ hl
    simp only [State.lookup] at hl
    rcases henv (.var x) with ⟨_, hn⟩ | ⟨w₀, _, hg₀, hg₁, hbw⟩
    · rw [hn] at hl; cases hl
    · rw [hg₁] at hl; injection hl with he; subst he
      exact ⟨.id (.var x), w₀, .base (Option.isSome_iff_exists.mpr ⟨w₀, hg₀⟩), hg₀, hbw⟩
  · intro _ _ _ _ _ _ hl ih hk u₁ hl_s
    simp only [State.lookup, hl, Option.some.injEq] at hl_s; subst hl_s
    obtain ⟨h₀, _, hr₀, hl₀, hb⟩ := ih hk _ hl
    cases hb with
    | refl => exact ⟨_, _, .projPairFst hr₀ hl₀, by simp [State.lookup, hl₀], .refl _⟩
    | pair ha _ => exact ⟨_, _, .projPairFst hr₀ hl₀, by simp [State.lookup, hl₀], ha⟩
  · intro _ _ _ _ _ _ hl hsz ih hk u₁ hl_s
    simp only [State.lookup, hl, Option.some.injEq] at hl_s; subst hl_s
    obtain ⟨h₀, _, hr₀, hl₀, hb⟩ := ih hk _ hl
    cases hb with
    | refl => exact ⟨_, _, .projPairSnd hr₀ hl₀ hsz, by simp [State.lookup, hl₀], .refl _⟩
    | pair ha hb₁ => exact ⟨_, _, .projPairSnd hr₀ hl₀ (ha.sizeof_eq.trans hsz), by simp [State.lookup, hl₀], hb₁⟩
  · intro _ _ _ _ _ _ hl ih hk u₁ hl_s
    simp only [State.lookup, hl, Option.some.injEq] at hl_s; subst hl_s
    obtain ⟨h₀, _, hr₀, hl₀, hb⟩ := ih hk _ hl
    cases hb with
    | refl => exact ⟨_, _, .projSumLeft hr₀ hl₀, by simp [State.lookup, hl₀], .refl _⟩
    | left _ ha => exact ⟨_, _, .projSumLeft hr₀ hl₀, by simp [State.lookup, hl₀], ha⟩
  · intro _ _ _ _ _ _ hl ih hk u₁ hl_s
    simp only [State.lookup, hl, Option.some.injEq] at hl_s; subst hl_s
    obtain ⟨h₀, _, hr₀, hl₀, hb⟩ := ih hk _ hl
    cases hb with
    | refl => exact ⟨_, _, .projSumRight hr₀ hl₀, by simp [State.lookup, hl₀], .refl _⟩
    | right _ ha => exact ⟨_, _, .projSumRight hr₀ hl₀, by simp [State.lookup, hl₀], ha⟩
  · intro _ _ _ _ _ _ _ hl ih hk u₁ hl_s
    simp only [State.lookup, hl, Option.some.injEq] at hl_s; subst hl_s
    obtain ⟨h₀, _, hr₀, hl₀, hb⟩ := ih hk _ hl
    cases hb with
    | refl => exact ⟨_, _, .derefMutBorrow (.inl rfl) hr₀ hl₀, by simp [State.lookup, hl₀], .refl _⟩
    | borrowMut _ ha => exact ⟨_, _, .derefMutBorrow (.inl rfl) hr₀ hl₀, by simp [State.lookup, hl₀], ha⟩
  · intro _ _ _ ℓ _ _ _ hl hln ih _ u₁ hl_s
    rw [hln] at hl_s; injection hl_s with he; subst he
    obtain ⟨h₀, _, hr₀, hl₀, hb⟩ := ih rfl _ hl
    cases hb
    have hne : ℓ ≠ ℓ₀ := fun he => by
      subst he
      exact hfresh (State.containsLoan_of_containsBorrowShrRes
        (containsBorrowShrRes_of_lookup hl₀ (by simp [Val.containsBorrowShrRes])))
    obtain ⟨h₀_ln, _, hln₀, hb_ln⟩ := valWrapLoan_lookup_back henv habs hln
    cases hb_ln with
    | refl => exact ⟨h₀_ln, _, .derefSharedBorrow hr₀ hl₀ hln₀, hln₀, .refl _⟩
    | wrap _ _ => exact False.elim (hne rfl)
    | loanShr _ ha => exact ⟨h₀_ln, _, .derefSharedBorrow hr₀ hl₀ hln₀, hln₀, .loanShr ℓ ha⟩
  · intro _ _ _ _ ih hk u₁ hl_s
    obtain ⟨h₀, u₀, hr₀, hl₀, hb⟩ := ih hk u₁ hl_s
    exact ⟨h₀, u₀, .sub hr₀, hl₀, hb⟩
  · intro _ _ _ v₀ _ hl ih _ u₁ hl_s
    simp only [State.lookup, hl, Option.some.injEq] at hl_s; subst hl_s
    obtain ⟨h₀, w₀, hr₀, hl₀, hb⟩ := ih rfl _ hl
    cases hb with
    | refl => exact ⟨.step h₀ .loanShr, v₀, .sharedLoan hr₀ hl₀, by simp [State.lookup, hl₀], .refl _⟩
    | wrap _ ha => exact ⟨h₀, w₀, hr₀, hl₀, ha⟩
    | loanShr _ ha => exact ⟨.step h₀ .loanShr, _, .sharedLoan hr₀ hl₀, by simp [State.lookup, hl₀], ha⟩

theorem SymProjConsistent.of_wrapLoanShr {Ω_c Ω Ω' : State} {h_m : Hole} {v_m : Val} {ℓ₀ : Loan}
    (hsym_c : SymProjConsistent Ω_c Ω) (hfresh : Ω.FreshLoan ℓ₀)
    (hlook_m : Ω.lookup h_m = some v_m) (hnb_m : v_m.notBotOrLoanMut = Bool.true)
    (hupd_m : Ω.update h_m (.loanShr ℓ₀ v_m) = some Ω') :
    SymProjConsistent Ω_c Ω' := by
  obtain ⟨henv, habs⟩ := hole_update_valWrapLoan hlook_m hupd_m (.wrap hnb_m (.refl v_m))
  intro p' w σ τ_s h' u' hrd hw hres' hlk' hnb'
  obtain ⟨h₀, u₀, hres₀, hlk₀, hb⟩ := valWrapLoan_resolvePlace_back hfresh henv habs hres' hlk'
  exact hb.stripLoans_sym (hsym_c p' w σ τ_s h₀ u₀ hrd hw hres₀ hlk₀ (hb.notBotOrLoanMut_back hnb'))

private theorem HoleValEvaluates.eq_of_evalVal_some {S : EnvState} {h : Hole} {v : Val}
    {hv hv₀ : HLLC.Val} (hhv : HoleValEvaluates S h v hv) (hev₀ : EvalVal S.Ω S.ρ v (some hv₀)) :
    hv = hv₀ := by
  cases hin : h.insideAbs with
  | false => exact Option.some.inj ((hhv.1 hin).2.det (EvalValWithPrev.of_evalVal_some hev₀ _))
  | true => exact Option.some.inj ((hhv.2 hin).det hev₀)

private theorem CopyValEnv.notBotOrLoanMut {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (hcopy : CopyValEnv m S v v' ρ') : v.notBotOrLoanMut = Bool.true := by
  cases hcopy <;> rfl

private theorem CopyValEnv.noDeadLeaves {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (hcopy : CopyValEnv m S v v' ρ') : v.hasNoBotLoanMutIgnored = Bool.true := by
  induction hcopy with
  | scalar | sharedBorrow | sym => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => simp [Val.hasNoBotLoanMutIgnored, ih₀, ih₁]

private theorem evalVal_of_evalValWithPrev_noDead {Ω : State} {ρ : HLLCEnv} {v : Val}
    {prev? out : Option HLLC.Val} (hev : EvalValWithPrev Ω ρ v prev? out)
    (hno : v.hasNoBotLoanMutIgnored = Bool.true) : EvalVal Ω ρ v out := by
  induction hev with
  | lit l _ => exact .lit l
  | sym σ τ _ => exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoBotLoanMutIgnored, Bool.and_eq_true] at hno
    exact .pair (ih₀ hno.1) (ih₁ hno.2)
  | left τ _ ih => exact .left τ (ih hno)
  | right τ _ ih => exact .right τ (ih hno)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hno)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hno)
  | borrowShr τ _ hf h => exact .borrowShr τ hf h
  | borrowRes τ _ hf h => exact .borrowRes τ hf h
  | bot | loanMut | ignored => simp [Val.hasNoBotLoanMutIgnored] at hno

private theorem CopyValEnv.lookup?_symVar_unchanged_of_not_in_out {m : SymMode} {S : EnvState}
    {v v' : Val} {ρ' : HLLCEnv} (hcopy : CopyValEnv m S v v' ρ') {σ : SymId}
    (hnot : v'.containsSym σ = Bool.false) :
    ρ'.lookup? (symVar σ) = S.ρ.lookup? (symVar σ) := by
  induction hcopy with
  | scalar | sharedBorrow => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hnot
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hnot
    exact (ih₁ hnot.2).trans (ih₀ hnot.1)
  | @sym _ _ σ' _ _ _ _ _ =>
    have hne : symVar σ ≠ symVar σ' := by
      intro he; have := symVar_inj.mp he; subst this; simp [Val.containsSym] at hnot
    simp [hne]

private theorem CopyValEnv.evalVal_fwd {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    {hv : HLLC.Val} (hcopy : CopyValEnv m S v v' ρ')
    (hev : EvalVal S.Ω S.ρ v (some hv))
    (hsym_in : ∀ σ, v.containsSym σ = Bool.true → ¬ S.Ω.FreshSym σ) :
    EvalVal S.Ω ρ' v' (some hv) := by
  induction hcopy generalizing hv with
  | scalar | sharedBorrow => exact hev
  | sharedLoan _ ih =>
    cases hev with | loanShr _ h₀ => exact ih h₀ (fun σ h => hsym_in σ (by simpa [Val.containsSym] using h))
  | @sumLeft _ _ _ τ₁ _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @left _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact .left τ₁ (ih h₀ (fun σ h => hsym_in σ (by simpa [Val.containsSym] using h)))
  | @sumRight _ _ _ τ₀ _ _ ih =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @right _ _ a? h₀ =>
      cases a? <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hout
      subst hout; exact .right τ₀ (ih h₀ (fun σ h => hsym_in σ (by simpa [Val.containsSym] using h)))
  | @pair S₀ v₀ v'₀ v₁ v'₁ ρ₁ ρ₂ hc₀ hc₁ hdisj ih₀ ih₁ =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? h₀ h₁ =>
      cases a? <;> cases b? <;> simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      have hev'₀ := ih₀ h₀ (fun σ h => hsym_in σ (by simp [Val.containsSym, h]))
      have hev₁_ρ₁ : EvalVal (S₀.stepTo S₀.Ω ρ₁).Ω (S₀.stepTo S₀.Ω ρ₁).ρ v₁ (some _) :=
        h₁.congr_find_and_sym (fun _ => rfl)
          (fun σ h => hc₀.lookup?_unchanged.1 σ (hsym_in σ (by simp [Val.containsSym, h])))
          (fun _ _ σ hf h => hc₀.lookup?_unchanged.1 σ (fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf h)))
      have hev'₁ := ih₁ hev₁_ρ₁ (fun σ h => hsym_in σ (by simp [Val.containsSym, h]))
      have hev'₀_ρ₂ := hev'₀.congr_find_and_sym (fun _ => rfl)
        (fun σ h => hc₁.lookup?_symVar_unchanged_of_not_in_out (hdisj σ h))
        (fun _ _ σ hf h => hc₁.lookup?_unchanged.1 σ (fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf h)))
      exact .pair hev'₀_ρ₂ hev'₁
  | @sym S₀ _ σ' τ _ _ _ hlk =>
    generalize hout : (some hv : Option HLLC.Val) = out at hev
    cases hev; rw [hlk] at hout; injection hout with he; subst he
    have hself : (S₀.ρ.set (symVar σ') hv).lookup? (symVar σ') = some hv := by simp
    rw [hlk, ← hself]; exact .sym σ' τ

private theorem CopyValEnv.lookup?_backVar {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (hcopy : CopyValEnv m S v v' ρ') (a : AbsId) :
    ρ'.lookup? (backVar a) = S.ρ.lookup? (backVar a) := by
  induction hcopy with
  | scalar | sharedBorrow => rfl
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ => exact ih₁.trans ih₀
  | @sym _ _ σ' _ _ _ _ _ => simp [(symVar_ne_backVar σ' a).symm]

private theorem EvalOp.freshSym_back {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hall : Ω.AllUniqueAbs) {σ : SymId}
    (hf' : Ω'.FreshSym σ) (hv : v.containsSym σ = Bool.false) : Ω.FreshSym σ := by
  induction heval with
  | @move Ω_st _ _ h v_m hres hlook _ hupd _ =>
    obtain ⟨hf, _⟩ := state_update_cnt_balance (valStepAdditive_countSym σ) hlook hupd (hall.uniqueAbsIn h)
    obtain ⟨id, v₀, v₀', hv₀, rfl, _, heq⟩ := hf (hres.insideAbs_false_of_ne_imm (by decide))
    have hz' := isZeroOf_countSym_of_freshSym hf'
    have hv₀'_z := hz'.1 id v₀' (State.set_self ..)
    have hvm_z : v_m.countSym σ = 0 :=
      Nat.eq_zero_of_not_pos (mt Val.containsSym_iff_countSym_pos.mpr (by simp [hv]))
    simp only [Val.countSym] at heq
    refine freshSym_of_isZeroOf_countSym ⟨fun id' w hw => ?_, hz'.2⟩
    by_cases he : id' = id
    · subst he; rw [hv₀] at hw; injection hw with hw; subst hw; omega
    · exact hz'.1 id' w (by rw [State.set_ne _ _ he]; exact hw)
  | copy _ _ | const _ => exact hf'
  | sumLeft _ ih | sumRight _ ih => exact ih hall hf' (by simpa [Val.containsSym] using hv)
  | pair h₀ _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hv
    exact ih₀ hall (ih₁ (h₀.preserves_allUniqueAbs hall) hf' hv.2) hv.1

theorem EvalOpEnv.lookup?_unchanged {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (heval : EvalOpEnv m S op v S') (hall : S.Ω.AllUniqueAbs) :
    (∀ σ, ¬ S.Ω.FreshSym σ → S'.ρ.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) ∧
    (∀ id, S'.ρ.lookup? (identToHLLC id) = S.ρ.lookup? (identToHLLC id)) ∧
    (∀ a, S'.ρ.lookup? (backVar a) = S.ρ.lookup? (backVar a)) ∧
    (∀ σ, v.containsSym σ = Bool.false → S'.ρ.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) := by
  induction heval with
  | move _ _ _ _ _ | const _ => exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  | copy _ hcopy =>
    exact ⟨hcopy.lookup?_unchanged.1, hcopy.lookup?_unchanged.2, hcopy.lookup?_backVar,
      fun _ h => hcopy.lookup?_symVar_unchanged_of_not_in_out h⟩
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hall
    exact ⟨h₁, h₂, h₃, fun σ h => h₄ σ (by simpa [Val.containsSym] using h)⟩
  | @pair _ S₁ _ _ _ v₀ v₁ h₀ _ hdisj ih₀ ih₁ =>
    have hall₁ := h₀.toEvalOp.preserves_allUniqueAbs hall
    obtain ⟨s₀, i₀, b₀, n₀⟩ := ih₀ hall
    obtain ⟨s₁, i₁, b₁, n₁⟩ := ih₁ hall₁
    refine ⟨fun σ hf => ?_, fun id => (i₁ id).trans (i₀ id), fun a => (b₁ a).trans (b₀ a),
      fun σ h => ?_⟩
    · by_cases hv₀ : v₀.containsSym σ = Bool.true
      · by_cases hf₁ : S₁.Ω.FreshSym σ
        · have hv₁ := hdisj σ hv₀ (fun id w hg => Bool.eq_false_iff.mpr fun hc => hf₁ (.inl ⟨id, w, hg, hc⟩))
          exact (n₁ σ hv₁).trans (s₀ σ hf)
        · exact (s₁ σ hf₁).trans (s₀ σ hf)
      · have hv₀_f := Bool.eq_false_iff.mpr hv₀
        exact (s₁ σ (fun h => hf (h₀.toEvalOp.freshSym_back hall h hv₀_f))).trans (s₀ σ hf)
    · simp only [Val.containsSym, Bool.or_eq_false_iff] at h
      exact (n₁ σ h.2).trans (n₀ σ h.1)

theorem translateOperand_stepEval_of_symProjConsistent (prog_hllc : HLLC.Prog) {m : SymMode}
    {S S' : EnvState} (hS : S.WF) {Ω_c : State} (hsym_c : SymProjConsistent Ω_c S.Ω)
    {ρ_eval : HLLCEnv}
    (hid_eq : ∀ x, ρ_eval.lookup? (progVar x) = S.ρ.lookup? (progVar x))
    (hsym_eq : ∀ σ, ¬ S.Ω.FreshSym σ → ρ_eval.lookup? (symVar σ) = S.ρ.lookup? (symVar σ))
    {op : Operand} {v : Val} (heval : EvalOpEnv m S op v S') :
    ∃ hv, HLLC.StepEval prog_hllc 1 ((translateOperand Ω_c op).substMany ρ_eval) (.val hv) ∧
      EvalVal S'.Ω S'.ρ v (some hv) ∧ SymProjConsistent Ω_c S'.Ω := by
  induction heval with
  | @move S₀ Ω' p h v_m hres hlook hvalid hupd hsize =>
    have hcan := (EvalOp.move hres hlook hvalid hupd hsize (m := m)).canTakeMutBor_true
    have hnd := Val.hasNoBotLoanMutIgnored_of_canTakeImmBor (Val.canTakeImmBor_of_canTakeMutBor hcan)
    have hnb : v_m.notBotOrLoanMut = Bool.true := by cases v_m <;> simp_all [Val.hasNoBotLoanMutIgnored, Val.notBotOrLoanMut]
    obtain ⟨hv, hstep, hhv⟩ := translatePlace_stepEval_of_symProjConsistent prog_hllc hS hsym_c hid_eq hsym_eq hres hlook hnb
    have hev₀ := evalVal_of_evalValWithPrev_noDead (hhv.1 (hres.insideAbs_false_of_ne_imm (by decide))).2 hnd
    have hf' := ((EvalOp.move hres hlook hvalid hupd hsize (m := m)).preserves_loanShr
      hS.wf_Ω.allUniqueAbs hS.uniqueLoanShr hS.loanShrClean).2.2
    exact ⟨hv, hstep, hev₀.congr_findSharedLoanVal?_eq hf', SymProjConsistent.of_move hsym_c hres hlook hupd hsize⟩
  | @copy S₀ _ v_c _ _ hread hcopy =>
    cases hread with | @mk h hres hlook _ =>
      obtain ⟨hv, hstep, hhv⟩ := translatePlace_stepEval_of_symProjConsistent prog_hllc hS hsym_c hid_eq hsym_eq
        hres hlook hcopy.notBotOrLoanMut
      have hev₀ : EvalVal S₀.Ω S₀.ρ v_c (some hv) := by
        cases ha : h.insideAbs with
        | false => exact evalVal_of_evalValWithPrev_noDead (hhv.1 ha).2 hcopy.noDeadLeaves
        | true => exact hhv.2 ha
      exact ⟨hv, hstep, hcopy.evalVal_fwd hev₀ (fun σ hs hf => hf (EnvState.containsSym_of_lookup hlook hs)), hsym_c⟩
  | const l =>
    cases l <;> refine ⟨_, ?_, .lit _, hsym_c⟩ <;> dsimp [translateOperand] <;> rw [Expr.substMany_val] <;> exact .val 0 _
  | sumLeft _ ih =>
    obtain ⟨hv, hs, hev, hc⟩ := ih hS hsym_c hid_eq hsym_eq
    exact ⟨.inl hv, by dsimp [translateOperand]; rw [Expr.substMany_inl]; exact .inlVal hs, .left _ hev, hc⟩
  | sumRight _ ih =>
    obtain ⟨hv, hs, hev, hc⟩ := ih hS hsym_c hid_eq hsym_eq
    exact ⟨.inr hv, by dsimp [translateOperand]; rw [Expr.substMany_inr]; exact .inrVal hs, .right _ hev, hc⟩
  | @pair S₀ S₁ S₂ op₀ op₁ v₀ v₁ h₀ h₁ hdisj ih₀ ih₁ =>
    obtain ⟨hv₀, hs₀, hev₀, hc₁⟩ := ih₀ hS hsym_c hid_eq hsym_eq
    have hS₁ := h₀.preserves_wf hS
    obtain ⟨u₀_s, u₀_i, _, _⟩ := h₀.lookup?_unchanged hS.wf_Ω.allUniqueAbs
    obtain ⟨u₁_s, _, _, u₁_n⟩ := h₁.lookup?_unchanged hS₁.wf_Ω.allUniqueAbs
    obtain ⟨hv₁, hs₁, hev₁, hc₂⟩ := ih₁ hS₁ hc₁
      (fun x => (hid_eq x).trans (u₀_i (.var x)).symm)
      (fun σ hf₁ => (hsym_eq σ (mt (h₀.toEvalOp.freshSym_imp hS.wf_Ω.allUniqueAbs) hf₁)).trans
        (u₀_s σ (mt (h₀.toEvalOp.freshSym_imp hS.wf_Ω.allUniqueAbs) hf₁)).symm)
    have hf_eq := (h₁.toEvalOp.preserves_loanShr hS₁.wf_Ω.allUniqueAbs hS₁.uniqueLoanShr hS₁.loanShrClean).2.2
    have hev₀_S₂ := hev₀.congr_find_and_sym (fun ℓ => hf_eq ℓ)
      (fun σ hs => by
        by_cases hf₁ : S₁.Ω.FreshSym σ
        · exact u₁_n σ (hdisj σ hs fun id w hg => Bool.eq_false_iff.mpr fun hc => hf₁ (.inl ⟨id, w, hg, hc⟩))
        · exact u₁_s σ hf₁)
      (fun _ _ σ hf hc => u₁_s σ fun hfr => hfr (EnvState.containsSym_of_findSharedLoanVal? hf hc))
    exact ⟨.pair hv₀ hv₁, by dsimp [translateOperand]; rw [Expr.substMany_pair]; exact .pairVal hs₀ hs₁,
      .pair hev₀_S₂ hev₁, hc₂⟩

theorem translateOperands_stepEvalArgs_of_symProjConsistent (prog_hllc : HLLC.Prog) {m : SymMode}
    {S S' : EnvState} (hS : S.WF) {Ω_c : State} (hsym_c : SymProjConsistent Ω_c S.Ω)
    {ρ_eval : HLLCEnv}
    (hid_eq : ∀ x, ρ_eval.lookup? (progVar x) = S.ρ.lookup? (progVar x))
    (hsym_eq : ∀ σ, ¬ S.Ω.FreshSym σ → ρ_eval.lookup? (symVar σ) = S.ρ.lookup? (symVar σ))
    {ops : List Operand} {vs : List Val} (heval : EvalArgsEnv m S ops vs S') :
    ∃ hvs, HLLC.StepEvalArgs prog_hllc 1 ((ops.map (translateOperand Ω_c)).map (fun e => e.substMany ρ_eval)) (.inr hvs) ∧
      List.Forall₂ (fun v hv => ∃ S_mid : EnvState, EvalVal S_mid.Ω S_mid.ρ v (some hv)) vs hvs := by
  induction heval with
  | nil => exact ⟨[], .nil 0, .nil⟩
  | @cons S₀ S₁ _ op _ v _ hhead _ ih =>
    obtain ⟨hv, hs_h, hev_h, hc₁⟩ := translateOperand_stepEval_of_symProjConsistent prog_hllc hS hsym_c hid_eq hsym_eq hhead
    obtain ⟨u_s, u_i, _, _⟩ := hhead.lookup?_unchanged hS.wf_Ω.allUniqueAbs
    obtain ⟨hvs, hs_t, hev_t⟩ := ih (hhead.preserves_wf hS) hc₁
      (fun x => (hid_eq x).trans (u_i (.var x)).symm)
      (fun σ hf₁ => (hsym_eq σ (mt (hhead.toEvalOp.freshSym_imp hS.wf_Ω.allUniqueAbs) hf₁)).trans
        (u_s σ (mt (hhead.toEvalOp.freshSym_imp hS.wf_Ω.allUniqueAbs) hf₁)).symm)
    exact ⟨hv :: hvs, .consVal hs_h hs_t, .cons ⟨S₁, hev_h⟩ hev_t⟩

private theorem CopyValEnv.preserves_semWF {prog_hllc : HLLC.Prog} {m : SymMode} {S : EnvState}
    {v v' : Val} {ρ' : HLLCEnv} (hS : S.SemWF prog_hllc) (hcopy : CopyValEnv m S v v' ρ') :
    (S.stepTo S.Ω ρ').SemWF prog_hllc := by
  induction hcopy with
  | scalar | sharedBorrow => exact hS
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hS
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ hS)
  | @sym S₀ _ σ' _ hv _ hfresh _ =>
    refine ⟨hS.wf.set_fresh_symVar hfresh hv, fun σ τ_s hc => ?_, fun A hA => ?_⟩
    · have hne : symVar σ ≠ symVar σ' := mt symVar_inj.mp fun he => hfresh (he ▸ State.containsSym_of_containsSymWithTy hc)
      obtain ⟨w, hlk, hty⟩ := hS.sym_wt σ τ_s hc
      exact ⟨w, by simp [hne, hlk], hty⟩
    · obtain ⟨f, hlk, hf⟩ := hS.abs_wt A hA
      exact ⟨f, by simp [(symVar_ne_backVar σ' A.absId).symm, hlk], hf⟩

private theorem CopyValEnv.out_sym_wt {prog_hllc : HLLC.Prog} {m : SymMode} {S : EnvState}
    {v v' : Val} {ρ' : HLLCEnv} (hS : S.SemWF prog_hllc) (hcopy : CopyValEnv m S v v' ρ')
    (hsym_in : ∀ σ τ_s, v.containsSymWithTy σ τ_s = Bool.true → S.Ω.containsSymWithTy σ τ_s) :
    ∀ σ τ_s, v'.containsSymWithTy σ τ_s = Bool.true →
      ∃ w, ρ'.lookup? (symVar σ) = some w ∧ HLLC.ValHasType [] w (eraseTySharp τ_s) := by
  induction hcopy with
  | scalar | sharedBorrow => intro _ _ hc; simp [Val.containsSymWithTy] at hc
  | sharedLoan _ ih => exact ih hS (fun σ' τ' h => hsym_in σ' τ' (by simpa [Val.containsSymWithTy] using h))
  | sumLeft _ ih =>
    intro σ τ_s hc
    exact ih hS (fun σ' τ' h => hsym_in σ' τ' (by simpa [Val.containsSymWithTy] using h)) σ τ_s
      (by simpa [Val.containsSymWithTy] using hc)
  | sumRight _ ih =>
    intro σ τ_s hc
    exact ih hS (fun σ' τ' h => hsym_in σ' τ' (by simpa [Val.containsSymWithTy] using h)) σ τ_s
      (by simpa [Val.containsSymWithTy] using hc)
  | pair hc₀ hc₁ hdisj ih₀ ih₁ =>
    intro σ τ_s hc
    simp only [Val.containsSymWithTy, Bool.or_eq_true] at hc
    rcases hc with hc_l | hc_r
    · obtain ⟨w, hlk, hty⟩ := ih₀ hS (fun σ' τ' h => hsym_in σ' τ' (by simp [Val.containsSymWithTy, h])) σ τ_s hc_l
      exact ⟨w, (hc₁.lookup?_symVar_unchanged_of_not_in_out (hdisj σ (Val.containsSym_of_containsSymWithTy hc_l))).trans hlk, hty⟩
    · exact ih₁ (hc₀.preserves_semWF hS) (fun σ' τ' h => hsym_in σ' τ' (by simp [Val.containsSymWithTy, h])) σ τ_s hc_r
  | @sym S₀ σ₀ σ' τ hv _ _ hlk =>
    intro σ τ_s hc
    simp only [Val.containsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
    obtain ⟨w, hlk_w, hty⟩ := hS.sym_wt σ₀ τ (hsym_in σ₀ τ (by simp [Val.containsSymWithTy]))
    rw [hlk] at hlk_w; injection hlk_w with he; subst he
    exact ⟨hv, by simp, hty⟩

theorem EvalOpEnv.preserves_semWF_and_out_wt {prog_hllc : HLLC.Prog} {m : SymMode}
    {S S' : EnvState} {op : Operand} {v : Val}
    (hS : S.SemWF prog_hllc) (heval : EvalOpEnv m S op v S') :
    S'.SemWF prog_hllc ∧
      ∀ σ τ_s, v.containsSymWithTy σ τ_s = Bool.true →
        ∃ w, S'.ρ.lookup? (symVar σ) = some w ∧ HLLC.ValHasType [] w (eraseTySharp τ_s) := by
  induction heval with
  | @move S₀ Ω' p h v_m hres hlook hvalid hupd hsize =>
    have hm_ev := EvalOpEnv.move hres hlook hvalid hupd hsize (m := m)
    refine ⟨⟨hm_ev.preserves_wf hS.wf, fun σ τ_s hc => ?_, fun A hA => ?_⟩,
      fun σ τ_s hc => hS.sym_wt σ τ_s (State.containsSymWithTy_of_lookup hlook hc)⟩
    · rcases State.containsSymWithTy_of_update hlook hupd hc with h₀ | hbot
      · exact hS.sym_wt σ τ_s h₀
      · simp [Val.containsSymWithTy] at hbot
    · rw [hm_ev.toEvalOp.abs_eq hS.wf.wf_Ω.allUniqueAbs] at hA; exact hS.abs_wt A hA
  | copy hread hcopy =>
    cases hread with | mk hres hlook =>
      exact ⟨hcopy.preserves_semWF hS, hcopy.out_sym_wt hS fun _ _ hc => State.containsSymWithTy_of_lookup hlook hc⟩
  | const _ => exact ⟨hS, fun _ _ hc => by simp [Val.containsSymWithTy] at hc⟩
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨hS', hout⟩ := ih hS
    exact ⟨hS', fun σ τ_s hc => hout σ τ_s (by simpa [Val.containsSymWithTy] using hc)⟩
  | @pair _ S₁ S₂ _ _ v₀ v₁ h₀ h₁ hdisj ih₀ ih₁ =>
    obtain ⟨hS₁, out₀⟩ := ih₀ hS
    obtain ⟨hS₂, out₁⟩ := ih₁ hS₁
    obtain ⟨u₁_s, _, _, u₁_n⟩ := h₁.lookup?_unchanged hS₁.wf.wf_Ω.allUniqueAbs
    refine ⟨hS₂, fun σ τ_s hc => ?_⟩
    simp only [Val.containsSymWithTy, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · obtain ⟨w, hlk, hty⟩ := out₀ σ τ_s hc₀
      have hs := Val.containsSym_of_containsSymWithTy hc₀
      have hlk₂ : S₂.ρ.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ) := by
        by_cases hf₁ : S₁.Ω.FreshSym σ
        · exact u₁_n σ (hdisj σ hs fun id u hg => Bool.eq_false_iff.mpr fun hc' => hf₁ (.inl ⟨id, u, hg, hc'⟩))
        · exact u₁_s σ hf₁
      exact ⟨w, hlk₂.trans hlk, hty⟩
    · exact out₁ σ τ_s hc₁

theorem CopyValEnv.rho_eq_of_lit {m : SymMode} {S : EnvState} {v : Val} {l : Lit} {ρ' : HLLCEnv}
    (hcopy : CopyValEnv m S v (.lit l) ρ') : ρ' = S.ρ := by
  generalize hw : Val.lit l = v' at hcopy
  induction hcopy with
  | scalar => rfl
  | sharedLoan _ ih => exact ih hw
  | sharedBorrow | sumLeft | sumRight | pair | sym => cases hw

theorem EvalOpEnv.rho_eq_of_lit {m : SymMode} {S S' : EnvState} {op : Operand} {l : Lit}
    (heval : EvalOpEnv m S op (.lit l) S') : S'.ρ = S.ρ := by
  generalize hw : Val.lit l = v at heval
  cases heval with
  | move _ _ _ _ _ | const _ => rfl
  | copy _ hc => subst hw; exact hc.rho_eq_of_lit
  | sumLeft | sumRight | pair => cases hw

theorem EvalRvalEnv.freshSym_imp {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hrv : EvalRvalEnv m S rv v S') (hall : S.Ω.AllUniqueAbs) {σ : SymId}
    (hf : S.Ω.FreshSym σ) : S'.Ω.FreshSym σ := by
  cases hrv with
  | op h | unOpNeg h | unOpNot h | unOpNegSym _ h _ | unOpNotSym _ h _ =>
    exact h.toEvalOp.freshSym_imp hall hf
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    exact h₁.toEvalOp.freshSym_imp (h₀.toEvalOp.preserves_allUniqueAbs hall) (h₀.toEvalOp.freshSym_imp hall hf)
  | mutBorrow _ _ _ _ hupd _ _ =>
    intro hc; rcases EnvState.containsSym_of_update hupd hc with hv | h₀
    · simp [Val.containsSym] at hv
    · exact hf h₀
  | sharedBorrow _ hlook _ hloan hupd _ | reservedBorrow _ hlook _ hloan hupd =>
    intro hc; rcases EnvState.containsSym_of_update hupd hc with hv | h₀
    · rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hf (EnvState.containsSym_of_lookup hlook hv)
      · exact hf (EnvState.containsSym_of_lookup hlook (by simpa [Val.containsSym] using hv))
    · exact hf h₀

theorem EvalRvalEnv.lookup?_unchanged {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (hrv : EvalRvalEnv m S rv v S') (hall : S.Ω.AllUniqueAbs) :
    (∀ σ, ¬ S'.Ω.FreshSym σ → S'.ρ.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) ∧
    (∀ id, S'.ρ.lookup? (identToHLLC id) = S.ρ.lookup? (identToHLLC id)) ∧
    (∀ a, S'.ρ.lookup? (backVar a) = S.ρ.lookup? (backVar a)) := by
  cases hrv with
  | op h | unOpNeg h | unOpNot h =>
    obtain ⟨s, i, b, _⟩ := h.lookup?_unchanged hall
    exact ⟨fun σ hf' => s σ (mt (h.toEvalOp.freshSym_imp hall) hf'), i, b⟩
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    have hall₁ := h₀.toEvalOp.preserves_allUniqueAbs hall
    obtain ⟨s₀, i₀, b₀, _⟩ := h₀.lookup?_unchanged hall
    obtain ⟨s₁, i₁, b₁, _⟩ := h₁.lookup?_unchanged hall₁
    refine ⟨fun σ hf₂ => ?_, fun id => (i₁ id).trans (i₀ id), fun a => (b₁ a).trans (b₀ a)⟩
    have hf₁ := mt (h₁.toEvalOp.freshSym_imp hall₁) hf₂
    exact (s₁ σ hf₁).trans (s₀ σ (mt (h₀.toEvalOp.freshSym_imp hall) hf₁))
  | @unOpNegSym S₁ _ _ σ' _ h hfr | @unOpNotSym S₁ _ _ σ' _ h hfr =>
    obtain ⟨s₀, i₀, b₀, _⟩ := h.lookup?_unchanged hall
    refine ⟨fun σ hf₁ => ?_,
      fun id => by simp [EnvState.stepTo, identToHLLC_ne_symVar id σ', i₀ id],
      fun a => by simp [EnvState.stepTo, (symVar_ne_backVar σ' a).symm, b₀ a]⟩
    have hne : symVar σ ≠ symVar σ' := mt symVar_inj.mp fun he => hf₁ (he ▸ hfr)
    simp [EnvState.stepTo, hne, s₀ σ (mt (h.toEvalOp.freshSym_imp hall) hf₁)]
  | @binOpArithSym S₁ S₂ _ _ _ _ _ σ' _ _ _ _ h₀ h₁ _ _ _ hfr _ _
  | @binOpCmpSym S₁ S₂ _ _ _ _ _ σ' _ _ _ _ h₀ h₁ _ _ _ hfr _ _ =>
    have hall₁ := h₀.toEvalOp.preserves_allUniqueAbs hall
    obtain ⟨s₀, i₀, b₀, _⟩ := h₀.lookup?_unchanged hall
    obtain ⟨s₁, i₁, b₁, _⟩ := h₁.lookup?_unchanged hall₁
    refine ⟨fun σ hf₂ => ?_,
      fun id => by simp [EnvState.stepTo, identToHLLC_ne_symVar id σ', i₁ id, i₀ id],
      fun a => by simp [EnvState.stepTo, (symVar_ne_backVar σ' a).symm, b₁ a, b₀ a]⟩
    have hf₁ := mt (h₁.toEvalOp.freshSym_imp hall₁) hf₂
    have hne : symVar σ ≠ symVar σ' := mt symVar_inj.mp fun he => hf₂ (he ▸ hfr)
    simp [EnvState.stepTo, hne, s₁ σ hf₁, s₀ σ (mt (h₀.toEvalOp.freshSym_imp hall) hf₁)]
  | mutBorrow _ _ _ _ _ _ _ | sharedBorrow _ _ _ _ _ _ | reservedBorrow _ _ _ _ _ =>
    exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem int_of_isIntOrSymInt_wt {Ω : State} {ρ : HLLCEnv} {v : Val} {hv : HLLC.Val}
    (hint : v.isIntOrSymInt = Bool.true) (hev : EvalVal Ω ρ v (some hv))
    (hout : ∀ σ τ_s, v.containsSymWithTy σ τ_s = Bool.true →
      ∃ w, ρ.lookup? (symVar σ) = some w ∧ HLLC.ValHasType [] w (eraseTySharp τ_s)) :
    ∃ n : Int, hv = .lit (.int n) := by
  cases v with
  | lit l =>
    cases l <;> simp [Val.isIntOrSymInt] at hint
    cases hev; exact ⟨_, rfl⟩
  | sym σ τ =>
    cases τ <;> simp [Val.isIntOrSymInt] at hint
    obtain ⟨w, hlk, hty⟩ := hout σ .int (by simp [Val.containsSymWithTy])
    cases hty with | litInt n =>
    generalize hso : (some hv : Option HLLC.Val) = out at hev
    cases hev; rw [hlk] at hso; injection hso with he; exact ⟨n, he⟩
  | _ => simp [Val.isIntOrSymInt] at hint

private theorem translateRval_two_ops (prog_hllc : HLLC.Prog) {m : SymMode} {S₀ S₁ S₂ : EnvState}
    (hS₀ : S₀.WF) {Ω_c : State} (hsym_c : SymProjConsistent Ω_c S₀.Ω) {ρ_eval : HLLCEnv}
    (hid_eq : ∀ x, ρ_eval.lookup? (progVar x) = S₀.ρ.lookup? (progVar x))
    (hsym_eq : ∀ σ, ¬ S₀.Ω.FreshSym σ → ρ_eval.lookup? (symVar σ) = S₀.ρ.lookup? (symVar σ))
    {o₀ o₁ : Operand} {v₀ v₁ : Val} (h₀ : EvalOpEnv m S₀ o₀ v₀ S₁) (h₁ : EvalOpEnv m S₁ o₁ v₁ S₂) :
    ∃ hv₀ hv₁, HLLC.StepEval prog_hllc 1 ((translateOperand Ω_c o₀).substMany ρ_eval) (.val hv₀) ∧
      HLLC.StepEval prog_hllc 1 ((translateOperand Ω_c o₁).substMany ρ_eval) (.val hv₁) ∧
      EvalVal S₁.Ω S₁.ρ v₀ (some hv₀) ∧ EvalVal S₂.Ω S₂.ρ v₁ (some hv₁) ∧ SymProjConsistent Ω_c S₂.Ω := by
  obtain ⟨hv₀, hs₀, hev₀, hc₁⟩ := translateOperand_stepEval_of_symProjConsistent prog_hllc hS₀ hsym_c hid_eq hsym_eq h₀
  obtain ⟨u₀_s, u₀_i, _, _⟩ := h₀.lookup?_unchanged hS₀.wf_Ω.allUniqueAbs
  obtain ⟨hv₁, hs₁, hev₁, hc₂⟩ := translateOperand_stepEval_of_symProjConsistent prog_hllc (h₀.preserves_wf hS₀) hc₁
    (fun x => (hid_eq x).trans (u₀_i (.var x)).symm)
    (fun σ hf₁ => (hsym_eq σ (mt (h₀.toEvalOp.freshSym_imp hS₀.wf_Ω.allUniqueAbs) hf₁)).trans
      (u₀_s σ (mt (h₀.toEvalOp.freshSym_imp hS₀.wf_Ω.allUniqueAbs) hf₁)).symm) h₁
  exact ⟨hv₀, hv₁, hs₀, hs₁, hev₀, hev₁, hc₂⟩

private theorem sharedBorrowStep_eval_and_sym {S : EnvState} (hS : S.WF) {Ω_c Ω' : State}
    (hsym_c : SymProjConsistent Ω_c S.Ω) {k_b : Cap} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
    (hres : ResolvePlace S.Ω k_b p h) (hlook : S.Ω.lookup h = some v) (hvalid : v.canTakeImmBor = Bool.true)
    (hloan : SharedLoanStepEnv S v v' ℓ) (hupd : S.Ω.update h v' = some Ω')
    {hv : HLLC.Val} (hev₀ : EvalVal S.Ω S.ρ v (some hv)) :
    ∃ w, Ω'.findSharedLoanVal? ℓ = some w ∧ EvalVal Ω' S.ρ w (some hv) ∧ SymProjConsistent Ω_c Ω' := by
  have huniq := hS.wf_Ω.allUniqueAbs.uniqueAbsIn h
  have hnb : v.notBotOrLoanMut = Bool.true := by
    have := Val.hasNoBotLoanMutIgnored_of_canTakeImmBor hvalid
    cases v <;> simp_all [Val.hasNoBotLoanMutIgnored, Val.notBotOrLoanMut]
  rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨hnot, hfresh, rfl⟩
  · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd; injection hupd with he; subst he
    cases hev₀ with | loanShr _ hw =>
    exact ⟨v'', State.findSharedLoanVal?_of_lookup_loanShr (hS.uniqueLoanShr ℓ) hlook huniq, hw, hsym_c⟩
  · have hS' := (StateRelEnv.freshSharedLoan hlook hfresh hupd (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl) huniq
      (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook)
        (by rintro ℓ₀ w rfl; exact hnot ℓ₀ w rfl)) hvalid).preserves_wf hS
    have hshr := SharedLoansEvalPreserved.of_hole_update_sub (ρ₂ := S.ρ) hS hS'.uniqueLoanShr hlook hupd huniq
      (fun _ _ => rfl) (fun ℓ' z₁ hbor hfu => by
        have hne : ℓ ≠ ℓ' := fun he => by
          subst he; exact hfresh (State.containsLoan_of_containsBorrowShrRes hbor)
        simp [Val.findSharedLoan?, beq_false_of_ne hne, hfu])
      (.inr fun _ _ hev₂ => .loanShr ℓ hev₂)
    exact ⟨v, State.findSharedLoanVal?_of_lookup_loanShr (hS'.uniqueLoanShr ℓ) (State.lookup_of_update hupd)
      (hS'.wf_Ω.allUniqueAbs.uniqueAbsIn h),
      hev₀.frame (S₂ := { Ω := Ω', ρ := S.ρ }) (fun _ _ => rfl) (fun _ hb => containsBorrowShrRes_of_lookup hlook hb) hshr,
      SymProjConsistent.of_wrapLoanShr hsym_c hfresh hlook hnb hupd⟩

theorem translateRval_stepEval_of_symProjConsistent (prog_hllc : HLLC.Prog) {m : SymMode}
    {S S' : EnvState} (hS : S.SemWF prog_hllc) {Ω_c : State} (hsym_c : SymProjConsistent Ω_c S.Ω)
    {ρ_eval : HLLCEnv}
    (hid_eq : ∀ x, ρ_eval.lookup? (progVar x) = S.ρ.lookup? (progVar x))
    (hsym_eq : ∀ σ, ¬ S.Ω.FreshSym σ → ρ_eval.lookup? (symVar σ) = S.ρ.lookup? (symVar σ))
    {rv : Rval} {v : Val} (hrv : EvalRvalEnv m S rv v S') :
    ∃ hv, HLLC.StepEval prog_hllc 1 ((translateRval Ω_c rv).substMany ρ_eval) (.val hv) ∧
      EvalVal S'.Ω S'.ρ v (some hv) ∧ SymProjConsistent Ω_c S'.Ω := by
  cases hrv with
  | op heval => exact translateOperand_stepEval_of_symProjConsistent prog_hllc hS.wf hsym_c hid_eq hsym_eq heval
  | unOpNeg heval =>
    obtain ⟨hv, hs, hev, hc⟩ := translateOperand_stepEval_of_symProjConsistent prog_hllc hS.wf hsym_c hid_eq hsym_eq heval
    cases hev; exact ⟨_, by dsimp [translateRval]; rw [Expr.substMany_unop]; exact .unopVal hs rfl, .lit _, hc⟩
  | unOpNot heval =>
    obtain ⟨hv, hs, hev, hc⟩ := translateOperand_stepEval_of_symProjConsistent prog_hllc hS.wf hsym_c hid_eq hsym_eq heval
    cases hev; exact ⟨_, by dsimp [translateRval]; rw [Expr.substMany_unop]; exact .unopVal hs rfl, .lit _, hc⟩
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    obtain ⟨_, _, hs₀, hs₁, hev₀, hev₁, hc⟩ := translateRval_two_ops prog_hllc hS.wf hsym_c hid_eq hsym_eq h₀ h₁
    cases hev₀; cases hev₁
    exact ⟨_, by dsimp [translateRval]; rw [Expr.substMany_binop]; exact .binopVal hs₀ hs₁ rfl, .lit _, hc⟩
  | @unOpNegSym S₁ _ σ σ' _ heval _ =>
    obtain ⟨hv, hs, hev, hc⟩ := translateOperand_stepEval_of_symProjConsistent prog_hllc hS.wf hsym_c hid_eq hsym_eq heval
    obtain ⟨n, rfl⟩ := int_of_isIntOrSymInt_wt rfl hev (heval.preserves_semWF_and_out_wt hS).2
    generalize hso : (some (HLLC.Val.lit (.int n)) : Option HLLC.Val) = out at hev; cases hev
    exact ⟨.lit (.int (-n)), by dsimp [translateRval]; rw [Expr.substMany_unop]; exact .unopVal hs rfl,
      by dsimp [EnvState.stepTo]; rw [hso.symm]; dsimp [HLLC.evalUnOp]; rw [← (by simp : (S₁.ρ.set (symVar σ') (.lit (.int (-n)))).lookup? (symVar σ') = some (.lit (.int (-n))))]; exact .sym σ' .int, hc⟩
  | @unOpNotSym S₁ _ σ σ' _ heval _ =>
    obtain ⟨hv, hs, hev, hc⟩ := translateOperand_stepEval_of_symProjConsistent prog_hllc hS.wf hsym_c hid_eq hsym_eq heval
    obtain ⟨w, hlk, hty⟩ := (heval.preserves_semWF_and_out_wt hS).2 σ .bool (by simp [Val.containsSymWithTy])
    cases hty with | litBool b =>
    generalize hso : (some hv : Option HLLC.Val) = out at hev; cases hev; rw [hlk] at hso; injection hso with he; subst he
    exact ⟨.lit (.bool (!b)), by dsimp [translateRval]; rw [Expr.substMany_unop]; exact .unopVal hs rfl,
      by dsimp [EnvState.stepTo]; rw [hlk]; dsimp [HLLC.evalUnOp]; rw [← (by simp : (S₁.ρ.set (symVar σ') (.lit (.bool (!b)))).lookup? (symVar σ') = some (.lit (.bool (!b))))]; exact .sym σ' .bool, hc⟩
  | @binOpArithSym S₁ S₂ bop _ _ _ _ σ' _ _ _ hbop h₀ h₁ hv₀_i hv₁_i _ _ hev₀_r hev₁_r =>
    obtain ⟨_, _, hs₀, hs₁, hev₀, hev₁, hc⟩ := translateRval_two_ops prog_hllc hS.wf hsym_c hid_eq hsym_eq h₀ h₁
    obtain ⟨hS₁, out₀⟩ := h₀.preserves_semWF_and_out_wt hS
    obtain ⟨n₀, rfl⟩ := int_of_isIntOrSymInt_wt hv₀_i hev₀ out₀
    obtain ⟨n₁, rfl⟩ := int_of_isIntOrSymInt_wt hv₁_i hev₁ (h₁.preserves_semWF_and_out_wt hS₁).2
    cases hev₀_r.det hev₀; cases hev₁_r.det hev₁
    let hv_out : HLLC.Val := match bop with
      | .add => .lit (.int (n₀ + n₁)) | .sub => .lit (.int (n₀ - n₁)) | _ => .lit (.int (n₀ * n₁))
    have hlk : (S₂.ρ.set (symVar σ') hv_out).lookup? (symVar σ') = some hv_out := by simp
    refine ⟨hv_out, ?_, ?_, hc⟩
    · rcases hbop with rfl | rfl | rfl <;>
        (dsimp [hv_out, translateRval]; rw [Expr.substMany_binop]; exact .binopVal hs₀ hs₁ rfl)
    · rcases hbop with rfl | rfl | rfl <;>
        (dsimp [hv_out, EnvState.stepTo, translateBinOp, HLLC.evalBinOp] at hlk ⊢
         rw [← hlk]; exact .sym σ' .int)
  | @binOpCmpSym S₁ S₂ bop _ _ _ _ σ' _ _ _ hbop h₀ h₁ hv₀_i hv₁_i _ _ hev₀_r hev₁_r =>
    obtain ⟨_, _, hs₀, hs₁, hev₀, hev₁, hc⟩ := translateRval_two_ops prog_hllc hS.wf hsym_c hid_eq hsym_eq h₀ h₁
    obtain ⟨hS₁, out₀⟩ := h₀.preserves_semWF_and_out_wt hS
    obtain ⟨n₀, rfl⟩ := int_of_isIntOrSymInt_wt hv₀_i hev₀ out₀
    obtain ⟨n₁, rfl⟩ := int_of_isIntOrSymInt_wt hv₁_i hev₁ (h₁.preserves_semWF_and_out_wt hS₁).2
    cases hev₀_r.det hev₀; cases hev₁_r.det hev₁
    let hv_out : HLLC.Val := match bop with
      | .le => .lit (.bool (decide (n₀ ≤ n₁))) | _ => .lit (.bool (decide (n₀ = n₁)))
    have hlk : (S₂.ρ.set (symVar σ') hv_out).lookup? (symVar σ') = some hv_out := by simp
    refine ⟨hv_out, ?_, ?_, hc⟩
    · rcases hbop with rfl | rfl <;>
        (dsimp [hv_out, translateRval]; rw [Expr.substMany_binop]; exact .binopVal hs₀ hs₁ rfl)
    · rcases hbop with rfl | rfl <;>
        (dsimp [hv_out, EnvState.stepTo, translateBinOp, HLLC.evalBinOp] at hlk ⊢
         rw [← hlk]; exact .sym σ' .bool)
  | @mutBorrow Ω' p h v₀ ℓ τ hres hlook hvalid _ hupd hsize _ =>
    have hnd := Val.hasNoBotLoanMutIgnored_of_canTakeImmBor (Val.canTakeImmBor_of_canTakeMutBor hvalid)
    have hnb : v₀.notBotOrLoanMut = Bool.true := by cases v₀ <;> simp_all [Val.hasNoBotLoanMutIgnored, Val.notBotOrLoanMut]
    obtain ⟨hv, hs, hhv⟩ := translatePlace_stepEval_of_symProjConsistent prog_hllc hS.wf hsym_c hid_eq hsym_eq hres hlook hnb
    have hev₀ := evalVal_of_evalValWithPrev_noDead (hhv.1 (hres.insideAbs_false_of_ne_imm (by decide))).2 hnd
    have hc := Val.canEndMutBor_of_canTakeMutBor hvalid
    have hf_eq : ∀ ℓ', Ω'.findSharedLoanVal? ℓ' = S.Ω.findSharedLoanVal? ℓ' := fun ℓ' =>
      update_preserves_findSharedLoanVal?_of_find_eq hS.wf.wf_Ω.allUniqueAbs hS.wf.uniqueLoanShr
        (hres.insideSharedValue_false_of_ne_imm (by decide)) hlook hupd (Nat.zero_le _)
        (by rw [Val.findSharedLoan?_eq_none_iff.mpr rfl, Val.findSharedLoan?_eq_none_iff.mpr
          (Val.countLoanShr_eq_zero_of_containsLoanShr_false (Val.containsLoanShr_false_of_canEndMutBor ℓ' hc))])
    exact ⟨hv, hs, .borrowMut ℓ (hev₀.congr_findSharedLoanVal?_eq hf_eq),
      SymProjConsistent.of_mutBorrow hsym_c hres hlook hupd hsize⟩
  | @sharedBorrow _ _ h v₀ _ ℓ hres hlook hvalid hloan hupd _ =>
    have hnd := Val.hasNoBotLoanMutIgnored_of_canTakeImmBor hvalid
    have hnb : v₀.notBotOrLoanMut = Bool.true := by cases v₀ <;> simp_all [Val.hasNoBotLoanMutIgnored, Val.notBotOrLoanMut]
    obtain ⟨hv, hs, hhv⟩ := translatePlace_stepEval_of_symProjConsistent prog_hllc hS.wf hsym_c hid_eq hsym_eq hres hlook hnb
    have hev₀ : EvalVal S.Ω S.ρ v₀ (some hv) := by
      cases ha : h.insideAbs with
      | false => exact evalVal_of_evalValWithPrev_noDead (hhv.1 ha).2 hnd
      | true => exact hhv.2 ha
    obtain ⟨w, hf, hw, hc⟩ := sharedBorrowStep_eval_and_sym hS.wf hsym_c hres hlook hvalid hloan hupd hev₀
    exact ⟨hv, hs, .borrowShr v₀.ty hf hw, hc⟩
  | @reservedBorrow _ _ h v₀ _ ℓ hres hlook hvalid hloan hupd =>
    have hnd := Val.hasNoBotLoanMutIgnored_of_canTakeImmBor hvalid
    have hnb : v₀.notBotOrLoanMut = Bool.true := by cases v₀ <;> simp_all [Val.hasNoBotLoanMutIgnored, Val.notBotOrLoanMut]
    obtain ⟨hv, hs, hhv⟩ := translatePlace_stepEval_of_symProjConsistent prog_hllc hS.wf hsym_c hid_eq hsym_eq hres hlook hnb
    have hev₀ : EvalVal S.Ω S.ρ v₀ (some hv) := by
      cases ha : h.insideAbs with
      | false => exact evalVal_of_evalValWithPrev_noDead (hhv.1 ha).2 hnd
      | true => exact hhv.2 ha
    obtain ⟨w, hf, hw, hc⟩ := sharedBorrowStep_eval_and_sym hS.wf hsym_c hres hlook hvalid hloan hupd hev₀
    exact ⟨hv, hs, .borrowRes v₀.ty hf hw, hc⟩

/-! ## 3. Exact Step Equivalence (`ExactStepEquiv`), `translatePlaceUpdate`, and Statement Bridges -/

abbrev ExactStepEquiv (prog : HLLC.Prog) (e₀ e₁ : HLLC.Expr) : Prop :=
  (∀ m res, res ≠ .div → HLLC.StepEval prog m e₀ res → ∃ m', HLLC.StepEval prog m' e₁ res) ∧
  (∀ m res, res ≠ .div → HLLC.StepEval prog m e₁ res → ∃ m', HLLC.StepEval prog m' e₀ res)

theorem ExactStepEquiv.refl (prog : HLLC.Prog) (e : HLLC.Expr) : ExactStepEquiv prog e e :=
  ⟨fun m _ _ h => ⟨m, h⟩, fun m _ _ h => ⟨m, h⟩⟩

theorem ExactStepEquiv.of_eq {prog : HLLC.Prog} {e₀ e₁ : HLLC.Expr} (h : e₀ = e₁) :
    ExactStepEquiv prog e₀ e₁ := h ▸ ExactStepEquiv.refl prog e₀

theorem ExactStepEquiv.symm {prog e₀ e₁} (h : ExactStepEquiv prog e₀ e₁) :
    ExactStepEquiv prog e₁ e₀ := ⟨h.2, h.1⟩

theorem ExactStepEquiv.trans {prog e₀ e₁ e₂}
    (h₀ : ExactStepEquiv prog e₀ e₁) (h₁ : ExactStepEquiv prog e₁ e₂) :
    ExactStepEquiv prog e₀ e₂ :=
  ⟨fun m r hne hs => let ⟨m', hs'⟩ := h₀.1 m r hne hs; h₁.1 m' r hne hs',
   fun m r hne hs => let ⟨m', hs'⟩ := h₁.2 m r hne hs; h₀.2 m' r hne hs'⟩

theorem ExactStepEquiv.to_evalEquiv {prog e₀ e₁} (h : ExactStepEquiv prog e₀ e₁) :
    EvalEquiv prog e₀ e₁ :=
  ⟨fun m r hne hs => let ⟨m', hs'⟩ := h.1 m r hne hs; ⟨m', r, hs', .refl hne⟩,
   fun m r hne hs => let ⟨m', hs'⟩ := h.2 m r hne hs; ⟨m', r, hs', .refl hne⟩⟩

theorem ExactStepEquiv.letIn_of_stepEval_val {prog : HLLC.Prog} {m₀ : Nat}
    {x : Var} {e₁ k : HLLC.Expr} {hv : HLLC.Val}
    (he₁ : HLLC.StepEval prog m₀ e₁ (.val hv)) :
    ExactStepEquiv prog (.letIn x e₁ k) (k.subst x hv) := by
  refine ⟨fun m res hne hev => ?_, fun m res hne hev => ?_⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | letVal he₁' he₂ =>
      injection stepEval_det_nondiv he₁' he₁ nofun nofun with hv_eq; subst hv_eq; exact ⟨_, he₂⟩
    | letAbort he₁' habort =>
      have heq := stepEval_det_nondiv he₁' he₁ hne nofun; subst heq; cases habort
  · exact ⟨(m₀ + m) + 1, .letVal
      (by simpa [Nat.add_assoc] using HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ (m + 1)) he₁ nofun)
      (by simpa [Nat.add_assoc] using HLLC.StepEval.mono_fuel (by omega : m ≤ m₀ + m + 1) hev hne)⟩

theorem ExactStepEquiv.substMany_letIn_of_stepEval_val {prog : HLLC.Prog} {m₀ : Nat}
    {x : Var} {e₁ k : HLLC.Expr} {ρ : HLLCEnv} {hv : HLLC.Val}
    (he₁ : HLLC.StepEval prog m₀ (e₁.substMany ρ) (.val hv)) :
    ExactStepEquiv prog ((HLLC.Expr.letIn x e₁ k).substMany ρ) (k.substMany (ρ.set x hv)) := by
  rw [Expr.substMany_letIn, ← Expr.subst_substMany_erase]
  exact ExactStepEquiv.letIn_of_stepEval_val he₁

theorem ExactStepEquiv.ite_true_of_stepEval {prog : HLLC.Prog} {m₀ : Nat}
    {ec et ee : HLLC.Expr} (hc : HLLC.StepEval prog m₀ ec (.val (.lit (.bool Bool.true)))) :
    ExactStepEquiv prog (.ite ec et ee) et := by
  refine ⟨fun m res hne hev => ?_, fun m res hne hev => ?_⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | iteTrue _ ht => exact ⟨_, ht⟩
    | iteFalse hc' _ => nomatch stepEval_det_nondiv hc' hc nofun nofun
    | iteAbort hc' hab => have heq := stepEval_det_nondiv hc' hc hne nofun; subst heq; cases hab
  · exact ⟨(m₀ + m) + 1, .iteTrue
      (by simpa [Nat.add_assoc] using HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ (m + 1)) hc nofun)
      (by simpa [Nat.add_assoc] using HLLC.StepEval.mono_fuel (by omega : m ≤ m₀ + m + 1) hev hne)⟩

theorem ExactStepEquiv.ite_false_of_stepEval {prog : HLLC.Prog} {m₀ : Nat}
    {ec et ee : HLLC.Expr} (hc : HLLC.StepEval prog m₀ ec (.val (.lit (.bool Bool.false)))) :
    ExactStepEquiv prog (.ite ec et ee) ee := by
  refine ⟨fun m res hne hev => ?_, fun m res hne hev => ?_⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | iteTrue hc' _ => nomatch stepEval_det_nondiv hc' hc nofun nofun
    | iteFalse _ he => exact ⟨_, he⟩
    | iteAbort hc' hab => have heq := stepEval_det_nondiv hc' hc hne nofun; subst heq; cases hab
  · exact ⟨(m₀ + m) + 1, .iteFalse
      (by simpa [Nat.add_assoc] using HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ (m + 1)) hc nofun)
      (by simpa [Nat.add_assoc] using HLLC.StepEval.mono_fuel (by omega : m ≤ m₀ + m + 1) hev hne)⟩

theorem ExactStepEquiv.substMany_matchInl_of_stepEval {prog : HLLC.Prog} {m₀ : Nat}
    {es e₀ e₁ : HLLC.Expr} {x₀ x₁ : Var} {ρ : HLLCEnv} {hv₀ : HLLC.Val}
    (hs : HLLC.StepEval prog m₀ (es.substMany ρ) (.val (.inl hv₀))) :
    ExactStepEquiv prog ((HLLC.Expr.matchSum es x₀ e₀ x₁ e₁).substMany ρ) (e₀.substMany (ρ.set x₀ hv₀)) := by
  rw [Expr.substMany_matchSum, ← Expr.subst_substMany_erase]
  refine ⟨fun m res hne hev => ?_, fun m res hne hev => ?_⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | matchInl hs' hb =>
      injection stepEval_det_nondiv hs' hs nofun nofun with h1; injection h1 with h2
      subst h2; exact ⟨_, hb⟩
    | matchInr hs' _ => nomatch stepEval_det_nondiv hs' hs nofun nofun
    | matchAbort hs' hab => have heq := stepEval_det_nondiv hs' hs hne nofun; subst heq; cases hab
  · exact ⟨(m₀ + m) + 1, .matchInl
      (by simpa [Nat.add_assoc] using HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ (m + 1)) hs nofun)
      (by simpa [Nat.add_assoc] using HLLC.StepEval.mono_fuel (by omega : m ≤ m₀ + m + 1) hev hne)⟩

theorem ExactStepEquiv.substMany_matchInr_of_stepEval {prog : HLLC.Prog} {m₀ : Nat}
    {es e₀ e₁ : HLLC.Expr} {x₀ x₁ : Var} {ρ : HLLCEnv} {hv₁ : HLLC.Val}
    (hs : HLLC.StepEval prog m₀ (es.substMany ρ) (.val (.inr hv₁))) :
    ExactStepEquiv prog ((HLLC.Expr.matchSum es x₀ e₀ x₁ e₁).substMany ρ) (e₁.substMany (ρ.set x₁ hv₁)) := by
  rw [Expr.substMany_matchSum, ← Expr.subst_substMany_erase]
  refine ⟨fun m res hne hev => ?_, fun m res hne hev => ?_⟩
  · cases hev with
    | zero => exact False.elim (hne rfl)
    | matchInl hs' _ => nomatch stepEval_det_nondiv hs' hs nofun nofun
    | matchInr hs' hb =>
      injection stepEval_det_nondiv hs' hs nofun nofun with h1; injection h1 with h2
      subst h2; exact ⟨_, hb⟩
    | matchAbort hs' hab => have heq := stepEval_det_nondiv hs' hs hne nofun; subst heq; cases hab
  · exact ⟨(m₀ + m) + 1, .matchInr
      (by simpa [Nat.add_assoc] using HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ (m + 1)) hs nofun)
      (by simpa [Nat.add_assoc] using HLLC.StepEval.mono_fuel (by omega : m ≤ m₀ + m + 1) hev hne)⟩

theorem ExactStepEquiv.substMany_bindValSyms {prog : HLLC.Prog} {v : Val} {hv : HLLC.Val}
    {m₀ : Nat} {e k : HLLC.Expr} {ρ : HLLCEnv}
    (he : HLLC.StepEval prog m₀ (e.substMany ρ) (.val hv))
    (hshape : ValLiveAgree v hv hv)
    (hno_sym : ∀ σ ∈ v.allSyms, e.hasVar (symVar σ) = Bool.false) :
    ExactStepEquiv prog ((bindValSyms v e k).substMany ρ) (k.substMany (bindValSymsEnv v hv ρ)) := by
  induction v generalizing hv m₀ e k ρ with
  | sym σ _ => dsimp [bindValSyms, bindValSymsEnv]; exact ExactStepEquiv.substMany_letIn_of_stepEval_val he
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hshape with | @pair _ _ hv₀ hv₁ _ _ hs₀ hs₁ =>
    dsimp [bindValSyms, bindValSymsEnv]
    have he₀ : HLLC.StepEval prog (m₀ + 1) (((HLLC.Expr.fst e).substMany ρ)) (.val hv₀) := by
      rw [Expr.substMany_fst]; exact .fstVal (HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ 1) he nofun)
    have h_step₀ := ih₀ he₀ hs₀ (fun σ h => hno_sym σ (by simp [Val.allSyms, h])) (k := bindValSyms v₁ (.snd e) k)
    let ρ₀ := bindValSymsEnv v₀ hv₀ ρ
    have he_eq : e.substMany ρ₀ = e.substMany ρ :=
      Expr.substMany_congr_lookup fun y hy => lookup?_bindValSymsEnv_of_not_mem_allSyms v₀ hv₀ ρ fun σ hσ heq => by
        subst heq; rw [hno_sym σ (by simp [Val.allSyms, hσ])] at hy; cases hy
    have he₁ : HLLC.StepEval prog (m₀ + 1) (((HLLC.Expr.snd e).substMany ρ₀)) (.val hv₁) := by
      rw [Expr.substMany_snd, he_eq]; exact .sndVal (HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ 1) he nofun)
    exact h_step₀.trans (ih₁ he₁ hs₁ (fun σ h => hno_sym σ (by simp [Val.allSyms, h])))
  | left v _ ih =>
    cases hshape with | @left _ _ hv₀ _ hs =>
    dsimp [bindValSyms, bindValSymsEnv]
    let em := HLLC.Expr.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic
    have hem : HLLC.StepEval prog (m₀ + 1) (em.substMany ρ) (.val hv₀) := by
      simp only [em, Expr.substMany_matchSum, Expr.substMany_panic,
        Expr.substMany_var_of_lookup?_none (by simp : (ρ.erase (tmpVar 0)).lookup? (tmpVar 0) = none)]
      exact .matchInl (HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ 1) he nofun)
        (by simpa [HLLC.Expr.subst] using HLLC.StepEval.val m₀ hv₀)
    exact ih hem hs fun σ h => by
      have hs₀ := hno_sym σ (by simpa [Val.allSyms] using h)
      simp [HLLC.Expr.hasVar, hs₀, beq_false_of_ne (symVar_ne_tmpVar σ 0).symm]
  | right v _ ih =>
    cases hshape with | @right _ _ hv₀ _ hs =>
    dsimp [bindValSyms, bindValSymsEnv]
    let em := HLLC.Expr.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))
    have hem : HLLC.StepEval prog (m₀ + 1) (em.substMany ρ) (.val hv₀) := by
      simp only [em, Expr.substMany_matchSum, Expr.substMany_panic,
        Expr.substMany_var_of_lookup?_none (by simp : (ρ.erase (tmpVar 0)).lookup? (tmpVar 0) = none)]
      exact .matchInr (HLLC.StepEval.mono_fuel (Nat.le_add_right m₀ 1) he nofun)
        (by simpa [HLLC.Expr.subst] using HLLC.StepEval.val m₀ hv₀)
    exact ih hem hs fun σ h => by
      have hs₀ := hno_sym σ (by simpa [Val.allSyms] using h)
      simp [HLLC.Expr.hasVar, hs₀, beq_false_of_ne (symVar_ne_tmpVar σ 0).symm]
  | borrowMut _ v ih =>
    cases hshape with | borrowMut _ hs => exact ih he hs fun σ h => hno_sym σ (by simpa [Val.allSyms] using h)
  | loanShr _ v ih =>
    cases hshape with | loanShr _ hs => exact ih he hs fun σ h => hno_sym σ (by simpa [Val.allSyms] using h)
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact .refl prog _

theorem lookup?_bindValSymsEnv_of_evalVal {Ω : State} {ρ_src : HLLCEnv} {v : Val} {hv : HLLC.Val}
    (hev : EvalVal Ω ρ_src v (some hv)) (ρ : HLLCEnv) {σ : SymId} (hsym : v.containsSym σ = Bool.true) :
    (bindValSymsEnv v hv ρ).lookup? (symVar σ) = ρ_src.lookup? (symVar σ) := by
  induction v generalizing hv ρ with
  | sym σ' τ =>
    simp only [Val.containsSym, beq_iff_eq] at hsym; subst hsym
    generalize hso : (some hv : Option HLLC.Val) = out at hev
    cases hev; simp [bindValSymsEnv, hso]
  | pair v₀ v₁ ih₀ ih₁ =>
    generalize hso : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @pair _ _ a? b? h₀ h₁ =>
    rcases a? with _ | a <;> rcases b? with _ | b <;>
      simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hso
    subst hso; dsimp [bindValSymsEnv]
    by_cases hc₁ : v₁.containsSym σ = Bool.true
    · exact ih₁ h₁ _ hc₁
    · have hc₀ : v₀.containsSym σ = Bool.true := by
        simp only [Val.containsSym, Bool.or_eq_true] at hsym
        exact hsym.resolve_right hc₁
      rw [lookup?_bindValSymsEnv_of_not_mem_allSyms v₁ b _ (fun σ' h' he => by
        cases symVar_inj.mp he; exact hc₁ (Val.containsSym_iff_mem_allSyms.mpr h'))]
      exact ih₀ h₀ ρ hc₀
  | left v _ ih =>
    generalize hso : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @left _ _ a? h₀ =>
    rcases a? with _ | a <;> simp at hso; subst hso; exact ih h₀ ρ hsym
  | right v _ ih =>
    generalize hso : (some hv : Option HLLC.Val) = out at hev
    cases hev with | @right _ _ a? h₀ =>
    rcases a? with _ | a <;> simp at hso; subst hso; exact ih h₀ ρ hsym
  | borrowMut _ _ ih => cases hev with | borrowMut _ h₀ => exact ih h₀ ρ hsym
  | loanShr _ _ ih => cases hev with | loanShr _ h₀ => exact ih h₀ ρ hsym
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSym] at hsym

theorem translatePlaceUpdate_stepEval_of_symProjConsistent (prog_hllc : HLLC.Prog)
    {S₁ : EnvState} (hS₁ : S₁.WF) {Ω_c Ω_upd Ω_fin : State} (hsym_c : SymProjConsistent Ω_c S₁.Ω)
    {ρ_eval ρ_pre : HLLCEnv}
    (hid_eq : ∀ x, ρ_eval.lookup? (progVar x) = S₁.ρ.lookup? (progVar x))
    (hsym_eq : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ_eval.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    (hshr : SharedLoansEvalPreserved S₁ { Ω := Ω_fin, ρ := ρ_pre })
    (hid_pre : ∀ x, ρ_pre.lookup? (progVar x) = S₁.ρ.lookup? (progVar x))
    (hsym_pre : ∀ σ, ¬ S₁.Ω.FreshSym σ → ρ_pre.lookup? (symVar σ) = S₁.ρ.lookup? (symVar σ))
    {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace S₁.Ω k p h) (hk_ne : k ≠ .imm)
    {w_new : Val} {e_rhs : HLLC.Expr} {m_rhs : Nat} {hv_w : HLLC.Val}
    (hw_nb : w_new.isBot = Bool.false)
    (hupd : S₁.Ω.update h w_new = some Ω_upd)
    (he_rhs : HLLC.StepEval prog_hllc m_rhs (e_rhs.substMany ρ_eval) (.val hv_w))
    (hw_ev : EvalValWithPrev Ω_fin ρ_pre w_new (evalHolePrev? S₁.ρ h) (some hv_w)) :
    ∃ m_out v_root hv_root,
      Ω_upd (.var p.rootVar) = some v_root ∧
      v_root.isBot = Bool.false ∧
      HLLC.StepEval prog_hllc m_out ((translatePlaceUpdate Ω_c p e_rhs).substMany ρ_eval) (.val hv_root) ∧
      EvalValWithPrev Ω_fin ρ_pre v_root (ρ_pre.lookup? (progVar p.rootVar)) (some hv_root) := by
  let P := fun (k : Cap) (p : Place) (h : Hole) => k ≠ .imm →
    ∀ (w_new : Val) (e_rhs : HLLC.Expr) (m_rhs : Nat) (hv_w : HLLC.Val),
      w_new.isBot = Bool.false → S₁.Ω.update h w_new = some Ω_upd →
      HLLC.StepEval prog_hllc m_rhs (e_rhs.substMany ρ_eval) (.val hv_w) →
      EvalValWithPrev Ω_fin ρ_pre w_new (evalHolePrev? S₁.ρ h) (some hv_w) →
      ∃ m_out v_root hv_root,
        Ω_upd (.var p.rootVar) = some v_root ∧ v_root.isBot = Bool.false ∧
        HLLC.StepEval prog_hllc m_out ((translatePlaceUpdate Ω_c p e_rhs).substMany ρ_eval) (.val hv_root) ∧
        EvalValWithPrev Ω_fin ρ_pre v_root (ρ_pre.lookup? (progVar p.rootVar)) (some hv_root)
  refine (@ResolvePlace.rec S₁.Ω (fun k p h _ => P k p h) (fun k p h _ => P k p h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres) hk_ne w_new e_rhs m_rhs hv_w hw_nb hupd he_rhs hw_ev
  · intro _ x τ _ _ w_n e_r m_r hv_n hnb hup hs hw
    simp only [State.update, Option.some.injEq] at hup; subst hup
    exact ⟨m_r, w_n, hv_n, State.set_self .., hnb, hs, (hid_pre x).symm ▸ hw⟩
  · intro k₀ p₀ h₀ v₀ v₁ hp₀ hl₀ ih hne w_n e_r m_r hv_n _ hup hs hw
    cases hp₀ with
    | sharedLoan => exact False.elim (hne rfl)
    | sub hr₀ =>
      simp only [State.update, hl₀] at hup
      obtain ⟨hv_p, hs_p, hhv_p⟩ := translatePlace_stepEval_of_symProjConsistent prog_hllc hS₁ hsym_c
        hid_eq hsym_eq hr₀ hl₀ rfl
      obtain ⟨hep, hevp⟩ := hhv_p.1 (hr₀.insideAbs_false_of_ne_imm hne)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with | @pair _ _ _ a? b? _ h₁_ev =>
      rcases a? with _ | a <;> rcases b? with _ | b <;>
        simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      have hs_pair : HLLC.StepEval prog_hllc (m_r + 2)
          (((HLLC.Expr.pair e_r (.snd (translatePlace Ω_c p₀))).substMany ρ_eval)) (.val (.pair hv_n b)) := by
        rw [Expr.substMany_pair, Expr.substMany_snd]
        exact .pairVal (HLLC.StepEval.mono_fuel (by omega) hs nofun)
          (.sndVal (HLLC.StepEval.mono_fuel (by omega) hs_p nofun))
      change EvalValWithPrev Ω_fin ρ_pre w_n (fstHLLCOpt (evalHolePrev? S₁.ρ h₀)) (some hv_n) at hw
      rw [hep] at hw
      exact ih hne _ _ _ _ rfl hup hs_pair (hep ▸ .pair hw (h₁_ev.frame (S₂ := { Ω := Ω_fin, ρ := ρ_pre })
        (fun σ hs' => hsym_pre σ fun hf => hf (EnvState.containsSym_of_lookup hl₀ (by simp [Val.containsSym, hs'])))
        (fun ℓ hb => containsBorrowShrRes_of_lookup hl₀ (by simp [Val.containsBorrowShrRes, hb])) hshr))
  · intro k₀ p₀ h₀ v₀ v₁ hp₀ hl₀ _ ih hne w_n e_r m_r hv_n _ hup hs hw
    cases hp₀ with
    | sharedLoan => exact False.elim (hne rfl)
    | sub hr₀ =>
      simp only [State.update, hl₀] at hup
      obtain ⟨hv_p, hs_p, hhv_p⟩ := translatePlace_stepEval_of_symProjConsistent prog_hllc hS₁ hsym_c
        hid_eq hsym_eq hr₀ hl₀ rfl
      obtain ⟨hep, hevp⟩ := hhv_p.1 (hr₀.insideAbs_false_of_ne_imm hne)
      generalize hout : (some hv_p : Option HLLC.Val) = out at hevp
      cases hevp with | @pair _ _ _ a? b? h₀_ev _ =>
      rcases a? with _ | a <;> rcases b? with _ | b <;>
        simp only [pairHLLCOpt, reduceCtorEq, Option.some.injEq] at hout
      subst hout
      have hs_pair : HLLC.StepEval prog_hllc (m_r + 2)
          (((HLLC.Expr.pair (.fst (translatePlace Ω_c p₀)) e_r).substMany ρ_eval)) (.val (.pair a hv_n)) := by
        rw [Expr.substMany_pair, Expr.substMany_fst]
        exact .pairVal (.fstVal (HLLC.StepEval.mono_fuel (by omega) hs_p nofun))
          (HLLC.StepEval.mono_fuel (by omega) hs nofun)
      change EvalValWithPrev Ω_fin ρ_pre w_n (sndHLLCOpt (evalHolePrev? S₁.ρ h₀)) (some hv_n) at hw
      rw [hep] at hw
      exact ih hne _ _ _ _ rfl hup hs_pair (hep ▸ .pair (h₀_ev.frame (S₂ := { Ω := Ω_fin, ρ := ρ_pre })
        (fun σ hs' => hsym_pre σ fun hf => hf (EnvState.containsSym_of_lookup hl₀ (by simp [Val.containsSym, hs'])))
        (fun ℓ hb => containsBorrowShrRes_of_lookup hl₀ (by simp [Val.containsBorrowShrRes, hb])) hshr) hw)
  · intro _ p₀ h₀ v₀ τ₁ _ hl₀ ih hne w_n e_r m_r hv_n _ hup hs hw
    simp only [State.update, hl₀] at hup
    exact ih hne _ _ _ _ rfl hup
      (by rw [Expr.substMany_inl]; exact .inlVal (HLLC.StepEval.mono_fuel (Nat.le_add_right m_r 1) hs nofun))
      (.left τ₁ hw)
  · intro _ p₀ h₀ v₀ τ₀ _ hl₀ ih hne w_n e_r m_r hv_n _ hup hs hw
    simp only [State.update, hl₀] at hup
    exact ih hne _ _ _ _ rfl hup
      (by rw [Expr.substMany_inr]; exact .inrVal (HLLC.StepEval.mono_fuel (Nat.le_add_right m_r 1) hs nofun))
      (.right τ₀ hw)
  · intro _ p₀ h₀ ℓ v₀ _ _ hl₀ ih hne w_n e_r m_r hv_n _ hup hs hw
    simp only [State.update, hl₀] at hup
    exact ih hne _ _ _ _ rfl hup hs (.borrowMut ℓ hw)
  · intro _ _ _ _ _ _ _ _ _ _ hne; exact False.elim (hne rfl)
  · intro _ _ _ _ ih hne; exact ih hne
  · intro _ _ _ _ _ _ ih hne; exact False.elim (hne rfl)

/-! ## 5. Statement-Level `ExactStepEquiv` Bridges (`ifSymbolic`, `matchSymbolic`, `applyAssignHLLC`) -/

private theorem evalVal_lookup?_of_stripLoans_sym {Ω : State} {ρ : HLLCEnv} {v : Val}
    {σ : SymId} {τ : Ty} {hv : HLLC.Val}
    (hsym : v.stripLoans = .sym σ τ) (hev : EvalVal Ω ρ v (some hv)) :
    ρ.lookup? (symVar σ) = some hv := by
  induction v with
  | sym σ' _ =>
    simp only [Val.stripLoans, Val.sym.injEq] at hsym; rcases hsym with ⟨rfl, _⟩
    generalize hso : (some hv : Option HLLC.Val) = out at hev ⊢
    cases hev; rfl
  | loanShr _ _ ih => cases hev with | loanShr _ h₀ => exact ih hsym h₀
  | _ => simp [Val.stripLoans] at hsym

theorem ifSymbolic_stepEquiv (prog_hllc : HLLC.Prog) {m : SymMode} {S S' : EnvState} (hS : S.WF)
    {Ω_c : State} (hsym_c : SymProjConsistent Ω_c S.Ω)
    {op : Operand} {v : Val} {σ : SymId} (b : Bool) {e₀ e₁ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hcond : EvalOpEnv m S op v S') (hsym : v.stripLoans = .sym σ .bool)
    (hlk_b : S'.ρ.lookup? (symVar σ) = some (.lit (.bool b)))
    (hS_post : (S'.substSymEnv σ (if b then .true else .false)).WF)
    (hk : ContWellTyped prog_hllc (S'.substSymEnv σ (if b then .true else .false)).Ω
      (if b then e₀ else e₁) τ_out) :
    ExactStepEquiv prog_hllc ((HLLC.Expr.ite (translateOperand Ω_c op) e₀ e₁).substMany S.ρ)
      ((if b then e₀ else e₁).substMany (S'.substSymEnv σ (if b then .true else .false)).ρ) := by
  obtain ⟨hv, hs_op, hev_v, _⟩ :=
    translateOperand_stepEval_of_symProjConsistent prog_hllc hS hsym_c (fun _ => rfl) (fun _ _ => rfl) hcond
  have hhv_eq : hv = .lit (.bool b) :=
    Option.some.inj ((evalVal_lookup?_of_stripLoans_sym hsym hev_v).symm.trans hlk_b)
  subst hhv_eq
  obtain ⟨u_s, u_i, u_b, _⟩ := hcond.lookup?_unchanged hS.wf_Ω.allUniqueAbs
  have hstep : ExactStepEquiv prog_hllc
      ((HLLC.Expr.ite (translateOperand Ω_c op) e₀ e₁).substMany S.ρ)
      ((if b then e₀ else e₁).substMany S.ρ) := by
    rw [Expr.substMany_ite]
    cases b
    · exact ExactStepEquiv.ite_false_of_stepEval hs_op
    · exact ExactStepEquiv.ite_true_of_stepEval hs_op
  refine hstep.trans (.of_eq (ContWellTyped.substMany_eq_of_live_eq hS_post.wf_Ω hk
    (fun id _ _ _ => by simp [identToHLLC_ne_symVar id σ, u_i id])
    (fun σ' hnot => ?_)
    (fun A _ => by simp [(symVar_ne_backVar σ A.absId).symm, u_b A.absId])))
  obtain ⟨w', hw'⟩ := hS_post.toRhoWF.sym_bound σ' hnot
  have hne : symVar σ' ≠ symVar σ := fun he => by simp [he] at hw'
  have hnf' : ¬ S'.Ω.FreshSym σ' := fun hf => hnot fun hc => by
    rcases EnvState.containsSym_substSym hc with hwb | hc'
    · cases b <;> simp [Val.containsSym] at hwb
    · exact hf hc'
  simp [hne, u_s σ' (mt (hcond.toEvalOp.freshSym_imp hS.wf_Ω.allUniqueAbs) hnf')]

theorem matchSymbolic_left_stepEquiv (prog_hllc : HLLC.Prog) {S : EnvState} (hS : S.WF)
    {Ω_c : State} (hsym_c : SymProjConsistent Ω_c S.Ω)
    {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₀ : HLLC.Val}
    {e₀ e₁ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hread : ReadPlace S.Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hlk : S.ρ.lookup? (symVar σ) = some (.inl hv₀))
    (hS_post : (S.substSymBindEnv σ (.left (.sym σ₀ τ₀) τ₁) σ₀ hv₀).WF)
    (hk₀ : ContWellTyped prog_hllc (S.substSymBindEnv σ (.left (.sym σ₀ τ₀) τ₁) σ₀ hv₀).Ω e₀ τ_out) :
    ExactStepEquiv prog_hllc
      ((HLLC.Expr.matchSum (translatePlace Ω_c p) (symVar σ₀) e₀ (symVar σ₁) e₁).substMany S.ρ)
      (e₀.substMany (S.substSymBindEnv σ (.left (.sym σ₀ τ₀) τ₁) σ₀ hv₀).ρ) := by
  cases hread with | mk hres hlook _ =>
  have hnb : v.notBotOrLoanMut = Bool.true := by cases v <;> simp_all [Val.stripLoans, Val.notBotOrLoanMut]
  obtain ⟨hv, hs_p, hhv⟩ :=
    translatePlace_stepEval_of_symProjConsistent prog_hllc hS hsym_c (fun _ => rfl) (fun _ _ => rfl) hres hlook hnb
  cases Option.some.inj ((hhv.lookup?_symVar_of_stripLoans hsym).symm.trans hlk)
  refine (ExactStepEquiv.substMany_matchInl_of_stepEval hs_p).trans
    (.of_eq (ContWellTyped.substMany_eq_of_live_eq hS_post.wf_Ω hk₀
      (fun id _ _ _ => by simp [identToHLLC_ne_symVar id σ₀, identToHLLC_ne_symVar id σ])
      (fun σ' hnot => ?_)
      (fun A _ => by simp [(symVar_ne_backVar σ₀ A.absId).symm, (symVar_ne_backVar σ A.absId).symm])))
  by_cases h₀ : symVar σ' = symVar σ₀
  · simp [h₀]
  · obtain ⟨w', hw'⟩ := hS_post.toRhoWF.sym_bound σ' hnot
    have hne : symVar σ' ≠ symVar σ := fun he => by cases symVar_inj.mp he; simp [h₀] at hw'
    simp [h₀, hne]

theorem matchSymbolic_right_stepEquiv (prog_hllc : HLLC.Prog) {S : EnvState} (hS : S.WF)
    {Ω_c : State} (hsym_c : SymProjConsistent Ω_c S.Ω)
    {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {hv₁ : HLLC.Val}
    {e₀ e₁ : HLLC.Expr} {τ_out : HLLC.Ty}
    (hread : ReadPlace S.Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
    (hlk : S.ρ.lookup? (symVar σ) = some (.inr hv₁))
    (hS_post : (S.substSymBindEnv σ (.right (.sym σ₁ τ₁) τ₀) σ₁ hv₁).WF)
    (hk₁ : ContWellTyped prog_hllc (S.substSymBindEnv σ (.right (.sym σ₁ τ₁) τ₀) σ₁ hv₁).Ω e₁ τ_out) :
    ExactStepEquiv prog_hllc
      ((HLLC.Expr.matchSum (translatePlace Ω_c p) (symVar σ₀) e₀ (symVar σ₁) e₁).substMany S.ρ)
      (e₁.substMany (S.substSymBindEnv σ (.right (.sym σ₁ τ₁) τ₀) σ₁ hv₁).ρ) := by
  cases hread with | mk hres hlook _ =>
  have hnb : v.notBotOrLoanMut = Bool.true := by cases v <;> simp_all [Val.stripLoans, Val.notBotOrLoanMut]
  obtain ⟨hv, hs_p, hhv⟩ :=
    translatePlace_stepEval_of_symProjConsistent prog_hllc hS hsym_c (fun _ => rfl) (fun _ _ => rfl) hres hlook hnb
  cases Option.some.inj ((hhv.lookup?_symVar_of_stripLoans hsym).symm.trans hlk)
  refine (ExactStepEquiv.substMany_matchInr_of_stepEval hs_p).trans
    (.of_eq (ContWellTyped.substMany_eq_of_live_eq hS_post.wf_Ω hk₁
      (fun id _ _ _ => by simp [identToHLLC_ne_symVar id σ₁, identToHLLC_ne_symVar id σ])
      (fun σ' hnot => ?_)
      (fun A _ => by simp [(symVar_ne_backVar σ₁ A.absId).symm, (symVar_ne_backVar σ A.absId).symm])))
  by_cases h₁ : symVar σ' = symVar σ₁
  · simp [h₁]
  · obtain ⟨w', hw'⟩ := hS_post.toRhoWF.sym_bound σ' hnot
    have hne : symVar σ' ≠ symVar σ := fun he => by cases symVar_inj.mp he; simp [h₁] at hw'
    simp [h₁, hne]

private theorem assignSaveEnv_stepEquiv (prog_hllc : HLLC.Prog) {S S' : EnvState} (hS' : S'.WF)
    {Ω_c Ω'' : State} (hsym_c' : SymProjConsistent Ω_c S'.Ω)
    (u_s : ∀ σ, ¬ S'.Ω.FreshSym σ → S'.ρ.lookup? (symVar σ) = S.ρ.lookup? (symVar σ))
    (u_i : ∀ id, S'.ρ.lookup? (identToHLLC id) = S.ρ.lookup? (identToHLLC id))
    {p : Place} {h : Hole} {v_p : Val} {u : Unnamed} {ρ' : HLLCEnv}
    (hres : ResolvePlace S'.Ω .mut p h) (hlook : S'.Ω.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hwrite : ApplyAssignWriteEnv S'.Ω Ω'' p h v_p u S'.ρ ρ') (k_eval : HLLC.Expr) :
    ∃ (ρ₁ ρ_pre : HLLCEnv),
      ExactStepEquiv prog_hllc
        ((if v_p.isBot then k_eval else .letIn (anonVar u) (translatePlace Ω_c p) k_eval).substMany S.ρ)
        (k_eval.substMany ρ₁) ∧
      (∀ id, id ≠ .unnamed u → ρ₁.lookup? (identToHLLC id) = S.ρ.lookup? (identToHLLC id)) ∧
      (∀ σ, ρ₁.lookup? (symVar σ) = S.ρ.lookup? (symVar σ)) ∧
      (∀ a, ρ₁.lookup? (backVar a) = S.ρ.lookup? (backVar a)) ∧
      (∀ id, id ≠ .unnamed u → ρ_pre.lookup? (identToHLLC id) = S'.ρ.lookup? (identToHLLC id)) ∧
      ρ_pre.lookup? (anonVar u) = ρ₁.lookup? (anonVar u) ∧
      (∀ σ, ρ_pre.lookup? (symVar σ) = S'.ρ.lookup? (symVar σ)) ∧
      (∀ a, ρ_pre.lookup? (backVar a) = S'.ρ.lookup? (backVar a)) ∧
      RefreshIdentEnv (Ω''.set (.unnamed u) v_p) (.var p.rootVar) ρ_pre ρ' := by
  cases hwrite with
  | isBot hbot href =>
    exact ⟨S.ρ, S'.ρ, by rw [hbot]; exact .refl _ _, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, u_i (.unnamed u), fun _ => rfl, fun _ => rfl, href⟩
  | @notBot hv_p? _ hnotBot heval_vp href =>
    have hnotAbs := hres.insideAbs_false_of_ne_imm (by decide)
    have hnb : v_p.notBotOrLoanMut = Bool.true := by
      cases v_p <;> simp_all [Val.canOverwriteInAssign, Val.hasOuterLoan, Val.isBot, Val.notBotOrLoanMut]
    obtain ⟨hv_p, hs_p, hhv_p⟩ := translatePlace_stepEval_of_symProjConsistent prog_hllc hS' hsym_c'
      (fun x => (u_i (.var x)).symm) (fun σ hf => (u_s σ hf).symm) hres hlook hnb
    have hvp_eq : hv_p? = some hv_p := by
      cases heval_vp with
      | someHole _ hev =>
        obtain ⟨hep, hevp⟩ := hhv_p.1 hnotAbs; rw [hep] at hev; exact hev.det hevp
      | noneHole hnone _ =>
        obtain ⟨_, _⟩ := holeToExprHLLC_ne_none hnotAbs
        dsimp [holeToExprStateHLLC] at hnone; rw [hlook, Option.map_some] at hnone
        cases v_p with
        | borrowMut _ w => cases w <;> simp_all [Val.stripLoans]
        | _ => simp_all [Val.canOverwriteInAssign, Val.hasOuterLoan, Val.isBot, Val.stripLoans]
    subst hvp_eq
    refine ⟨S.ρ.set (anonVar u) hv_p, S'.ρ.set (anonVar u) hv_p, ?_, ?_, ?_, ?_, ?_, by simp, ?_, ?_, href⟩
    · rw [hnotBot]; exact ExactStepEquiv.substMany_letIn_of_stepEval_val hs_p
    · intro id hne; simp [show identToHLLC id ≠ anonVar u from fun he => hne (identToHLLC_inj.mp he)]
    · intro σ; simp [(anonVar_ne_symVar u σ).symm]
    · intro a; simp [(anonVar_ne_backVar u a).symm]
    · intro id hne; simp [show identToHLLC id ≠ anonVar u from fun he => hne (identToHLLC_inj.mp he)]
    · intro σ; simp [(anonVar_ne_symVar u σ).symm]
    · intro a; simp [(anonVar_ne_backVar u a).symm]

private theorem assignBindSym_stepEquiv (prog_hllc : HLLC.Prog) {m : SymMode} {S S' : EnvState}
    {rv : Rval} {v : Val} {hv_v : HLLC.Val} {ρ₁ : HLLCEnv} (hrv : EvalRvalEnv m S rv v S')
    (hev_v : EvalVal S'.Ω S'.ρ v (some hv_v))
    (hsym₁ : ∀ σ, ρ₁.lookup? (symVar σ) = S.ρ.lookup? (symVar σ))
    (u_s : ∀ σ, ¬ S'.Ω.FreshSym σ → S'.ρ.lookup? (symVar σ) = S.ρ.lookup? (symVar σ))
    (k_upd : HLLC.Expr) :
    let k_sym := match rv with
      | .op _ | .unop _ _ | .binop _ _ _ => bindValSyms v (.var (tmpVar 98)) k_upd
      | _ => k_upd
    ∃ (ρ₂ : HLLCEnv),
      ExactStepEquiv prog_hllc (k_sym.substMany (ρ₁.set (tmpVar 98) hv_v)) (k_upd.substMany ρ₂) ∧
      ρ₂.lookup? (tmpVar 98) = some hv_v ∧
      (∀ id, ρ₂.lookup? (identToHLLC id) = ρ₁.lookup? (identToHLLC id)) ∧
      (∀ a, ρ₂.lookup? (backVar a) = ρ₁.lookup? (backVar a)) ∧
      (∀ σ, v.containsSym σ = Bool.true ∨ ¬ S'.Ω.FreshSym σ →
        ρ₂.lookup? (symVar σ) = S'.ρ.lookup? (symVar σ)) := by
  let ρ_t := ρ₁.set (tmpVar 98) hv_v
  have hb_case :
      ∃ (ρ₂ : HLLCEnv),
        ExactStepEquiv prog_hllc ((bindValSyms v (.var (tmpVar 98)) k_upd).substMany ρ_t) (k_upd.substMany ρ₂) ∧
        ρ₂.lookup? (tmpVar 98) = some hv_v ∧
        (∀ id, ρ₂.lookup? (identToHLLC id) = ρ₁.lookup? (identToHLLC id)) ∧
        (∀ a, ρ₂.lookup? (backVar a) = ρ₁.lookup? (backVar a)) ∧
        (∀ σ, v.containsSym σ = Bool.true ∨ ¬ S'.Ω.FreshSym σ →
          ρ₂.lookup? (symVar σ) = S'.ρ.lookup? (symVar σ)) := by
    have hs_98 : HLLC.StepEval prog_hllc 1 (((HLLC.Expr.var (tmpVar 98)).substMany ρ_t)) (.val hv_v) := by
      rw [Expr.substMany_var]; simp [ρ_t]; exact .val 0 hv_v
    refine ⟨bindValSymsEnv v hv_v ρ_t,
      ExactStepEquiv.substMany_bindValSyms hs_98
        (ValLiveAgree.of_evalValWithPrev (EvalValWithPrev.of_evalVal_some hev_v (some hv_v)))
        (fun σ _ => by simp [HLLC.Expr.hasVar, beq_false_of_ne (symVar_ne_tmpVar σ 98).symm]),
      (lookup?_bindValSymsEnv_of_not_mem_allSyms v hv_v ρ_t fun σ _ he => (symVar_ne_tmpVar σ 98).symm he).trans (by simp [ρ_t]),
      fun id => (lookup?_bindValSymsEnv_of_not_mem_allSyms v hv_v ρ_t fun σ _ he => identToHLLC_ne_symVar id σ he).trans
        (by simp [ρ_t, identToHLLC_ne_tmpVar id 98]),
      fun a => (lookup?_bindValSymsEnv_of_not_mem_allSyms v hv_v ρ_t fun σ _ he => (symVar_ne_backVar σ a).symm he).trans
        (by simp [ρ_t, backVar_ne_tmpVar a 98]),
      fun σ hc_or => ?_⟩
    by_cases hc : v.containsSym σ = Bool.true
    · exact lookup?_bindValSymsEnv_of_evalVal hev_v ρ_t hc
    · rw [lookup?_bindValSymsEnv_of_not_mem_allSyms v hv_v ρ_t fun σ' h' he => by
        cases symVar_inj.mp he; exact hc (Val.containsSym_iff_mem_allSyms.mpr h')]
      simp [ρ_t, symVar_ne_tmpVar σ 98, hsym₁ σ, u_s σ (hc_or.resolve_left hc)]
  cases rv with
  | op _ | unop _ _ | binop _ _ _ => exact hb_case
  | mutBorrow _ | sharedBorrow _ | reservedBorrow _ =>
    have hρ_eq : S'.ρ = S.ρ := by cases hrv <;> rfl
    exact ⟨ρ_t, .refl _ _, by simp [ρ_t], fun id => by simp [ρ_t, identToHLLC_ne_tmpVar id 98],
      fun a => by simp [ρ_t, backVar_ne_tmpVar a 98],
      fun σ _ => by simp [ρ_t, symVar_ne_tmpVar σ 98, hsym₁ σ, hρ_eq]⟩
  | rawPtr _ => cases hrv

theorem applyAssignHLLC_stepEquiv (prog_hllc : HLLC.Prog) {m : SymMode} {S S' : EnvState}
    (hS : S.SemWF prog_hllc) {Ω_c Ω'' : State} (hsym_c : SymProjConsistent Ω_c S.Ω)
    {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {ρ' : HLLCEnv}
    {k : HLLC.Expr} {τ_out : HLLC.Ty}
    (hrv : EvalRvalEnv m S rv v S')
    (hres : ResolvePlace S'.Ω .mut p h) (hlook : S'.Ω.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : S'.Ω.update h v = some Ω'') (hfresh : Ω'' (.unnamed u) = none)
    (hwrite : ApplyAssignWriteEnv S'.Ω Ω'' p h v_p u S'.ρ ρ')
    (hS_fin : (S'.stepTo (Ω''.set (.unnamed u) v_p) ρ').WF)
    (hk : ContWellTyped prog_hllc (Ω''.set (.unnamed u) v_p) k τ_out) :
    ExactStepEquiv prog_hllc ((applyAssignHLLC Ω_c p rv v v_p u k).substMany S.ρ) (k.substMany ρ') := by
  have hS' := hrv.preserves_wf hS.wf
  obtain ⟨u_s, u_i, u_b⟩ := hrv.lookup?_unchanged hS.wf.wf_Ω.allUniqueAbs
  obtain ⟨hv_v, _, hev_v, hsym_c'⟩ :=
    translateRval_stepEval_of_symProjConsistent prog_hllc hS hsym_c (fun _ => rfl) (fun _ _ => rfl) hrv
  let k_upd := HLLC.Expr.letIn (progVar p.rootVar) (translatePlaceUpdate Ω_c p (.var (tmpVar 98))) k
  let k_sym := match rv with
    | .op _ | .unop _ _ | .binop _ _ _ => bindValSyms v (.var (tmpVar 98)) k_upd
    | _ => k_upd
  let k_eval := HLLC.Expr.letIn (tmpVar 98) (translateRval Ω_c rv) k_sym
  obtain ⟨ρ₁, ρ_pre, hstep₁, hid₁, hsym₁, hback₁, hid_pre, hu_eq, hsym_pre, hback_pre, href_pre⟩ :=
    assignSaveEnv_stepEquiv prog_hllc hS' hsym_c' u_s u_i hres hlook hoverwrite hwrite k_eval
  obtain ⟨hv_v₁, hs_rv, hev_v₁, _⟩ := translateRval_stepEval_of_symProjConsistent prog_hllc hS hsym_c
    (fun x => hid₁ (.var x) nofun) (fun σ _ => hsym₁ σ) hrv
  cases hev_v₁.det hev_v
  obtain ⟨ρ₂, hstep_sym, ht98, hid₂, hback₂, hsym₂⟩ :=
    assignBindSym_stepEquiv prog_hllc hrv hev_v hsym₁ u_s k_upd
  let Ω_fin := Ω''.set (.unnamed u) v_p
  have hv_shr := hrv.toEvalRval.no_loanShr_and_clean.1
  obtain ⟨_, _, hf_eq⟩ := assign_write_loanShr hS'.wf_Ω.allUniqueAbs hS'.uniqueLoanShr hS'.loanShrClean
    hlook hupd hfresh (hres.insideSharedValue_false_of_ne_imm (by decide))
    (fun ℓ => Val.countLoanShr_eq_zero_of_containsLoanShr_false (hv_shr ℓ))
    (Val.badLoanShrClean_eq_zero_of_no_loanShr hv_shr)
  have hv_nb : v.isBot = Bool.false := by
    have h := hrv.toEvalRval.hasNoBotLoanMutIgnored; cases v <;> simp_all [Val.hasNoBotLoanMutIgnored, Val.isBot]
  obtain ⟨_, v_root, hv_root, hg_root, hnb_root, hs_upd, hevp_root⟩ :=
    translatePlaceUpdate_stepEval_of_symProjConsistent prog_hllc hS' hsym_c'
      (fun x => (hid₂ (.var x)).trans ((hid₁ (.var x) nofun).trans (u_i (.var x)).symm))
      (fun σ hf => hsym₂ σ (.inr hf))
      (SharedLoansEvalPreserved.of_findSharedLoanVal?_eq (fun σ _ => hsym_pre σ) (fun ℓ _ => hf_eq ℓ))
      (fun x => hid_pre (.var x) nofun) (fun σ _ => hsym_pre σ) hres (by decide) hv_nb hupd
      (by rw [Expr.substMany_var, ht98]; exact .val 0 hv_v)
      (EvalValWithPrev.of_evalVal_some ((hev_v.congr_findSharedLoanVal?_eq hf_eq).congr_sym_all hsym_pre) _)
  have hg_fin : Ω_fin (.var p.rootVar) = some v_root := by
    rw [State.set_ne _ _ (by nofun : Ident.var p.rootVar ≠ .unnamed u)]; exact hg_root
  have hρ'_eq : ρ' = ρ_pre.set (progVar p.rootVar) hv_root := by
    cases href_pre with
    | inactive hin =>
      rcases hin with hn | ⟨w, hw, hb⟩
      · rw [hg_fin] at hn; cases hn
      · rw [hg_fin] at hw; cases hw; rw [hnb_root] at hb; cases hb
    | active hlk_r _ hev_r =>
      rw [hg_fin] at hlk_r; cases hlk_r; cases hev_r.det hevp_root; rfl
  have hsym_fin : ∀ σ, ¬ Ω_fin.FreshSym σ → v.containsSym σ = Bool.true ∨ ¬ S'.Ω.FreshSym σ := by
    intro σ hnot
    rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hvp | hΩ''
    · exact .inr fun hf => hf (EnvState.containsSym_of_lookup hlook hvp)
    · rcases EnvState.containsSym_of_update hupd hΩ'' with hv_s | hS's
      · exact .inl hv_s
      · exact .inr fun hf => hf hS's
  refine hstep₁.trans ((ExactStepEquiv.substMany_letIn_of_stepEval_val hs_rv).trans
    (hstep_sym.trans ((ExactStepEquiv.substMany_letIn_of_stepEval_val hs_upd).trans (.of_eq ?_))))
  subst hρ'_eq
  refine ContWellTyped.substMany_eq_of_live_eq hS_fin.wf_Ω hk
    (fun id _ _ _ => ?_)
    (fun σ hnot => by simp [(progVar_ne_symVar p.rootVar σ).symm, hsym₂ σ (hsym_fin σ hnot), hsym_pre σ])
    (fun A _ => by simp [(progVar_ne_backVar p.rootVar A.absId).symm, hback₂, hback₁, hback_pre, u_b])
  by_cases hr : id = .var p.rootVar
  · subst hr; simp [identToHLLC]
  · by_cases hu : id = .unnamed u
    · subst hu; simp [identToHLLC, (progVar_ne_anonVar p.rootVar u).symm, hu_eq]; exact hid₂ (.unnamed u)
    · have hne_r : identToHLLC id ≠ progVar p.rootVar := fun he => hr (identToHLLC_inj.mp he)
      simp [hne_r, hid₂, hid₁ id hu, hid_pre id hu, u_i id]

end LeanDev.LLBCSharp
