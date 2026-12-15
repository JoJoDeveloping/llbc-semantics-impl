import LeanDev.LLBCSharp.Generic.SubstTopExpandFanoutTop

/-!
# Final Generic Flat Expand+Fanout Assembly (`SubstTopExpandFanoutFinal.lean`)

Completes the top-level path-indexed `expandRefMut = true` fan-out lowering on top of
`.olean`-locked `SubstTopExpandFanoutTop.lean` (`id<(&'2 mut Int, &'3 mut Int)>` and arbitrary
flat multi-lifetime `(&mut, &mut)` product types):
1. `ProjOutputGen` / `ProjOutputGenList` lowering (`projOutputGen_subst_flat_expand_fanout`,
   `projOutputGenList_subst_flat_expand_fanout`).
2. `buildGenAbsList`, `InitSymGen`, and `FinalSymGen` lowering (`initSymGen_subst_flat_expand_fanout`,
   `finalSymGen_subst_flat_expand_fanout`).
3. Mutual `SymEvalStmtGen` lowering (`synthSymEvalStmtGenITreeExpandFanout`,
   `symEvalStmtGen_substExpandFanout`, `symEvalContGen_substExpandFanout`).
4. Top-level exports (`FunDeclFlatSubstWFExpandFanout`, `GenDerivFlatExitValidExpandFanout`,
   `synthGenFnSemFlatExpandFanout`, `borrowChecksSem_of_genDeriv_flat_expand_fanout_with`,
   `borrowChecksSafeNested_of_genDeriv_flat_expand_fanout_with`).
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.ITree

/-! ## Section 1: Freshness Helpers & `ProjOutputGen` Lowering -/

private theorem mem_of_lookupIdent?_eq_some_ef {Ω : GState} {id : LLBCSharp.Ident} {v : GVal}
    (h : Ω.lookupIdent? id = some v) : (id, v) ∈ Ω.env := by
  dsimp only [GState.lookupIdent?, GState.lookupVar?] at h
  let rec loop : ∀ {xs : List (LLBCSharp.Ident × GVal)}, xs.lookup id = some v → (id, v) ∈ xs
    | [], hl => by cases hl
    | (k', v') :: xs, hl => by
      simp only [List.lookup] at hl
      by_cases heq : id == k'
      · simp only [heq, Option.some.injEq] at hl
        subst hl
        have hk : id = k' := beq_iff_eq.mp heq
        subst hk; exact List.mem_cons_self
      · have hef : (id == k') = false := beq_false_of_ne (fun h' => heq (beq_iff_eq.mpr h'))
        simp only [hef] at hl
        exact List.mem_cons_of_mem _ (loop hl)
  exact loop h

private theorem freshSym_ne_of_lookup_ef {Ω : GState} {σ σ₀ : LLBCSharp.SymId}
    (hf : Ω.FreshSym σ) {id : LLBCSharp.Ident} {v : GVal}
    (hl : Ω.lookupIdent? id = some v) (hs : v.containsSym σ₀ = true) : σ₀ ≠ σ := by
  intro heq; subst heq
  simp only [GState.FreshSym, GState.containsSym, Bool.or_eq_false_iff, List.any_eq_false] at hf
  exact absurd hs (by simpa using hf.1 (id, v) (mem_of_lookupIdent?_eq_some_ef hl))

private theorem freshSym_ne_of_abs_vals_ef {Ω : GState} {σ σ₀ : LLBCSharp.SymId}
    (hf : Ω.FreshSym σ) {B : GRegionAbs} (hB : B ∈ Ω.abs) {v : GVal}
    (hv : v ∈ B.vals) (hs : v.containsSym σ₀ = true) : σ₀ ≠ σ := by
  intro heq; subst heq
  simp only [GState.FreshSym, GState.containsSym, Bool.or_eq_false_iff, List.any_eq_false] at hf
  have hB_f := hf.2 B hB
  simp only [GRegionAbs.containsSym] at hB_f
  exact hB_f (by simp [List.any_eq_true]; exact Or.inl ⟨v, hv, hs⟩)

private theorem freshSym_ne_of_abs_projs_ef {Ω : GState} {σ σ₀ : LLBCSharp.SymId}
    (hf : Ω.FreshSym σ) {B : GRegionAbs} (hB : B ∈ Ω.abs) {p : GAbsProj}
    (hp : p ∈ B.projs) (hs : p.containsSym σ₀ = true) : σ₀ ≠ σ := by
  intro heq; subst heq
  simp only [GState.FreshSym, GState.containsSym, Bool.or_eq_false_iff, List.any_eq_false] at hf
  have hB_f := hf.2 B hB
  simp only [GRegionAbs.containsSym] at hB_f
  exact hB_f (by simp [List.any_eq_true]; exact Or.inr ⟨p, hp, hs⟩)

theorem substGStateExpandFanout_freshLoan_of_ne (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {ℓ : LLBC.Loan}
    (hno : ∀ σ p, loanOf σ p ≠ ℓ) (hf : Ω.FreshLoan ℓ) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).FreshLoan ℓ :=
  substGStateExpandFanout_freshLoan loanOf symOf tps θ (fun σ p _ => hno σ p) hf

theorem substGStateExpandFanout_freshSym_of_ne (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {σ : LLBCSharp.SymId}
    (hno : ∀ σ₀ p, symOf σ₀ p ≠ σ) (hf : Ω.FreshSym σ) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).FreshSym σ :=
  substGStateExpandFanout_freshSym loanOf symOf tps θ (fun σ₀ p _ => hno σ₀ p) hf

theorem substGStateExpandFanout_freshSym_of_symOf (loanOf : PathLoanFn) (symOf : PathSymFn)
    (hinjSym : PathFnInjective symOf) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {σ : LLBCSharp.SymId}
    (hf : Ω.FreshSym σ) (hfOf : ∀ σ₀ p, Ω.FreshSym (symOf σ₀ p)) (p : List Bool) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).FreshSym (symOf σ p) := by
  refine substGStateExpandFanout_freshSym loanOf symOf tps θ ?_ (hfOf σ p)
  intro σ₀ q hmem heq
  have hσ := (hinjSym _ _ _ _ heq).1
  rcases hmem with ⟨id, v, hl, hs⟩ | ⟨B, hB, _, v, hv, hs⟩
  · exact freshSym_ne_of_lookup_ef hf hl hs hσ
  · exact freshSym_ne_of_abs_vals_ef hf hB hv hs hσ

theorem substGStateExpandFanout_freshLoan_of_loanOf (loanOf : PathLoanFn) (symOf : PathSymFn)
    (hinjLoan : PathFnInjective loanOf) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {σ : LLBCSharp.SymId}
    (hf : Ω.FreshSym σ) (hfOf : ∀ σ₀ p, Ω.FreshLoan (loanOf σ₀ p)) (p : List Bool) :
    (substGStateExpandFanout loanOf symOf tps θ Ω).FreshLoan (loanOf σ p) := by
  refine substGStateExpandFanout_freshLoan loanOf symOf tps θ ?_ (hfOf σ p)
  intro σ₀ q hmem heq
  have hσ := (hinjLoan _ _ _ _ heq).1
  rcases hmem with ⟨B, hB, _, pg, hpg, hs⟩ | ⟨id, v, hl, hs⟩ | ⟨B, hB, _, v, hv, hs⟩
  · exact freshSym_ne_of_abs_projs_ef hf hB hpg hs hσ
  · exact freshSym_ne_of_lookup_ef hf hl hs hσ
  · exact freshSym_ne_of_abs_vals_ef hf hB hv hs hσ

private theorem gabsMap_containsSym_merge_left_ef {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {σ : LLBCSharp.SymId} :
    GAbsMap.containsSym A₀ P₀ M₀ σ →
    GAbsMap.containsSym (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) σ := by
  intro hc; exact gabsMap_containsSym_merge_top (.inl hc)

private theorem gabsMap_containsSym_merge_right_ef {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {σ : LLBCSharp.SymId} :
    GAbsMap.containsSym A₁ P₁ M₁ σ →
    GAbsMap.containsSym (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) σ := by
  intro hc; exact gabsMap_containsSym_merge_top (.inr hc)

private theorem gabsMap_containsLoan_merge_left_ef {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {ℓ : LLBC.Loan} :
    GAbsMap.containsLoan A₀ P₀ M₀ ℓ →
    GAbsMap.containsLoan (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) ℓ := by
  intro hc; exact gabsMap_containsLoan_merge_top (.inl hc)

private theorem gabsMap_containsLoan_merge_right_ef {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {ℓ : LLBC.Loan} :
    GAbsMap.containsLoan A₁ P₁ M₁ ℓ →
    GAbsMap.containsLoan (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) ℓ := by
  intro hc; exact gabsMap_containsLoan_merge_top (.inr hc)

private theorem disjProjOutput_lower_ef (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hinjLoan : PathFnInjective loanOf) (hinjSym : PathFnInjective symOf)
    {v₀ v₁ : GVal} {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hdisj : DisjProjOutputGen v₀ A₀ P₀ M₀ v₁ A₁ P₁ M₁)
    (hnoLoan₀ : ∀ σ p ℓ, (v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ) → loanOf σ p ≠ ℓ)
    (hnoLoan₁ : ∀ σ p ℓ, (v₁.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₁ P₁ M₁ ℓ) → loanOf σ p ≠ ℓ)
    (hnoSym₀ : ∀ σ₀ p σ, (v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ) → symOf σ₀ p ≠ σ)
    (hnoSym₁ : ∀ σ₀ p σ, (v₁.containsSym σ = true ∨ GAbsMap.containsSym A₁ P₁ M₁ σ) → symOf σ₀ p ≠ σ) :
    LLBCSharp.DisjProjOutput
      (substGValExpandPath loanOf symOf θ v₀)
      (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A₀ M₀)
      (substGValExpandPath loanOf symOf θ v₁)
      (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A₁ M₁) := by
  constructor
  · intro σ hc
    have hs₀ : v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ ∨
        ∃ σ₀ p, (v₀.containsSym σ₀ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ₀) ∧ symOf σ₀ p = σ := by
      rcases hc with hv | ha
      · rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ hv with h | ⟨σ₀, p, hs, hp⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨σ₀, p, Or.inl hs, hp⟩)
      · rcases lowerFlatAbsMapExpandFanout_containsSym_imp loanOf symOf tps fnRegs θ A₀ P₀ M₀ ha with
          h | ⟨σ₀, p, hs, hp⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨σ₀, p, Or.inr hs, hp⟩)
    rcases hs₀ with hs | hs | ⟨σ₀, p, hs₀, rfl⟩
    · have hd := hdisj.2 σ (Or.inl hs)
      constructor
      · cases hv₁ : (substGValExpandPath loanOf symOf θ v₁).containsSym σ
        · rfl
        · rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ hv₁ with h1 | ⟨σ₁, p₁, _, hp⟩
          · rw [hd.1] at h1; cases h1
          · exact absurd hp (hnoSym₀ σ₁ p₁ σ (Or.inl hs))
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsSym_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, _, hp⟩
        · exact hd.2 h1
        · exact absurd hp (hnoSym₀ σ₁ p₁ σ (Or.inl hs))
    · have hd := hdisj.2 σ (Or.inr hs)
      constructor
      · cases hv₁ : (substGValExpandPath loanOf symOf θ v₁).containsSym σ
        · rfl
        · rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ hv₁ with h1 | ⟨σ₁, p₁, _, hp⟩
          · rw [hd.1] at h1; cases h1
          · exact absurd hp (hnoSym₀ σ₁ p₁ σ (Or.inr hs))
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsSym_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, _, hp⟩
        · exact hd.2 h1
        · exact absurd hp (hnoSym₀ σ₁ p₁ σ (Or.inr hs))
    · constructor
      · cases hv₁ : (substGValExpandPath loanOf symOf θ v₁).containsSym (symOf σ₀ p)
        · rfl
        · rcases substGValExpandPath_containsSym_imp loanOf symOf θ (symOf σ₀ p) hv₁ with h1 | ⟨σ₁, p₁, hs₁, hp⟩
          · exact absurd rfl (hnoSym₁ σ₀ p (symOf σ₀ p) (Or.inl h1))
          · have heq := (hinjSym _ _ _ _ hp).1; subst heq
            have hd := hdisj.2 σ₁ hs₀
            rw [hd.1] at hs₁; cases hs₁
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsSym_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, hs₁, hp⟩
        · exact hnoSym₁ σ₀ p (symOf σ₀ p) (Or.inr h1) rfl
        · have heq := (hinjSym _ _ _ _ hp).1; subst heq
          exact (hdisj.2 σ₁ hs₀).2 hs₁
  · intro ℓ hc
    have hl₀ : v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ ∨
        ∃ σ₀ p, (v₀.containsSym σ₀ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ₀) ∧ loanOf σ₀ p = ℓ := by
      rcases hc with hv | ha
      · rcases substGValExpandPath_containsLoan_imp loanOf symOf θ ℓ hv with h | ⟨σ₀, p, hs, hp⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨σ₀, p, Or.inl hs, hp⟩)
      · rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A₀ P₀ M₀ ha with
          h | ⟨σ₀, p, hs, hp⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨σ₀, p, Or.inr hs, hp⟩)
    rcases hl₀ with hl | hl | ⟨σ₀, p, hs₀, rfl⟩
    · have hd := hdisj.1 ℓ (Or.inl hl)
      constructor
      · cases hv₁ : (substGValExpandPath loanOf symOf θ v₁).containsLoan ℓ
        · rfl
        · rcases substGValExpandPath_containsLoan_imp loanOf symOf θ ℓ hv₁ with h1 | ⟨σ₁, p₁, _, hp⟩
          · rw [hd.1] at h1; cases h1
          · exact absurd hp (hnoLoan₀ σ₁ p₁ ℓ (Or.inl hl))
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, _, hp⟩
        · exact hd.2 h1
        · exact absurd hp (hnoLoan₀ σ₁ p₁ ℓ (Or.inl hl))
    · have hd := hdisj.1 ℓ (Or.inr hl)
      constructor
      · cases hv₁ : (substGValExpandPath loanOf symOf θ v₁).containsLoan ℓ
        · rfl
        · rcases substGValExpandPath_containsLoan_imp loanOf symOf θ ℓ hv₁ with h1 | ⟨σ₁, p₁, _, hp⟩
          · rw [hd.1] at h1; cases h1
          · exact absurd hp (hnoLoan₀ σ₁ p₁ ℓ (Or.inr hl))
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, _, hp⟩
        · exact hd.2 h1
        · exact absurd hp (hnoLoan₀ σ₁ p₁ ℓ (Or.inr hl))
    · constructor
      · cases hv₁ : (substGValExpandPath loanOf symOf θ v₁).containsLoan (loanOf σ₀ p)
        · rfl
        · rcases substGValExpandPath_containsLoan_imp loanOf symOf θ (loanOf σ₀ p) hv₁ with h1 | ⟨σ₁, p₁, hs₁, hp⟩
          · exact absurd rfl (hnoLoan₁ σ₀ p (loanOf σ₀ p) (Or.inl h1))
          · have heq := (hinjLoan _ _ _ _ hp).1; subst heq
            have hd := hdisj.2 σ₁ hs₀
            rw [hd.1] at hs₁; cases hs₁
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, hs₁, hp⟩
        · exact hnoLoan₁ σ₀ p (loanOf σ₀ p) (Or.inr h1) rfl
        · have heq := (hinjLoan _ _ _ _ hp).1; subst heq
          exact (hdisj.2 σ₁ hs₀).2 hs₁

private theorem disjProjOutputList_lower_ef (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hinjLoan : PathFnInjective loanOf) (hinjSym : PathFnInjective symOf)
    {v₀ : GVal} {vs₁ : List GVal} {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hdisj : DisjProjOutputGenList v₀ A₀ P₀ M₀ vs₁ A₁ P₁ M₁)
    (hnoLoan₀ : ∀ σ p ℓ, (v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ) → loanOf σ p ≠ ℓ)
    (hnoLoan₁ : ∀ σ p ℓ, (vs₁.any (GVal.containsLoan ℓ) = true ∨ GAbsMap.containsLoan A₁ P₁ M₁ ℓ) → loanOf σ p ≠ ℓ)
    (hnoSym₀ : ∀ σ₀ p σ, (v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ) → symOf σ₀ p ≠ σ)
    (hnoSym₁ : ∀ σ₀ p σ, (vs₁.any (GVal.containsSym σ) = true ∨ GAbsMap.containsSym A₁ P₁ M₁ σ) → symOf σ₀ p ≠ σ) :
    LLBCSharp.DisjProjOutputList
      (substGValExpandPath loanOf symOf θ v₀)
      (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A₀ M₀)
      (vs₁.map (substGValExpandPath loanOf symOf θ))
      (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A₁ M₁) := by
  constructor
  · intro σ hc
    have hs₀ : v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ ∨
        ∃ σ₀ p, (v₀.containsSym σ₀ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ₀) ∧ symOf σ₀ p = σ := by
      rcases hc with hv | ha
      · rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ hv with h | ⟨σ₀, p, hs, hp⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨σ₀, p, Or.inl hs, hp⟩)
      · rcases lowerFlatAbsMapExpandFanout_containsSym_imp loanOf symOf tps fnRegs θ A₀ P₀ M₀ ha with
          h | ⟨σ₀, p, hs, hp⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨σ₀, p, Or.inr hs, hp⟩)
    rcases hs₀ with hs | hs | ⟨σ₀, p, hs₀, rfl⟩
    · have hd := hdisj.2 σ (Or.inl hs)
      constructor
      · rw [Bool.eq_false_iff]; intro hany
        obtain ⟨w, hw, hws⟩ := List.any_eq_true.mp hany
        obtain ⟨vg, hvg, rfl⟩ := List.mem_map.mp hw
        rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ hws with h1 | ⟨σ₁, p₁, _, hp⟩
        · have hb : vs₁.any (GVal.containsSym σ) = true := List.any_eq_true.mpr ⟨vg, hvg, h1⟩
          rw [hd.1] at hb; cases hb
        · exact hnoSym₀ σ₁ p₁ σ (Or.inl hs) hp
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsSym_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, _, hp⟩
        · exact hd.2 h1
        · exact hnoSym₀ σ₁ p₁ σ (Or.inl hs) hp
    · have hd := hdisj.2 σ (Or.inr hs)
      constructor
      · rw [Bool.eq_false_iff]; intro hany
        obtain ⟨w, hw, hws⟩ := List.any_eq_true.mp hany
        obtain ⟨vg, hvg, rfl⟩ := List.mem_map.mp hw
        rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ hws with h1 | ⟨σ₁, p₁, _, hp⟩
        · have hb : vs₁.any (GVal.containsSym σ) = true := List.any_eq_true.mpr ⟨vg, hvg, h1⟩
          rw [hd.1] at hb; cases hb
        · exact hnoSym₀ σ₁ p₁ σ (Or.inr hs) hp
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsSym_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, _, hp⟩
        · exact hd.2 h1
        · exact hnoSym₀ σ₁ p₁ σ (Or.inr hs) hp
    · constructor
      · rw [Bool.eq_false_iff]; intro hany
        obtain ⟨w, hw, hws⟩ := List.any_eq_true.mp hany
        obtain ⟨vg, hvg, rfl⟩ := List.mem_map.mp hw
        rcases substGValExpandPath_containsSym_imp loanOf symOf θ (symOf σ₀ p) hws with h1 | ⟨σ₁, p₁, hs₁, hp⟩
        · exact hnoSym₁ σ₀ p (symOf σ₀ p) (Or.inl (List.any_eq_true.mpr ⟨vg, hvg, h1⟩)) rfl
        · have heq := (hinjSym _ _ _ _ hp).1; subst heq
          have hb : vs₁.any (GVal.containsSym σ₁) = true := List.any_eq_true.mpr ⟨vg, hvg, hs₁⟩
          rw [(hdisj.2 σ₁ hs₀).1] at hb; cases hb
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsSym_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, hs₁, hp⟩
        · exact hnoSym₁ σ₀ p (symOf σ₀ p) (Or.inr h1) rfl
        · have heq := (hinjSym _ _ _ _ hp).1; subst heq
          exact (hdisj.2 σ₁ hs₀).2 hs₁
  · intro ℓ hc
    have hl₀ : v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ ∨
        ∃ σ₀ p, (v₀.containsSym σ₀ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ₀) ∧ loanOf σ₀ p = ℓ := by
      rcases hc with hv | ha
      · rcases substGValExpandPath_containsLoan_imp loanOf symOf θ ℓ hv with h | ⟨σ₀, p, hs, hp⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨σ₀, p, Or.inl hs, hp⟩)
      · rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A₀ P₀ M₀ ha with
          h | ⟨σ₀, p, hs, hp⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨σ₀, p, Or.inr hs, hp⟩)
    rcases hl₀ with hl | hl | ⟨σ₀, p, hs₀, rfl⟩
    · have hd := hdisj.1 ℓ (Or.inl hl)
      constructor
      · rw [Bool.eq_false_iff]; intro hany
        obtain ⟨w, hw, hwl⟩ := List.any_eq_true.mp hany
        obtain ⟨vg, hvg, rfl⟩ := List.mem_map.mp hw
        rcases substGValExpandPath_containsLoan_imp loanOf symOf θ ℓ hwl with h1 | ⟨σ₁, p₁, _, hp⟩
        · have hb : vs₁.any (GVal.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨vg, hvg, h1⟩
          rw [hd.1] at hb; cases hb
        · exact hnoLoan₀ σ₁ p₁ ℓ (Or.inl hl) hp
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, _, hp⟩
        · exact hd.2 h1
        · exact hnoLoan₀ σ₁ p₁ ℓ (Or.inl hl) hp
    · have hd := hdisj.1 ℓ (Or.inr hl)
      constructor
      · rw [Bool.eq_false_iff]; intro hany
        obtain ⟨w, hw, hwl⟩ := List.any_eq_true.mp hany
        obtain ⟨vg, hvg, rfl⟩ := List.mem_map.mp hw
        rcases substGValExpandPath_containsLoan_imp loanOf symOf θ ℓ hwl with h1 | ⟨σ₁, p₁, _, hp⟩
        · have hb : vs₁.any (GVal.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨vg, hvg, h1⟩
          rw [hd.1] at hb; cases hb
        · exact hnoLoan₀ σ₁ p₁ ℓ (Or.inr hl) hp
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, _, hp⟩
        · exact hd.2 h1
        · exact hnoLoan₀ σ₁ p₁ ℓ (Or.inr hl) hp
    · constructor
      · rw [Bool.eq_false_iff]; intro hany
        obtain ⟨w, hw, hwl⟩ := List.any_eq_true.mp hany
        obtain ⟨vg, hvg, rfl⟩ := List.mem_map.mp hw
        rcases substGValExpandPath_containsLoan_imp loanOf symOf θ (loanOf σ₀ p) hwl with h1 | ⟨σ₁, p₁, hs₁, hp⟩
        · exact hnoLoan₁ σ₀ p (loanOf σ₀ p) (Or.inl (List.any_eq_true.mpr ⟨vg, hvg, h1⟩)) rfl
        · have heq := (hinjLoan _ _ _ _ hp).1; subst heq
          have hb : vs₁.any (GVal.containsSym σ₁) = true := List.any_eq_true.mpr ⟨vg, hvg, hs₁⟩
          rw [(hdisj.2 σ₁ hs₀).1] at hb; cases hb
      · intro ha₁
        rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf tps fnRegs θ A₁ P₁ M₁ ha₁ with
          h1 | ⟨σ₁, p₁, hs₁, hp⟩
        · exact hnoLoan₁ σ₀ p (loanOf σ₀ p) (Or.inr h1) rfl
        · have heq := (hinjLoan _ _ _ _ hp).1; subst heq
          exact (hdisj.2 σ₁ hs₀).2 hs₁

private theorem substGTyList_hasBorrows_false_of_adtEF {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ args : GTyList, adtTyArgsNoBorrowsListEF tps args = true →
      (substGTyList θ args).hasBorrows = false
  | .nil, _ => rfl
  | .cons τ τs, h => by
    simp only [adtTyArgsNoBorrowsListEF, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hb : (substGTy θ τ).hasBorrows = false := by
      have h1 := substGTySym_hasBorrows_false_multi hval h.1.1
      rwa [substGTySym, toSymbolicTy_hasBorrows_top] at h1
    have hbs := substGTyList_hasBorrows_false_of_adtEF hval τs h.2
    dsimp only [substGTyList, LLBC.TyList.hasBorrows]
    rw [hb, hbs]

theorem projOutputGen_subst_flat_expand_fanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hflatTvar : ∀ tp ∈ tps, tp.noBorrows = false →
      flatTvarShapeOkExpandFanout (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hinjLoan : PathFnInjective loanOf) (hinjSym : PathFnInjective symOf) :
    ∀ {Ω : GState} {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      tvarInEF tps τ = true →
      explicitRegsInEF fnRegs τ = true →
      noMutAroundBorrowsEF tps θ τ = true →
      adtTyArgsNoBorrowsEF tps τ = true →
      (∀ σ p, Ω.FreshLoan (loanOf σ p)) →
      (∀ σ p, Ω.FreshSym (symOf σ p)) →
      (∀ σ p ℓ, (v.containsLoan ℓ = true ∨ GAbsMap.containsLoan A P M ℓ) → loanOf σ p ≠ ℓ) →
      (∀ σ₀ p σ, (v.containsSym σ = true ∨ GAbsMap.containsSym A P M σ) → symOf σ₀ p ≠ σ) →
      LLBCSharp.ProjOutput (substGStateExpandFanout loanOf symOf tps θ Ω)
        (substGTySym θ τ) (substGValExpandPath loanOf symOf θ v)
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A M) := by
  intro Ω τ v A P M hp
  induction hp with
  | @symbolic τ σ hnoBor hfreshSym =>
    intro _ _ _ _ _ _ _ hnoSymOf
    have hb := substGTySym_hasBorrows_false_multi hval hnoBor
    have hfs := substGStateExpandFanout_freshSym_of_ne loanOf symOf tps θ
      (fun σ₀ p => hnoSymOf σ₀ p σ (Or.inl (by simp [GVal.containsSym]))) hfreshSym
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun _ => ([], [])) (fun _ => []) = fun _ => ([], []) := by
      funext r; dsimp only [lowerFlatAbsMapExpandFanout]
      split
      · rfl
      · cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
        | none => rfl
        | some tp =>
          simp [fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
          split <;> rfl
    rw [hmap]
    exact LLBCSharp.ProjOutput.symbolic hb hfs
  | @pair τ₀ τ₁ v₀ v₁ A₀ A₁ P₀ P₁ M₀ M₁ h₀ h₁ hdisj ih₀ ih₁ =>
    intro htv hexp_reg hnoMut hadt hfLoan hfSym hnoLoanOf hnoSymOf
    simp only [tvarInEF, explicitRegsInEF, noMutAroundBorrowsEF, adtTyArgsNoBorrowsEF, Bool.and_eq_true] at htv hexp_reg hnoMut hadt
    have hnoLoan₀ : ∀ σ p ℓ, (v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ) → loanOf σ p ≠ ℓ := by
      intro σ p ℓ h; apply hnoLoanOf σ p ℓ
      rcases h with h | h
      · exact Or.inl (by simp [GVal.containsLoan, h])
      · exact Or.inr (gabsMap_containsLoan_merge_left_ef h)
    have hnoLoan₁ : ∀ σ p ℓ, (v₁.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₁ P₁ M₁ ℓ) → loanOf σ p ≠ ℓ := by
      intro σ p ℓ h; apply hnoLoanOf σ p ℓ
      rcases h with h | h
      · exact Or.inl (by simp [GVal.containsLoan, h])
      · exact Or.inr (gabsMap_containsLoan_merge_right_ef h)
    have hnoSym₀ : ∀ σ₀ p σ, (v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ) → symOf σ₀ p ≠ σ := by
      intro σ₀ p σ h; apply hnoSymOf σ₀ p σ
      rcases h with h | h
      · exact Or.inl (by simp [GVal.containsSym, h])
      · exact Or.inr (gabsMap_containsSym_merge_left_ef h)
    have hnoSym₁ : ∀ σ₀ p σ, (v₁.containsSym σ = true ∨ GAbsMap.containsSym A₁ P₁ M₁ σ) → symOf σ₀ p ≠ σ := by
      intro σ₀ p σ h; apply hnoSymOf σ₀ p σ
      rcases h with h | h
      · exact Or.inl (by simp [GVal.containsSym, h])
      · exact Or.inr (gabsMap_containsSym_merge_right_ef h)
    have ih₀' := ih₀ htv.1 hexp_reg.1 hnoMut.1 hadt.1 hfLoan hfSym hnoLoan₀ hnoSym₀
    have ih₁' := ih₁ htv.2 hexp_reg.2 hnoMut.2 hadt.2 hfLoan hfSym hnoLoan₁ hnoSym₁
    have hdisj_c := disjProjOutput_lower_ef loanOf symOf tps fnRegs θ hinjLoan hinjSym
      hdisj hnoLoan₀ hnoLoan₁ hnoSym₀ hnoSym₁
    rw [lowerFlatAbsMapExpandFanout_append loanOf symOf tps fnRegs θ _ _ _ _
      (projOutputGen_adtOnly_ef h₀) (projOutputGen_adtOnly_ef h₁)]
    exact LLBCSharp.ProjOutput.pair ih₀' ih₁' hdisj_c
  | @shared ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    intro _ hexp_reg _ _ _ _ hnoLoanOf hnoSymOf
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp_reg
    have hb := substGTySym_hasBorrows_false_multi hval hnoBor
    have hflat := flatMut_of_hasBorrows_false_top _ hb
    have hnoRefInRef := hasBorrows_false_imp_noRefInRef_top _ hb
    have hnoTopRef := hasBorrows_false_imp_hasTopRef_false_top _ hb
    have hfs := substGStateExpandFanout_freshSym_of_ne loanOf symOf tps θ
      (fun σ₀ p => hnoSymOf σ₀ p σ (Or.inr ⟨ρ, Or.inl (by simp [GVal.containsSym])⟩)) hfreshSym
    have hfl := substGStateExpandFanout_freshLoan_of_ne loanOf symOf tps θ
      (fun σ₀ p => hnoLoanOf σ₀ p ℓ (Or.inl (by simp [GVal.containsLoan]))) hfreshLoan
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun r => (if r == ρ then [.loanShr ℓ (.sym σ τ)] else [], [])) (fun _ => []) =
        fun r => (if r == ρ then [.loanShr ℓ (LLBCSharp.Val.mkSym σ (substGTySym θ τ))] else [], []) := by
      funext r; dsimp only [lowerFlatAbsMapExpandFanout]
      split
      · by_cases hr : r = ρ
        · subst hr
          simp [LLBCSharp.Val.mkSym, hb, substGValExpandPath, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
        · simp [beq_false_of_ne hr, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
      · next hnot =>
        have hne : r ≠ ρ := fun heq => hnot (List.contains_iff_mem.mpr (heq ▸ hexp_reg.1))
        cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
        | none => simp [beq_false_of_ne hne]
        | some tp =>
          simp [beq_false_of_ne hne, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
          split <;> rfl
    rw [hmap]
    exact LLBCSharp.ProjOutput.shared hflat hfs hfl hnoRefInRef hnoTopRef
  | @mutPlain ρ τ σ ℓ hnoBor hfreshSym hfreshLoan =>
    intro _ hexp_reg _ _ _ _ hnoLoanOf hnoSymOf
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp_reg
    have hb := substGTySym_hasBorrows_false_multi hval hnoBor
    have hfs := substGStateExpandFanout_freshSym_of_ne loanOf symOf tps θ
      (fun σ₀ p => hnoSymOf σ₀ p σ (Or.inl (by simp [GVal.containsSym]))) hfreshSym
    have hfl := substGStateExpandFanout_freshLoan_of_ne loanOf symOf tps θ
      (fun σ₀ p => hnoLoanOf σ₀ p ℓ (Or.inl (by simp [GVal.containsLoan]))) hfreshLoan
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun r => (if r == ρ then [.loanMut ℓ τ] else [], [])) (fun _ => []) =
        fun r => (if r == ρ then [.loanMut ℓ (substGTySym θ τ)] else [], []) := by
      funext r; dsimp only [lowerFlatAbsMapExpandFanout]
      split
      · by_cases hr : r = ρ
        · subst hr; simp [substGValExpandPath, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
        · simp [beq_false_of_ne hr, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
      · next hnot =>
        have hne : r ≠ ρ := fun heq => hnot (List.contains_iff_mem.mpr (heq ▸ hexp_reg.1))
        cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
        | none => simp [beq_false_of_ne hne]
        | some tp =>
          simp [beq_false_of_ne hne, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
          split <;> rfl
    rw [hmap]
    exact LLBCSharp.ProjOutput.mut hb hfs hfl
  | @mutNestedTvar ρ tp r_tp ℓ σ htp hnb hreg _ hfreshSym hfreshLoan =>
    intro _ hexp_reg hnoMut _ _ _ hnoLoanOf hnoSymOf
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp_reg
    have hnp := noMutAroundBorrowsEF_refMut_not_pair hnd_id hnoMut htp hnb
    have hallNil : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
      hasBorrows_false_imp_allRegions_nil_top _ hnp.1
    have hfs := substGStateExpandFanout_freshSym_of_ne loanOf symOf tps θ
      (fun σ₀ p => hnoSymOf σ₀ p σ (Or.inl (by simp [GVal.containsSym]))) hfreshSym
    have hfl := substGStateExpandFanout_freshLoan_of_ne loanOf symOf tps θ
      (fun σ₀ p => hnoLoanOf σ₀ p ℓ (Or.inl (by simp [GVal.containsLoan]))) hfreshLoan
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun r => (if r == ρ then [.loanMut ℓ (.tvar tp.id)] else [], []))
        (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
        fun r => (if r == ρ then [.loanMut ℓ (substGTySym θ (.tvar tp.id))] else [], []) := by
      funext r; dsimp only [lowerFlatAbsMapExpandFanout]
      split
      · by_cases hr : r = ρ
        · subst hr; simp [substGValExpandPath, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
        · simp [beq_false_of_ne hr, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
      · next hnot =>
        have hne : r ≠ ρ := fun heq => hnot (List.contains_iff_mem.mpr (heq ▸ hexp_reg.1))
        cases hf : tps.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r) with
        | none => simp [beq_false_of_ne hne]
        | some tp' =>
          have hmem' := List.mem_of_find?_eq_some hf
          have hsat := List.find?_some (p := fun tp' : TyParamDecl => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r) hf
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hsat
          cases hreg' : tp'.implicitRegion with
          | none => simp [beq_false_of_ne hne, hreg']
          | some r_tp' =>
            have hid : tp'.id ≠ tp.id := fun heq => by
              have := nodup_find_eq_of_id_top hnd_id hmem' htp heq
              subst this; rw [hallNil] at hsat; cases hsat.2
            have hne_imp : r_tp' ≠ r_tp := fun heq =>
              himp_uniq tp htp tp' hmem' hid (by simp [hreg]) (by simp [hreg', heq, hreg])
            simp [beq_false_of_ne hne, hreg', beq_false_of_ne hne_imp,
              fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
    have hval_eq : substGValExpandPath loanOf symOf θ (.borrowMut ℓ (.symB σ (.tvar tp.id))) =
        .borrowMut ℓ (.sym σ (substGTySym θ (.tvar tp.id))) := by
      dsimp only [substGValExpandPath]
      congr 1
      cases hty : substGTySym θ (.tvar tp.id) <;>
        simp_all [expandSymBVal, LLBCSharp.Ty.hasBorrows]
    rw [hmap, hval_eq]
    exact LLBCSharp.ProjOutput.mut hnp.1 hfs hfl
  | @symProjTvar tp r_tp σ htp hnb hreg hfreshSym =>
    intro _ _ _ _ hfLoan hfSym _ hnoSymOf
    have hsh : flatTvarShapeOkExpandFanout (substGTySym θ (.tvar tp.id)) = true :=
      hflatTvar tp htp hnb
    have hfs := substGStateExpandFanout_freshSym_of_ne loanOf symOf tps θ
      (fun σ₀ p => hnoSymOf σ₀ p σ (Or.inl (by simp [GVal.containsSym]))) hfreshSym
    have hfs_p : ∀ p, (substGStateExpandFanout loanOf symOf tps θ Ω).FreshSym (symOf σ p) :=
      substGStateExpandFanout_freshSym_of_symOf loanOf symOf hinjSym tps θ hfreshSym hfSym
    have hfl_p : ∀ p, (substGStateExpandFanout loanOf symOf tps θ Ω).FreshLoan (loanOf σ p) :=
      substGStateExpandFanout_freshLoan_of_loanOf loanOf symOf hinjLoan tps θ hfreshSym hfLoan
    rw [lowerFlatAbsMapExpandFanout_symProjTvar_loans loanOf symOf tps fnRegs θ
      hval hnd_id himp_uniq σ htp hnb hreg hsh]
    exact projOutput_expandSymB_of_flatTvarShapeOk loanOf symOf hinjLoan hinjSym
      (substGStateExpandFanout loanOf symOf tps θ Ω) σ hfs hfs_p hfl_p [] _ hsh
  | @symProjAdt s σ hbor hregs hfreshSym =>
    intro htv hexp_reg hnoMut hadt _ _ _ hnoSymOf
    cases s with | mk nm args szm1 m fr se sy cp rs bms =>
    simp only [explicitRegsInEF, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hexp_reg
    have hta : (substGTyList θ args).hasBorrows = false :=
      substGTyList_hasBorrows_false_of_adtEF hval args (by simpa [adtTyArgsNoBorrowsEF] using hadt)
    have hb_adt : (substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms))).hasBorrows = true :=
      substGTySym_adt_hasBorrows_of_regs hregs
    have hflat_adt : (substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms))).flatMut = true :=
      substGTySym_flatMut_of_noMutAroundBorrowsEF hval htv hnoMut hadt
    have hfs := substGStateExpandFanout_freshSym_of_ne loanOf symOf tps θ
      (fun σ₀ p => hnoSymOf σ₀ p σ (Or.inl (by simp [GVal.containsSym]))) hfreshSym
    have hnone_cr : ∀ r, (substGTyList θ args).containsRegion r = false := fun r =>
      tyList_hasBorrows_false_containsRegion_false_top r _ hta
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun r => ([], if (GAdtSpec.mk nm args szm1 m fr se sy cp rs bms).regionArgs.contains r then
          [.projLoans σ (.adt (.mk nm args szm1 m fr se sy cp rs bms)) [r]] else []))
        (fun _ => []) =
        fun r => if (substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms))).containsRegion r then
          ([], [.projLoans σ (substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms))) [r]])
        else ([], []) := by
      funext r
      have hcr : (substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms))).containsRegion r =
          rs.contains r := by
        dsimp only [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.containsRegion]
        rw [LLBC.AdtSpec.containsRegion_eq]
        simp [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, hnone_cr r]
      rw [hcr]
      dsimp only [lowerFlatAbsMapExpandFanout, GAdtSpec.regionArgs]
      split
      · by_cases hmem : r ∈ rs
        · have hcon : rs.contains r = true := List.contains_iff_mem.mpr hmem
          have hm1 : mapRegion tps θ r = [r] := mapRegion_fnReg_eq tps fnRegs θ himp_fn (hexp_reg.1 r hmem)
          simp only [hcon, ↓reduceIte]
          cases rs with
          | nil => cases hmem
          | cons hd tl =>
            have h_er1 : ([r] : List LLBC.RegionVar).eraseDups = [r] := rfl
            simp [hm1, fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath,
              List.filterMap_nil, expandSymProjLoansVals, substGTySym, substGTy,
              LLBCSharp.toSymbolicTy, substGAdtSpec, substGAbsProjDedup?, mapRegionDedup,
              h_er1, flatTvarShapeOkExpandFanout, LLBCSharp.Ty.hasBorrows,
              LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs]
        · have hcon : rs.contains r = false := Bool.eq_false_iff.mpr (fun h => hmem (List.contains_iff_mem.mp h))
          simp only [hcon, Bool.false_eq_true, ↓reduceIte,
            fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath, List.map_nil]
          rfl
      · next hnot =>
        have hmem_f : r ∉ rs := fun h => hnot (List.contains_iff_mem.mpr (hexp_reg.1 r h))
        have hcon : rs.contains r = false := Bool.eq_false_iff.mpr (fun h => hmem_f (List.contains_iff_mem.mp h))
        simp only [hcon, Bool.false_eq_true, ↓reduceIte]
        cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
        | none => simp
        | some tp =>
          simp [fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
          split <;> rfl
    have hval_eq : substGValExpandPath loanOf symOf θ (.symB σ (.adt (.mk nm args szm1 m fr se sy cp rs bms))) =
        .symB σ (substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms))) := by
      have hhead : ∃ s' : LLBC.AdtSpec, substGTySym θ (.adt (.mk nm args szm1 m fr se sy cp rs bms)) = .adt s' :=
        ⟨_, rfl⟩
      rcases hhead with ⟨s', hs'⟩
      dsimp only [substGValExpandPath]
      rw [hs'] at hb_adt ⊢
      simp [expandSymBVal, hb_adt]
    rw [hmap, hval_eq]
    exact LLBCSharp.ProjOutput.symProj hb_adt hflat_adt hfs rfl rfl

theorem projOutputGenList_subst_flat_expand_fanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hflatTvar : ∀ tp ∈ tps, tp.noBorrows = false →
      flatTvarShapeOkExpandFanout (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hinjLoan : PathFnInjective loanOf) (hinjSym : PathFnInjective symOf) :
    ∀ {Ω : GState} {τs : List GTy} {vs : List GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGenList tps Ω τs vs A P M →
      (∀ τ ∈ τs, tvarInEF tps τ = true) →
      (∀ τ ∈ τs, explicitRegsInEF fnRegs τ = true) →
      (∀ τ ∈ τs, noMutAroundBorrowsEF tps θ τ = true) →
      (∀ τ ∈ τs, adtTyArgsNoBorrowsEF tps τ = true) →
      (∀ σ p, Ω.FreshLoan (loanOf σ p)) →
      (∀ σ p, Ω.FreshSym (symOf σ p)) →
      (∀ σ p ℓ, (vs.any (GVal.containsLoan ℓ) = true ∨ GAbsMap.containsLoan A P M ℓ) → loanOf σ p ≠ ℓ) →
      (∀ σ₀ p σ, (vs.any (GVal.containsSym σ) = true ∨ GAbsMap.containsSym A P M σ) → symOf σ₀ p ≠ σ) →
      LLBCSharp.ProjOutputList (substGStateExpandFanout loanOf symOf tps θ Ω)
        (τs.map (substGTySym θ)) (vs.map (substGValExpandPath loanOf symOf θ))
        (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A M) := by
  intro Ω τs vs A P M hlist
  induction hlist with
  | nil =>
    intro _ _ _ _ _ _ _ _
    have hmap : lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ
        (fun _ => ([], [])) (fun _ => []) = fun _ => ([], []) := by
      funext r; dsimp only [lowerFlatAbsMapExpandFanout]
      split
      · rfl
      · cases tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains r) with
        | none => rfl
        | some tp =>
          simp [fanoutExtraValsExpandPath, fanoutMappedProjsExpandPath]
          split <;> rfl
    rw [hmap]
    exact LLBCSharp.ProjOutputList.nil
  | @cons τ τs v vs A_h A_t P_h P_t M_h M_t hh ht hdisj iht =>
    intro htv hexp_reg hnoMut hadt hfLoan hfSym hnoLoanOf hnoSymOf
    have hnoLoan_h : ∀ σ p ℓ, (v.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_h P_h M_h ℓ) → loanOf σ p ≠ ℓ := by
      intro σ p ℓ h; apply hnoLoanOf σ p ℓ
      rcases h with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (gabsMap_containsLoan_merge_left_ef h)
    have hnoLoan_t : ∀ σ p ℓ, (vs.any (GVal.containsLoan ℓ) = true ∨ GAbsMap.containsLoan A_t P_t M_t ℓ) → loanOf σ p ≠ ℓ := by
      intro σ p ℓ h; apply hnoLoanOf σ p ℓ
      rcases h with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (gabsMap_containsLoan_merge_right_ef h)
    have hnoSym_h : ∀ σ₀ p σ, (v.containsSym σ = true ∨ GAbsMap.containsSym A_h P_h M_h σ) → symOf σ₀ p ≠ σ := by
      intro σ₀ p σ h; apply hnoSymOf σ₀ p σ
      rcases h with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (gabsMap_containsSym_merge_left_ef h)
    have hnoSym_t : ∀ σ₀ p σ, (vs.any (GVal.containsSym σ) = true ∨ GAbsMap.containsSym A_t P_t M_t σ) → symOf σ₀ p ≠ σ := by
      intro σ₀ p σ h; apply hnoSymOf σ₀ p σ
      rcases h with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (gabsMap_containsSym_merge_right_ef h)
    have hh_c := projOutputGen_subst_flat_expand_fanout loanOf symOf tps fnRegs θ
      hval hnd_id himp_fn himp_uniq hflatTvar hinjLoan hinjSym hh
      (htv _ List.mem_cons_self) (hexp_reg _ List.mem_cons_self)
      (hnoMut _ List.mem_cons_self) (hadt _ List.mem_cons_self)
      hfLoan hfSym hnoLoan_h hnoSym_h
    have ht_c := iht
      (fun τ h => htv τ (List.mem_cons_of_mem _ h))
      (fun τ h => hexp_reg τ (List.mem_cons_of_mem _ h))
      (fun τ h => hnoMut τ (List.mem_cons_of_mem _ h))
      (fun τ h => hadt τ (List.mem_cons_of_mem _ h))
      hfLoan hfSym hnoLoan_t hnoSym_t
    have hdisj_c := disjProjOutputList_lower_ef loanOf symOf tps fnRegs θ hinjLoan hinjSym
      hdisj hnoLoan_h hnoLoan_t hnoSym_h hnoSym_t
    rw [lowerFlatAbsMapExpandFanout_append loanOf symOf tps fnRegs θ _ _ _ _
      (projOutputGen_adtOnly_ef hh) (projOutputGenList_adtOnly_ef ht)]
    exact LLBCSharp.ProjOutputList.cons hh_c ht_c hdisj_c

/-! ## Section 2: `buildGenAbsList`, `GFunDecl`, `InitSymGen`, & `FinalSymGen` Lowering -/

private theorem toSymbolicFunDecl_substGFunDecl_regions_ef (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regions =
      instRegions gfd.tyParams gfd.regions θ := rfl

private theorem toSymbolicFunDecl_substGFunDecl_params_ef (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.params =
      gfd.params.map (fun (x, τ) => (x, substGTySym θ τ)) := by
  simp [substGFunDecl, LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
    LLBCSharp.toSymbolicVarTy, substGTySym, List.map_map, Function.comp_def]

private theorem toSymbolicFunDecl_substGFunDecl_locals_ef (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.locals =
      gfd.locals.map (fun (x, τ) => (x, substGTySym θ τ)) := by
  simp [substGFunDecl, LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
    LLBCSharp.toSymbolicVarTy, substGTySym, List.map_map, Function.comp_def]

private theorem toSymbolicFunDecl_substGFunDecl_retVar_ef (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.retVar = gfd.retVar := rfl

private theorem toSymbolicFunDecl_substGFunDecl_retTy_ef (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.retTy = substGTySym θ gfd.retTy := rfl

private theorem toSymbolicFunDecl_substGFunDecl_outlives_ef (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.outlives =
      instOutlives gfd.tyParams gfd.outlives θ := rfl

private theorem toSymbolicFunDecl_substGFunDecl_isPureShrCallee_ef (θ : TySubst) (gfd : GFunDecl) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee = true := rfl

private theorem dedupRegionsAux_cons_id_ef {seen xs : List LLBC.RegionVar}
    (hdisj : ∀ r ∈ xs, r ∉ seen) (hnd : xs.Nodup) :
    dedupRegionsAux seen xs = xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnd
    have ha_not : a ∉ seen := hdisj a List.mem_cons_self
    have hcon : seen.contains a = false := Bool.eq_false_iff.mpr (fun h => ha_not (List.contains_iff_mem.mp h))
    simp only [dedupRegionsAux, hcon, Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact ih (fun r hr hmem => by
      rcases List.mem_cons.mp hmem with rfl | hs
      · exact hnd.1 hr
      · exact hdisj r (List.mem_cons_of_mem _ hr) hs) hnd.2

theorem instRegions_eq_append_flat_ef {gfd : GFunDecl} {θ : TySubst}
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (_hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true) :
    instRegions gfd.tyParams gfd.regions θ =
      gfd.regions ++ gfd.implicitRegions.flatMap
        (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups) :=
  instRegions_eq_append_flat_multi hval hnd_id himp_complete

theorem flatExpandFanoutAbsIds_length {gfd : GFunDecl} {θ : TySubst}
    {absIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (himp_uniq : ∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    (flatExpandFanoutAbsIds gfd θ absIds mainImpIds).length =
      (instRegions gfd.tyParams gfd.regions θ).length := by
  rw [instRegions_eq_append_flat_ef hnd_id hval hnone himp_complete,
    flatExpandFanoutAbsIds, List.length_append, List.length_append, List.length_map, hlenAbs]
  congr 1
  have hmem_imp : ∀ p ∈ gfd.implicitRegions, p.1 ∈ gfd.tyParams := by
    intro p hp
    simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hp
    rcases hp with ⟨tp', htp', hopt⟩
    cases hnb : tp'.noBorrows
    · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
      rcases hopt with ⟨r', _, heq⟩; cases heq; exact htp'
    · simp [hnb] at hopt
  have hlen_sub : ∀ (mids : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
      mids.length = imps.length →
      (∀ p ∈ imps, p ∈ gfd.implicitRegions) →
      ((mids.zip (imps.map Prod.snd)).flatMap fun (aid, r_tp) =>
        match gfd.tyParams.find? (fun tp => tp.implicitRegion == some r_tp) with
        | some tp => (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map (fanoutAbsId aid)
        | none => []).length =
      (imps.flatMap fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups).length := by
    intro mids imps hl himps
    induction mids generalizing imps with
    | nil => cases imps <;> simp at hl ⊢
    | cons aid rest ih =>
      cases imps with
      | nil => simp at hl
      | cons p imps' =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        have hp_imp := himps p List.mem_cons_self
        have hp_tp := hmem_imp p hp_imp
        have hp_reg : p.1.implicitRegion = some p.2 := by
          simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hp_imp
          rcases hp_imp with ⟨tp', _, hopt⟩
          cases hnb : tp'.noBorrows
          · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
            rcases hopt with ⟨r', hr', heq⟩; cases heq; exact hr'
          · simp [hnb] at hopt
        have hfind : gfd.tyParams.find? (fun tp => tp.implicitRegion == some p.2) = some p.1 := by
          cases hf : gfd.tyParams.find? (fun tp => tp.implicitRegion == some p.2) with
          | none =>
            have hfalse := List.find?_eq_none.mp hf p.1 hp_tp
            simp [hp_reg] at hfalse
          | some tp' =>
            have hsat := List.find?_some (p := fun tp : TyParamDecl => tp.implicitRegion == some p.2) hf
            simp only [beq_iff_eq] at hsat
            by_cases hid : tp'.id = p.1.id
            · rw [nodup_find_eq_of_id_top hnd_id (List.mem_of_find?_eq_some hf) hp_tp hid]
            · exfalso; exact himp_uniq tp' (List.mem_of_find?_eq_some hf) p.1 hp_tp (fun h => hid h.symm)
                (by simp [hsat]) (hp_reg.trans hsat.symm)
        simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, hfind,
          List.length_append, List.length_map, List.length_range]
        congr 1
        exact ih imps' hl (fun q hq => himps q (List.mem_cons_of_mem _ hq))
  exact hlen_sub mainImpIds gfd.implicitRegions hlenImp (fun _ h => h)

private theorem nodup_map_inj_ef {α β : Type _} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at h ⊢
    exact ⟨fun ⟨y, hy, hyf⟩ => h.1 (hinj _ _ hyf ▸ hy), nodup_map_inj_ef hinj h.2⟩

private theorem nodup_map_fst_zip_ef {α β : Type _} :
    ∀ {xs : List α} {ys : List β}, xs.Nodup → ((xs.zip ys).map Prod.fst).Nodup
  | [], _, _ | _, [], _ => by simp
  | _ :: xs, _ :: ys, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.nodup_cons] at h ⊢
    exact ⟨fun hm => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hm
      exact h.1 (List.of_mem_zip hab).1, nodup_map_fst_zip_ef h.2⟩

theorem flatExpandFanoutAbsIds_nodup {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup) :
    (flatExpandFanoutAbsIds gfd θ absIds mainImpIds).Nodup := by
  have hnd_am : (absIds ++ mainImpIds).Nodup := by
    rw [List.nodup_append] at hnodupAll ⊢
    rcases hnodupAll with ⟨h1, h2, h3⟩
    rw [List.nodup_append] at h1
    refine ⟨h1.1, h2, fun a ha b hb heq => h3 a (List.mem_append_left _ ha) b hb heq⟩
  rw [List.nodup_append] at hnd_am
  dsimp only [flatExpandFanoutAbsIds]
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact nodup_map_inj_ef (fun x y h => (fanoutAbsId_inj h).1) hnd_am.1
  · have hnd_m := hnd_am.2.1
    have hsub_nd : ∀ (xs : List (LLBCSharp.AbsId × LLBC.RegionVar)),
        (xs.map Prod.fst).Nodup →
        (xs.flatMap fun (aid, r_tp) =>
          match gfd.tyParams.find? (fun tp => tp.implicitRegion == some r_tp) with
          | some tp => (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map (fanoutAbsId aid)
          | none => []).Nodup := by
      intro xs hxs
      induction xs with
      | nil => exact List.nodup_nil
      | cons p rest ih =>
        rcases p with ⟨aid, r_tp⟩
        simp only [List.map_cons, List.nodup_cons] at hxs
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hxs.2, ?_⟩
        · dsimp only
          cases gfd.tyParams.find? (fun tp => tp.implicitRegion == some r_tp) with
          | none => exact List.nodup_nil
          | some tp => exact nodup_map_inj_ef (fun x y h => (fanoutAbsId_inj h).2) List.nodup_range
        · intro x hx y hy heq
          subst heq
          dsimp only at hx
          have hx_aid : ∃ idx, fanoutAbsId aid idx = x := by
            cases hf : gfd.tyParams.find? (fun tp => tp.implicitRegion == some r_tp) with
            | none => rw [hf] at hx; cases hx
            | some tp =>
              rw [hf] at hx; obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx; exact ⟨idx, rfl⟩
          rw [List.mem_flatMap] at hy
          obtain ⟨⟨aid', r_tp'⟩, hmem', hy'⟩ := hy
          dsimp only at hy'
          have hy_aid : ∃ idx', fanoutAbsId aid' idx' = x := by
            cases hf : gfd.tyParams.find? (fun tp => tp.implicitRegion == some r_tp') with
            | none => rw [hf] at hy'; cases hy'
            | some tp =>
              rw [hf] at hy'; obtain ⟨idx', _, rfl⟩ := List.mem_map.mp hy'; exact ⟨idx', rfl⟩
          rcases hx_aid with ⟨idx, rfl⟩
          rcases hy_aid with ⟨idx', heq'⟩
          have haid_eq := (fanoutAbsId_inj heq').1
          exact hxs.1 (haid_eq ▸ List.mem_map.mpr ⟨(aid', r_tp'), hmem', rfl⟩)
    exact hsub_nd _ (nodup_map_fst_zip_ef hnd_m)
  · intro x hx y hy heq
    subst heq
    obtain ⟨aid₁, haid₁, hfeq₁⟩ := List.mem_map.mp hx
    rw [List.mem_flatMap] at hy
    obtain ⟨⟨aid₂, r_tp⟩, hmem₂, hy₂⟩ := hy
    have haid₂ := (List.of_mem_zip hmem₂).1
    cases hf : gfd.tyParams.find? (fun tp => tp.implicitRegion == some r_tp) with
    | none => rw [hf] at hy₂; cases hy₂
    | some tp =>
      rw [hf] at hy₂
      obtain ⟨idx, _, hfeq₂⟩ := List.mem_map.mp hy₂
      have heq_a := (fanoutAbsId_inj (hfeq₁.trans hfeq₂.symm)).1
      exact hnd_am.2.2 aid₁ haid₁ aid₂ haid₂ heq_a

private theorem llbcTy_allRegions_toSymbolic_ef (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).allRegions = τ.allRegions := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions, ih₀, ih₁]
  | ref _ _ ih | refMut _ _ ih | unsafeCell _ ih =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions, ih]
  | adt _ => rfl

mutual
private theorem mem_allRegions_substGTyList_of_ef {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_complete : ∀ tp ∈ tps, tp.noBorrows = false → tp.implicitRegion.isSome = true) :
    ∀ (xs : GTyList), tvarInListEF tps xs = true → explicitRegsInListEF fnRegs xs = true →
      ∀ r ∈ (substGTyList θ xs).allRegions,
        r ∈ fnRegs ++ (tps.filterMap fun tp =>
          if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).flatMap
          (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups)
  | .nil, _, _, _, hr => by cases hr
  | .cons τ τs, htv, hexp, r, hr => by
    simp only [tvarInListEF, explicitRegsInListEF, Bool.and_eq_true] at htv hexp
    dsimp only [substGTyList, LLBC.TyList.allRegions] at hr
    rcases List.mem_append.mp hr with hr₀ | hr₁
    · exact mem_allRegions_substGTySym_of_ef hval himp_complete τ htv.1 hexp.1 r (by
        simpa [substGTySym, llbcTy_allRegions_toSymbolic_ef] using hr₀)
    · exact mem_allRegions_substGTyList_of_ef hval himp_complete τs htv.2 hexp.2 r hr₁
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

private theorem mem_allRegions_substGTySym_of_ef {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_complete : ∀ tp ∈ tps, tp.noBorrows = false → tp.implicitRegion.isSome = true) :
    ∀ (τ : GTy), tvarInEF tps τ = true → explicitRegsInEF fnRegs τ = true →
      ∀ r ∈ (substGTySym θ τ).allRegions,
        r ∈ fnRegs ++ (tps.filterMap fun tp =>
          if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).flatMap
          (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups)
  | .bool, _, _, _, hr | .int, _, _, _, hr | .unit, _, _, _, hr => by cases hr
  | .pair τ₀ τ₁, htv, hexp, r, hr | .sum τ₀ τ₁, htv, hexp, r, hr => by
    simp only [tvarInEF, explicitRegsInEF, Bool.and_eq_true] at htv hexp
    dsimp only [substGTySym] at hr
    rw [llbcTy_allRegions_toSymbolic_ef] at hr
    dsimp only [substGTy, LLBC.Ty.allRegions] at hr
    rcases List.mem_append.mp hr with hr₀ | hr₁
    · exact mem_allRegions_substGTySym_of_ef hval himp_complete τ₀ htv.1 hexp.1 r (by
        simpa [substGTySym, llbcTy_allRegions_toSymbolic_ef] using hr₀)
    · exact mem_allRegions_substGTySym_of_ef hval himp_complete τ₁ htv.2 hexp.2 r (by
        simpa [substGTySym, llbcTy_allRegions_toSymbolic_ef] using hr₁)
  | .ref ρ τ, htv, hexp, r, hr | .refMut ρ τ, htv, hexp, r, hr => by
    simp only [tvarInEF, explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at htv hexp
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions,
      List.mem_cons] at hr
    rcases hr with rfl | hr_in
    · exact List.mem_append_left _ hexp.1
    · exact mem_allRegions_substGTySym_of_ef hval himp_complete τ htv hexp.2 r hr_in
  | .rawPtr _, _, _, _, hr => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions] at hr
  | .unsafeCell τ, htv, hexp, r, hr => by
    simp only [tvarInEF, explicitRegsInEF] at htv hexp
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions] at hr
    exact mem_allRegions_substGTySym_of_ef hval himp_complete τ htv hexp r hr
  | .adt (.mk nm args szm1 m fr se sy cp rs bms), htv, hexp, r, hr => by
    simp only [tvarInEF, explicitRegsInEF, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem] at htv hexp
    simp only [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.allRegions] at hr
    rw [LLBC.AdtSpec.allRegions_eq] at hr
    rcases List.mem_append.mp hr with hr_r | hr_a
    · exact List.mem_append_left _ (hexp.1 r hr_r)
    · exact mem_allRegions_substGTyList_of_ef hval himp_complete args htv hexp.2 r hr_a
  | .tvar α, htv, _, r, hr => by
    simp only [tvarInEF, List.any_eq_true, beq_iff_eq] at htv
    obtain ⟨tp, htp, rfl⟩ := htv
    dsimp only [substGTySym, substGTy] at hr
    cases hnb : tp.noBorrows
    · have his := himp_complete tp htp hnb
      cases hreg : tp.implicitRegion with
      | none => simp [hreg] at his
      | some r_tp =>
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(tp, r_tp), ?_, List.mem_eraseDups.mpr hr⟩)
        exact List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩
    · have hno : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false :=
        (hval tp htp).2.2.2.2.2.2.2.2.1 hnb
      rw [hasBorrows_false_imp_allRegions_nil_top _ hno] at hr; cases hr
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

/-! ### Section 2b: `GFunDecl`, `outerRegionsOfImplicit`, `buildGenAbsList`, `InitSymGen`, & `FinalSymGen` -/

theorem mem_allRegions_params_substGFunDecl_ef (gfd : GFunDecl) (θ : TySubst)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarInEF gfd.tyParams p.2 = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true) :
    ∀ p ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.params,
      ∀ r ∈ p.2.allRegions, r ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.regions := by
  intro p hp r hr
  rw [toSymbolicFunDecl_substGFunDecl_params_ef] at hp
  obtain ⟨⟨x, τ⟩, hmem, rfl⟩ := List.mem_map.mp hp
  rw [toSymbolicFunDecl_substGFunDecl_regions_ef,
    instRegions_eq_append_flat_ef hnd_id hval hnone himp_complete]
  exact mem_allRegions_substGTySym_of_ef hval himp_complete τ (hparamTvars _ hmem) (hparamExp _ hmem) r hr

theorem mem_allRegions_retTy_substGFunDecl_ef (gfd : GFunDecl) (θ : TySubst)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hretTvars : tvarInEF gfd.tyParams gfd.retTy = true)
    (hretExp : explicitRegsInEF gfd.regions gfd.retTy = true) :
    ∀ r ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.retTy.allRegions,
      r ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.regions := by
  intro r hr
  rw [toSymbolicFunDecl_substGFunDecl_retTy_ef] at hr
  rw [toSymbolicFunDecl_substGFunDecl_regions_ef,
    instRegions_eq_append_flat_ef hnd_id hval hnone himp_complete]
  exact mem_allRegions_substGTySym_of_ef hval himp_complete gfd.retTy hretTvars hretExp r hr

private theorem eraseDups_nil_of_nil_ef {α : Type _} [BEq α] :
    ∀ {xs : List α}, xs = [] → xs.eraseDups = []
  | _, rfl => rfl

theorem nestedInnerRegions_substGFunDecl_eq_nil_ef (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hparamTvars : ∀ p ∈ gfd.params, tvarInEF gfd.tyParams p.2 = true)
    (hretTvars : tvarInEF gfd.tyParams gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrowsEF gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrowsEF gfd.tyParams θ gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrowsEF gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrowsEF gfd.tyParams gfd.retTy = true) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegions = [] ∧
    LLBCSharp.hasSelfNestedMut (substGFunDecl θ gfd).toSymbolicFunDecl.params
      (substGFunDecl θ gfd).toSymbolicFunDecl.retTy = false := by
  have hflat_p : ∀ p ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.params, p.2.flatMut = true := by
    intro p hp
    rw [toSymbolicFunDecl_substGFunDecl_params_ef] at hp
    obtain ⟨⟨x, τ⟩, hmem, rfl⟩ := List.mem_map.mp hp
    exact substGTySym_flatMut_of_noMutAroundBorrowsEF hval
      (hparamTvars _ hmem) (hparamNoMut _ hmem) (hparamAdt _ hmem)
  have hflat_r : (substGFunDecl θ gfd).toSymbolicFunDecl.retTy.flatMut = true := by
    rw [toSymbolicFunDecl_substGFunDecl_retTy_ef]
    exact substGTySym_flatMut_of_noMutAroundBorrowsEF hval hretTvars hretNoMut hretAdt
  constructor
  · dsimp only [LLBCSharp.FunDecl.nestedInnerRegions]
    rw [List.filter_eq_nil_iff]
    intro ρ _
    dsimp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.FunDecl.outerRegionsOfInner,
      LLBCSharp.outerRegionsOfInner]
    have h1 : ((substGFunDecl θ gfd).toSymbolicFunDecl.params.flatMap
        (fun (_, τ) => τ.collectNestedOuterRegions ρ)) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro p hp
      exact collectNestedOuterRegions_eq_nil_of_flatMut_top ρ p.2 (hflat_p p hp)
    have h2 : (substGFunDecl θ gfd).toSymbolicFunDecl.retTy.collectNestedOuterRegions ρ = [] :=
      collectNestedOuterRegions_eq_nil_of_flatMut_top ρ _ hflat_r
    have h0 : ((substGFunDecl θ gfd).toSymbolicFunDecl.params.flatMap
        (fun (_, τ) => τ.collectNestedOuterRegions ρ) ++
        (substGFunDecl θ gfd).toSymbolicFunDecl.retTy.collectNestedOuterRegions ρ).eraseDups = [] :=
      eraseDups_nil_of_nil_ef (by rw [h1, h2]; rfl)
    rw [h0]; simp
  · simp only [LLBCSharp.hasSelfNestedMut, Bool.or_eq_false_iff, List.any_eq_false]
    exact ⟨fun p hp => by
      simpa using hasSelfNestedMut_eq_false_of_flatMut_top p.2 (hflat_p p hp),
      hasSelfNestedMut_eq_false_of_flatMut_top _ hflat_r⟩

theorem outlives_substGFunDecl_eq_nil_ef (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = []) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.outlives = [] := by
  rw [toSymbolicFunDecl_substGFunDecl_outlives_ef, instOutlives, hout, List.nil_append,
    List.flatMap_eq_nil_iff]
  intro tp htp
  rw [hval.nonStaticRegions_eq_allRegions htp]
  cases hnb : tp.noBorrows
  · cases hb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows
    · rw [hasBorrows_false_imp_allRegions_nil_top _ hb]; rfl
    · simp [htpOut tp htp hnb hb]
  · have hno := (hval tp htp).2.2.2.2.2.2.2.2.1 hnb
    rw [hasBorrows_false_imp_allRegions_nil_top _ hno]; rfl

mutual
private theorem containsRegion_false_of_hasBorrows_false_list_ef (tps : List TyParamDecl)
    (fnRegs : List LLBC.RegionVar) (r_tp : LLBC.RegionVar)
    (hnot : r_tp ∉ fnRegs)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ (xs : GTyList), tvarInListEF tps xs = true → explicitRegsInListEF fnRegs xs = true →
      adtTyArgsNoBorrowsListEF tps xs = true → xs.containsRegion tps r_tp = false
  | .nil, _, _, _ => rfl
  | .cons τ τs, htv, hexp, hadt => by
    simp only [tvarInListEF, explicitRegsInListEF, adtTyArgsNoBorrowsListEF,
      Bool.and_eq_true, Bool.not_eq_true'] at htv hexp hadt
    simp only [GTyList.containsRegion, Bool.or_eq_false_iff]
    exact ⟨containsRegion_false_of_hasBorrows_false_ef tps fnRegs r_tp hnot hnone τ
      htv.1 hexp.1 hadt.1.1 hadt.1.2,
      containsRegion_false_of_hasBorrows_false_list_ef tps fnRegs r_tp hnot hnone τs
        htv.2 hexp.2 hadt.2⟩
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

private theorem containsRegion_false_of_hasBorrows_false_ef (tps : List TyParamDecl)
    (fnRegs : List LLBC.RegionVar) (r_tp : LLBC.RegionVar)
    (hnot : r_tp ∉ fnRegs)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ (τ : GTy), tvarInEF tps τ = true → explicitRegsInEF fnRegs τ = true →
      τ.hasBorrowsOf tps = false → adtTyArgsNoBorrowsEF tps τ = true →
      τ.containsRegion tps r_tp = false
  | .bool, _, _, _, _ | .int, _, _, _, _ | .unit, _, _, _, _ | .rawPtr _, _, _, _, _ => rfl
  | .pair τ₀ τ₁, htv, hexp, hbor, hadt | .sum τ₀ τ₁, htv, hexp, hbor, hadt => by
    simp only [tvarInEF, explicitRegsInEF, GTy.hasBorrowsOf, adtTyArgsNoBorrowsEF,
      Bool.and_eq_true, Bool.or_eq_false_iff] at htv hexp hbor hadt
    simp only [GTy.containsRegion, Bool.or_eq_false_iff]
    exact ⟨containsRegion_false_of_hasBorrows_false_ef tps fnRegs r_tp hnot hnone τ₀ htv.1 hexp.1 hbor.1 hadt.1,
      containsRegion_false_of_hasBorrows_false_ef tps fnRegs r_tp hnot hnone τ₁ htv.2 hexp.2 hbor.2 hadt.2⟩
  | .ref _ _, _, _, hbor, _ | .refMut _ _, _, _, hbor, _ => by
    simp [GTy.hasBorrowsOf] at hbor
  | .unsafeCell τ, htv, hexp, hbor, hadt => by
    simp only [tvarInEF, explicitRegsInEF, adtTyArgsNoBorrowsEF] at htv hexp hadt
    exact containsRegion_false_of_hasBorrows_false_ef tps fnRegs r_tp hnot hnone τ htv hexp hbor hadt
  | .adt (.mk nm args szm1 m fr se sy cp rs bms), htv, hexp, hbor, hadt => by
    simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at hbor
    simp only [tvarInEF, explicitRegsInEF, adtTyArgsNoBorrowsEF, Bool.and_eq_true] at htv hexp hadt
    simp only [GTy.containsRegion, GAdtSpec.containsRegion, Bool.or_eq_false_iff]
    refine ⟨?_, containsRegion_false_of_hasBorrows_false_list_ef tps fnRegs r_tp hnot hnone args htv hexp.2 hadt⟩
    cases rs with
    | nil => rfl
    | cons _ _ => simp at hbor
  | .tvar α, htv, _, hbor, _ => by
    simp only [tvarInEF, List.any_eq_true, beq_iff_eq] at htv
    obtain ⟨tp, htp, rfl⟩ := htv
    dsimp only [GTy.containsRegion, GTy.hasBorrowsOf] at hbor ⊢
    cases hf : tps.find? (·.id == tp.id) with
    | none => rfl
    | some tp' =>
      have hnb' : tp'.noBorrows = true := by simpa [hf] using hbor
      have hmem' := List.mem_of_find?_eq_some hf
      dsimp only
      rw [hnone tp' hmem' hnb']; rfl
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

mutual
private theorem containsRegion_false_of_subst_hasBorrows_false_list_ef (tps : List TyParamDecl)
    (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp₀ : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp₀ : tp₀ ∈ tps) (hreg₀ : tp₀.implicitRegion = some r_tp)
    (hnot : r_tp ∉ fnRegs)
    (hb_tp : (LLBCSharp.toSymbolicTy (θ tp₀.id)).hasBorrows = true) :
    ∀ (xs : GTyList), adtTyArgsNoBorrowsListEF tps xs = true →
      explicitRegsInListEF fnRegs xs = true → (substGTyList θ xs).hasBorrows = false →
      xs.containsRegion tps r_tp = false
  | .nil, _, _, _ => rfl
  | .cons τ τs, hadt, hexp, hb => by
    simp only [adtTyArgsNoBorrowsListEF, explicitRegsInListEF, Bool.and_eq_true,
      Bool.not_eq_true'] at hadt hexp
    dsimp only [substGTyList, LLBC.TyList.hasBorrows] at hb
    rw [Bool.or_eq_false_iff] at hb
    have hb₀ : (substGTySym θ τ).hasBorrows = false := by
      simpa [substGTySym, toSymbolicTy_hasBorrows_top] using hb.1
    simp only [GTyList.containsRegion, Bool.or_eq_false_iff]
    exact ⟨containsRegion_false_of_subst_hasBorrows_false_ef tps fnRegs θ hval hnd_id himp_uniq
        htp₀ hreg₀ hnot hb_tp τ hadt.1.2 hexp.1 hb₀,
      containsRegion_false_of_subst_hasBorrows_false_list_ef tps fnRegs θ hval hnd_id himp_uniq
        htp₀ hreg₀ hnot hb_tp τs hadt.2 hexp.2 hb.2⟩
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)

private theorem containsRegion_false_of_subst_hasBorrows_false_ef (tps : List TyParamDecl)
    (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp₀ : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp₀ : tp₀ ∈ tps) (hreg₀ : tp₀.implicitRegion = some r_tp)
    (hnot : r_tp ∉ fnRegs)
    (hb_tp : (LLBCSharp.toSymbolicTy (θ tp₀.id)).hasBorrows = true) :
    ∀ (τ : GTy), adtTyArgsNoBorrowsEF tps τ = true →
      explicitRegsInEF fnRegs τ = true → (substGTySym θ τ).hasBorrows = false →
      τ.containsRegion tps r_tp = false
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ => rfl
  | .pair τ₀ τ₁, hadt, hexp, hb | .sum τ₀ τ₁, hadt, hexp, hb => by
    simp only [adtTyArgsNoBorrowsEF, explicitRegsInEF, Bool.and_eq_true] at hadt hexp
    have hbp : (substGTySym θ τ₀).hasBorrows = false ∧ (substGTySym θ τ₁).hasBorrows = false := by
      simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] at hb
      exact hb
    simp only [GTy.containsRegion, Bool.or_eq_false_iff]
    exact ⟨containsRegion_false_of_subst_hasBorrows_false_ef tps fnRegs θ hval hnd_id himp_uniq
        htp₀ hreg₀ hnot hb_tp τ₀ hadt.1 hexp.1 hbp.1,
      containsRegion_false_of_subst_hasBorrows_false_ef tps fnRegs θ hval hnd_id himp_uniq
        htp₀ hreg₀ hnot hb_tp τ₁ hadt.2 hexp.2 hbp.2⟩
  | .ref _ _, _, _, hb | .refMut _ _, _, _, hb => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] at hb
  | .unsafeCell τ, hadt, hexp, hb => by
    simp only [adtTyArgsNoBorrowsEF, explicitRegsInEF] at hadt hexp
    exact containsRegion_false_of_subst_hasBorrows_false_ef tps fnRegs θ hval hnd_id himp_uniq
      htp₀ hreg₀ hnot hb_tp τ hadt hexp (by
        simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] using hb)
  | .adt (.mk nm args szm1 m fr se sy cp rs bms), hadt, hexp, hb => by
    simp only [adtTyArgsNoBorrowsEF, explicitRegsInEF, Bool.and_eq_true] at hadt hexp
    have hrs : rs = [] := by
      cases rs with
      | nil => rfl
      | cons hd tl =>
        have hbt := substGTySym_adt_hasBorrows_of_regs (θ := θ)
          (s := .mk nm args szm1 m fr se sy cp (hd :: tl) bms) (by simp [GAdtSpec.regionArgs])
        rw [hbt] at hb; cases hb
    have hta : (substGTyList θ args).hasBorrows = false :=
      substGTyList_hasBorrows_false_of_adtEF hval args hadt
    simp only [GTy.containsRegion, GAdtSpec.containsRegion, Bool.or_eq_false_iff]
    exact ⟨by simp [hrs],
      containsRegion_false_of_subst_hasBorrows_false_list_ef tps fnRegs θ hval hnd_id himp_uniq
        htp₀ hreg₀ hnot hb_tp args hadt hexp.2 hta⟩
  | .tvar α, _, _, hb => by
    dsimp only [GTy.containsRegion]
    cases hf : tps.find? (·.id == α) with
    | none => rfl
    | some tp =>
      have hsat : tp.id = α := by simpa using List.find?_some (p := fun x : TyParamDecl => x.id == α) hf
      subst hsat
      cases hreg : tp.implicitRegion with
      | none => simp [hreg]
      | some r =>
        by_cases heq : r = r_tp
        · exfalso
          have hmem := List.mem_of_find?_eq_some hf
          have hid : tp.id = tp₀.id := Classical.byContradiction fun hne =>
            himp_uniq tp hmem tp₀ htp₀ (fun h => hne h.symm) (by simp [hreg]) (hreg₀.trans (heq ▸ hreg.symm))
          rw [hid] at hb
          simp only [substGTySym, substGTy] at hb
          rw [hb] at hb_tp; cases hb_tp
        · simp [hreg, beq_false_of_ne heq]
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

private theorem collectOuterOfImplicit_eq_nil_of_hasBorrows_false_ef (r_tp : LLBC.RegionVar)
    (tps : List TyParamDecl) :
    ∀ τ : GTy, τ.hasBorrowsOf tps = false → τ.collectOuterOfImplicit r_tp tps = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .tvar _, _ => rfl
  | .ref _ _, hb | .refMut _ _, hb => by simp [GTy.hasBorrowsOf] at hb
  | .unsafeCell τ, hb => collectOuterOfImplicit_eq_nil_of_hasBorrows_false_ef r_tp tps τ hb
  | .pair τ₀ τ₁, hb | .sum τ₀ τ₁, hb => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at hb
    exact eraseDups_nil_of_nil_ef (by
      rw [collectOuterOfImplicit_eq_nil_of_hasBorrows_false_ef r_tp tps τ₀ hb.1,
        collectOuterOfImplicit_eq_nil_of_hasBorrows_false_ef r_tp tps τ₁ hb.2]; rfl)

private theorem collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false_ef (r_tp : LLBC.RegionVar)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ τ : GTy, (substGTySym θ τ).hasBorrows = false → τ.collectOuterOfImplicit r_tp tps = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .tvar _, _ => rfl
  | .ref _ _, hb | .refMut _ _, hb => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] at hb
  | .unsafeCell τ, hb =>
    collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false_ef r_tp tps θ τ (by
      simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] using hb)
  | .pair τ₀ τ₁, hb | .sum τ₀ τ₁, hb => by
    have hbp : (substGTySym θ τ₀).hasBorrows = false ∧ (substGTySym θ τ₁).hasBorrows = false := by
      simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] at hb
      exact hb
    exact eraseDups_nil_of_nil_ef (by
      rw [collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false_ef r_tp tps θ τ₀ hbp.1,
        collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false_ef r_tp tps θ τ₁ hbp.2]; rfl)

private theorem collectOuterOfImplicit_eq_nil_of_ef (tps : List TyParamDecl)
    (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubstMulti tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp₀ : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp₀ : tp₀ ∈ tps) (hreg₀ : tp₀.implicitRegion = some r_tp)
    (hb_tp : (LLBCSharp.toSymbolicTy (θ tp₀.id)).hasBorrows = true) :
    ∀ τ : GTy, tvarInEF tps τ = true → explicitRegsInEF fnRegs τ = true →
      noMutAroundBorrowsEF tps θ τ = true → adtTyArgsNoBorrowsEF tps τ = true →
      τ.collectOuterOfImplicit r_tp tps = []
  | .bool, _, _, _, _ | .int, _, _, _, _ | .unit, _, _, _, _
  | .rawPtr _, _, _, _, _ | .adt _, _, _, _, _ | .tvar _, _, _, _, _ => rfl
  | .pair τ₀ τ₁, htv, hexp, hnoMut, hadt | .sum τ₀ τ₁, htv, hexp, hnoMut, hadt => by
    simp only [tvarInEF, explicitRegsInEF, noMutAroundBorrowsEF, adtTyArgsNoBorrowsEF, Bool.and_eq_true] at htv hexp hnoMut hadt
    exact eraseDups_nil_of_nil_ef (by
      rw [collectOuterOfImplicit_eq_nil_of_ef tps fnRegs θ hval hnd_id hnone himp_fn himp_uniq htp₀ hreg₀ hb_tp τ₀ htv.1 hexp.1 hnoMut.1 hadt.1,
        collectOuterOfImplicit_eq_nil_of_ef tps fnRegs θ hval hnd_id hnone himp_fn himp_uniq htp₀ hreg₀ hb_tp τ₁ htv.2 hexp.2 hnoMut.2 hadt.2]; rfl)
  | .ref _ τ, htv, hexp, hnoMut, hadt => by
    simp only [tvarInEF, explicitRegsInEF, noMutAroundBorrowsEF, adtTyArgsNoBorrowsEF, Bool.and_eq_true] at htv hexp hnoMut hadt
    exact collectOuterOfImplicit_eq_nil_of_ef tps fnRegs θ hval hnd_id hnone himp_fn himp_uniq htp₀ hreg₀ hb_tp τ htv hexp.2 hnoMut hadt
  | .unsafeCell τ, htv, hexp, hnoMut, hadt => by
    simp only [tvarInEF, explicitRegsInEF, noMutAroundBorrowsEF, adtTyArgsNoBorrowsEF,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htv hexp hnoMut hadt
    rcases hnoMut.2 with hb0 | hbs
    · exact collectOuterOfImplicit_eq_nil_of_hasBorrows_false_ef r_tp tps τ hb0
    · exact collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false_ef r_tp tps θ τ hbs
  | .refMut _ τ, htv, hexp, hnoMut, hadt => by
    simp only [tvarInEF, explicitRegsInEF, noMutAroundBorrowsEF, adtTyArgsNoBorrowsEF,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at htv hexp hnoMut hadt
    dsimp only [GTy.collectOuterOfImplicit]
    rcases hnoMut.2 with hb0 | ⟨hbs, _⟩
    · have hcr := containsRegion_false_of_hasBorrows_false_ef tps fnRegs r_tp (himp_fn tp₀ htp₀ r_tp hreg₀) hnone τ htv hexp.2 hb0 hadt
      have hco := collectOuterOfImplicit_eq_nil_of_hasBorrows_false_ef r_tp tps τ hb0
      simp [hcr, hco]
    · have hcr := containsRegion_false_of_subst_hasBorrows_false_ef tps fnRegs θ hval hnd_id himp_uniq
        htp₀ hreg₀ (himp_fn tp₀ htp₀ r_tp hreg₀) hb_tp τ hadt hexp.2 hbs
      have hco := collectOuterOfImplicit_eq_nil_of_subst_hasBorrows_false_ef r_tp tps θ τ hbs
      simp [hcr, hco]
theorem substGStateExpandFanout_empty (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) :
    substGStateExpandFanout loanOf symOf tps θ (GState.mk [] [] 0 0 0) = LLBCSharp.State.empty := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · rfl

theorem substGStateExpandFanout_bindVars (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) :
    ∀ (ps : List (LLBC.Var × GVal)),
      substGStateExpandFanout loanOf symOf tps θ (Ω.bindVars ps) =
        (substGStateExpandFanout loanOf symOf tps θ Ω).bindVars
          (ps.map (fun (x, v) => (x, substGValExpandPath loanOf symOf θ v)))
  | [] => rfl
  | (x, v) :: rest => by
    dsimp only [GState.bindVars, LLBCSharp.State.bindVars, List.map_cons]
    rw [substGStateExpandFanout_bindVars loanOf symOf tps θ (Ω.setIdent (.var x) v) rest,
      substGStateExpandFanout_setIdent loanOf symOf tps θ]
    rfl

theorem substGStateExpandFanout_bindBotVars (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) :
    ∀ (ls : List (LLBC.Var × GTy)),
      substGStateExpandFanout loanOf symOf tps θ (Ω.bindBotVars ls) =
        (substGStateExpandFanout loanOf symOf tps θ Ω).bindBotVars
          (ls.map (fun (x, τ) => (x, substGTySym θ τ)))
  | [] => rfl
  | (x, τ) :: rest => by
    dsimp only [GState.bindBotVars, LLBCSharp.State.bindBotVars, List.map_cons]
    rw [substGStateExpandFanout_bindBotVars loanOf symOf tps θ (Ω.setIdent (.var x) (.bot τ)) rest,
      substGStateExpandFanout_setIdent loanOf symOf tps θ]
    rfl

theorem substGStateExpandFanout_pushAbsList_of_nil (loanOf : PathLoanFn) (symOf : PathSymFn)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} (habs : Ω.abs = []) (As : List GRegionAbs) :
    substGStateExpandFanout loanOf symOf tps θ (Ω.pushAbsList As) =
      (substGStateExpandFanout loanOf symOf tps θ Ω).pushAbsList
        (substGAbsListExpandFanoutAux loanOf symOf tps θ (mkFanoutMeta tps θ As) As) := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · simp [substGStateExpandFanout, GState.pushAbsList, LLBCSharp.State.pushAbsList, habs,
      mkFanoutMeta, substGAbsListExpandFanoutAux]

def AdtOnlyProjsInA_ef (A : LLBC.RegionVar → List GVal × List GAbsProj) : Prop :=
  ∀ r p, p ∈ (A r).2 →
    match p with
    | .projBorrows _ (.adt _) _ => True
    | .projLoans _ (.adt _) _ => True
    | _ => False

theorem adtOnlyProjsInA_of_initExternGen_ef {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy} {A P M}, InitExternGen tps Ω τ A P M → AdtOnlyProjsInA_ef A
  | _, _, _, _, .symbolic _ => fun _ _ hp => by cases hp
  | _, _, _, _, .pair h₀ h₁ _ _ => fun r p hp =>
    (List.mem_append.mp hp).elim (adtOnlyProjsInA_of_initExternGen_ef h₀ r p) (adtOnlyProjsInA_of_initExternGen_ef h₁ r p)
  | _, _, _, _, .shared _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, .mutPlain _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, .mutNestedTvar _ _ _ _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, .symProjTvar _ _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, .symProjAdt (s := s) _ _ _ => fun r p hp => by
    dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; trivial
    · cases hp

theorem adtOnlyProjsInA_of_initExternGenList_ef {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τs : List GTy} {A P M}, InitExternGenList tps Ω τs A P M → AdtOnlyProjsInA_ef A
  | _, _, _, _, .nil => fun _ _ hp => by cases hp
  | _, _, _, _, .cons hh ht _ _ => fun r p hp =>
    (List.mem_append.mp hp).elim (adtOnlyProjsInA_of_initExternGen_ef hh r p) (adtOnlyProjsInA_of_initExternGenList_ef ht r p)

theorem adtOnlyProjsInA_of_projOutputGen_ef {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A P M}, ProjOutputGen tps Ω τ v A P M → AdtOnlyProjsInA_ef A
  | _, _, _, _, _, .symbolic _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, _, .pair h₀ h₁ _ => fun r p hp =>
    (List.mem_append.mp hp).elim (adtOnlyProjsInA_of_projOutputGen_ef h₀ r p) (adtOnlyProjsInA_of_projOutputGen_ef h₁ r p)
  | _, _, _, _, _, .shared _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, _, .mutPlain _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, _, .mutNestedTvar _ _ _ _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, _, .symProjTvar _ _ _ _ => fun _ _ hp => by cases hp
  | _, _, _, _, _, .symProjAdt (s := s) _ _ _ => fun r p hp => by
    dsimp only at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp; trivial
    · cases hp

theorem adtOnlyProjsInA_of_projOutputGenList_ef {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τs : List GTy} {vs : List GVal} {A P M},
      ProjOutputGenList tps Ω τs vs A P M → AdtOnlyProjsInA_ef A
  | _, _, _, _, _, .nil => fun _ _ hp => by cases hp
  | _, _, _, _, _, .cons hh ht _ => fun r p hp =>
    (List.mem_append.mp hp).elim (adtOnlyProjsInA_of_projOutputGen_ef hh r p) (adtOnlyProjsInA_of_projOutputGenList_ef ht r p)

private theorem fanoutExtraVals_eq_nil_of_adtOnly_ef (loanOf : PathLoanFn)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {ps : List GAbsProj},
      (∀ p ∈ ps, match p with | .projBorrows _ (.adt _) _ | .projLoans _ (.adt _) _ => True | _ => False) →
      fanoutExtraValsExpandPath loanOf tps θ none ps = []
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have ih := fanoutExtraVals_eq_nil_of_adtOnly_ef loanOf tps θ (fun q hq => h q (List.mem_cons_of_mem _ hq))
    cases p with
    | projBorrows σ τ R =>
      cases τ with
      | adt _ =>
        change (if (!(List.flatMap (mapRegion tps θ) R).isEmpty) = true then
            expandSymProjBorrowsVals loanOf σ none [] (substGTySym θ (.adt _))
          else []) ++ fanoutExtraValsExpandPath loanOf tps θ none ps = []
        rw [ih, List.append_nil]
        dsimp only [substGTySym, expandSymProjBorrowsVals]
        split <;> rfl
      | _ => cases hp
    | projLoans σ τ R =>
      cases τ with
      | adt _ =>
        change (if (!(List.flatMap (mapRegion tps θ) R).isEmpty) = true then
            expandSymProjLoansVals loanOf σ none [] (substGTySym θ (.adt _))
          else []) ++ fanoutExtraValsExpandPath loanOf tps θ none ps = []
        rw [ih, List.append_nil]
        dsimp only [substGTySym, expandSymProjLoansVals]
        split <;> rfl
      | _ => cases hp
    | _ => cases hp

private theorem substGAbsListExpandFanoutAux_append_of_noPipe_ef (loanOf : PathLoanFn)
    (symOf : PathSymFn) (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta) :
    ∀ (xs ys : List GRegionAbs), (∀ A ∈ xs, A.isPipe = false) →
      substGAbsListExpandFanoutAux loanOf symOf tps θ metaList (xs ++ ys) =
        substGAbsListExpandFanoutAux loanOf symOf tps θ metaList xs ++
        substGAbsListExpandFanoutAux loanOf symOf tps θ metaList ys
  | [], ys, _ => by simp [substGAbsListExpandFanoutAux]
  | [A], [], _ => by simp [substGAbsListExpandFanoutAux]
  | [A], B :: ys, h => by
    have hnp := h A List.mem_cons_self
    simp [substGAbsListExpandFanoutAux, isFanoutPipeMainPair, hnp]
  | A₁ :: A₂ :: rest, ys, h => by
    have hnp := h A₁ List.mem_cons_self
    have ih := substGAbsListExpandFanoutAux_append_of_noPipe_ef loanOf symOf tps θ metaList (A₂ :: rest) ys
      (fun B hB => h B (List.mem_cons_of_mem _ hB))
    simp only [List.cons_append, substGAbsListExpandFanoutAux, isFanoutPipeMainPair]
    simp only [hnp, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hca : A₂ :: (rest ++ ys) = (A₂ :: rest) ++ ys := rfl
    rw [hca, ih, List.append_assoc]

private theorem zip_map_fst_snd_eq_ef {α β γ : Type _} (f : α → γ) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      ((xs.zip ys).map (fun p => f p.1)).zip ((xs.zip ys).map Prod.snd) =
        (xs.map f).zip ys
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [zip_map_fst_snd_eq_ef f xs ys h]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem collectOuterOfImplicit_mem_regions_ef (r_tp : LLBC.RegionVar) (tps : List TyParamDecl)
    (fnRegs : List LLBC.RegionVar) :
    ∀ τ : GTy, explicitRegsInEF fnRegs τ = true →
      ∀ ρ ∈ τ.collectOuterOfImplicit r_tp tps, ρ ∈ fnRegs
  | .bool, _, _, h | .int, _, _, h | .unit, _, _, h
  | .rawPtr _, _, _, h | .adt _, _, _, h | .tvar _, _, _, h => by cases h
  | .pair τ₀ τ₁, hexp, ρ, h | .sum τ₀ τ₁, hexp, ρ, h => by
    simp only [explicitRegsInEF, Bool.and_eq_true] at hexp
    have hm := List.mem_append.mp (List.mem_eraseDups.mp h)
    exact hm.elim
      (collectOuterOfImplicit_mem_regions_ef r_tp tps fnRegs τ₀ hexp.1 ρ)
      (collectOuterOfImplicit_mem_regions_ef r_tp tps fnRegs τ₁ hexp.2 ρ)
  | .ref _ τ, hexp, ρ, h => by
    simp only [explicitRegsInEF, Bool.and_eq_true] at hexp
    exact collectOuterOfImplicit_mem_regions_ef r_tp tps fnRegs τ hexp.2 ρ h
  | .unsafeCell τ, hexp, ρ, h => by
    simp only [explicitRegsInEF] at hexp
    exact collectOuterOfImplicit_mem_regions_ef r_tp tps fnRegs τ hexp ρ h
  | .refMut ρ' τ_in, hexp, ρ, h => by
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp
    dsimp only [GTy.collectOuterOfImplicit] at h
    split at h
    · have hm := List.mem_cons.mp (List.mem_eraseDups.mp h)
      rcases hm with rfl | hrest
      · exact hexp.1
      · exact collectOuterOfImplicit_mem_regions_ef r_tp tps fnRegs τ_in hexp.2 ρ hrest
    · exact collectOuterOfImplicit_mem_regions_ef r_tp tps fnRegs τ_in hexp.2 ρ h

private theorem mem_fst_of_mem_zipIdx_ef {α : Type _} {a : α} :
    ∀ {xs : List α} {k i : Nat}, (a, i) ∈ xs.zipIdx k → a ∈ xs
  | _ :: xs, _, _, .head _ => .head _
  | _ :: xs, _, _, .tail _ h => .tail _ (mem_fst_of_mem_zipIdx_ef h)

private theorem zip_range_map_fanoutAbsId_ef {α : Type _} (aid : LLBCSharp.AbsId) :
    ∀ (xs : List α) (k : Nat),
      ((List.range xs.length).map (fun i => fanoutAbsId aid (k + i))).zip xs =
        (xs.zipIdx k).map (fun (c, idx) => (fanoutAbsId aid idx, c))
  | [], _ => rfl
  | x :: xs, k => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.zipIdx_cons, List.zip_cons_cons]
    congr 1
    have ih := zip_range_map_fanoutAbsId_ef aid xs (k + 1)
    simpa [Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using ih

theorem buildGenAbsList_subst_flat_expand_fanout
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    (gfd : GFunDecl) (θ : TySubst)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (himp_uniq : ∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hparamTvars : ∀ p ∈ gfd.params, tvarInEF gfd.tyParams p.2 = true)
    (hretTvars : tvarInEF gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true)
    (hretExp : explicitRegsInEF gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrowsEF gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrowsEF gfd.tyParams θ gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrowsEF gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrowsEF gfd.tyParams gfd.retTy = true)
    {A_main : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_pipe M_imp : LLBC.RegionVar → List GAbsProj}
    {impLinks : LLBC.RegionVar → List GInternalLink}
    (hadtOnly : AdtOnlyProjsInA_ef A_main)
    (hnoOuter : ∀ r, gfd.outerRegionsOfImplicit r = [] → impLinks r = []) :
    let A_in := buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp (fun _ => []) impLinks
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    let A_c := lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_main M_imp
    substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ (mkFanoutMeta gfd.tyParams θ A_in) A_in =
      ((flatExpandFanoutAbsIds gfd θ absIds mainImpIds).zip fd.regions).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (A_c ρ).1
          projs := (A_c ρ).2
          noPureShr := !fd.isPureShrCallee }) := by
  have hnd_all := hnodupAll
  rw [List.nodup_append] at hnodupAll
  rcases hnodupAll with ⟨hnd_ap, hnd_m, hdisj_ap_m⟩
  rw [List.nodup_append] at hnd_ap
  rcases hnd_ap with ⟨hnd_a, hnd_p, hdisj_a_p⟩
  have hnd_regs := (List.nodup_append.mp hnodupRegs).1
  have hnd_imps := (List.nodup_append.mp hnodupRegs).2.1
  have himp_fn : ∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions := by
    intro tp htp r_tp hreg hmem
    have hnb : tp.noBorrows = false := by
      cases hb : tp.noBorrows
      · rfl
      · rw [hnone tp htp hb] at hreg; cases hreg
    have himp_mem : r_tp ∈ gfd.implicitRegions.map Prod.snd :=
      List.mem_map.mpr ⟨(tp, r_tp), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
    exact (List.nodup_append.mp hnodupRegs).2.2 r_tp hmem r_tp himp_mem rfl
  have hpure : (!(substGFunDecl θ gfd).toSymbolicFunDecl.isPureShrCallee) = false := by
    rw [toSymbolicFunDecl_substGFunDecl_isPureShrCallee_ef]; rfl
  have houter_erased : ∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp →
      gfd.outerRegionsOfImplicit r_tp ≠ [] →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false := by
    intro tp htp r_tp hreg hne
    cases hb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows
    · rfl
    · exfalso; apply hne
      have hp_nil : (gfd.params.flatMap (fun (_, τ) => τ.collectOuterOfImplicit r_tp gfd.tyParams)) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro ⟨x, τ⟩ hx
        exact collectOuterOfImplicit_eq_nil_of_ef gfd.tyParams gfd.regions θ hval hnd_id
          hnone himp_fn himp_uniq htp hreg hb τ (hparamTvars _ hx) (hparamExp _ hx) (hparamNoMut _ hx) (hparamAdt _ hx)
      have hr_nil : gfd.retTy.collectOuterOfImplicit r_tp gfd.tyParams = [] :=
        collectOuterOfImplicit_eq_nil_of_ef gfd.tyParams gfd.regions θ hval hnd_id
          hnone himp_fn himp_uniq htp hreg hb gfd.retTy hretTvars hretExp hretNoMut hretAdt
      exact eraseDups_nil_of_nil_ef (by dsimp only; rw [hp_nil, hr_nil]; rfl)
  have hfind_tp : ∀ p ∈ gfd.implicitRegions,
      gfd.tyParams.find? (fun tp => tp.implicitRegion == some p.2) = some p.1 ∧
      p.1 ∈ gfd.tyParams ∧ p.1.noBorrows = false ∧ p.1.implicitRegion = some p.2 := by
    intro p hp
    have hsub : p.1 ∈ gfd.tyParams ∧ p.1.noBorrows = false ∧ p.1.implicitRegion = some p.2 := by
      simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hp
      rcases hp with ⟨tp', htp', hopt⟩
      cases hnb : tp'.noBorrows
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
        rcases hopt with ⟨r', hr', heq⟩; cases heq; exact ⟨htp', hnb, hr'⟩
      · simp [hnb] at hopt
    refine ⟨?_, hsub⟩
    cases hf : gfd.tyParams.find? (fun tp => tp.implicitRegion == some p.2) with
    | none =>
      have hfalse := List.find?_eq_none.mp hf p.1 hsub.1
      simp [hsub.2.2] at hfalse
    | some tp' =>
      have hsat := List.find?_some (p := fun tp : TyParamDecl => tp.implicitRegion == some p.2) hf
      simp only [beq_iff_eq] at hsat
      by_cases hid : tp'.id = p.1.id
      · rw [nodup_find_eq_of_id_top hnd_id (List.mem_of_find?_eq_some hf) hsub.1 hid]
      · exfalso; exact himp_uniq tp' (List.mem_of_find?_eq_some hf) p.1 hsub.1 (fun h => hid h.symm)
          (by simp [hsat]) (hsub.2.2.trans hsat.symm)
  let pipePairs := pipeIds.zip (gfd.implicitRegions.map Prod.snd)
  let impMainPairs := mainImpIds.zip (gfd.implicitRegions.map Prod.snd)
  let explicitAbs : List GRegionAbs := (absIds.zip gfd.regions).map fun (aid, ρ) =>
    let outEdges := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
        (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
      (pipePairs.find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == r_in)).map Prod.fst
    { absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
      waitsOn := [], edgeOutIds := outEdges, isImplicit := false, isPipe := false }
  let implicitAbs : List GRegionAbs := (gfd.implicitRegions.map Prod.snd).flatMap fun r_tp =>
    let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
      ((absIds.zip gfd.regions).find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == ρ)).map Prod.fst)
    let id_main := ((impMainPairs.find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == r_tp)).map Prod.fst).getD 0
    if outers.isEmpty then
      [ { absId := id_main, regions := [r_tp],
          vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
          projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
          waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false } ]
    else
      let id_pipe := ((pipePairs.find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == r_tp)).map Prod.fst).getD 0
      [ { absId := id_pipe, regions := [r_tp],
          vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
          projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
          waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
        { absId := id_main, regions := [r_tp],
          vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
          projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
          waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false } ]
  have hA_in_def : buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp (fun _ => []) impLinks =
      explicitAbs ++ implicitAbs := rfl
  have hexp_np : ∀ A ∈ explicitAbs, A.isPipe = false := by
    intro A hA; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hA; rfl
  dsimp only
  rw [hA_in_def, substGAbsListExpandFanoutAux_append_of_noPipe_ef loanOf symOf gfd.tyParams θ _ explicitAbs implicitAbs hexp_np]
  let metaList := mkFanoutMeta gfd.tyParams θ (explicitAbs ++ implicitAbs)
  have hmeta_edge_nil : ∀ r_in id_e,
      (pipePairs.find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == r_in)).map Prod.fst = some id_e →
      ∀ m ∈ metaList, m.1 ≠ id_e := by
    intro r_in id_e hf m hm heq
    rw [Option.map_eq_some_iff] at hf
    rcases hf with ⟨⟨id_p, r_p⟩, hfp, rfl⟩
    have hid_pipe : id_p ∈ pipeIds := (List.of_mem_zip (List.mem_of_find?_eq_some hfp)).1
    dsimp only [metaList, mkFanoutMeta] at hm
    rw [List.mem_filterMap] at hm
    rcases hm with ⟨B, hB, hopt⟩
    have hner : B.isErased gfd.tyParams θ = false := by
      cases he : B.isErased gfd.tyParams θ <;> simp_all
    have hm_eq : m.1 = B.absId := by
      simp only [hner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hopt
      exact (congrArg Prod.fst hopt).symm
    rw [hm_eq] at heq
    rcases List.mem_append.mp hB with hB_e | hB_i
    · obtain ⟨⟨aid, ρ⟩, hap, rfl⟩ := List.mem_map.mp hB_e
      exact hdisj_a_p aid (List.of_mem_zip hap).1 id_p hid_pipe heq
    · rw [List.mem_flatMap] at hB_i
      rcases hB_i with ⟨r_tp, hr_tp, hB_in⟩
      obtain ⟨⟨tp, r_tp'⟩, hp_imp, hr_eq⟩ := List.mem_map.mp hr_tp
      dsimp only at hr_eq; subst hr_eq
      obtain ⟨_, htp, _, hreg⟩ := hfind_tp (tp, r_tp') hp_imp
      dsimp only at hB_in
      split at hB_in
      · simp only [List.mem_singleton] at hB_in; subst hB_in
        dsimp only at heq
        cases hf_m : impMainPairs.find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == r_tp') with
        | none =>
          exfalso
          have hmem_zip : ∃ x ∈ impMainPairs, x.2 = r_tp' := by
            have hz : impMainPairs.map Prod.snd = gfd.implicitRegions.map Prod.snd :=
              List.map_snd_zip (by simp [hlenImp])
            rw [← hz, List.mem_map] at hr_tp
            obtain ⟨x, hx, hxq⟩ := hr_tp; exact ⟨x, hx, hxq⟩
          obtain ⟨x, hx, hxq⟩ := hmem_zip
          have hfalse := List.find?_eq_none.mp hf_m x hx
          simp [hxq] at hfalse
        | some q =>
          rw [hf_m] at heq
          simp only [Option.map_some, Option.getD_some] at heq
          have hid_m := (List.of_mem_zip (List.mem_of_find?_eq_some hf_m)).1
          exact hdisj_ap_m id_p (List.mem_append_right _ hid_pipe) q.1 hid_m heq.symm
      · next hout =>
        have houter_ne : gfd.outerRegionsOfImplicit r_tp' ≠ [] := by
          intro heq0
          have : ((gfd.outerRegionsOfImplicit r_tp').filterMap (fun ρ =>
              ((absIds.zip gfd.regions).find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == ρ)).map Prod.fst)).isEmpty = true := by
            simp [heq0]
          exact hout this
        have hno := houter_erased tp htp r_tp' hreg houter_ne
        have hallNil : (LLBCSharp.toSymbolicTy (θ (tp, r_tp').1.id)).allRegions = [] :=
          hasBorrows_false_imp_allRegions_nil_top _ hno
        have hmap_nil : mapRegion gfd.tyParams θ r_tp' = [] := by
          rw [mapRegion_eq_allRegions_of_imp gfd.tyParams θ hnd_id himp_uniq htp hreg]
          exact hallNil
        rcases List.mem_cons.mp hB_in with rfl | hB2
        · simp [GRegionAbs.isErased, List.flatMap_cons, hmap_nil] at hner
        · rw [List.mem_singleton] at hB2; subst hB2
          simp [GRegionAbs.isErased, List.flatMap_cons, hmap_nil] at hner
  have hexp_eq : substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList explicitAbs =
      ((absIds.map (fun aid => fanoutAbsId aid 0)).zip gfd.regions).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_main M_imp ρ).1
          projs := (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_main M_imp ρ).2
          noPureShr := !((substGFunDecl θ gfd).toSymbolicFunDecl).isPureShrCallee }) := by
    let mkExp : LLBCSharp.AbsId × LLBC.RegionVar → GRegionAbs := fun (aid, ρ) =>
      { absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
        waitsOn := [],
        edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
            (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
          (pipePairs.find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == r_in)).map Prod.fst,
        isImplicit := false, isPipe := false }
    have hloop : ∀ xs : List (LLBCSharp.AbsId × LLBC.RegionVar),
        (∀ p ∈ xs, p.2 ∈ gfd.regions) →
        substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList (xs.map mkExp) =
        ((xs.map (fun p => fanoutAbsId p.1 0)).zip (xs.map Prod.snd)).map (fun (id, ρ) =>
          { absId := id
            regions := [ρ]
            vals := (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_main M_imp ρ).1
            projs := (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_main M_imp ρ).2
            noPureShr := !((substGFunDecl θ gfd).toSymbolicFunDecl).isPureShrCallee }) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons hd rest ih0 =>
        obtain ⟨aid, ρ⟩ := hd
        intro hxs
        have hρ := hxs (aid, ρ) List.mem_cons_self
        have ih := ih0 (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
        have hm1 : mapRegion gfd.tyParams θ ρ = [ρ] := mapRegion_fnReg_eq gfd.tyParams gfd.regions θ himp_fn hρ
        have her : (mkExp (aid, ρ)).isErased gfd.tyParams θ = false := by
          simp [mkExp, GRegionAbs.isErased, hm1]
        have hedge : (mkExp (aid, ρ)).edgeOutIds.flatMap (mapFanoutTargetIds metaList false [ρ] 0) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro id_e hid_e
          dsimp only [mkExp] at hid_e
          rw [List.mem_filterMap] at hid_e
          rcases hid_e with ⟨r_in, _, hf_in⟩
          dsimp only [mapFanoutTargetIds]
          have hfn_none : metaList.find? (fun e => e.1 == id_e) = none :=
            List.find?_eq_none.mpr (fun m hm => by
              simp only [beq_iff_eq]
              exact hmeta_edge_nil r_in id_e hf_in m hm)
          rw [hfn_none]
        have hex_nil : fanoutExtraValsExpandPath loanOf gfd.tyParams θ none (A_main ρ).2 = [] :=
          fanoutExtraVals_eq_nil_of_adtOnly_ef loanOf gfd.tyParams θ (hadtOnly ρ)
        have hcons_eq : substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList
            (mkExp (aid, ρ) :: rest.map mkExp) =
            substGRegionAbsExpandFanout? loanOf symOf gfd.tyParams θ metaList (mkExp (aid, ρ)) ++
            substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList (rest.map mkExp) := by
          cases rest with
          | nil => rfl
          | cons _ _ =>
            simp [substGAbsListExpandFanoutAux, isFanoutPipeMainPair, mkExp]
        change substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList
            (mkExp (aid, ρ) :: rest.map mkExp) = _
        rw [hcons_eq, ih]
        have hstep1 : substGRegionAbsExpandFanout? loanOf symOf gfd.tyParams θ metaList (mkExp (aid, ρ)) =
            [ { absId := fanoutAbsId aid 0,
                regions := [ρ],
                vals := (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_main M_imp ρ).1,
                projs := (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_main M_imp ρ).2,
                noPureShr := !((substGFunDecl θ gfd).toSymbolicFunDecl).isPureShrCallee } ] := by
          let expR : GRegionAbs := mkExp (aid, ρ)
          have her' : expR.isErased gfd.tyParams θ = false := her
          dsimp only [expR, mkExp] at her'
          dsimp only [substGRegionAbsExpandFanout?, mkExp, GRegionAbs.isFannedOut, GRegionAbs.fanoutRegions]
          have hr_dedup : (mapRegionDedup gfd.tyParams θ ρ).eraseDups = [ρ] := by
            simp only [mapRegionDedup, hm1]; rfl
          simp only [her', Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, hr_dedup, Bool.false_and]
          dsimp only [mkExp] at hedge
          dsimp only [substGRegionAbsOneExpandPath]
          simp only [GRegionAbs.isFannedOut, Bool.false_and, List.flatMap_nil, hedge, List.map_nil,
            beq_self_eq_true, ↓reduceIte, lowerFlatAbsMapExpandFanout, List.contains_iff_mem.mpr hρ,
            hpure, hex_nil, List.append_nil]
        rw [hstep1, List.singleton_append, List.map_cons, List.map_cons, List.zip_cons_cons, List.map_cons]
    exact (hloop (absIds.zip gfd.regions) (fun q hq => (List.of_mem_zip hq).2)).trans
      (by rw [zip_map_fst_snd_eq_ef (fun aid => fanoutAbsId aid 0) absIds gfd.regions hlenAbs])
  have himp_eq : substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList implicitAbs =
      (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).flatMap fun (aid, r_tp) =>
          match gfd.tyParams.find? (fun tp => tp.implicitRegion == some r_tp) with
          | some tp => (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map (fanoutAbsId aid)
          | none => []).zip (gfd.implicitRegions.flatMap fun p =>
          (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups)).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_main M_imp ρ).1
          projs := (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_main M_imp ρ).2
          noPureShr := !((substGFunDecl θ gfd).toSymbolicFunDecl).isPureShrCallee }) := by
    let impBody : LLBC.RegionVar → List GRegionAbs := fun r_tp =>
      let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
        ((absIds.zip gfd.regions).find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == ρ)).map Prod.fst)
      let id_main := ((impMainPairs.find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == r_tp)).map Prod.fst).getD 0
      if outers.isEmpty then
        [ { absId := id_main, regions := [r_tp],
            vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
            projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
            waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false } ]
      else
        let id_pipe := ((pipePairs.find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == r_tp)).map Prod.fst).getD 0
        [ { absId := id_pipe, regions := [r_tp],
            vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
            projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
            waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
          { absId := id_main, regions := [r_tp],
            vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
            projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
            waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false } ]
    have hloop_imp : ∀ (mids : List LLBCSharp.AbsId) (imps : List (TyParamDecl × LLBC.RegionVar)),
        mids.length = imps.length →
        (∀ p ∈ imps, p ∈ gfd.implicitRegions) →
        (∀ p ∈ imps, ((impMainPairs.find? (fun (q : LLBCSharp.AbsId × LLBC.RegionVar) => q.2 == p.2)).map Prod.fst).getD 0 =
          (((mids.zip (imps.map Prod.snd)).find? (fun (q : LLBCSharp.AbsId × LLBC.RegionVar) => q.2 == p.2)).map Prod.fst).getD 0) →
        (imps.map Prod.snd).Nodup →
        substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList
          ((imps.map Prod.snd).flatMap impBody) =
        (((mids.zip (imps.map Prod.snd)).flatMap fun (aid, r_tp) =>
            match gfd.tyParams.find? (fun tp => tp.implicitRegion == some r_tp) with
            | some tp => (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map (fanoutAbsId aid)
            | none => []).zip (imps.flatMap fun p =>
            (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups)).map (fun (id, ρ) =>
          { absId := id
            regions := [ρ]
            vals := (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_main M_imp ρ).1
            projs := (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_main M_imp ρ).2
            noPureShr := !((substGFunDecl θ gfd).toSymbolicFunDecl).isPureShrCallee }) := by
      intro mids imps hl himp_sub hfind_sub hnd_s
      induction mids generalizing imps with
      | nil => cases imps <;> simp at hl ⊢; rfl
      | cons aid_m rest_m ih =>
        cases imps with
        | nil => simp at hl
        | cons p imps' =>
          simp only [List.length_cons, Nat.succ.injEq] at hl
          simp only [List.map_cons, List.nodup_cons] at hnd_s
          have hp_imp := himp_sub p List.mem_cons_self
          obtain ⟨hf_tp, htp, hnb, hreg⟩ := hfind_tp p hp_imp
          have hid_main_eq : ((impMainPairs.find? (fun (q : LLBCSharp.AbsId × LLBC.RegionVar) => q.2 == p.2)).map Prod.fst).getD 0 =
              aid_m := by
            rw [hfind_sub p List.mem_cons_self]
            simp
          have ih' := ih imps' hl (fun q hq => himp_sub q (List.mem_cons_of_mem _ hq))
            (fun q hq => by
              have hne_q : q.2 ≠ p.2 := fun h => hnd_s.1 (h ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
              rw [hfind_sub q (List.mem_cons_of_mem _ hq)]
              simp [List.zip_cons_cons, beq_false_of_ne hne_q.symm]) hnd_s.2
          have hmap_r : mapRegion gfd.tyParams θ p.2 = (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions :=
            mapRegion_eq_allRegions_of_imp gfd.tyParams θ hnd_id himp_uniq htp hreg
          rw [List.map_cons, List.flatMap_cons, List.zip_cons_cons, List.flatMap_cons, List.flatMap_cons]
          dsimp only
          rw [hf_tp]
          by_cases hout : ((gfd.outerRegionsOfImplicit p.2).filterMap (fun ρ =>
              ((absIds.zip gfd.regions).find? (fun (q : LLBCSharp.AbsId × LLBC.RegionVar) => q.2 == ρ)).map Prod.fst)).isEmpty = true
          · have houter_nil : gfd.outerRegionsOfImplicit p.2 = [] := by
              cases ho : gfd.outerRegionsOfImplicit p.2 with
              | nil => rfl
              | cons ρ₀ rest₀ =>
                exfalso
                have hmem_ρ₀ : ρ₀ ∈ gfd.regions := by
                  have hsub0 : ρ₀ ∈ gfd.outerRegionsOfImplicit p.2 := by rw [ho]; exact List.mem_cons_self
                  simp only [GFunDecl.outerRegionsOfImplicit] at hsub0
                  rcases List.mem_append.mp (List.mem_eraseDups.mp hsub0) with hp0 | hr0
                  · rw [List.mem_flatMap] at hp0
                    obtain ⟨⟨_, τ⟩, hτ, hco⟩ := hp0
                    exact collectOuterOfImplicit_mem_regions_ef p.2 gfd.tyParams gfd.regions τ (hparamExp _ hτ) ρ₀ hco
                  · exact collectOuterOfImplicit_mem_regions_ef p.2 gfd.tyParams gfd.regions gfd.retTy hretExp ρ₀ hr0
                have hex_p : ∃ a, (a, ρ₀) ∈ absIds.zip gfd.regions := by
                  have hz : (absIds.zip gfd.regions).map Prod.snd = gfd.regions :=
                    List.map_snd_zip (Nat.le_of_eq hlenAbs.symm)
                  rw [← hz, List.mem_map] at hmem_ρ₀
                  obtain ⟨⟨a, ρ₁⟩, hmem, rfl⟩ := hmem_ρ₀
                  exact ⟨a, hmem⟩
                cases hf_a : (absIds.zip gfd.regions).find? (fun (q : LLBCSharp.AbsId × LLBC.RegionVar) => q.2 == ρ₀) with
                | none =>
                  obtain ⟨a, ha⟩ := hex_p
                  have := List.find?_eq_none.mp hf_a (a, ρ₀) ha
                  simp at this
                | some q =>
                  simp [ho, hf_a] at hout
            have hlnk := hnoOuter p.2 houter_nil
            let A_c : GRegionAbs :=
              { absId := aid_m, regions := [p.2], vals := [], projs := M_imp p.2,
                waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }
            have himp_head : impBody p.2 = [A_c] := by
              dsimp only [impBody]
              simp only [hout, ↓reduceIte, hid_main_eq, hlnk, List.flatMap_nil, List.append_nil, A_c]
            rw [himp_head, List.singleton_append]
            have hhead_c : substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList
                (A_c :: (imps'.map Prod.snd).flatMap impBody) =
                substGRegionAbsExpandFanout? loanOf symOf gfd.tyParams θ metaList A_c ++
                substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList ((imps'.map Prod.snd).flatMap impBody) := by
              have hnp : A_c.isPipe = false := rfl
              have hbase : substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList [A_c] =
                  substGRegionAbsExpandFanout? loanOf symOf gfd.tyParams θ metaList A_c := rfl
              simpa only [hbase, List.singleton_append] using substGAbsListExpandFanoutAux_append_of_noPipe_ef
                loanOf symOf gfd.tyParams θ metaList [A_c] ((imps'.map Prod.snd).flatMap impBody) (fun B hB => by
                  rw [List.mem_singleton] at hB; subst hB; exact hnp)
            rw [hhead_c, ih']
            clear hhead_c ih' ih
            dsimp only [substGRegionAbsExpandFanout?, GRegionAbs.isErased, GRegionAbs.fanoutRegions, A_c]
            have hfan_eq : (mapRegionDedup gfd.tyParams θ p.2).eraseDups =
                (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups := by
              dsimp only [mapRegionDedup]
              rw [hmap_r]
              exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmap_r, hfan_eq,
              GRegionAbs.isFannedOut]
            cases hall : (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups with
            | nil =>
              have hnil_raw : (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions = [] := by
                cases hraw : (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions with
                | nil => rfl
                | cons a _ =>
                  have ha : a ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups :=
                    List.mem_eraseDups.mpr (by rw [hraw]; exact List.mem_cons_self)
                  rw [hall] at ha; cases ha
              simp [hnil_raw]
            | cons c cs =>
              have hne_raw : (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.isEmpty = false := by
                cases hraw : (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions with
                | nil => simp [hraw, List.eraseDups_nil] at hall
                | cons _ _ => rfl
              have hzip_len : ((List.range (c :: cs).length).map (fanoutAbsId aid_m)).length = (c :: cs).length := by
                simp
              rw [List.zip_append hzip_len, List.map_append]
              congr 1
              have hzr := zip_range_map_fanoutAbsId_ef aid_m (c :: cs) 0
              simp only [Nat.zero_add] at hzr
              rw [hzr, List.map_map]
              have hne_c : (true && (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.isEmpty) = false := by
                simp [hne_raw]
              have hlen1 : (true && [p.2].length == 1) = true := rfl
              simp only [hne_c, Bool.false_eq_true, ↓reduceIte, hlen1, Function.comp_def]
              apply List.map_congr_left
              intro ⟨r_c, idx⟩ hr_c
              have hr_mem : r_c ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions := by
                refine List.mem_eraseDups.mp ?_
                rw [hall]; exact mem_fst_of_mem_zipIdx_ef hr_c
              have hr_not_fn : r_c ∉ gfd.regions := (hval p.1 htp).2.2.2.2.2.2.2.2.2.1 r_c hr_mem
              have hcon_fn : gfd.regions.contains r_c = false :=
                Bool.eq_false_iff.mpr (fun h => hr_not_fn (List.contains_iff_mem.mp h))
              have hfind_c : gfd.tyParams.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r_c) =
                  some p.1 := by
                cases hf' : gfd.tyParams.find? (fun tp' => !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r_c) with
                | none =>
                  have hf_none := List.find?_eq_none.mp hf' p.1 htp
                  simp [hnb, hr_mem] at hf_none
                | some tp' =>
                  have hsat' := List.find?_some (p := fun tp' : TyParamDecl =>
                    !tp'.noBorrows && (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains r_c) hf'
                  simp only [Bool.and_eq_true, List.contains_iff_mem] at hsat'
                  by_cases hid' : tp'.id = p.1.id
                  · rw [nodup_find_eq_of_id_top hnd_id (List.mem_of_find?_eq_some hf') htp hid']
                  · exfalso; exact (hval p.1 htp).2.2.2.2.2.2.2.2.2.2.1 tp'
                      (List.mem_of_find?_eq_some hf') hid' r_c hr_mem hsat'.2
              simp only [substGRegionAbsOneExpandPath, lowerFlatAbsMapExpandFanout,
                hcon_fn, Bool.false_eq_true, ↓reduceIte, hfind_c, hreg, List.flatMap_nil,
                List.map_nil, hpure]
              by_cases h0 : (idx == 0) = true <;> simp [h0]
          · have hout_ne : gfd.outerRegionsOfImplicit p.2 ≠ [] := by
              intro h0; simp [h0] at hout
            have hno := houter_erased p.1 htp p.2 hreg hout_ne
            have hallNil := hasBorrows_false_imp_allRegions_nil_top _ hno
            simp only [hallNil, List.eraseDups_nil, List.length_nil, List.range_zero,
              List.map_nil, List.nil_append]
            have hmap_nil : mapRegion gfd.tyParams θ p.2 = [] := by
              rw [hmap_r, hallNil]
            let outers := (gfd.outerRegionsOfImplicit p.2).filterMap (fun ρ =>
              ((absIds.zip gfd.regions).find? (fun (q : LLBCSharp.AbsId × LLBC.RegionVar) => q.2 == ρ)).map Prod.fst)
            let id_pipe := ((pipePairs.find? (fun (q : LLBCSharp.AbsId × LLBC.RegionVar) => q.2 == p.2)).map Prod.fst).getD 0
            let A₁ : GRegionAbs :=
              { absId := id_pipe, regions := [p.2],
                vals := (impLinks p.2).flatMap GInternalLink.pipeVals,
                projs := P_pipe p.2 ++ (impLinks p.2).flatMap (GInternalLink.pipeProjs p.2),
                waitsOn := outers, edgeOutIds := [aid_m], isImplicit := true, isPipe := true }
            let A₂ : GRegionAbs :=
              { absId := aid_m, regions := [p.2],
                vals := (impLinks p.2).flatMap GInternalLink.mainVals,
                projs := M_imp p.2 ++ (impLinks p.2).flatMap (GInternalLink.mainProjs p.2),
                waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false }
            have himp_head : impBody p.2 = [A₁, A₂] := by
              dsimp only [impBody]
              rw [ite_eq_right hout]
              simp [hid_main_eq, A₁, A₂, outers, id_pipe]
            rw [himp_head]
            simp only [List.cons_append, List.nil_append]
            have haux_cons : ∀ tail,
                A₁.isErased gfd.tyParams θ = true → A₂.isErased gfd.tyParams θ = true →
                substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList (A₁ :: A₂ :: tail) =
                  substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList tail := by
              intro tail he₁ he₂
              have hs1 : substGRegionAbsExpandFanout? loanOf symOf gfd.tyParams θ metaList A₁ = [] := by
                simp [substGRegionAbsExpandFanout?, he₁]
              have hs2 : substGRegionAbsExpandFanout? loanOf symOf gfd.tyParams θ metaList A₂ = [] := by
                simp [substGRegionAbsExpandFanout?, he₂]
              have htail_a2 : substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList (A₂ :: tail) =
                  substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ metaList tail := by
                cases tail with
                | nil => exact hs2
                | cons B bs =>
                  have hnp2 : A₂.isPipe = false := rfl
                  simp [substGAbsListExpandFanoutAux, isFanoutPipeMainPair, hnp2, hs2]
              by_cases hp : isFanoutPipeMainPair A₁ A₂ = true
              · simp [substGAbsListExpandFanoutAux, hp, hs1, hs2, interleavePairs]
              · have hp_f : isFanoutPipeMainPair A₁ A₂ = false := Bool.eq_false_iff.mpr hp
                dsimp only [substGAbsListExpandFanoutAux]
                rw [hp_f, hs1, List.nil_append, htail_a2]
                simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← ih']
            apply haux_cons
            · simp [A₁, GRegionAbs.isErased, List.flatMap_cons, hmap_nil]
            · simp [A₂, GRegionAbs.isErased, List.flatMap_cons, hmap_nil]
    exact hloop_imp mainImpIds gfd.implicitRegions hlenImp (fun _ h => h) (fun _ _ => rfl) hnd_imps
  have hlen_l : ((absIds.map (fun aid => fanoutAbsId aid 0)).zip gfd.regions).length =
      (absIds.map (fun aid => fanoutAbsId aid 0)).length := by
    simp [hlenAbs]
  have hfd_regs : (substGFunDecl θ gfd).toSymbolicFunDecl.regions =
      gfd.regions ++ gfd.implicitRegions.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups) := by
    rw [toSymbolicFunDecl_substGFunDecl_regions_ef]
    exact instRegions_eq_append_flat_ef hnd_id hval hnone himp_complete
  rw [hexp_eq, himp_eq, ← List.map_append]
  congr 1
  dsimp only [flatExpandFanoutAbsIds]
  rw [hfd_regs, List.zip_append (by simp [hlenAbs])]
  rfl

/-! ### Section 2c: `InitSymGen` & `FinalSymGen` Lowering -/

private theorem append_ne_nil_ef {α : Type _} {xs ys : List α} (h : xs ++ ys ≠ []) :
    xs ≠ [] ∨ ys ≠ [] := by
  cases xs with
  | nil => exact .inr h
  | cons _ _ => exact .inl (by simp)

private theorem eraseDups_ne_nil_of_ne_nil_ef {α : Type _} [BEq α] [LawfulBEq α]
    {xs : List α} (h : xs ≠ []) : xs.eraseDups ≠ [] := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x _ =>
    intro he
    have hm : x ∈ ([] : List α) := he ▸ List.mem_eraseDups.mpr List.mem_cons_self
    cases hm

private theorem find_eq_some_of_mem_nodup_ef {tps : List TyParamDecl}
    (hnd_id : (tps.map TyParamDecl.id).Nodup) {tp : TyParamDecl} (htp : tp ∈ tps) :
    tps.find? (·.id == tp.id) = some tp := by
  cases hf : tps.find? (·.id == tp.id) with
  | none =>
    exfalso; have := List.find?_eq_none.mp hf tp htp; simp at this
  | some tp' =>
    have hsat : tp'.id = tp.id := by
      simpa using List.find?_some (p := fun x : TyParamDecl => x.id == tp.id) hf
    exact congrArg some (nodup_find_eq_of_id_top hnd_id (List.mem_of_find?_eq_some hf) htp hsat)

private theorem initExternGen_support_ef {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {Ω : GState} (hnd_id : (tps.map TyParamDecl.id).Nodup) :
    ∀ {τ : GTy} {A P M}, InitExternGen tps Ω τ A P M →
      explicitRegsInEF fnRegs τ = true →
      (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r ∈ fnRegs) ∧
      (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        τ.collectOuterOfImplicit r tps ≠ [] ∧
        ∀ p ∈ P r, ∃ ℓ τ', p = .pendingProjLoans ℓ τ' [r] ∨ p = .pendingProjBorrows ℓ τ' [r]) ∧
      (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        ∀ p ∈ M r, ∃ σ τ', p = .projBorrows σ τ' [r] ∨ p = .projLoans σ τ' [r])
  | _, _, _, _, .symbolic _, _ => ⟨fun _ h => by rcases h with h | h <;> exact absurd rfl h,
      fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | .pair τ₀ τ₁, _, _, _, .pair (A₀ := A₀) (A₁ := A₁) (P₀ := P₀) (P₁ := P₁) (M₀ := M₀) (M₁ := M₁) h₀ h₁ _ _, hexp => by
    simp only [explicitRegsInEF, Bool.and_eq_true] at hexp
    obtain ⟨hA0, hP0, hM0⟩ := initExternGen_support_ef hnd_id h₀ hexp.1
    obtain ⟨hA1, hP1, hM1⟩ := initExternGen_support_ef hnd_id h₁ hexp.2
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rcases hr with hr | hr <;> rcases append_ne_nil_ef hr with h | h
      · exact hA0 r (.inl h)
      · exact hA1 r (.inl h)
      · exact hA0 r (.inr h)
      · exact hA1 r (.inr h)
    · rcases append_ne_nil_ef hr with h | h
      · obtain ⟨tp, htp, hnb, hreg, hcol, hp0⟩ := hP0 r h
        refine ⟨tp, htp, hnb, hreg, ?_, fun p hp => ?_⟩
        · exact eraseDups_ne_nil_of_ne_nil_ef (fun ha => hcol (List.append_eq_nil_iff.mp ha).1)
        · rcases List.mem_append.mp hp with hp | hp
          · exact hp0 p hp
          · obtain ⟨_, _, _, _, _, hh⟩ := hP1 r (by intro he; rw [he] at hp; cases hp); exact hh p hp
      · obtain ⟨tp, htp, hnb, hreg, hcol, hp1⟩ := hP1 r h
        refine ⟨tp, htp, hnb, hreg, ?_, fun p hp => ?_⟩
        · exact eraseDups_ne_nil_of_ne_nil_ef (fun ha => hcol (List.append_eq_nil_iff.mp ha).2)
        · rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨_, _, _, _, _, hh⟩ := hP0 r (by intro he; rw [he] at hp; cases hp); exact hh p hp
          · exact hp1 p hp
    · rcases append_ne_nil_ef hr with h | h
      · obtain ⟨tp, htp, hnb, hreg, hm0⟩ := hM0 r h
        refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hm0 p hp
        · obtain ⟨_, _, _, _, hh⟩ := hM1 r (by intro he; rw [he] at hp; cases hp); exact hh p hp
      · obtain ⟨tp, htp, hnb, hreg, hm1⟩ := hM1 r h
        refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨_, _, _, _, hh⟩ := hM0 r (by intro he; rw [he] at hp; cases hp); exact hh p hp
        · exact hm1 p hp
  | _, _, _, _, .shared (ρ := ρ) _ _, hexp => by
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    by_cases he : r = ρ
    · subst he; exact hexp.1
    · rcases hr with h | h <;> simp_all [beq_false_of_ne he]
  | _, _, _, _, .mutPlain (ρ := ρ) _ _, hexp => by
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    by_cases he : r = ρ
    · subst he; exact hexp.1
    · rcases hr with h | h <;> simp_all [beq_false_of_ne he]
  | _, _, _, _, .mutNestedTvar (ρ := ρ) (tp := tp) (r_tp := r_tp) (ℓ_ext := ℓ_ext) (σ_ext := σ_ext) htp hnb hreg _ _ _, hexp => by
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · by_cases he : r = ρ
      · subst he; exact hexp.1
      · rcases hr with h | h <;> simp_all [beq_false_of_ne he]
    · by_cases he : r = r_tp
      · subst he
        have hcr : (GTy.tvar tp.id).containsRegion tps r = true := by
          simp [GTy.containsRegion, find_eq_some_of_mem_nodup_ef hnd_id htp, hreg]
        have hne : (ρ != r) = true := bne_iff_ne.mpr (fun h => by subst h; contradiction)
        refine ⟨tp, htp, hnb, hreg, ?_, fun p hp => ?_⟩
        · dsimp only [GTy.collectOuterOfImplicit]
          rw [hne, hcr]; simp only [Bool.and_self, ↓reduceIte]
          exact eraseDups_ne_nil_of_ne_nil_ef (List.cons_ne_nil _ _)
        · simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hp; subst hp
          exact ⟨ℓ_ext, .tvar tp.id, .inl rfl⟩
      · simp_all [beq_false_of_ne he]
    · by_cases he : r = r_tp
      · subst he
        refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hp; subst hp
        exact ⟨σ_ext, .tvar tp.id, .inl rfl⟩
      · simp_all [beq_false_of_ne he]
  | _, _, _, _, .symProjTvar (tp := tp) (r_tp := r_tp) (σ_ext := σ_ext) htp hnb hreg _, _ => by
    refine ⟨fun _ h => by rcases h with h | h <;> exact absurd rfl h,
      fun _ h => absurd rfl h, fun r hr => ?_⟩
    by_cases he : r = r_tp
    · subst he
      refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hp; subst hp
      exact ⟨σ_ext, .tvar tp.id, .inl rfl⟩
    · simp_all [beq_false_of_ne he]
  | _, _, _, _, .symProjAdt (s := s) _ _ _, hexp => by
    cases s with | mk nm args szm1 m fr se sy cp rs bms =>
    simp only [explicitRegsInEF, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    rcases hr with h | h
    · exact absurd rfl h
    · dsimp only [GAdtSpec.regionArgs] at h
      by_cases hm : r ∈ rs <;> simp_all

private theorem initExternGenList_support_ef {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {Ω : GState} (hnd_id : (tps.map TyParamDecl.id).Nodup) :
    ∀ {τs : List GTy} {A P M}, InitExternGenList tps Ω τs A P M →
      (∀ τ ∈ τs, explicitRegsInEF fnRegs τ = true) →
      (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r ∈ fnRegs) ∧
      (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        (∃ τ ∈ τs, τ.collectOuterOfImplicit r tps ≠ []) ∧
        ∀ p ∈ P r, ∃ ℓ τ', p = .pendingProjLoans ℓ τ' [r] ∨ p = .pendingProjBorrows ℓ τ' [r]) ∧
      (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        ∀ p ∈ M r, ∃ σ τ', p = .projBorrows σ τ' [r] ∨ p = .projLoans σ τ' [r])
  | _, _, _, _, .nil, _ => ⟨fun _ h => by rcases h with h | h <;> exact absurd rfl h,
      fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | τ :: τs, _, _, _, .cons (A_h := A_h) (A_t := A_t) (P_h := P_h) (P_t := P_t) (M_h := M_h) (M_t := M_t) hh ht _ _, hexp => by
    obtain ⟨hAh, hPh, hMh⟩ := initExternGen_support_ef hnd_id hh (hexp τ List.mem_cons_self)
    obtain ⟨hAt, hPt, hMt⟩ := initExternGenList_support_ef hnd_id ht (fun t h => hexp t (List.mem_cons_of_mem _ h))
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rcases hr with hr | hr <;> rcases append_ne_nil_ef hr with h | h
      · exact hAh r (.inl h)
      · exact hAt r (.inl h)
      · exact hAh r (.inr h)
      · exact hAt r (.inr h)
    · rcases append_ne_nil_ef hr with h | h
      · obtain ⟨tp, htp, hnb, hreg, hcol, hph⟩ := hPh r h
        refine ⟨tp, htp, hnb, hreg, ⟨τ, List.mem_cons_self, hcol⟩, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hph p hp
        · obtain ⟨_, _, _, _, _, hh⟩ := hPt r (by intro he; rw [he] at hp; cases hp); exact hh p hp
      · obtain ⟨tp, htp, hnb, hreg, ⟨τ', hτ', hcol⟩, hpt⟩ := hPt r h
        refine ⟨tp, htp, hnb, hreg, ⟨τ', List.mem_cons_of_mem _ hτ', hcol⟩, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨_, _, _, _, _, hh⟩ := hPh r (by intro he; rw [he] at hp; cases hp); exact hh p hp
        · exact hpt p hp
    · rcases append_ne_nil_ef hr with h | h
      · obtain ⟨tp, htp, hnb, hreg, hmh⟩ := hMh r h
        refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hmh p hp
        · obtain ⟨_, _, _, _, hh⟩ := hMt r (by intro he; rw [he] at hp; cases hp); exact hh p hp
      · obtain ⟨tp, htp, hnb, hreg, hmt⟩ := hMt r h
        refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨_, _, _, _, hh⟩ := hMh r (by intro he; rw [he] at hp; cases hp); exact hh p hp
        · exact hmt p hp

private theorem projOutputGen_support_ef {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {Ω : GState} (hnd_id : (tps.map TyParamDecl.id).Nodup) :
    ∀ {τ : GTy} {v : GVal} {A P M}, ProjOutputGen tps Ω τ v A P M →
      explicitRegsInEF fnRegs τ = true →
      (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r ∈ fnRegs) ∧
      (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        τ.collectOuterOfImplicit r tps ≠ [] ∧
        ∀ p ∈ P r, ∃ ℓ τ', p = .pendingProjLoans ℓ τ' [r] ∨ p = .pendingProjBorrows ℓ τ' [r]) ∧
      (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        ∀ p ∈ M r, ∃ σ τ', p = .projBorrows σ τ' [r] ∨ p = .projLoans σ τ' [r])
  | _, _, _, _, _, .symbolic _ _, _ => ⟨fun _ h => by rcases h with h | h <;> exact absurd rfl h,
      fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | .pair τ₀ τ₁, _, _, _, _, .pair h₀ h₁ _, hexp => by
    simp only [explicitRegsInEF, Bool.and_eq_true] at hexp
    obtain ⟨hA0, hP0, hM0⟩ := projOutputGen_support_ef hnd_id h₀ hexp.1
    obtain ⟨hA1, hP1, hM1⟩ := projOutputGen_support_ef hnd_id h₁ hexp.2
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rcases hr with hr | hr <;> rcases append_ne_nil_ef hr with h | h
      · exact hA0 r (.inl h)
      · exact hA1 r (.inl h)
      · exact hA0 r (.inr h)
      · exact hA1 r (.inr h)
    · rcases append_ne_nil_ef hr with h | h
      · obtain ⟨tp, htp, hnb, hreg, hcol, hp0⟩ := hP0 r h
        refine ⟨tp, htp, hnb, hreg, ?_, fun p hp => ?_⟩
        · exact eraseDups_ne_nil_of_ne_nil_ef (fun ha => hcol (List.append_eq_nil_iff.mp ha).1)
        · rcases List.mem_append.mp hp with hp | hp
          · exact hp0 p hp
          · obtain ⟨_, _, _, _, _, hh⟩ := hP1 r (by intro he; rw [he] at hp; cases hp); exact hh p hp
      · obtain ⟨tp, htp, hnb, hreg, hcol, hp1⟩ := hP1 r h
        refine ⟨tp, htp, hnb, hreg, ?_, fun p hp => ?_⟩
        · exact eraseDups_ne_nil_of_ne_nil_ef (fun ha => hcol (List.append_eq_nil_iff.mp ha).2)
        · rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨_, _, _, _, _, hh⟩ := hP0 r (by intro he; rw [he] at hp; cases hp); exact hh p hp
          · exact hp1 p hp
    · rcases append_ne_nil_ef hr with h | h
      · obtain ⟨tp, htp, hnb, hreg, hm0⟩ := hM0 r h
        refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hm0 p hp
        · obtain ⟨_, _, _, _, hh⟩ := hM1 r (by intro he; rw [he] at hp; cases hp); exact hh p hp
      · obtain ⟨tp, htp, hnb, hreg, hm1⟩ := hM1 r h
        refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨_, _, _, _, hh⟩ := hM0 r (by intro he; rw [he] at hp; cases hp); exact hh p hp
        · exact hm1 p hp
  | _, _, _, _, _, .shared (ρ := ρ) _ _ _, hexp => by
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    by_cases he : r = ρ
    · subst he; exact hexp.1
    · rcases hr with h | h <;> simp_all [beq_false_of_ne he]
  | _, _, _, _, _, .mutPlain (ρ := ρ) _ _ _, hexp => by
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    by_cases he : r = ρ
    · subst he; exact hexp.1
    · rcases hr with h | h <;> simp_all [beq_false_of_ne he]
  | _, _, _, _, _, .mutNestedTvar (ρ := ρ) (tp := tp) (r_tp := r_tp) (ℓ := ℓ) (σ := σ) htp hnb hreg _ _ _, hexp => by
    simp only [explicitRegsInEF, Bool.and_eq_true, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · by_cases he : r = ρ
      · subst he; exact hexp.1
      · rcases hr with h | h <;> simp_all [beq_false_of_ne he]
    · by_cases he : r = r_tp
      · subst he
        have hcr : (GTy.tvar tp.id).containsRegion tps r = true := by
          simp [GTy.containsRegion, find_eq_some_of_mem_nodup_ef hnd_id htp, hreg]
        have hne : (ρ != r) = true := bne_iff_ne.mpr (fun h => by subst h; contradiction)
        refine ⟨tp, htp, hnb, hreg, ?_, fun p hp => ?_⟩
        · dsimp only [GTy.collectOuterOfImplicit]
          rw [hne, hcr]; simp only [Bool.and_self, ↓reduceIte]
          exact eraseDups_ne_nil_of_ne_nil_ef (List.cons_ne_nil _ _)
        · simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hp; subst hp
          exact ⟨ℓ, .tvar tp.id, .inr rfl⟩
      · simp_all [beq_false_of_ne he]
    · by_cases he : r = r_tp
      · subst he
        refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hp; subst hp
        exact ⟨σ, .tvar tp.id, .inr rfl⟩
      · simp_all [beq_false_of_ne he]
  | _, _, _, _, _, .symProjTvar (tp := tp) (r_tp := r_tp) (σ := σ) htp hnb hreg _, _ => by
    refine ⟨fun _ h => by rcases h with h | h <;> exact absurd rfl h,
      fun _ h => absurd rfl h, fun r hr => ?_⟩
    by_cases he : r = r_tp
    · subst he
      refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton] at hp; subst hp
      exact ⟨σ, .tvar tp.id, .inr rfl⟩
    · simp_all [beq_false_of_ne he]
  | _, _, _, _, _, .symProjAdt (s := s) _ _ _, hexp => by
    cases s with | mk nm args szm1 m fr se sy cp rs bms =>
    simp only [explicitRegsInEF, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hexp
    refine ⟨fun r hr => ?_, fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
    rcases hr with h | h
    · exact absurd rfl h
    · dsimp only [GAdtSpec.regionArgs] at h
      by_cases hm : r ∈ rs <;> simp_all

private theorem projOutputGenList_support_ef {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {Ω : GState} (hnd_id : (tps.map TyParamDecl.id).Nodup) :
    ∀ {τs : List GTy} {vs : List GVal} {A P M}, ProjOutputGenList tps Ω τs vs A P M →
      (∀ τ ∈ τs, explicitRegsInEF fnRegs τ = true) →
      (∀ r, ((A r).1 ≠ [] ∨ (A r).2 ≠ []) → r ∈ fnRegs) ∧
      (∀ r, P r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        (∃ τ ∈ τs, τ.collectOuterOfImplicit r tps ≠ []) ∧
        ∀ p ∈ P r, ∃ ℓ τ', p = .pendingProjLoans ℓ τ' [r] ∨ p = .pendingProjBorrows ℓ τ' [r]) ∧
      (∀ r, M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧
        ∀ p ∈ M r, ∃ σ τ', p = .projBorrows σ τ' [r] ∨ p = .projLoans σ τ' [r])
  | _, _, _, _, _, .nil, _ => ⟨fun _ h => by rcases h with h | h <;> exact absurd rfl h,
      fun _ h => absurd rfl h, fun _ h => absurd rfl h⟩
  | τ :: τs, _, _, _, _, .cons hh ht _, hexp => by
    obtain ⟨hAh, hPh, hMh⟩ := projOutputGen_support_ef hnd_id hh (hexp τ List.mem_cons_self)
    obtain ⟨hAt, hPt, hMt⟩ := projOutputGenList_support_ef hnd_id ht (fun t h => hexp t (List.mem_cons_of_mem _ h))
    refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · rcases hr with hr | hr <;> rcases append_ne_nil_ef hr with h | h
      · exact hAh r (.inl h)
      · exact hAt r (.inl h)
      · exact hAh r (.inr h)
      · exact hAt r (.inr h)
    · rcases append_ne_nil_ef hr with h | h
      · obtain ⟨tp, htp, hnb, hreg, hcol, hph⟩ := hPh r h
        refine ⟨tp, htp, hnb, hreg, ⟨τ, List.mem_cons_self, hcol⟩, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hph p hp
        · obtain ⟨_, _, _, _, _, hh⟩ := hPt r (by intro he; rw [he] at hp; cases hp); exact hh p hp
      · obtain ⟨tp, htp, hnb, hreg, ⟨τ', hτ', hcol⟩, hpt⟩ := hPt r h
        refine ⟨tp, htp, hnb, hreg, ⟨τ', List.mem_cons_of_mem _ hτ', hcol⟩, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨_, _, _, _, _, hh⟩ := hPh r (by intro he; rw [he] at hp; cases hp); exact hh p hp
        · exact hpt p hp
    · rcases append_ne_nil_ef hr with h | h
      · obtain ⟨tp, htp, hnb, hreg, hmh⟩ := hMh r h
        refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hmh p hp
        · obtain ⟨_, _, _, _, hh⟩ := hMt r (by intro he; rw [he] at hp; cases hp); exact hh p hp
      · obtain ⟨tp, htp, hnb, hreg, hmt⟩ := hMt r h
        refine ⟨tp, htp, hnb, hreg, fun p hp => ?_⟩
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨_, _, _, _, hh⟩ := hMh r (by intro he; rw [he] at hp; cases hp); exact hh p hp
        · exact hmt p hp

private theorem projOutputGenList_length_eq_ef {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τs : List GTy} {vs : List GVal} {A P M}, ProjOutputGenList tps Ω τs vs A P M → τs.length = vs.length
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons _ ht _ => congrArg Nat.succ (projOutputGenList_length_eq_ef ht)

private theorem mem_explicitAbs_buildGenAbsList_ef {gfd : GFunDecl}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = gfd.regions.length)
    {A_main : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_pipe M_imp : LLBC.RegionVar → List GAbsProj}
    {pipeVals : LLBC.RegionVar → List GVal}
    {impLinks : LLBC.RegionVar → List GInternalLink}
    {r : LLBC.RegionVar} (hr : r ∈ gfd.regions) :
    ∃ A ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      A.regions = [r] ∧ A.vals = (A_main r).1 ∧ A.projs = (A_main r).2 := by
  have hz : (absIds.zip gfd.regions).map Prod.snd = gfd.regions :=
    List.map_snd_zip (Nat.le_of_eq hlenAbs.symm)
  rw [← hz, List.mem_map] at hr
  obtain ⟨⟨aid, r'⟩, hmem, rfl⟩ := hr
  refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨(aid, r'), hmem, rfl⟩), rfl, rfl, rfl⟩

private theorem mem_implicitAbs_buildGenAbsList_ef {gfd : GFunDecl}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = gfd.regions.length)
    (_hndRegs : gfd.regions.Nodup)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true)
    (hretExp : explicitRegsInEF gfd.regions gfd.retTy = true)
    {A_main : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_pipe M_imp : LLBC.RegionVar → List GAbsProj}
    {pipeVals : LLBC.RegionVar → List GVal}
    {impLinks : LLBC.RegionVar → List GInternalLink}
    {r : LLBC.RegionVar} (hr : r ∈ gfd.implicitRegions.map Prod.snd) :
    (∃ A ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      ∀ gp ∈ M_imp r, gp ∈ A.projs) ∧
    (gfd.outerRegionsOfImplicit r ≠ [] →
      ∃ A ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
        ∀ gp ∈ P_pipe r, gp ∈ A.projs) := by
  let mainPairs := absIds.zip gfd.regions
  let outers := (gfd.outerRegionsOfImplicit r).filterMap (fun ρ =>
    (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)
  have houter_nonempty : gfd.outerRegionsOfImplicit r ≠ [] → outers.isEmpty = false := by
    intro hne
    cases ho : gfd.outerRegionsOfImplicit r with
    | nil => exact absurd ho hne
    | cons ρ₀ rest₀ =>
      have hmem0 : ρ₀ ∈ gfd.outerRegionsOfImplicit r := by rw [ho]; exact List.mem_cons_self
      have hmem_fn : ρ₀ ∈ gfd.regions := by
        simp only [GFunDecl.outerRegionsOfImplicit] at hmem0
        rcases List.mem_append.mp (List.mem_eraseDups.mp hmem0) with hp0 | hr0
        · rw [List.mem_flatMap] at hp0
          obtain ⟨⟨_, τ⟩, hτ, hco⟩ := hp0
          exact collectOuterOfImplicit_mem_regions_ef r gfd.tyParams gfd.regions τ (hparamExp _ hτ) ρ₀ hco
        · exact collectOuterOfImplicit_mem_regions_ef r gfd.tyParams gfd.regions gfd.retTy hretExp ρ₀ hr0
      have hex_p : ∃ a, (a, ρ₀) ∈ mainPairs := by
        have hz : mainPairs.map Prod.snd = gfd.regions := List.map_snd_zip (Nat.le_of_eq hlenAbs.symm)
        rw [← hz, List.mem_map] at hmem_fn
        obtain ⟨⟨a, ρ₁⟩, hm, rfl⟩ := hmem_fn
        exact ⟨a, hm⟩
      cases hf : mainPairs.find? (fun p => p.2 == ρ₀) with
      | none =>
        obtain ⟨a, ha⟩ := hex_p
        have := List.find?_eq_none.mp hf (a, ρ₀) ha
        simp at this
      | some q =>
        dsimp only [outers]
        rw [ho, List.filterMap_cons, hf]
        rfl
  constructor
  · by_cases he : outers.isEmpty = true
    · let id_main := ((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r)).map Prod.fst |>.getD 0
      let A : GRegionAbs :=
        { absId := id_main, regions := [r], vals := (impLinks r).flatMap GInternalLink.mainVals,
          projs := M_imp r ++ (impLinks r).flatMap (GInternalLink.mainProjs r),
          waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }
      refine ⟨A, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, ?_⟩),
        fun gp hgp => List.mem_append_left _ hgp⟩
      dsimp only
      simp only [outers, mainPairs] at he
      rw [ite_eq_left he]
      exact List.mem_cons_self
    · let id_main := ((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r)).map Prod.fst |>.getD 0
      let id_pipe := ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r)).map Prod.fst |>.getD 0
      let A : GRegionAbs :=
        { absId := id_main, regions := [r], vals := (impLinks r).flatMap GInternalLink.mainVals,
          projs := M_imp r ++ (impLinks r).flatMap (GInternalLink.mainProjs r),
          waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false }
      refine ⟨A, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, ?_⟩),
        fun gp hgp => List.mem_append_left _ hgp⟩
      dsimp only
      simp only [outers, mainPairs] at he
      rw [ite_eq_right he]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro hne
    have hfalse := houter_nonempty hne
    let id_main := ((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r)).map Prod.fst |>.getD 0
    let id_pipe := ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r)).map Prod.fst |>.getD 0
    let A : GRegionAbs :=
      { absId := id_pipe, regions := [r], vals := pipeVals r ++ (impLinks r).flatMap GInternalLink.pipeVals,
        projs := P_pipe r ++ (impLinks r).flatMap (GInternalLink.pipeProjs r),
        waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true }
    refine ⟨A, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, ?_⟩),
      fun gp hgp => List.mem_append_left _ hgp⟩
    dsimp only
    simp only [outers, mainPairs] at hfalse
    rw [ite_eq_right (by rw [hfalse]; decide)]
    exact List.mem_cons_self

private theorem gabsMap_containsLoan_in_buildGenAbsList_ef {gfd : GFunDecl}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = gfd.regions.length) (hndRegs : gfd.regions.Nodup)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true)
    (hretExp : explicitRegsInEF gfd.regions gfd.retTy = true)
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (pipeVals : LLBC.RegionVar → List GVal) (impLinks : LLBC.RegionVar → List GInternalLink)
    (hA_sup : ∀ r, ((A_main r).1 ≠ [] ∨ (A_main r).2 ≠ []) → r ∈ gfd.regions)
    (hP_sup : ∀ r, P_pipe r ≠ [] → r ∈ gfd.implicitRegions.map Prod.snd ∧ gfd.outerRegionsOfImplicit r ≠ [])
    (hM_sup : ∀ r, M_imp r ≠ [] → r ∈ gfd.implicitRegions.map Prod.snd)
    {ℓ : LLBC.Loan} (hl : GAbsMap.containsLoan A_main P_pipe M_imp ℓ) :
    ∃ A ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      A.containsLoan ℓ = true := by
  obtain ⟨r, hr⟩ := hl
  rcases hr with hr | hr | hr | hr
  · obtain ⟨gv, hgv, hgl⟩ := List.any_eq_true.mp hr
    have hr_fn := hA_sup r (.inl (by intro he; rw [he] at hgv; cases hgv))
    obtain ⟨A, hA, _, hvals, _⟩ := mem_explicitAbs_buildGenAbsList_ef hlenAbs hr_fn
      (pipeIds := pipeIds) (mainImpIds := mainImpIds)
      (A_main := A_main) (P_pipe := P_pipe) (M_imp := M_imp) (pipeVals := pipeVals) (impLinks := impLinks)
    exact ⟨A, hA, by simp [GRegionAbs.containsLoan]; exact .inl ⟨gv, hvals ▸ hgv, hgl⟩⟩
  · obtain ⟨gp, hgp, hgl⟩ := List.any_eq_true.mp hr
    have hr_fn := hA_sup r (.inr (by intro he; rw [he] at hgp; cases hgp))
    obtain ⟨A, hA, _, _, hprojs⟩ := mem_explicitAbs_buildGenAbsList_ef hlenAbs hr_fn
      (pipeIds := pipeIds) (mainImpIds := mainImpIds)
      (A_main := A_main) (P_pipe := P_pipe) (M_imp := M_imp) (pipeVals := pipeVals) (impLinks := impLinks)
    exact ⟨A, hA, by simp [GRegionAbs.containsLoan]; exact .inr ⟨gp, hprojs ▸ hgp, hgl⟩⟩
  · obtain ⟨gp, hgp, hgl⟩ := List.any_eq_true.mp hr
    obtain ⟨hr_imp, houter⟩ := hP_sup r (by intro he; rw [he] at hgp; cases hgp)
    obtain ⟨A, hA, hmem⟩ := (mem_implicitAbs_buildGenAbsList_ef hlenAbs hndRegs hparamExp hretExp hr_imp
      (pipeIds := pipeIds) (mainImpIds := mainImpIds)
      (A_main := A_main) (P_pipe := P_pipe) (M_imp := M_imp) (pipeVals := pipeVals) (impLinks := impLinks)).2 houter
    exact ⟨A, hA, by simp [GRegionAbs.containsLoan]; exact .inr ⟨gp, hmem gp hgp, hgl⟩⟩
  · obtain ⟨gp, hgp, hgl⟩ := List.any_eq_true.mp hr
    have hr_imp := hM_sup r (by intro he; rw [he] at hgp; cases hgp)
    obtain ⟨A, hA, hmem⟩ := (mem_implicitAbs_buildGenAbsList_ef hlenAbs hndRegs hparamExp hretExp hr_imp
      (pipeIds := pipeIds) (mainImpIds := mainImpIds)
      (A_main := A_main) (P_pipe := P_pipe) (M_imp := M_imp) (pipeVals := pipeVals) (impLinks := impLinks)).1
    exact ⟨A, hA, by simp [GRegionAbs.containsLoan]; exact .inr ⟨gp, hmem gp hgp, hgl⟩⟩

private theorem gabsMap_containsSym_in_buildGenAbsList_ef {gfd : GFunDecl}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = gfd.regions.length) (hndRegs : gfd.regions.Nodup)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true)
    (hretExp : explicitRegsInEF gfd.regions gfd.retTy = true)
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (pipeVals : LLBC.RegionVar → List GVal) (impLinks : LLBC.RegionVar → List GInternalLink)
    (hA_sup : ∀ r, ((A_main r).1 ≠ [] ∨ (A_main r).2 ≠ []) → r ∈ gfd.regions)
    (hP_sup : ∀ r, P_pipe r ≠ [] → r ∈ gfd.implicitRegions.map Prod.snd ∧ gfd.outerRegionsOfImplicit r ≠ [])
    (hM_sup : ∀ r, M_imp r ≠ [] → r ∈ gfd.implicitRegions.map Prod.snd)
    {σ : LLBCSharp.SymId} (hs : GAbsMap.containsSym A_main P_pipe M_imp σ) :
    ∃ A ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp pipeVals impLinks,
      A.containsSym σ = true := by
  obtain ⟨r, hr⟩ := hs
  rcases hr with hr | hr | hr | hr
  · obtain ⟨gv, hgv, hgs⟩ := List.any_eq_true.mp hr
    have hr_fn := hA_sup r (.inl (by intro he; rw [he] at hgv; cases hgv))
    obtain ⟨A, hA, _, hvals, _⟩ := mem_explicitAbs_buildGenAbsList_ef hlenAbs hr_fn
      (pipeIds := pipeIds) (mainImpIds := mainImpIds)
      (A_main := A_main) (P_pipe := P_pipe) (M_imp := M_imp) (pipeVals := pipeVals) (impLinks := impLinks)
    exact ⟨A, hA, by simp [GRegionAbs.containsSym]; exact .inl ⟨gv, hvals ▸ hgv, hgs⟩⟩
  · obtain ⟨gp, hgp, hgs⟩ := List.any_eq_true.mp hr
    have hr_fn := hA_sup r (.inr (by intro he; rw [he] at hgp; cases hgp))
    obtain ⟨A, hA, _, _, hprojs⟩ := mem_explicitAbs_buildGenAbsList_ef hlenAbs hr_fn
      (pipeIds := pipeIds) (mainImpIds := mainImpIds)
      (A_main := A_main) (P_pipe := P_pipe) (M_imp := M_imp) (pipeVals := pipeVals) (impLinks := impLinks)
    exact ⟨A, hA, by simp [GRegionAbs.containsSym]; exact .inr ⟨gp, hprojs ▸ hgp, hgs⟩⟩
  · obtain ⟨gp, hgp, hgs⟩ := List.any_eq_true.mp hr
    obtain ⟨hr_imp, houter⟩ := hP_sup r (by intro he; rw [he] at hgp; cases hgp)
    obtain ⟨A, hA, hmem⟩ := (mem_implicitAbs_buildGenAbsList_ef hlenAbs hndRegs hparamExp hretExp hr_imp
      (pipeIds := pipeIds) (mainImpIds := mainImpIds)
      (A_main := A_main) (P_pipe := P_pipe) (M_imp := M_imp) (pipeVals := pipeVals) (impLinks := impLinks)).2 houter
    exact ⟨A, hA, by simp [GRegionAbs.containsSym]; exact .inr ⟨gp, hmem gp hgp, hgs⟩⟩
  · obtain ⟨gp, hgp, hgs⟩ := List.any_eq_true.mp hr
    have hr_imp := hM_sup r (by intro he; rw [he] at hgp; cases hgp)
    obtain ⟨A, hA, hmem⟩ := (mem_implicitAbs_buildGenAbsList_ef hlenAbs hndRegs hparamExp hretExp hr_imp
      (pipeIds := pipeIds) (mainImpIds := mainImpIds)
      (A_main := A_main) (P_pipe := P_pipe) (M_imp := M_imp) (pipeVals := pipeVals) (impLinks := impLinks)).1
    exact ⟨A, hA, by simp [GRegionAbs.containsSym]; exact .inr ⟨gp, hmem gp hgp, hgs⟩⟩

private theorem gabsMap_containsLoan_merge_ef {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {ℓ : LLBC.Loan} :
    (GAbsMap.containsLoan A₀ P₀ M₀ ℓ ∨ GAbsMap.containsLoan A₁ P₁ M₁ ℓ) →
    GAbsMap.containsLoan (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) ℓ := by
  intro h
  rcases h with ⟨r, hr⟩ | ⟨r, hr⟩
  · rcases hr with hr | hr | hr | hr
    · exact ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)⟩
    · exact ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr))⟩
    · exact ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩
    · exact ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩
  · rcases hr with hr | hr | hr | hr
    · exact ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)⟩
    · exact ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr))⟩
    · exact ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩
    · exact ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩

private theorem gabsMap_containsSym_merge_ef {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {σ : LLBCSharp.SymId} :
    (GAbsMap.containsSym A₀ P₀ M₀ σ ∨ GAbsMap.containsSym A₁ P₁ M₁ σ) →
    GAbsMap.containsSym (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) σ := by
  intro h
  rcases h with ⟨r, hr⟩ | ⟨r, hr⟩
  · rcases hr with hr | hr | hr | hr
    · exact ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)⟩
    · exact ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr))⟩
    · exact ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩
    · exact ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inl hr)))⟩
  · rcases hr with hr | hr | hr | hr
    · exact ⟨r, .inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)⟩
    · exact ⟨r, .inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr))⟩
    · exact ⟨r, .inr (.inr (.inl (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩
    · exact ⟨r, .inr (.inr (.inr (by simp only [List.any_append, Bool.or_eq_true]; exact .inr hr)))⟩

private theorem mem_assocSet_self_ef (k : LLBCSharp.Ident) (v : GVal) :
    ∀ xs : List (LLBCSharp.Ident × GVal), (k, v) ∈ assocSet k v xs
  | [] => List.mem_cons_self
  | (k', v') :: rest => by
    dsimp only [assocSet]
    by_cases h : (k' == k) = true
    · simp [h]
    · simp [h, mem_assocSet_self_ef k v rest]

private theorem mem_assocSet_preserved_ef {id id' : LLBCSharp.Ident} {v v' : GVal}
    (hne : id ≠ id') : ∀ {xs : List (LLBCSharp.Ident × GVal)}, (id, v) ∈ xs → (id, v) ∈ assocSet id' v' xs
  | [], hm => by cases hm
  | (k', w') :: rest, hm => by
    dsimp only [assocSet]
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; simp [beq_false_of_ne hne]
    · by_cases h : (k' == id') = true
      · simp [h, hm']
      · simp [h, mem_assocSet_preserved_ef hne hm']

private theorem mem_setIdent_self_ef (Ω : GState) (id : LLBCSharp.Ident) (v : GVal) :
    (id, v) ∈ (Ω.setIdent id v).env :=
  mem_assocSet_self_ef id v Ω.env

private theorem mem_setIdent_preserved_ef {Ω : GState} {id id' : LLBCSharp.Ident} {v v' : GVal}
    (hne : id ≠ id') (hm : (id, v) ∈ Ω.env) : (id, v) ∈ (Ω.setIdent id' v').env :=
  mem_assocSet_preserved_ef hne hm

private theorem mem_eraseDups_nil_ef {α : Type _} [BEq α] [LawfulBEq α] {xs : List α} {x : α}
    (h : xs.eraseDups = []) (hx : x ∈ xs) : False := by
  have hm : x ∈ ([] : List α) := h ▸ List.mem_eraseDups.mpr hx
  cases hm

private theorem gstate_abs_setIdent_ef (Ω : GState) (id : LLBCSharp.Ident) (v : GVal) :
    (Ω.setIdent id v).abs = Ω.abs := rfl

private theorem gstate_abs_bindBotVars_ef : ∀ (vars : List (LLBC.Var × GTy)) (Ω : GState),
    (Ω.bindBotVars vars).abs = Ω.abs
  | [], _ => rfl
  | (y, _) :: rest, Ω => gstate_abs_bindBotVars_ef rest (Ω.setIdent (.var y) _)

private theorem gstate_abs_bindVars_ef : ∀ (vars : List (LLBC.Var × GVal)) (Ω : GState),
    (Ω.bindVars vars).abs = Ω.abs
  | [], _ => rfl
  | (y, v) :: rest, Ω => gstate_abs_bindVars_ef rest (Ω.setIdent (.var y) v)

private theorem imp_uniq_aux_ef (r : LLBC.RegionVar) :
    ∀ (xs : List TyParamDecl), (xs.map TyParamDecl.id).Nodup →
      ((xs.filterMap fun x => if x.noBorrows then none else x.implicitRegion.map (x, ·)).map Prod.snd).Nodup →
      ∀ a b, a ∈ xs → b ∈ xs → a.id ≠ b.id →
      a.noBorrows = false → b.noBorrows = false →
      a.implicitRegion = some r → b.implicitRegion = some r → False := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ ha; exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    intro hnd_i hnd_s a b ha hb hab hna hnb0 hra hrb
    simp only [List.map_cons, List.nodup_cons] at hnd_i
    cases hnx : x.noBorrows <;> simp only [List.filterMap_cons, hnx, Bool.false_eq_true, ↓reduceIte] at hnd_s
    · cases hrx : x.implicitRegion with
      | none =>
        simp only [hrx, Option.map_none] at hnd_s
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · exact hab rfl
        · rw [hra] at hrx; cases hrx
        · rw [hrb] at hrx; cases hrx
        · exact ih hnd_i.2 hnd_s a b ha' hb' hab hna hnb0 hra hrb
      | some r₀ =>
        simp only [hrx, Option.map_some, List.map_cons, List.nodup_cons] at hnd_s
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · exact hab rfl
        · rw [hra] at hrx; cases hrx
          exact hnd_s.1 (List.mem_map.mpr ⟨(b, r), List.mem_filterMap.mpr ⟨b, hb', by simp [hnb0, hrb]⟩, rfl⟩)
        · rw [hrb] at hrx; cases hrx
          exact hnd_s.1 (List.mem_map.mpr ⟨(a, r), List.mem_filterMap.mpr ⟨a, ha', by simp [hna, hra]⟩, rfl⟩)
        · exact ih hnd_i.2 hnd_s.2 a b ha' hb' hab hna hnb0 hra hrb
    · rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact hab rfl
      · rw [hna] at hnx; cases hnx
      · rw [hnb0] at hnx; cases hnx
      · exact ih hnd_i.2 hnd_s a b ha' hb' hab hna hnb0 hra hrb

private theorem imp_uniq_of_nodup_regs_ef {gfd : GFunDecl}
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hnd_imps : (gfd.implicitRegions.map Prod.snd).Nodup) :
    ∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion := by
  intro tp htp tp' htp' hne his heq
  cases hr : tp.implicitRegion with
  | none => simp [hr] at his
  | some r =>
    have hnb : tp.noBorrows = false := by
      cases hb : tp.noBorrows
      · rfl
      · rw [hnone tp htp hb] at hr; cases hr
    have hnb' : tp'.noBorrows = false := by
      cases hb : tp'.noBorrows
      · rfl
      · rw [hnone tp' htp' hb, hr] at heq; cases heq
    exact imp_uniq_aux_ef r gfd.tyParams hnd_id hnd_imps tp' tp htp' htp hne hnb' hnb (heq.trans hr) hr

private theorem mem_bindBotVars_preserved_ef {id : LLBCSharp.Var} {v : GVal} :
    ∀ {vars : List (LLBC.Var × GTy)} {Ω : GState},
      (.var id, v) ∈ Ω.env → id ∉ vars.map Prod.fst →
      (.var id, v) ∈ (Ω.bindBotVars vars).env
  | [], _, hm, _ => hm
  | (y, _) :: rest, Ω, hm, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    exact mem_bindBotVars_preserved_ef (Ω := Ω.setIdent (.var y) _)
      (mem_setIdent_preserved_ef (fun h => by cases h; exact hnot.1 rfl) hm) hnot.2

private theorem mem_bindVars_preserved_ef {id : LLBCSharp.Var} {v : GVal} :
    ∀ {vars : List (LLBC.Var × GVal)} {Ω : GState},
      (.var id, v) ∈ Ω.env → id ∉ vars.map Prod.fst →
      (.var id, v) ∈ (Ω.bindVars vars).env
  | [], _, hm, _ => hm
  | (y, _) :: rest, Ω, hm, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    exact mem_bindVars_preserved_ef (Ω := Ω.setIdent (.var y) _)
      (mem_setIdent_preserved_ef (fun h => by cases h; exact hnot.1 rfl) hm) hnot.2

private theorem mem_map_fst_zip_imp_ef {α β : Type _} {a : α} :
    ∀ {xs : List α} {ys : List β}, a ∈ (xs.zip ys).map Prod.fst → a ∈ xs
  | _ :: _, _ :: _, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_map_fst_zip_imp_ef htl)

private theorem mem_bindVars_of_nodup_ef :
    ∀ {xs : List LLBC.Var} {vs : List GVal} {Ω : GState},
      xs.length = vs.length → xs.Nodup →
      ∀ v ∈ vs, ∃ x ∈ xs, (.var x, v) ∈ (Ω.bindVars (xs.zip vs)).env
  | [], [], _, _, _, _, hv => by cases hv
  | x :: xs, v₀ :: vs, Ω, hl, hnd, v, hv => by
    simp only [List.length_cons, Nat.succ.injEq] at hl
    simp only [List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, GState.bindVars]
    rcases List.mem_cons.mp hv with rfl | hrest
    · refine ⟨x, List.mem_cons_self, mem_bindVars_preserved_ef (mem_setIdent_self_ef _ _ _)
        (fun hm => hnd.1 (mem_map_fst_zip_imp_ef hm))⟩
    · obtain ⟨x', hx', hmem⟩ := mem_bindVars_of_nodup_ef (Ω := Ω.setIdent (.var x) v₀) hl hnd.2 v hrest
      exact ⟨x', List.mem_cons_of_mem _ hx', hmem⟩

def initMainImpIdsEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀) : List LLBCSharp.AbsId :=
  match hinit with
  | .mk (mainImpIds := mids) .. => mids

def finalMainImpIdsEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁ : GState}
    (hfin : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁) : List LLBCSharp.AbsId :=
  match hfin with
  | .mk (mainImpIds := mids) .. => mids

def finalPanicMainImpIdsEF {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {Ω₀ Ω' Ω₁_p : GState}
    (hfin : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p) : List LLBCSharp.AbsId :=
  match hfin with
  | .mk (mainImpIds := mids) .. => mids

theorem substGStateExpandFanout_initSymState_ef (loanOf : PathLoanFn) (symOf : PathSymFn)
    (gfd : GFunDecl) (θ : TySubst)
    (paramVals : List GVal) (A_in : List GRegionAbs) (A_c : List LLBCSharp.RegionAbs)
    (hA : substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ (mkFanoutMeta gfd.tyParams θ A_in) A_in = A_c) :
    substGStateExpandFanout loanOf symOf gfd.tyParams θ
      (((((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) (.bot gfd.retTy)).pushAbsList A_in) =
      (substGFunDecl θ gfd).toSymbolicFunDecl.initSymState
        (paramVals.map (substGValExpandPath loanOf symOf θ)) A_c := by
  dsimp only [LLBCSharp.FunDecl.initSymState]
  rw [substGStateExpandFanout_pushAbsList_of_nil loanOf symOf gfd.tyParams θ
      (by rw [gstate_abs_setIdent_ef, gstate_abs_bindBotVars_ef, gstate_abs_bindVars_ef]) A_in,
    hA, substGStateExpandFanout_setIdent, substGStateExpandFanout_bindBotVars,
    substGStateExpandFanout_bindVars, substGStateExpandFanout_empty]
  have hpar_bv : (((gfd.params.map Prod.fst).zip paramVals).map
      (fun (x, v) => (x, substGValExpandPath loanOf symOf θ v))) =
      (((substGFunDecl θ gfd).toSymbolicFunDecl.params.map Prod.fst).zip
        (paramVals.map (substGValExpandPath loanOf symOf θ))) := by
    rw [toSymbolicFunDecl_substGFunDecl_params_ef, List.map_map]
    simp only [Function.comp_def]
    induction gfd.params generalizing paramVals with
    | nil => simp
    | cons _ _ ih =>
      cases paramVals with
      | nil => simp
      | cons _ _ => simp [ih]
  rw [hpar_bv, toSymbolicFunDecl_substGFunDecl_locals_ef, toSymbolicFunDecl_substGFunDecl_retVar_ef,
    toSymbolicFunDecl_substGFunDecl_retTy_ef]
  simp only [substGValExpandPath, LLBCSharp.State.set]

theorem substGStateExpandFanout_finalSymState_ef (loanOf : PathLoanFn) (symOf : PathSymFn)
    (gfd : GFunDecl) (θ : TySubst)
    (v_out : GVal) (A_sig : List GRegionAbs) (A_c : List LLBCSharp.RegionAbs)
    (hA : substGAbsListExpandFanoutAux loanOf symOf gfd.tyParams θ (mkFanoutMeta gfd.tyParams θ A_sig) A_sig = A_c) :
    substGStateExpandFanout loanOf symOf gfd.tyParams θ
      (((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) v_out).pushAbsList A_sig) =
      (substGFunDecl θ gfd).toSymbolicFunDecl.finalSymState
        (substGValExpandPath loanOf symOf θ v_out) A_c := by
  dsimp only [LLBCSharp.FunDecl.finalSymState]
  rw [substGStateExpandFanout_pushAbsList_of_nil loanOf symOf gfd.tyParams θ
      (by rw [gstate_abs_setIdent_ef, gstate_abs_bindBotVars_ef, gstate_abs_bindBotVars_ef]) A_sig,
    hA, substGStateExpandFanout_setIdent, substGStateExpandFanout_bindBotVars,
    substGStateExpandFanout_bindBotVars, substGStateExpandFanout_empty,
    toSymbolicFunDecl_substGFunDecl_params_ef, toSymbolicFunDecl_substGFunDecl_locals_ef,
    toSymbolicFunDecl_substGFunDecl_retVar_ef]

private theorem flatRegions_nodup_ef {gfd : GFunDecl} {θ : TySubst}
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (_hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (_himp_uniq : ∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup) :
    (gfd.regions ++ gfd.implicitRegions.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups)).Nodup := by
  have hnd_all := hnodupRegs
  rw [List.nodup_append] at hnd_all
  have himp_mem : ∀ p ∈ gfd.implicitRegions, p.1 ∈ gfd.tyParams ∧ p.1.noBorrows = false ∧ p.1.implicitRegion = some p.2 := by
    intro p hp
    simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hp
    rcases hp with ⟨tp, htp, hopt⟩
    cases hnb : tp.noBorrows
    · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
      rcases hopt with ⟨r, hr, heq⟩; cases heq; exact ⟨htp, hnb, hr⟩
    · simp [hnb] at hopt
  have hloop : ∀ imps : List (TyParamDecl × LLBC.RegionVar),
      (∀ p ∈ imps, p ∈ gfd.implicitRegions) →
      (imps.map Prod.snd).Nodup →
      (imps.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups)).Nodup := by
    intro imps
    induction imps with
    | nil => intro _ _; exact List.nodup_nil
    | cons p imps' ih =>
      intro hsub hnd_s
      simp only [List.map_cons, List.nodup_cons] at hnd_s
      have hp := himp_mem p (hsub p List.mem_cons_self)
      have ih' := ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) hnd_s.2
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_eraseDups _, ih', ?_⟩
      intro r hr r' hmem_tl heq; subst heq
      rw [List.mem_flatMap] at hmem_tl
      obtain ⟨q, hq, hr_q⟩ := hmem_tl
      have hq_imp := himp_mem q (hsub q (List.mem_cons_of_mem _ hq))
      have hne_reg : q.2 ≠ p.2 := fun he => hnd_s.1 (he ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hne_id : q.1.id ≠ p.1.id := fun he =>
        hne_reg (Option.some.inj (by rw [← hq_imp.2.2, ← hp.2.2, nodup_find_eq_of_id_top hnd_id hq_imp.1 hp.1 he]))
      exact (hval p.1 hp.1).2.2.2.2.2.2.2.2.2.2.1 q.1 hq_imp.1 hne_id r
        (List.mem_eraseDups.mp hr) (List.mem_eraseDups.mp hr_q)
  rw [List.nodup_append]
  refine ⟨hnd_all.1, hloop gfd.implicitRegions (fun _ h => h) hnd_all.2.1, ?_⟩
  intro r hr r' hmem heq; subst heq
  rw [List.mem_flatMap] at hmem
  obtain ⟨p, hp, hr_p⟩ := hmem
  have hp_m := himp_mem p hp
  exact (hval p.1 hp_m.1).2.2.2.2.2.2.2.2.2.1 r (List.mem_eraseDups.mp hr_p) hr

private theorem fanoutAbsId_not_mem_flatExpandFanoutAbsIds {gfd : GFunDecl} {θ : TySubst}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId} {staticId : LLBCSharp.AbsId}
    (hdisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds) :
    fanoutAbsId staticId 0 ∉ flatExpandFanoutAbsIds gfd θ absIds mainImpIds := by
  dsimp only [flatExpandFanoutAbsIds]
  rw [List.mem_append]
  rintro (h1 | h2)
  · obtain ⟨aid, haid, heq⟩ := List.mem_map.mp h1
    have := (fanoutAbsId_inj heq).1; subst this
    exact hdisj (List.mem_append_left _ (List.mem_append_left _ haid))
  · obtain ⟨⟨aid, r_tp⟩, hpair, hmem⟩ := List.mem_flatMap.mp h2
    have haid : aid ∈ mainImpIds := (List.of_mem_zip hpair).1
    cases hf : gfd.tyParams.find? (fun tp => tp.implicitRegion == some r_tp) with
    | none => rw [hf] at hmem; cases hmem
    | some tp =>
      rw [hf] at hmem
      obtain ⟨idx, _, heq⟩ := List.mem_map.mp hmem
      have := (fanoutAbsId_inj heq).1; subst this
      exact hdisj (List.mem_append_right _ haid)

private theorem toSymbolicFunDecl_regions_not_containsStatic_ef {gfd : GFunDecl} {θ : TySubst}
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnoStaticReg : gfd.regions.contains LLBCSharp.staticRegion = false) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regions.contains LLBCSharp.staticRegion = false := by
  rw [toSymbolicFunDecl_substGFunDecl_regions_ef,
    instRegions_eq_append_flat_ef hnd_id hval hnone himp_complete,
    Bool.eq_false_iff]
  intro hc
  rcases List.mem_append.mp (List.contains_iff_mem.mp hc) with h1 | h2
  · rw [List.contains_iff_mem.mpr h1] at hnoStaticReg; cases hnoStaticReg
  · obtain ⟨p, hp, hmem⟩ := List.mem_flatMap.mp h2
    have htp : p.1 ∈ gfd.tyParams := by
      simp only [GFunDecl.implicitRegions, List.mem_filterMap] at hp
      rcases hp with ⟨tp', htp', hopt⟩
      cases hnb : tp'.noBorrows
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hopt
        rcases hopt with ⟨_, _, heq⟩; cases heq; exact htp'
      · simp [hnb] at hopt
    have hraw := List.mem_eraseDups.mp hmem
    have hns := hval.not_containsStatic htp
    have hmem_ns : LLBCSharp.staticRegion ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).nonStaticRegions := by
      rw [hval.nonStaticRegions_eq_allRegions htp]; exact hraw
    exact (bne_iff_ne.mp (List.mem_filter.mp hmem_ns).2) rfl

private theorem lowerFlatAbsMapExpandFanout_staticRegion_nil_ef
    (loanOf : PathLoanFn) (symOf : PathSymFn)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (hnoStaticReg : fnRegs.contains LLBCSharp.staticRegion = false)
    (A : LLBC.RegionVar → List GVal × List GAbsProj)
    (M : LLBC.RegionVar → List GAbsProj) :
    (lowerFlatAbsMapExpandFanout loanOf symOf tps fnRegs θ A M LLBCSharp.staticRegion).1 = [] := by
  dsimp only [lowerFlatAbsMapExpandFanout]
  rw [hnoStaticReg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hf : tps.find? (fun tp => !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains LLBCSharp.staticRegion) with
  | none => rfl
  | some tp =>
    exfalso
    have htp := List.mem_of_find?_eq_some hf
    have hsat := List.find?_some (p := fun tp : TyParamDecl =>
      !tp.noBorrows && (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.contains LLBCSharp.staticRegion) hf
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hsat
    have hmem_ns : LLBCSharp.staticRegion ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions := by
      rw [hval.nonStaticRegions_eq_allRegions htp]; exact hsat.2
    exact (bne_iff_ne.mp (List.mem_filter.mp hmem_ns).2) rfl

theorem regionsStaticWF_substGFunDecl_ef (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnoStaticReg : gfd.regions.contains LLBCSharp.staticRegion = false)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = [])
    (hparamTvars : ∀ p ∈ gfd.params, tvarInEF gfd.tyParams p.2 = true)
    (hretTvars : tvarInEF gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true)
    (hretExp : explicitRegsInEF gfd.regions gfd.retTy = true)
    (hparamShape : ∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true)
    (hlocalShape : ∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true)
    (hretShape : gfd.retTy.staticShapeOkOf gfd.tyParams = true)
    (hbodyShape : gfd.body.staticShapeOkOf gfd.tyParams = true) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regionsStaticWF = true := by
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hno_st_fd : (!fd.regions.contains LLBCSharp.staticRegion) = true := by
    rw [Bool.not_eq_true']
    exact toSymbolicFunDecl_regions_not_containsStatic_ef hnd_id hval hnone himp_complete hnoStaticReg
  have hemit_fd : (!fd.regions.isEmpty || !fd.emitBack) = true := by
    have he : fd.emitBack = false := rfl
    simp [he]
  have houtl_fd : fd.outlives.all (fun (r₁, r₂) => r₁ != LLBCSharp.staticRegion && r₂ != LLBCSharp.staticRegion) = true := by
    have ho : fd.outlives = [] := outlives_substGFunDecl_eq_nil_ef gfd θ hval hout htpOut
    simp [ho]
  have hpar_fd : fd.params.all (fun (_, τ) => τ.staticShapeOk && τ.nonStaticRegions.all fd.regions.contains) = true := by
    rw [List.all_eq_true]
    intro p hp
    have hall_p := mem_allRegions_params_substGFunDecl_ef gfd θ hnd_id hval hnone himp_complete hparamTvars hparamExp p hp
    rw [toSymbolicFunDecl_substGFunDecl_params_ef] at hp
    obtain ⟨⟨x, gτ⟩, hg, rfl⟩ := List.mem_map.mp hp
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
    exact ⟨substGTySym_staticShapeOk_multi hval (hparamShape (x, gτ) hg),
      fun ρ hρ => hall_p ρ (List.mem_filter.mp hρ).1⟩
  have hloc_fd : fd.locals.all (fun (_, τ) => τ.staticShapeOk) = true := by
    rw [toSymbolicFunDecl_substGFunDecl_locals_ef, List.all_eq_true]
    intro p hp
    obtain ⟨⟨x, gτ⟩, hg, rfl⟩ := List.mem_map.mp hp
    exact substGTySym_staticShapeOk_multi hval (hlocalShape (x, gτ) hg)
  have hret_st : fd.retTy.staticShapeOk = true :=
    substGTySym_staticShapeOk_multi hval hretShape
  have hret_ns : fd.retTy.nonStaticRegions.all fd.regions.contains = true := by
    rw [List.all_eq_true]
    intro ρ hρ
    exact List.contains_iff_mem.mpr
      (mem_allRegions_retTy_substGFunDecl_ef gfd θ hnd_id hval hnone himp_complete hretTvars hretExp ρ (List.mem_filter.mp hρ).1)
  have hbody_st : fd.body.staticShapeOk = true :=
    substGStmtSym_staticShapeOk_multi hval hbodyShape
  change fd.regionsStaticWF = true
  simp only [LLBCSharp.FunDecl.regionsStaticWF, hno_st_fd, hemit_fd, houtl_fd, hpar_fd, hloc_fd,
    hret_st, hret_ns, hbody_st, Bool.and_self]

theorem initSymGen_subst_flat_expand_fanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hflatTvar : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      flatTvarShapeOkExpandFanout (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarInEF gfd.tyParams p.2 = true)
    (hretTvars : tvarInEF gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true)
    (hretExp : explicitRegsInEF gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrowsEF gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrowsEF gfd.tyParams θ gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrowsEF gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrowsEF gfd.tyParams gfd.retTy = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = [])
    (hinjLoan : PathFnInjective loanOf) (hinjSym : PathFnInjective symOf)
    (hfreshLoan₀ : ∀ σ p, Ω₀.FreshLoan (loanOf σ p))
    (hfreshSym₀ : ∀ σ p, Ω₀.FreshSym (symOf σ p)) :
    LLBCSharp.InitSym (substGFunDecl θ gfd).toSymbolicFunDecl
      (flatExpandFanoutAbsIds gfd θ absIds (initMainImpIdsEF hinit))
      (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_ext M_ext)
      (paramVals.map (substGValExpandPath loanOf symOf θ))
      (substGStateExpandFanout loanOf symOf gfd.tyParams θ Ω₀) := by
  rcases hinit with ⟨hlenAbs, hlenPipe, hlenImp, hnodupAll, hnodupVars, hnodupRegs,
    hext, hparams, hdisjExtParams, hdisjExtParamsSym, hA_in, hΩ,
    hstaticDisj, hnoStaticReg, _hnoImpStatic, _hnoImpRegsStatic, hparamShape⟩
  rename_i pipeIds mainImpIds A_out P_out M_out A_in staticId
  change LLBCSharp.InitSym _ (flatExpandFanoutAbsIds gfd θ absIds mainImpIds) _ _ _
  have hnd_regs := (List.nodup_append.mp hnodupRegs).1
  have himp_uniq : ∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion :=
    imp_uniq_of_nodup_regs_ef hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
  have himp_fn : ∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions := by
    intro tp htp r_tp hreg hmem
    have hnb : tp.noBorrows = false := by
      cases hb : tp.noBorrows
      · rfl
      · rw [hnone tp htp hb] at hreg; cases hreg
    have hr_imp : r_tp ∈ gfd.implicitRegions.map Prod.snd :=
      List.mem_map.mpr ⟨(tp, r_tp), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
    exact (List.nodup_append.mp hnodupRegs).2.2 r_tp hmem r_tp hr_imp rfl
  have hsup_ext := initExternGenList_support_ef hnd_id hext (fun τ hτ => by
    obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
  have hsup_par := projOutputGenList_support_ef hnd_id hparams (fun τ hτ => by
    obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
  have hA_out_static_nil : (A_out LLBCSharp.staticRegion).1 = [] := by
    cases hst : (A_out LLBCSharp.staticRegion).1 with
    | nil => rfl
    | cons _ _ =>
      have hmem := hsup_par.1 LLBCSharp.staticRegion (.inl (by simp [hst]))
      rw [List.contains_iff_mem.mpr hmem] at hnoStaticReg; cases hnoStaticReg
  have hA_in_noStatic : A_in = buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
      (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) := by
    rw [hA_in, hA_out_static_nil, mkStaticOutGAbs_nil, List.append_nil]
  have hA_sup : ∀ r, (((A_ext r).1 ++ (A_out r).1) ≠ [] ∨ ((A_ext r).2 ++ (A_out r).2) ≠ []) → r ∈ gfd.regions := by
    intro r hr
    rcases hr with hr | hr <;> rcases append_ne_nil_ef hr with h | h
    · exact hsup_ext.1 r (.inl h)
    · exact hsup_par.1 r (.inl h)
    · exact hsup_ext.1 r (.inr h)
    · exact hsup_par.1 r (.inr h)
  have hP_sup : ∀ r, (P_ext r ++ P_out r) ≠ [] → r ∈ gfd.implicitRegions.map Prod.snd ∧ gfd.outerRegionsOfImplicit r ≠ [] := by
    intro r hr
    rcases append_ne_nil_ef hr with h | h
    · obtain ⟨tp, htp, hnb, hreg, ⟨τ, hτ, hcol⟩, _⟩ := hsup_ext.2.1 r h
      obtain ⟨⟨x, τ'⟩, hx, rfl⟩ := List.mem_map.mp hτ
      refine ⟨List.mem_map.mpr ⟨(tp, r), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩, fun hnil => ?_⟩
      dsimp only [GFunDecl.outerRegionsOfImplicit] at hnil
      exact hcol (List.eq_nil_iff_forall_not_mem.mpr fun ρ hρ =>
        mem_eraseDups_nil_ef hnil (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(x, τ'), hx, hρ⟩)))
    · obtain ⟨tp, htp, hnb, hreg, ⟨τ, hτ, hcol⟩, _⟩ := hsup_par.2.1 r h
      obtain ⟨⟨x, τ'⟩, hx, rfl⟩ := List.mem_map.mp hτ
      refine ⟨List.mem_map.mpr ⟨(tp, r), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩, fun hnil => ?_⟩
      dsimp only [GFunDecl.outerRegionsOfImplicit] at hnil
      exact hcol (List.eq_nil_iff_forall_not_mem.mpr fun ρ hρ =>
        mem_eraseDups_nil_ef hnil (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(x, τ'), hx, hρ⟩)))
  have hM_sup : ∀ r, (M_ext r ++ M_out r) ≠ [] → r ∈ gfd.implicitRegions.map Prod.snd := by
    intro r hr
    rcases append_ne_nil_ef hr with h | h
    · obtain ⟨tp, htp, hnb, hreg, _⟩ := hsup_ext.2.2 r h
      exact List.mem_map.mpr ⟨(tp, r), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
    · obtain ⟨tp, htp, hnb, hreg, _⟩ := hsup_par.2.2 r h
      exact List.mem_map.mpr ⟨(tp, r), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
  have hmem_var_pv : ∀ v ∈ paramVals, ∃ x, (.var x, v) ∈ Ω₀.env := by
    intro v hv_mem
    have hlen_pv : (gfd.params.map Prod.fst).length = paramVals.length := by
      simpa using projOutputGenList_length_eq_ef hparams
    have hnd_v := hnodupVars
    rw [List.nodup_cons, List.nodup_append] at hnd_v
    obtain ⟨x, hx, hmem_bv⟩ :=
      mem_bindVars_of_nodup_ef (Ω := GState.mk [] [] 0 0 0) hlen_pv hnd_v.2.1 v hv_mem
    have hnot_loc : x ∉ gfd.locals.map Prod.fst := fun hl => hnd_v.2.2.2 x hx x hl rfl
    have hne_ret : LLBCSharp.Ident.var x ≠ .var gfd.retVar := fun h => by
      cases h; exact hnd_v.1 (List.mem_append_left _ hx)
    have hmem_env :=
      mem_setIdent_preserved_ef (v' := GVal.bot gfd.retTy) hne_ret (mem_bindBotVars_preserved_ef hmem_bv hnot_loc)
    exact ⟨x, hΩ ▸ hmem_env⟩
  have hΩ₀_loan : ∀ ℓ,
      (GAbsMap.containsLoan A_ext P_ext M_ext ℓ ∨ GAbsMap.containsLoan A_out P_out M_out ℓ ∨
       paramVals.any (GVal.containsLoan ℓ) = true) → Ω₀.containsLoan ℓ = true := by
    intro ℓ h
    simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
    rcases h with h1 | h2 | hpar
    · have hm := gabsMap_containsLoan_merge_ef (A₀ := A_ext) (A₁ := A_out) (P₀ := P_ext) (P₁ := P_out)
        (M₀ := M_ext) (M₁ := M_out) (.inl h1)
      obtain ⟨A, hA, hAl⟩ := gabsMap_containsLoan_in_buildGenAbsList_ef hlenAbs hnd_regs
        hparamExp hretExp _ _ _ (fun _ => []) (fun _ => []) hA_sup hP_sup hM_sup hm
      exact .inr ⟨A, by rw [hΩ, GState.pushAbsList, hA_in_noStatic]; exact List.mem_append_right _ hA, hAl⟩
    · have hm := gabsMap_containsLoan_merge_ef (A₀ := A_ext) (A₁ := A_out) (P₀ := P_ext) (P₁ := P_out)
        (M₀ := M_ext) (M₁ := M_out) (.inr h2)
      obtain ⟨A, hA, hAl⟩ := gabsMap_containsLoan_in_buildGenAbsList_ef hlenAbs hnd_regs
        hparamExp hretExp _ _ _ (fun _ => []) (fun _ => []) hA_sup hP_sup hM_sup hm
      exact .inr ⟨A, by rw [hΩ, GState.pushAbsList, hA_in_noStatic]; exact List.mem_append_right _ hA, hAl⟩
    · obtain ⟨v, hv_mem, hvl⟩ := List.any_eq_true.mp hpar
      obtain ⟨x, hx⟩ := hmem_var_pv v hv_mem
      exact .inl ⟨(.var x, v), hx, hvl⟩
  have hΩ₀_sym : ∀ σ,
      (GAbsMap.containsSym A_ext P_ext M_ext σ ∨ GAbsMap.containsSym A_out P_out M_out σ ∨
       paramVals.any (GVal.containsSym σ) = true) → Ω₀.containsSym σ = true := by
    intro σ h
    simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
    rcases h with h1 | h2 | hpar
    · have hm := gabsMap_containsSym_merge_ef (A₀ := A_ext) (A₁ := A_out) (P₀ := P_ext) (P₁ := P_out)
        (M₀ := M_ext) (M₁ := M_out) (.inl h1)
      obtain ⟨A, hA, hAs⟩ := gabsMap_containsSym_in_buildGenAbsList_ef hlenAbs hnd_regs
        hparamExp hretExp _ _ _ (fun _ => []) (fun _ => []) hA_sup hP_sup hM_sup hm
      exact .inr ⟨A, by rw [hΩ, GState.pushAbsList, hA_in_noStatic]; exact List.mem_append_right _ hA, hAs⟩
    · have hm := gabsMap_containsSym_merge_ef (A₀ := A_ext) (A₁ := A_out) (P₀ := P_ext) (P₁ := P_out)
        (M₀ := M_ext) (M₁ := M_out) (.inr h2)
      obtain ⟨A, hA, hAs⟩ := gabsMap_containsSym_in_buildGenAbsList_ef hlenAbs hnd_regs
        hparamExp hretExp _ _ _ (fun _ => []) (fun _ => []) hA_sup hP_sup hM_sup hm
      exact .inr ⟨A, by rw [hΩ, GState.pushAbsList, hA_in_noStatic]; exact List.mem_append_right _ hA, hAs⟩
    · obtain ⟨v, hv_mem, hvs⟩ := List.any_eq_true.mp hpar
      obtain ⟨x, hx⟩ := hmem_var_pv v hv_mem
      exact .inl ⟨(.var x, v), hx, hvs⟩
  have hnoLoanOf : ∀ σ p ℓ,
      (GAbsMap.containsLoan A_ext P_ext M_ext ℓ ∨ GAbsMap.containsLoan A_out P_out M_out ℓ ∨
       paramVals.any (GVal.containsLoan ℓ) = true) → loanOf σ p ≠ ℓ := by
    intro σ p ℓ h heq
    have hf := hfreshLoan₀ σ p
    have hc := hΩ₀_loan ℓ h
    rw [← heq, hf] at hc; cases hc
  have hnoSymOf : ∀ σ₀ p σ,
      (GAbsMap.containsSym A_ext P_ext M_ext σ ∨ GAbsMap.containsSym A_out P_out M_out σ ∨
       paramVals.any (GVal.containsSym σ) = true) → symOf σ₀ p ≠ σ := by
    intro σ₀ p σ h heq
    have hf := hfreshSym₀ σ₀ p
    have hc := hΩ₀_sym σ h
    rw [← heq, hf] at hc; cases hc
  have hfd_regs : (substGFunDecl θ gfd).toSymbolicFunDecl.regions =
      gfd.regions ++ gfd.implicitRegions.flatMap (fun p => (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups) := by
    rw [toSymbolicFunDecl_substGFunDecl_regions_ef]
    exact instRegions_eq_append_flat_ef hnd_id hval hnone himp_complete
  have hlenAbs' : (flatExpandFanoutAbsIds gfd θ absIds mainImpIds).length =
      (substGFunDecl θ gfd).toSymbolicFunDecl.regions.length := by
    rw [toSymbolicFunDecl_substGFunDecl_regions_ef]
    exact flatExpandFanoutAbsIds_length hlenAbs hlenImp hnd_id hval hnone himp_complete himp_uniq
  have hnodupAbs' : (flatExpandFanoutAbsIds gfd θ absIds mainImpIds).Nodup :=
    flatExpandFanoutAbsIds_nodup hnodupAll
  have hext_c : LLBCSharp.InitExternList LLBCSharp.State.empty
      ((substGFunDecl θ gfd).toSymbolicFunDecl.params.map Prod.snd)
      (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_ext M_ext) := by
    rw [← substGStateExpandFanout_empty loanOf symOf gfd.tyParams θ, toSymbolicFunDecl_substGFunDecl_params_ef]
    have hpar_eq : List.map Prod.snd (List.map (fun p => (p.1, substGTySym θ p.2)) gfd.params) =
        (gfd.params.map Prod.snd).map (substGTySym θ) := by
      simp [List.map_map, Function.comp_def]
    rw [hpar_eq]
    exact initExternGenList_subst_flat_expand_fanout loanOf symOf gfd.tyParams gfd.regions θ
      hval hnd_id himp_fn himp_uniq hflatTvar hinjLoan hext
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamNoMut (x, _) hx)
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamAdt (x, _) hx)
      (fun σ p hc => hnoLoanOf σ p (loanOf σ p) (.inl hc) rfl)
  have hparams_c : LLBCSharp.ProjOutputList LLBCSharp.State.empty
      ((substGFunDecl θ gfd).toSymbolicFunDecl.params.map Prod.snd)
      (paramVals.map (substGValExpandPath loanOf symOf θ))
      (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_out M_out) := by
    rw [← substGStateExpandFanout_empty loanOf symOf gfd.tyParams θ, toSymbolicFunDecl_substGFunDecl_params_ef]
    have hpar_eq : List.map Prod.snd (List.map (fun p => (p.1, substGTySym θ p.2)) gfd.params) =
        (gfd.params.map Prod.snd).map (substGTySym θ) := by
      simp [List.map_map, Function.comp_def]
    rw [hpar_eq]
    exact projOutputGenList_subst_flat_expand_fanout loanOf symOf gfd.tyParams gfd.regions θ
      hval hnd_id himp_fn himp_uniq hflatTvar hinjLoan hinjSym hparams
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamTvars (x, _) hx)
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamNoMut (x, _) hx)
      (fun τ hτ => by obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamAdt (x, _) hx)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun σ p ℓ h => by rcases h with h | h <;> exact hnoLoanOf σ p ℓ (by simp [h]))
      (fun σ₀ p σ h => by rcases h with h | h <;> exact hnoSymOf σ₀ p σ (by simp [h]))
  have hdisj_loan_c : ∀ ℓ,
      LLBCSharp.AbsMap.containsLoan (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_ext M_ext) ℓ →
      ((paramVals.map (substGValExpandPath loanOf symOf θ)).any (fun v => v.containsLoan ℓ)) = false ∧
      ¬ LLBCSharp.AbsMap.containsLoan (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_out M_out) ℓ := by
    intro ℓ ha
    rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf gfd.tyParams gfd.regions θ A_ext P_ext M_ext ha with
      hl | ⟨σ₀, p₀, hs₀, rfl⟩
    · have hd := hdisjExtParams ℓ hl
      constructor
      · rw [Bool.eq_false_iff]; intro hany
        obtain ⟨w, hw, hwl⟩ := List.any_eq_true.mp hany
        obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
        rcases substGValExpandPath_containsLoan_imp loanOf symOf θ ℓ hwl with h1 | ⟨σ₁, p₁, _, hσℓ⟩
        · have hbt : paramVals.any (fun v => v.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨gv, hgv, h1⟩
          rw [hd.1] at hbt; cases hbt
        · exact hnoLoanOf σ₁ p₁ ℓ (.inl hl) hσℓ
      · intro ha1
        rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf gfd.tyParams gfd.regions θ A_out P_out M_out ha1 with
          h1 | ⟨σ₁, p₁, _, hσℓ⟩
        · exact hd.2 h1
        · exact hnoLoanOf σ₁ p₁ ℓ (.inl hl) hσℓ
    · have hd := hdisjExtParamsSym σ₀ hs₀
      constructor
      · rw [Bool.eq_false_iff]; intro hany
        obtain ⟨w, hw, hwl⟩ := List.any_eq_true.mp hany
        obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
        rcases substGValExpandPath_containsLoan_imp loanOf symOf θ (loanOf σ₀ p₀) hwl with h1 | ⟨σ₁, p₁, hs₁, hσ'⟩
        · exact hnoLoanOf σ₀ p₀ (loanOf σ₀ p₀) (.inr (.inr (List.any_eq_true.mpr ⟨gv, hgv, h1⟩))) rfl
        · have hσeq := (hinjLoan _ _ _ _ hσ').1; subst hσeq
          have hbt : paramVals.any (fun v => v.containsSym σ₁) = true := List.any_eq_true.mpr ⟨gv, hgv, hs₁⟩
          rw [hd.1] at hbt; cases hbt
      · intro ha1
        rcases lowerFlatAbsMapExpandFanout_containsLoan_imp loanOf symOf gfd.tyParams gfd.regions θ A_out P_out M_out ha1 with
          h1 | ⟨σ₁, p₁, hs₁, hσ'⟩
        · exact hnoLoanOf σ₀ p₀ (loanOf σ₀ p₀) (.inr (.inl h1)) rfl
        · have hσeq := (hinjLoan _ _ _ _ hσ').1; subst hσeq
          exact hd.2 hs₁
  have hdisj_sym_c : ∀ σ,
      LLBCSharp.AbsMap.containsSym (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_ext M_ext) σ →
      ((paramVals.map (substGValExpandPath loanOf symOf θ)).any (fun v => v.containsSym σ)) = false ∧
      ¬ LLBCSharp.AbsMap.containsSym (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_out M_out) σ := by
    intro σ ha
    rcases lowerFlatAbsMapExpandFanout_containsSym_imp loanOf symOf gfd.tyParams gfd.regions θ A_ext P_ext M_ext ha with
      hs | ⟨σ₀, p₀, hs₀, rfl⟩
    · have hd := hdisjExtParamsSym σ hs
      constructor
      · rw [Bool.eq_false_iff]; intro hany
        obtain ⟨w, hw, hws⟩ := List.any_eq_true.mp hany
        obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
        rcases substGValExpandPath_containsSym_imp loanOf symOf θ σ hws with h1 | ⟨σ₁, p₁, _, hσ'⟩
        · have hbt : paramVals.any (fun v => v.containsSym σ) = true := List.any_eq_true.mpr ⟨gv, hgv, h1⟩
          rw [hd.1] at hbt; cases hbt
        · exact hnoSymOf σ₁ p₁ σ (.inl hs) hσ'
      · intro ha1
        rcases lowerFlatAbsMapExpandFanout_containsSym_imp loanOf symOf gfd.tyParams gfd.regions θ A_out P_out M_out ha1 with
          h1 | ⟨σ₁, p₁, _, hσ'⟩
        · exact hd.2 h1
        · exact hnoSymOf σ₁ p₁ σ (.inl hs) hσ'
    · have hd := hdisjExtParamsSym σ₀ hs₀
      constructor
      · rw [Bool.eq_false_iff]; intro hany
        obtain ⟨w, hw, hws⟩ := List.any_eq_true.mp hany
        obtain ⟨gv, hgv, rfl⟩ := List.mem_map.mp hw
        rcases substGValExpandPath_containsSym_imp loanOf symOf θ (symOf σ₀ p₀) hws with h1 | ⟨σ₁, p₁, hs₁, hσ'⟩
        · exact hnoSymOf σ₀ p₀ (symOf σ₀ p₀) (.inr (.inr (List.any_eq_true.mpr ⟨gv, hgv, h1⟩))) rfl
        · have hσeq := (hinjSym _ _ _ _ hσ').1; subst hσeq
          have hbt : paramVals.any (fun v => v.containsSym σ₁) = true := List.any_eq_true.mpr ⟨gv, hgv, hs₁⟩
          rw [hd.1] at hbt; cases hbt
      · intro ha1
        rcases lowerFlatAbsMapExpandFanout_containsSym_imp loanOf symOf gfd.tyParams gfd.regions θ A_out P_out M_out ha1 with
          h1 | ⟨σ₁, p₁, hs₁, hσ'⟩
        · exact hnoSymOf σ₀ p₀ (symOf σ₀ p₀) (.inr (.inl h1)) rfl
        · have hσeq := (hinjSym _ _ _ _ hσ').1; subst hσeq
          exact hd.2 hs₁
  have hadtA : AdtOnlyProjsInA_ef (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2)) := by
    intro r p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact adtOnlyProjsInA_of_initExternGenList_ef hext r p h1
    · exact adtOnlyProjsInA_of_projOutputGenList_ef hparams r p h2
  have hA_in_c := buildGenAbsList_subst_flat_expand_fanout loanOf symOf gfd θ
    hlenAbs hlenImp hnodupAll hnodupRegs hval hnd_id hnone himp_complete himp_uniq
    hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hparamAdt hretAdt
    (P_pipe := fun r => P_ext r ++ P_out r) (M_imp := fun r => M_ext r ++ M_out r)
    hadtA (fun _ _ => rfl)
  dsimp only at hA_in_c
  rw [← hA_in_noStatic] at hA_in_c
  have hΩ_eq := substGStateExpandFanout_initSymState_ef loanOf symOf gfd θ paramVals A_in _ hA_in_c
  rw [← hΩ] at hΩ_eq
  rw [hΩ_eq]
  have hnd_vars_c : ((substGFunDecl θ gfd).toSymbolicFunDecl.retVar ::
      ((substGFunDecl θ gfd).toSymbolicFunDecl.params.map Prod.fst ++
       (substGFunDecl θ gfd).toSymbolicFunDecl.locals.map Prod.fst)).Nodup := by
    rw [toSymbolicFunDecl_substGFunDecl_retVar_ef, toSymbolicFunDecl_substGFunDecl_params_ef,
      toSymbolicFunDecl_substGFunDecl_locals_ef]
    simpa [List.map_map, Function.comp_def] using hnodupVars
  have hnd_regs_c : (substGFunDecl θ gfd).toSymbolicFunDecl.regions.Nodup := by
    rw [hfd_regs]; exact flatRegions_nodup_ef hnd_id hval hnone himp_uniq hnodupRegs
  have hnest_self := nestedInnerRegions_substGFunDecl_eq_nil_ef gfd θ
    hval hparamTvars hretTvars hparamNoMut hretNoMut hparamAdt hretAdt
  have hout_c := outlives_substGFunDecl_eq_nil_ef gfd θ hval hout htpOut
  have hst_nil_c := lowerFlatAbsMapExpandFanout_staticRegion_nil_ef loanOf symOf hval hnoStaticReg A_out M_out
  have hparamShape_c : ((substGFunDecl θ gfd).toSymbolicFunDecl.params.map Prod.snd).all LLBCSharp.Ty.staticShapeOk = true := by
    rw [toSymbolicFunDecl_substGFunDecl_params_ef, List.all_eq_true]
    intro τ hτ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    obtain ⟨⟨x, gτ⟩, hg, rfl⟩ := List.mem_map.mp hp
    exact substGTySym_staticShapeOk_multi hval
      (List.all_eq_true.mp hparamShape gτ (List.mem_map.mpr ⟨(x, gτ), hg, rfl⟩))
  exact LLBCSharp.InitSym.mk (staticId := fanoutAbsId staticId 0)
    hlenAbs' hnodupAbs' hext_c hparams_c hdisj_loan_c hdisj_sym_c (by
      dsimp only
      rw [hst_nil_c, LLBCSharp.mkStaticOutAbs_nil, List.append_nil,
        lowerFlatAbsMapExpandFanout_append loanOf symOf gfd.tyParams gfd.regions θ _ _ _ _
          (initExternGenList_adtOnly_ef hext) (projOutputGenList_adtOnly_ef hparams)])
    hnd_vars_c hnd_regs_c hnest_self.1 hnest_self.2 hout_c
    (fanoutAbsId_not_mem_flatExpandFanoutAbsIds hstaticDisj)
    (toSymbolicFunDecl_regions_not_containsStatic_ef hnd_id hval hnone himp_complete hnoStaticReg)
    hparamShape_c

theorem initSymGen_absIds_flat_ef (loanOf : PathLoanFn) (symOf : PathSymFn)
    (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarInEF gfd.tyParams p.2 = true)
    (hretTvars : tvarInEF gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true)
    (hretExp : explicitRegsInEF gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrowsEF gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrowsEF gfd.tyParams θ gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrowsEF gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrowsEF gfd.tyParams gfd.retTy = true) :
    (substGStateExpandFanout loanOf symOf gfd.tyParams θ Ω₀).abs.map LLBCSharp.RegionAbs.absId =
      flatExpandFanoutAbsIds gfd θ absIds (initMainImpIdsEF hinit) := by
  rcases hinit with ⟨hlenAbs, hlenPipe, hlenImp, hnodupAll, hnodupVars, hnodupRegs,
    hext, hparams, hdisjExtParams, hdisjExtParamsSym, hA_in, hΩ,
    _hstaticDisj, hnoStaticReg, _hnoImpStatic, _hnoImpRegsStatic, _hparamShape⟩
  rename_i pipeIds mainImpIds A_out P_out M_out A_in staticId
  have hsup_par := projOutputGenList_support_ef hnd_id hparams (fun τ hτ => by
    obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
  have hA_out_static_nil : (A_out LLBCSharp.staticRegion).1 = [] := by
    cases hst : (A_out LLBCSharp.staticRegion).1 with
    | nil => rfl
    | cons _ _ =>
      have hmem := hsup_par.1 LLBCSharp.staticRegion (.inl (by simp [hst]))
      rw [List.contains_iff_mem.mpr hmem] at hnoStaticReg; cases hnoStaticReg
  have hA_in_noStatic : A_in = buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
      (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) := by
    rw [hA_in, hA_out_static_nil, mkStaticOutGAbs_nil, List.append_nil]
  have himp_uniq : ∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion :=
    imp_uniq_of_nodup_regs_ef hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
  have hadtA : AdtOnlyProjsInA_ef (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2)) := by
    intro r p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact adtOnlyProjsInA_of_initExternGenList_ef hext r p h1
    · exact adtOnlyProjsInA_of_projOutputGenList_ef hparams r p h2
  have hA_in_c := buildGenAbsList_subst_flat_expand_fanout loanOf symOf gfd θ
    hlenAbs hlenImp hnodupAll hnodupRegs hval hnd_id hnone himp_complete himp_uniq
    hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hparamAdt hretAdt
    (P_pipe := fun r => P_ext r ++ P_out r) (M_imp := fun r => M_ext r ++ M_out r)
    hadtA (fun _ _ => rfl)
  dsimp only at hA_in_c
  rw [← hA_in_noStatic] at hA_in_c
  have hΩ_eq := substGStateExpandFanout_initSymState_ef loanOf symOf gfd θ paramVals A_in _ hA_in_c
  rw [← hΩ] at hΩ_eq
  rw [hΩ_eq, LLBCSharp.FunDecl.initSymState_abs, List.map_map]
  have hlen' : (flatExpandFanoutAbsIds gfd θ absIds mainImpIds).length =
      (substGFunDecl θ gfd).toSymbolicFunDecl.regions.length := by
    rw [toSymbolicFunDecl_substGFunDecl_regions_ef]
    exact flatExpandFanoutAbsIds_length hlenAbs hlenImp hnd_id hval hnone himp_complete himp_uniq
  change List.map Prod.fst ((flatExpandFanoutAbsIds gfd θ absIds mainImpIds).zip
      (substGFunDecl θ gfd).toSymbolicFunDecl.regions) =
    flatExpandFanoutAbsIds gfd θ absIds mainImpIds
  exact List.map_fst_zip (Nat.le_of_eq hlen')

theorem initSymGen_erasedAbsEmptyVals_ef (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (_hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true) :
    ErasedAbsEmptyVals gfd.tyParams θ Ω₀ := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId
      hlenAbs _ _ _ _ hnodupRegs hext hparams _ _ hA_in hΩ _ hnoStaticReg _ _ _ =>
  have himp_fn : ∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions := by
    intro tp htp r_tp hreg hmem
    have hnb : tp.noBorrows = false := by
      cases hb : tp.noBorrows
      · rfl
      · rw [hnone tp htp hb] at hreg; cases hreg
    have hr_imp : r_tp ∈ gfd.implicitRegions.map Prod.snd :=
      List.mem_map.mpr ⟨(tp, r_tp), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
    exact (List.nodup_append.mp hnodupRegs).2.2 r_tp hmem r_tp hr_imp rfl
  have hsup_ext := initExternGenList_support_ef hnd_id hext (fun τ hτ => by
    obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
  have hsup_par := projOutputGenList_support_ef hnd_id hparams (fun τ hτ => by
    obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
  have hA_out_static_nil : (A_out LLBCSharp.staticRegion).1 = [] := by
    cases hst : (A_out LLBCSharp.staticRegion).1 with
    | nil => rfl
    | cons _ _ =>
      have hmem := hsup_par.1 LLBCSharp.staticRegion (.inl (by simp [hst]))
      rw [List.contains_iff_mem.mpr hmem] at hnoStaticReg; cases hnoStaticReg
  have hA_in_noStatic : A_in = buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
      (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) := by
    rw [hA_in, hA_out_static_nil, mkStaticOutGAbs_nil, List.append_nil]
  intro A hA her
  rw [hΩ, GState.pushAbsList, gstate_abs_setIdent_ef, gstate_abs_bindBotVars_ef,
    gstate_abs_bindVars_ef, hA_in_noStatic] at hA
  dsimp only at hA
  rw [List.nil_append] at hA
  dsimp only [buildGenAbsList] at hA
  rcases List.mem_append.mp hA with hexp | himp
  · obtain ⟨⟨aid, ρ⟩, hpair, rfl⟩ := List.mem_map.mp hexp
    have hρ := (List.of_mem_zip hpair).2
    have hm1 := mapRegion_fnReg_eq gfd.tyParams gfd.regions θ himp_fn hρ
    simp [GRegionAbs.isErased, hm1] at her
  · rw [List.mem_flatMap] at himp
    obtain ⟨r_tp, _, hbody⟩ := himp
    split at hbody
    · rw [List.mem_singleton] at hbody; subst hbody
      have hmap_nil : mapRegion gfd.tyParams θ r_tp = [] := by
        simpa [GRegionAbs.isErased] using her
      refine ⟨rfl, fun p hp => ?_⟩
      dsimp only at hp
      rw [List.flatMap_nil, List.append_nil] at hp
      rcases List.mem_append.mp hp with hp_e | hp_o
      · obtain ⟨_, _, _, _, hM⟩ := hsup_ext.2.2 r_tp (by intro he; rw [he] at hp_e; cases hp_e)
        obtain ⟨σ, τ', rfl | rfl⟩ := hM p hp_e <;> simp [substGAbsProj?, hmap_nil]
      · obtain ⟨_, _, _, _, hM⟩ := hsup_par.2.2 r_tp (by intro he; rw [he] at hp_o; cases hp_o)
        obtain ⟨σ, τ', rfl | rfl⟩ := hM p hp_o <;> simp [substGAbsProj?, hmap_nil]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbody
      rcases hbody with rfl | rfl
      · have hmap_nil : mapRegion gfd.tyParams θ r_tp = [] := by
          simpa [GRegionAbs.isErased] using her
        refine ⟨rfl, fun p hp => ?_⟩
        dsimp only at hp
        rw [List.flatMap_nil, List.append_nil] at hp
        rcases List.mem_append.mp hp with hp_e | hp_o
        · obtain ⟨_, _, _, _, _, hP⟩ := hsup_ext.2.1 r_tp (by intro he; rw [he] at hp_e; cases hp_e)
          obtain ⟨ℓ, τ', rfl | rfl⟩ := hP p hp_e <;> simp [substGAbsProj?, hmap_nil]
        · obtain ⟨_, _, _, _, _, hP⟩ := hsup_par.2.1 r_tp (by intro he; rw [he] at hp_o; cases hp_o)
          obtain ⟨ℓ, τ', rfl | rfl⟩ := hP p hp_o <;> simp [substGAbsProj?, hmap_nil]
      · have hmap_nil : mapRegion gfd.tyParams θ r_tp = [] := by
          simpa [GRegionAbs.isErased] using her
        refine ⟨rfl, fun p hp => ?_⟩
        dsimp only at hp
        rw [List.flatMap_nil, List.append_nil] at hp
        rcases List.mem_append.mp hp with hp_e | hp_o
        · obtain ⟨_, _, _, _, hM⟩ := hsup_ext.2.2 r_tp (by intro he; rw [he] at hp_e; cases hp_e)
          obtain ⟨σ, τ', rfl | rfl⟩ := hM p hp_e <;> simp [substGAbsProj?, hmap_nil]
        · obtain ⟨_, _, _, _, hM⟩ := hsup_par.2.2 r_tp (by intro he; rw [he] at hp_o; cases hp_o)
          obtain ⟨σ, τ', rfl | rfl⟩ := hM p hp_o <;> simp [substGAbsProj?, hmap_nil]

theorem initSymGen_uniqueAbsAt_ef (gfd : GFunDecl)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀) :
    ∀ aid, Ω₀.UniqueAbsAt aid := by
  cases hinit with
  | @mk pipeIds mainImpIds A_out P_out M_out A_in staticId
      hlenAbs hlenPipe hlenImp hnodupAll hnv hnodupRegs hex hpa hdl hds hA_in hΩ hstaticDisj _ _ _ _ =>
  have hnd_imps := (List.nodup_append.mp hnodupRegs).2.1
  let A_base := buildGenAbsList gfd absIds pipeIds mainImpIds
    (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
    (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r)
  have hnd_base : (A_base.map GRegionAbs.absId).Nodup := by
    dsimp only [A_base, buildGenAbsList]
    rw [List.map_append, List.nodup_append]
    have hnd_am := hnodupAll
    rw [List.nodup_append] at hnd_am
    have hnd_ap := hnd_am.1
    rw [List.nodup_append] at hnd_ap
    have hnd_a := hnd_ap.1
    have hnd_p := hnd_ap.2.1
    have hnd_m := hnd_am.2.1
    refine ⟨?_, ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def] using nodup_map_fst_zip_ef hnd_a
    · let mainPairs := absIds.zip gfd.regions
      let imps := gfd.implicitRegions.map Prod.snd
      let pipePairs := pipeIds.zip imps
      let impMainPairs := mainImpIds.zip imps
      let mkImpAbs : LLBC.RegionVar → List GRegionAbs := fun r_tp =>
        let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
          (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)
        let id_main := ((impMainPairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
        if outers.isEmpty then
          [{ absId := id_main, regions := [r_tp], vals := [], projs := M_ext r_tp ++ M_out r_tp,
             waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }]
        else
          let id_pipe := ((pipePairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
          [{ absId := id_pipe, regions := [r_tp], vals := [], projs := P_ext r_tp ++ P_out r_tp,
             waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
           { absId := id_main, regions := [r_tp], vals := [], projs := M_ext r_tp ++ M_out r_tp,
             waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false }]
      have hloop : ∀ (pids mids : List LLBCSharp.AbsId) (rs : List LLBC.RegionVar),
          pids.length = rs.length → mids.length = rs.length →
          (pids ++ mids).Nodup → rs.Nodup →
          (∀ r ∈ rs, ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 =
              (((pids.zip rs).find? (fun p => p.2 == r)).map Prod.fst).getD 0) →
          (∀ r ∈ rs, ((impMainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 =
              (((mids.zip rs).find? (fun p => p.2 == r)).map Prod.fst).getD 0) →
          ((rs.flatMap mkImpAbs).map GRegionAbs.absId).Nodup := by
        intro pids mids rs hlp hlm hnd_pm hnd_r hfp hfm
        induction pids generalizing mids rs with
        | nil => cases rs <;> simp at hlp ⊢
        | cons pid pids' ih =>
          cases mids with
          | nil => cases rs <;> simp at hlp hlm
          | cons mid mids' =>
            cases rs with
            | nil => simp at hlp
            | cons r rs' =>
              simp only [List.length_cons, Nat.succ.injEq] at hlp hlm
              simp only [List.nodup_cons] at hnd_r
              have hnd_pm' : pid ≠ mid ∧ pid ∉ pids' ++ mids' ∧ mid ∉ pids' ++ mids' ∧ (pids' ++ mids').Nodup := by
                rw [List.cons_append, List.nodup_cons] at hnd_pm
                have hnd_m0 := List.nodup_append.mp hnd_pm.2
                have hne : pid ≠ mid := fun he => hnd_pm.1 (he ▸ List.mem_append_right _ List.mem_cons_self)
                have hpid : pid ∉ pids' ++ mids' := fun hm =>
                  hnd_pm.1 (by rcases List.mem_append.mp hm with h1 | h2; exact List.mem_append_left _ h1; exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
                have hm_nd := List.nodup_cons.mp hnd_m0.2.1
                have hmid : mid ∉ pids' ++ mids' := fun hm => by
                  rcases List.mem_append.mp hm with h1 | h2
                  · exact hnd_m0.2.2 mid h1 mid List.mem_cons_self rfl
                  · exact hm_nd.1 h2
                exact ⟨hne, hpid, hmid, List.nodup_append.mpr ⟨hnd_m0.1, hm_nd.2,
                  fun a ha b hb heq => hnd_m0.2.2 a ha b (List.mem_cons_of_mem _ hb) heq⟩⟩
              have ih' := ih mids' rs' hlp hlm hnd_pm'.2.2.2 hnd_r.2
                (fun r' hr' => by
                  have hne' : r' ≠ r := fun he => hnd_r.1 (he ▸ hr')
                  rw [hfp r' (List.mem_cons_of_mem _ hr')]
                  simp [List.zip_cons_cons, beq_false_of_ne hne'.symm])
                (fun r' hr' => by
                  have hne' : r' ≠ r := fun he => hnd_r.1 (he ▸ hr')
                  rw [hfm r' (List.mem_cons_of_mem _ hr')]
                  simp [List.zip_cons_cons, beq_false_of_ne hne'.symm])
              have hmid_eq : ((impMainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 = mid := by
                rw [hfm r List.mem_cons_self]; simp
              have hpid_eq : ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 = pid := by
                rw [hfp r List.mem_cons_self]; simp
              have hsub_mem : ∀ x, x ∈ (rs'.flatMap mkImpAbs).map GRegionAbs.absId → x ∈ pids' ++ mids' := by
                intro x hx
                rw [List.mem_map] at hx
                obtain ⟨A, hA, rfl⟩ := hx
                rw [List.mem_flatMap] at hA
                obtain ⟨r', hr', hbody⟩ := hA
                have hp_eq := hfp r' (List.mem_cons_of_mem _ hr')
                have hm_eq := hfm r' (List.mem_cons_of_mem _ hr')
                have hne' : r' ≠ r := fun he => hnd_r.1 (he ▸ hr')
                simp only [List.zip_cons_cons, List.find?_cons, beq_false_of_ne hne'.symm] at hp_eq hm_eq
                dsimp only [mkImpAbs] at hbody
                split at hbody
                · rw [List.mem_singleton] at hbody; subst hbody; dsimp only
                  rw [hm_eq]
                  cases hf : (mids'.zip rs').find? (fun p => p.2 == r') with
                  | none =>
                    have : ∃ m, (m, r') ∈ mids'.zip rs' := by
                      have hz : (mids'.zip rs').map Prod.snd = rs' := List.map_snd_zip (Nat.le_of_eq hlm.symm)
                      rw [← hz, List.mem_map] at hr'; obtain ⟨⟨m, _⟩, hm, rfl⟩ := hr'; exact ⟨m, hm⟩
                    obtain ⟨m, hm⟩ := this
                    have := List.find?_eq_none.mp hf (m, r') hm; simp at this
                  | some q =>
                    exact List.mem_append_right _ (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbody
                  rcases hbody with rfl | rfl <;> dsimp only
                  · rw [hp_eq]
                    cases hf : (pids'.zip rs').find? (fun p => p.2 == r') with
                    | none =>
                      have : ∃ p, (p, r') ∈ pids'.zip rs' := by
                        have hz : (pids'.zip rs').map Prod.snd = rs' := List.map_snd_zip (Nat.le_of_eq hlp.symm)
                        rw [← hz, List.mem_map] at hr'; obtain ⟨⟨p, _⟩, hp, rfl⟩ := hr'; exact ⟨p, hp⟩
                      obtain ⟨p, hp⟩ := this
                      have := List.find?_eq_none.mp hf (p, r') hp; simp at this
                    | some q =>
                      exact List.mem_append_left _ (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1
                  · rw [hm_eq]
                    cases hf : (mids'.zip rs').find? (fun p => p.2 == r') with
                    | none =>
                      have : ∃ m, (m, r') ∈ mids'.zip rs' := by
                        have hz : (mids'.zip rs').map Prod.snd = rs' := List.map_snd_zip (Nat.le_of_eq hlm.symm)
                        rw [← hz, List.mem_map] at hr'; obtain ⟨⟨m, _⟩, hm, rfl⟩ := hr'; exact ⟨m, hm⟩
                      obtain ⟨m, hm⟩ := this
                      have := List.find?_eq_none.mp hf (m, r') hm; simp at this
                    | some q =>
                      exact List.mem_append_right _ (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1
              rw [List.flatMap_cons, List.map_append]
              dsimp only [mkImpAbs]
              split
              · simp only [List.map_cons, List.map_nil, hmid_eq, List.singleton_append, List.nodup_cons]
                exact ⟨fun hm => hnd_pm'.2.2.1 (hsub_mem _ hm), ih'⟩
              · simp only [List.map_cons, List.map_nil, hpid_eq, hmid_eq, List.cons_append,
                  List.nil_append, List.nodup_cons, List.mem_cons, not_or]
                exact ⟨⟨hnd_pm'.1, fun hm => hnd_pm'.2.1 (hsub_mem _ hm)⟩,
                  fun hm => hnd_pm'.2.2.1 (hsub_mem _ hm), ih'⟩
      have hnd_pm : (pipeIds ++ mainImpIds).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd_p, hnd_m, fun a ha b hb heq =>
          hnd_am.2.2 a (List.mem_append_right _ ha) b hb heq⟩
      simpa [mainPairs, imps, pipePairs, impMainPairs, List.flatMap_nil] using
        hloop pipeIds mainImpIds (gfd.implicitRegions.map Prod.snd)
          (by simp [hlenPipe]) (by simp [hlenImp]) hnd_pm hnd_imps (fun _ _ => rfl) (fun _ _ => rfl)
    · intro a ha b hb heq
      rw [List.mem_map] at ha hb
      obtain ⟨A₁, hA₁, rfl⟩ := ha
      obtain ⟨A₂, hA₂, rfl⟩ := hb
      obtain ⟨⟨aid₁, _⟩, hp₁, rfl⟩ := List.mem_map.mp hA₁
      have haid₁ : aid₁ ∈ absIds := (List.of_mem_zip hp₁).1
      rw [List.mem_flatMap] at hA₂
      obtain ⟨r', hr', hbody⟩ := hA₂
      split at hbody
      · rw [List.mem_singleton] at hbody; subst hbody; dsimp only at heq
        cases hf : ((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r')) with
        | none =>
          have : ∃ m, (m, r') ∈ mainImpIds.zip (gfd.implicitRegions.map Prod.snd) := by
            have hz := List.map_snd_zip (Nat.le_of_eq (by simp [hlenImp] : (gfd.implicitRegions.map Prod.snd).length = mainImpIds.length))
            rw [← hz, List.mem_map] at hr'; obtain ⟨⟨m, _⟩, hm, rfl⟩ := hr'; exact ⟨m, hm⟩
          obtain ⟨m, hm⟩ := this; have := List.find?_eq_none.mp hf (m, r') hm; simp at this
        | some q =>
          simp only [hf, Option.map_some, Option.getD_some] at heq
          have hqm := (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1
          exact hnd_am.2.2 aid₁ (List.mem_append_left _ haid₁) q.1 hqm heq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbody
        rcases hbody with rfl | rfl <;> dsimp only at heq
        · cases hf : ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r')) with
          | none =>
            have : ∃ p, (p, r') ∈ pipeIds.zip (gfd.implicitRegions.map Prod.snd) := by
              have hz := List.map_snd_zip (Nat.le_of_eq (by simp [hlenPipe] : (gfd.implicitRegions.map Prod.snd).length = pipeIds.length))
              rw [← hz, List.mem_map] at hr'; obtain ⟨⟨p, _⟩, hp, rfl⟩ := hr'; exact ⟨p, hp⟩
            obtain ⟨p, hp⟩ := this; have := List.find?_eq_none.mp hf (p, r') hp; simp at this
          | some q =>
            simp only [hf, Option.map_some, Option.getD_some] at heq
            have hqp := (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1
            exact hnd_ap.2.2 aid₁ haid₁ q.1 hqp heq
        · cases hf : ((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r')) with
          | none =>
            have : ∃ m, (m, r') ∈ mainImpIds.zip (gfd.implicitRegions.map Prod.snd) := by
              have hz := List.map_snd_zip (Nat.le_of_eq (by simp [hlenImp] : (gfd.implicitRegions.map Prod.snd).length = mainImpIds.length))
              rw [← hz, List.mem_map] at hr'; obtain ⟨⟨m, _⟩, hm, rfl⟩ := hr'; exact ⟨m, hm⟩
            obtain ⟨m, hm⟩ := this; have := List.find?_eq_none.mp hf (m, r') hm; simp at this
          | some q =>
            simp only [hf, Option.map_some, Option.getD_some] at heq
            have hqm := (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1
            exact hnd_am.2.2 aid₁ (List.mem_append_left _ haid₁) q.1 hqm heq
  have hnd_ids : (A_in.map GRegionAbs.absId).Nodup := by
    rw [hA_in, List.map_append, List.nodup_append]
    refine ⟨hnd_base, ?_, ?_⟩
    · cases (A_out LLBCSharp.staticRegion).1 with
      | nil => exact List.nodup_nil
      | cons _ _ => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    · intro a ha b hb heq
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
      obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ha
      dsimp only [A_base, buildGenAbsList] at hA heq
      rcases List.mem_append.mp hA with hexp | himp
      · obtain ⟨⟨aid, _⟩, hp, rfl⟩ := List.mem_map.mp hexp
        dsimp only at heq; subst heq
        exact hstaticDisj (List.mem_append_left _ (List.mem_append_left _ (List.of_mem_zip hp).1))
      · obtain ⟨r', hr', hbody⟩ := List.mem_flatMap.mp himp
        split at hbody
        · rw [List.mem_singleton] at hbody; subst hbody; dsimp only at heq
          cases hf : ((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r')) with
          | none =>
            have : ∃ m, (m, r') ∈ mainImpIds.zip (gfd.implicitRegions.map Prod.snd) := by
              have hz := List.map_snd_zip (Nat.le_of_eq (by simp [hlenImp] : (gfd.implicitRegions.map Prod.snd).length = mainImpIds.length))
              rw [← hz, List.mem_map] at hr'; obtain ⟨⟨m, _⟩, hm, rfl⟩ := hr'; exact ⟨m, hm⟩
            obtain ⟨m, hm⟩ := this; have := List.find?_eq_none.mp hf (m, r') hm; simp at this
          | some q =>
            simp only [hf, Option.map_some, Option.getD_some] at heq; subst heq
            exact hstaticDisj (List.mem_append_right _ (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbody
          rcases hbody with rfl | rfl <;> dsimp only at heq
          · cases hf : ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r')) with
            | none =>
              have : ∃ p, (p, r') ∈ pipeIds.zip (gfd.implicitRegions.map Prod.snd) := by
                have hz := List.map_snd_zip (Nat.le_of_eq (by simp [hlenPipe] : (gfd.implicitRegions.map Prod.snd).length = pipeIds.length))
                rw [← hz, List.mem_map] at hr'; obtain ⟨⟨p, _⟩, hp, rfl⟩ := hr'; exact ⟨p, hp⟩
              obtain ⟨p, hp⟩ := this; have := List.find?_eq_none.mp hf (p, r') hp; simp at this
            | some q =>
              simp only [hf, Option.map_some, Option.getD_some] at heq; subst heq
              exact hstaticDisj (List.mem_append_left _ (List.mem_append_right _ (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1))
          · cases hf : ((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r')) with
            | none =>
              have : ∃ m, (m, r') ∈ mainImpIds.zip (gfd.implicitRegions.map Prod.snd) := by
                have hz := List.map_snd_zip (Nat.le_of_eq (by simp [hlenImp] : (gfd.implicitRegions.map Prod.snd).length = mainImpIds.length))
                rw [← hz, List.mem_map] at hr'; obtain ⟨⟨m, _⟩, hm, rfl⟩ := hr'; exact ⟨m, hm⟩
              obtain ⟨m, hm⟩ := this; have := List.find?_eq_none.mp hf (m, r') hm; simp at this
            | some q =>
              simp only [hf, Option.map_some, Option.getD_some] at heq; subst heq
              exact hstaticDisj (List.mem_append_right _ (List.of_mem_zip (List.mem_of_find?_eq_some hf)).1)
  intro aid
  dsimp only [GState.UniqueAbsAt]
  rw [hΩ, GState.pushAbsList, gstate_abs_setIdent_ef, gstate_abs_bindBotVars_ef,
    gstate_abs_bindVars_ef]
  dsimp only
  rw [List.nil_append]
  let rec go : ∀ {xs : List GRegionAbs}, (xs.map GRegionAbs.absId).Nodup →
      (xs.filter (fun A => A.absId == aid)).length ≤ 1
    | [], _ => by simp
    | A :: rest, hnd => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      dsimp only [List.filter]
      by_cases he : A.absId = aid
      · simp only [he, beq_self_eq_true, List.length_cons]
        have hzero : (rest.filter (fun B => B.absId == aid)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro B hB hba
          exact hnd.1 ⟨B, hB, (beq_iff_eq.mp hba).trans he.symm⟩
        simp [hzero]
      · simp only [beq_false_of_ne he]
        exact go hnd.2
  exact go hnd_ids

theorem finalSymGen_subst_flat_expand_fanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState}
    (hfin : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)
    (hlenAbs : absIds.length = gfd.regions.length)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hext : InitExternGenList gfd.tyParams (GState.mk [] [] 0 0 0) (gfd.params.map Prod.snd) A_ext P_ext M_ext)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hflatTvar : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      flatTvarShapeOkExpandFanout (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarInEF gfd.tyParams p.2 = true)
    (hretTvars : tvarInEF gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true)
    (hretExp : explicitRegsInEF gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrowsEF gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrowsEF gfd.tyParams θ gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrowsEF gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrowsEF gfd.tyParams gfd.retTy = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = [])
    (hinjLoan : PathFnInjective loanOf) (hinjSym : PathFnInjective symOf)
    (hfreshLoan₀ : ∀ σ p, Ω₀.FreshLoan (loanOf σ p))
    (hfreshSym₀ : ∀ σ p, Ω₀.FreshSym (symOf σ p))
    (hfreshLoan' : ∀ σ p, Ω'.FreshLoan (loanOf σ p))
    (hfreshSym' : ∀ σ p, Ω'.FreshSym (symOf σ p))
    (hfreshLoan₁ : ∀ σ p, Ω₁.FreshLoan (loanOf σ p))
    (hfreshSym₁ : ∀ σ p, Ω₁.FreshSym (symOf σ p)) :
    LLBCSharp.FinalSym (substGFunDecl θ gfd).toSymbolicFunDecl
      (flatExpandFanoutAbsIds gfd θ absIds (finalMainImpIdsEF hfin))
      (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_ext M_ext)
      (substGStateExpandFanout loanOf symOf gfd.tyParams θ Ω₀)
      (substGStateExpandFanout loanOf symOf gfd.tyParams θ Ω')
      (substGStateExpandFanout loanOf symOf gfd.tyParams θ Ω₁) := by
  rcases hfin with ⟨hlenPipe, hlenImp, hnodupAll, hpipe₀, hret₀, hret', hlinksOrder,
    houter_links, hA_sig, hΩ₁, hrel, hstaticDisj, hnoStaticReg, _hnoImpStatic, hretShape⟩
  rename_i pipeIds mainImpIds A_out P_out M_out impLinks v_out A_sig staticId
  have hnoOuter : ∀ r, gfd.outerRegionsOfImplicit r = [] → impLinks r = [] :=
    fun r hr => houter_links r (.inr hr)
  change LLBCSharp.FinalSym _ (flatExpandFanoutAbsIds gfd θ absIds mainImpIds) _ _ _ _
  have hnd_regs := (List.nodup_append.mp hnodupRegs).1
  have himp_uniq : ∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion :=
    imp_uniq_of_nodup_regs_ef hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
  have himp_fn : ∀ tp ∈ gfd.tyParams, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ gfd.regions := by
    intro tp htp r_tp hreg hmem
    have hnb : tp.noBorrows = false := by
      cases hb : tp.noBorrows
      · rfl
      · rw [hnone tp htp hb] at hreg; cases hreg
    have hr_imp : r_tp ∈ gfd.implicitRegions.map Prod.snd :=
      List.mem_map.mpr ⟨(tp, r_tp), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
    exact (List.nodup_append.mp hnodupRegs).2.2 r_tp hmem r_tp hr_imp rfl
  have hsup_ext := initExternGenList_support_ef hnd_id hext (fun τ hτ => by
    obtain ⟨⟨x, _⟩, hx, rfl⟩ := List.mem_map.mp hτ; exact hparamExp (x, _) hx)
  have hsup_ret := projOutputGen_support_ef hnd_id hret₀ hretExp
  have hA_out_static_nil : (A_out LLBCSharp.staticRegion).1 = [] := by
    cases hst : (A_out LLBCSharp.staticRegion).1 with
    | nil => rfl
    | cons _ _ =>
      have hmem := hsup_ret.1 LLBCSharp.staticRegion (.inl (by simp [hst]))
      rw [List.contains_iff_mem.mpr hmem] at hnoStaticReg; cases hnoStaticReg
  have hA_sig_noStatic : A_sig = buildGenAbsList gfd absIds pipeIds mainImpIds
      (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
      (fun r => P_out r ++ P_ext r) (fun r => M_out r ++ M_ext r) (fun _ => []) impLinks := by
    rw [hA_sig, hA_out_static_nil, mkStaticOutGAbs_nil, List.append_nil]
  have hA_sup : ∀ r, (((A_out r).1 ++ (A_ext r).1) ≠ [] ∨ ((A_out r).2 ++ (A_ext r).2) ≠ []) → r ∈ gfd.regions := by
    intro r hr
    rcases hr with hr | hr <;> rcases append_ne_nil_ef hr with h | h
    · exact hsup_ret.1 r (.inl h)
    · exact hsup_ext.1 r (.inl h)
    · exact hsup_ret.1 r (.inr h)
    · exact hsup_ext.1 r (.inr h)
  have hP_sup : ∀ r, (P_out r ++ P_ext r) ≠ [] → r ∈ gfd.implicitRegions.map Prod.snd ∧ gfd.outerRegionsOfImplicit r ≠ [] := by
    intro r hr
    rcases append_ne_nil_ef hr with h | h
    · obtain ⟨tp, htp, hnb, hreg, hcol, _⟩ := hsup_ret.2.1 r h
      refine ⟨List.mem_map.mpr ⟨(tp, r), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩, fun hnil => ?_⟩
      dsimp only [GFunDecl.outerRegionsOfImplicit] at hnil
      exact hcol (List.eq_nil_iff_forall_not_mem.mpr fun ρ hρ =>
        mem_eraseDups_nil_ef hnil (List.mem_append_right _ hρ))
    · obtain ⟨tp, htp, hnb, hreg, ⟨τ, hτ, hcol⟩, _⟩ := hsup_ext.2.1 r h
      obtain ⟨⟨x, τ'⟩, hx, rfl⟩ := List.mem_map.mp hτ
      refine ⟨List.mem_map.mpr ⟨(tp, r), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩, fun hnil => ?_⟩
      dsimp only [GFunDecl.outerRegionsOfImplicit] at hnil
      exact hcol (List.eq_nil_iff_forall_not_mem.mpr fun ρ hρ =>
        mem_eraseDups_nil_ef hnil (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(x, τ'), hx, hρ⟩)))
  have hM_sup : ∀ r, (M_out r ++ M_ext r) ≠ [] → r ∈ gfd.implicitRegions.map Prod.snd := by
    intro r hr
    rcases append_ne_nil_ef hr with h | h
    · obtain ⟨tp, htp, hnb, hreg, _⟩ := hsup_ret.2.2 r h
      exact List.mem_map.mpr ⟨(tp, r), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
    · obtain ⟨tp, htp, hnb, hreg, _⟩ := hsup_ext.2.2 r h
      exact List.mem_map.mpr ⟨(tp, r), List.mem_filterMap.mpr ⟨tp, htp, by simp [hnb, hreg]⟩, rfl⟩
  have hΩ₁_loan : ∀ ℓ,
      (v_out.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ) →
      Ω₁.containsLoan ℓ = true := by
    intro ℓ h
    rw [hΩ₁]
    simp only [GState.containsLoan, GState.pushAbsList, Bool.or_eq_true, List.any_eq_true]
    rcases h with hv | ha
    · exact .inl ⟨(.var gfd.retVar, v_out), mem_setIdent_self_ef _ _ _, hv⟩
    · have hm := gabsMap_containsLoan_merge_ef (A₀ := A_out) (A₁ := A_ext) (P₀ := P_out) (P₁ := P_ext)
        (M₀ := M_out) (M₁ := M_ext) (.inl ha)
      obtain ⟨A, hA, hAl⟩ := gabsMap_containsLoan_in_buildGenAbsList_ef hlenAbs hnd_regs
        hparamExp hretExp _ _ _ (fun _ => []) impLinks hA_sup hP_sup hM_sup hm
      exact .inr ⟨A, by rw [hA_sig_noStatic]; exact List.mem_append_right _ hA, hAl⟩
  have hΩ₁_sym : ∀ σ,
      (v_out.containsSym σ = true ∨ GAbsMap.containsSym A_out P_out M_out σ) →
      Ω₁.containsSym σ = true := by
    intro σ h
    rw [hΩ₁]
    simp only [GState.containsSym, GState.pushAbsList, Bool.or_eq_true, List.any_eq_true]
    rcases h with hv | ha
    · exact .inl ⟨(.var gfd.retVar, v_out), mem_setIdent_self_ef _ _ _, hv⟩
    · have hm := gabsMap_containsSym_merge_ef (A₀ := A_out) (A₁ := A_ext) (P₀ := P_out) (P₁ := P_ext)
        (M₀ := M_out) (M₁ := M_ext) (.inl ha)
      obtain ⟨A, hA, hAs⟩ := gabsMap_containsSym_in_buildGenAbsList_ef hlenAbs hnd_regs
        hparamExp hretExp _ _ _ (fun _ => []) impLinks hA_sup hP_sup hM_sup hm
      exact .inr ⟨A, by rw [hA_sig_noStatic]; exact List.mem_append_right _ hA, hAs⟩
  have hnoLoanOf : ∀ σ p ℓ,
      (v_out.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ) → loanOf σ p ≠ ℓ := by
    intro σ p ℓ h heq
    have hfl := hfreshLoan₁ σ p
    have hc := hΩ₁_loan ℓ h
    rw [← heq, hfl] at hc; cases hc
  have hnoSymOf : ∀ σ₀ p σ,
      (v_out.containsSym σ = true ∨ GAbsMap.containsSym A_out P_out M_out σ) → symOf σ₀ p ≠ σ := by
    intro σ₀ p σ h heq
    have hfs := hfreshSym₁ σ₀ p
    have hc := hΩ₁_sym σ h
    rw [← heq, hfs] at hc; cases hc
  have hret₀_c : LLBCSharp.ProjOutput (substGStateExpandFanout loanOf symOf gfd.tyParams θ Ω₀)
      (substGFunDecl θ gfd).toSymbolicFunDecl.retTy
      (substGValExpandPath loanOf symOf θ v_out)
      (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_out M_out) := by
    rw [toSymbolicFunDecl_substGFunDecl_retTy_ef]
    exact projOutputGen_subst_flat_expand_fanout loanOf symOf gfd.tyParams gfd.regions θ
      hval hnd_id himp_fn himp_uniq hflatTvar hinjLoan hinjSym hret₀
      hretTvars hretExp hretNoMut hretAdt hfreshLoan₀ hfreshSym₀ hnoLoanOf hnoSymOf
  have hret'_c : LLBCSharp.ProjOutput (substGStateExpandFanout loanOf symOf gfd.tyParams θ Ω')
      (substGFunDecl θ gfd).toSymbolicFunDecl.retTy
      (substGValExpandPath loanOf symOf θ v_out)
      (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_out M_out) := by
    rw [toSymbolicFunDecl_substGFunDecl_retTy_ef]
    exact projOutputGen_subst_flat_expand_fanout loanOf symOf gfd.tyParams gfd.regions θ
      hval hnd_id himp_fn himp_uniq hflatTvar hinjLoan hinjSym hret'
      hretTvars hretExp hretNoMut hretAdt hfreshLoan' hfreshSym' hnoLoanOf hnoSymOf
  have hadtA : AdtOnlyProjsInA_ef (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2)) := by
    intro r p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact adtOnlyProjsInA_of_projOutputGen_ef hret₀ r p h1
    · exact adtOnlyProjsInA_of_initExternGenList_ef hext r p h2
  have hA_sig_c := buildGenAbsList_subst_flat_expand_fanout loanOf symOf gfd θ
    hlenAbs hlenImp hnodupAll hnodupRegs hval hnd_id hnone himp_complete himp_uniq
    hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hparamAdt hretAdt
    (P_pipe := fun r => P_out r ++ P_ext r) (M_imp := fun r => M_out r ++ M_ext r)
    hadtA hnoOuter
  dsimp only at hA_sig_c
  rw [← hA_sig_noStatic] at hA_sig_c
  have hΩ_eq := substGStateExpandFanout_finalSymState_ef loanOf symOf gfd θ v_out A_sig _ hA_sig_c
  rw [← hΩ₁] at hΩ_eq
  rw [hΩ_eq]
  have hnest_self := nestedInnerRegions_substGFunDecl_eq_nil_ef gfd θ
    hval hparamTvars hretTvars hparamNoMut hretNoMut hparamAdt hretAdt
  have hout_c := outlives_substGFunDecl_eq_nil_ef gfd θ hval hout htpOut
  have hst_nil_c := lowerFlatAbsMapExpandFanout_staticRegion_nil_ef loanOf symOf hval hnoStaticReg A_out M_out
  exact LLBCSharp.FinalSym.mk (staticId := fanoutAbsId staticId 0) hret₀_c hret'_c (by
    dsimp only
    rw [hst_nil_c, LLBCSharp.mkStaticOutAbs_nil, List.append_nil,
      lowerFlatAbsMapExpandFanout_append loanOf symOf gfd.tyParams gfd.regions θ _ _ _ _
        (projOutputGen_adtOnly_ef hret₀) (initExternGenList_adtOnly_ef hext)])
    hnest_self.1 hout_c
    (fanoutAbsId_not_mem_flatExpandFanoutAbsIds hstaticDisj)
    (toSymbolicFunDecl_regions_not_containsStatic_ef hnd_id hval hnone himp_complete hnoStaticReg)
    (substGTySym_staticShapeOk_multi hval hretShape)

theorem finalSymGenPanic_subst_flat_expand_fanout (loanOf : PathLoanFn) (symOf : PathSymFn)
    (gfd : GFunDecl) (θ : TySubst)
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁_p : GState}
    (hfin : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p)
    (hlenAbs : absIds.length = gfd.regions.length)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hext : InitExternGenList gfd.tyParams (GState.mk [] [] 0 0 0) (gfd.params.map Prod.snd) A_ext P_ext M_ext)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarInEF gfd.tyParams p.2 = true)
    (hretTvars : tvarInEF gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsInEF gfd.regions p.2 = true)
    (hretExp : explicitRegsInEF gfd.regions gfd.retTy = true)
    (hparamNoMut : ∀ p ∈ gfd.params, noMutAroundBorrowsEF gfd.tyParams θ p.2 = true)
    (hretNoMut : noMutAroundBorrowsEF gfd.tyParams θ gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrowsEF gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrowsEF gfd.tyParams gfd.retTy = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true → tp.outlivesRegions = []) :
    LLBCSharp.FinalSymPanic (substGFunDecl θ gfd).toSymbolicFunDecl
      (flatExpandFanoutAbsIds gfd θ absIds (finalPanicMainImpIdsEF hfin))
      (lowerFlatAbsMapExpandFanout loanOf symOf gfd.tyParams gfd.regions θ A_ext M_ext)
      (substGStateExpandFanout loanOf symOf gfd.tyParams θ Ω₀)
      (substGStateExpandFanout loanOf symOf gfd.tyParams θ Ω')
      (substGStateExpandFanout loanOf symOf gfd.tyParams θ Ω₁_p) := by
  rcases hfin with ⟨_hlenPipe, hlenImp, hnodupAll, _hpipe₀, _hlinksOrder,
    houter_links, hA_sig, hΩ₁, _hrel, hnoStaticReg, _hnoImpStatic, hretShape⟩
  rename_i pipeIds mainImpIds impLinks A_sig
  have hnoOuter : ∀ r, gfd.outerRegionsOfImplicit r = [] → impLinks r = [] :=
    fun r hr => houter_links r (.inr hr)
  change LLBCSharp.FinalSymPanic _ (flatExpandFanoutAbsIds gfd θ absIds mainImpIds) _ _ _ _
  have himp_uniq : ∀ tp ∈ gfd.tyParams, ∀ tp' ∈ gfd.tyParams, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion :=
    imp_uniq_of_nodup_regs_ef hnd_id hnone (List.nodup_append.mp hnodupRegs).2.1
  have hadtA : AdtOnlyProjsInA_ef A_ext :=
    adtOnlyProjsInA_of_initExternGenList_ef hext
  have hA_sig_c := buildGenAbsList_subst_flat_expand_fanout loanOf symOf gfd θ
    hlenAbs hlenImp hnodupAll hnodupRegs hval hnd_id hnone himp_complete himp_uniq
    hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hparamAdt hretAdt
    (P_pipe := P_ext) (M_imp := M_ext) hadtA hnoOuter
  dsimp only at hA_sig_c
  rw [← hA_sig] at hA_sig_c
  have hΩ_eq := substGStateExpandFanout_finalSymState_ef loanOf symOf gfd θ (.bot gfd.retTy) A_sig _ hA_sig_c
  rw [← hΩ₁] at hΩ_eq
  have hbot_eq : substGValExpandPath loanOf symOf θ (.bot gfd.retTy) =
      .bot (substGFunDecl θ gfd).toSymbolicFunDecl.retTy := by
    dsimp only [substGValExpandPath]
    rw [toSymbolicFunDecl_substGFunDecl_retTy_ef]
  rw [hΩ_eq, hbot_eq]
  have hnest_self := nestedInnerRegions_substGFunDecl_eq_nil_ef gfd θ
    hval hparamTvars hretTvars hparamNoMut hretNoMut hparamAdt hretAdt
  have hout_c := outlives_substGFunDecl_eq_nil_ef gfd θ hval hout htpOut
  exact LLBCSharp.FinalSymPanic.mk rfl hnest_self.1 hout_c
    (toSymbolicFunDecl_regions_not_containsStatic_ef hnd_id hval hnone himp_complete hnoStaticReg)
    (substGTySym_staticShapeOk_multi hval hretShape)

end LeanDev.LLBCSharp.Generic

