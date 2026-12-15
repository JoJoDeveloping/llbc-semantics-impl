import LeanDev.LLBCSharp.Generic.SubstNestedTvarStateRel
import LeanDev.LinkedProgNested

/-!
# 2-Tier Nested `&mut` in `T` — Statements & Top-Level Theorem (`Generic/SubstNestedTvarTop.lean`)

`UpdatePlaceGen`, `SymEvalStmtGen`, `taintAllNoPureShr` lift, `borrowChecksSemNested_of_genDeriv_nested2_with`,
and **`borrowChecksSafeNested_of_genDeriv_nested2_with`**.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree

/-! ## Section 3: Statement Evaluation & Top-Level Stage 1b Nested Assembly -/

section Nested2StmtEval

/-- Extract the underlying `GHole` from an `UpdatePlaceGen` judgment. -/
def UpdatePlaceGen.hole {Ω Ω' : GState} {p : GPlace} {v v_p : GVal} :
    UpdatePlaceGen Ω p v v_p Ω' → GHole
  | .mk (h := h) .. => h

private theorem substGStateNested2_updateHole?_abs_of_noAbs
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {h : GHole} {w : GVal}
    (hna : h.insideAbs = false) (hupd : Ω.updateHole? h w = some Ω') :
    (substGStateNested2 outerLoanOf tps θ Ω').abs =
      (substGStateNested2 outerLoanOf tps θ Ω).abs := by
  cases h with
  | inVar id h' =>
    simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
    rcases hupd with ⟨v₀, _, v', _, rfl⟩
    simp [substGStateNested2_setIdent]
  | inAbs _ _ _ => simp [GHole.insideAbs] at hna
  | _ => cases hupd

private theorem gState_updateHole?_envTypesPreservedStrong_n2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {h : GHole} {v w : GVal}
    (hvs : ValidAbsShapeNested2 tps Ω)
    (hna : h.insideAbs = false) (hlook : Ω.lookupHole? h = some v)
    (hupd : Ω.updateHole? h w = some Ω') (hty : w.ty.eqUpToRegions v.ty = true) :
    EnvTypesPreservedStrong (substGStateNested2 outerLoanOf tps θ Ω)
      (substGStateNested2 outerLoanOf tps θ Ω') := by
  have huniq : h.UniqueAbsIn Ω := by
    rw [GHole.UniqueAbsIn, GHole.absId?_eq_none_of_insideAbs_false hna]; trivial
  have hlook_c := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
  have hupd_c := substGStateNested2_updateHole? outerLoanOf tps θ hvs huniq hupd
  have hty_c : LLBCSharp.EqUpToRegions (substGValNested2 outerLoanOf θ w).ty
      (substGValNested2 outerLoanOf θ v).ty := by
    have h1 := substGValNested2_ty outerLoanOf θ w
    have h2 := substGValNested2_ty outerLoanOf θ v
    have h3 := eqUpToRegions_substGTySym_of_eqUpToRegions hty θ
    exact LLBCSharp.EqUpToRegions.trans h1 (LLBCSharp.EqUpToRegions.trans h3 h2.symm)
  exact state_update_preserves_envTypesStrong hlook_c hupd_c hty_c

private theorem lookupHole?_containsLoan_any {Ω : GState} {h : GHole} {v : GVal} {ℓ : LLBC.Loan}
    (hlook : Ω.lookupHole? h = some v) (hvl : GVal.containsLoan ℓ v = true) :
    Ω.containsLoan ℓ = true := by
  cases h with
  | inVar id vh => exact lookupHole?_containsLoan rfl hlook hvl
  | inAbs aid idx vh =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    rcases hlook with ⟨A, hA, v₀, hv₀, hvh⟩
    have hAmem := List.mem_of_find?_eq_some hA
    have hv₀mem := List.mem_of_getElem? hv₀
    have hv₀l := gHole_lookupVal?_containsLoan hvh hvl
    simp only [GState.containsLoan, GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨A, hAmem, Or.inl ⟨v₀, hv₀mem, hv₀l⟩⟩
  | _ => cases hlook

private theorem copyValGen_containsLoan_imp :
    ∀ {tps : List TyParamDecl} {Ω : GState} {v v' : GVal},
      CopyValGen tps Ω v v' → ∀ ℓ, GVal.containsLoan ℓ v' = true → GVal.containsLoan ℓ v = true
  | _, _, _, _, .scalar _, _, h => h
  | _, _, _, _, .unit, _, h => h
  | _, _, _, _, .sharedBorrow _ _, _, h => h
  | _, _, _, _, .sharedLoan hc, ℓ, h => by
    simp only [GVal.containsLoan, Bool.or_eq_true]
    exact Or.inr (copyValGen_containsLoan_imp hc ℓ h)
  | _, _, _, _, .sumLeft hc, ℓ, h => copyValGen_containsLoan_imp hc ℓ h
  | _, _, _, _, .sumRight hc, ℓ, h => copyValGen_containsLoan_imp hc ℓ h
  | _, _, _, _, .pair hc₀ hc₁ _, ℓ, h => by
    simp only [GVal.containsLoan, Bool.or_eq_true] at h ⊢
    rcases h with h₀ | h₁
    · exact Or.inl (copyValGen_containsLoan_imp hc₀ ℓ h₀)
    · exact Or.inr (copyValGen_containsLoan_imp hc₁ ℓ h₁)
  | _, _, _, _, .sym _ _, _, h => by cases h

private theorem evalOpGen_preserves_invariants_n2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω'),
      he.noAbsHole = true →
      ValidAbsShapeNested2 tps Ω →
      ExplicitLoansDisjoint outerLoanOf Ω →
      ImplicitProjSymsNodup Ω →
      ValidAbsShapeNested2 tps Ω' ∧
      ExplicitLoansDisjoint outerLoanOf Ω' ∧
      ImplicitProjSymsNodup Ω' ∧
      (substGStateNested2 outerLoanOf tps θ Ω').abs =
        (substGStateNested2 outerLoanOf tps θ Ω).abs ∧
      (∀ σ ℓ, GVal.containsLoan ℓ v = true → outerLoanOf σ ≠ ℓ)
  | _, _, _, _, .move (h := h) (p := p) (v := v) _ _ hlook _ hupd _, hna, hvs, hdisj, hnodup => by
    have hna' : h.insideAbs = false := by simpa [EvalOpGen.noAbsHole] using hna
    have hbot : ∀ σ ℓ, GVal.containsLoan ℓ (.bot p.ty) = true → outerLoanOf σ ≠ ℓ := by
      intro σ ℓ hb; cases hb
    refine ⟨validAbsShapeNested2_updateHole?_noAbs hvs hna' hupd,
      explicitLoansDisjoint_updateHole?_noLoan hdisj hna' hupd hbot,
      implicitProjSymsNodup_updateHole?_noAbs hnodup hna' hupd,
      substGStateNested2_updateHole?_abs_of_noAbs outerLoanOf tps θ hna' hupd, ?_⟩
    intro σ ℓ hv
    exact hdisj σ ℓ (lookupHole?_containsLoan hna' hlook hv)
  | _, _, _, _, .copy hr hc, _, hvs, hdisj, hnodup => by
    rcases hr with ⟨_, _, hlook, _⟩
    refine ⟨hvs, hdisj, hnodup, rfl, fun σ ℓ h => ?_⟩
    exact hdisj σ ℓ (lookupHole?_containsLoan_any hlook (copyValGen_containsLoan_imp hc ℓ h))
  | _, _, _, _, .const _, _, hvs, hdisj, hnodup =>
    ⟨hvs, hdisj, hnodup, rfl, fun _ _ h => by cases h⟩
  | _, _, _, _, .unit, _, hvs, hdisj, hnodup =>
    ⟨hvs, hdisj, hnodup, rfl, fun _ _ h => by cases h⟩
  | _, _, _, _, .sumLeft he, hna, hvs, hdisj, hnodup => by
    dsimp only [EvalOpGen.noAbsHole] at hna
    obtain ⟨hvs', hdisj', hnodup', habs', hl⟩ :=
      evalOpGen_preserves_invariants_n2 outerLoanOf tps θ he hna hvs hdisj hnodup
    exact ⟨hvs', hdisj', hnodup', habs', fun σ ℓ hv => hl σ ℓ (by simpa [GVal.containsLoan] using hv)⟩
  | _, _, _, _, .sumRight he, hna, hvs, hdisj, hnodup => by
    dsimp only [EvalOpGen.noAbsHole] at hna
    obtain ⟨hvs', hdisj', hnodup', habs', hl⟩ :=
      evalOpGen_preserves_invariants_n2 outerLoanOf tps θ he hna hvs hdisj hnodup
    exact ⟨hvs', hdisj', hnodup', habs', fun σ ℓ hv => hl σ ℓ (by simpa [GVal.containsLoan] using hv)⟩
  | _, _, _, _, .pair h₀ h₁ _, hna, hvs, hdisj, hnodup => by
    simp only [EvalOpGen.noAbsHole, Bool.and_eq_true] at hna
    obtain ⟨hvs₁, hdisj₁, hnodup₁, habs₁, hl₀⟩ :=
      evalOpGen_preserves_invariants_n2 outerLoanOf tps θ h₀ hna.1 hvs hdisj hnodup
    obtain ⟨hvs₂, hdisj₂, hnodup₂, habs₂, hl₁⟩ :=
      evalOpGen_preserves_invariants_n2 outerLoanOf tps θ h₁ hna.2 hvs₁ hdisj₁ hnodup₁
    refine ⟨hvs₂, hdisj₂, hnodup₂, habs₂.trans habs₁, ?_⟩
    intro σ ℓ hv
    simp only [GVal.containsLoan, Bool.or_eq_true] at hv
    rcases hv with h | h
    · exact hl₀ σ ℓ h
    · exact hl₁ σ ℓ h

private theorem evalOpGen_validAbsShape_n2 {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω'),
      ValidAbsShapeNested2 tps Ω → he.noAbsHole = true → ValidAbsShapeNested2 tps Ω'
  | _, _, _, _, .move _ _ _ _ hupd _, hvs, hna =>
    validAbsShapeNested2_updateHole?_noAbs hvs (by simpa [EvalOpGen.noAbsHole] using hna) hupd
  | _, _, _, _, .copy _ _, hvs, _ | _, _, _, _, .const _, hvs, _ | _, _, _, _, .unit, hvs, _ => hvs
  | _, _, _, _, .sumLeft he, hvs, hna => by
    dsimp only [EvalOpGen.noAbsHole] at hna
    exact evalOpGen_validAbsShape_n2 he hvs hna
  | _, _, _, _, .sumRight he, hvs, hna => by
    dsimp only [EvalOpGen.noAbsHole] at hna
    exact evalOpGen_validAbsShape_n2 he hvs hna
  | _, _, _, _, .pair h₀ h₁ _, hvs, hna => by
    simp only [EvalOpGen.noAbsHole, Bool.and_eq_true] at hna
    exact evalOpGen_validAbsShape_n2 h₁ (evalOpGen_validAbsShape_n2 h₀ hvs hna.1) hna.2

private theorem evalOpGen_envTypesPreservedStrong_n2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal} (he : EvalOpGen tps Ω op v Ω'),
      ValidAbsShapeNested2 tps Ω →
      he.noAbsHole = true → he.MoveTyEq →
      EnvTypesPreservedStrong (substGStateNested2 outerLoanOf tps θ Ω)
        (substGStateNested2 outerLoanOf tps θ Ω')
  | Ω, _, .move p, v, .move (h := h) _ _ hlook _ hupd _, hvs, hna, hmt => by
    have hna' : h.insideAbs = false := by simpa [EvalOpGen.noAbsHole] using hna
    have huniq : h.UniqueAbsIn Ω := by
      rw [GHole.UniqueAbsIn, GHole.absId?_eq_none_of_insideAbs_false hna']; trivial
    have hlook_c := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    have hupd_c := substGStateNested2_updateHole? outerLoanOf tps θ hvs huniq hupd
    have hty_c : LLBCSharp.EqUpToRegions (substGValNested2 outerLoanOf θ (.bot p.ty)).ty
        (substGValNested2 outerLoanOf θ v).ty := by
      have h1 := substGValNested2_ty outerLoanOf θ (.bot p.ty)
      have h2 := substGValNested2_ty outerLoanOf θ v
      have h3 := eqUpToRegions_substGTySym_of_eqUpToRegions hmt θ
      exact LLBCSharp.EqUpToRegions.trans h1 (LLBCSharp.EqUpToRegions.trans h3.symm h2.symm)
    exact state_update_preserves_envTypesStrong hlook_c hupd_c hty_c
  | _, _, _, _, .copy _ _, _, _, _ => EnvTypesPreservedStrong.refl _
  | _, _, _, _, .const _, _, _, _ => EnvTypesPreservedStrong.refl _
  | _, _, _, _, .unit, _, _, _ => EnvTypesPreservedStrong.refl _
  | _, _, _, _, .sumLeft he, hvs, hna, hmt => by
    dsimp only [EvalOpGen.noAbsHole] at hna
    exact evalOpGen_envTypesPreservedStrong_n2 outerLoanOf tps θ he hvs hna hmt
  | _, _, _, _, .sumRight he, hvs, hna, hmt => by
    dsimp only [EvalOpGen.noAbsHole] at hna
    exact evalOpGen_envTypesPreservedStrong_n2 outerLoanOf tps θ he hvs hna hmt
  | _, _, _, _, .pair h₀ h₁ _, hvs, hna, hmt => by
    simp only [EvalOpGen.noAbsHole, Bool.and_eq_true] at hna
    exact EnvTypesPreservedStrong.trans
      (evalOpGen_envTypesPreservedStrong_n2 outerLoanOf tps θ h₀ hvs hna.1 hmt.1)
      (evalOpGen_envTypesPreservedStrong_n2 outerLoanOf tps θ h₁
        (evalOpGen_validAbsShape_n2 h₀ hvs hna.1) hna.2 hmt.2)

private theorem evalRvalGen_preserves_invariants_n2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal} (hr : EvalRvalGen tps Ω rv v Ω'),
      hr.validNested2 outerLoanOf θ →
      ValidAbsShapeNested2 tps Ω →
      ExplicitLoansDisjoint outerLoanOf Ω →
      ImplicitProjSymsNodup Ω →
      ValidAbsShapeNested2 tps Ω' ∧
      ExplicitLoansDisjoint outerLoanOf Ω' ∧
      ImplicitProjSymsNodup Ω' ∧
      (substGStateNested2 outerLoanOf tps θ Ω').abs =
        (substGStateNested2 outerLoanOf tps θ Ω).abs ∧
      (∀ σ ℓ, GVal.containsLoan ℓ v = true → outerLoanOf σ ≠ ℓ)
  | _, _, _, _, .op he, hv, hvs, hdisj, hnodup =>
    evalOpGen_preserves_invariants_n2 outerLoanOf tps θ he hv hvs hdisj hnodup
  | _, _, _, _, .mutBorrow (ℓ := ℓ) (τ := τ) _ _ hlook _ _ hupd _ _, hv, hvs, hdisj, hnodup => by
    rcases hv with ⟨hna, hdisj_ℓ⟩
    have hw : ∀ σ ℓ', GVal.containsLoan ℓ' (.loanMut ℓ τ) = true → outerLoanOf σ ≠ ℓ' := by
      intro σ ℓ' hb
      simp only [GVal.containsLoan, beq_iff_eq] at hb
      subst hb; exact hdisj_ℓ σ
    refine ⟨validAbsShapeNested2_updateHole?_noAbs hvs hna hupd,
      explicitLoansDisjoint_updateHole?_noLoan hdisj hna hupd hw,
      implicitProjSymsNodup_updateHole?_noAbs hnodup hna hupd,
      substGStateNested2_updateHole?_abs_of_noAbs outerLoanOf tps θ hna hupd, ?_⟩
    intro σ ℓ' hbv
    simp only [GVal.containsLoan, Bool.or_eq_true, beq_iff_eq] at hbv
    rcases hbv with rfl | hbv'
    · exact hdisj_ℓ σ
    · exact hdisj σ ℓ' (lookupHole?_containsLoan hna hlook hbv')
  | _, _, _, _, .sharedBorrow (ℓ := ℓ) (v := v) (v' := v') _ _ hlook _ hloan hupd _, hv, hvs, hdisj, hnodup => by
    rcases hv with ⟨hna, hdisj_ℓ, _⟩
    have hw : ∀ σ ℓ', GVal.containsLoan ℓ' v' = true → outerLoanOf σ ≠ ℓ' := by
      cases hloan with
      | reuse heq =>
        subst heq
        intro σ ℓ' hb
        exact hdisj σ ℓ' (lookupHole?_containsLoan hna hlook hb)
      | fresh _ _ =>
        intro σ ℓ' hb
        simp only [GVal.containsLoan, Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with rfl | hlv
        · exact hdisj_ℓ σ
        · exact hdisj σ ℓ' (lookupHole?_containsLoan hna hlook hlv)
    refine ⟨validAbsShapeNested2_updateHole?_noAbs hvs hna hupd,
      explicitLoansDisjoint_updateHole?_noLoan hdisj hna hupd hw,
      implicitProjSymsNodup_updateHole?_noAbs hnodup hna hupd,
      substGStateNested2_updateHole?_abs_of_noAbs outerLoanOf tps θ hna hupd, ?_⟩
    intro σ ℓ' hbv
    simp only [GVal.containsLoan, beq_iff_eq] at hbv
    subst hbv; exact hdisj_ℓ σ
  | _, _, _, _, .reservedBorrow (ℓ := ℓ) (v := v) (v' := v') _ _ hlook _ hloan hupd, hv, hvs, hdisj, hnodup => by
    rcases hv with ⟨hna, hdisj_ℓ, _⟩
    have hw : ∀ σ ℓ', GVal.containsLoan ℓ' v' = true → outerLoanOf σ ≠ ℓ' := by
      cases hloan with
      | reuse heq =>
        subst heq
        intro σ ℓ' hb
        exact hdisj σ ℓ' (lookupHole?_containsLoan hna hlook hb)
      | fresh _ _ =>
        intro σ ℓ' hb
        simp only [GVal.containsLoan, Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with rfl | hlv
        · exact hdisj_ℓ σ
        · exact hdisj σ ℓ' (lookupHole?_containsLoan hna hlook hlv)
    refine ⟨validAbsShapeNested2_updateHole?_noAbs hvs hna hupd,
      explicitLoansDisjoint_updateHole?_noLoan hdisj hna hupd hw,
      implicitProjSymsNodup_updateHole?_noAbs hnodup hna hupd,
      substGStateNested2_updateHole?_abs_of_noAbs outerLoanOf tps θ hna hupd, ?_⟩
    intro σ ℓ' hbv
    simp only [GVal.containsLoan, beq_iff_eq] at hbv
    subst hbv; exact hdisj_ℓ σ
  | _, _, _, _, .unOpNeg he, hv, hvs, hdisj, hnodup
  | _, _, _, _, .unOpNot he, hv, hvs, hdisj, hnodup => by
    obtain ⟨hvs', hdisj', hnodup', habs', _⟩ :=
      evalOpGen_preserves_invariants_n2 outerLoanOf tps θ he hv hvs hdisj hnodup
    exact ⟨hvs', hdisj', hnodup', habs', fun _ _ h => by cases h⟩
  | _, _, _, _, .binOpAdd h₀ h₁, hv, hvs, hdisj, hnodup
  | _, _, _, _, .binOpSub h₀ h₁, hv, hvs, hdisj, hnodup
  | _, _, _, _, .binOpMul h₀ h₁, hv, hvs, hdisj, hnodup
  | _, _, _, _, .binOpLe h₀ h₁, hv, hvs, hdisj, hnodup
  | _, _, _, _, .binOpEq h₀ h₁, hv, hvs, hdisj, hnodup => by
    obtain ⟨hvs₁, hdisj₁, hnodup₁, habs₁, _⟩ :=
      evalOpGen_preserves_invariants_n2 outerLoanOf tps θ h₀ hv.1 hvs hdisj hnodup
    obtain ⟨hvs₂, hdisj₂, hnodup₂, habs₂, _⟩ :=
      evalOpGen_preserves_invariants_n2 outerLoanOf tps θ h₁ hv.2 hvs₁ hdisj₁ hnodup₁
    exact ⟨hvs₂, hdisj₂, hnodup₂, habs₂.trans habs₁, fun _ _ h => by cases h⟩

private theorem evalRvalGen_envTypesPreservedStrong_n2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal} (hr : EvalRvalGen tps Ω rv v Ω'),
      ValidAbsShapeNested2 tps Ω →
      hr.validNested2 outerLoanOf θ → hr.MoveTyEq →
      EnvTypesPreservedStrong (substGStateNested2 outerLoanOf tps θ Ω)
        (substGStateNested2 outerLoanOf tps θ Ω')
  | _, _, _, _, .op he, hvs, hv, hmt =>
    evalOpGen_envTypesPreservedStrong_n2 outerLoanOf tps θ he hvs hv hmt
  | Ω, _, _, _, .mutBorrow (h := h) (v := v) (ℓ := ℓ) (τ := τ) _ _ hlook _ _ hupd _ htyEq, hvs, hv, _ => by
    have huniq : h.UniqueAbsIn Ω := by
      rw [GHole.UniqueAbsIn, GHole.absId?_eq_none_of_insideAbs_false hv.1]; trivial
    have hlook_c := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    have hupd_c := substGStateNested2_updateHole? outerLoanOf tps θ hvs huniq hupd
    have hty_c : LLBCSharp.EqUpToRegions (substGValNested2 outerLoanOf θ (.loanMut ℓ τ)).ty
        (substGValNested2 outerLoanOf θ v).ty := by
      have h1 := substGValNested2_ty outerLoanOf θ (.loanMut ℓ τ)
      have h2 := substGValNested2_ty outerLoanOf θ v
      have h3 := eqUpToRegions_substGTySym_of_eqUpToRegions htyEq θ
      exact LLBCSharp.EqUpToRegions.trans h1 (LLBCSharp.EqUpToRegions.trans h3.symm h2.symm)
    exact state_update_preserves_envTypesStrong hlook_c hupd_c hty_c
  | Ω, _, _, _, .sharedBorrow (h := h) (v := v) _ _ hlook _ hloan hupd _, hvs, hv, _ => by
    have huniq : h.UniqueAbsIn Ω := by
      rw [GHole.UniqueAbsIn, GHole.absId?_eq_none_of_insideAbs_false hv.1]; trivial
    have hlook_c := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    have hupd_c := substGStateNested2_updateHole? outerLoanOf tps θ hvs huniq hupd
    cases hloan with
    | reuse heq =>
      subst heq
      exact state_update_preserves_envTypesStrong hlook_c hupd_c (LLBCSharp.EqUpToRegions.refl _)
    | fresh _ _ =>
      exact state_update_preserves_envTypesStrong hlook_c hupd_c (LLBCSharp.EqUpToRegions.refl _)
  | Ω, _, _, _, .reservedBorrow (h := h) (v := v) _ _ hlook _ hloan hupd, hvs, hv, _ => by
    have huniq : h.UniqueAbsIn Ω := by
      rw [GHole.UniqueAbsIn, GHole.absId?_eq_none_of_insideAbs_false hv.1]; trivial
    have hlook_c := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    have hupd_c := substGStateNested2_updateHole? outerLoanOf tps θ hvs huniq hupd
    cases hloan with
    | reuse heq =>
      subst heq
      exact state_update_preserves_envTypesStrong hlook_c hupd_c (LLBCSharp.EqUpToRegions.refl _)
    | fresh _ _ =>
      exact state_update_preserves_envTypesStrong hlook_c hupd_c (LLBCSharp.EqUpToRegions.refl _)
  | _, _, _, _, .unOpNeg he, hvs, hv, hmt | _, _, _, _, .unOpNot he, hvs, hv, hmt =>
    evalOpGen_envTypesPreservedStrong_n2 outerLoanOf tps θ he hvs hv hmt
  | _, _, _, _, .binOpAdd h₀ h₁, hvs, hv, hmt | _, _, _, _, .binOpSub h₀ h₁, hvs, hv, hmt
  | _, _, _, _, .binOpMul h₀ h₁, hvs, hv, hmt | _, _, _, _, .binOpLe h₀ h₁, hvs, hv, hmt
  | _, _, _, _, .binOpEq h₀ h₁, hvs, hv, hmt =>
    EnvTypesPreservedStrong.trans
      (evalOpGen_envTypesPreservedStrong_n2 outerLoanOf tps θ h₀ hvs hv.1 hmt.1)
      (evalOpGen_envTypesPreservedStrong_n2 outerLoanOf tps θ h₁
        (evalOpGen_validAbsShape_n2 h₀ hvs hv.1) hv.2 hmt.2)

private theorem updatePlaceGen_substNested2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω' Ω'' : GState} {p : GPlace} {w v_p : GVal}
    (hvs : ValidAbsShapeNested2 tps Ω')
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω')
    (hnodup : ImplicitProjSymsNodup Ω')
    (hupd : UpdatePlaceGen Ω' p w v_p Ω'')
    (hna : hupd.hole.insideAbs = false)
    (hw_disj : ∀ σ ℓ, GVal.containsLoan ℓ w = true → outerLoanOf σ ≠ ℓ) :
    ∃ (hc : LLBCSharp.Hole),
      LLBCSharp.ResolvePlace (substGStateNested2 outerLoanOf tps θ Ω') .mut
        (substGPlaceSym θ p) hc ∧
      (substGStateNested2 outerLoanOf tps θ Ω').lookup hc =
        some (substGValNested2 outerLoanOf θ v_p) ∧
      (substGValNested2 outerLoanOf θ v_p).canOverwriteInAssign = true ∧
      (substGStateNested2 outerLoanOf tps θ Ω').update hc
        (substGValNested2 outerLoanOf θ w) =
        some (substGStateNested2 outerLoanOf tps θ Ω'') ∧
      (substGValNested2 outerLoanOf θ v_p).sizeof = (substGPlaceSym θ p).ty.sizeof ∧
      (substGValNested2 outerLoanOf θ w).sizeof = (substGPlaceSym θ p).ty.sizeof ∧
      LLBCSharp.EqUpToRegions (substGValNested2 outerLoanOf θ v_p).ty
        (substGPlaceSym θ p).ty ∧
      LLBCSharp.EqUpToRegions (substGValNested2 outerLoanOf θ w).ty
        (substGPlaceSym θ p).ty ∧
      ValidAbsShapeNested2 tps Ω'' ∧
      ExplicitLoansDisjoint outerLoanOf Ω'' ∧
      ImplicitProjSymsNodup Ω'' ∧
      (substGStateNested2 outerLoanOf tps θ Ω'').abs =
        (substGStateNested2 outerLoanOf tps θ Ω').abs ∧
      (∀ σ ℓ, GVal.containsLoan ℓ v_p = true → outerLoanOf σ ≠ ℓ) := by
  cases hupd with
  | mk hnoTvar hres hlook hover hupd_st hsize_p hsize_w hty_p hty_w =>
    rename_i h
    dsimp only [UpdatePlaceGen.hole] at hna
    have huniq : h.UniqueAbsIn Ω' := by
      rw [GHole.UniqueAbsIn, GHole.absId?_eq_none_of_insideAbs_false hna]; trivial
    have hres_c := resolvePlaceGen_substNested2 outerLoanOf tps θ hvs hres
    have hlook_c := substGStateNested2_lookupHole? outerLoanOf tps θ hvs hlook
    have hover_c := substGValNested2_canOverwriteInAssign outerLoanOf θ hover
    have hupd_c := substGStateNested2_updateHole? outerLoanOf tps θ hvs huniq hupd_st
    have hty_place := substGPlaceSym_ty θ hnoTvar
    have hsize_pc : (substGValNested2 outerLoanOf θ v_p).sizeof = (substGPlaceSym θ p).ty.sizeof := by
      rw [hty_place]; exact substGValNested2_sizeof_of_sizeEq outerLoanOf θ hsize_p
    have hsize_wc : (substGValNested2 outerLoanOf θ w).sizeof = (substGPlaceSym θ p).ty.sizeof := by
      rw [hty_place]; exact substGValNested2_sizeof_of_sizeEq outerLoanOf θ hsize_w
    have hty_pc : LLBCSharp.EqUpToRegions (substGValNested2 outerLoanOf θ v_p).ty
        (substGPlaceSym θ p).ty := by
      rw [hty_place]
      exact LLBCSharp.EqUpToRegions.trans (substGValNested2_ty outerLoanOf θ v_p)
        (eqUpToRegions_substGTySym_of_eqUpToRegions hty_p θ)
    have hty_wc : LLBCSharp.EqUpToRegions (substGValNested2 outerLoanOf θ w).ty
        (substGPlaceSym θ p).ty := by
      rw [hty_place]
      exact LLBCSharp.EqUpToRegions.trans (substGValNested2_ty outerLoanOf θ w)
        (eqUpToRegions_substGTySym_of_eqUpToRegions hty_w θ)
    exact ⟨substGHoleNested2 h, hres_c, hlook_c, hover_c, hupd_c, hsize_pc, hsize_wc,
      hty_pc, hty_wc,
      validAbsShapeNested2_updateHole?_noAbs hvs hna hupd_st,
      explicitLoansDisjoint_updateHole?_noLoan hdisj hna hupd_st hw_disj,
      implicitProjSymsNodup_updateHole?_noAbs hnodup hna hupd_st,
      substGStateNested2_updateHole?_abs_of_noAbs outerLoanOf tps θ hna hupd_st,
      fun σ ℓ hbv => hdisj σ ℓ (lookupHole?_containsLoan hna hlook hbv)⟩

mutual
/-- Side condition restricting `SymEvalStmtGen` to straight-line derivations valid under
    2-tier nested `tvar` lowering. -/
def SymEvalStmtGen.validNested2 {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst) :
    {Ω : GState} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg hreorg he =>
    hreorg.isReflTrans = true ∧ he.validNested2 outerLoanOf reorgHint relHint θ
  | _, _, _, .skip _ => True
  | _, _, _, .seq he₀ hc =>
    he₀.validNested2 outerLoanOf reorgHint relHint θ ∧
    hc.validNested2 outerLoanOf reorgHint relHint θ
  | _, _, _, .ifTrue hcond he =>
    hcond.noAbsHole = true ∧ hcond.MoveTyEq ∧
    he.validNested2 outerLoanOf reorgHint relHint θ
  | _, _, _, .ifFalse hcond he =>
    hcond.noAbsHole = true ∧ hcond.MoveTyEq ∧
    he.validNested2 outerLoanOf reorgHint relHint θ
  | _, _, _, .ifSymbolic .. => False
  | _, _, _, .matchSumLeft _ _ he => he.validNested2 outerLoanOf reorgHint relHint θ
  | _, _, _, .matchSumRight _ _ he => he.validNested2 outerLoanOf reorgHint relHint θ
  | _, _, _, .output _ _ => True
  | _, _, _, .assign hrv hupd _ =>
    hrv.validNested2 outerLoanOf θ ∧ hrv.MoveTyEq ∧ hupd.hole.insideAbs = false
  | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .abort _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .callSymbolic .. | _, _, _, .callSymbolicWithPanic .. => False
  | _, _, _, .postReorg (S₀ := S₀) he hreorg hback =>
    he.validNested2 outerLoanOf reorgHint relHint θ ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      (pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))).2.2.isReflTrans = true) ∧
    (∀ q (hq : q ∈ _),
      (pickReorgBack reorgHint (hback q hq)).2.2.2.isReflTrans = true)
  | _, _, _, .join (S₀ := S₀) he hjoin hback =>
    he.validNested2 outerLoanOf reorgHint relHint θ ∧
    (∀ (i : Nat) (hi : i < S₀.length),
      (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2.validNested2 tps θ) ∧
    (∀ q (hq : q ∈ _),
      (pickRelBack relHint (hback q hq)).2.2.2.validNested2 tps θ)
  | _, _, _, .postSplitPendingAndClear .. => False

/-- Continuation counterpart of `SymEvalStmtGen.validNested2`. -/
def SymEvalContGen.validNested2 {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst) :
    {S₀ : List (LLBCSharp.Outcome × GState)} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit he₁ hr =>
    he₁.validNested2 outerLoanOf reorgHint relHint θ ∧
    hr.validNested2 outerLoanOf reorgHint relHint θ
  | _, _, _, .consOther _ hr => hr.validNested2 outerLoanOf reorgHint relHint θ
end

mutual
/-- Synthesize the concrete ITree continuation for a `SymEvalStmtGen` derivation under
    2-tier nested `tvar` lowering. -/
noncomputable def synthSymEvalStmtGenITreeNested2 {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    {Ω : GState} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalStmtGen tps gprog gexterns Ω s S → List (LLBCSharp.ContITree E R) →
      LLBCSharp.ContITree E R
  | _, _, _, .reorg hreorg heval, ks =>
    lowerReorgGenContNested2 hreorg
      (synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ heval ks)
  | _, _, _, .skip _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .seq heval₀ hcont, ks =>
    let K₀ := synthSymEvalContGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ hcont ks
    synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ heval₀ K₀
  | _, _, _, .ifTrue _ heval, ks =>
    synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifFalse _ heval, ks =>
    synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifSymbolic .., _ => fun _ => ITree.ub
  | _, _, _, .matchSumLeft _ _ heval, ks =>
    synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .matchSumRight _ _ heval, ks =>
    synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .output _ _, ks => ks.headD (fun _ => ITree.ub)
  | Ω, _, _, .assign (p := p) (rv := rv) (v := v) (v_p := v_p) (u := u) _ _ _, ks =>
    LLBCSharp.applyAssignITree (substGStateNested2 outerLoanOf tps θ Ω)
      (substGPlaceSym θ p) (substGRvalSym θ rv)
      (substGValNested2 outerLoanOf θ v) (substGValNested2 outerLoanOf θ v_p) u
      (ks.headD (fun _ => ITree.ub))
  | _, _, _, .ret _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .panic _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .abort _, _ => fun _ => ITree.abort
  | _, _, _, .brk _ _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .cont _ _, ks => ks.headD (fun _ => ITree.ub)
  | _, _, _, .callSymbolic .., _ | _, _, _, .callSymbolicWithPanic .., _ => fun _ => ITree.ub
  | _, _, _, .postReorg (S₀ := S₀) heval hreorg _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContNested2 w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .join (S₀ := S₀) heval hjoin _, ks =>
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeNested2 outerLoanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ heval K₀
  | _, _, _, .postSplitPendingAndClear .., _ => fun _ => ITree.ub

/-- Synthesize concrete ITree continuations for a `SymEvalContGen` derivation under
    2-tier nested `tvar` lowering. -/
noncomputable def synthSymEvalContGenITreeNested2 {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    {S₀ : List (LLBCSharp.Outcome × GState)} → {s : GStmt} → {S : List (LLBCSharp.Outcome × GState)} →
      SymEvalContGen tps gprog gexterns S₀ s S → List (LLBCSharp.ContITree E R) →
      List (LLBCSharp.ContITree E R)
  | _, _, _, .nil _, _ => []
  | _, _, _, .consUnit (S₁ := S₁) heval₁ hrest, ks =>
    let k_unit := synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ
      heval₁ (ks.take S₁.length)
    let K₀_rest := synthSymEvalContGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ
      hrest (ks.drop S₁.length)
    k_unit :: K₀_rest
  | _, _, _, .consOther _ hrest, ks =>
    ks.headD (fun _ => ITree.ub) ::
      synthSymEvalContGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ
        hrest (ks.drop 1)
end

private theorem list_eq_singleton_headD_n2 {α : Type} (l : List α) (d : α) (h : l.length = 1) :
    [l.headD d] = l := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => rfl
    | cons _ _ => simp at h

private theorem reorgGen_preserves_invariants_n2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState} (h : ReorgGen tps Ω₀ Ω₁), h.isReflTrans = true →
      ValidAbsShapeNested2 tps Ω₀ → ExplicitLoansDisjoint outerLoanOf Ω₀ →
      ImplicitProjSymsNodup Ω₀ →
      ValidAbsShapeNested2 tps Ω₁ ∧ ExplicitLoansDisjoint outerLoanOf Ω₁ ∧
      ImplicitProjSymsNodup Ω₁ ∧
      (substGStateNested2 outerLoanOf tps θ Ω₁).abs.map LLBCSharp.RegionAbs.absId =
        (substGStateNested2 outerLoanOf tps θ Ω₀).abs.map LLBCSharp.RegionAbs.absId
  | _, _, h => by
    induction h with
    | refl => intro _ hvs hdisj hnodup; exact ⟨hvs, hdisj, hnodup, rfl⟩
    | trans _ _ ih₀ ih₁ =>
      intro hrt hvs hdisj hnodup
      simp only [ReorgGen.isReflTrans, Bool.and_eq_true] at hrt
      obtain ⟨hvs₁, hdisj₁, hnodup₁, heq₁⟩ := ih₀ hrt.1 hvs hdisj hnodup
      obtain ⟨hvs₂, hdisj₂, hnodup₂, heq₂⟩ := ih₁ hrt.2 hvs₁ hdisj₁ hnodup₁
      exact ⟨hvs₂, hdisj₂, hnodup₂, heq₂.trans heq₁⟩
    | _ => intro hrt; simp [ReorgGen.isReflTrans] at hrt

mutual
theorem symEvalStmtGen_preserves_invariants_n2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S),
      d.validNested2 outerLoanOf reorgHint relHint θ →
      ValidAbsShapeNested2 tps Ω →
      ExplicitLoansDisjoint outerLoanOf Ω →
      ImplicitProjSymsNodup Ω →
      ∀ p ∈ S,
        ValidAbsShapeNested2 tps p.2 ∧
        ExplicitLoansDisjoint outerLoanOf p.2 ∧
        ImplicitProjSymsNodup p.2 ∧
        (substGStateNested2 outerLoanOf tps θ p.2).abs.map LLBCSharp.RegionAbs.absId =
          (substGStateNested2 outerLoanOf tps θ Ω).abs.map LLBCSharp.RegionAbs.absId
  | _, _, _, .reorg hreorg he, hval, hvs, hdisj, hnodup, p, hp => by
    obtain ⟨hvs₁, hdisj₁, hnodup₁, habs₁⟩ :=
      reorgGen_preserves_invariants_n2 outerLoanOf tps θ hreorg hval.1 hvs hdisj hnodup
    obtain ⟨hvs_p, hdisj_p, hnodup_p, habs_p⟩ :=
      symEvalStmtGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ he hval.2
        hvs₁ hdisj₁ hnodup₁ p hp
    exact ⟨hvs_p, hdisj_p, hnodup_p, habs_p.trans habs₁⟩
  | Ω, _, _, .skip _, _, hvs, hdisj, hnodup, p, hp
  | Ω, _, _, .output _ _, _, hvs, hdisj, hnodup, p, hp
  | Ω, _, _, .ret _, _, hvs, hdisj, hnodup, p, hp
  | Ω, _, _, .panic _, _, hvs, hdisj, hnodup, p, hp
  | Ω, _, _, .brk _ _, _, hvs, hdisj, hnodup, p, hp
  | Ω, _, _, .cont _ _, _, hvs, hdisj, hnodup, p, hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hvs, hdisj, hnodup, rfl⟩
  | _, _, _, .seq he₀ hc, hval, hvs, hdisj, hnodup, p, hp => by
    have hinv₀ := symEvalStmtGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ
      he₀ hval.1 hvs hdisj hnodup
    obtain ⟨hvs_p, hdisj_p, hnodup_p, q, hq, habs_pq⟩ :=
      symEvalContGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ hc hval.2
        (fun q hq => let h := hinv₀ q hq; ⟨h.1, h.2.1, h.2.2.1⟩) p hp
    exact ⟨hvs_p, hdisj_p, hnodup_p, habs_pq.trans (hinv₀ q hq).2.2.2⟩
  | _, _, _, .ifTrue hcond he, hval, hvs, hdisj, hnodup, p, hp
  | _, _, _, .ifFalse hcond he, hval, hvs, hdisj, hnodup, p, hp => by
    obtain ⟨hvs₁, hdisj₁, hnodup₁, habs₁, _⟩ :=
      evalOpGen_preserves_invariants_n2 outerLoanOf tps θ hcond hval.1 hvs hdisj hnodup
    obtain ⟨hvs_p, hdisj_p, hnodup_p, habs_p⟩ :=
      symEvalStmtGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ he hval.2.2
        hvs₁ hdisj₁ hnodup₁ p hp
    exact ⟨hvs_p, hdisj_p, hnodup_p, habs_p.trans (congrArg (List.map LLBCSharp.RegionAbs.absId) habs₁)⟩
  | _, _, _, .matchSumLeft _ _ he, hval, hvs, hdisj, hnodup, p, hp
  | _, _, _, .matchSumRight _ _ he, hval, hvs, hdisj, hnodup, p, hp =>
    symEvalStmtGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ he hval hvs hdisj hnodup p hp
  | _, _, _, .assign hrv hupd _, hval, hvs, hdisj, hnodup, p, hp => by
    simp only [List.mem_singleton] at hp; subst hp
    obtain ⟨hvs₁, hdisj₁, hnodup₁, habs₁, hv_disj⟩ :=
      evalRvalGen_preserves_invariants_n2 outerLoanOf tps θ hrv hval.1 hvs hdisj hnodup
    have hna : hupd.hole.insideAbs = false := hval.2.2
    cases hupd with
    | mk _ _ hlook _ hupd_st _ _ _ _ =>
      dsimp only [UpdatePlaceGen.hole] at hna
      have hvs₂ := validAbsShapeNested2_updateHole?_noAbs hvs₁ hna hupd_st
      have hdisj₂ := explicitLoansDisjoint_updateHole?_noLoan hdisj₁ hna hupd_st hv_disj
      have hnodup₂ := implicitProjSymsNodup_updateHole?_noAbs hnodup₁ hna hupd_st
      have habs₂ := substGStateNested2_updateHole?_abs_of_noAbs outerLoanOf tps θ hna hupd_st
      have hvp_disj : ∀ σ ℓ, GVal.containsLoan ℓ _ = true → outerLoanOf σ ≠ ℓ :=
        fun σ ℓ hb => hdisj₁ σ ℓ (lookupHole?_containsLoan hna hlook hb)
      refine ⟨validAbsShapeNested2_setIdent hvs₂ _ _,
        explicitLoansDisjoint_setIdent_noLoan hdisj₂ hvp_disj,
        implicitProjSymsNodup_setIdent hnodup₂ _ _, ?_⟩
      simp [substGStateNested2_setIdent, habs₂, habs₁]
  | _, _, _, .postReorg he _ hback, hval, hvs, hdisj, hnodup, q, hq => by
    let w := pickReorgBack reorgHint (hback q hq)
    have hinv_w := symEvalStmtGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ
      he hval.1 hvs hdisj hnodup w.1 w.2.1.down
    obtain ⟨hvs_q, hdisj_q, hnodup_q, habs_q⟩ :=
      reorgGen_preserves_invariants_n2 outerLoanOf tps θ w.2.2.2 (hval.2.2 q hq)
        hinv_w.1 hinv_w.2.1 hinv_w.2.2.1
    exact ⟨hvs_q, hdisj_q, hnodup_q, habs_q.trans hinv_w.2.2.2⟩
  | _, _, _, .join he _ hback, hval, hvs, hdisj, hnodup, q, hq => by
    let w := pickRelBack relHint (hback q hq)
    have hinv_w := symEvalStmtGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ
      he hval.1 hvs hdisj hnodup w.1 w.2.1.down
    obtain ⟨hvs_q, hdisj_q, hnodup_q, habs_q⟩ :=
      stateRelGen_preserves_invariants_n2 w.2.2.2 (hval.2.2 q hq)
        hinv_w.1 hinv_w.2.1 hinv_w.2.2.1
    exact ⟨hvs_q, hdisj_q, hnodup_q, habs_q.trans hinv_w.2.2.2⟩
  | _, _, _, .abort _, _, _, _, _, _, hp => by cases hp
  | _, _, _, .ifSymbolic .., hval, _, _, _, _, _
  | _, _, _, .callSymbolic .., hval, _, _, _, _, _
  | _, _, _, .callSymbolicWithPanic .., hval, _, _, _, _, _
  | _, _, _, .postSplitPendingAndClear .., hval, _, _, _, _, _ => by cases hval

theorem symEvalContGen_preserves_invariants_n2
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S),
      c.validNested2 outerLoanOf reorgHint relHint θ →
      (∀ q ∈ S₀, ValidAbsShapeNested2 tps q.2 ∧ ExplicitLoansDisjoint outerLoanOf q.2 ∧
        ImplicitProjSymsNodup q.2) →
      ∀ p ∈ S,
        ValidAbsShapeNested2 tps p.2 ∧
        ExplicitLoansDisjoint outerLoanOf p.2 ∧
        ImplicitProjSymsNodup p.2 ∧
        ∃ q ∈ S₀,
          (substGStateNested2 outerLoanOf tps θ p.2).abs.map LLBCSharp.RegionAbs.absId =
            (substGStateNested2 outerLoanOf tps θ q.2).abs.map LLBCSharp.RegionAbs.absId
  | _, _, _, .nil _, _, _, _, hp => by cases hp
  | _, _, _, .consUnit (Ω := Ω) he₁ hrest, hval, hinv₀, p, hp => by
    simp only [List.mem_append] at hp
    rcases hp with hp₁ | hp_rest
    · have h₀ := hinv₀ _ List.mem_cons_self
      obtain ⟨a, b, c, habs⟩ := symEvalStmtGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ
        he₁ hval.1 h₀.1 h₀.2.1 h₀.2.2 p hp₁
      exact ⟨a, b, c, (.unit, Ω), List.mem_cons_self, habs⟩
    · obtain ⟨a, b, c, q, hq, habs⟩ := symEvalContGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ
        hrest hval.2 (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) p hp_rest
      exact ⟨a, b, c, q, List.mem_cons_of_mem _ hq, habs⟩
  | _, _, _, .consOther (r := r) (Ω := Ω) _ hrest, hval, hinv₀, p, hp => by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp_rest
    · have h₀ := hinv₀ _ List.mem_cons_self
      exact ⟨h₀.1, h₀.2.1, h₀.2.2, (r, Ω), List.mem_cons_self, rfl⟩
    · obtain ⟨a, b, c, q, hq, habs⟩ := symEvalContGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ
        hrest hval (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq)) p hp_rest
      exact ⟨a, b, c, q, List.mem_cons_of_mem _ hq, habs⟩
end

private theorem symEvalStmtGen_reorg_taintOk {E : Effect} {R : Type}
    {tps : List TyParamDecl} {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ids : List LLBCSharp.AbsId)
    {Ω₀ Ω₁ : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
    (ks : List (LLBCSharp.ContITree E R)) {k₁ : LLBCSharp.ContITree E R}
    (hreorg : ReorgGen tps Ω₀ Ω₁) (hrt : hreorg.isReflTrans = true)
    (he_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω₁)
      (substGStmtSym θ s)
      (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks k₁)
    (hok_c : SymEvalStmtTaintOk ids true he_c) :
    ∃ h_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω₀)
        (substGStmtSym θ s)
        (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks
        (lowerReorgGenContNested2 hreorg k₁),
      SymEvalStmtTaintOk ids true h_c :=
  ⟨LLBCSharp.SymEvalStmtITree.reorg (reorgGen_substNested2 outerLoanOf tps θ hreorg hrt k₁) he_c,
    SymEvalStmtTaintOk.reorg (hreorg := reorgGen_substNested2 outerLoanOf tps θ hreorg hrt k₁) hok_c⟩

private theorem symEvalStmtGen_ifTrue_taintOk {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst)
    (hval : ValidTySubstNested2 tps fnRegs θ) (ids : List LLBCSharp.AbsId)
    {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt}
    {S : List (LLBCSharp.Outcome × GState)} (ks : List (LLBCSharp.ContITree E R))
    {k : LLBCSharp.ContITree E R}
    (hcond : EvalOpGen tps Ω op (.lit (.bool true)) Ω')
    (hna : hcond.noAbsHole = true) (hmt : hcond.MoveTyEq)
    (hvs : ValidAbsShapeNested2 tps Ω)
    (he_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω')
      (substGStmtSym θ s₀)
      (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks k)
    (hok_c : SymEvalStmtTaintOk ids true he_c) :
    ∃ h_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
        (substGStmtSym θ (.ite op s₀ s₁))
        (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks k,
      SymEvalStmtTaintOk ids true h_c := by
  have hcond_c := (evalOpGen_substNested2 outerLoanOf hval hcond hvs hna).1
  dsimp only [substGValNested2, LLBCSharp.toSymbolicLit] at hcond_c
  have htys := (evalOpGen_envTypesPreservedStrong_n2 outerLoanOf tps θ hcond hvs hna hmt).to_envTypesPreserved
  refine ⟨LLBCSharp.SymEvalStmtITree.ifTrue hcond_c he_c htys, ?_⟩
  exact SymEvalStmtTaintOk.ifTrue (s₁ := substGStmtSym θ s₁) (hcond := hcond_c) (htys := htys) hok_c

private theorem symEvalStmtGen_ifFalse_taintOk {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst)
    (hval : ValidTySubstNested2 tps fnRegs θ) (ids : List LLBCSharp.AbsId)
    {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt}
    {S : List (LLBCSharp.Outcome × GState)} (ks : List (LLBCSharp.ContITree E R))
    {k : LLBCSharp.ContITree E R}
    (hcond : EvalOpGen tps Ω op (.lit (.bool false)) Ω')
    (hna : hcond.noAbsHole = true) (hmt : hcond.MoveTyEq)
    (hvs : ValidAbsShapeNested2 tps Ω)
    (he_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω')
      (substGStmtSym θ s₁)
      (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks k)
    (hok_c : SymEvalStmtTaintOk ids true he_c) :
    ∃ h_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
        (substGStmtSym θ (.ite op s₀ s₁))
        (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks k,
      SymEvalStmtTaintOk ids true h_c := by
  have hcond_c := (evalOpGen_substNested2 outerLoanOf hval hcond hvs hna).1
  dsimp only [substGValNested2, LLBCSharp.toSymbolicLit] at hcond_c
  have htys := (evalOpGen_envTypesPreservedStrong_n2 outerLoanOf tps θ hcond hvs hna hmt).to_envTypesPreserved
  refine ⟨LLBCSharp.SymEvalStmtITree.ifFalse hcond_c he_c htys, ?_⟩
  exact SymEvalStmtTaintOk.ifFalse (s₀ := substGStmtSym θ s₀) (hcond := hcond_c) (htys := htys) hok_c

private theorem symEvalStmtGen_matchSumLeft_taintOk {E : Effect} {R : Type}
    {tps : List TyParamDecl} {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ids : List LLBCSharp.AbsId)
    {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt} {v w : GVal} {τ₁ : GTy}
    {S : List (LLBCSharp.Outcome × GState)} (ks : List (LLBCSharp.ContITree E R))
    {k : LLBCSharp.ContITree E R}
    (hread : ReadPlaceGen Ω .imm p v) (hleft : v.stripLoans = .left w τ₁)
    (hvs : ValidAbsShapeNested2 tps Ω)
    (he_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
      (substGStmtSym θ s₀)
      (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks k)
    (hok_c : SymEvalStmtTaintOk ids true he_c) :
    ∃ h_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
        (substGStmtSym θ (.matchSum p s₀ s₁))
        (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks k,
      SymEvalStmtTaintOk ids true h_c := by
  have hread_c := readPlaceGen_substNested2 outerLoanOf tps θ hvs hread
  have hbr : LLBCSharp.MatchBranch (substGValNested2 outerLoanOf θ v)
      (substGStmtSym θ s₀) (substGStmtSym θ s₁) (substGStmtSym θ s₀) :=
    Or.inl ⟨substGValNested2 outerLoanOf θ w, substGTySym θ τ₁,
      by rw [substGValNested2_stripLoans, hleft]; rfl, rfl⟩
  refine ⟨LLBCSharp.SymEvalStmtITree.matchSum hread_c hbr he_c, ?_⟩
  exact SymEvalStmtTaintOk.matchSum (v := substGValNested2 outerLoanOf θ v)
    (hread := hread_c) (hbranch := hbr) hok_c

private theorem symEvalStmtGen_matchSumRight_taintOk {E : Effect} {R : Type}
    {tps : List TyParamDecl} {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ids : List LLBCSharp.AbsId)
    {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt} {v w : GVal} {τ₀ : GTy}
    {S : List (LLBCSharp.Outcome × GState)} (ks : List (LLBCSharp.ContITree E R))
    {k : LLBCSharp.ContITree E R}
    (hread : ReadPlaceGen Ω .imm p v) (hright : v.stripLoans = .right τ₀ w)
    (hvs : ValidAbsShapeNested2 tps Ω)
    (he_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
      (substGStmtSym θ s₁)
      (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks k)
    (hok_c : SymEvalStmtTaintOk ids true he_c) :
    ∃ h_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
        (substGStmtSym θ (.matchSum p s₀ s₁))
        (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks k,
      SymEvalStmtTaintOk ids true h_c := by
  have hread_c := readPlaceGen_substNested2 outerLoanOf tps θ hvs hread
  have hbr : LLBCSharp.MatchBranch (substGValNested2 outerLoanOf θ v)
      (substGStmtSym θ s₀) (substGStmtSym θ s₁) (substGStmtSym θ s₁) :=
    Or.inr ⟨substGValNested2 outerLoanOf θ w, substGTySym θ τ₀,
      by rw [substGValNested2_stripLoans, hright]; rfl, rfl⟩
  refine ⟨LLBCSharp.SymEvalStmtITree.matchSum hread_c hbr he_c, ?_⟩
  exact SymEvalStmtTaintOk.matchSum (v := substGValNested2 outerLoanOf θ v)
    (hread := hread_c) (hbranch := hbr) hok_c

private theorem symEvalStmtGen_output_taintOk {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst)
    (hval : ValidTySubstNested2 tps fnRegs θ) (ids : List LLBCSharp.AbsId)
    {Ω : GState} {p : GPlace} {v v' : GVal}
    (hread : ReadPlaceGen Ω .imm p v) (hcopy : CopyValGen tps Ω v v')
    (hvs : ValidAbsShapeNested2 tps Ω)
    (ks : List (LLBCSharp.ContITree E R)) (hlen : ks.length = 1) :
    ∃ h_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
        (substGStmtSym θ (.output p))
        [(LLBCSharp.Outcome.unit, substGStateNested2 outerLoanOf tps θ Ω)] ks
        (ks.headD (fun _ => ITree.ub)),
      SymEvalStmtTaintOk ids true h_c := by
  rw [← list_eq_singleton_headD_n2 ks (fun _ => ITree.ub) hlen]
  have hread_c := readPlaceGen_substNested2 outerLoanOf tps θ hvs hread
  have hcopy_c := copyValGen_substNested2 outerLoanOf hval hcopy
  refine ⟨LLBCSharp.SymEvalStmtITree.output hread_c hcopy_c, ?_⟩
  exact SymEvalStmtTaintOk.output (hread := hread_c) (hcopy := hcopy_c)

private theorem symEvalStmtGen_assign_taintOk {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst)
    (hval : ValidTySubstNested2 tps fnRegs θ) (ids : List LLBCSharp.AbsId)
    {Ω Ω' Ω'' : GState} {p : GPlace} {rv : GRval} {v v_p : GVal} {u : LLBCSharp.Unnamed}
    (hrv : EvalRvalGen tps Ω rv v Ω') (hupd : UpdatePlaceGen Ω' p v v_p Ω'')
    (hfresh : Ω''.lookupIdent? (.unnamed u) = none)
    (hv_rv : hrv.validNested2 outerLoanOf θ) (hv_mt : hrv.MoveTyEq)
    (hv_na : hupd.hole.insideAbs = false)
    (hvs : ValidAbsShapeNested2 tps Ω) (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    (hnodup : ImplicitProjSymsNodup Ω)
    (ks : List (LLBCSharp.ContITree E R)) (hlen : ks.length = 1) :
    ∃ h_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
        (substGStmtSym θ (.assign p rv))
        [(LLBCSharp.Outcome.unit, substGStateNested2 outerLoanOf tps θ (Ω''.setIdent (.unnamed u) v_p))]
        ks
        (LLBCSharp.applyAssignITree (substGStateNested2 outerLoanOf tps θ Ω)
          (substGPlaceSym θ p) (substGRvalSym θ rv)
          (substGValNested2 outerLoanOf θ v) (substGValNested2 outerLoanOf θ v_p) u
          (ks.headD (fun _ => ITree.ub))),
      SymEvalStmtTaintOk ids true h_c := by
  rw [← list_eq_singleton_headD_n2 ks (fun _ => ITree.ub) hlen]
  have hrv_c := (evalRvalGen_substNested2 outerLoanOf hval hrv hvs hv_rv).1
  have htys_rv :=
    (evalRvalGen_envTypesPreservedStrong_n2 outerLoanOf tps θ hrv hvs hv_rv hv_mt).to_envTypesPreserved
  obtain ⟨hvs₁, hdisj₁, hnodup₁, _, hv_disj⟩ :=
    evalRvalGen_preserves_invariants_n2 outerLoanOf tps θ hrv hv_rv hvs hdisj hnodup
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_pc, hsize_wc, hty_pc, hty_wc, _⟩ :=
    updatePlaceGen_substNested2 outerLoanOf tps θ hvs₁ hdisj₁ hnodup₁ hupd hv_na hv_disj
  have hfresh_c : (substGStateNested2 outerLoanOf tps θ Ω'') (.unnamed u) = none := by
    simp [substGStateNested2_lookupIdent?, hfresh]
  have hty_v : LLBCSharp.EqUpToRegions
      (LLBCSharp.stateValTy (substGStateNested2 outerLoanOf tps θ Ω')
        (substGValNested2 outerLoanOf θ v))
      (substGPlaceSym θ p).ty := by
    rw [LLBCSharp.eqUpToRegions_stateValTy_iff]
    exact hty_wc
  have hty_p : ∀ _ : (substGValNested2 outerLoanOf θ v_p).isBot = Bool.false ∨ ∀ id, hc ≠ .id id,
      LLBCSharp.eraseTyData
        (LLBCSharp.stateValTy (substGStateNested2 outerLoanOf tps θ Ω')
          (substGValNested2 outerLoanOf θ v_p)) =
        LLBCSharp.eraseTyData (substGPlaceSym θ p).ty := by
    intro _
    rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]
    exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_pc
  have hty_bor : ∀ _ : hc.insideBorrowedValue = Bool.true,
      LLBCSharp.EqUpToRegions (substGValNested2 outerLoanOf θ v).ty
        (substGValNested2 outerLoanOf θ v_p).ty := fun _ =>
    LLBCSharp.EqUpToRegions.trans hty_wc hty_pc.symm
  rw [substGStateNested2_setIdent]
  refine ⟨LLBCSharp.SymEvalStmtITree.assign hrv_c hres_c hlook_c hover_c hupd_c hfresh_c
    hsize_pc hsize_wc htys_rv hty_v hty_p hty_bor, ?_⟩
  exact SymEvalStmtTaintOk.assign (Ω' := substGStateNested2 outerLoanOf tps θ Ω') (h := hc)
    (hrv := hrv_c) (hres := hres_c) (hlook := hlook_c) (hoverwrite := hover_c)
    (hupd := hupd_c) (hfresh := hfresh_c) (hsize_p := hsize_pc) (hsize_v := hsize_wc)
    (htys_rv := htys_rv) (hty_v := hty_v) (hty_p := hty_p) (hty_bor := hty_bor)

private theorem symEvalStmtGen_postReorg_taintOk {E : Effect} {R : Type}
    {tps : List TyParamDecl} {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (reorgHint : ReorgHint tps)
    (θ : TySubst) (ids : List LLBCSharp.AbsId)
    {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
    (hreorg : ∀ p ∈ S₀, ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    (hback : ∀ q ∈ S, ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    (ks : List (LLBCSharp.ContITree E R)) (hlen : ks.length = S.length)
    (K₀ : List (LLBCSharp.ContITree E R))
    (hK₀ : K₀ = (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContNested2 w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))
    (hv_reorg : ∀ (i : Nat) (hi : i < S₀.length),
      (pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi))).2.2.isReflTrans = true)
    (hv_back : ∀ q (hq : q ∈ S),
      (pickReorgBack reorgHint (hback q hq)).2.2.2.isReflTrans = true)
    {k : LLBCSharp.ContITree E R}
    (he_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
      (substGStmtSym θ s)
      (S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) K₀ k)
    (hok_c : SymEvalStmtTaintOk ids true he_c) :
    ∃ h_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
        (substGStmtSym θ s)
        (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks k,
      SymEvalStmtTaintOk ids true h_c := by
  subst hK₀
  have hlen₀ : (S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)).length =
      ((List.finRange S₀.length).map fun i =>
        let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
        lowerReorgGenContNested2 w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))).length := by simp
  have hlen_c : (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)).length = ks.length := by
    simp [hlen]
  have hreorg_c : ∀ (i : Nat) (hi : i < (S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)).length),
      ∃ (j : Nat) (hj : j < (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)).length),
        ((S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[i]'hi).1 =
          ((S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[j]'hj).1 ∧
        LLBCSharp.ReorgITree
          ((S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[i]'hi).2
          ((S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[j]'hj).2
          (ks[j]'(by simp only [List.length_map] at hj; omega))
          (((List.finRange S₀.length).map fun i =>
            let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
            lowerReorgGenContNested2 w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))[i]'(by
              simp only [List.length_map] at hi; simp [hi])) := by
    intro i hi
    have hi₀ : i < S₀.length := by simpa using hi
    let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi₀) (List.getElem_mem hi₀))
    have hw_lt : w.1.1 < S.length := w.1.2
    have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
    have hr := reorgGen_substNested2 outerLoanOf tps θ w.2.2 (hv_reorg i hi₀) (ks[w.1.1]'(by omega))
    have hget_K₀ : ((List.finRange S₀.length).map fun i =>
        let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
        lowerReorgGenContNested2 w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))[i]'(by simp [hi₀]) =
        lowerReorgGenContNested2 w.2.2 (ks[w.1.1]'(by omega)) := by
      rw [List.getElem_map, List.getElem_finRange]
      exact congrArg (lowerReorgGenContNested2 w.2.2) hget_ks
    refine ⟨w.1.1, by simp only [List.length_map]; exact hw_lt, by simpa using w.2.1.down, ?_⟩
    rw [hget_K₀]
    simpa only [List.getElem_map] using hr
  have hback_c : ∀ (r : LLBCSharp.Outcome) (Ω₁_c : LLBCSharp.State),
      (r, Ω₁_c) ∈ S.map (fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) →
      ∃ Ω₀_c', ∃ k₁ k₀ : LLBCSharp.ContITree E R,
        (r, Ω₀_c') ∈ S₀.map (fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ∧
        LLBCSharp.ReorgITree Ω₀_c' Ω₁_c k₁ k₀ := by
    intro r Ω₁_c hr_mem
    simp only [List.mem_map] at hr_mem
    rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩; cases hEq
    let w := pickReorgBack reorgHint (hback (r', Ω₁) hq_mem)
    have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
    have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
    have hr := reorgGen_substNested2 (E := E) (R := R) outerLoanOf tps θ w.2.2.2
      (hv_back (r', Ω₁) hq_mem) (fun _ => ITree.ub)
    exact ⟨substGStateNested2 outerLoanOf tps θ w.1.2, _, _,
      List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hr⟩
  exact ⟨LLBCSharp.SymEvalStmtITree.postReorg he_c hlen₀ hlen_c hreorg_c hback_c,
    SymEvalStmtTaintOk.postReorg (hlen₀ := hlen₀) (hlen := hlen_c)
      (hreorg := hreorg_c) (hback := hback_c) hok_c⟩

private theorem symEvalStmtGen_join_taintOk {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (hinj : Function.Injective outerLoanOf)
    (relHint : RelHint tps) (θ : TySubst) (hval : ValidTySubstNested2 tps fnRegs θ)
    (ids : List LLBCSharp.AbsId)
    {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
    (hjoin : ∀ p ∈ S₀, ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (hback : ∀ q ∈ S, ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (ks : List (LLBCSharp.ContITree E R)) (hlen : ks.length = S.length)
    (K₀ : List (LLBCSharp.ContITree E R))
    (hK₀ : K₀ = (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeNested2 outerLoanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))
    (hinv₀ : ∀ p ∈ S₀, ValidAbsShapeNested2 tps p.2 ∧ ExplicitLoansDisjoint outerLoanOf p.2 ∧
      ImplicitProjSymsNodup p.2)
    (hv_join : ∀ (i : Nat) (hi : i < S₀.length),
      (pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi))).2.2.validNested2 tps θ)
    (hv_back : ∀ q (hq : q ∈ S),
      (pickRelBack relHint (hback q hq)).2.2.2.validNested2 tps θ)
    {k : LLBCSharp.ContITree E R}
    (he_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
      (substGStmtSym θ s)
      (S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) K₀ k)
    (hok_c : SymEvalStmtTaintOk ids true he_c) :
    ∃ h_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
        (substGStmtSym θ s)
        (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks k,
      SymEvalStmtTaintOk ids true h_c := by
  subst hK₀
  have hjoin_ok : ∀ (i : Nat) (hi : i < (S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)).length),
      ∃ (j : Nat) (hj : j < (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)).length),
        ((S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[i]'hi).1 =
          ((S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[j]'hj).1 ∧
        ∃ hrel : LLBCSharp.StateRelITree
            ((S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[i]'hi).2
            ((S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[j]'hj).2
            (ks[j]'(by simp only [List.length_map] at hj; omega))
            (((List.finRange S₀.length).map fun i =>
              let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
              synthStateRelGenITreeNested2 outerLoanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))[i]'(by
                simp only [List.length_map] at hi; simp [hi])),
          StateRelTaintOk ids true hrel := by
    intro i hi
    have hi₀ : i < S₀.length := by simpa using hi
    let w := pickRelBranch relHint (hjoin (S₀[i]'hi₀) (List.getElem_mem hi₀))
    have hw_lt : w.1.1 < S.length := w.1.2
    have hinv_i := hinv₀ (S₀[i]'hi₀) (List.getElem_mem hi₀)
    obtain ⟨hsr, hsr_ok⟩ := stateRelGen_substNested2_taintOk outerLoanOf hinj hval w.2.2
      (hv_join i hi₀) hinv_i.1 hinv_i.2.1 hinv_i.2.2 (ks[w.1.1]'(by omega)) ids
    have hget_ks : ks.getD w.1.1 (fun _ => ITree.ub) = ks[w.1.1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
    have hget_K₀ : ((List.finRange S₀.length).map fun i =>
        let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
        synthStateRelGenITreeNested2 outerLoanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))[i]'(by simp [hi₀]) =
        synthStateRelGenITreeNested2 outerLoanOf tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
      rw [List.getElem_map, List.getElem_finRange]
      exact congrArg (synthStateRelGenITreeNested2 outerLoanOf tps θ w.2.2) hget_ks
    refine ⟨w.1.1, by simp only [List.length_map]; exact hw_lt, by simpa using w.2.1.down, ?_⟩
    rw [hget_K₀]
    simpa only [List.getElem_map] using Exists.intro hsr hsr_ok
  have hback_ok : ∀ r Ω₁_c,
      (r, Ω₁_c) ∈ S.map (fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) →
      ∃ Ω₀_c', ∃ k₁ k₀ : LLBCSharp.ContITree E R,
        (r, Ω₀_c') ∈ S₀.map (fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ∧
        ∃ hrel : LLBCSharp.StateRelITree Ω₀_c' Ω₁_c k₁ k₀, StateRelTaintOk ids true hrel := by
    intro r Ω₁_c hr_mem
    simp only [List.mem_map] at hr_mem
    rcases hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩; cases hEq
    let w := pickRelBack relHint (hback (r', Ω₁) hq_mem)
    have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
    have hp_mem : (r', w.1.2) ∈ S₀ := hp_eq ▸ w.2.1.down
    have hinv_p := hinv₀ w.1 w.2.1.down
    obtain ⟨hsr, hsr_ok⟩ := stateRelGen_substNested2_taintOk outerLoanOf hinj hval w.2.2.2
      (hv_back (r', Ω₁) hq_mem) hinv_p.1 hinv_p.2.1 hinv_p.2.2 (fun _ => ITree.ub) ids
    exact ⟨substGStateNested2 outerLoanOf tps θ w.1.2, _, _,
      List.mem_map.mpr ⟨(r', w.1.2), hp_mem, rfl⟩, hsr, hsr_ok⟩
  have hlen₀ : (S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)).length =
      ((List.finRange S₀.length).map fun i =>
        let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
        synthStateRelGenITreeNested2 outerLoanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))).length := by simp
  have hlen_c : (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)).length = ks.length := by
    simp [hlen]
  have hjoin_c : ∀ (i : Nat) (hi : i < (S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)).length),
      ∃ (j : Nat) (hj : j < (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)).length),
        ((S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[i]'hi).1 =
          ((S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[j]'hj).1 ∧
        LLBCSharp.StateRelITree
          ((S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[i]'hi).2
          ((S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))[j]'hj).2
          (ks[j]'(by simp only [List.length_map] at hj; omega))
          (((List.finRange S₀.length).map fun i =>
            let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
            synthStateRelGenITreeNested2 outerLoanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub)))[i]'(by
              simp only [List.length_map] at hi; simp [hi])) := fun i hi =>
    let h := hjoin_ok i hi; ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.choose⟩
  have hback_c : ∀ (r : LLBCSharp.Outcome) (Ω₁_c : LLBCSharp.State),
      (r, Ω₁_c) ∈ S.map (fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) →
      ∃ Ω₀_c', ∃ k₁ k₀ : LLBCSharp.ContITree E R,
        (r, Ω₀_c') ∈ S₀.map (fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ∧
        LLBCSharp.StateRelITree Ω₀_c' Ω₁_c k₁ k₀ := fun r Ω₁_c hr => by
    obtain ⟨Ω₀_c', k₁, k₀, hmem, hrel, _⟩ := hback_ok r Ω₁_c hr
    exact ⟨Ω₀_c', k₁, k₀, hmem, hrel⟩
  exact ⟨LLBCSharp.SymEvalStmtITree.join he_c hlen₀ hlen_c hjoin_c hback_c,
    SymEvalStmtTaintOk.join (hlen₀ := hlen₀) (hlen := hlen_c) (hjoin := hjoin_c) (hback := hback_c)
      hok_c (fun i hi => hjoin_ok i hi) (fun r Ω₁_c hr => hback_ok r Ω₁_c hr)⟩

mutual
/-- Lower `SymEvalStmtGen` into concrete `SymEvalStmtITree` together with a `SymEvalStmtTaintOk`
    witness for lifting through `taintAllNoPureShr`. -/
theorem symEvalStmtGen_substNested2_taintOk {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (hinj : Function.Injective outerLoanOf)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstNested2 tps fnRegs θ) (ids : List LLBCSharp.AbsId) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (d : SymEvalStmtGen tps gprog gexterns Ω s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      d.validNested2 outerLoanOf reorgHint relHint θ →
      ValidAbsShapeNested2 tps Ω →
      ExplicitLoansDisjoint outerLoanOf Ω →
      ImplicitProjSymsNodup Ω →
      ∃ h_c : LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateNested2 outerLoanOf tps θ Ω)
          (substGStmtSym θ s)
          (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks
          (synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ d ks),
        SymEvalStmtTaintOk ids true h_c
  | _, _, _, .reorg hreorg heval, ks, hlen, hv, hvs, hdisj, hnodup => by
    obtain ⟨hvs₁, hdisj₁, hnodup₁, _⟩ :=
      reorgGen_preserves_invariants_n2 outerLoanOf tps θ hreorg hv.1 hvs hdisj hnodup
    obtain ⟨he_c, hok_c⟩ := symEvalStmtGen_substNested2_taintOk outerLoanOf hinj reorgHint relHint
      prog fnEnv θ hval ids heval ks hlen hv.2 hvs₁ hdisj₁ hnodup₁
    exact symEvalStmtGen_reorg_taintOk outerLoanOf θ ids ks hreorg hv.1 he_c hok_c
  | Ω, _, _, .skip _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_n2 ks (fun _ => ITree.ub) hlen]
    exact ⟨LLBCSharp.SymEvalStmtITree.skip _ _, .skip _ _⟩
  | _, _, _, .seq heval₀ hcont, ks, hlen, hv, hvs, hdisj, hnodup => by
    have hinv₀ := symEvalStmtGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ
      heval₀ hv.1 hvs hdisj hnodup
    obtain ⟨hlen_c, hc_c, hok_c⟩ := symEvalContGen_substNested2_taintOk outerLoanOf hinj
      reorgHint relHint prog fnEnv θ hval ids hcont ks hlen hv.2
      (fun q hq => let h := hinv₀ q hq; ⟨h.1, h.2.1, h.2.2.1⟩)
    obtain ⟨he₀_c, hok₀_c⟩ := symEvalStmtGen_substNested2_taintOk outerLoanOf hinj
      reorgHint relHint prog fnEnv θ hval ids heval₀
      (synthSymEvalContGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ hcont ks)
      hlen_c hv.1 hvs hdisj hnodup
    exact ⟨LLBCSharp.SymEvalStmtITree.seq he₀_c hc_c, .seq hok₀_c hok_c⟩
  | Ω, _, _, .ifTrue hcond heval, ks, hlen, hv, hvs, hdisj, hnodup => by
    obtain ⟨hvs₁, hdisj₁, hnodup₁, _, _⟩ :=
      evalOpGen_preserves_invariants_n2 outerLoanOf tps θ hcond hv.1 hvs hdisj hnodup
    obtain ⟨he_c, hok_c⟩ := symEvalStmtGen_substNested2_taintOk outerLoanOf hinj
      reorgHint relHint prog fnEnv θ hval ids heval ks hlen hv.2.2 hvs₁ hdisj₁ hnodup₁
    exact symEvalStmtGen_ifTrue_taintOk outerLoanOf θ hval ids ks hcond hv.1 hv.2.1 hvs he_c hok_c
  | Ω, _, _, .ifFalse hcond heval, ks, hlen, hv, hvs, hdisj, hnodup => by
    obtain ⟨hvs₁, hdisj₁, hnodup₁, _, _⟩ :=
      evalOpGen_preserves_invariants_n2 outerLoanOf tps θ hcond hv.1 hvs hdisj hnodup
    obtain ⟨he_c, hok_c⟩ := symEvalStmtGen_substNested2_taintOk outerLoanOf hinj
      reorgHint relHint prog fnEnv θ hval ids heval ks hlen hv.2.2 hvs₁ hdisj₁ hnodup₁
    exact symEvalStmtGen_ifFalse_taintOk outerLoanOf θ hval ids ks hcond hv.1 hv.2.1 hvs he_c hok_c
  | _, _, _, .matchSumLeft hread hleft heval, ks, hlen, hv, hvs, hdisj, hnodup => by
    obtain ⟨he_c, hok_c⟩ := symEvalStmtGen_substNested2_taintOk outerLoanOf hinj
      reorgHint relHint prog fnEnv θ hval ids heval ks hlen hv hvs hdisj hnodup
    exact symEvalStmtGen_matchSumLeft_taintOk outerLoanOf θ ids ks hread hleft hvs he_c hok_c
  | _, _, _, .matchSumRight hread hright heval, ks, hlen, hv, hvs, hdisj, hnodup => by
    obtain ⟨he_c, hok_c⟩ := symEvalStmtGen_substNested2_taintOk outerLoanOf hinj
      reorgHint relHint prog fnEnv θ hval ids heval ks hlen hv hvs hdisj hnodup
    exact symEvalStmtGen_matchSumRight_taintOk outerLoanOf θ ids ks hread hright hvs he_c hok_c
  | _, _, _, .output hread hcopy, ks, hlen, _, hvs, _, _ =>
    symEvalStmtGen_output_taintOk outerLoanOf θ hval ids hread hcopy hvs ks (by simpa using hlen)
  | _, _, _, .assign hrv hupd hfresh, ks, hlen, hv, hvs, hdisj, hnodup =>
    symEvalStmtGen_assign_taintOk outerLoanOf θ hval ids hrv hupd hfresh hv.1 hv.2.1 hv.2.2
      hvs hdisj hnodup ks (by simpa using hlen)
  | _, _, _, .ret _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_n2 ks (fun _ => ITree.ub) hlen]
    exact ⟨LLBCSharp.SymEvalStmtITree.ret _ _, .ret _ _⟩
  | _, _, _, .panic _, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_n2 ks (fun _ => ITree.ub) hlen]
    exact ⟨LLBCSharp.SymEvalStmtITree.panic _ _, .panic _ _⟩
  | _, _, _, .abort _, ks, hlen, _, _, _, _ => by
    cases ks with
    | nil => exact ⟨LLBCSharp.SymEvalStmtITree.abort _, .abort _⟩
    | cons _ _ => simp at hlen
  | _, _, _, .brk _ i, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_n2 ks (fun _ => ITree.ub) hlen]
    exact ⟨LLBCSharp.SymEvalStmtITree.brk _ i _, .brk _ i _⟩
  | _, _, _, .cont _ i, ks, hlen, _, _, _, _ => by
    rw [← list_eq_singleton_headD_n2 ks (fun _ => ITree.ub) hlen]
    exact ⟨LLBCSharp.SymEvalStmtITree.cont _ i _, .cont _ i _⟩
  | _, _, _, .postReorg (S₀ := S₀) heval hreorg hback, ks, hlen, hv, hvs, hdisj, hnodup => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))
      lowerReorgGenContNested2 w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    obtain ⟨he_c, hok_c⟩ := symEvalStmtGen_substNested2_taintOk outerLoanOf hinj
      reorgHint relHint prog fnEnv θ hval ids heval K₀ (by simp [K₀]) hv.1 hvs hdisj hnodup
    exact symEvalStmtGen_postReorg_taintOk outerLoanOf reorgHint θ ids hreorg hback ks hlen
      K₀ rfl hv.2.1 hv.2.2 he_c hok_c
  | _, _, _, .join (S₀ := S₀) heval hjoin hback, ks, hlen, hv, hvs, hdisj, hnodup => by
    let K₀ := (List.finRange S₀.length).map fun i =>
      let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))
      synthStateRelGenITreeNested2 outerLoanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.ub))
    obtain ⟨he_c, hok_c⟩ := symEvalStmtGen_substNested2_taintOk outerLoanOf hinj
      reorgHint relHint prog fnEnv θ hval ids heval K₀ (by simp [K₀]) hv.1 hvs hdisj hnodup
    have hinv₀ := symEvalStmtGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ
      heval hv.1 hvs hdisj hnodup
    exact symEvalStmtGen_join_taintOk outerLoanOf hinj relHint θ hval ids hjoin hback ks hlen
      K₀ rfl (fun p hp => let h := hinv₀ p hp; ⟨h.1, h.2.1, h.2.2.1⟩) hv.2.1 hv.2.2 he_c hok_c
  | _, _, _, .ifSymbolic .., _, _, hv, _, _, _
  | _, _, _, .callSymbolic .., _, _, hv, _, _, _
  | _, _, _, .callSymbolicWithPanic .., _, _, hv, _, _, _
  | _, _, _, .postSplitPendingAndClear .., _, _, hv, _, _, _ => by cases hv

theorem symEvalContGen_substNested2_taintOk {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (hinj : Function.Injective outerLoanOf)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstNested2 tps fnRegs θ) (ids : List LLBCSharp.AbsId) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (c : SymEvalContGen tps gprog gexterns S₀ s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length →
      c.validNested2 outerLoanOf reorgHint relHint θ →
      (∀ q ∈ S₀, ValidAbsShapeNested2 tps q.2 ∧ ExplicitLoansDisjoint outerLoanOf q.2 ∧
        ImplicitProjSymsNodup q.2) →
      ∃ _hlen : (synthSymEvalContGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ c ks).length = S₀.length,
      ∃ h_c : LLBCSharp.SymEvalContITree prog fnEnv
          (S₀.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2))
          (substGStmtSym θ s)
          (S.map fun p => (p.1, substGStateNested2 outerLoanOf tps θ p.2)) ks
          (synthSymEvalContGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ c ks),
        SymEvalContTaintOk ids true h_c
  | _, _, _, .nil s₁, ks, hlen, _, _ => by
    cases ks with
    | nil => exact ⟨rfl, .nil _, .nil _⟩
    | cons _ _ => simp at hlen
  | _, _, _, .consUnit (S₁ := S₁) (S := S_rest) heval₁ hrest, ks, hlen, hv, hinv₀ => by
    simp only [List.length_append] at hlen
    have h₀ := hinv₀ _ List.mem_cons_self
    obtain ⟨he₁, hok₁⟩ := symEvalStmtGen_substNested2_taintOk outerLoanOf hinj
      reorgHint relHint prog fnEnv θ hval ids heval₁ (ks.take S₁.length)
      (List.length_take_of_le (by omega)) hv.1 h₀.1 h₀.2.1 h₀.2.2
    obtain ⟨hlen_r, hc_r, hok_r⟩ := symEvalContGen_substNested2_taintOk outerLoanOf hinj
      reorgHint relHint prog fnEnv θ hval ids hrest (ks.drop S₁.length)
      (by rw [List.length_drop]; omega) hv.2 (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq))
    refine ⟨by simp [synthSymEvalContGenITreeNested2, hlen_r], ?_⟩
    dsimp only [synthSymEvalContGenITreeNested2]
    have hc := LLBCSharp.SymEvalContITree.consUnit he₁ hc_r
    have hok := SymEvalContTaintOk.consUnit hok₁ hok_r
    rw [List.take_append_drop, ← List.map_append] at hc
    exact ⟨hc, by simpa [List.take_append_drop, List.map_append] using hok⟩
  | ((_, Ω) :: _), _, _, .consOther hne hrest, ks, hlen, hv, hinv₀ => by
    cases ks with
    | nil => simp at hlen
    | cons k k_rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hlen_r, hc_r, hok_r⟩ := symEvalContGen_substNested2_taintOk outerLoanOf hinj
        reorgHint relHint prog fnEnv θ hval ids hrest k_rest hlen hv
        (fun q hq => hinv₀ q (List.mem_cons_of_mem _ hq))
      refine ⟨by simp [synthSymEvalContGenITreeNested2, hlen_r],
        LLBCSharp.SymEvalContITree.consNonUnit hne hc_r, ?_⟩
      exact SymEvalContTaintOk.consNonUnit (r := .unit)
        (Ω := substGStateNested2 outerLoanOf tps θ Ω) (hr := hne) hok_r
end

theorem symEvalStmtGen_substNested2 {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {gprog : GProg} {gexterns : List GFunSig}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (hinj : Function.Injective outerLoanOf)
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hval : ValidTySubstNested2 tps fnRegs θ) (ids : List LLBCSharp.AbsId)
    {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
    (d : SymEvalStmtGen tps gprog gexterns Ω s S) (ks : List (LLBCSharp.ContITree E R))
    (hlen : ks.length = S.length)
    (hv : d.validNested2 outerLoanOf reorgHint relHint θ)
    (hvs : ValidAbsShapeNested2 tps Ω)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    (hnodup : ImplicitProjSymsNodup Ω) :
    LLBCSharp.SymEvalStmtITree prog fnEnv
      (taintAbsIds ids true (substGStateNested2 outerLoanOf tps θ Ω))
      (substGStmtSym θ s)
      (S.map fun p => (p.1, taintAbsIds ids true (substGStateNested2 outerLoanOf tps θ p.2))) ks
      (synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ d ks) := by
  obtain ⟨_, hok⟩ := symEvalStmtGen_substNested2_taintOk outerLoanOf hinj reorgHint relHint
    prog fnEnv θ hval ids d ks hlen hv hvs hdisj hnodup
  have ht := taintAbsIds_symEvalStmtITree ids true hok
  simpa [taintOutcomes, List.map_map, Function.comp_def] using ht

end Nested2StmtEval

/-! ## Section 4: Top-Level Stage 1b Assembly & Flagship Theorem -/

section Nested2Top

private theorem absListLoanShrCount_map_taintAbsOf_n2 (ids : List LLBCSharp.AbsId) (b : Bool)
    (As : List LLBCSharp.RegionAbs) :
    LLBCSharp.absListLoanShrCount (As.map (taintAbsOf ids b)) = LLBCSharp.absListLoanShrCount As := by
  induction As with
  | nil => rfl
  | cons A As ih => simp only [List.map_cons, LLBCSharp.absListLoanShrCount, taintAbsOf_vals, ih]

private theorem val_expandShrLoansStep_map_taintAbsOf_n2 (ids : List LLBCSharp.AbsId) (b : Bool)
    (As : List LLBCSharp.RegionAbs) (r₁ r₂ : LLBCSharp.Val → LLBCSharp.Val)
    (hrec : ∀ w, r₁ w = r₂ w) (v : LLBCSharp.Val) :
    v.expandShrLoansStep (As.map (taintAbsOf ids b)) r₁ = v.expandShrLoansStep As r₂ := by
  induction v with
  | pair _ _ ih₀ ih₁ => simp [LLBCSharp.Val.expandShrLoansStep, ih₀, ih₁]
  | left _ _ ih => simp [LLBCSharp.Val.expandShrLoansStep, ih]
  | right _ _ ih => simp [LLBCSharp.Val.expandShrLoansStep, ih]
  | borrowMut _ _ ih => simp [LLBCSharp.Val.expandShrLoansStep, ih]
  | loanShr _ _ ih => simp [LLBCSharp.Val.expandShrLoansStep, ih]
  | borrowShr ℓ τ =>
    dsimp only [LLBCSharp.Val.expandShrLoansStep]
    have hf : (As.map (taintAbsOf ids b)).findSome?
        (fun A => A.vals.findSome? (LLBCSharp.Val.findSharedLoan? ℓ)) =
        As.findSome? (fun A => A.vals.findSome? (LLBCSharp.Val.findSharedLoan? ℓ)) := by
      induction As with
      | nil => rfl
      | cons A As ih => simp [List.findSome?_cons, taintAbsOf_vals, ih]
    rw [hf]; cases As.findSome? _ <;> simp [hrec]
  | _ => rfl

private theorem val_expandShrLoans_map_taintAbsOf_n2 (ids : List LLBCSharp.AbsId) (b : Bool)
    (As : List LLBCSharp.RegionAbs) (v : LLBCSharp.Val) :
    v.expandShrLoans (As.map (taintAbsOf ids b)) = v.expandShrLoans As := by
  dsimp only [LLBCSharp.Val.expandShrLoans]
  rw [absListLoanShrCount_map_taintAbsOf_n2]
  refine val_expandShrLoansStep_map_taintAbsOf_n2 ids b As _ _ (fun w => ?_) v
  induction LLBCSharp.absListLoanShrCount As generalizing w with
  | zero => rfl
  | succ n ih => exact val_expandShrLoansStep_map_taintAbsOf_n2 ids b As _ _ ih w

private theorem initSymWrapITree_taintAbsIds_n2 {E : Effect} (ids : List LLBCSharp.AbsId) (b : Bool)
    (fd : LLBCSharp.FunDecl) (paramVals : List LLBCSharp.Val) (Ω₀ : LLBCSharp.State)
    (e_body : LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :
    LLBCSharp.initSymWrapITree fd ((taintAbsIds ids b Ω₀).abs.map LLBCSharp.RegionAbs.absId)
        paramVals (taintAbsIds ids b Ω₀).abs e_body =
      LLBCSharp.initSymWrapITree fd (Ω₀.abs.map LLBCSharp.RegionAbs.absId) paramVals Ω₀.abs e_body := by
  cases b
  · rfl
  · funext argVals
    have hfold : ∀ (l : List (LLBCSharp.Val × LLBCSharp.DataVal))
        (k : LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)),
        l.foldr (fun x acc =>
          LLBCSharp.bindValSymsValITree (x.1.expandShrLoans (Ω₀.abs.map (taintAbsOf ids true))) x.2 acc) k =
        l.foldr (fun x acc =>
          LLBCSharp.bindValSymsValITree (x.1.expandShrLoans Ω₀.abs) x.2 acc) k := by
      intro l k; induction l <;> simp [val_expandShrLoans_map_taintAbsOf_n2]
    dsimp only [LLBCSharp.initSymWrapITree, taintAbsIds_true]
    have hfind_st : ∀ (As : List LLBCSharp.RegionAbs) (aid : LLBCSharp.AbsId),
        ((As.map (taintAbsOf ids true)).find? (fun x => x.absId == aid)).any LLBCSharp.RegionAbs.isStatic =
          (As.find? (fun x => x.absId == aid)).any LLBCSharp.RegionAbs.isStatic := by
      intro As aid
      induction As with
      | nil => rfl
      | cons A As ih =>
        simp only [List.map_cons, List.find?_cons, taintAbsOf_absId]
        cases A.absId == aid
        · exact ih
        · simp [Option.any, taintAbsOf_isStatic]
    rw [List.map_map]
    have hids : ((fun x : LLBCSharp.RegionAbs => x.absId) ∘ taintAbsOf ids true) =
        LLBCSharp.RegionAbs.absId := funext fun A => taintAbsOf_absId ids true A
    rw [hids, hfold]
    simp only [hfind_st]

private theorem adaptFinalBacksNestedAux_taintAbsIds_n2 {E : Effect}
    (ids : List LLBCSharp.AbsId) (b : Bool) (fd : LLBCSharp.FunDecl) (Ω₁ : LLBCSharp.State)
    (rs : List LLBC.RegionVar) (absIds : List LLBCSharp.AbsId) (backs : List (LLBCSharp.BackClosure E)) :
    LLBCSharp.adaptFinalBacksNestedAux fd (taintAbsIds ids b Ω₁) rs absIds backs =
      LLBCSharp.adaptFinalBacksNestedAux fd Ω₁ rs absIds backs := by
  induction rs generalizing absIds backs with
  | nil => rfl
  | cons r rs ih =>
    have hperm : ∀ id_main mainIns,
        LLBCSharp.permMainNestedIn fd (taintAbsIds ids b Ω₁) id_main r mainIns =
          LLBCSharp.permMainNestedIn fd Ω₁ id_main r mainIns := by
      intro id_main mainIns
      simp only [LLBCSharp.permMainNestedIn, taintAbsIds_findAbs?]
      cases Ω₁.findAbs? id_main <;>
        simp [LLBCSharp.RegionAbs.loansMutData]
    cases absIds with
    | nil => rfl
    | cons id₀ ids' =>
      cases ids' with
      | nil =>
        cases backs with
        | nil => rfl
        | cons b₀ bs' =>
          cases bs' with
          | nil => simp [LLBCSharp.adaptFinalBacksNestedAux]
          | cons _ _ => rfl
      | cons id₁ ids'' =>
        cases backs with
        | nil => rfl
        | cons b₀ bs' =>
          cases bs' with
          | nil => rfl
          | cons b₁ bs'' =>
            dsimp only [LLBCSharp.adaptFinalBacksNestedAux]
            split
            · simp only [hperm, ih]
            · simp only [ih]

private theorem stateRelITree_cast_kr_n2 {E : Effect} {R : Type} {Ω₀ Ω₁ : LLBCSharp.State}
    {kr kr' kl : LLBCSharp.ContITree E R} (heq : kr' = kr)
    (h : LLBCSharp.StateRelITree Ω₀ Ω₁ kr kl) :
    LLBCSharp.StateRelITree Ω₀ Ω₁ kr' kl :=
  heq ▸ h

private theorem finalContNestedITree_taintAbsIds_n2 {E : Effect}
    (ids : List LLBCSharp.AbsId) (b : Bool) (fd : LLBCSharp.FunDecl) (Ω₀ Ω₁ : LLBCSharp.State) :
    LLBCSharp.finalContNestedITree (E := E) fd
        (((taintAbsIds ids b Ω₀).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
        (taintAbsIds ids b Ω₁) =
      LLBCSharp.finalContNestedITree (E := E) fd
        ((Ω₀.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId) Ω₁ := by
  have hids : ((taintAbsIds ids b Ω₀).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId =
      (Ω₀.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId := by
    cases b
    · rfl
    · simp [taintAbsIds_true, List.filter_map, List.map_map, Function.comp_def,
        taintAbsOf_isStatic, taintAbsOf_absId]
  rw [hids]
  funext ρ
  simp only [LLBCSharp.finalContNestedITree, LLBCSharp.adaptFinalBacksNested,
    adaptFinalBacksNestedAux_taintAbsIds_n2]

private theorem finalContNestedPanicITree_taintAbsIds_n2 {E : Effect}
    (ids : List LLBCSharp.AbsId) (b : Bool) (fd : LLBCSharp.FunDecl) (Ω₀ Ω₁ : LLBCSharp.State) :
    LLBCSharp.finalContNestedPanicITree (E := E) fd
        (((taintAbsIds ids b Ω₀).abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
        (taintAbsIds ids b Ω₁) =
      LLBCSharp.finalContNestedPanicITree (E := E) fd
        ((Ω₀.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId) Ω₁ := by
  simp only [nonStaticAbsIds_taintAbsIds, finalContNestedPanicITree_taintAbsIds_right]

def finalPanicSymRelOfNested2 {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁_p : GState} :
    FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p → StateRelGen gfd.tyParams Ω' Ω₁_p
  | .mk (hrel := hrel) .. => hrel

/-- Return values and projection maps of `FinalSymGen` avoid loans in the image of `outerLoanOf`. -/
def FinalSymGen.noOuterLoanRet (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ Ω' Ω₁ : GState} :
    FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁ → Prop
  | .mk (v_out := v_out) (A_out := A_out) (P_out := P_out) (M_out := M_out) .. =>
    ∀ σ ℓ, GVal.containsLoan ℓ v_out = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ →
      outerLoanOf σ ≠ ℓ

/-- Exit-branch concrete validity conditions for Stage 1b 2-tier nested `tvar` lowering. -/
def GenDerivNested2ExitValid {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hret : p.1 = .ret),
    let w := pickFinalRet finalHint hexit hp hret
    finMainImpIds w.2 = initMainImpIds hinit ∧
    (finalSymRelOf w.2).validNested2 gfd.tyParams θ ∧
    w.2.noOuterLoanRet outerLoanOf

/-- Panic-exit concrete validity conditions for Stage 1b 2-tier nested `tvar` lowering. -/
def GenDerivNested2PanicExitValid {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hpan : p.1 = .panic),
    let wp := pickFinalPanic finalPanicHint hexit hp hpan
    finPanicMainImpIds wp.2 = initMainImpIds hinit ∧
    (finalPanicSymRelOfNested2 wp.2).validNested2 gfd.tyParams θ ∧
    (∀ ρ ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegions,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysPanicFor ρ = [])

/-- Synthesize Stage 1b exit continuations for 2-tier nested `tvar` lowering. -/
noncomputable def synthExitContsNested2 {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hexit : ∀ p ∈ S,
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      (∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
    (finalPanicHint : FinalPanicHint gfd absIds A_ext P_ext M_ext Ω₀ := fun _ => none) :
    List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let Ω₀_c := substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀
  let allAbsIds_c := (Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId
  S.attach.map fun ⟨p, hp⟩ =>
    match h : p.1 with
    | .ret =>
      let w := pickFinalRet finalHint hexit hp h
      synthStateRelGenITreeNested2 outerLoanOf gfd.tyParams θ (finalSymRelOf w.2)
        (LLBCSharp.finalContNestedITree fd allAbsIds_c
          (substGStateNested2 outerLoanOf gfd.tyParams θ w.1))
    | .panic =>
      let wp := pickFinalPanic finalPanicHint hexit hp h
      synthStateRelGenITreeNested2 outerLoanOf gfd.tyParams θ (finalPanicSymRelOfNested2 wp.2)
        (LLBCSharp.finalContNestedPanicITree fd allAbsIds_c
          (substGStateNested2 outerLoanOf gfd.tyParams θ wp.1))
    | _ => fun _ => ITree.ub

/-- Synthesize the concrete ITree function semantics `FnSem E` for `(gfd, θ)` under
    Stage 1b 2-tier nested `tvar` lowering. -/
noncomputable def synthGenFnSemNested2 {E : Effect} {gprog : GProg} {gexterns : List GFunSig}
    {gfd : GFunDecl}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none) :
    LLBCSharp.FnSem E :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let Ω₀_c := substGStateNested2 outerLoanOf gfd.tyParams θ d.Ω₀Of
  let K_exit := synthExitContsNested2 outerLoanOf finalHint θ d.hexitOf finalPanicHint
  let e_body := synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ d.hevalOf K_exit
  LLBCSharp.initSymWrapITree fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId)
    (d.paramValsOf.map (substGValNested2 outerLoanOf θ)) Ω₀_c.abs e_body

private theorem finalSymGen_substNested2_of_noOuterLoan
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (hinj : Function.Injective outerLoanOf)
    {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ Ω' Ω₁ : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hfin : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁)
    {θ : TySubst} (hwf : FunDeclNested2SubstWF gfd θ)
    (hmimp_eq : finMainImpIds hfin = initMainImpIds hinit)
    (hdisj₀ : ExplicitLoansDisjoint outerLoanOf Ω₀)
    (hdisj' : ExplicitLoansDisjoint outerLoanOf Ω')
    (hnr : hfin.noOuterLoanRet outerLoanOf)
    (hΩ₀_eq : taintAbsIds (List.map LLBCSharp.RegionAbs.absId
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀) =
      taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀))
    (hΩ'_eq : taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω') =
      taintAbsIds (List.map LLBCSharp.RegionAbs.absId
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω'))
    (hΩ₁_eq : taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₁) =
      taintAbsIds (List.map LLBCSharp.RegionAbs.absId
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₁)) :
    LLBCSharp.FinalSym (substGFunDecl θ gfd).toSymbolicFunDecl
      (nested2AbsIds gfd θ absIds (initMainImpIds hinit))
      (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext)
      (taintAbsIds (List.map LLBCSharp.RegionAbs.absId
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀))
      (taintAbsIds (List.map LLBCSharp.RegionAbs.absId
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω'))
    (taintAbsIds (List.map LLBCSharp.RegionAbs.absId
      (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
      (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₁)) := by
  have hres := finalSymGen_substNested2 outerLoanOf hinj hinit hfin hwf hmimp_eq hdisj₀ hdisj'
    (by cases hfin; exact fun σ ℓ h => hnr σ ℓ h)
  have hfin_s := hres.2
  rw [← hres.1, hΩ₁_eq, hΩ'_eq, ← hΩ₀_eq] at hfin_s
  exact hfin_s

private theorem finalSymGenPanic_substNested2_taint
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ Ω' Ω₁_p : GState}
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hfin : FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁_p)
    {θ : TySubst} (hwf : FunDeclNested2SubstWF gfd θ)
    (hmimp_eq : finPanicMainImpIds hfin = initMainImpIds hinit)
    (hrem_panic : ∀ ρ ∈ (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegions,
      (substGFunDecl θ gfd).toSymbolicFunDecl.remSlotTysPanicFor ρ = [])
    (hΩ₀_eq : taintAbsIds (List.map LLBCSharp.RegionAbs.absId
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀) =
      taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀))
    (hΩ'_eq : taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω') =
      taintAbsIds (List.map LLBCSharp.RegionAbs.absId
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω'))
    (hΩ₁_eq : taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₁_p) =
      taintAbsIds (List.map LLBCSharp.RegionAbs.absId
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₁_p)) :
    LLBCSharp.FinalSymPanic (substGFunDecl θ gfd).toSymbolicFunDecl
      (nested2AbsIds gfd θ absIds (initMainImpIds hinit))
      (lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext)
      (taintAbsIds (List.map LLBCSharp.RegionAbs.absId
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀))
      (taintAbsIds (List.map LLBCSharp.RegionAbs.absId
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω'))
      (taintAbsIds (List.map LLBCSharp.RegionAbs.absId
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀).abs) true
        (substGStateNested2 outerLoanOf gfd.tyParams θ Ω₁_p)) := by
  have hres := finalSymGenPanic_substNested2 outerLoanOf hinit hfin hwf hmimp_eq hrem_panic
  have hfin_s := hres.2
  rw [← hres.1, hΩ₁_eq, hΩ'_eq, ← hΩ₀_eq] at hfin_s
  exact hfin_s

/-- Top-level Stage 1b `BorrowChecksSemNested` theorem for 2-tier nested `&mut` inside `T`. -/
theorem borrowChecksSemNested_of_genDeriv_nested2_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hinj : Function.Injective outerLoanOf)
    (hwf : FunDeclNested2SubstWF gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hdisj₀ : ExplicitLoansDisjoint outerLoanOf d.Ω₀Of)
    (hvalid : d.hevalOf.validNested2 outerLoanOf reorgHint relHint θ)
    (hexit_v : GenDerivNested2ExitValid outerLoanOf finalHint θ d.hinitOf d.hexitOf)
    (hfreshExtStatic : ∀ σ ℓ, ((d.A_extOf LLBCSharp.staticRegion).1.any (GVal.containsLoan ℓ)) = true →
      outerLoanOf σ ≠ ℓ := by
      intro _ _ hc
      dsimp only [GenDeriv.A_extOf] at hc
      (conv at hc => lhs; whnf)
      cases hc)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivNested2PanicExitValid finalPanicHint θ d.hinitOf d.hexitOf := by
      intro p hp hpan
      dsimp only [GenDeriv.SOf] at hp hpan
      (conv at hp => arg 1; whnf)
      simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
      first | (subst hp; cases hpan) | (rcases hp with rfl | rfl <;> cases hpan)) :
    LLBCSharp.BorrowChecksSemNested prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemNested2 outerLoanOf reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) := by
  have hwf_copy := hwf
  obtain ⟨hval, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, hout_imp, _⟩ := hwf_copy
  rcases d with ⟨hinit, heval, hexit⟩
  rename_i absIds A_ext P_ext M_ext paramVals Ω₀ S
  dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf,
    GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf, GenDeriv.hinitOf,
    GenDeriv.hevalOf, GenDeriv.hexitOf] at finalHint finalPanicHint hdisj₀ hvalid hexit_v hexit_panic_v hfreshExtStatic ⊢
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let absIds_c := nested2AbsIds gfd θ absIds (initMainImpIds hinit)
  let A_ext_c := lowerNested2MainMap outerLoanOf gfd.tyParams θ A_ext M_ext
  let paramVals_c := paramVals.map (substGValNested2 outerLoanOf θ)
  let Ω₀_c := substGStateNested2 outerLoanOf gfd.tyParams θ Ω₀
  let ids := Ω₀_c.abs.map LLBCSharp.RegionAbs.absId
  let Ω₀_t := taintAbsIds ids true Ω₀_c
  let S_t := S.map fun p => (p.1, taintAbsIds ids true (substGStateNested2 outerLoanOf gfd.tyParams θ p.2))
  let K_c : List (LLBCSharp.ContITree E (LLBCSharp.FnOutcome E)) :=
    synthExitContsNested2 outerLoanOf finalHint θ hexit finalPanicHint
  let e_body := synthSymEvalStmtGenITreeNested2 outerLoanOf reorgHint relHint prog fnEnv θ heval K_c
  have hlenK : K_c.length = S.length := by simp [K_c, synthExitContsNested2]
  have hlen_c : S_t.length = K_c.length := by simp [S_t, hlenK]
  have hΩ₀_eq : Ω₀_t = taintAllNoPureShr true Ω₀_c :=
    taintAbsIds_eq_taintAllNoPureShr_of_subset (ids := ids) (b := true) (Ω := Ω₀_c)
      (fun A hA => List.mem_map_of_mem hA)
  have hinit_raw := initSymGen_substNested2 outerLoanOf hinj hinit hwf hdisj₀ hfreshExtStatic
  have hinit_c : LLBCSharp.InitSym fd absIds_c A_ext_c paramVals_c Ω₀_t := hΩ₀_eq ▸ hinit_raw
  have hvs₀ := initSymGen_validAbsShapeNested2 hinit hwf
  have hnodup₀ := initSymGen_implicitProjSymsNodup hinit hout_imp
  have heval_c : LLBCSharp.SymEvalStmtITree prog fnEnv Ω₀_t fd.body S_t K_c e_body :=
    symEvalStmtGen_substNested2 outerLoanOf hinj reorgHint relHint prog fnEnv θ hval ids
      heval K_c hlenK hvalid hvs₀ hdisj₀ hnodup₀
  have hinv_S := symEvalStmtGen_preserves_invariants_n2 outerLoanOf reorgHint relHint θ
    heval hvalid hvs₀ hdisj₀ hnodup₀
  refine ⟨absIds_c, A_ext_c, paramVals_c, Ω₀_t, S_t, K_c, e_body,
    hinit_c, heval_c, hlen_c, hwf.regionsStaticWF, ?_, ?_⟩
  · intro args
    exact congrFun (initSymWrapITree_taintAbsIds_n2 ids true fd paramVals_c Ω₀_c e_body).symm
      (LLBCSharp.toDataTuple (fd.params.map Prod.snd) args)
  · intro i hi
    have hi_S : i < S.length := by simpa [S_t] using hi
    have hS_get : S_t[i]'hi =
        ((S[i]'hi_S).1, taintAbsIds ids true (substGStateNested2 outerLoanOf gfd.tyParams θ (S[i]'hi_S).2)) := by
      simp [S_t]
    rcases hexit (S[i]'hi_S) (List.getElem_mem hi_S) with ⟨_, hpan, _⟩ | ⟨_, hret, _⟩
    · left
      let wp := pickFinalPanic finalPanicHint hexit (List.getElem_mem hi_S) hpan
      have hv_pan := hexit_panic_v (S[i]'hi_S) (List.getElem_mem hi_S) hpan
      have hinv_exit := hinv_S (S[i]'hi_S) (List.getElem_mem hi_S)
      have hinv_fin := stateRelGen_preserves_invariants_n2 (finalPanicSymRelOfNested2 wp.2) hv_pan.2.1
        hinv_exit.1 hinv_exit.2.1 hinv_exit.2.2.1
      have hΩ'_eq : taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ (S[i]'hi_S).2) =
          taintAbsIds ids true (substGStateNested2 outerLoanOf gfd.tyParams θ (S[i]'hi_S).2) := by
        symm
        apply taintAbsIds_eq_taintAllNoPureShr_of_subset
        intro A hA
        have hid : A.absId ∈ (substGStateNested2 outerLoanOf gfd.tyParams θ (S[i]'hi_S).2).abs.map
            LLBCSharp.RegionAbs.absId := List.mem_map_of_mem hA
        simpa [ids, hinv_exit.2.2.2] using hid
      have hΩ₁_eq : taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ wp.1) =
          taintAbsIds ids true (substGStateNested2 outerLoanOf gfd.tyParams θ wp.1) := by
        symm
        apply taintAbsIds_eq_taintAllNoPureShr_of_subset
        intro A hA
        have hid : A.absId ∈ (substGStateNested2 outerLoanOf gfd.tyParams θ wp.1).abs.map
            LLBCSharp.RegionAbs.absId := List.mem_map_of_mem hA
        rw [hinv_fin.2.2.2, hinv_exit.2.2.2] at hid
        exact hid
      have hfin_p := finalSymGenPanic_substNested2_taint outerLoanOf hinit wp.2 hwf hv_pan.1
        hv_pan.2.2 hΩ₀_eq hΩ'_eq hΩ₁_eq
      obtain ⟨hsr_raw, hsr_ok⟩ := stateRelGen_substNested2_taintOk outerLoanOf hinj hval
        (finalPanicSymRelOfNested2 wp.2) hv_pan.2.1 hinv_exit.1 hinv_exit.2.1 hinv_exit.2.2.1
        (LLBCSharp.finalContNestedPanicITree (E := E) fd ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
          (substGStateNested2 outerLoanOf gfd.tyParams θ wp.1)) ids
      have hsr_taint := stateRelITree_cast_kr_n2
        (finalContNestedPanicITree_taintAbsIds_n2 (E := E) ids true fd Ω₀_c
          (substGStateNested2 outerLoanOf gfd.tyParams θ wp.1))
        (taintAbsIds_stateRelITree ids true hsr_ok)
      refine ⟨taintAbsIds ids true (substGStateNested2 outerLoanOf gfd.tyParams θ (S[i]'hi_S).2),
        taintAbsIds ids true (substGStateNested2 outerLoanOf gfd.tyParams θ wp.1), ?_, hfin_p, ?_⟩
      · rw [hS_get, hpan]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITreeNested2 outerLoanOf gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContNestedITree fd ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (substGStateNested2 outerLoanOf gfd.tyParams θ w.1))
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITreeNested2 outerLoanOf gfd.tyParams θ (finalPanicSymRelOfNested2 wp.2)
                (LLBCSharp.finalContNestedPanicITree fd ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (substGStateNested2 outerLoanOf gfd.tyParams θ wp.1))
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · next hret' => cases hpan.symm.trans hret'
        · exact hsr_taint
        · next _ hne => exact absurd hpan hne
    · right
      let w := pickFinalRet finalHint hexit (List.getElem_mem hi_S) hret
      have hv_ex := hexit_v (S[i]'hi_S) (List.getElem_mem hi_S) hret
      have hinv_exit := hinv_S (S[i]'hi_S) (List.getElem_mem hi_S)
      have hinv_fin := stateRelGen_preserves_invariants_n2 (finalSymRelOf w.2) hv_ex.2.1
        hinv_exit.1 hinv_exit.2.1 hinv_exit.2.2.1
      have hΩ'_eq : taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ (S[i]'hi_S).2) =
          taintAbsIds ids true (substGStateNested2 outerLoanOf gfd.tyParams θ (S[i]'hi_S).2) := by
        symm
        apply taintAbsIds_eq_taintAllNoPureShr_of_subset
        intro A hA
        have hid : A.absId ∈ (substGStateNested2 outerLoanOf gfd.tyParams θ (S[i]'hi_S).2).abs.map
            LLBCSharp.RegionAbs.absId := List.mem_map_of_mem hA
        simpa [ids, hinv_exit.2.2.2] using hid
      have hΩ₁_eq : taintAllNoPureShr true (substGStateNested2 outerLoanOf gfd.tyParams θ w.1) =
          taintAbsIds ids true (substGStateNested2 outerLoanOf gfd.tyParams θ w.1) := by
        symm
        apply taintAbsIds_eq_taintAllNoPureShr_of_subset
        intro A hA
        have hid : A.absId ∈ (substGStateNested2 outerLoanOf gfd.tyParams θ w.1).abs.map
            LLBCSharp.RegionAbs.absId := List.mem_map_of_mem hA
        rw [hinv_fin.2.2.2, hinv_exit.2.2.2] at hid
        exact hid
      have hfin_raw := finalSymGen_substNested2_of_noOuterLoan outerLoanOf hinj hinit w.2 hwf hv_ex.1
        hdisj₀ hinv_exit.2.1 hv_ex.2.2 hΩ₀_eq hΩ'_eq hΩ₁_eq
      obtain ⟨hsr_raw, hsr_ok⟩ := stateRelGen_substNested2_taintOk outerLoanOf hinj hval
        (finalSymRelOf w.2) hv_ex.2.1 hinv_exit.1 hinv_exit.2.1 hinv_exit.2.2.1
        (LLBCSharp.finalContNestedITree (E := E) fd ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
          (substGStateNested2 outerLoanOf gfd.tyParams θ w.1)) ids
      have hsr_taint := stateRelITree_cast_kr_n2
        (finalContNestedITree_taintAbsIds_n2 (E := E) ids true fd Ω₀_c
          (substGStateNested2 outerLoanOf gfd.tyParams θ w.1))
        (taintAbsIds_stateRelITree ids true hsr_ok)
      refine ⟨taintAbsIds ids true (substGStateNested2 outerLoanOf gfd.tyParams θ (S[i]'hi_S).2),
        taintAbsIds ids true (substGStateNested2 outerLoanOf gfd.tyParams θ w.1), ?_, hfin_raw, ?_⟩
      · rw [hS_get, hret]
      · have hk0 : K_c[i]'(by omega) = (S.attach.map fun ⟨p, hp⟩ =>
            match h : p.1 with
            | .ret =>
              let w := pickFinalRet finalHint hexit hp h
              synthStateRelGenITreeNested2 outerLoanOf gfd.tyParams θ (finalSymRelOf w.2)
                (LLBCSharp.finalContNestedITree fd ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (substGStateNested2 outerLoanOf gfd.tyParams θ w.1))
            | .panic =>
              let wp := pickFinalPanic finalPanicHint hexit hp h
              synthStateRelGenITreeNested2 outerLoanOf gfd.tyParams θ (finalPanicSymRelOfNested2 wp.2)
                (LLBCSharp.finalContNestedPanicITree fd ((Ω₀_c.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId)
                  (substGStateNested2 outerLoanOf gfd.tyParams θ wp.1))
            | _ => fun _ => ITree.ub)[i]'(by simp [hi_S]) := rfl
        rw [hk0, List.getElem_map, List.getElem_attach]
        dsimp only
        split
        · exact hsr_taint
        · next hpan' => cases hret.symm.trans hpan'
        · next hne _ => exact absurd hret hne

/-- Top-level `BorrowChecksSafeNested` theorem for Stage 1b 2-tier nested `&mut` inside `T`. -/
theorem borrowChecksSafeNested_of_genDeriv_nested2_with {E : Effect}
    {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hinj : Function.Injective outerLoanOf)
    (hwf : FunDeclNested2SubstWF gfd θ)
    (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of)
    (hdisj₀ : ExplicitLoansDisjoint outerLoanOf d.Ω₀Of)
    (hvalid : d.hevalOf.validNested2 outerLoanOf reorgHint relHint θ)
    (hexit_v : GenDerivNested2ExitValid outerLoanOf finalHint θ d.hinitOf d.hexitOf)
    (hfreshExtStatic : ∀ σ ℓ, ((d.A_extOf LLBCSharp.staticRegion).1.any (GVal.containsLoan ℓ)) = true →
      outerLoanOf σ ≠ ℓ := by
      intro _ _ hc
      dsimp only [GenDeriv.A_extOf] at hc
      (conv at hc => lhs; whnf)
      cases hc)
    (finalPanicHint : FinalPanicHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of := fun _ => none)
    (hexit_panic_v : GenDerivNested2PanicExitValid finalPanicHint θ d.hinitOf d.hexitOf := by
      intro p hp hpan
      dsimp only [GenDeriv.SOf] at hp hpan
      (conv at hp => arg 1; whnf)
      simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hp
      first | (subst hp; cases hpan) | (rcases hp with rfl | rfl <;> cases hpan)) :
    BorrowChecksSafeNested prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemNested2 outerLoanOf reorgHint relHint prog fnEnv θ d finalHint finalPanicHint) :=
  borrowChecksSafeNested_of_nested_compiled
    (borrowChecksSemNested_of_genDeriv_nested2_with outerLoanOf reorgHint relHint prog fnEnv θ
      hinj hwf d finalHint hdisj₀ hvalid hexit_v hfreshExtStatic finalPanicHint hexit_panic_v)

end Nested2Top

end LeanDev.LLBCSharp.Generic
