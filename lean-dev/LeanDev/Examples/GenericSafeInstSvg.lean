import LeanDev.LLBCSharp.Generic.SubstTopNestedCall
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.GenericSafeAdequacyMutex

/-!
# Closed Unconditional Stage 3 Adequacy for `swap_via_guards<'0, T>` (`Examples/GenericSafeInstSvg.lean`)

Instantiates the single-pass generic borrow-checking derivation `swapViaGuardsGenDeriv`
via `borrowChecksSafeNested_of_genDeriv_flat_with` for:
1. `swap_via_guards_int_adequate` (`Int`)
2. `swap_via_guards_cell_adequate` (`Cell<Int>`)
3. `swap_via_guards_mutex_adequate` (`Mutex<Int>`)
-/

namespace LeanDev.LLBC.GenericSafe

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic
open LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.CellLib
open LeanDev.LLBC.MutexGuardLib
open LeanDev.LLBC.MemSwapLib
open LeanDev.LLBC.GenericSafeExterns
open LeanDev.LLBC.GenericSafeCallersMutex
open LeanDev.LLBC.GenericSafeAdequacyMutex

/-! ## Section 1: Parametric `swap_via_guards<'0, T>` Instantiation (`BorrowChecksSem`) -/

section ParametricInst

def svgBaseProg (externs : List (ExternFunNested SpecE)) : LLBCSharp.Prog :=
  externs.map (·.toSymbolicStub)

noncomputable def svgExtFnEnv (externs : List (ExternFunNested SpecE)) : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv (externs.map fun ef => (ef.sig.name, ef.fSem)) (fun _ => none)

noncomputable def svgSynthFnSem (τ : LLBC.Ty) (externs : List (ExternFunNested SpecE)) :
    LLBCSharp.FnSem SpecE :=
  synthGenFnSemFlat svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
    (fun _ => τ) swapViaGuardsGenDeriv svgFinalHint

private theorem swapViaGuards_flatSubstWF (τ : LLBC.Ty)
    (hval : ValidTySubst swapViaGuardsGenDecl.tyParams swapViaGuardsGenDecl.regions (fun _ => τ)) :
    FunDeclFlatSubstWF swapViaGuardsGenDecl (fun _ => τ) := by
  refine ⟨hval, by decide, ?_, ?_, ?_, ?_, ?_,
    swapViaGuardsGenDecl_tvarIn_params, swapViaGuardsGenDecl_tvarIn_ret,
    swapViaGuardsGenDecl_explicitRegsIn_params, swapViaGuardsGenDecl_explicitRegsIn_ret,
    swapViaGuards_noMutAroundBorrows_params _, swapViaGuards_noMutAroundBorrows_ret _,
    swapViaGuardsGenDecl_adtTyArgsNoBorrows_params, swapViaGuardsGenDecl_adtTyArgsNoBorrows_ret,
    rfl, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · intro tp htp hnb'; simp only [swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb'
  · intro tp htp _; simp only [swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; rfl
  · intro tp htp r_tp hr; simp only [swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hr
  · intro tp htp tp' htp' hne _; simp only [swapViaGuardsGenDecl, List.mem_singleton] at htp htp'; subst htp htp'; exact absurd rfl hne
  · intro tp htp hnb'; simp only [swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb'
  · intro tp htp hnb'; simp only [swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb'

private def releaseNoShr {tps : List TyParamDecl} :
    ∀ {Ω₀ Ω₁ : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω₀ vs Ω₁ rels → Bool
  | _, _, _, _, .nil _ => true
  | _, _, _, _, .plain _ hrest => releaseNoShr hrest
  | _, _, _, _, .sharedBorrow _ _ => false
  | _, _, _, _, .mutBorrow _ _ _ _ _ _ _ hrest => releaseNoShr hrest
  | _, _, _, _, .mutBorrowPending _ _ _ _ _ _ hrest => releaseNoShr hrest

private theorem lowerReleaseValsAux_shrPairs_nil {tps : List TyParamDecl} (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState} {vs : List GVal}
      {rels : List (LLBCSharp.Unnamed × GVal)} (h : ReleaseAbsValsGen tps Ω₀ vs Ω₁ rels),
      releaseNoShr h = true →
      ∀ (Ω_c : LLBCSharp.State), (lowerReleaseValsAux θ Ω_c h).2.2.1 = [] := by
  intro Ω₀ Ω₁ vs rels h hn Ω_c
  induction h generalizing Ω_c with
  | nil _ => rfl
  | plain _ hrest ih => exact ih hn Ω_c
  | sharedBorrow _ _ => cases hn
  | mutBorrow _ _ _ _ _ _ _ hrest ih => exact ih hn _
  | mutBorrowPending _ _ _ _ _ _ hrest ih =>
    dsimp only [lowerReleaseValsAux]
    split <;> exact ih hn _

private def reorgNoSplitNoShr {tps : List TyParamDecl} :
    ∀ {Ω₀ Ω₁ : GState}, ReorgGen tps Ω₀ Ω₁ → Bool
  | _, _, .refl _ => true
  | _, _, .trans h₀₁ h₁₂ => reorgNoSplitNoShr h₀₁ && reorgNoSplitNoShr h₁₂
  | _, _, .endMutBorrow .. => true
  | _, _, .endShrBorrow .. => true
  | _, _, .endSharedLoan .. => true
  | _, _, .activateReserved .. => true
  | _, _, .dropStaticMut .. => true
  | _, _, .dropStaticLoanMut .. => true
  | _, _, .dropStaticLoanShr .. => false
  | _, _, .freezeStatic .. => true
  | _, _, .clearStaticAbs .. => true
  | _, _, .endAbstraction _ _ _ _ _ hrel .. => releaseNoShr hrel
  | _, _, .endAbstractionNested _ _ _ _ hrel .. => releaseNoShr hrel
  | _, _, .splitPendingMutBorrow .. => false

private theorem reorgGen_valid_of_noSplitNoShr {tps : List TyParamDecl} (θ : TySubst) :
    ∀ {Ω₀ Ω₁ : GState} (h : ReorgGen tps Ω₀ Ω₁),
      reorgNoSplitNoShr h = true →
      h.noSplitPending ∧ h.shrReleasesOk tps θ := by
  intro Ω₀ Ω₁ h hn
  induction h with
  | refl _ => exact ⟨trivial, trivial⟩
  | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
    simp only [reorgNoSplitNoShr, Bool.and_eq_true] at hn
    exact ⟨⟨(ih₀₁ hn.1).1, (ih₁₂ hn.2).1⟩, ⟨(ih₀₁ hn.1).2, (ih₁₂ hn.2).2⟩⟩
  | endMutBorrow | endShrBorrow | endSharedLoan | activateReserved
  | dropStaticMut | dropStaticLoanMut | freezeStatic | clearStaticAbs =>
    exact ⟨trivial, trivial⟩
  | endAbstraction _ _ _ _ _ hrel =>
    dsimp only [reorgNoSplitNoShr] at hn
    refine ⟨trivial, fun _ => ?_⟩
    dsimp only
    rw [lowerReleaseValsAux_shrPairs_nil θ hrel hn _]; rfl
  | endAbstractionNested _ _ _ _ hrel =>
    dsimp only [reorgNoSplitNoShr] at hn
    refine ⟨trivial, fun _ => ?_⟩
    dsimp only
    rw [lowerReleaseValsAux_shrPairs_nil θ hrel hn _]; rfl
  | splitPendingMutBorrow | dropStaticLoanShr => cases hn

private theorem svg_reorgAB_ok (τ : LLBC.Ty) :
    svg_reorgAB.noSplitPending ∧ svg_reorgAB.shrReleasesOk swapViaGuardsGenDecl.tyParams (fun _ => τ) :=
  reorgGen_valid_of_noSplitNoShr (fun _ => τ) svg_reorgAB rfl

private theorem svg_reorgC_ok (τ : LLBC.Ty) :
    svg_reorgC.noSplitPending ∧ svg_reorgC.shrReleasesOk swapViaGuardsGenDecl.tyParams (fun _ => τ) :=
  reorgGen_valid_of_noSplitNoShr (fun _ => τ) svg_reorgC rfl

private theorem svg_reorg_post_ok (τ : LLBC.Ty) :
    svg_reorg_post.noSplitPending ∧ svg_reorg_post.shrReleasesOk swapViaGuardsGenDecl.tyParams (fun _ => τ) :=
  reorgGen_valid_of_noSplitNoShr (fun _ => τ) svg_reorg_post rfl

private theorem svg_rel_final_valid (τ : LLBC.Ty) :
    (finalSymRelOf svgFinal).validForConcrete false (fun _ => 0)
      swapViaGuardsGenDecl.tyParams swapViaGuardsGenDecl.regions (fun _ => τ) := by
  repeat' (first | exact trivial | constructor | (conv => whnf))

private def stateRelSimpleOk {tps : List TyParamDecl} :
    ∀ {Ω_l Ω_r : GState}, StateRelGen tps Ω_l Ω_r → Bool
  | _, _, .refl _ => true
  | _, _, .trans h₀₁ h₁₂ => stateRelSimpleOk h₀₁ && stateRelSimpleOk h₁₂
  | _, _, .toSymbolic .. => true
  | _, _, .moveValue .. => true
  | _, _, .toAbs (As := As) .. => As.isEmpty
  | _, _, .absPerm .. => true
  | _, _, .absClearValue .. => true
  | _, _, .absTaintNoPureShr .. => true
  | _, _, _ => false

private theorem stateRelGen_validForConcrete_of_simple {tps : List TyParamDecl}
    (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {Ω_l Ω_r : GState} (h : StateRelGen tps Ω_l Ω_r),
      stateRelSimpleOk h = true →
      h.validForConcrete false (fun _ => 0) tps fnRegs θ
  | _, _, .refl _, _
  | _, _, .toSymbolic .., _
  | _, _, .moveValue .., _
  | _, _, .absPerm .., _
  | _, _, .absClearValue .., _
  | _, _, .absTaintNoPureShr .., _ => trivial
  | _, _, .trans h₀₁ h₁₂, hs => by
    simp only [stateRelSimpleOk, Bool.and_eq_true] at hs
    exact ⟨stateRelGen_validForConcrete_of_simple fnRegs θ h₀₁ hs.1,
      stateRelGen_validForConcrete_of_simple fnRegs θ h₁₂ hs.2⟩
  | _, _, .toAbs (As := As) .., hs => by
    simp only [stateRelSimpleOk, List.isEmpty_iff] at hs
    subst hs
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | _, _, .toAbsSymB .., hs
  | _, _, .substSymBAt .., hs
  | _, _, .substLoan .., hs
  | _, _, .reborrowMutBorrow .., hs
  | _, _, .mergeAbs .., hs
  | _, _, .mergeAbsWaits .., hs
  | _, _, .mergeParentChildWaits .., hs
  | _, _, .dropStaticMut .., hs
  | _, _, .dropStaticLoanMut .., hs
  | _, _, .dropStaticLoanShr .., hs
  | _, _, .dropStaticShr .., hs
  | _, _, .clearStaticAbs .., hs
  | _, _, .introEmptyAbs .., hs => by cases hs

private theorem explicitRegScoped_svg (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false) (r : LLBC.RegionVar) :
    SubstInstSig.ExplicitRegScoped swapViaGuardsGenDecl.tyParams (fun _ => τ) r := by
  refine ⟨fun tp htp => ?_, fun tp htp => ?_⟩
  · simp only [swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; simp
  · simp only [swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp
    rw [allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ ht_hb]; simp

private theorem scopedReg_svg (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false) (r : LLBC.RegionVar) :
    SubstGInstSig.ScopedReg swapViaGuardsGenDecl.tyParams (fun _ => τ) r :=
  Or.inl (explicitRegScoped_svg τ ht_hb r)

private theorem substGVal_mInner_containsLoanShr (ℓ : LLBC.Loan) (σ : LLBCSharp.SymId) :
    (substGVal (fun _ => τ) (.sym σ (.adt (gMutexSpec (.tvar 0))))).containsLoanShr ℓ = false := by
  rfl

private theorem mutexSpec_hasBorrows_false (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false) :
    (toSymbolicTy (.adt (mutexSpec τ))).hasBorrows = false := by
  simp [toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows, ht_hb]

private theorem foldr_insert_get?_prop (f : GVal → LLBCSharp.Val)
    (P : LLBCSharp.Val → Prop) (env : List (LLBCSharp.Ident × GVal))
    (h : ∀ p ∈ env, P (f p.2)) :
    ∀ (id : LLBCSharp.Ident) (v : LLBCSharp.Val),
      Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
        (env.foldr (fun (kv : LLBCSharp.Ident × GVal) m =>
          Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) m kv.1 (f kv.2))
          (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF))) id = some v →
      P v := by
  induction env with
  | nil =>
    intro id v hv
    rw [List.foldr_nil] at hv
    erw [Iris.Std.LawfulPartialMap.get?_empty (M := LLBCSharp.StateF)] at hv
    cases hv
  | cons hd tl ih =>
    intro id v hv
    rw [List.foldr_cons] at hv
    erw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)] at hv
    split at hv
    · injection hv with heq; rw [← heq]
      exact h hd List.mem_cons_self
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) id v hv

private theorem substGStateWith_get?_containsLoanShr_false (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (ℓ : LLBC.Loan)
    (h : ∀ p ∈ Ω.env, (substGValWith false (fun _ => 0) θ p.2).containsLoanShr ℓ = false) :
    ∀ id v, (substGStateWith false (fun _ => 0) tps θ Ω).get? id = some v →
      v.containsLoanShr ℓ = false := by
  intro id v hv
  exact foldr_insert_get?_prop (substGValWith false (fun _ => 0) θ)
    (fun val => val.containsLoanShr ℓ = false) Ω.env h id v hv

private theorem substGRegionAbsWith?_projs_empty {loanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst} {keptIds : List LLBCSharp.AbsId}
    {B : GRegionAbs} {C : LLBCSharp.RegionAbs}
    (hp : B.projs = [])
    (hsub : substGRegionAbsWith? false loanOf tps θ keptIds B = some C) :
    C.projs = [] ∧ C.vals = B.vals.map (substGValWith false loanOf θ) := by
  unfold substGRegionAbsWith? at hsub
  split at hsub
  · cases hsub
  · injection hsub with hC; rw [← hC]; simp [hp]

private theorem substGStateWith_abs_projs_empty (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (hprojs : ∀ B ∈ Ω.abs, B.projs = []) :
    ∀ C ∈ (substGStateWith false (fun _ => 0) tps θ Ω).abs, C.projs = [] := by
  intro C hC
  dsimp only [substGStateWith] at hC
  rw [List.mem_filterMap] at hC
  obtain ⟨B, hB, hsub⟩ := hC
  exact (substGRegionAbsWith?_projs_empty (hprojs B hB) hsub).1

private theorem svg_rel_exit_to_pre_valid (τ : LLBC.Ty) :
    svg_rel_exit_to_pre.validForConcrete false (fun _ => 0)
      swapViaGuardsGenDecl.tyParams swapViaGuardsGenDecl.regions (fun _ => τ) := by
  conv => whnf
  refine ⟨stateRelGen_validForConcrete_of_simple _ _ _ rfl, ?_⟩
  conv => whnf
  refine ⟨stateRelGen_validForConcrete_of_simple _ _ _ rfl, ?_⟩
  conv => whnf
  constructor
  · dsimp only [StateRelGen.validForConcrete, MergeConcreteValid]
    constructor
    · intro h; rcases h with h | h <;> cases h
    · right
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · intro r₁ hr₁ r₂ hr₂ hne
        change r₁ ∈ ([0, 0] : List LLBC.RegionVar) at hr₁
        change r₂ ∈ ([0, 0] : List LLBC.RegionVar) at hr₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
        rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl <;> exact absurd rfl hne
      · intro σ τ_p R hp; cases hp
      · intro h; cases h
      · conv => whnf
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro ℓ _ _ hls
          rcases hls with ⟨id, v, hget, hc⟩ | ⟨A, hA, hAls⟩
          · have hfalse : v.containsLoanShr ℓ = false :=
              substGStateWith_get?_containsLoanShr_false swapViaGuardsGenDecl.tyParams (fun _ => τ)
                _ ℓ (fun p hp => by
                  conv at hp => congr; · skip; · whnf
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
                id v hget
            exact absurd hc (by rw [hfalse]; decide)
          · simp only [State.removeAbs, List.mem_filter, bne_iff_ne, ne_eq] at hA
            have hA_in := hA.1.1
            have hne1 := hA.2
            have hne0 := hA.1.2
            dsimp only [substGStateWith] at hA_in
            rw [List.mem_filterMap] at hA_in
            obtain ⟨B, hB, hsub⟩ := hA_in
            conv at hB => congr; · skip; · whnf
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
            have hB_projs : B.projs = [] := by rcases hB with rfl | rfl | rfl <;> rfl
            have hv := (substGRegionAbsWith?_projs_empty hB_projs hsub).2
            have hAid : A.absId = B.absId := by
              unfold substGRegionAbsWith? at hsub; split at hsub
              · cases hsub
              · injection hsub with hAe; rw [← hAe]
            rcases hB with rfl | rfl | rfl
            · exact absurd hAid hne0
            · exact absurd hAid hne1
            · simp only [RegionAbs.containsLoanShr, hv, List.any_map] at hAls
              rw [List.any_eq_true] at hAls
              obtain ⟨v, hvB, hc⟩ := hAls
              conv at hvB => congr; · skip; · whnf
              simp only [List.mem_singleton] at hvB; subst hvB; cases hc
        · intro ℓ hm
          rcases hm with hm | hm | hm | hm <;> cases hm
        · intro ℓ hm
          rcases hm with hm | hm | hm | hm <;> cases hm
        · intro σ _ _ _ _ hp; cases hp
        · intro p hp; cases hp
        · rfl
        · rintro ℓ _ _ ⟨C, hC, hp⟩
          have hc_nil : C.projs = [] :=
            substGStateWith_abs_projs_empty swapViaGuardsGenDecl.tyParams (fun _ => τ) _
              (fun B hB => by
                conv at hB => congr; · skip; · whnf
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                rcases hB with rfl | rfl | rfl <;> rfl) C hC
          rw [hc_nil] at hp; cases hp
        · rintro ℓ _ _ ⟨C, hC, hp⟩
          have hc_nil : C.projs = [] :=
            substGStateWith_abs_projs_empty swapViaGuardsGenDecl.tyParams (fun _ => τ) _
              (fun B hB => by
                conv at hB => congr; · skip; · whnf
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                rcases hB with rfl | rfl | rfl <;> rfl) C hC
          rw [hc_nil] at hp; cases hp
        · intro h; cases h
        · intro h; cases h
        · intro h; cases h
  · dsimp only [StateRelGen.validForConcrete, MergeConcreteValid]
    constructor
    · intro h; rcases h with h | h <;> cases h
    · right
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · decide
      · decide
      · intro r₁ hr₁ r₂ hr₂ hne
        change r₁ ∈ ([0, 0] : List LLBC.RegionVar) at hr₁
        change r₂ ∈ ([0, 0] : List LLBC.RegionVar) at hr₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
        rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl <;> exact absurd rfl hne
      · intro σ τ_p R hp; cases hp
      · intro h; cases h
      · conv => whnf
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro ℓ _ _ hls
          rcases hls with ⟨id, v, hget, hc⟩ | ⟨A, hA, _⟩
          · have hfalse : v.containsLoanShr ℓ = false :=
              substGStateWith_get?_containsLoanShr_false swapViaGuardsGenDecl.tyParams (fun _ => τ)
                _ ℓ (fun p hp => by
                  conv at hp => congr; · skip; · whnf
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
                id v hget
            exact absurd hc (by rw [hfalse]; decide)
          · simp only [State.removeAbs, List.mem_filter, bne_iff_ne, ne_eq] at hA
            have hA_in := hA.1.1
            have hne1 := hA.2
            have hne0 := hA.1.2
            dsimp only [substGStateWith] at hA_in
            rw [List.mem_filterMap] at hA_in
            obtain ⟨B, hB, hsub⟩ := hA_in
            conv at hB => congr; · skip; · whnf
            simp only [List.mem_cons, List.filter_nil, List.append_eq,
              List.nil_append, List.not_mem_nil, or_false] at hB
            have hAid : A.absId = B.absId := by
              unfold substGRegionAbsWith? at hsub; split at hsub
              · cases hsub
              · injection hsub with hAe; rw [← hAe]
            rcases hB with rfl | rfl
            · exact absurd hAid hne1
            · exact absurd hAid hne0
        · intro ℓ hm
          rcases hm with hm | hm | hm | hm <;> cases hm
        · intro ℓ hm
          rcases hm with hm | hm | hm | hm <;> cases hm
        · intro σ _ _ _ _ hp; cases hp
        · intro p hp; cases hp
        · rfl
        · rintro ℓ _ _ ⟨C, hC, hp⟩
          have hc_nil : C.projs = [] :=
            substGStateWith_abs_projs_empty swapViaGuardsGenDecl.tyParams (fun _ => τ) _
              (fun B hB => by
                conv at hB => congr; · skip; · whnf
                simp only [List.mem_cons, List.filter_nil, List.append_eq,
                  List.nil_append, List.not_mem_nil, or_false] at hB
                rcases hB with rfl | rfl <;> rfl) C hC
          rw [hc_nil] at hp; cases hp
        · rintro ℓ _ _ ⟨C, hC, hp⟩
          have hc_nil : C.projs = [] :=
            substGStateWith_abs_projs_empty swapViaGuardsGenDecl.tyParams (fun _ => τ) _
              (fun B hB => by
                conv at hB => congr; · skip; · whnf
                simp only [List.mem_cons, List.filter_nil, List.append_eq,
                  List.nil_append, List.not_mem_nil, or_false] at hB
                rcases hB with rfl | rfl <;> rfl) C hC
          rw [hc_nil] at hp; cases hp
        · intro h; cases h
        · intro h; cases h
        · intro h; cases h

private theorem hasNestedMut_false_of_hasBorrows_false :
    ∀ τ : LLBCSharp.Ty, τ.hasBorrows = false → τ.hasNestedMut = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasNestedMut,
      hasNestedMut_false_of_hasBorrows_false τ₀ h.1,
      hasNestedMut_false_of_hasBorrows_false τ₁ h.2]
  | .unsafeCell τ, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact hasNestedMut_false_of_hasBorrows_false τ h
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h

private theorem noNestedMutInSum_of_hasBorrows_false :
    ∀ τ : LLBCSharp.Ty, τ.hasBorrows = false → τ.noNestedMutInSum = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noNestedMutInSum,
      noNestedMutInSum_of_hasBorrows_false τ₀ h.1,
      noNestedMutInSum_of_hasBorrows_false τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noNestedMutInSum,
      hasNestedMut_false_of_hasBorrows_false τ₀ h.1,
      hasNestedMut_false_of_hasBorrows_false τ₁ h.2,
      LeanDev.LLBC.UnsafeCellLib.hasMutBorrows_eq_false_of_hasBorrows_false h.1,
      LeanDev.LLBC.UnsafeCellLib.hasMutBorrows_eq_false_of_hasBorrows_false h.2]
  | .unsafeCell τ, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simp [LLBCSharp.Ty.noNestedMutInSum, hasNestedMut_false_of_hasBorrows_false τ h]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h

private theorem pickReorgBranch_singleton_ok {tps : List TyParamDecl} {reorgHint : ReorgHint tps}
    {θ : TySubst} {o : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState}
    {h : ReorgGen tps Ω₀ Ω₁} (hopt : reorgHint Ω₀ Ω₁ = some h)
    (hex : ∃ q' ∈ [(o, Ω₁)], (o, Ω₀).1 = q'.1 ∧ Nonempty (ReorgGen tps (o, Ω₀).2 q'.2))
    (hp : h.noSplitPending ∧ h.shrReleasesOk tps θ) :
    (pickReorgBranch reorgHint hex).2.2.noSplitPending ∧
    (pickReorgBranch reorgHint hex).2.2.shrReleasesOk tps θ := by
  have heq := pickReorgBranch_of_find_some
    (findReorgIdx?_cons_hit (p := (o, Ω₀)) (q := (o, Ω₁)) (qs := []) rfl hopt) hex
  generalize pickReorgBranch reorgHint hex = w at *
  subst heq
  exact hp

private theorem pickReorgBack_singleton_ok {tps : List TyParamDecl} {reorgHint : ReorgHint tps}
    {θ : TySubst} {o : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState}
    {h : ReorgGen tps Ω₀ Ω₁} (hopt : reorgHint Ω₀ Ω₁ = some h)
    (hex : ∃ p' ∈ [(o, Ω₀)], p'.1 = (o, Ω₁).1 ∧ Nonempty (ReorgGen tps p'.2 (o, Ω₁).2))
    (hp : h.noSplitPending ∧ h.shrReleasesOk tps θ) :
    (pickReorgBack reorgHint hex).2.2.2.noSplitPending ∧
    (pickReorgBack reorgHint hex).2.2.2.shrReleasesOk tps θ := by
  dsimp only [pickReorgBack]
  split
  · next hfind =>
    simp only [findReorgBack?, hopt, reduceDIte] at hfind
    cases hfind; exact hp
  · next hfind =>
    simp [findReorgBack?, hopt] at hfind

private theorem pickRelBranch_singleton_ok {tps : List TyParamDecl} {relHint : RelHint tps}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {o : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState}
    {h : StateRelGen tps Ω₀ Ω₁} (hopt : relHint Ω₀ Ω₁ = some h)
    (hex : ∃ q' ∈ [(o, Ω₁)], (o, Ω₀).1 = q'.1 ∧ Nonempty (StateRelGen tps (o, Ω₀).2 q'.2))
    (hp : h.validForConcrete false (fun _ => 0) tps fnRegs θ) :
    (pickRelBranch relHint hex).2.2.validForConcrete false (fun _ => 0) tps fnRegs θ := by
  have heq := pickRelBranch_of_find_some
    (findRelIdx?_cons_hit (p := (o, Ω₀)) (q := (o, Ω₁)) (qs := []) rfl hopt) hex
  generalize pickRelBranch relHint hex = w at *
  subst heq
  exact hp

private theorem pickRelBack_singleton_ok {tps : List TyParamDecl} {relHint : RelHint tps}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {o : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState}
    {h : StateRelGen tps Ω₀ Ω₁} (hopt : relHint Ω₀ Ω₁ = some h)
    (hex : ∃ p' ∈ [(o, Ω₀)], p'.1 = (o, Ω₁).1 ∧ Nonempty (StateRelGen tps p'.2 (o, Ω₁).2))
    (hp : h.validForConcrete false (fun _ => 0) tps fnRegs θ) :
    (pickRelBack relHint hex).2.2.2.validForConcrete false (fun _ => 0) tps fnRegs θ := by
  dsimp only [pickRelBack]
  split
  · next hfind =>
    simp only [findRelBack?, hopt, reduceDIte] at hfind
    cases hfind; exact hp
  · next hfind =>
    simp [findRelBack?, hopt] at hfind

private theorem nestedInner_nil_of_collect_nil {regions : List LLBC.RegionVar}
    {params : List (LLBC.Var × LLBCSharp.Ty)} {retTy : LLBCSharp.Ty}
    (hc : ∀ r ∈ regions, ((params.map Prod.snd).flatMap (LLBCSharp.Ty.collectNestedOuterRegions r) ++
      retTy.collectNestedOuterRegions r).eraseDups = []) :
    regions.filter (fun ρ => LLBCSharp.isNestedInnerRegion params retTy ρ) = [] ∧
    LLBCSharp.nestedInnerRegionsOf regions (params.map Prod.snd) retTy = [] := by
  refine ⟨?_, ?_⟩
  · rw [List.filter_eq_nil_iff]
    intro r hr
    have hhc := hc r hr
    rw [List.flatMap_map] at hhc
    simp [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, hhc]
  · dsimp only [LLBCSharp.nestedInnerRegionsOf]
    rw [List.filter_eq_nil_iff]
    intro r hr
    have hhc := hc r hr
    rw [List.flatMap_map] at hhc
    simp [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, List.flatMap_map, hhc]

private theorem callExpectedChildTys_mutexLock (τ : LLBC.Ty) :
    LLBCSharp.nestedInnerRegionsOf (mutexLockSigOf τ "mutex_lock").toSymbolicStub.regions
      ((mutexLockSigOf τ "mutex_lock").toSymbolicStub.params.map Prod.snd)
      (mutexLockSigOf τ "mutex_lock").toSymbolicStub.retTy = [] ∧
    (mutexLockSigOf τ "mutex_lock").toSymbolicStub.callExpectedChildTys = [[]] := by
  have hpair := nestedInner_nil_of_collect_nil
    (regions := (mutexLockSigOf τ "mutex_lock").toSymbolicStub.regions)
    (params := (mutexLockSigOf τ "mutex_lock").toSymbolicStub.params)
    (retTy := (mutexLockSigOf τ "mutex_lock").toSymbolicStub.retTy) (fun r hr => by
      simp only [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, List.mem_singleton] at hr; subst hr
      simp [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.collectNestedOuterRegions])
  refine ⟨hpair.2, ?_⟩
  have hni : (mutexLockSigOf τ "mutex_lock").toSymbolicStub.nestedInnerRegions = [] := hpair.1
  dsimp only [LLBCSharp.FunDecl.callExpectedChildTys]
  rw [hni]
  simp [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter]

private theorem callExpectedChildTys_guardDerefMut (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = false) :
    LLBCSharp.nestedInnerRegionsOf (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.regions
      ((guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.params.map Prod.snd)
      (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.retTy = [0] ∧
    (∀ c ∈ LLBCSharp.nestedInnerRegionsOf (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.regions
        ((guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.params.map Prod.snd)
        (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.retTy,
      SubstInstSig.noNestBeforeDirList c
        ((guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.params.map Prod.snd) = true) ∧
    (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.callExpectedChildTys = [[], [], []] := by
  have hni := nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr "guard_deref_mut"
  have hmg_hb := mutexGuardSpec_hasBorrows 0 τ
  have hmg_fm := mutexGuardSpec_flatMut 0 ht_hb
  have hmg_cr := mutexGuardSpec_containsRegion_self 0 τ
  refine ⟨hni, ?_, ?_⟩
  · intro c hc
    dsimp only [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub] at hni hc
    rw [hni, List.mem_singleton] at hc
    subst hc
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      SubstInstSig.noNestBeforeDirList, SubstInstSig.noNestBeforeDir]
  · dsimp only [LLBCSharp.FunDecl.callExpectedChildTys]
    rw [show (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.nestedInnerRegions = [0] from hni]
    simp [guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
      LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.FunDecl.remSlotTysFor,
      LLBCSharp.lookupErasedSlotTys, LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb]

private theorem callExpectedChildTys_memSwap (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false) :
    LLBCSharp.nestedInnerRegionsOf (memSwapSigOf τ "mem_swap").toSymbolicStub.regions
      ((memSwapSigOf τ "mem_swap").toSymbolicStub.params.map Prod.snd)
      (memSwapSigOf τ "mem_swap").toSymbolicStub.retTy = [] ∧
    (memSwapSigOf τ "mem_swap").toSymbolicStub.callExpectedChildTys = [[], []] := by
  have hcor := (hasBorrows_false_sym_helpers hnb).1
  have hpair := nestedInner_nil_of_collect_nil
    (regions := (memSwapSigOf τ "mem_swap").toSymbolicStub.regions)
    (params := (memSwapSigOf τ "mem_swap").toSymbolicStub.params)
    (retTy := (memSwapSigOf τ "mem_swap").toSymbolicStub.retTy) (fun r _ => by
      simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.collectNestedOuterRegions, hnb, hcor])
  refine ⟨hpair.2, ?_⟩
  have hni : (memSwapSigOf τ "mem_swap").toSymbolicStub.nestedInnerRegions = [] := hpair.1
  dsimp only [LLBCSharp.FunDecl.callExpectedChildTys]
  rw [hni]
  simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter]

private theorem callExpectedChildTys_guardDrop (τ : LLBC.Ty) :
    LLBCSharp.nestedInnerRegionsOf (guardDropSigOf τ "guard_drop").toSymbolicStub.regions
      ((guardDropSigOf τ "guard_drop").toSymbolicStub.params.map Prod.snd)
      (guardDropSigOf τ "guard_drop").toSymbolicStub.retTy = [] ∧
    (guardDropSigOf τ "guard_drop").toSymbolicStub.callExpectedChildTys = [[]] := by
  have hpair := nestedInner_nil_of_collect_nil
    (regions := (guardDropSigOf τ "guard_drop").toSymbolicStub.regions)
    (params := (guardDropSigOf τ "guard_drop").toSymbolicStub.params)
    (retTy := (guardDropSigOf τ "guard_drop").toSymbolicStub.retTy) (fun r hr => by
      simp only [guardDropSigOf, LLBC.FunSig.toSymbolicStub, List.mem_singleton] at hr; subst hr
      simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.collectNestedOuterRegions])
  refine ⟨hpair.2, ?_⟩
  have hni : (guardDropSigOf τ "guard_drop").toSymbolicStub.nestedInnerRegions = [] := hpair.1
  dsimp only [LLBCSharp.FunDecl.callExpectedChildTys]
  rw [hni]
  simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter]

private theorem gty_containsRegion_tvar_false (r : LLBC.RegionVar) :
    GTy.containsRegion swapViaGuardsGenDecl.tyParams r (.tvar 0) = false := rfl

private theorem not_freshAbsId_of_hasAbsId {Ω : GState} {aid : LLBCSharp.AbsId}
    (h : Ω.hasAbsId aid = true) : ¬ Ω.FreshAbsId aid := fun hf => by
  dsimp only [GState.FreshAbsId] at hf
  rw [h] at hf
  cases hf

private theorem habs_sc_projLoans_gTy (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    {τ_p : GTy} {R : List LLBC.RegionVar}
    (h : τ_p = .adt (gMutexGuardSpec 0 (.tvar 0)) ∧ R = [0]) :
    τ_p.nestedMutShapeOkGen swapViaGuardsGenDecl.tyParams = true ∧
    (∀ ρ ∈ τ_p.allExplicitRegions, SubstInstSig.ExplicitRegScoped swapViaGuardsGenDecl.tyParams (fun _ => τ) ρ) ∧
    (∀ r, τ_p.containsRegion swapViaGuardsGenDecl.tyParams r = true →
      SubstGInstSig.ScopedReg swapViaGuardsGenDecl.tyParams (fun _ => τ) r) ∧
    (∀ r ∈ R, SubstGInstSig.ScopedReg swapViaGuardsGenDecl.tyParams (fun _ => τ) r) ∧
    (∀ r ∈ R, τ_p.containsRegion swapViaGuardsGenDecl.tyParams r = true) := by
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨by decide, fun ρ _ => explicitRegScoped_svg τ ht_hb ρ,
    fun r _ => scopedReg_svg τ ht_hb r, fun r _ => scopedReg_svg τ ht_hb r,
    fun r hr => by simp only [List.mem_singleton] at hr; subst hr; rfl⟩

private theorem svg_valid (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = false)
    (externs : List (ExternFunNested SpecE))
    (hlock : (svgBaseProg externs).findFun? "mutex_lock" =
      some (mutexLockSigOf τ "mutex_lock").toSymbolicStub)
    (hderef : (svgBaseProg externs).findFun? "guard_deref_mut" =
      some (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub)
    (hswap : (svgBaseProg externs).findFun? "mem_swap" =
      some (memSwapSigOf τ "mem_swap").toSymbolicStub)
    (hdrop : (svgBaseProg externs).findFun? "guard_drop" =
      some (guardDropSigOf τ "guard_drop").toSymbolicStub) :
    symEvalStmtGen_valid_nc svgReorgHint svgRelHint (svgBaseProg externs)
      swapViaGuardsGenDecl.regions (fun _ => τ) swapViaGuardsGenDeriv.hevalOf := by
  have hno_ns : ∀ tp ∈ swapViaGuardsGenDecl.tyParams, (toSymbolicTy τ).noNestedMutInSum = true :=
    fun _ _ => noNestedMutInSum_of_hasBorrows_false (toSymbolicTy τ) hnb
  have hno_b : ∀ tp ∈ swapViaGuardsGenDecl.tyParams, tp.noBorrows = false →
      SubstInstSig.flatTvarShapeOk false (toSymbolicTy τ) = true := by
    intro tp htp hnb'; simp only [swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb'
  have hno_er : ∀ (sigRet : GTy) tp, tp ∈ swapViaGuardsGenDecl.tyParams → tp.noBorrows = false →
      ∀ r_tp ∈ tp.implicitRegion,
        (sigRet.nestedMutInnerDataTysGen swapViaGuardsGenDecl.tyParams r_tp).isEmpty = false →
        ∀ c ∈ (substGTySym (fun _ => τ) (.tvar tp.id)).allRegions,
          LLBCSharp.giveBackDataTy? [c] (substGTySym (fun _ => τ) (.tvar tp.id)) =
            some (LLBCSharp.eraseTyData (substGTySym (fun _ => τ) (.tvar tp.id))) := by
    intro _ tp htp hnb'; simp only [swapViaGuardsGenDecl, List.mem_singleton] at htp; subst htp; cases hnb'
  have hchild_lock := callExpectedChildTys_mutexLock τ
  have hchild_deref := callExpectedChildTys_guardDerefMut τ hnb ht_hb ht_cr
  have hchild_swap := callExpectedChildTys_memSwap τ hnb
  have hchild_drop := callExpectedChildTys_guardDrop τ
  dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, GenDeriv.SOf, swapViaGuardsGenDeriv]
  conv => whnf
  refine ⟨?_, ?_, ?_⟩
  · conv => whnf
    refine ⟨?_, ?_, ?_⟩
    · conv => whnf
      refine ⟨?_, ?_⟩
      · -- svg_step1: mutex_lock #1
        conv => whnf
        refine ⟨⟨rfl, trivial⟩, hno_b, hno_ns, (mutexLockSigOf τ "mutex_lock").toSymbolicStub, hlock,
          rfl, rfl, rfl, rfl, rfl, (fun h => by dsimp only [LLBCSharp.FunDecl.nestedInnerRegions] at h; exact absurd hchild_lock.1 h),
          fun r _ => explicitRegScoped_svg τ ht_hb r,
          by decide, by decide, by decide, fun _ _ ρ _ => explicitRegScoped_svg τ ht_hb ρ,
          ?_, by decide, fun ρ _ => explicitRegScoped_svg τ ht_hb ρ,
          ?_, hno_er _, ?_, ?_,
          (fun c hc => by rw [hchild_lock.1] at hc; cases hc), hchild_lock.2⟩
        · intro τ' hτ' r hr
          simp only [gMutexLockSig, List.mem_map, Prod.exists, List.mem_singleton] at hτ'
          rcases hτ' with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
          change GTy.containsRegion swapViaGuardsGenDecl.tyParams r (.ref 0 (.adt (gMutexSpec (.tvar 0)))) = true at hr
          simp [GTy.containsRegion, GAdtSpec.containsRegion, gMutexSpec, GTyList.containsRegion,
            swapViaGuardsGenDecl] at hr
          subst hr; decide
        · intro r hr
          change GTy.containsRegion swapViaGuardsGenDecl.tyParams r (.adt (gMutexGuardSpec 0 (.tvar 0))) = true at hr
          simp [GTy.containsRegion, GAdtSpec.containsRegion, gMutexGuardSpec, GTyList.containsRegion,
            swapViaGuardsGenDecl] at hr
          subst hr; decide
        · intro A hA σ τ_p R hp
          rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
          have hi' : i < 1 := hi
          have hi0 : i = 0 := by omega
          subst hi0
          change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
        · intro A hA id hid
          rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
          have hi' : i < 1 := hi
          have hi0 : i = 0 := by omega
          subst hi0
          change id ∈ [] at hid; cases hid
      · -- consUnit h2 (.nil _)
        conv => whnf
        refine ⟨?_, trivial⟩
        conv => whnf
        refine ⟨?_, ?_⟩
        · -- svg_step2: mutex_lock #2
          conv => whnf
          refine ⟨⟨rfl, trivial⟩, hno_b, hno_ns, (mutexLockSigOf τ "mutex_lock").toSymbolicStub, hlock,
            rfl, rfl, rfl, rfl, rfl, (fun h => by dsimp only [LLBCSharp.FunDecl.nestedInnerRegions] at h; exact absurd hchild_lock.1 h),
            fun r _ => explicitRegScoped_svg τ ht_hb r,
            by decide, by decide, by decide, fun _ _ ρ _ => explicitRegScoped_svg τ ht_hb ρ,
            ?_, by decide, fun ρ _ => explicitRegScoped_svg τ ht_hb ρ,
            ?_, hno_er _, ?_, ?_,
            (fun c hc => by rw [hchild_lock.1] at hc; cases hc), hchild_lock.2⟩
          · intro τ' hτ' r hr
            simp only [gMutexLockSig, List.mem_map, Prod.exists, List.mem_singleton] at hτ'
            rcases hτ' with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
            change GTy.containsRegion swapViaGuardsGenDecl.tyParams r (.ref 0 (.adt (gMutexSpec (.tvar 0)))) = true at hr
            simp [GTy.containsRegion, GAdtSpec.containsRegion, gMutexSpec, GTyList.containsRegion,
              swapViaGuardsGenDecl] at hr
            subst hr; decide
          · intro r hr
            change GTy.containsRegion swapViaGuardsGenDecl.tyParams r (.adt (gMutexGuardSpec 0 (.tvar 0))) = true at hr
            simp [GTy.containsRegion, GAdtSpec.containsRegion, gMutexGuardSpec, GTyList.containsRegion,
              swapViaGuardsGenDecl] at hr
            subst hr; decide
          · intro A hA σ τ_p R hp
            rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
            have hi' : i < 2 := hi
            match i, hi' with
            | 0, _ => change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
            | 1, _ =>
              change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 2 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
              simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
              exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
            | _ + 2, hi' => omega
          · intro A hA id hid
            rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
            have hi' : i < 2 := hi
            match i, hi' with
            | 0, _ => change id ∈ [] at hid; cases hid
            | 1, _ => change id ∈ [] at hid; cases hid
            | _ + 2, hi' => omega
        · -- consUnit h3 (.nil _)
          conv => whnf
          refine ⟨?_, trivial⟩
          conv => whnf
          refine ⟨trivial, ?_⟩ -- svg_step3: assign gm1 = mutBorrow g1
          -- consUnit h4 (.nil _)
          conv => whnf
          refine ⟨?_, trivial⟩
          conv => whnf
          refine ⟨?_, ?_⟩
          · -- svg_step4: guard_deref_mut #1
            conv => whnf
            refine ⟨⟨rfl, trivial⟩, hno_b, hno_ns, (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub, hderef,
              rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), fun r _ => explicitRegScoped_svg τ ht_hb r,
              by decide, by decide, by decide, fun _ _ ρ _ => explicitRegScoped_svg τ ht_hb ρ,
              ?_, by decide, fun ρ _ => explicitRegScoped_svg τ ht_hb ρ,
              ?_, hno_er _, ?_, ?_, hchild_deref.2.1, hchild_deref.2.2⟩
            · intro τ' hτ' r hr
              simp only [gGuardDerefMutSig, List.mem_map, Prod.exists, List.mem_singleton] at hτ'
              rcases hτ' with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
              change GTy.containsRegion swapViaGuardsGenDecl.tyParams r
                (.refMut 1 (.adt (gMutexGuardSpec 0 (.tvar 0)))) = true at hr
              simp [GTy.containsRegion, GAdtSpec.containsRegion, gMutexGuardSpec, GTyList.containsRegion,
                swapViaGuardsGenDecl] at hr
              rcases hr with rfl | rfl <;> decide
            · intro r hr
              change GTy.containsRegion swapViaGuardsGenDecl.tyParams r (.refMut 1 (.tvar 0)) = true at hr
              simp [GTy.containsRegion, swapViaGuardsGenDecl] at hr
              subst hr; decide
            · intro A hA σ τ_p R hp
              rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
              have hi' : i < 3 := hi
              match i, hi' with
              | 0, _ => change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
              | 1, _ =>
                change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 2 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
              | 2, _ =>
                change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 4 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
              | _ + 3, hi' => omega
            · intro A hA id hid
              rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
              have hi' : i < 3 := hi
              match i, hi' with
              | 0, _ => change id ∈ [] at hid; cases hid
              | 1, _ => change id ∈ [] at hid; cases hid
              | 2, _ => change id ∈ [] at hid; cases hid
              | _ + 3, hi' => omega
          · -- consUnit h5 (.nil _)
            conv => whnf
            refine ⟨?_, trivial⟩
            conv => whnf
            refine ⟨trivial, ?_⟩ -- svg_step5: assign gm2 = mutBorrow g2
            -- consUnit h6 (.nil _)
            conv => whnf
            refine ⟨?_, trivial⟩
            conv => whnf
            refine ⟨?_, ?_⟩
            · -- svg_step6: guard_deref_mut #2
              conv => whnf
              refine ⟨⟨rfl, trivial⟩, hno_b, hno_ns, (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub, hderef,
                rfl, rfl, rfl, rfl, rfl, (fun _ => rfl), fun r _ => explicitRegScoped_svg τ ht_hb r,
                by decide, by decide, by decide, fun _ _ ρ _ => explicitRegScoped_svg τ ht_hb ρ,
                ?_, by decide, fun ρ _ => explicitRegScoped_svg τ ht_hb ρ,
                ?_, hno_er _, ?_, ?_, hchild_deref.2.1, hchild_deref.2.2⟩
              · intro τ' hτ' r hr
                simp only [gGuardDerefMutSig, List.mem_map, Prod.exists, List.mem_singleton] at hτ'
                rcases hτ' with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
                change GTy.containsRegion swapViaGuardsGenDecl.tyParams r
                  (.refMut 1 (.adt (gMutexGuardSpec 0 (.tvar 0)))) = true at hr
                simp [GTy.containsRegion, GAdtSpec.containsRegion, gMutexGuardSpec, GTyList.containsRegion,
                  swapViaGuardsGenDecl] at hr
                rcases hr with rfl | rfl <;> decide
              · intro r hr
                change GTy.containsRegion swapViaGuardsGenDecl.tyParams r (.refMut 1 (.tvar 0)) = true at hr
                simp [GTy.containsRegion, swapViaGuardsGenDecl] at hr
                subst hr; decide
              · intro A hA σ τ_p R hp
                rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
                have hi' : i < 6 := hi
                match i, hi' with
                | 0, _ => change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
                | 1, _ =>
                  change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 2 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                  simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                  exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                | 2, _ =>
                  change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 4 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                  simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                  exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                | 3, _ => change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
                | 4, _ =>
                  change GAbsProj.projLoans σ τ_p R ∈ [.pendingProjLoans 4 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                  simp at hp
                | 5, _ =>
                  change GAbsProj.projLoans σ τ_p R ∈ [.projBorrows 2 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                  simp at hp
                | _ + 6, hi' => omega
              · intro A hA id hid
                rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
                have hi' : i < 6 := hi
                match i, hi' with
                | 0, _ => change id ∈ [] at hid; cases hid
                | 1, _ => change id ∈ [] at hid; cases hid
                | 2, _ => change id ∈ [] at hid; cases hid
                | 3, _ =>
                  change id ∈ [4] at hid
                  simp only [List.mem_singleton] at hid; subst hid
                  exact not_freshAbsId_of_hasAbsId rfl
                | 4, _ =>
                  change id ∈ [3, 5] at hid
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
                  rcases hid with rfl | rfl <;> exact not_freshAbsId_of_hasAbsId rfl
                | 5, _ =>
                  change id ∈ [4] at hid
                  simp only [List.mem_singleton] at hid; subst hid
                  exact not_freshAbsId_of_hasAbsId rfl
                | _ + 6, hi' => omega
            · -- consUnit h7 (.nil _)
              conv => whnf
              refine ⟨?_, trivial⟩
              conv => whnf
              refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
              · -- svg_step7: mem_swap
                conv => whnf
                refine ⟨⟨rfl, rfl, trivial⟩, hno_b, hno_ns, (memSwapSigOf τ "mem_swap").toSymbolicStub, hswap,
                  rfl, rfl, rfl, rfl, rfl, (fun h => by dsimp only [LLBCSharp.FunDecl.nestedInnerRegions] at h; exact absurd hchild_swap.1 h),
                  fun r _ => explicitRegScoped_svg τ ht_hb r,
                  by decide, by decide, by decide, fun _ _ ρ _ => explicitRegScoped_svg τ ht_hb ρ,
                  ?_, by decide, fun ρ _ => explicitRegScoped_svg τ ht_hb ρ,
                  ?_, hno_er _, ?_, ?_,
                  (fun c hc => by rw [hchild_swap.1] at hc; cases hc), hchild_swap.2⟩
                · intro τ' hτ' r hr
                  simp only [gMemSwapSig, List.mem_map, Prod.exists, List.mem_cons,
                    List.not_mem_nil, or_false] at hτ'
                  rcases hτ' with ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
                  · change GTy.containsRegion swapViaGuardsGenDecl.tyParams r (.refMut 0 (.tvar 0)) = true at hr
                    simp [GTy.containsRegion, swapViaGuardsGenDecl] at hr
                    subst hr; decide
                  · change GTy.containsRegion swapViaGuardsGenDecl.tyParams r (.refMut 1 (.tvar 0)) = true at hr
                    simp [GTy.containsRegion, swapViaGuardsGenDecl] at hr
                    subst hr; decide
                · intro r hr
                  change GTy.containsRegion swapViaGuardsGenDecl.tyParams r .unit = true at hr; cases hr
                · intro A hA σ τ_p R hp
                  rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
                  have hi' : i < 9 := hi
                  match i, hi' with
                  | 0, _ => change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
                  | 1, _ =>
                    change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 2 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                    simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                    exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                  | 2, _ =>
                    change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 4 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                    simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                    exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                  | 3, _ => change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
                  | 4, _ =>
                    change GAbsProj.projLoans σ τ_p R ∈ [.pendingProjLoans 4 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                    simp at hp
                  | 5, _ =>
                    change GAbsProj.projLoans σ τ_p R ∈ [.projBorrows 2 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                    simp at hp
                  | 6, _ => change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
                  | 7, _ =>
                    change GAbsProj.projLoans σ τ_p R ∈ [.pendingProjLoans 6 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                    simp at hp
                  | 8, _ =>
                    change GAbsProj.projLoans σ τ_p R ∈ [.projBorrows 4 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                    simp at hp
                  | _ + 9, hi' => omega
                · intro A hA id hid
                  rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
                  have hi' : i < 9 := hi
                  match i, hi' with
                  | 0, _ => change id ∈ [] at hid; cases hid
                  | 1, _ => change id ∈ [] at hid; cases hid
                  | 2, _ => change id ∈ [] at hid; cases hid
                  | 3, _ =>
                    change id ∈ [4] at hid
                    simp only [List.mem_singleton] at hid; subst hid
                    exact not_freshAbsId_of_hasAbsId rfl
                  | 4, _ =>
                    change id ∈ [3, 5] at hid
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
                    rcases hid with rfl | rfl <;> exact not_freshAbsId_of_hasAbsId rfl
                  | 5, _ =>
                    change id ∈ [4] at hid
                    simp only [List.mem_singleton] at hid; subst hid
                    exact not_freshAbsId_of_hasAbsId rfl
                  | 6, _ =>
                    change id ∈ [7] at hid
                    simp only [List.mem_singleton] at hid; subst hid
                    exact not_freshAbsId_of_hasAbsId rfl
                  | 7, _ =>
                    change id ∈ [6, 8] at hid
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hid
                    rcases hid with rfl | rfl <;> exact not_freshAbsId_of_hasAbsId rfl
                  | 8, _ =>
                    change id ∈ [7] at hid
                    simp only [List.mem_singleton] at hid; subst hid
                    exact not_freshAbsId_of_hasAbsId rfl
                  | _ + 9, hi' => omega
              · -- svg_step7 postReorg forward (reorgAB)
                intro i hi
                change i < 1 at hi
                have hi0 : i = 0 := by omega
                subst hi0; dsimp only; simp only [List.getElem_cons_zero]
                exact pickReorgBranch_singleton_ok svgReorgHint_7_8 _ (svg_reorgAB_ok τ)
              · -- svg_step7 postReorg backward (reorgAB)
                intro q hq
                simp only [List.mem_singleton] at hq; subst hq
                exact pickReorgBack_singleton_ok svgReorgHint_7_8 _ (svg_reorgAB_ok τ)
              · -- consUnit h9 (.nil _)
                conv => whnf
                refine ⟨?_, trivial⟩
                conv => whnf
                refine ⟨?_, ?_⟩
                · -- svg_step9: guard_drop #1
                  conv => whnf
                  refine ⟨⟨rfl, trivial⟩, hno_b, hno_ns, (guardDropSigOf τ "guard_drop").toSymbolicStub, hdrop,
                    rfl, rfl, rfl, rfl, rfl, (fun h => by dsimp only [LLBCSharp.FunDecl.nestedInnerRegions] at h; exact absurd hchild_drop.1 h),
                    fun r _ => explicitRegScoped_svg τ ht_hb r,
                    by decide, by decide, by decide, fun _ _ ρ _ => explicitRegScoped_svg τ ht_hb ρ,
                    ?_, by decide, fun ρ _ => explicitRegScoped_svg τ ht_hb ρ,
                    ?_, hno_er _, ?_, ?_,
                    (fun c hc => by rw [hchild_drop.1] at hc; cases hc), hchild_drop.2⟩
                  · intro τ' hτ' r hr
                    simp only [gGuardDropSig, List.mem_map, Prod.exists, List.mem_singleton] at hτ'
                    rcases hτ' with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
                    change GTy.containsRegion swapViaGuardsGenDecl.tyParams r (.adt (gMutexGuardSpec 0 (.tvar 0))) = true at hr
                    simp [GTy.containsRegion, GAdtSpec.containsRegion, gMutexGuardSpec, GTyList.containsRegion,
                      swapViaGuardsGenDecl] at hr
                    subst hr; decide
                  · intro r hr
                    change GTy.containsRegion swapViaGuardsGenDecl.tyParams r .unit = true at hr; cases hr
                  · intro A hA σ τ_p R hp
                    rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
                    have hi' : i < 7 := hi
                    match i, hi' with
                    | 0, _ => change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
                    | 1, _ =>
                      change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 2 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                      simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                      exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                    | 2, _ =>
                      change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 4 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                      simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                      exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                    | 3, _ =>
                      change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 9 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                      simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                      exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                    | 4, _ =>
                      change GAbsProj.projLoans σ τ_p R ∈ [.projBorrows 2 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                      simp at hp
                    | 5, _ =>
                      change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 10 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                      simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                      exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                    | 6, _ =>
                      change GAbsProj.projLoans σ τ_p R ∈ [.projBorrows 4 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                      simp at hp
                    | _ + 7, hi' => omega
                  · intro A hA id hid
                    rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
                    have hi' : i < 7 := hi
                    match i, hi' with
                    | 0, _ => change id ∈ [] at hid; cases hid
                    | 1, _ => change id ∈ [] at hid; cases hid
                    | 2, _ => change id ∈ [] at hid; cases hid
                    | 3, _ =>
                      change id ∈ [5] at hid
                      simp only [List.mem_singleton] at hid; subst hid
                      exact not_freshAbsId_of_hasAbsId rfl
                    | 4, _ =>
                      change id ∈ [4] at hid
                      simp only [List.mem_singleton] at hid; subst hid
                      exact not_freshAbsId_of_hasAbsId rfl
                    | 5, _ =>
                      change id ∈ [8] at hid
                      simp only [List.mem_singleton] at hid; subst hid
                      exact not_freshAbsId_of_hasAbsId rfl
                    | 6, _ =>
                      change id ∈ [7] at hid
                      simp only [List.mem_singleton] at hid; subst hid
                      exact not_freshAbsId_of_hasAbsId rfl
                    | _ + 7, hi' => omega
                · -- consUnit h10 (.nil _)
                  conv => whnf
                  refine ⟨?_, trivial⟩
                  conv => whnf
                  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
                  · -- svg_step10: guard_drop #2
                    conv => whnf
                    refine ⟨⟨rfl, trivial⟩, hno_b, hno_ns, (guardDropSigOf τ "guard_drop").toSymbolicStub, hdrop,
                      rfl, rfl, rfl, rfl, rfl, (fun h => by dsimp only [LLBCSharp.FunDecl.nestedInnerRegions] at h; exact absurd hchild_drop.1 h),
                      fun r _ => explicitRegScoped_svg τ ht_hb r,
                      by decide, by decide, by decide, fun _ _ ρ _ => explicitRegScoped_svg τ ht_hb ρ,
                      ?_, by decide, fun ρ _ => explicitRegScoped_svg τ ht_hb ρ,
                      ?_, hno_er _, ?_, ?_,
                      (fun c hc => by rw [hchild_drop.1] at hc; cases hc), hchild_drop.2⟩
                    · intro τ' hτ' r hr
                      simp only [gGuardDropSig, List.mem_map, Prod.exists, List.mem_singleton] at hτ'
                      rcases hτ' with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
                      change GTy.containsRegion swapViaGuardsGenDecl.tyParams r (.adt (gMutexGuardSpec 0 (.tvar 0))) = true at hr
                      simp [GTy.containsRegion, GAdtSpec.containsRegion, gMutexGuardSpec, GTyList.containsRegion,
                        swapViaGuardsGenDecl] at hr
                      subst hr; decide
                    · intro r hr
                      change GTy.containsRegion swapViaGuardsGenDecl.tyParams r .unit = true at hr; cases hr
                    · intro A hA σ τ_p R hp
                      rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
                      have hi' : i < 8 := hi
                      match i, hi' with
                      | 0, _ => change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
                      | 1, _ =>
                        change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 2 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                        simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                        exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                      | 2, _ =>
                        change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 4 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                        simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                        exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                      | 3, _ =>
                        change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 9 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                        simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                        exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                      | 4, _ =>
                        change GAbsProj.projLoans σ τ_p R ∈ [.projBorrows 2 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                        simp at hp
                      | 5, _ =>
                        change GAbsProj.projLoans σ τ_p R ∈ [.projLoans 10 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                        simp only [List.mem_singleton, GAbsProj.projLoans.injEq] at hp
                        exact habs_sc_projLoans_gTy τ ht_hb ⟨hp.2.1, hp.2.2⟩
                      | 6, _ =>
                        change GAbsProj.projLoans σ τ_p R ∈ [.projBorrows 4 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                        simp at hp
                      | 7, _ =>
                        change GAbsProj.projLoans σ τ_p R ∈ [.projBorrows 9 (.adt (gMutexGuardSpec 0 (.tvar 0))) [0]] at hp
                        simp at hp
                      | _ + 8, hi' => omega
                    · intro A hA id hid
                      rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
                      have hi' : i < 8 := hi
                      match i, hi' with
                      | 0, _ => change id ∈ [] at hid; cases hid
                      | 1, _ => change id ∈ [] at hid; cases hid
                      | 2, _ => change id ∈ [] at hid; cases hid
                      | 3, _ =>
                        change id ∈ [5] at hid
                        simp only [List.mem_singleton] at hid; subst hid
                        exact not_freshAbsId_of_hasAbsId rfl
                      | 4, _ =>
                        change id ∈ [4] at hid
                        simp only [List.mem_singleton] at hid; subst hid
                        exact not_freshAbsId_of_hasAbsId rfl
                      | 5, _ =>
                        change id ∈ [8] at hid
                        simp only [List.mem_singleton] at hid; subst hid
                        exact not_freshAbsId_of_hasAbsId rfl
                      | 6, _ =>
                        change id ∈ [7] at hid
                        simp only [List.mem_singleton] at hid; subst hid
                        exact not_freshAbsId_of_hasAbsId rfl
                      | 7, _ => change id ∈ [] at hid; cases hid
                      | _ + 8, hi' => omega
                  · -- svg_step10 postReorg forward (reorgC)
                    intro i hi
                    change i < 1 at hi
                    have hi0 : i = 0 := by omega
                    subst hi0; dsimp only; simp only [List.getElem_cons_zero]
                    exact pickReorgBranch_singleton_ok svgReorgHint_10_11 _ (svg_reorgC_ok τ)
                  · -- svg_step10 postReorg backward (reorgC)
                    intro q hq
                    simp only [List.mem_singleton] at hq; subst hq
                    exact pickReorgBack_singleton_ok svgReorgHint_10_11 _ (svg_reorgC_ok τ)
                  · -- consUnit svg_step12 (.nil _)
                    conv => whnf
                    refine ⟨?_, trivial⟩
                    conv => whnf
                    exact ⟨trivial, trivial, trivial⟩
    · intro i hi
      change i < 1 at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp only [List.getElem_cons_zero]
      exact pickRelBranch_singleton_ok svgRelHint_exit_pre _ (svg_rel_exit_to_pre_valid τ)
    · intro q hq
      simp only [List.mem_singleton] at hq; subst hq
      exact pickRelBack_singleton_ok svgRelHint_exit_pre _ (svg_rel_exit_to_pre_valid τ)
  · intro i hi
    change i < 1 at hi
    have hi0 : i = 0 := by omega
    subst hi0; dsimp only; simp only [List.getElem_cons_zero]
    exact pickReorgBranch_singleton_ok svgReorgHint_post _ (svg_reorg_post_ok τ)
  · intro q hq
    simp only [List.mem_singleton] at hq; subst hq
    exact pickReorgBack_singleton_ok svgReorgHint_post _ (svg_reorg_post_ok τ)

private theorem svg_exitValid (τ : LLBC.Ty) :
    GenDerivFlatExitValid svgFinalHint (fun _ => τ)
      swapViaGuardsGenDeriv.hinitOf swapViaGuardsGenDeriv.hexitOf := by
  intro p hp hret
  simp only [GenDeriv.SOf, swapViaGuardsGenDeriv, List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet]
  rw [pickFinal_some svgFinalHint_exit]
  exact ⟨rfl, svg_rel_final_valid τ⟩

theorem svg_borrowChecksSafeNested (τ : LLBC.Ty)
    (hval : ValidTySubst swapViaGuardsGenDecl.tyParams swapViaGuardsGenDecl.regions (fun _ => τ))
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = false)
    (externs : List (ExternFunNested SpecE))
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv SpecE)
    (hsvg_lock : (svgBaseProg externs).findFun? "mutex_lock" =
      some (mutexLockSigOf τ "mutex_lock").toSymbolicStub)
    (hsvg_deref : (svgBaseProg externs).findFun? "guard_deref_mut" =
      some (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub)
    (hsvg_swap : (svgBaseProg externs).findFun? "mem_swap" =
      some (memSwapSigOf τ "mem_swap").toSymbolicStub)
    (hsvg_drop : (svgBaseProg externs).findFun? "guard_drop" =
      some (guardDropSigOf τ "guard_drop").toSymbolicStub)
    (hfnEnv : ∀ fn ∈ (substGFunDecl (fun _ => τ) swapViaGuardsGenDecl).toSymbolicFunDecl.body.calledFuns,
      fnEnv fn = svgExtFnEnv externs fn)
    (hprog_eq : ∀ fn ∈ (substGFunDecl (fun _ => τ) swapViaGuardsGenDecl).toSymbolicFunDecl.body.calledFuns,
      prog.findFun? fn = (svgBaseProg externs).findFun? fn) :
    LeanDev.BorrowChecksSafeNested prog fnEnv
      (substGFunDecl (fun _ => τ) swapViaGuardsGenDecl).toSymbolicFunDecl
      (svgSynthFnSem τ externs) := by
  have hbc : LLBCSharp.BorrowChecksSem (svgBaseProg externs) (svgExtFnEnv externs)
      (substGFunDecl (fun _ => τ) swapViaGuardsGenDecl).toSymbolicFunDecl
      (svgSynthFnSem τ externs) :=
    borrowChecksSem_of_genDeriv_flat_nc_with svgReorgHint svgRelHint
      (svgBaseProg externs) (svgExtFnEnv externs) (fun _ => τ)
      (swapViaGuards_flatSubstWF τ hval) swapViaGuardsGenDeriv svgFinalHint
      (svg_valid τ hnb ht_hb ht_cr externs hsvg_lock hsvg_deref hsvg_swap hsvg_drop)
      (svg_exitValid τ)
      (hexit_panic_v := fun p hp hpan => by
        simp only [GenDeriv.SOf, swapViaGuardsGenDeriv, List.mem_singleton] at hp
        subst hp; cases hpan)
  exact borrowChecksSafeNested_of_flat_congr hprog_eq hfnEnv hbc

end ParametricInst

/-! ## Section 2: Clean ITree Reduction for `svgSynthFnSem` -/

section SynthITreeEq

private theorem pickReorgBranch_singleton_eq {tps : List TyParamDecl} {reorgHint : ReorgHint tps}
    {o : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState}
    {hr : ReorgGen tps Ω₀ Ω₁} (hopt : reorgHint Ω₀ Ω₁ = some hr)
    (hex : ∃ q' ∈ [(o, Ω₁)], (o, Ω₀).1 = q'.1 ∧ Nonempty (ReorgGen tps (o, Ω₀).2 q'.2)) :
    pickReorgBranch reorgHint hex = ⟨⟨0, Nat.zero_lt_succ 0⟩, ⟨rfl⟩, hr⟩ :=
  pickReorgBranch_of_find_some
    (findReorgIdx?_cons_hit (p := (o, Ω₀)) (q := (o, Ω₁)) (qs := []) rfl hopt) hex

private theorem pickRelBranch_singleton_eq {tps : List TyParamDecl} {relHint : RelHint tps}
    {o : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState}
    {hs : StateRelGen tps Ω₀ Ω₁} (hopt : relHint Ω₀ Ω₁ = some hs)
    (hex : ∃ q' ∈ [(o, Ω₁)], (o, Ω₀).1 = q'.1 ∧ Nonempty (StateRelGen tps (o, Ω₀).2 q'.2)) :
    pickRelBranch relHint hex = ⟨⟨0, Nat.zero_lt_succ 0⟩, ⟨rfl⟩, hs⟩ :=
  pickRelBranch_of_find_some
    (findRelIdx?_cons_hit (p := (o, Ω₀)) (q := (o, Ω₁)) (qs := []) rfl hopt) hex

private theorem synthSymEvalStmtGenITree_postReorg_singleton {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    {Ω : GState} {s : GStmt} {o : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState}
    (heval : SymEvalStmtGen tps gprog gexterns Ω s [(o, Ω₀)])
    (hreorg : ∀ p ∈ [(o, Ω₀)], ∃ q ∈ [(o, Ω₁)], p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    (hback : ∀ q ∈ [(o, Ω₁)], ∃ p ∈ [(o, Ω₀)], p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
    {hr : ReorgGen tps Ω₀ Ω₁} (hopt : reorgHint Ω₀ Ω₁ = some hr)
    (k : LLBCSharp.ContITree E R) :
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ
      (SymEvalStmtGen.postReorg heval hreorg hback) [k] =
      synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval
        [lowerReorgGenCont tps θ hr k] := by
  dsimp only [synthSymEvalStmtGenITree]
  simp only [List.length_singleton, List.finRange_succ, List.finRange_zero,
    List.map_cons, List.map_nil]
  congr 2
  have hpk := pickReorgBranch_singleton_eq hopt (hreorg (o, Ω₀) (List.mem_singleton.mpr rfl))
  change (fun (w : (j : { j : Nat // j < [(o, Ω₁)].length }) ×'
      PLift ((o, Ω₀).1 = [(o, Ω₁)][j.1].1) × ReorgGen tps (o, Ω₀).2 [(o, Ω₁)][j.1].2) =>
    lowerReorgGenCont tps θ w.2.2 ([k].getD w.1.1 (fun _ => ITree.ub)))
      (pickReorgBranch reorgHint (hreorg (o, Ω₀) (List.mem_singleton.mpr rfl))) =
    lowerReorgGenCont tps θ hr k
  rw [hpk]
  rfl

private theorem synthSymEvalStmtGenITree_join_singleton {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    {Ω : GState} {s : GStmt} {o : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState}
    (heval : SymEvalStmtGen tps gprog gexterns Ω s [(o, Ω₀)])
    (hjoin : ∀ p ∈ [(o, Ω₀)], ∃ q ∈ [(o, Ω₁)], p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    (hback : ∀ q ∈ [(o, Ω₁)], ∃ p ∈ [(o, Ω₀)], p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
    {hs : StateRelGen tps Ω₀ Ω₁} (hopt : relHint Ω₀ Ω₁ = some hs)
    (k : LLBCSharp.ContITree E R) :
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ
      (SymEvalStmtGen.join heval hjoin hback) [k] =
      synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval
        [synthStateRelGenITree false (fun _ => 0) tps θ hs k] := by
  dsimp only [synthSymEvalStmtGenITree]
  simp only [List.length_singleton, List.finRange_succ, List.finRange_zero,
    List.map_cons, List.map_nil]
  congr 2
  have hpk := pickRelBranch_singleton_eq hopt (hjoin (o, Ω₀) (List.mem_singleton.mpr rfl))
  change (fun (w : (j : { j : Nat // j < [(o, Ω₁)].length }) ×'
      PLift ((o, Ω₀).1 = [(o, Ω₁)][j.1].1) × StateRelGen tps (o, Ω₀).2 [(o, Ω₁)][j.1].2) =>
    synthStateRelGenITree false (fun _ => 0) tps θ w.2.2 ([k].getD w.1.1 (fun _ => ITree.ub)))
      (pickRelBranch relHint (hjoin (o, Ω₀) (List.mem_singleton.mpr rfl))) =
    synthStateRelGenITree false (fun _ => 0) tps θ hs k
  rw [hpk]
  rfl

private theorem synthSymEvalStmtGenITree_seq_consUnit_singleton {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    {Ω : GState} {s₀ s₁ : GStmt} {o' : LLBCSharp.Outcome} {Ω₁ Ω₂ : GState}
    (heval₀ : SymEvalStmtGen tps gprog gexterns Ω s₀ [(.unit, Ω₁)])
    (heval₁ : SymEvalStmtGen tps gprog gexterns Ω₁ s₁ [(o', Ω₂)])
    (k : LLBCSharp.ContITree E R) :
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ
      (SymEvalStmtGen.seq heval₀ (SymEvalContGen.consUnit heval₁ (.nil _))) [k] =
      synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval₀
        [synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval₁ [k]] := rfl

private theorem synthExitContsFlat_singleton {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId}
    {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ Ω' Ω₁ : GState}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀)
    (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ [(LLBCSharp.Outcome.ret, Ω')],
      (∃ Ω₁_p, p.1 = .panic ∧ Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      ∃ Ω₁', p.1 = .ret ∧
      Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁'))
    {hf : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁}
    (hopt : finalHint Ω' = some ⟨Ω₁, hf⟩) :
    synthExitContsFlat (E := E) finalHint θ hinit hexit =
      [synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf hf)
        (LLBCSharp.finalContITree (substGFunDecl θ gfd).toSymbolicFunDecl
          (SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)))] := by
  dsimp only [synthExitContsFlat, pickFinalRet]
  simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil]
  rw [pickFinal_some hopt]

private theorem hasNonStaticMutSignature_false_of_hasMutSignature_false {fd : LLBCSharp.FunDecl}
    (h : fd.hasMutSignature = false) : fd.hasNonStaticMutSignature = false := by
  simp only [LLBCSharp.FunDecl.hasMutSignature, Bool.or_eq_false_iff, List.any_eq_false] at h
  simp only [LLBCSharp.FunDecl.hasNonStaticMutSignature, Bool.or_eq_false_iff, List.any_eq_false]
  refine ⟨⟨h.1.1, fun p hp hc =>
    h.1.2 p hp (LLBCSharp.Ty.hasNonStaticMutBorrows_imp_hasMutBorrows hc)⟩, ?_⟩
  exact Bool.eq_false_iff.mpr fun hc =>
    Bool.false_ne_true (h.2.symm.trans (LLBCSharp.Ty.hasNonStaticMutBorrows_imp_hasMutBorrows hc))

private theorem svg_finalContITree_eq (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (absIds_c : List LLBCSharp.AbsId) :
    LLBCSharp.finalContITree (E := SpecE)
      (substGFunDecl (fun _ => τ) swapViaGuardsGenDecl).toSymbolicFunDecl absIds_c =
      fun _ => ITree.ret (.inl (.lit .unit, [])) := by
  funext ρ
  have hm_any : ∀ R, LLBC.Ty.hasMutBorrowsIn R τ = false :=
    fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  have hms : (substGFunDecl (fun _ => τ) swapViaGuardsGenDecl).toSymbolicFunDecl.hasMutSignature = false := by
    simp [substGFunDecl, swapViaGuardsGenDecl,
      LLBCSharp.SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl, toSymbolicVarTy,
      LLBCSharp.FunDecl.hasMutSignature, substGTy, substGTyList, substGAdtSpec, gMutexSpec,
      toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn,
      LLBC.TyList.hasMutBorrowsIn, hm_any]
  have hns := hasNonStaticMutSignature_false_of_hasMutSignature_false hms
  have hret_u : ((substGFunDecl (fun _ => τ) swapViaGuardsGenDecl).toSymbolicFunDecl.retTy == .unit) = true := rfl
  dsimp only [LLBCSharp.finalContITree]
  rw [hret_u, hns]
  simp only [Bool.false_eq_true, ↓reduceIte, ITree.bind_ret]

private theorem svg_k_exit_eq (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false) :
    synthExitContsFlat (E := SpecE) svgFinalHint (fun _ => τ)
      swapViaGuardsGenDeriv.hinitOf swapViaGuardsGenDeriv.hexitOf =
      [fun ρ => ITree.bind
        (match ρ.getVar (.prog "ret") with | some dv => .ret dv | none => ITree.ub)
        (fun _ => ITree.ret (.inl (.lit .unit, [])))] := by
  erw [synthExitContsFlat_singleton svgFinalHint (fun _ => τ) _ _ svgFinalHint_exit]
  rw [svg_finalContITree_eq τ hnb]
  dsimp only [finalSymRelOf, svgFinal]
  rfl

private theorem svg_reorg_post_eq (τ : LLBC.Ty) (k : LLBCSharp.ContITree SpecE (LLBCSharp.FnOutcome SpecE)) :
    lowerReorgGenCont swapViaGuardsGenDecl.tyParams (fun _ => τ) svg_reorg_post k = k := rfl

private theorem svg_initSymWrap_eq (τ : LLBC.Ty)
    (k_body : LLBCSharp.ContITree SpecE (LLBCSharp.FnOutcome SpecE))
    (dv1 dv2 : LLBC.DataVal) :
    LLBCSharp.initSymWrapITree
      (substGFunDecl (fun _ => τ) swapViaGuardsGenDecl).toSymbolicFunDecl
      ((substGState swapViaGuardsGenDecl.tyParams (fun _ => τ) swapViaGuardsGenDeriv.Ω₀Of).abs.map
        LLBCSharp.RegionAbs.absId)
      (swapViaGuardsGenDeriv.paramValsOf.map (substGVal (fun _ => τ)))
      (substGState swapViaGuardsGenDecl.tyParams (fun _ => τ) swapViaGuardsGenDeriv.Ω₀Of).abs
      k_body [dv1, dv2] =
    k_body
      (((((LLBCSharp.SemEnv.empty.setVar (.prog "m1") dv1).setVar (.prog "m2") dv2).setVar
        (.sym 0) dv1).setVar (.sym 1) dv2).setBack 0 (fun vals => .ret vals)) := by
  have hΩ₀_abs : swapViaGuardsGenDeriv.Ω₀Of.abs =
      [{ absId := 0, regions := [0],
         vals := [.borrowShr 0 (.adt (gMutexSpec (.tvar 0))),
                  .borrowShr 1 (.adt (gMutexSpec (.tvar 0))),
                  .loanShr 2 (.sym 0 (.adt (gMutexSpec (.tvar 0)))),
                  .loanShr 3 (.sym 1 (.adt (gMutexSpec (.tvar 0))))],
         projs := [], waitsOn := [], edgeOutIds := [],
         isImplicit := false, isPipe := false, noPureShr := false }] := rfl
  have hpv : swapViaGuardsGenDeriv.paramValsOf =
      [.borrowShr 2 (.adt (gMutexSpec (.tvar 0))),
       .borrowShr 3 (.adt (gMutexSpec (.tvar 0)))] := rfl
  dsimp only [LLBCSharp.initSymWrapITree, substGState, substGStateWith]
  rw [hΩ₀_abs, hpv]
  rfl

private theorem giveBackDataTy?_mutexGuard_none (R : List LLBC.RegionVar) (τ : LLBC.Ty)
    (ht_hb : τ.hasBorrows = false) :
    LLBCSharp.giveBackDataTy? R (.adt (mutexGuardSpec 0 τ)) = none := by
  have hgb := giveBackDataTyLLBC?_none_of_hasBorrows_false R τ ht_hb
  simp [LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys,
    LLBCSharp.giveBackDataTyList?, hgb, LLBCSharp.combinePairBackTy]

private theorem holeToITreeState_subst_inVar_borrowMut_sym {E : Effect}
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {u : LLBCSharp.Unnamed}
    {ℓ : LLBC.Loan} {σ : LLBCSharp.SymId} {τ_s : GTy}
    (hbor : Ω.lookupHole? (GHole.inVar (.unnamed u) .hole) = some (.borrowMut ℓ (.sym σ τ_s))) :
    LLBCSharp.holeToITreeState (E := E) (substGState tps θ Ω) (substGHole (GHole.inVar (.unnamed u) .hole)) =
      some (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub) := by
  simp only [GState.lookupHole?, Option.bind_eq_some_iff, GHole.lookupVal?] at hbor
  obtain ⟨v₀, hid, hv₀⟩ := hbor
  injection hv₀ with hv₀; subst hv₀
  simp [LLBCSharp.holeToITreeState, substGHole, substGValHole, LLBCSharp.State.lookup,
    substGState_lookupIdent?, hid, substGVal, substGValWith, LLBCSharp.Val.stripLoans]; rfl

private theorem holeToITreeState_subst_inVar_borrowMut_symB {E : Effect}
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {u : LLBCSharp.Unnamed}
    {ℓ : LLBC.Loan} {σ : LLBCSharp.SymId} {τ_s : GTy}
    (hbor : Ω.lookupHole? (GHole.inVar (.unnamed u) .hole) = some (.borrowMut ℓ (.symB σ τ_s))) :
    LLBCSharp.holeToITreeState (E := E) (substGState tps θ Ω) (substGHole (GHole.inVar (.unnamed u) .hole)) =
      some (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub) := by
  simp only [GState.lookupHole?, Option.bind_eq_some_iff, GHole.lookupVal?] at hbor
  obtain ⟨v₀, hid, hv₀⟩ := hbor
  injection hv₀ with hv₀; subst hv₀
  by_cases hb : (substGTySym θ τ_s).hasBorrows = true
  · simp [LLBCSharp.holeToITreeState, substGHole, substGValHole, LLBCSharp.State.lookup,
      substGState_lookupIdent?, hid, substGVal, substGValWith, hb, LLBCSharp.Val.stripLoans]; rfl
  · simp [LLBCSharp.holeToITreeState, substGHole, substGValHole, LLBCSharp.State.lookup,
      substGState_lookupIdent?, hid, substGVal, substGValWith, hb, LLBCSharp.Val.stripLoans]; rfl

private theorem lowerReorgGenCont_endMutBorrow_inVar_symB {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω Ω₁ Ω' : GState}
    {x : String} {u : LLBCSharp.Unnamed} {ℓ : LLBC.Loan} {τ_l τ_s : GTy} {σ : LLBCSharp.SymId}
    (hloan : Ω.lookupHole? (.inVar (.var x) .hole) = some (.loanMut ℓ τ_l))
    (hbor : Ω.lookupHole? (.inVar (.unnamed u) .hole) = some (.borrowMut ℓ (.symB σ τ_s)))
    (hnotInBor : (GHole.inVar (.unnamed u) .hole).insideBorrowedValue = false)
    (hnotInAbs : (GHole.inVar (.unnamed u) .hole).insideAbs = false)
    (hvalid : (GVal.symB σ τ_s).canEndMutBor = true)
    (hupd₁ : Ω.updateHole? (.inVar (.unnamed u) .hole) (.bot (.refMut 0 (GVal.symB σ τ_s).ty)) = some Ω₁)
    (hupd₂ : Ω₁.updateHole? (.inVar (.var x) .hole) (.symB σ τ_s) = some Ω')
    (hsize : sizeEqBool (GVal.symB σ τ_s).ty τ_l = true)
    (hty : (GVal.symB σ τ_s).ty.eqUpToRegions τ_l = true)
    (hplain_abs : (GHole.inVar (.var x) .hole).insideAbs = true →
      (GVal.symB σ τ_s).isPlain tps = true ∧ τ_l.hasBorrowsOf tps = false)
    (hnr : (GHole.inVar (.var x) .hole).insideAbs = true → τ_l.noRawPtrRegionsGen tps = true)
    (huniq : (GHole.inVar (.var x) .hole).UniqueAbsIn Ω)
    (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p = .pendingProjBorrows ℓ p.ty p.regions))
    {hnotStatic : (GHole.inVar (.var x) .hole).insideStaticAbs Ω = false}
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    lowerReorgGenCont tps θ
      (ReorgGen.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hty
        hplain_abs hnr huniq hnoPending hnotStatic) k ρ =
      ITree.bind (match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub)
        (fun dv => k (ρ.setVar (.prog x) dv)) := by
  dsimp only [lowerReorgGenCont, LLBCSharp.applyReorgEndMutITree]
  rw [holeToITreeState_subst_inVar_borrowMut_symB tps θ hbor]
  rfl

private theorem lowerReorgGenCont_endMutBorrow_inAbs_sym {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω Ω₁ Ω' : GState}
    {aid : LLBCSharp.AbsId} {idx : Nat} {u : LLBCSharp.Unnamed}
    {ℓ : LLBC.Loan} {τ_l τ_s : GTy} {σ : LLBCSharp.SymId}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hloan : Ω.lookupHole? (.inAbs aid idx .hole) = some (.loanMut ℓ τ_l))
    (hbor : Ω.lookupHole? (.inVar (.unnamed u) .hole) = some (.borrowMut ℓ (.sym σ τ_s)))
    (hnotInBor : (GHole.inVar (.unnamed u) .hole).insideBorrowedValue = false)
    (hnotInAbs : (GHole.inVar (.unnamed u) .hole).insideAbs = false)
    (hvalid : (GVal.sym σ τ_s).canEndMutBor = true)
    (hupd₁ : Ω.updateHole? (.inVar (.unnamed u) .hole) (.bot (.refMut 0 (GVal.sym σ τ_s).ty)) = some Ω₁)
    (hupd₂ : Ω₁.updateHole? (.inAbs aid idx .hole) (.sym σ τ_s) = some Ω')
    (hsize : sizeEqBool (GVal.sym σ τ_s).ty τ_l = true)
    (hty : (GVal.sym σ τ_s).ty.eqUpToRegions τ_l = true)
    (hplain_abs : (GHole.inAbs aid idx .hole).insideAbs = true →
      (GVal.sym σ τ_s).isPlain tps = true ∧ τ_l.hasBorrowsOf tps = false)
    (hnr : (GHole.inAbs aid idx .hole).insideAbs = true → τ_l.noRawPtrRegionsGen tps = true)
    (huniq : (GHole.inAbs aid idx .hole).UniqueAbsIn Ω)
    (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p = .pendingProjBorrows ℓ p.ty p.regions))
    {hnotStatic : (GHole.inAbs aid idx .hole).insideStaticAbs Ω = false}
    (huniq₁ : (GHole.inAbs aid idx .hole).UniqueAbsIn Ω₁)
    {Ac A'c : LLBCSharp.RegionAbs}
    (hAc : (substGState tps θ Ω).findAbs? aid = some Ac)
    (hA'c : (substGState tps θ Ω').findAbs? aid = some A'c)
    (hin_num : A'c.numLoansMutI = 0)
    (hin_plen : A'c.projLoansData = [])
    (hin_loans : Ac.loansMutData = [(ℓ, LLBCSharp.eraseTyData (substGTySym θ τ_l))])
    (hin_projs : Ac.projLoansData = [])
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    lowerReorgGenCont tps θ
      (ReorgGen.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hty
        hplain_abs hnr huniq hnoPending hnotStatic) k ρ =
      match ρ.getBack aid with
      | some backA =>
        ITree.bind (match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub)
          (fun dv_v => k (ρ.setBack aid (fun remVals => backA (dv_v :: remVals))))
      | none => ITree.ub := by
  dsimp only [lowerReorgGenCont, LLBCSharp.applyReorgEndMutITree]
  rw [holeToITreeState_subst_inVar_borrowMut_sym tps θ hbor]
  have huniq_b : GHole.UniqueAbsIn (.inVar (.unnamed u) .hole) Ω :=
    GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
  have hloan_c : (substGState tps θ Ω).lookup (substGHole (.inAbs aid idx .hole)) =
      some (.loanMut ℓ (substGTySym θ τ_l)) :=
    substGStateWith_lookupHole? false (fun _ => 0) tps θ her hloan
  have hbor_c : (substGState tps θ Ω).lookup (substGHole (.inVar (.unnamed u) .hole)) =
      some (.borrowMut ℓ (.sym σ (substGTySym θ τ_s))) :=
    substGStateWith_lookupHole? false (fun _ => 0) tps θ her hbor
  have hupd₁_c : (substGState tps θ Ω).update (substGHole (.inVar (.unnamed u) .hole))
        (.bot (.refMut 0 (substGTySym θ τ_s))) =
      some (substGState tps θ Ω₁) := by
    simpa [substGState, substGValWith, GVal.ty] using
      substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq_b hupd₁
  have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hupd₁
  have hupd₂_c : (substGState tps θ Ω₁).update (substGHole (.inAbs aid idx .hole))
        (.sym σ (substGTySym θ τ_s)) =
      some (substGState tps θ Ω') := by
    simpa [substGState, substGValWith] using
      substGStateWith_updateHole? false (fun _ => 0) tps θ her₁ huniq₁ hupd₂
  dsimp only [substGHole, substGValHole, LLBCSharp.Hole.root] at *
  rw [hAc, hloan_c, hbor_c]
  dsimp only [LLBCSharp.Val.ty]
  rw [hupd₁_c]; dsimp only
  rw [hupd₂_c]; dsimp only
  rw [hA'c]; dsimp only
  cases ρ.getBack aid with
  | none => rfl
  | some backA =>
    dsimp only
    congr 1; funext dv_v
    have hback : (fun remVals =>
        backA (List.map (LLBCSharp.lookupSlotDataVal
          (((LLBCSharp.SlotKey.loan ℓ, LLBCSharp.eraseTyData (substGTySym θ τ_l)), dv_v) ::
            A'c.inSlotData.zip remVals))
          Ac.inSlotData ++
          List.drop A'c.inSlotData.length remVals)) =
        fun remVals => backA (dv_v :: remVals) := by
      funext remVals
      simp [LLBCSharp.RegionAbs.inSlotData, hin_num, hin_plen, hin_loans, hin_projs,
        LLBCSharp.lookupSlotDataVal]
    exact congrArg (fun b => k (ρ.setBack aid b)) hback

private theorem applyChildOutsITree_eq_self {E : Effect} (prodId : LLBCSharp.AbsId)
    (edgeSlices : LLBCSharp.AbsId → List LLBC.DataVal)
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBCSharp.DataTy)
    (absList : List LLBCSharp.RegionAbs) (ρ : LLBCSharp.SemEnv E)
    (hno : ∀ C ∈ absList, prodId ∉ C.waitsOn) :
    LLBCSharp.applyChildOutsITree prodId edgeSlices edgeChildTys absList ρ = ρ := by
  induction absList generalizing ρ with
  | nil => rfl
  | cons C rest ih =>
    have hnot : C.waitsOn.contains prodId = false := by
      cases h : C.waitsOn.contains prodId
      · rfl
      · exact absurd (List.mem_of_elem_eq_true h) (hno C List.mem_cons_self)
    simp only [LLBCSharp.applyChildOutsITree, hnot, Bool.false_eq_true, ↓reduceIte]
    exact ih ρ (fun C' hC' => hno C' (List.mem_cons_of_mem C hC'))

private theorem substGRegionAbsWith?_waitsOn_not_mem (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) (B : GRegionAbs) (Bc : LLBCSharp.RegionAbs)
    (hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B = some Bc)
    {id : LLBCSharp.AbsId} (hnot : id ∉ B.waitsOn) :
    id ∉ Bc.waitsOn := by
  unfold substGRegionAbsWith? at hsub
  split at hsub
  · cases hsub
  · injection hsub with hEq; rw [← hEq]
    intro hmem
    simp only [List.mem_filter] at hmem
    exact hnot hmem.1

private theorem state_abs_subst_noWaiter {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {aid : LLBCSharp.AbsId}
    (hno : ∀ C ∈ Ω.abs, C.absId ≠ aid → aid ∉ C.waitsOn)
    (Bc : LLBCSharp.RegionAbs) (hBc : Bc ∈ ((substGState tps θ Ω).removeAbs aid).abs) :
    aid ∉ Bc.waitsOn := by
  simp only [LLBCSharp.State.removeAbs, substGState, substGStateWith, List.mem_filter,
    List.mem_filterMap] at hBc
  obtain ⟨⟨B, hB, hsub⟩, hmem⟩ := hBc
  have hne : B.absId ≠ aid := by
    have heq : Bc.absId = B.absId := by
      unfold substGRegionAbsWith? at hsub
      split at hsub
      · cases hsub
      · injection hsub with hEq; rw [← hEq]
    intro hba
    rw [heq, hba] at hmem
    simp at hmem
  exact substGRegionAbsWith?_waitsOn_not_mem false (fun _ => 0) tps θ _ B Bc hsub (hno B hB hne)

private theorem substGRegionAbsWith?_edgeOutTys_nil {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId} {A : GRegionAbs} {Ac : LLBCSharp.RegionAbs}
    (hsub : substGRegionAbsWith? false (fun _ => 0) tps θ keptIds A = some Ac)
    (hedge : A.edgeOutIds = []) : Ac.edgeOutTys = [] := by
  unfold substGRegionAbsWith? at hsub
  split at hsub
  · cases hsub
  · injection hsub with hEq; rw [← hEq]
    simp [hedge]

private theorem lowerReorgGenCont_endAbstraction_simple {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω Ω' : GState} {A : GRegionAbs}
    {rels : List (LLBCSharp.Unnamed × GVal)}
    (hA : Ω.lookupAbs? A.absId = some A) (hnoLoans : A.hasNoActiveLoans = true)
    (hwaits : A.waitsOn = []) (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (hrel : ReleaseAbsValsGen tps (Ω.removeAbs A.absId) A.vals Ω' rels)
    (hprojs : A.projs = []) (huniq : Ω.UniqueAbsAt A.absId)
    {hnotStatic : A.regions.contains LLBCSharp.staticRegion = false}
    (hner : A.isErased tps θ = false)
    (hedge : A.edgeOutIds = [])
    {pairs : List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty)}
    {Ω_mid_c : LLBCSharp.State}
    (hrel_eq : lowerReleaseValsAux θ ((substGState tps θ Ω).removeAbs A.absId) hrel =
      (pairs, [], [], Ω_mid_c))
    (hmid_abs : Ω_mid_c.abs = ((substGState tps θ Ω).removeAbs A.absId).abs)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    lowerReorgGenCont tps θ
      (ReorgGen.endAbstraction hA hnoLoans hwaits hnoWaiter hnoEdgeOut hrel hprojs huniq hnotStatic) k ρ =
      let keepIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
      match substGRegionAbs? tps θ keepIds A with
      | none => k ρ
      | some Ac =>
        match ρ.getBack A.absId with
        | some backA =>
          ITree.bind (backA []) fun outVals =>
            k (LLBCSharp.bindEndAbsPairs (outVals.take Ac.allOutSlotData.length) pairs 0 ρ)
        | none => ITree.ub := by
  dsimp only [lowerReorgGenCont]
  simp only [hner, Bool.false_eq_true, ↓reduceIte]
  let keepIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
  have hsub : ∃ Ac, substGRegionAbs? tps θ keepIds A = some Ac := by
    simp [substGRegionAbs?, substGRegionAbsWith?, hner]
  obtain ⟨Ac, hAc⟩ := hsub
  rw [hAc]
  dsimp only
  rw [hrel_eq]
  dsimp only [LLBCSharp.applyReorgEndAbsNestedITree, Generic.bindShrReleasesITree?,
    Option.getD, id_eq]
  have hno_c : ∀ Bc ∈ ((substGState tps θ Ω).removeAbs A.absId).abs, A.absId ∉ Bc.waitsOn :=
    state_abs_subst_noWaiter (fun C hC _ => hnoWaiter C hC)
  have hno_mid : ∀ Bc ∈ Ω_mid_c.abs, A.absId ∉ Bc.waitsOn := by
    rw [hmid_abs]; exact hno_c
  have hedge_c : Ac.edgeOutTys = [] := substGRegionAbsWith?_edgeOutTys_nil hAc hedge
  have hAbsId : Ac.absId = A.absId := by
    unfold substGRegionAbs? substGRegionAbsWith? at hAc
    split at hAc
    · cases hAc
    · injection hAc with hEq; rw [← hEq]
  rw [hAbsId]
  cases ρ.getBack A.absId with
  | none => rfl
  | some backA =>
    dsimp only
    congr 1; funext outVals
    simp only [hedge_c, LLBCSharp.sliceEdgeVals, List.find?, Option.elim]
    dsimp only [LLBCSharp.applyPendingLoanWrapsITree, LLBCSharp.applyProjLinksNestedITree]
    rw [applyChildOutsITree_eq_self _ _ _ _ _ hno_mid]

private theorem lowerReorgGenCont_endAbstractionNested_simple {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω Ω_mid Ω_p : GState} {A : GRegionAbs}
    {rels : List (LLBCSharp.Unnamed × GVal)}
    (hA : Ω.lookupAbs? A.absId = some A) (hnoLoans : A.hasNoActiveLoans = true)
    (hwaits : A.waitsOn = [])
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (hrel : ReleaseAbsValsGen tps (Ω.removeAbs A.absId) A.vals Ω_mid rels)
    (hfreshProjs : hrel.freshForProjsGen A.projs)
    (hrelProjs : ReleaseAbsProjsGen tps Ω_mid A.projs Ω_p)
    (huniq : Ω.UniqueAbsAt A.absId)
    {hnotStatic : A.regions.contains LLBCSharp.staticRegion = false}
    (hner : A.isErased tps θ = false)
    {pairs : List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty)}
    {nestedPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.SymId × LLBCSharp.Ty)}
    {Ω_mid_c Ω_p_c : LLBCSharp.State}
    (hrel_eq : lowerReleaseValsAux θ ((substGState tps θ Ω).removeAbs A.absId) hrel =
      (pairs, nestedPairs, [], Ω_mid_c))
    (hprojs_eq : lowerReleaseProjsAux tps θ Ω_mid_c hrelProjs = ([], Ω_p_c))
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    lowerReorgGenCont tps θ
      (ReorgGen.endAbstractionNested hA hnoLoans hwaits hnoEdgeOut hrel hfreshProjs hrelProjs huniq hnotStatic)
      k ρ =
      let keepIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
      match substGRegionAbs? tps θ keepIds A with
      | none => k ρ
      | some Ac =>
        let Ω_rem := (substGState tps θ Ω).removeAbs A.absId
        let edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBCSharp.DataTy :=
          fun pid cid => if pid == Ac.absId then Ac.edgeOutTysFor cid else Ω_p_c.edgeChildTysOf pid cid
        match ρ.getBack Ac.absId with
        | some backA =>
          ITree.bind (backA []) fun outVals =>
            let childVals := outVals.drop Ac.allOutSlotData.length
            let slices := LLBCSharp.sliceEdgeVals Ac.edgeOutTys childVals
            let edgeSlices : LLBCSharp.AbsId → List LLBC.DataVal := fun cid =>
              (slices.find? (fun p => p.1 == cid)).elim [] Prod.snd
            let ρ₁ := LLBCSharp.bindEndAbsPairs (outVals.take Ac.allOutSlotData.length) pairs 0 ρ
            let ρ₂ := LLBCSharp.applyPendingLoanWrapsITree edgeChildTys Ω_rem.abs nestedPairs ρ₁
            let ρ₄ := LLBCSharp.applyChildOutsITree Ac.absId edgeSlices edgeChildTys Ω_p_c.abs ρ₂
            k ρ₄
        | none => ITree.ub := by
  dsimp only [lowerReorgGenCont]
  simp only [hner, Bool.false_eq_true, ↓reduceIte]
  cases hsub : substGRegionAbs? tps θ
      ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
  | none => rfl
  | some Ac =>
    dsimp only
    rw [hrel_eq, hprojs_eq]
    dsimp only [LLBCSharp.applyReorgEndAbsNestedITree, Generic.bindShrReleasesITree?,
      Option.getD, id_eq, LLBCSharp.applyProjLinksNestedITree]
    rfl

private theorem synthStateRelGenITree_trans {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₁ Ω₂ : GState}
    (h₀₁ : StateRelGen tps Ω₀ Ω₁) (h₁₂ : StateRelGen tps Ω₁ Ω₂)
    (k : LLBCSharp.ContITree E R) :
    synthStateRelGenITree false (fun _ => 0) tps θ (.trans h₀₁ h₁₂) k =
      synthStateRelGenITree false (fun _ => 0) tps θ h₀₁
        (synthStateRelGenITree false (fun _ => 0) tps θ h₁₂ k) := rfl

private theorem synthStateRelGenITree_toAbs_empty {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω_l : GState}
    {u : LLBCSharp.Unnamed} {v : GVal}
    (hlook : Ω_l.lookupIdent? (.unnamed u) = some v)
    (hplain : v.hasNoLoansOrBorrows tps = true)
    (hnodup : (([] : List GRegionAbs).map GRegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ ([] : List GRegionAbs), Ω_l.FreshAbsId A.absId)
    (k : LLBCSharp.ContITree E R) :
    synthStateRelGenITree false (fun _ => 0) tps θ
      (StateRelGen.toAbs hlook (.empty hplain) hnodup hfresh) k = k := rfl

private theorem synthStateRelGenITree_moveValue_inVar_sym {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω_l Ω₁ : GState}
    {x : String} {u : LLBCSharp.Unnamed} {σ : LLBCSharp.SymId} {τ_s τ : GTy}
    (hlook : Ω_l.lookupHole? (GHole.inVar (.var x) .hole) = some (.sym σ τ_s))
    (hnoOuter : (GVal.sym σ τ_s).hasOuterLoan = false)
    (hnotInBor : (GHole.inVar (.var x) .hole).insideBorrowedValue = false)
    (hnotInAbs : (GHole.inVar (.var x) .hole).insideAbs = false)
    (hupd : Ω_l.updateHole? (.inVar (.var x) .hole) (.bot τ) = some Ω₁)
    (hfresh : Ω₁.lookupIdent? (.unnamed u) = none)
    (hsize : sizeEqBool (GVal.sym σ τ_s).ty τ = true)
    (hnotBot : (GVal.sym σ τ_s).isBot = false)
    (hty : (GVal.sym σ τ_s).ty.eqUpToRegions τ = true)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    synthStateRelGenITree false (fun _ => 0) tps θ
      (StateRelGen.moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty) k ρ =
      ITree.bind (match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub)
        (fun dv => k (ρ.setVar (.anon u) dv)) := by
  have hlook_c : (substGStateWith false (fun _ => 0) tps θ Ω_l).lookup (.id (.var x)) =
      some (.sym σ (substGTySym θ τ_s)) := by
    simp only [GState.lookupHole?, Option.bind_eq_some_iff, GHole.lookupVal?] at hlook
    obtain ⟨v₀, hid, hv₀⟩ := hlook
    injection hv₀ with hv₀; subst hv₀
    simp [LLBCSharp.State.lookup, substGStateWith_lookupIdent?, hid, substGValWith]
  dsimp only [synthStateRelGenITree, holeOrFallbackReaderITree, substGHole, substGValHole,
    LLBCSharp.holeToITreeState]
  rw [hlook_c]
  rfl

private theorem synthStateRelGenITree_mergeAbs_simple {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω_l : GState} {A₀ A₁ A : GRegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbsGen A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : LLBC.Loan, A₁.containsBorrowShrRes ℓ = true → A.containsBorrowShrRes ℓ = false →
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ = false)
    (hnoDupMut : ∀ ℓ : LLBC.Loan, A₀.containsLoanMut ℓ = true → A.containsLoanMut ℓ = false →
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = false)
    (hnoUncancMut : ∀ ℓ : LLBC.Loan, A₀.containsLoanMut ℓ = true → A₁.containsBorrowMut ℓ = true →
      A.containsLoanMut ℓ = false)
    (hnoUncancProj : ∀ (σ : LLBCSharp.SymId) (τ₀ τ₁ : GTy) (R₀ R₁ : List LLBC.RegionVar),
      GAbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs → GAbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
      GAbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ GAbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (huniqProjCancel : A₀.uniqProjCancelGen A₁ = true) (hwaits₀ : A₀.waitsOn = []) (hwaits₁ : A₁.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn)
    (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, GAbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (GVal.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ GVal.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
        GVal.borrowMut ℓ (.ignored τ) ∈ A.vals)
    (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, GAbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = true ∨ A₁.containsLoanMut ℓ = true) → A.containsLoanMut ℓ = true)
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = false) (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = false)
    (hchild₀ : A₀.edgeOutIds = []) (hchild₁ : A₁.edgeOutIds = [])
    {hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true}
    (hner₀ : A₀.isErased tps θ = false) (hner₁ : A₁.isErased tps θ = false)
    (hner : A.isErased tps θ = false)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (b₀ b₁ : LLBCSharp.BackClosure E)
    (hb₀ : ρ.getBack A₀.absId = some b₀) (hb₁ : ρ.getBack A₁.absId = some b₁)
    (res : ITree (BaseE ⊕ₑ E) R)
    (hk : ∀ back', k (ρ.setBack A.absId back') = res) :
    synthStateRelGenITree false (fun _ => 0) tps θ
      (StateRelGen.mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
        hnoUncancMut hnoUncancProj hdisjProjBorrows huniqProjCancel hwaits₀ hwaits₁ hnoWaiter
        hnoCancelBorrow hnoCancelLoan hnoPending₀ hnoPending₁ hchild₀ hchild₁ hnoImpStatic) k ρ = res := by
  dsimp only [synthStateRelGenITree]
  simp only [hner₀, hner₁, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hfind₀ : (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₀.absId =
      substGRegionAbsWith? false (fun _ => 0) tps θ
        ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A₀ :=
    substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA₀ hner₀
  have hfind₁ : (substGStateWith false (fun _ => 0) tps θ Ω_l).findAbs? A₁.absId =
      substGRegionAbsWith? false (fun _ => 0) tps θ
        ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A₁ :=
    substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA₁ hner₁
  have hsub₀ : ∃ A₀_c, substGRegionAbsWith? false (fun _ => 0) tps θ
      ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A₀ = some A₀_c := by
    simp [substGRegionAbsWith?, hner₀]
  have hsub₁ : ∃ A₁_c, substGRegionAbsWith? false (fun _ => 0) tps θ
      ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A₁ = some A₁_c := by
    simp [substGRegionAbsWith?, hner₁]
  have hsub : ∃ A_c, substGRegionAbsWith? false (fun _ => 0) tps θ
      ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]) A = some A_c := by
    simp [substGRegionAbsWith?, hner]
  obtain ⟨A₀_c, hA₀_c⟩ := hsub₀
  obtain ⟨A₁_c, hA₁_c⟩ := hsub₁
  obtain ⟨A_c, hA_c⟩ := hsub
  have hid₀ : A₀_c.absId = A₀.absId := by
    unfold substGRegionAbsWith? at hA₀_c; split at hA₀_c; cases hA₀_c; injection hA₀_c with hEq; rw [← hEq]
  have hid₁ : A₁_c.absId = A₁.absId := by
    unfold substGRegionAbsWith? at hA₁_c; split at hA₁_c; cases hA₁_c; injection hA₁_c with hEq; rw [← hEq]
  have hid : A_c.absId = A.absId := by
    unfold substGRegionAbsWith? at hA_c; split at hA_c; cases hA_c; injection hA_c with hEq; rw [← hEq]
  rw [hfind₀, hfind₁, hA₀_c, hA₁_c, hA_c]
  dsimp only [LLBCSharp.synthesizeMergeAbsITree]
  rw [hid₁, hid₀, hid, hb₁, hb₀]
  exact hk _

private theorem erasedAbsEmptyVals_of_all_nonempty_regions (θ : TySubst) {Ω : GState}
    (h : Ω.abs.all (fun A => !A.regions.isEmpty) = true) :
    ErasedAbsEmptyVals swapViaGuardsGenDecl.tyParams θ Ω := by
  intro A hA her
  have hall := List.all_eq_true.mp h A hA
  exfalso
  cases hregs : A.regions with
  | nil => simp [hregs] at hall
  | cons r rs =>
    simp [GRegionAbs.isErased, hregs, mapRegion, swapViaGuardsGenDecl] at her

private theorem applyAssignITree_var_mutBorrow {E : Effect} {R : Type}
    (Ω : LLBCSharp.State) (dest src : String) (τ_d τ_s : LLBCSharp.Ty)
    (v : LLBCSharp.Val) (τ_b : LLBCSharp.Ty) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyAssignITree Ω (.var dest τ_d) (.mutBorrow (.var src τ_s))
      v (.bot τ_b) u k ρ =
      ITree.bind (match ρ.getVar (.prog src) with | some dv => .ret dv | none => ITree.ub)
        (fun dv => k (ρ.setVar (.prog dest) dv)) := by
  simp only [LLBCSharp.applyAssignITree, LLBCSharp.Val.isBot, ↓reduceIte,
    LLBCSharp.translateRvalITree, LLBCSharp.translatePlaceITree,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.Place.rootVar]
  cases ρ.getVar (.prog src) <;> simp [ITree.bind_ret, ITree.bind_ub] <;> rfl

private theorem applyAssignITree_var_litUnit {E : Effect} {R : Type}
    (Ω : LLBCSharp.State) (dest : String) (τ_d : LLBCSharp.Ty)
    (v : LLBCSharp.Val) (τ_b : LLBCSharp.Ty) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyAssignITree Ω (.var dest τ_d) (.op (.lit .unit))
      v (.bot τ_b) u k ρ =
      LLBCSharp.bindValSymsValITree v (.lit .unit)
        (fun ρ_sym => k (ρ_sym.setVar (.prog dest) (.lit .unit))) ρ := by
  simp only [LLBCSharp.applyAssignITree, LLBCSharp.Val.isBot, ↓reduceIte,
    LLBCSharp.translateRvalITree, LLBCSharp.translateOperandITree, LLBCSharp.evalLitData,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.Place.rootVar]
  erw [ITree.bind_ret]
  congr 1; funext ρ_sym
  erw [ITree.bind_ret]

private theorem applyCallSymbolicITree_var1_noMut {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω : LLBCSharp.State)
    (dest arg : String) (τ_d τ_a : LLBCSharp.Ty)
    (fnName : LLBCSharp.FunName) (fd : LLBCSharp.FunDecl)
    (hmut : fd.hasNonStaticMutSignature = false) (f_sem : LLBCSharp.FnSem E) (hf : fnEnv fnName = some f_sem)
    (A : LLBCSharp.RegionAbs) (hb_mut : A.borrowMutDataTys = [])
    (v_out : LLBCSharp.Val) (hexp : v_out.expandShrLoans [A] = v_out)
    (τ_b : LLBCSharp.Ty) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyCallSymbolicITree fnEnv Ω (.var dest τ_d) fnName [.move (.var arg τ_a)]
      fd [A] v_out (.bot τ_b) u k ρ =
      ITree.bind (match ρ.getVar (.prog arg) with | some dv => .ret dv | none => ITree.ub)
        (fun dv_arg =>
          ITree.bind (ITree.later (f_sem [dv_arg])) fun
            | .inl (dv_ret, _) =>
              LLBCSharp.bindValSymsValITree v_out dv_ret
                (fun ρ_sym => k (ρ_sym.setVar (.prog dest) dv_ret))
                (ρ.setBack A.absId (fun _ => .ret []))
            | .inr _ => ITree.ub) := by
  simp only [LLBCSharp.applyCallSymbolicITree, LLBCSharp.runCallOkBranch,
    LLBCSharp.Val.isBot, ↓reduceIte,
    LLBCSharp.EvalArgsListITree, LLBCSharp.translateOperandITree, LLBCSharp.translatePlaceITree,
    hf, hmut, Bool.false_eq_true, hexp, LLBCSharp.bindDefaultCallBacks, hb_mut, List.map_nil,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.Place.rootVar]
  cases ρ.getVar (.prog arg) with
  | none => simp [ITree.bind_ub]
  | some dv_arg =>
    simp only [ITree.bind_ret]
    congr 1

private theorem applyCallSymbolicITree_guardDerefMut {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω : LLBCSharp.State)
    (dest arg : String) (τ_d τ_a : LLBCSharp.Ty)
    (fnName : LLBCSharp.FunName) (fd : LLBCSharp.FunDecl)
    (hmut : fd.hasNonStaticMutSignature = true)
    (hni : fd.nestedInnerRegions = [0])
    (hregs : fd.regions = [1, 0])
    (hmain_out : fd.mainOutDataTysAt 0 = [])
    (f_sem : LLBCSharp.FnSem E) (hf : fnEnv fnName = some f_sem)
    (A_m1 A_p0 A_m0 : LLBCSharp.RegionAbs)
    (hm0_out : A_m0.allOutSlotData = [])
    (hs0 : A_m1.isStatic = false) (hs1 : A_p0.isStatic = false) (hs2 : A_m0.isStatic = false)
    (v_out : LLBCSharp.Val) (hexp : v_out.expandShrLoans [A_m1, A_p0, A_m0] = v_out)
    (τ_b : LLBCSharp.Ty) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyCallSymbolicITree fnEnv Ω (.var dest τ_d) fnName [.move (.var arg τ_a)]
      fd [A_m1, A_p0, A_m0] v_out (.bot τ_b) u k ρ =
      ITree.bind (match ρ.getVar (.prog arg) with | some dv => .ret dv | none => ITree.ub)
        (fun dv_arg =>
          ITree.bind (ITree.later (f_sem [dv_arg])) fun
            | .inl (dv_ret, [b_m1, b_p0, b_m0]) =>
              LLBCSharp.bindValSymsValITree v_out dv_ret
                (fun ρ_sym => k (ρ_sym.setVar (.prog dest) dv_ret))
                (((ρ.setBack A_m1.absId b_m1).setBack A_p0.absId b_p0).setBack A_m0.absId b_m0)
            | _ => ITree.ub) := by
  have hni0 : fd.nestedInnerRegions.contains 0 = true := by simp [hni]
  have hni1 : fd.nestedInnerRegions.contains 1 = false := by simp [hni]
  simp only [LLBCSharp.applyCallSymbolicITree, LLBCSharp.runCallOkBranch,
    LLBCSharp.Val.isBot, ↓reduceIte,
    LLBCSharp.EvalArgsListITree, LLBCSharp.translateOperandITree, LLBCSharp.translatePlaceITree,
    hf, hmut, hexp, LLBCSharp.bindCallBacksFor, LLBCSharp.bindStaticCallBacks,
    hs0, hs1, hs2, List.filter, Bool.not_false, hni, List.isEmpty_cons, Bool.false_eq_true,
    hregs, LLBCSharp.translatePlaceUpdateITree, LLBCSharp.Place.rootVar]
  cases ρ.getVar (.prog arg) with
  | none => simp [ITree.bind_ub]
  | some dv_arg =>
    simp only [ITree.bind_ret]
    congr 1; funext out
    rcases out with ⟨dv_ret, backs⟩ | _
    · rcases backs with _ | ⟨b_m1, _ | ⟨b_p0, _ | ⟨b_m0, _ | ⟨b4, bs⟩⟩⟩⟩ <;>
        simp [LLBCSharp.bindCallBacksNestedAux, hni, hmain_out, hm0_out]
    · rfl

private theorem applyCallSymbolicITree_memSwap {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω : LLBCSharp.State)
    (dest arg1 arg2 : String) (τ_d τ_1 τ_2 : LLBCSharp.Ty)
    (fnName : LLBCSharp.FunName) (fd : LLBCSharp.FunDecl)
    (hmut : fd.hasNonStaticMutSignature = true)
    (hni : fd.nestedInnerRegions = [])
    (f_sem : LLBCSharp.FnSem E) (hf : fnEnv fnName = some f_sem)
    (A0 A1 : LLBCSharp.RegionAbs)
    (hs0 : A0.isStatic = false) (hs1 : A1.isStatic = false)
    (v_out : LLBCSharp.Val) (hexp : v_out.expandShrLoans [A0, A1] = v_out)
    (τ_b : LLBCSharp.Ty) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyCallSymbolicITree fnEnv Ω (.var dest τ_d) fnName
      [.move (.var arg1 τ_1), .move (.var arg2 τ_2)]
      fd [A0, A1] v_out (.bot τ_b) u k ρ =
      ITree.bind (match ρ.getVar (.prog arg1) with | some dv => .ret dv | none => ITree.ub)
        (fun dv1 =>
          ITree.bind (match ρ.getVar (.prog arg2) with | some dv => .ret dv | none => ITree.ub)
            fun dv2 =>
              ITree.bind (ITree.later (f_sem [dv1, dv2])) fun
                | .inl (dv_ret, [b0, b1]) =>
                  LLBCSharp.bindValSymsValITree v_out dv_ret
                    (fun ρ_sym => k (ρ_sym.setVar (.prog dest) dv_ret))
                    ((ρ.setBack A0.absId b0).setBack A1.absId b1)
                | _ => ITree.ub) := by
  simp only [LLBCSharp.applyCallSymbolicITree, LLBCSharp.runCallOkBranch,
    LLBCSharp.Val.isBot, ↓reduceIte,
    LLBCSharp.EvalArgsListITree, LLBCSharp.translateOperandITree, LLBCSharp.translatePlaceITree,
    hf, hmut, hexp, LLBCSharp.bindCallBacksFor, LLBCSharp.bindStaticCallBacks,
    hs0, hs1, List.filter, Bool.not_false, hni, List.isEmpty_nil, ↓reduceIte,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.Place.rootVar]
  cases ρ.getVar (.prog arg1) with
  | none => simp [ITree.bind_ub]
  | some dv1 =>
    simp only [ITree.bind_ret]
    cases ρ.getVar (.prog arg2) with
    | none => simp [ITree.bind_ub]
    | some dv2 =>
      simp only [ITree.bind_ret]
      congr 1; funext out
      rcases out with ⟨dv_ret, backs⟩ | _
      · rcases backs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, bs⟩⟩⟩ <;> simp [LLBCSharp.bindCallBacks]
      · rfl

private theorem mutexLock_hasMutSig_false (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false) :
    (mutexLockSigOf τ "mutex_lock").toSymbolicStub.hasNonStaticMutSignature = false := by
  apply hasNonStaticMutSignature_false_of_hasMutSignature_false
  have hm_any : ∀ R, LLBC.Ty.hasMutBorrowsIn R τ = false :=
    fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  simp [mutexLockSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
    LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
    LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, mutexSpec, hm_any]

private theorem guardDrop_hasMutSig_false (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false) :
    (guardDropSigOf τ "guard_drop").toSymbolicStub.hasNonStaticMutSignature = false := by
  apply hasNonStaticMutSignature_false_of_hasMutSignature_false
  have hm_any : ∀ R, LLBC.Ty.hasMutBorrowsIn R τ = false :=
    fun R => llbcTy_hasMutBorrowsIn_false_of_sym hnb R
  simp [guardDropSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
    LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows,
    LLBC.AdtSpec.hasMutBorrowsIn, LLBC.TyList.hasMutBorrowsIn, mutexGuardSpec, hm_any]

private theorem guardDerefMut_mainOutDataTysAt_zero (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false) :
    (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.mainOutDataTysAt 0 = [] := by
  have hgb := giveBackDataTy?_mutexGuard_none [0] τ ht_hb
  simp [LLBCSharp.FunDecl.mainOutDataTysAt,
    guardDerefMutSigOf, LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.FunDecl.backOutDataTysAt,
    LLBCSharp.Ty.directMutDataTysAt, LLBCSharp.Ty.projMutDataTysAt,
    LLBCSharp.Ty.nestedMutInnerDataTysAt, hgb]

private theorem synthSymEvalStmtGenITree_callSymbolic {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    {Ω₀ Ω_n Ω_abs Ω' : GState} {dest : GPlace} {fnName : LLBCSharp.FunName}
    {args : List GOperand} {onUnwind : GStmt} {sig : GFunSig} {tyInst : TyVar → GTy}
    {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {argVals : List GVal} {newAbs : List GRegionAbs} {v_out v_p : GVal} {u : LLBCSharp.Unnamed}
    (hname : sig.name = fnName)
    (hsig : sig ∈ gexterns ∨ ∃ gfd ∈ gprog, sig =
      { name := gfd.name, tyParams := gfd.tyParams, regions := gfd.regions,
        params := gfd.params, retTy := gfd.retTy, outlives := gfd.outlives })
    (houtlives : sig.outlives = []) (hnodupRegs : (sig.regions.map regMap).Nodup)
    (hregDisjImp : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r ∈ tp.implicitRegion, r ∉ sig.regions.map regMap)
    (htyInst : ValidTyInstGen tps (sig.regions.map regMap) sig.tyParams tyInst regMap)
    (hret_regs : ∀ ρ ∈ sig.retTy.allExplicitRegions, ρ = LLBCSharp.staticRegion ∨ ρ ∈ sig.regions)
    (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n)
    (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs)
    (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω') (hfresh : Ω'.lookupIdent? (.unnamed u) = none)
    {hnoUnw : sig.noUnwind = Bool.true ∨ gprog.mayUnwindGen gexterns fnName = Bool.false}
    (k : LLBCSharp.ContITree E R) :
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ
      (SymEvalStmtGen.callSymbolic (onUnwind := onUnwind) hname hsig houtlives hnodupRegs
        hregDisjImp htyInst hret_regs hargs hinst hupd hfresh hnoUnw) [k] =
      match prog.findFun? fnName with
      | none => fun _ => ITree.ub
      | some fd =>
        LLBCSharp.applyCallSymbolicITree fnEnv (substGState tps θ Ω₀) (substGPlaceSym θ dest)
          fnName (args.map (substGOperandSym θ)) fd
          (newAbs.filterMap (substGRegionAbs? tps θ
            ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)))
          (substGVal θ v_out) (substGVal θ v_p) u k := rfl

private theorem synthSymEvalStmtGenITree_assign {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    {Ω Ω' Ω'' : GState} {p : GPlace} {rv : GRval} {v v_p : GVal} {u : LLBCSharp.Unnamed}
    (hrv : EvalRvalGen tps Ω rv v Ω') (hupd : UpdatePlaceGen Ω' p v v_p Ω'')
    (hfresh : Ω''.lookupIdent? (.unnamed u) = none)
    (k : LLBCSharp.ContITree E R) :
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ
      (@SymEvalStmtGen.assign tps gprog gexterns Ω Ω' Ω'' p rv v v_p u hrv hupd hfresh) [k] =
      LLBCSharp.applyAssignITree (substGState tps θ Ω) (substGPlaceSym θ p)
        (substGRvalSym θ rv) (substGVal θ v) (substGVal θ v_p) u k := rfl

private theorem synthSymEvalStmtGenITree_ret {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (Ω : GState) (k : LLBCSharp.ContITree E R) :
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ
      (@SymEvalStmtGen.ret tps gprog gexterns Ω) [k] = k := rfl

private theorem substGPlaceSym_var (θ : TySubst) (x : String) (τ : GTy) :
    substGPlaceSym θ (.var x τ) = .var x (substGTySym θ τ) := rfl

private theorem substGOperandSym_move (θ : TySubst) (p : GPlace) :
    substGOperandSym θ (.move p) = .move (substGPlaceSym θ p) := rfl

private theorem substGOperandSym_copy (θ : TySubst) (p : GPlace) :
    substGOperandSym θ (.copy p) = .copy (substGPlaceSym θ p) := rfl

private theorem substGRvalSym_mutBorrow (θ : TySubst) (p : GPlace) :
    substGRvalSym θ (.mutBorrow p) = .mutBorrow (substGPlaceSym θ p) := rfl

private theorem substGRvalSym_op_unit (θ : TySubst) :
    substGRvalSym θ (.op (.lit .unit)) = .op (.lit .unit) := rfl

private theorem substGVal_bot (θ : TySubst) (τ : GTy) :
    substGVal θ (.bot τ) = .bot (substGTySym θ τ) := rfl

private theorem substGVal_symB_ite (θ : TySubst) (σ : LLBCSharp.SymId) (τg : GTy) :
    substGVal θ (.symB σ τg) =
      if (substGTySym θ τg).hasBorrows then .symB σ (substGTySym θ τg)
      else .sym σ (substGTySym θ τg) := by
  simp [substGVal, substGValWith]

private theorem substGVal_sym_eq (θ : TySubst) (σ : LLBCSharp.SymId) (τg : GTy) :
    substGVal θ (.sym σ τg) = .sym σ (substGTySym θ τg) := by
  simp [substGVal, substGValWith]

private theorem substGVal_borrowMut_eq (θ : TySubst) (ℓ : LLBC.Loan) (v : GVal) :
    substGVal θ (.borrowMut ℓ v) = .borrowMut ℓ (substGVal θ v) := by
  simp [substGVal, substGValWith]

private theorem bindValSymsValITree_sym {E : Effect} {R : Type}
    (σ : LLBCSharp.SymId) (τc : LLBCSharp.Ty)
    (dv : LLBC.DataVal) (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.bindValSymsValITree (.sym σ τc) dv k ρ =
      k (ρ.setVar (.sym σ) dv) := rfl

private theorem expandShrLoans_sym (σ : LLBCSharp.SymId)
    (τc : LLBCSharp.Ty) (As : List LLBCSharp.RegionAbs) :
    (LLBCSharp.Val.sym σ τc).expandShrLoans As = .sym σ τc := rfl

private theorem bindValSymsValITree_ite_sym {E : Effect} {R : Type}
    (b : Bool) (σ : LLBCSharp.SymId) (τc : LLBCSharp.Ty)
    (dv : LLBC.DataVal) (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.bindValSymsValITree (if b = true then .symB σ τc else .sym σ τc) dv k ρ =
      k (ρ.setVar (.sym σ) dv) := by
  cases b <;> rfl

private theorem bindValSymsValITree_borrowMut_sym {E : Effect} {R : Type}
    (ℓ : LLBC.Loan) (σ : LLBCSharp.SymId) (τc : LLBCSharp.Ty)
    (dv : LLBC.DataVal) (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.bindValSymsValITree (.borrowMut ℓ (.sym σ τc)) dv k ρ =
      k (ρ.setVar (.sym σ) dv) := rfl

private theorem expandShrLoans_ite_sym (b : Bool) (σ : LLBCSharp.SymId) (τc : LLBCSharp.Ty)
    (As : List LLBCSharp.RegionAbs) :
    (if b = true then LLBCSharp.Val.symB σ τc else .sym σ τc).expandShrLoans As =
      if b = true then .symB σ τc else .sym σ τc := by
  cases b <;> rfl

private theorem expandShrLoans_borrowMut_sym (ℓ : LLBC.Loan) (σ : LLBCSharp.SymId)
    (τc : LLBCSharp.Ty) (As : List LLBCSharp.RegionAbs) :
    (LLBCSharp.Val.borrowMut ℓ (.sym σ τc)).expandShrLoans As =
      .borrowMut ℓ (.sym σ τc) := rfl

private def substGAbsOf (θ : TySubst) (keptIds : List LLBCSharp.AbsId)
    (A : GRegionAbs) : LLBCSharp.RegionAbs :=
  { absId := A.absId
    regions := A.regions.flatMap (mapRegion swapViaGuardsGenDecl.tyParams θ)
    vals := A.vals.map (substGValWith false (fun _ => 0) θ)
    projs := A.projs.filterMap (substGAbsProj? swapViaGuardsGenDecl.tyParams θ)
    waitsOn := A.waitsOn.filter (fun x => decide (x ∈ keptIds))
    edgeOutTys := (A.edgeOutIds.filter (fun x => decide (x ∈ keptIds))).map (fun x => (x, []))
    noPureShr := A.noPureShr }

private theorem substGRegionAbs?_not_erased_svg (θ : TySubst) (keptIds : List LLBCSharp.AbsId)
    (A : GRegionAbs) (hreg : A.regions ≠ []) :
    substGRegionAbs? swapViaGuardsGenDecl.tyParams θ keptIds A =
      some (substGAbsOf θ keptIds A) := by
  have hner : A.isErased swapViaGuardsGenDecl.tyParams θ = false := by
    cases h : A.regions with
    | nil => exact absurd h hreg
    | cons r rs => simp [GRegionAbs.isErased, h, mapRegion, swapViaGuardsGenDecl]
  simp [substGRegionAbs?, substGRegionAbsWith?, substGAbsOf, hner]

private theorem svg_newAbs_1_eq (θ : TySubst) (A : GRegionAbs) (hreg : A.regions ≠ []) :
    [A].filterMap (substGRegionAbs? swapViaGuardsGenDecl.tyParams θ
      (([A].filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId)) =
    [substGAbsOf θ
      (([A].filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId) A] := by
  simp only [List.filterMap]
  rw [substGRegionAbs?_not_erased_svg θ _ A hreg]

private theorem svg_newAbs_2_eq (θ : TySubst) (A₀ A₁ : GRegionAbs)
    (h0 : A₀.regions ≠ []) (h1 : A₁.regions ≠ []) :
    let ks := ([A₀, A₁].filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId
    [A₀, A₁].filterMap (substGRegionAbs? swapViaGuardsGenDecl.tyParams θ ks) =
      [substGAbsOf θ ks A₀, substGAbsOf θ ks A₁] := by
  intro ks
  simp only [List.filterMap]
  rw [substGRegionAbs?_not_erased_svg θ ks A₀ h0, substGRegionAbs?_not_erased_svg θ ks A₁ h1]

private theorem svg_newAbs_3_eq (θ : TySubst) (A₀ A₁ A₂ : GRegionAbs)
    (h0 : A₀.regions ≠ []) (h1 : A₁.regions ≠ []) (h2 : A₂.regions ≠ []) :
    let ks := ([A₀, A₁, A₂].filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId
    [A₀, A₁, A₂].filterMap (substGRegionAbs? swapViaGuardsGenDecl.tyParams θ ks) =
      [substGAbsOf θ ks A₀, substGAbsOf θ ks A₁, substGAbsOf θ ks A₂] := by
  intro ks
  simp only [List.filterMap]
  rw [substGRegionAbs?_not_erased_svg θ ks A₀ h0, substGRegionAbs?_not_erased_svg θ ks A₁ h1,
    substGRegionAbs?_not_erased_svg θ ks A₂ h2]

private def gValIsShallowBorrowShr : GVal → Bool
  | .borrowShr _ _ => true
  | _ => false

private def gProjIsProjLoans : GAbsProj → Bool
  | .projLoans _ _ _ => true
  | _ => false

private theorem borrowMutDataTys_substGAbsOf_nil (θ : TySubst) (ks : List LLBCSharp.AbsId)
    (A : GRegionAbs) (hv : A.vals.all gValIsShallowBorrowShr = true)
    (hp : A.projs.all gProjIsProjLoans = true) :
    (substGAbsOf θ ks A).borrowMutDataTys = [] := by
  have hb_vals : (substGAbsOf θ ks A).borrowsMutData = [] := by
    suffices ∀ vs : List GVal, vs.all gValIsShallowBorrowShr = true →
        (vs.map (substGValWith false (fun _ => 0) θ)).flatMap LLBCSharp.Val.activeBorrowsMutData = [] by
      exact this A.vals hv
    intro vs hvs
    induction vs with
    | nil => rfl
    | cons v tl ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hvs
      cases v with
      | borrowShr _ _ => simp [substGValWith, LLBCSharp.Val.activeBorrowsMutData, ih hvs.2]
      | _ => cases hvs.1
  have hb_projs : (substGAbsOf θ ks A).projBorrowsData = [] := by
    suffices ∀ ps : List GAbsProj, ps.all gProjIsProjLoans = true →
        (ps.filterMap (substGAbsProj? swapViaGuardsGenDecl.tyParams θ)).filterMap
          LLBCSharp.AbsProj.projBorrowsSlotData? = [] by
      exact this A.projs hp
    intro ps hps
    induction ps with
    | nil => rfl
    | cons p tl ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hps
      cases p with
      | projLoans σ τ R =>
        simp only [List.filterMap_cons]
        cases hsub : substGAbsProj? swapViaGuardsGenDecl.tyParams θ (.projLoans σ τ R) with
        | none => exact ih hps.2
        | some pc =>
          simp only [substGAbsProj?] at hsub
          split at hsub
          · cases hsub
          · cases hsub
            exact ih hps.2
      | _ => cases hps.1
  simp [LLBCSharp.RegionAbs.borrowMutDataTys, hb_vals, hb_projs]

private def gProjIsGuardBorrow0 : GAbsProj → Bool
  | .projBorrows _ τp R => decide (τp = .adt (gMutexGuardSpec 0 (.tvar 0)) ∧ R = [0])
  | _ => false

private theorem allOutSlotData_substGAbsOf_guard_nil (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    (ks : List LLBCSharp.AbsId) (A : GRegionAbs)
    (hv : A.vals.isEmpty = true) (hp : A.projs.all gProjIsGuardBorrow0 = true) :
    (substGAbsOf (fun _ => τ) ks A).allOutSlotData = [] := by
  have hv_nil : A.vals = [] := List.isEmpty_iff.mp hv
  have hbm : (substGAbsOf (fun _ => τ) ks A).borrowsMutData = [] := by
    simp [LLBCSharp.RegionAbs.borrowsMutData, substGAbsOf, hv_nil]
  have hp_nil : (substGAbsOf (fun _ => τ) ks A).projBorrowsData = [] ∧
      (substGAbsOf (fun _ => τ) ks A).pendingProjBorrowsData = [] := by
    suffices ∀ ps : List GAbsProj, ps.all gProjIsGuardBorrow0 = true →
        (ps.filterMap (substGAbsProj? swapViaGuardsGenDecl.tyParams (fun _ => τ))).filterMap
          LLBCSharp.AbsProj.projBorrowsSlotData? = [] ∧
        (ps.filterMap (substGAbsProj? swapViaGuardsGenDecl.tyParams (fun _ => τ))).filterMap
          LLBCSharp.AbsProj.pendingProjBorrowsSlotData? = [] by
      exact this A.projs hp
    intro ps hps
    induction ps with
    | nil => exact ⟨rfl, rfl⟩
    | cons p tl ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hps
      have ⟨ih1, ih2⟩ := ih hps.2
      cases p with
      | projBorrows σ τp R =>
        simp only [gProjIsGuardBorrow0, decide_eq_true_eq] at hps
        obtain ⟨rfl, rfl⟩ := hps.1
        have hreg0 : ([0] : List LLBC.RegionVar).flatMap
            (mapRegion swapViaGuardsGenDecl.tyParams (fun _ => τ)) = [0] := by
          simp [mapRegion, swapViaGuardsGenDecl]
        have hτ_eq : substGTySym (fun _ => τ) (.adt (gMutexGuardSpec 0 (.tvar 0))) =
            toSymbolicTy (.adt (mutexGuardSpec 0 τ)) := by
          simp [substGTySym, substGTy, substGAdtSpec_gMutexGuardSpec]
        have hgb := giveBackDataTy?_mutexGuard_none [0] τ ht_hb
        simp only [List.filterMap_cons, substGAbsProj?, hreg0, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, LLBCSharp.AbsProj.projBorrowsSlotData?, hτ_eq,
          LLBCSharp.AbsProj.pendingProjBorrowsSlotData?]
        erw [hgb]
        exact ⟨ih1, ih2⟩
      | _ => cases hps.1
  simp [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData, hbm, hp_nil.1, hp_nil.2]

private theorem lowerReorgGenCont_trans {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₁ Ω₂ : GState}
    (h₀₁ : ReorgGen tps Ω₀ Ω₁) (h₁₂ : ReorgGen tps Ω₁ Ω₂)
    (k : LLBCSharp.ContITree E R) :
    lowerReorgGenCont tps θ (.trans h₀₁ h₁₂) k =
      lowerReorgGenCont tps θ h₀₁ (lowerReorgGenCont tps θ h₁₂ k) := rfl

private theorem not_isErased_of_regions_ne_nil_svg (θ : TySubst)
    (A : GRegionAbs) (hreg : A.regions ≠ []) :
    A.isErased swapViaGuardsGenDecl.tyParams θ = false := by
  cases h : A.regions with
  | nil => exact absurd h hreg
  | cons r rs => simp [GRegionAbs.isErased, h, mapRegion, swapViaGuardsGenDecl]

private def releaseValsPairList (θ : TySubst) :
    ∀ {tps : List TyParamDecl} {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω vs Ω' rels →
      List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty)
  | _, _, _, _, _, .mutBorrow (u := u) (σ := σ) (τ := τ) _ _ _ _ _ _ _ hrest =>
    (u, σ, substGTySym θ τ) :: releaseValsPairList θ hrest
  | _, _, _, _, _, .plain _ hrest => releaseValsPairList θ hrest
  | _, _, _, _, _, _ => []

private def isSimpleReleaseVals :
    ∀ {tps : List TyParamDecl} {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω vs Ω' rels → Bool
  | _, _, _, _, _, .nil _ => true
  | _, _, _, _, _, .plain _ hrest => isSimpleReleaseVals hrest
  | _, _, _, _, _, .mutBorrow _ _ _ _ _ _ _ hrest => isSimpleReleaseVals hrest
  | _, _, _, _, _, _ => false

private theorem lowerReleaseValsAux_simple (θ : TySubst) :
    ∀ {tps : List TyParamDecl} {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
      (hrel : ReleaseAbsValsGen tps Ω vs Ω' rels),
      isSimpleReleaseVals hrel = true →
      ∀ (Ω_c : LLBCSharp.State),
        ∃ Ω_out,
          lowerReleaseValsAux θ Ω_c hrel = (releaseValsPairList θ hrel, [], [], Ω_out) ∧
          Ω_out.abs = Ω_c.abs
  | _, _, _, _, _, .nil _, _, Ω_c => ⟨Ω_c, rfl, rfl⟩
  | _, _, _, _, _, .plain _ hrest, hsim, Ω_c =>
    lowerReleaseValsAux_simple θ hrest hsim Ω_c
  | _, _, _, _, _, .mutBorrow _ _ _ _ _ _ _ hrest, hsim, Ω_c => by
    obtain ⟨Ω_out, hrec, habs⟩ := lowerReleaseValsAux_simple θ hrest hsim _
    refine ⟨Ω_out, ?_, ?_⟩
    · dsimp only [lowerReleaseValsAux, releaseValsPairList]
      rw [hrec]
    · exact habs
  | _, _, _, _, _, .sharedBorrow _ _, hsim, _ => by cases hsim
  | _, _, _, _, _, .mutBorrowPending _ _ _ _ _ _ _, hsim, _ => by cases hsim

private def gAbsSingleMutBorrowOnly (A : GRegionAbs) : Bool :=
  A.projs.isEmpty &&
  match A.vals with
  | [.borrowMut _ _] => true
  | _ => false

private theorem allOutSlotData_len_one_of_singleMutBorrow (θ : TySubst) (keptIds : List LLBCSharp.AbsId)
    (A : GRegionAbs) (hreg : A.regions ≠ []) (hchk : gAbsSingleMutBorrowOnly A = true)
    {Ac : LLBCSharp.RegionAbs}
    (hsub : substGRegionAbs? swapViaGuardsGenDecl.tyParams θ keptIds A = some Ac) :
    Ac.allOutSlotData.length = 1 := by
  simp only [gAbsSingleMutBorrowOnly, Bool.and_eq_true, List.isEmpty_iff] at hchk
  rcases hchk with ⟨hp_nil, hv⟩
  cases hv_eq : A.vals with
  | nil => simp [hv_eq] at hv
  | cons v vs =>
    cases vs with
    | cons _ _ => simp [hv_eq] at hv
    | nil =>
      cases v with
      | borrowMut ℓ v_in =>
        have hner : A.isErased swapViaGuardsGenDecl.tyParams θ = false :=
          not_isErased_of_regions_ne_nil_svg θ A hreg
        simp only [substGRegionAbs?, substGRegionAbsWith?, hner, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hsub
        subst hsub
        simp [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData,
          LLBCSharp.RegionAbs.borrowsMutData, LLBCSharp.RegionAbs.projBorrowsData,
          LLBCSharp.RegionAbs.pendingProjBorrowsData, hv_eq, hp_nil, substGValWith,
          LLBCSharp.Val.activeBorrowsMutData]
      | _ => simp [hv_eq] at hv

private theorem lowerReorgGenCont_endAbstraction_simple_auto {E : Effect} {R : Type}
    {θ : TySubst} {Ω Ω' : GState} {A : GRegionAbs}
    {rels : List (LLBCSharp.Unnamed × GVal)}
    (hA : Ω.lookupAbs? A.absId = some A) (hnoLoans : A.hasNoActiveLoans = true)
    (hwaits : A.waitsOn = []) (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (hrel : ReleaseAbsValsGen swapViaGuardsGenDecl.tyParams (Ω.removeAbs A.absId) A.vals Ω' rels)
    (hprojs : A.projs = []) (huniq : Ω.UniqueAbsAt A.absId)
    {hnotStatic : A.regions.contains LLBCSharp.staticRegion = false}
    (hreg : A.regions ≠ []) (hedge : A.edgeOutIds = []) (hchk : gAbsSingleMutBorrowOnly A = true)
    (hsim : isSimpleReleaseVals hrel = true)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    {aid : LLBCSharp.AbsId} (haid : A.absId = aid)
    {backA : LLBCSharp.BackClosure E} (hb : ρ.getBack aid = some backA) :
    lowerReorgGenCont swapViaGuardsGenDecl.tyParams θ
      (ReorgGen.endAbstraction hA hnoLoans hwaits hnoWaiter hnoEdgeOut hrel hprojs huniq hnotStatic) k ρ =
      ITree.bind (backA []) fun outVals =>
        k (LLBCSharp.bindEndAbsPairs (outVals.take 1) (releaseValsPairList θ hrel) 0 ρ) := by
  have hner := not_isErased_of_regions_ne_nil_svg θ A hreg
  obtain ⟨Ω_mid_c, hrel_eq, hmid_abs⟩ := lowerReleaseValsAux_simple θ hrel hsim
    ((substGState swapViaGuardsGenDecl.tyParams θ Ω).removeAbs A.absId)
  rw [lowerReorgGenCont_endAbstraction_simple hA hnoLoans hwaits hnoWaiter hnoEdgeOut hrel hprojs huniq
    hner hedge hrel_eq hmid_abs]
  have hsub : ∃ Ac, substGRegionAbs? swapViaGuardsGenDecl.tyParams θ
      ((Ω.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId) A =
      some Ac := by
    simp [substGRegionAbs?, substGRegionAbsWith?, hner]
  obtain ⟨Ac, hAc⟩ := hsub
  have hlen : Ac.allOutSlotData.length = 1 :=
    allOutSlotData_len_one_of_singleMutBorrow θ _ A hreg hchk hAc
  dsimp only
  rw [hAc]
  dsimp only
  have hget : ρ.getBack A.absId = some backA := haid ▸ hb
  rw [hget, hlen]

private def gAbsIsInAbsTarget (ℓ : LLBC.Loan) (A A' : GRegionAbs) : Bool :=
  !A.regions.isEmpty && !A'.regions.isEmpty &&
  A.projs.isEmpty && A'.projs.isEmpty &&
  match A.vals, A'.vals with
  | [.borrowMut _ (.ignored _), .loanMut ℓ' _], [.borrowMut _ (.ignored _), .sym _ _] =>
    decide (ℓ' = ℓ)
  | _, _ => false

private def gStateInAbsTarget (Ω Ω' : GState) (aid : LLBCSharp.AbsId) (ℓ : LLBC.Loan) : Bool :=
  match Ω.lookupAbs? aid, Ω'.lookupAbs? aid with
  | some A, some A' => gAbsIsInAbsTarget ℓ A A'
  | _, _ => false

private theorem gAbsIsInAbsTarget_props (θ : TySubst) (keptIds keptIds' : List LLBCSharp.AbsId)
    {ℓ : LLBC.Loan} {τ_l : GTy} {A A' : GRegionAbs}
    (htgt : gAbsIsInAbsTarget ℓ A A' = true)
    (hidx_eq : A.vals[1]? = some (.loanMut ℓ τ_l))
    {Ac A'c : LLBCSharp.RegionAbs}
    (hAc : substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ keptIds A = some Ac)
    (hA'c : substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ keptIds' A' = some A'c) :
    A'c.numLoansMutI = 0 ∧ A'c.projLoansData = [] ∧
    Ac.loansMutData = [(ℓ, LLBCSharp.eraseTyData (substGTySym θ τ_l))] ∧ Ac.projLoansData = [] := by
  simp only [gAbsIsInAbsTarget, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at htgt
  rcases htgt with ⟨⟨⟨⟨_, _⟩, hpA⟩, hpA'⟩, hvals⟩
  cases hvA : A.vals with
  | nil => rw [hvA] at hvals; simp at hvals
  | cons v0 vs0 =>
    cases vs0 with
    | nil => rw [hvA] at hvals; simp at hvals
    | cons v1 vs1 =>
      cases vs1 with
      | cons _ _ => rw [hvA] at hvals; simp at hvals
      | nil =>
        cases hvA' : A'.vals with
        | nil => rw [hvA, hvA'] at hvals; simp at hvals
        | cons v0' vs0' =>
          cases vs0' with
          | nil => rw [hvA, hvA'] at hvals; simp at hvals
          | cons v1' vs1' =>
            cases vs1' with
            | cons _ _ => rw [hvA, hvA'] at hvals; simp at hvals
            | nil =>
              rw [hvA, hvA'] at hvals
              cases v0 with
              | borrowMut _ v0_in =>
                cases v0_in with
                | ignored _ =>
                  cases v1 with
                  | loanMut ℓ' τ_l' =>
                    cases v0' with
                    | borrowMut _ v0'_in =>
                      cases v0'_in with
                      | ignored _ =>
                        cases v1' with
                        | sym _ _ =>
                          simp only [decide_eq_true_eq] at hvals
                          subst hvals
                          simp only [hvA, List.getElem?_cons_succ, List.getElem?_cons_zero,
                            Option.some.injEq, GVal.loanMut.injEq] at hidx_eq
                          obtain ⟨_, rfl⟩ := hidx_eq
                          have hnerA : A.isErased swapViaGuardsGenDecl.tyParams θ = false := by
                            unfold substGRegionAbsWith? at hAc
                            split at hAc
                            · cases hAc
                            · exact Bool.eq_false_iff.mpr (by assumption)
                          have hnerA' : A'.isErased swapViaGuardsGenDecl.tyParams θ = false := by
                            unfold substGRegionAbsWith? at hA'c
                            split at hA'c
                            · cases hA'c
                            · exact Bool.eq_false_iff.mpr (by assumption)
                          simp only [substGRegionAbsWith?, hnerA, Bool.false_eq_true, ↓reduceIte,
                            Option.some.injEq] at hAc
                          simp only [substGRegionAbsWith?, hnerA', Bool.false_eq_true, ↓reduceIte,
                            Option.some.injEq] at hA'c
                          subst hAc; subst hA'c
                          simp [LLBCSharp.RegionAbs.numLoansMutI, LLBCSharp.RegionAbs.loansMutI,
                            LLBCSharp.RegionAbs.projLoansData, LLBCSharp.RegionAbs.loansMutData,
                            hvA, hvA', hpA, hpA', substGValWith,
                            LLBCSharp.Val.activeLoansMutI, LLBCSharp.Val.activeLoansMutData]
                        | _ => simp at hvals
                      | _ => simp at hvals
                    | _ => simp at hvals
                  | _ => simp at hvals
                | _ => simp at hvals
              | _ => simp at hvals

private theorem lowerReorgGenCont_endMutBorrow_inAbs_sym_auto {E : Effect} {R : Type}
    {θ : TySubst} {Ω Ω₁ Ω' : GState}
    {aid : LLBCSharp.AbsId} {idx : Nat} {u : LLBCSharp.Unnamed}
    {ℓ : LLBC.Loan} {τ_l τ_s : GTy} {σ : LLBCSharp.SymId}
    (hloan : Ω.lookupHole? (.inAbs aid idx .hole) = some (.loanMut ℓ τ_l))
    (hbor : Ω.lookupHole? (.inVar (.unnamed u) .hole) = some (.borrowMut ℓ (.sym σ τ_s)))
    (hnotInBor : (GHole.inVar (.unnamed u) .hole).insideBorrowedValue = false)
    (hnotInAbs : (GHole.inVar (.unnamed u) .hole).insideAbs = false)
    (hvalid : (GVal.sym σ τ_s).canEndMutBor = true)
    (hupd₁ : Ω.updateHole? (.inVar (.unnamed u) .hole) (.bot (.refMut 0 (GVal.sym σ τ_s).ty)) = some Ω₁)
    (hupd₂ : Ω₁.updateHole? (.inAbs aid idx .hole) (.sym σ τ_s) = some Ω')
    (hsize : sizeEqBool (GVal.sym σ τ_s).ty τ_l = true)
    (hty : (GVal.sym σ τ_s).ty.eqUpToRegions τ_l = true)
    (hplain_abs : (GHole.inAbs aid idx .hole).insideAbs = true →
      (GVal.sym σ τ_s).isPlain swapViaGuardsGenDecl.tyParams = true ∧
      τ_l.hasBorrowsOf swapViaGuardsGenDecl.tyParams = false)
    (hnr : (GHole.inAbs aid idx .hole).insideAbs = true →
      τ_l.noRawPtrRegionsGen swapViaGuardsGenDecl.tyParams = true)
    (huniq : (GHole.inAbs aid idx .hole).UniqueAbsIn Ω)
    (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p = .pendingProjBorrows ℓ p.ty p.regions))
    {hnotStatic : (GHole.inAbs aid idx .hole).insideStaticAbs Ω = false}
    (hall_nonempty : Ω.abs.all (fun B => !B.regions.isEmpty) = true)
    (htgt_state : gStateInAbsTarget Ω Ω' aid ℓ = true)
    (hidx_eq : idx = 1)
    (huniq₁ : (GHole.inAbs aid idx .hole).UniqueAbsIn Ω₁)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    lowerReorgGenCont swapViaGuardsGenDecl.tyParams θ
      (ReorgGen.endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hty
        hplain_abs hnr huniq hnoPending hnotStatic) k ρ =
      match ρ.getBack aid with
      | some backA =>
        ITree.bind (match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub)
          (fun dv_v => k (ρ.setBack aid (fun remVals => backA (dv_v :: remVals))))
      | none => ITree.ub := by
  subst hidx_eq
  have hlook := hloan
  simp only [GState.lookupHole?, Option.bind_eq_some_iff, GHole.lookupVal?] at hlook
  obtain ⟨A, hA, hA_val⟩ := hlook
  simp only [Option.some.injEq] at hA_val
  obtain ⟨a, ha_idx, rfl⟩ := hA_val
  cases hA'eq : Ω'.lookupAbs? aid with
  | none => simp [gStateInAbsTarget, hA, hA'eq] at htgt_state
  | some A' =>
    have htgt : gAbsIsInAbsTarget ℓ A A' = true := by
      simpa [gStateInAbsTarget, hA, hA'eq] using htgt_state
    have her : ErasedAbsEmptyVals swapViaGuardsGenDecl.tyParams θ Ω :=
      erasedAbsEmptyVals_of_all_nonempty_regions θ hall_nonempty
    have htgt' := htgt
    simp only [gAbsIsInAbsTarget, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at htgt'
    have hregA : A.regions ≠ [] := fun h => by rw [h] at htgt'; cases htgt'.1.1.1.1
    have hregA' : A'.regions ≠ [] := fun h => by rw [h] at htgt'; cases htgt'.1.1.1.2
    have hnerA := not_isErased_of_regions_ne_nil_svg θ A hregA
    have hnerA' := not_isErased_of_regions_ne_nil_svg θ A' hregA'
    have hfindA := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) swapViaGuardsGenDecl.tyParams
      θ hA hnerA
    have hfindA' := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) swapViaGuardsGenDecl.tyParams
      θ hA'eq hnerA'
    have hsubA : ∃ Ac, substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ
        ((Ω.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId) A =
        some Ac := by
      simp [substGRegionAbsWith?, hnerA]
    have hsubA' : ∃ A'c, substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ
        ((Ω'.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId) A' =
        some A'c := by
      simp [substGRegionAbsWith?, hnerA']
    obtain ⟨Ac, hAc_sub⟩ := hsubA
    obtain ⟨A'c, hA'c_sub⟩ := hsubA'
    have hAc : (substGState swapViaGuardsGenDecl.tyParams θ Ω).findAbs? aid = some Ac := by
      dsimp only [substGState]; rw [hfindA, hAc_sub]
    have hA'c : (substGState swapViaGuardsGenDecl.tyParams θ Ω').findAbs? aid = some A'c := by
      dsimp only [substGState]; rw [hfindA', hA'c_sub]
    have ⟨h1, h2, h3, h4⟩ := gAbsIsInAbsTarget_props θ _ _ htgt ha_idx hAc_sub hA'c_sub
    exact lowerReorgGenCont_endMutBorrow_inAbs_sym her hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂
      hsize hty hplain_abs hnr huniq hnoPending huniq₁ hAc hA'c h1 h2 h3 h4 k ρ

private def endAbsSimpleCheck (Ω : GState) (A : GRegionAbs) (aid : LLBCSharp.AbsId) : Bool :=
  !A.regions.isEmpty && A.edgeOutIds.isEmpty && gAbsSingleMutBorrowOnly A &&
  Ω.abs.all (fun C => !C.waitsOn.contains A.absId) && decide (A.absId = aid)

private theorem applyReorgEndAbsNestedITree_simple {E : Effect} {R : Type}
    (θ : TySubst) (Ω : GState) (A : GRegionAbs) (keptIds : List LLBCSharp.AbsId)
    (Ω_mid_c : LLBCSharp.State) (u : LLBCSharp.Unnamed) (σ : LLBCSharp.SymId) (τ_r : LLBCSharp.Ty)
    (hmid_abs : Ω_mid_c.abs = ((substGState swapViaGuardsGenDecl.tyParams θ Ω).removeAbs A.absId).abs)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    {aid : LLBCSharp.AbsId} (hok : endAbsSimpleCheck Ω A aid = true)
    {backA : LLBCSharp.BackClosure E} (hb : ρ.getBack aid = some backA) :
    LLBCSharp.applyReorgEndAbsNestedITree (substGAbsOf θ keptIds A)
      ((substGState swapViaGuardsGenDecl.tyParams θ Ω).removeAbs A.absId).abs
      Ω_mid_c [] [(u, σ, τ_r)] [] k ρ =
      ITree.bind (backA []) fun outVals =>
        let dv := outVals[0]?.getD (LLBCSharp.defaultDataVal τ_r)
        k ((ρ.setVar (.sym σ) dv).setVar (.anon u) dv) := by
  simp only [endAbsSimpleCheck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hreg_e, hedge⟩, hchk⟩, hnoWait⟩, haid⟩
  have hreg : A.regions ≠ [] := fun h => by rw [h] at hreg_e; cases hreg_e
  have hsub : substGRegionAbs? swapViaGuardsGenDecl.tyParams θ keptIds A =
      some (substGAbsOf θ keptIds A) :=
    substGRegionAbs?_not_erased_svg θ keptIds A hreg
  dsimp only [LLBCSharp.applyReorgEndAbsNestedITree]
  have hnoWait' : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn := by
    intro C hC hmem
    have h := List.all_eq_true.mp hnoWait C hC
    simp [hmem] at h
  have hno_c : ∀ Bc ∈ ((substGState swapViaGuardsGenDecl.tyParams θ Ω).removeAbs A.absId).abs,
      A.absId ∉ Bc.waitsOn :=
    state_abs_subst_noWaiter (fun C hC _ => hnoWait' C hC)
  have hno_mid : ∀ Bc ∈ Ω_mid_c.abs, A.absId ∉ Bc.waitsOn := by
    rw [hmid_abs]; exact hno_c
  have hedge_c : (substGAbsOf θ keptIds A).edgeOutTys = [] :=
    substGRegionAbsWith?_edgeOutTys_nil hsub hedge
  have hAbsId : (substGAbsOf θ keptIds A).absId = A.absId := rfl
  have hlen : (substGAbsOf θ keptIds A).allOutSlotData.length = 1 :=
    allOutSlotData_len_one_of_singleMutBorrow θ keptIds A hreg hchk hsub
  subst haid
  rw [hAbsId, hb, hlen]
  dsimp only
  congr 1; funext outVals
  simp only [hedge_c, LLBCSharp.sliceEdgeVals, List.find?, Option.elim]
  dsimp only [LLBCSharp.applyPendingLoanWrapsITree, LLBCSharp.applyProjLinksNestedITree]
  rw [applyChildOutsITree_eq_self _ _ _ _ _ hno_mid]
  cases outVals with
  | nil => rfl
  | cons hd tl => rfl

private def endMutInAbsCheck (Ω : GState) (aid : LLBCSharp.AbsId) (u : LLBCSharp.Unnamed)
    (ℓ : LLBC.Loan) (τ_l : GTy) (σ : LLBCSharp.SymId) (τ_s : GTy) : Bool :=
  decide (Ω.lookupHole? (.inAbs aid 1 .hole) = some (.loanMut ℓ τ_l)) &&
  decide (Ω.lookupHole? (.inVar (.unnamed u) .hole) = some (.borrowMut ℓ (.sym σ τ_s))) &&
  Ω.abs.all (fun B => !B.regions.isEmpty) &&
  match Ω.updateHole? (.inVar (.unnamed u) .hole) (.bot (.refMut 0 (GVal.sym σ τ_s).ty)),
      (Ω.updateHole? (.inVar (.unnamed u) .hole) (.bot (.refMut 0 (GVal.sym σ τ_s).ty))).bind
        (fun Ω₁ => Ω₁.updateHole? (.inAbs aid 1 .hole) (.sym σ τ_s)) with
  | some Ω₁, some Ω' =>
    decide ((Ω₁.abs.filter (fun B => B.absId == aid)).length ≤ 1) && gStateInAbsTarget Ω Ω' aid ℓ
  | _, _ => false

private theorem endMut_inAbs_step_eq {E : Effect} {R : Type}
    (θ : TySubst) (Ω : GState) (aid : LLBCSharp.AbsId) (u : LLBCSharp.Unnamed)
    (ℓ : LLBC.Loan) (τ_l : GTy) (σ : LLBCSharp.SymId) (τ_s : GTy)
    (hok : endMutInAbsCheck Ω aid u ℓ τ_l σ τ_s = true)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyReorgEndMutITree (substGState swapViaGuardsGenDecl.tyParams θ Ω)
      (substGHole (.inAbs aid 1 .hole)) (substGHole (.inVar (.unnamed u) .hole)) k ρ =
      match ρ.getBack aid with
      | some backA =>
        ITree.bind (match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub)
          (fun dv_v => k (ρ.setBack aid (fun remVals => backA (dv_v :: remVals))))
      | none => ITree.ub := by
  simp only [endMutInAbsCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hloan, hbor⟩, hall_nonempty⟩, hupd_ok⟩
  cases hupd₁ : Ω.updateHole? (.inVar (.unnamed u) .hole) (.bot (.refMut 0 (GVal.sym σ τ_s).ty)) with
  | none => simp [hupd₁] at hupd_ok
  | some Ω₁ =>
    cases hupd₂ : Ω₁.updateHole? (.inAbs aid 1 .hole) (.sym σ τ_s) with
    | none => simp [hupd₁, hupd₂] at hupd_ok
    | some Ω' =>
      simp only [hupd₁, hupd₂, Option.bind_some, Bool.and_eq_true, decide_eq_true_eq] at hupd_ok
      rcases hupd_ok with ⟨huniq₁_raw, htgt_state⟩
      have huniq₁ : (GHole.inAbs aid 1 .hole).UniqueAbsIn Ω₁ := huniq₁_raw
      have hlook := hloan
      simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
      obtain ⟨A, hA, ha_opt⟩ := hlook
      simp only [GHole.lookupVal?, Option.some.injEq] at ha_opt
      obtain ⟨a, ha_idx, rfl⟩ := ha_opt
      cases hA'eq : Ω'.lookupAbs? aid with
      | none => simp [gStateInAbsTarget, hA, hA'eq] at htgt_state
      | some A' =>
        have htgt : gAbsIsInAbsTarget ℓ A A' = true := by
          simpa [gStateInAbsTarget, hA, hA'eq] using htgt_state
        have her : ErasedAbsEmptyVals swapViaGuardsGenDecl.tyParams θ Ω :=
          erasedAbsEmptyVals_of_all_nonempty_regions θ hall_nonempty
        have htgt' := htgt
        simp only [gAbsIsInAbsTarget, Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at htgt'
        have hregA : A.regions ≠ [] := fun h => by rw [h] at htgt'; cases htgt'.1.1.1.1
        have hregA' : A'.regions ≠ [] := fun h => by rw [h] at htgt'; cases htgt'.1.1.1.2
        have hnerA := not_isErased_of_regions_ne_nil_svg θ A hregA
        have hnerA' := not_isErased_of_regions_ne_nil_svg θ A' hregA'
        have hfindA := substGStateWith_findAbs?_of_not_erased false (fun _ => 0)
          swapViaGuardsGenDecl.tyParams θ hA hnerA
        have hfindA' := substGStateWith_findAbs?_of_not_erased false (fun _ => 0)
          swapViaGuardsGenDecl.tyParams θ hA'eq hnerA'
        have hsubA : ∃ Ac, substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ
            ((Ω.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId) A =
            some Ac := by
          simp [substGRegionAbsWith?, hnerA]
        have hsubA' : ∃ A'c, substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ
            ((Ω'.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId) A' =
            some A'c := by
          simp [substGRegionAbsWith?, hnerA']
        obtain ⟨Ac, hAc_sub⟩ := hsubA
        obtain ⟨A'c, hA'c_sub⟩ := hsubA'
        have hAc : (substGState swapViaGuardsGenDecl.tyParams θ Ω).findAbs? aid = some Ac := by
          dsimp only [substGState]; rw [hfindA, hAc_sub]
        have hA'c : (substGState swapViaGuardsGenDecl.tyParams θ Ω').findAbs? aid = some A'c := by
          dsimp only [substGState]; rw [hfindA', hA'c_sub]
        have ⟨hin_num, hin_plen, hin_loans, hin_projs⟩ :=
          gAbsIsInAbsTarget_props θ _ _ htgt ha_idx hAc_sub hA'c_sub
        have huniq_b : GHole.UniqueAbsIn (.inVar (.unnamed u) .hole) Ω :=
          GHole.uniqueAbsIn_of_insideAbs_false Ω rfl
        have hloan_c : (substGState swapViaGuardsGenDecl.tyParams θ Ω).lookup
            (substGHole (.inAbs aid 1 .hole)) = some (.loanMut ℓ (substGTySym θ τ_l)) :=
          substGStateWith_lookupHole? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ her hloan
        have hbor_c : (substGState swapViaGuardsGenDecl.tyParams θ Ω).lookup
            (substGHole (.inVar (.unnamed u) .hole)) =
            some (.borrowMut ℓ (.sym σ (substGTySym θ τ_s))) :=
          substGStateWith_lookupHole? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ her hbor
        have hupd₁_c : (substGState swapViaGuardsGenDecl.tyParams θ Ω).update
              (substGHole (.inVar (.unnamed u) .hole)) (.bot (.refMut 0 (substGTySym θ τ_s))) =
            some (substGState swapViaGuardsGenDecl.tyParams θ Ω₁) := by
          simpa [substGState, substGValWith, GVal.ty] using
            substGStateWith_updateHole? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ her huniq_b hupd₁
        have her₁ := erasedAbsEmptyVals_updateHole? swapViaGuardsGenDecl.tyParams θ her huniq_b hupd₁
        have hupd₂_c : (substGState swapViaGuardsGenDecl.tyParams θ Ω₁).update
              (substGHole (.inAbs aid 1 .hole)) (.sym σ (substGTySym θ τ_s)) =
            some (substGState swapViaGuardsGenDecl.tyParams θ Ω') := by
          simpa [substGState, substGValWith] using
            substGStateWith_updateHole? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ her₁ huniq₁ hupd₂
        dsimp only [LLBCSharp.applyReorgEndMutITree]
        rw [holeToITreeState_subst_inVar_borrowMut_sym swapViaGuardsGenDecl.tyParams θ hbor]
        dsimp only [substGHole, substGValHole, LLBCSharp.Hole.root] at *
        rw [hAc, hloan_c, hbor_c]
        dsimp only [LLBCSharp.Val.ty]
        rw [hupd₁_c]; dsimp only
        rw [hupd₂_c]; dsimp only
        rw [hA'c]; dsimp only
        cases ρ.getBack aid with
        | none => rfl
        | some backA =>
          dsimp only
          congr 1; funext dv_v
          have hback : (fun remVals =>
              backA (List.map (LLBCSharp.lookupSlotDataVal
                (((LLBCSharp.SlotKey.loan ℓ, LLBCSharp.eraseTyData (substGTySym θ τ_l)), dv_v) ::
                  A'c.inSlotData.zip remVals))
                Ac.inSlotData ++
                List.drop A'c.inSlotData.length remVals)) =
              fun remVals => backA (dv_v :: remVals) := by
            funext remVals
            simp [LLBCSharp.RegionAbs.inSlotData, hin_num, hin_plen, hin_loans, hin_projs,
              LLBCSharp.lookupSlotDataVal]
          exact congrArg (fun b => k (ρ.setBack aid b)) hback

private def splitReorgTrans {tps : List TyParamDecl} {Ω₀ Ω₂ : GState} :
    ReorgGen tps Ω₀ Ω₂ → Σ Ω₁, ReorgGen tps Ω₀ Ω₁ × ReorgGen tps Ω₁ Ω₂
  | .trans h₁ h₂ => ⟨_, h₁, h₂⟩
  | h => ⟨Ω₀, .refl Ω₀, h⟩

private theorem lowerReorgGenCont_splitReorgTrans {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₂ : GState}
    (h : ReorgGen tps Ω₀ Ω₂) (k : LLBCSharp.ContITree E R) :
    lowerReorgGenCont tps θ h k =
      lowerReorgGenCont tps θ (splitReorgTrans h).2.1
        (lowerReorgGenCont tps θ (splitReorgTrans h).2.2 k) := by
  cases h <;> rfl

private theorem svg_reorgA_eq {R : Type} (τ : LLBC.Ty)
    (b_d1_m1 b_d2_m1 b_s1 b_s2 : LLBCSharp.BackClosure SpecE)
    (k : LLBCSharp.ContITree SpecE R)
    (ρ : LLBCSharp.SemEnv SpecE)
    (hb3 : ρ.getBack 3 = some b_d1_m1) (hb6 : ρ.getBack 6 = some b_d2_m1)
    (hb9 : ρ.getBack 9 = some b_s1) (hb10 : ρ.getBack 10 = some b_s2) :
    let dflt := LLBCSharp.defaultDataVal (toSymbolicTy τ)
    lowerReorgGenCont swapViaGuardsGenDecl.tyParams (fun _ => τ)
      (splitReorgTrans svg_reorgAB).2.1 k ρ =
      ITree.bind (b_s1 []) fun out_s1 =>
        let v_s1 := out_s1[0]?.getD dflt
        ITree.bind (b_s2 []) fun out_s2 =>
          let v_s2 := out_s2[0]?.getD dflt
          k (((((((ρ.setVar (.sym 7) v_s1).setVar (.anon 7) v_s1).setVar (.sym 8) v_s2).setVar
            (.anon 8) v_s2).setBack 3 (fun remVals => b_d1_m1 (v_s1 :: remVals))).setBack
            6 (fun remVals => b_d2_m1 (v_s2 :: remVals)))) := by
  intro dflt
  dsimp only [splitReorgTrans, svg_reorgAB]
  iterate 3 erw [lowerReorgGenCont_trans]
  dsimp only [lowerReorgGenCont, lowerReleaseValsAux, Generic.bindShrReleasesITree?,
    Option.getD, id_eq]
  rw [not_isErased_of_regions_ne_nil_svg (θ := fun _ => τ)]
  · rw [substGRegionAbs?_not_erased_svg (θ := fun _ => τ)]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [applyReorgEndAbsNestedITree_simple (hb := hb9)]
      · apply congrArg (ITree.bind (b_s1 [])); funext out_s1
        rw [not_isErased_of_regions_ne_nil_svg (θ := fun _ => τ)]
        · rw [substGRegionAbs?_not_erased_svg (θ := fun _ => τ)]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [applyReorgEndAbsNestedITree_simple (aid := 10) (backA := b_s2)]
            · apply congrArg (ITree.bind (b_s2 [])); funext out_s2
              rw [endMut_inAbs_step_eq (θ := fun _ => τ) (ℓ := 5) (τ_l := .tvar 0) (σ := 7) (τ_s := .tvar 0)]
              · simp only [LLBCSharp.SemEnv.getBack_setVar, hb3, LLBCSharp.SemEnv.getVar_setVar,
                  LLBCSharp.VarKey.sym.injEq, reduceCtorEq, show (7 = 8) = False from by decide,
                  ↓reduceIte]
                rw [ITree.bind_ret]
                rw [endMut_inAbs_step_eq (θ := fun _ => τ) (ℓ := 7) (τ_l := .tvar 0) (σ := 8) (τ_s := .tvar 0)]
                · simp only [LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar, hb6,
                    LLBCSharp.SemEnv.getVar_setBack, LLBCSharp.SemEnv.getVar_setVar,
                    reduceCtorEq, show (6 = 3) = False from by decide, ↓reduceIte]
                  rw [ITree.bind_ret]
                  rfl
                · decide
              · decide
            · rfl
            · decide
            · simpa using hb10
          · decide
        · decide
      · rfl
      · decide
    · decide
  · decide

private def gTyHasExplicitReg0 : GTy → Bool
  | .adt spec => decide (spec.regionArgs = [0])
  | _ => false

private theorem hasBorrows_substGTySym_of_explicitReg0 (θ : TySubst) (τg : GTy)
    (h : gTyHasExplicitReg0 τg = true) :
    (substGTySym θ τg).hasBorrows = true := by
  cases τg with
  | adt spec =>
    simp only [gTyHasExplicitReg0, decide_eq_true_eq] at h
    cases spec
    simp only [GAdtSpec.regionArgs] at h
    simp [substGTySym, substGTy, substGAdtSpec, LLBCSharp.Ty.hasBorrows, toSymbolicTy,
      LLBC.AdtSpec.hasBorrows, h]
  | _ => cases h

private theorem regionAbs_allInSlotData_nil_of_pipe {ℓ : LLBC.Loan}
    (B : LLBCSharp.RegionAbs)
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBCSharp.DataTy)
    (hv : B.vals = [])
    (hp : ∃ τ_p R_p, B.projs = [.pendingProjLoans ℓ τ_p R_p] ∧
      LLBCSharp.giveBackDataTy? R_p τ_p = none)
    (he : ∀ aid_p, edgeChildTys aid_p B.absId = []) :
    B.allInSlotData edgeChildTys = [] := by
  obtain ⟨τ_p, R_p, hp_eq, hgb⟩ := hp
  have hin : B.inSlotData = [] := by
    simp [LLBCSharp.RegionAbs.inSlotData, hv, LLBCSharp.RegionAbs.loansMutData,
      LLBCSharp.RegionAbs.projLoansData, hp_eq, LLBCSharp.AbsProj.projLoansSlotData?]
  have hpend : B.pendingProjLoansData = [] := by
    simp [LLBCSharp.RegionAbs.pendingProjLoansData, hp_eq,
      LLBCSharp.AbsProj.pendingProjLoansSlotData?, hgb]
  have hchild : B.childOutSlotData edgeChildTys = [] := by
    simp [LLBCSharp.RegionAbs.childOutSlotData, he]
  simp [LLBCSharp.RegionAbs.allInSlotData, hin, hpend, hchild]

private theorem wrapBackResolvePendingLoan_nil {E : Effect} (ℓ : LLBC.Loan) (σ : LLBCSharp.SymId)
    (B : LLBCSharp.RegionAbs)
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBCSharp.DataTy)
    (backB : LLBCSharp.BackClosure E)
    (hv : B.vals = [])
    (hp : ∃ τ_p R_p, B.projs = [.pendingProjLoans ℓ τ_p R_p] ∧
      LLBCSharp.giveBackDataTy? R_p τ_p = none)
    (he : ∀ aid_p, edgeChildTys aid_p B.absId = []) :
    LLBCSharp.wrapBackResolvePendingLoan ℓ σ B edgeChildTys backB [] = backB [] := by
  have hall : B.allInSlotData edgeChildTys = [] :=
    regionAbs_allInSlotData_nil_of_pipe B edgeChildTys hv hp he
  dsimp only [LLBCSharp.wrapBackResolvePendingLoan]
  rw [hall]
  rfl

private theorem applyPendingLoanWrapsITree_singleton_eq {E : Effect}
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBCSharp.DataTy)
    (absList : List LLBCSharp.RegionAbs)
    (u : LLBCSharp.Unnamed) (ℓ : LLBC.Loan) (σ : LLBCSharp.SymId) (τ_in : LLBCSharp.Ty)
    (ρ : LLBCSharp.SemEnv E)
    (hnodup : (absList.map LLBCSharp.RegionAbs.absId).Nodup) :
    (LLBCSharp.applyPendingLoanWrapsITree edgeChildTys absList [(u, ℓ, σ, τ_in)] ρ).vars = ρ.vars ∧
      (∀ a, (∀ B ∈ absList, B.absId = a → ∀ τ R,
        LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∉ B.projs) →
        (LLBCSharp.applyPendingLoanWrapsITree edgeChildTys absList [(u, ℓ, σ, τ_in)] ρ).getBack a =
          ρ.getBack a) ∧
      (∀ (B : LLBCSharp.RegionAbs) (backB : LLBCSharp.BackClosure E),
        B ∈ absList → B.vals = [] →
        (∃ τ_p R_p, B.projs = [.pendingProjLoans ℓ τ_p R_p] ∧
          LLBCSharp.giveBackDataTy? R_p τ_p = none) →
        (∀ aid_p, edgeChildTys aid_p B.absId = []) →
        ρ.getBack B.absId = some backB →
        ∃ backB',
          (LLBCSharp.applyPendingLoanWrapsITree edgeChildTys absList [(u, ℓ, σ, τ_in)] ρ).getBack B.absId =
            some backB' ∧ backB' [] = backB []) := by
  dsimp only [LLBCSharp.applyPendingLoanWrapsITree]
  suffices ∀ (L : List LLBCSharp.RegionAbs) (acc : LLBCSharp.SemEnv E),
      (L.map LLBCSharp.RegionAbs.absId).Nodup →
      let res := L.foldl (fun acc B =>
        if (B.projs.any fun p => p.isPendingProjLoans && LLBCSharp.AbsProj.containsLoan ℓ p) = true then
          match acc.getBack B.absId with
          | some backB => acc.setBack B.absId (LLBCSharp.wrapBackResolvePendingLoan ℓ σ B edgeChildTys backB)
          | none => acc
        else acc) acc
      res.vars = acc.vars ∧
      (∀ a, (∀ B ∈ L, B.absId = a → ∀ τ R,
        LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∉ B.projs) → res.getBack a = acc.getBack a) ∧
      (∀ (B : LLBCSharp.RegionAbs) (backB : LLBCSharp.BackClosure E),
        B ∈ L → B.vals = [] →
        (∃ τ_p R_p, B.projs = [.pendingProjLoans ℓ τ_p R_p] ∧
          LLBCSharp.giveBackDataTy? R_p τ_p = none) →
        (∀ aid_p, edgeChildTys aid_p B.absId = []) →
        acc.getBack B.absId = some backB →
        ∃ backB', res.getBack B.absId = some backB' ∧ backB' [] = backB []) by
    exact this absList ρ hnodup
  intro L
  induction L with
  | nil =>
    intro acc _
    refine ⟨rfl, fun _ _ => rfl, fun B _ hmem => by cases hmem⟩
  | cons B0 tl ih =>
    intro acc hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have ⟨hnot_in_tl, hnd_tl⟩ := hnd
    dsimp only [List.foldl]
    by_cases hcond : (B0.projs.any fun p => p.isPendingProjLoans && LLBCSharp.AbsProj.containsLoan ℓ p) = true
    · simp only [hcond, ↓reduceIte]
      have hacc1_vars : (match acc.getBack B0.absId with
          | some backB => acc.setBack B0.absId (LLBCSharp.wrapBackResolvePendingLoan ℓ σ B0 edgeChildTys backB)
          | none => acc).vars = acc.vars := by
        cases acc.getBack B0.absId <;> rfl
      have hrec := ih (match acc.getBack B0.absId with
          | some backB => acc.setBack B0.absId (LLBCSharp.wrapBackResolvePendingLoan ℓ σ B0 edgeChildTys backB)
          | none => acc) hnd_tl
      refine ⟨by rw [hrec.1, hacc1_vars], fun a hno => ?_, fun B backB hmem hv hp he hb => ?_⟩
      · have hrec_a := hrec.2.1 a (fun B hB => hno B (List.mem_cons_of_mem B0 hB))
        rw [hrec_a]
        by_cases ha : a = B0.absId
        · subst ha
          exfalso
          have hno_B0' : ∀ τ R, LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∉ B0.projs :=
            hno B0 List.mem_cons_self rfl
          simp only [List.any_eq_true, Bool.and_eq_true] at hcond
          obtain ⟨p, hp_mem, hp_pend, hp_loan⟩ := hcond
          cases p with
          | pendingProjLoans ℓ' τ' R' =>
            simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hp_loan
            subst hp_loan
            exact hno_B0' τ' R' hp_mem
          | _ => cases hp_pend
        · cases acc.getBack B0.absId <;> simp [ha]
      · rw [List.mem_cons] at hmem
        rcases hmem with rfl | hmem_tl
        · have hno_tl : ∀ B' ∈ tl, B'.absId = B.absId → ∀ τ R,
              LLBCSharp.AbsProj.pendingProjLoans ℓ τ R ∉ B'.projs :=
            fun B' hB' heq => absurd ⟨B', hB', heq⟩ hnot_in_tl
          have hacc1_b : (match acc.getBack B.absId with
              | some backB0 => acc.setBack B.absId (LLBCSharp.wrapBackResolvePendingLoan ℓ σ B edgeChildTys backB0)
              | none => acc).getBack B.absId =
              some (LLBCSharp.wrapBackResolvePendingLoan ℓ σ B edgeChildTys backB) := by
            simp [hb]
          rw [hrec.2.1 B.absId hno_tl, hacc1_b]
          exact ⟨_, rfl, wrapBackResolvePendingLoan_nil ℓ σ B edgeChildTys backB hv hp he⟩
        · have hne : B.absId ≠ B0.absId := fun heq => hnot_in_tl ⟨B, hmem_tl, heq⟩
          have hacc1_b : (match acc.getBack B0.absId with
              | some backB0 => acc.setBack B0.absId (LLBCSharp.wrapBackResolvePendingLoan ℓ σ B0 edgeChildTys backB0)
              | none => acc).getBack B.absId = some backB := by
            cases acc.getBack B0.absId <;> simp [hne, hb]
          exact hrec.2.2 B backB hmem_tl hv hp he hacc1_b
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih acc hnd_tl
      refine ⟨hrec.1, fun a hno => hrec.2.1 a (fun B hB => hno B (List.mem_cons_of_mem B0 hB)),
        fun B backB hmem hv hp he hb => ?_⟩
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem_tl
      · obtain ⟨τ_p, R_p, hp_eq, _⟩ := hp
        exfalso
        apply hcond
        simp [hp_eq, LLBCSharp.AbsProj.isPendingProjLoans, LLBCSharp.AbsProj.containsLoan]
      · exact hrec.2.2 B backB hmem_tl hv hp he hb

private theorem applyChildOutsITree_pipe_eq {E : Effect} (prodId : LLBCSharp.AbsId)
    (edgeSlices : LLBCSharp.AbsId → List LLBC.DataVal)
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBCSharp.DataTy)
    (absList : List LLBCSharp.RegionAbs) (ρ : LLBCSharp.SemEnv E)
    (hnodup : (absList.map LLBCSharp.RegionAbs.absId).Nodup) :
    (LLBCSharp.applyChildOutsITree prodId edgeSlices edgeChildTys absList ρ).vars = ρ.vars ∧
      (∀ a, (∀ C ∈ absList, C.absId = a → prodId ∉ C.waitsOn) →
        (LLBCSharp.applyChildOutsITree prodId edgeSlices edgeChildTys absList ρ).getBack a =
          ρ.getBack a) ∧
      (∀ (C : LLBCSharp.RegionAbs) (backC : LLBCSharp.BackClosure E),
        C ∈ absList → prodId ∈ C.waitsOn → edgeSlices C.absId = [] →
        C.allInSlotData edgeChildTys = [] → (C.removeWaitsOn prodId).allInSlotData edgeChildTys = [] →
        ρ.getBack C.absId = some backC →
        ∃ backC',
          (LLBCSharp.applyChildOutsITree prodId edgeSlices edgeChildTys absList ρ).getBack C.absId =
            some backC' ∧ backC' [] = backC []) := by
  induction absList generalizing ρ with
  | nil =>
    refine ⟨rfl, fun _ _ => rfl, fun C _ hmem => by cases hmem⟩
  | cons C0 rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    have ⟨hnot_in_rest, hnd_rest⟩ := hnodup
    dsimp only [LLBCSharp.applyChildOutsITree]
    by_cases hcond : C0.waitsOn.contains prodId = true
    · simp only [hcond, ↓reduceIte]
      cases hgb : ρ.getBack C0.absId with
      | none =>
        have hrec := ih ρ hnd_rest
        refine ⟨hrec.1, fun a hno => ?_, fun C backC hmem hwait hslice hall hrem hb => ?_⟩
        · exact hrec.2.1 a (fun C hC => hno C (List.mem_cons_of_mem C0 hC))
        · rw [List.mem_cons] at hmem
          rcases hmem with rfl | hmem_rest
          · rw [hgb] at hb; cases hb
          · exact hrec.2.2 C backC hmem_rest hwait hslice hall hrem hb
      | some back0 =>
        let back0' := LLBCSharp.BackClosure.partialApplyChildOut prodId C0.absId
          (edgeSlices C0.absId) (C0.allInSlotData edgeChildTys)
          ((C0.removeWaitsOn prodId).allInSlotData edgeChildTys) back0
        let ρ1 := ρ.setBack C0.absId back0'
        have hrec := ih ρ1 hnd_rest
        have hρ1_vars : ρ1.vars = ρ.vars := rfl
        refine ⟨by rw [hrec.1, hρ1_vars], fun a hno => ?_, fun C backC hmem hwait hslice hall hrem hb => ?_⟩
        · have hrec_a := hrec.2.1 a (fun C hC => hno C (List.mem_cons_of_mem C0 hC))
          rw [hrec_a]
          by_cases ha : a = C0.absId
          · subst ha
            exfalso
            exact hno C0 List.mem_cons_self rfl (List.mem_of_elem_eq_true hcond)
          · simp [ρ1, ha]
        · rw [List.mem_cons] at hmem
          rcases hmem with rfl | hmem_rest
          · have hno_rest : ∀ C' ∈ rest, C'.absId = C.absId → prodId ∉ C'.waitsOn :=
              fun C' hC' heq => absurd ⟨C', hC', heq⟩ hnot_in_rest
            rw [hgb] at hb
            injection hb with hbc
            subst hbc
            have hρ1_b : ρ1.getBack C.absId = some back0' := by simp [ρ1]
            rw [hrec.2.1 C.absId hno_rest, hρ1_b]
            refine ⟨back0', rfl, ?_⟩
            dsimp only [back0', LLBCSharp.BackClosure.partialApplyChildOut]
            rw [hslice, hall, hrem]
            rfl
          · have hne : C.absId ≠ C0.absId := fun heq => hnot_in_rest ⟨C, hmem_rest, heq⟩
            have hρ1_b : ρ1.getBack C.absId = some backC := by simp [ρ1, hne, hb]
            exact hrec.2.2 C backC hmem_rest hwait hslice hall hrem hρ1_b
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih ρ hnd_rest
      refine ⟨hrec.1, fun a hno => hrec.2.1 a (fun C hC => hno C (List.mem_cons_of_mem C0 hC)),
        fun C backC hmem hwait hslice hall hrem hb => ?_⟩
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem_rest
      · exfalso; exact hcond (List.elem_eq_true_of_mem hwait)
      · exact hrec.2.2 C backC hmem_rest hwait hslice hall hrem hb

private def pipeEndAbsCheck (Ω : GState) (A : GRegionAbs) (aid cid : LLBCSharp.AbsId)
    (ℓ : LLBC.Loan) : Bool :=
  !A.regions.isEmpty && decide (A.absId = aid) && decide (aid ≠ cid) &&
  decide (Ω.lookupAbs? aid = some A) && decide (A.edgeOutIds = [cid]) &&
  A.projs.isEmpty &&
  (match A.vals with
   | [.borrowMut ℓ' (.ignored τ_g), .sym _ _] =>
     decide (ℓ' = ℓ) && decide (τ_g = .adt (gMutexGuardSpec 0 (.tvar 0)))
   | _ => false) &&
  (Ω.abs.map GRegionAbs.absId).Nodup &&
  (match Ω.lookupAbs? cid with
   | some B =>
     !B.regions.isEmpty && B.vals.isEmpty && decide (B.waitsOn = [aid]) &&
     (match B.projs with
      | [.pendingProjLoans ℓ' τ_p R_p] =>
        decide (ℓ' = ℓ) && decide (τ_p = .adt (gMutexGuardSpec 0 (.tvar 0))) && decide (R_p = [0])
      | _ => false)
   | none => false) &&
  Ω.abs.all (fun C => C.absId == aid || C.absId == cid ||
    (!C.waitsOn.contains aid &&
     !C.projs.any (fun p => p.isPendingProjLoans && p.containsLoan ℓ)))

private theorem edgeOutTysFor_eq_nil_of_map (ids : List LLBCSharp.AbsId) (cid : LLBCSharp.AbsId) :
    ((ids.map (·, ([] : List LLBCSharp.DataTy))).find? (fun p => p.1 == cid)).elim [] Prod.snd = [] := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    dsimp [List.map, List.find?]
    cases (x == cid)
    · simpa using ih
    · rfl

private theorem sliceEdgeVals_map_nil (ids : List LLBCSharp.AbsId) (vals : List LLBC.DataVal)
    (cid : LLBCSharp.AbsId) :
    ((LLBCSharp.sliceEdgeVals (ids.map (·, ([] : List LLBCSharp.DataTy))) vals).find?
      (fun p => p.1 == cid)).elim [] Prod.snd = [] := by
  induction ids generalizing vals with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.map, LLBCSharp.sliceEdgeVals, List.find?]
    cases (x == cid)
    · simpa using ih (vals.drop 0)
    · rfl

private theorem substGState_edgeChildTysOf_nil (θ : TySubst) (Ω : GState)
    (aid : LLBCSharp.AbsId) (u : LLBCSharp.Unnamed) (v : LLBCSharp.Val)
    (ℓ : LLBC.Loan) (σ : LLBCSharp.SymId) (pid cid : LLBCSharp.AbsId) :
    ((((substGState swapViaGuardsGenDecl.tyParams θ Ω).removeAbs aid).set
        (.unnamed u) v).resolvePendingLoanProjs ℓ σ).edgeChildTysOf pid cid = [] := by
  dsimp only [LLBCSharp.State.edgeChildTysOf, LLBCSharp.State.findAbs?,
    LLBCSharp.State.resolvePendingLoanProjs, LLBCSharp.State.set, LLBCSharp.State.removeAbs,
    substGState, substGStateWith]
  cases hfind : (List.map (fun B => { B with projs := B.projs.map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ) })
      (((Ω.abs.filterMap (substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ
        ((Ω.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId))).filter
        (fun A => A.absId != aid)))).find? (fun A => A.absId == pid) with
  | none => rfl
  | some C =>
    have hmem := List.mem_of_find?_eq_some hfind
    rw [List.mem_map] at hmem
    obtain ⟨C1, hC1, rfl⟩ := hmem
    rw [List.mem_filter] at hC1
    rw [List.mem_filterMap] at hC1
    obtain ⟨⟨Cg, _, hCg⟩, _⟩ := hC1
    unfold substGRegionAbsWith? at hCg
    split at hCg
    · cases hCg
    · injection hCg with hEq
      have hedge : ∃ ids : List LLBCSharp.AbsId,
          C1.edgeOutTys = ids.map (·, ([] : List LLBCSharp.DataTy)) := by
        rw [← hEq]; exact ⟨_, rfl⟩
      obtain ⟨ids, hids⟩ := hedge
      dsimp only [LLBCSharp.RegionAbs.edgeOutTysFor]
      rw [hids]
      exact edgeOutTysFor_eq_nil_of_map ids cid

private theorem regionAbs_allInSlotData_nil_of_projLoans {σ : LLBCSharp.SymId}
    (B : LLBCSharp.RegionAbs)
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBCSharp.DataTy)
    (hv : B.vals = [])
    (hp : ∃ τ_p R_p, B.projs = [.projLoans σ τ_p R_p] ∧
      LLBCSharp.giveBackDataTy? R_p τ_p = none)
    (he : ∀ aid_p, edgeChildTys aid_p B.absId = []) :
    B.allInSlotData edgeChildTys = [] := by
  obtain ⟨τ_p, R_p, hp_eq, hgb⟩ := hp
  have hin : B.inSlotData = [] := by
    simp [LLBCSharp.RegionAbs.inSlotData, hv, LLBCSharp.RegionAbs.loansMutData,
      LLBCSharp.RegionAbs.projLoansData, hp_eq, LLBCSharp.AbsProj.projLoansSlotData?, hgb]
  have hpend : B.pendingProjLoansData = [] := by
    simp [LLBCSharp.RegionAbs.pendingProjLoansData, hp_eq, LLBCSharp.AbsProj.pendingProjLoansSlotData?]
  have hchild : B.childOutSlotData edgeChildTys = [] := by
    simp [LLBCSharp.RegionAbs.childOutSlotData, he]
  simp [LLBCSharp.RegionAbs.allInSlotData, hin, hpend, hchild]

private theorem bindEndAbsPairs_singleton_nil_vars {E : Effect} (u : LLBCSharp.Unnamed)
    (σ : LLBCSharp.SymId) (τ : LLBCSharp.Ty) (allOuts : List LLBC.DataVal) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.bindEndAbsPairs (allOuts.take 1) [(u, σ, τ)] 0 ρ =
      (ρ.setVar (.sym σ) (allOuts[0]?.getD (LLBCSharp.defaultDataVal τ))).setVar
        (.anon u) (allOuts[0]?.getD (LLBCSharp.defaultDataVal τ)) := by
  cases allOuts <;> rfl

private theorem list_nodup_filter_map_absId (L : List LLBCSharp.RegionAbs) (p : LLBCSharp.RegionAbs → Bool)
    (h : (L.map LLBCSharp.RegionAbs.absId).Nodup) :
    ((L.filter p).map LLBCSharp.RegionAbs.absId).Nodup :=
  h.sublist (List.Sublist.map _ (List.filter_sublist))

private theorem list_nodup_resolvePending_absId (L : List LLBCSharp.RegionAbs)
    (ℓ : LLBC.Loan) (σ : LLBCSharp.SymId)
    (h : (L.map LLBCSharp.RegionAbs.absId).Nodup) :
    ((L.map fun B => { B with projs := B.projs.map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ) }).map
      LLBCSharp.RegionAbs.absId).Nodup := by
  have hmap : ∀ M : List LLBCSharp.RegionAbs,
      (M.map fun B => { B with projs := B.projs.map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ) }).map
        LLBCSharp.RegionAbs.absId = M.map LLBCSharp.RegionAbs.absId := by
    intro M
    induction M with
    | nil => rfl
    | cons B tl ih =>
      change B.absId :: _ = B.absId :: _
      rw [ih]
  rw [hmap L]
  exact h

private theorem substGState_abs_nodup (θ : TySubst) (Ω : GState)
    (hnd : (Ω.abs.map GRegionAbs.absId).Nodup) :
    ((substGState swapViaGuardsGenDecl.tyParams θ Ω).abs.map LLBCSharp.RegionAbs.absId).Nodup := by
  have hsub : ∀ (L : List GRegionAbs) (ks : List LLBCSharp.AbsId),
      (L.map GRegionAbs.absId).Nodup →
      ((L.filterMap (substGRegionAbs? swapViaGuardsGenDecl.tyParams θ ks)).map
        LLBCSharp.RegionAbs.absId).Nodup := by
    intro L ks h
    induction L with
    | nil => simp
    | cons B tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
      simp only [List.filterMap_cons]
      cases hB : substGRegionAbs? swapViaGuardsGenDecl.tyParams θ ks B with
      | none => exact ih h.2
      | some Bc =>
        have hid : Bc.absId = B.absId := by
          unfold substGRegionAbs? substGRegionAbsWith? at hB
          split at hB; cases hB; injection hB with hEq; rw [← hEq]
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨fun ⟨C, hC, heq⟩ => ?_, ih h.2⟩
        rw [List.mem_filterMap] at hC
        obtain ⟨B', hB', hB'c⟩ := hC
        have hid' : C.absId = B'.absId := by
          unfold substGRegionAbs? substGRegionAbsWith? at hB'c
          split at hB'c; cases hB'c; injection hB'c with hEq; rw [← hEq]
        exact h.1 ⟨B', hB', by rw [← hid', heq, hid]⟩
  exact hsub Ω.abs _ hnd

private theorem applyReorgEndAbsNestedITree_pipe_step {E : Effect} {R : Type}
    (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    (Ω : GState) (A : GRegionAbs) (u : LLBCSharp.Unnamed) (ℓ : LLBC.Loan) (σ : LLBCSharp.SymId)
    (τ_g_g : GTy) (aid cid : LLBCSharp.AbsId)
    (hpipe : pipeEndAbsCheck Ω A aid cid ℓ = true)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (backA backC : LLBCSharp.BackClosure E)
    (hbA : ρ.getBack aid = some backA) (hbC : ρ.getBack cid = some backC)
    (rhs : LLBC.DataVal → ITree (BaseE ⊕ₑ E) R)
    (hk : ∀ (dv : LLBC.DataVal) (ρ' : LLBCSharp.SemEnv E),
      ρ'.vars = ((ρ.setVar (.sym σ) dv).setVar (.anon u) dv).vars →
      (∀ a, a ≠ cid → ρ'.getBack a = ρ.getBack a) →
      (∃ backC', ρ'.getBack cid = some backC' ∧ backC' [] = backC []) →
      k ρ' = rhs dv) :
    let keptIds := (Ω.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams (fun _ => τ))).map GRegionAbs.absId
    let Ω_rem := (substGState swapViaGuardsGenDecl.tyParams (fun _ => τ) Ω).removeAbs aid
    let Ω_mid_c := (Ω_rem.set (.unnamed u) (.borrowMut ℓ (.symB σ (substGTySym (fun _ => τ) τ_g_g)))).resolvePendingLoanProjs ℓ σ
    LLBCSharp.applyReorgEndAbsNestedITree (substGAbsOf (fun _ => τ) keptIds A)
      Ω_rem.abs Ω_mid_c [] [(u, σ, substGTySym (fun _ => τ) τ_g_g)]
      [(u, ℓ, σ, substGTySym (fun _ => τ) τ_g_g)] k ρ =
      ITree.bind (backA []) fun allOuts =>
        rhs (allOuts[0]?.getD (LLBCSharp.defaultDataVal (substGTySym (fun _ => τ) τ_g_g))) := by
  intro keptIds Ω_rem Ω_mid_c
  simp only [pipeEndAbsCheck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    decide_eq_true_eq] at hpipe
  rcases hpipe with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hA_reg_e, hA_id⟩, hne_ac⟩, hlookA⟩, hA_edge⟩, hA_projs_e⟩, hA_vals⟩, hnd_g⟩, hlookB⟩, hall⟩
  have hA_reg : A.regions ≠ [] := fun h => by rw [h] at hA_reg_e; cases hA_reg_e
  have hA_projs : A.projs = [] := hA_projs_e
  cases hvA : A.vals with
  | nil => simp [hvA] at hA_vals
  | cons v1 vs1 =>
    cases vs1 with
    | nil => simp [hvA] at hA_vals
    | cons v2 vs2 =>
      cases vs2 with
      | cons _ _ => simp [hvA] at hA_vals
      | nil =>
        simp only [hvA] at hA_vals
        cases v1 <;> (try dsimp only at hA_vals; try exact absurd hA_vals Bool.false_ne_true)
        rename_i ℓ1 w1
        cases w1 <;> (try dsimp only at hA_vals; try exact absurd hA_vals Bool.false_ne_true)
        rename_i τ_g1
        cases v2 <;> (try dsimp only at hA_vals; try exact absurd hA_vals Bool.false_ne_true)
        rename_i σ2 τ2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hA_vals
        rcases hA_vals with ⟨rfl, rfl⟩
        cases hB_eq : Ω.lookupAbs? cid with
        | none => simp [hB_eq] at hlookB
        | some B =>
          simp only [hB_eq] at hlookB
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, decide_eq_true_eq] at hlookB
          rcases hlookB with ⟨⟨⟨hB_reg_e, hB_vals_e⟩, hB_waits⟩, hB_projs⟩
          have hB_reg : B.regions ≠ [] := fun h => by rw [h] at hB_reg_e; cases hB_reg_e
          have hB_vals : B.vals = [] := hB_vals_e
          cases hpB : B.projs with
          | nil => simp [hpB] at hB_projs
          | cons pB psB =>
            cases psB with
            | cons _ _ => simp [hpB] at hB_projs
            | nil =>
              simp only [hpB] at hB_projs
              cases pB <;> (try dsimp only at hB_projs; try exact absurd hB_projs Bool.false_ne_true)
              rename_i ℓp τp Rp
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hB_projs
              rcases hB_projs with ⟨⟨rfl, rfl⟩, rfl⟩
              ·
                      have hsubA : substGRegionAbs? swapViaGuardsGenDecl.tyParams (fun _ => τ) keptIds A =
                          some (substGAbsOf (fun _ => τ) keptIds A) :=
                        substGRegionAbs?_not_erased_svg (fun _ => τ) keptIds A hA_reg
                      have hsubB : substGRegionAbs? swapViaGuardsGenDecl.tyParams (fun _ => τ) keptIds B =
                          some (substGAbsOf (fun _ => τ) keptIds B) :=
                        substGRegionAbs?_not_erased_svg (fun _ => τ) keptIds B hB_reg
                      have hlen : (substGAbsOf (fun _ => τ) keptIds A).allOutSlotData.length = 1 := by
                        simp [LLBCSharp.RegionAbs.allOutSlotData, LLBCSharp.RegionAbs.outSlotData,
                          substGAbsOf, hvA, hA_projs, LLBCSharp.RegionAbs.borrowsMutData,
                          LLBCSharp.RegionAbs.projBorrowsData, LLBCSharp.RegionAbs.pendingProjBorrowsData,
                          substGValWith, LLBCSharp.Val.activeBorrowsMutData]
                      have hedgeA : (substGAbsOf (fun _ => τ) keptIds A).edgeOutTys =
                          ([cid].filter (keptIds.contains ·)).map (·, ([] : List LLBCSharp.DataTy)) := by
                        simp [substGAbsOf, hA_edge]
                      have hedge_nil : ∀ pid c,
                          (if pid == (substGAbsOf (fun _ => τ) keptIds A).absId then
                            (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
                          else Ω_mid_c.edgeChildTysOf pid c) = [] := by
                        intro pid c
                        split
                        · dsimp only [LLBCSharp.RegionAbs.edgeOutTysFor]
                          rw [hedgeA]
                          exact edgeOutTysFor_eq_nil_of_map _ c
                        · exact substGState_edgeChildTysOf_nil (fun _ => τ) Ω aid u _ ℓp σ pid c
                      have hnd_rem : (Ω_rem.abs.map LLBCSharp.RegionAbs.absId).Nodup :=
                        list_nodup_filter_map_absId _ _ (substGState_abs_nodup (fun _ => τ) Ω hnd_g)
                      have hnd_mid : (Ω_mid_c.abs.map LLBCSharp.RegionAbs.absId).Nodup :=
                        list_nodup_resolvePending_absId _ ℓp σ hnd_rem
                      have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hlookA
                      have hA_ner : A.isErased swapViaGuardsGenDecl.tyParams (fun _ => τ) = false :=
                        not_isErased_of_regions_ne_nil_svg (fun _ => τ) A hA_reg
                      have haid_kept : keptIds.contains aid = true := by
                        rw [List.contains_iff_exists_mem_beq]
                        refine ⟨A.absId, List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hA_mem, by simp [hA_ner]⟩, rfl⟩,
                          by simp [hA_id]⟩
                      have hB_mem : B ∈ Ω.abs := List.mem_of_find?_eq_some hB_eq
                      have hB_id : B.absId = cid := by
                        have := List.find?_some hB_eq
                        simpa using this
                      have hBc_mem_top : substGAbsOf (fun _ => τ) keptIds B ∈
                          (substGState swapViaGuardsGenDecl.tyParams (fun _ => τ) Ω).abs := by
                        dsimp only [substGState, substGStateWith]
                        rw [List.mem_filterMap]
                        refine ⟨B, hB_mem, ?_⟩
                        simpa [substGRegionAbs?] using hsubB
                      have hBc_mem_rem : substGAbsOf (fun _ => τ) keptIds B ∈ Ω_rem.abs := by
                        refine List.mem_filter.mpr ⟨hBc_mem_top, ?_⟩
                        have hBc_id : (substGAbsOf (fun _ => τ) keptIds B).absId = cid := hB_id
                        simp [hBc_id, bne_iff_ne, Ne.symm hne_ac]
                      have hreg0 : ([0] : List LLBC.RegionVar).flatMap
                          (mapRegion swapViaGuardsGenDecl.tyParams (fun _ => τ)) = [0] := by
                        simp [mapRegion, swapViaGuardsGenDecl]
                      have hτ_eq : substGTySym (fun _ => τ) (.adt (gMutexGuardSpec 0 (.tvar 0))) =
                          toSymbolicTy (.adt (mutexGuardSpec 0 τ)) := by
                        simp [substGTySym, substGTy, substGAdtSpec_gMutexGuardSpec]
                      have hgb : LLBCSharp.giveBackDataTy? [0]
                          (substGTySym (fun _ => τ) (.adt (gMutexGuardSpec 0 (.tvar 0)))) = none := by
                        rw [hτ_eq]
                        have h := giveBackDataTy?_mutexGuard_none [0] τ ht_hb
                        simpa [toSymbolicTy] using h
                      have hBc_vals : (substGAbsOf (fun _ => τ) keptIds B).vals = [] := by
                        simp [substGAbsOf, hB_vals]
                      have hBc_projs : (substGAbsOf (fun _ => τ) keptIds B).projs =
                          [.pendingProjLoans ℓp (substGTySym (fun _ => τ) (.adt (gMutexGuardSpec 0 (.tvar 0)))) [0]] := by
                        simp [substGAbsOf, hpB, substGAbsProj?, hreg0]
                      have hno_pend : ∀ a, a ≠ cid → ∀ C ∈ Ω_rem.abs, C.absId = a →
                          ∀ τ' R', LLBCSharp.AbsProj.pendingProjLoans ℓp τ' R' ∉ C.projs := by
                        intro a hne C hC ha τ' R' hmem_p
                        dsimp only [Ω_rem, LLBCSharp.State.removeAbs] at hC
                        rw [List.mem_filter] at hC
                        obtain ⟨hC_top, hC_ne⟩ := hC
                        dsimp only [substGState, substGStateWith] at hC_top
                        rw [List.mem_filterMap] at hC_top
                        obtain ⟨Cg, hCg_mem, hCg_sub⟩ := hC_top
                        have hCg_id : Cg.absId = a := by
                          unfold substGRegionAbsWith? at hCg_sub
                          split at hCg_sub
                          · cases hCg_sub
                          · injection hCg_sub with hEq
                            rw [← hEq] at ha
                            exact ha
                        have hCg_ne_aid : Cg.absId ≠ aid := by
                          have : C.absId != aid := hC_ne
                          rw [ha, ← hCg_id] at this
                          simpa [bne_iff_ne] using this
                        have hCg_ne_cid : Cg.absId ≠ cid := by rw [hCg_id]; exact hne
                        have hall_Cg := List.all_eq_true.mp hall Cg hCg_mem
                        simp only [Bool.or_eq_true, beq_iff_eq, hCg_ne_aid, hCg_ne_cid, false_or,
                          Bool.and_eq_true, Bool.not_eq_true'] at hall_Cg
                        have hCg_no_p := hall_Cg.2
                        have hC_projs : C.projs = Cg.projs.filterMap
                            (substGAbsProj? swapViaGuardsGenDecl.tyParams (fun _ => τ)) := by
                          unfold substGRegionAbsWith? at hCg_sub
                          split at hCg_sub
                          · cases hCg_sub
                          · injection hCg_sub with hEq
                            rw [← hEq]
                            rfl
                        rw [hC_projs, List.mem_filterMap] at hmem_p
                        obtain ⟨pg, hpg_mem, hpg_sub⟩ := hmem_p
                        cases pg with
                        | pendingProjLoans ℓg τg Rg =>
                          simp only [substGAbsProj?] at hpg_sub
                          split at hpg_sub
                          · cases hpg_sub
                          · injection hpg_sub with hEq
                            have hℓg : ℓg = ℓp := by
                              have := congrArg (fun | LLBCSharp.AbsProj.pendingProjLoans l _ _ => l | _ => 0) hEq
                              exact this
                            have hCg_any : (Cg.projs.any fun p => p.isPendingProjLoans && p.containsLoan ℓp) = true := by
                              rw [List.any_eq_true]
                              refine ⟨.pendingProjLoans ℓg τg Rg, hpg_mem, ?_⟩
                              simp only [GAbsProj.isPendingProjLoans, GAbsProj.containsLoan, hℓg,
                                beq_self_eq_true, Bool.and_self]
                            rw [hCg_any] at hCg_no_p
                            cases hCg_no_p
                        | projLoans _ _ _ =>
                          simp only [substGAbsProj?] at hpg_sub; split at hpg_sub <;> cases hpg_sub
                        | projBorrows _ _ _ =>
                          simp only [substGAbsProj?] at hpg_sub; split at hpg_sub <;> cases hpg_sub
                        | pendingProjBorrows _ _ _ =>
                          simp only [substGAbsProj?] at hpg_sub; split at hpg_sub <;> cases hpg_sub
                      let B_mid : LLBCSharp.RegionAbs :=
                        { substGAbsOf (fun _ => τ) keptIds B with
                          projs := (substGAbsOf (fun _ => τ) keptIds B).projs.map
                            (LLBCSharp.AbsProj.resolvePendingLoan ℓp σ) }
                      have hBmid_mem : B_mid ∈ Ω_mid_c.abs := List.mem_map.mpr ⟨_, hBc_mem_rem, rfl⟩
                      have hBmid_id : B_mid.absId = cid := hB_id
                      have hBmid_wait : aid ∈ B_mid.waitsOn := by
                        change aid ∈ (B.waitsOn.filter (keptIds.contains ·))
                        rw [hB_waits]
                        exact List.mem_filter.mpr ⟨List.mem_cons_self, haid_kept⟩
                      have hBmid_vals : B_mid.vals = [] := hBc_vals
                      have hBmid_projs : B_mid.projs =
                          [.projLoans σ (substGTySym (fun _ => τ) (.adt (gMutexGuardSpec 0 (.tvar 0)))) [0]] := by
                        simp [B_mid, hBc_projs, LLBCSharp.AbsProj.resolvePendingLoan]
                      have hno_wait : ∀ a, a ≠ cid → ∀ C ∈ Ω_mid_c.abs, C.absId = a → aid ∉ C.waitsOn := by
                        intro a hne C hC ha hmem_w
                        dsimp only [Ω_mid_c, LLBCSharp.State.resolvePendingLoanProjs, LLBCSharp.State.set,
                          Ω_rem, LLBCSharp.State.removeAbs] at hC
                        rw [List.mem_map] at hC
                        obtain ⟨C1, hC1, rfl⟩ := hC
                        rw [List.mem_filter] at hC1
                        obtain ⟨hC1_top, hC1_ne⟩ := hC1
                        dsimp only [substGState, substGStateWith] at hC1_top
                        rw [List.mem_filterMap] at hC1_top
                        obtain ⟨Cg, hCg_mem, hCg_sub⟩ := hC1_top
                        have hCg_id : Cg.absId = a := by
                          unfold substGRegionAbsWith? at hCg_sub
                          split at hCg_sub
                          · cases hCg_sub
                          · injection hCg_sub with hEq
                            rw [← hEq] at ha
                            exact ha
                        have hCg_ne_aid : Cg.absId ≠ aid := by
                          have : C1.absId != aid := hC1_ne
                          rw [show C1.absId = a from ha, ← hCg_id] at this
                          simpa [bne_iff_ne] using this
                        have hCg_ne_cid : Cg.absId ≠ cid := by rw [hCg_id]; exact hne
                        have hall_Cg := List.all_eq_true.mp hall Cg hCg_mem
                        simp only [Bool.or_eq_true, beq_iff_eq, hCg_ne_aid, hCg_ne_cid, false_or,
                          Bool.and_eq_true, Bool.not_eq_true'] at hall_Cg
                        have hCg_now := hall_Cg.1
                        have hC_waits : C1.waitsOn = Cg.waitsOn.filter (keptIds.contains ·) := by
                          unfold substGRegionAbsWith? at hCg_sub
                          split at hCg_sub
                          · cases hCg_sub
                          · injection hCg_sub with hEq
                            rw [← hEq]
                        have hmem_w' : aid ∈ C1.waitsOn := hmem_w
                        rw [hC_waits, List.mem_filter] at hmem_w'
                        have hcontains : Cg.waitsOn.contains aid = true :=
                          List.elem_eq_true_of_mem hmem_w'.1
                        rw [hcontains] at hCg_now
                        cases hCg_now
                      dsimp only [LLBCSharp.applyReorgEndAbsNestedITree]
                      have hAbsId : (substGAbsOf (fun _ => τ) keptIds A).absId = aid := hA_id
                      rw [hAbsId, hbA]
                      dsimp only
                      apply congrArg (ITree.bind (backA []))
                      funext allOuts
                      rw [hlen, bindEndAbsPairs_singleton_nil_vars]
                      dsimp only [LLBCSharp.applyProjLinksNestedITree]
                      have hedge_nil' : ∀ pid c,
                          (if pid == aid then (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
                           else Ω_mid_c.edgeChildTysOf pid c) = [] := by
                        intro pid c
                        rw [← hAbsId]
                        exact hedge_nil pid c
                      let ρ₁ : LLBCSharp.SemEnv E :=
                        (ρ.setVar (.sym σ) (allOuts[0]?.getD (LLBCSharp.defaultDataVal (substGTySym (fun _ => τ) τ_g_g)))).setVar
                          (.anon u) (allOuts[0]?.getD (LLBCSharp.defaultDataVal (substGTySym (fun _ => τ) τ_g_g)))
                      have hρ₁_back : ∀ a, ρ₁.getBack a = ρ.getBack a := fun a => rfl
                      have hw1 := applyPendingLoanWrapsITree_singleton_eq
                        (fun pid c => if pid == aid then
                          (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
                          else Ω_mid_c.edgeChildTysOf pid c)
                        Ω_rem.abs u ℓp σ (substGTySym (fun _ => τ) τ_g_g) ρ₁ hnd_rem
                      let ρ₂ : LLBCSharp.SemEnv E := LLBCSharp.applyPendingLoanWrapsITree
                        (fun pid c => if pid == aid then
                          (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
                          else Ω_mid_c.edgeChildTysOf pid c)
                        Ω_rem.abs [(u, ℓp, σ, substGTySym (fun _ => τ) τ_g_g)] ρ₁
                      have hBc_id : (substGAbsOf (fun _ => τ) keptIds B).absId = cid := hB_id
                      have hρ₂_cid : ∃ backC₁, ρ₂.getBack cid = some backC₁ ∧ backC₁ [] = backC [] := by
                        have := hw1.2.2 (substGAbsOf (fun _ => τ) keptIds B) backC hBc_mem_rem hBc_vals
                          ⟨_, [0], hBc_projs, hgb⟩ (fun pid => by rw [hBc_id]; exact hedge_nil' pid cid)
                        rw [hBc_id, hρ₁_back cid, hbC] at this
                        exact this rfl
                      obtain ⟨backC₁, hρ₂_cid_eq, hρ₂_cid_nil⟩ := hρ₂_cid
                      have hc1 := applyChildOutsITree_pipe_eq aid
                        (fun cid' => ((LLBCSharp.sliceEdgeVals (substGAbsOf (fun _ => τ) keptIds A).edgeOutTys
                          (allOuts.drop 1)).find? (fun p => p.1 == cid')).elim [] Prod.snd)
                        (fun pid c => if pid == aid then
                          (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
                          else Ω_mid_c.edgeChildTysOf pid c)
                        Ω_mid_c.abs ρ₂ hnd_mid
                      have hρ₄_vars : (LLBCSharp.applyChildOutsITree aid
                          (fun cid' => ((LLBCSharp.sliceEdgeVals (substGAbsOf (fun _ => τ) keptIds A).edgeOutTys
                            (allOuts.drop 1)).find? (fun p => p.1 == cid')).elim [] Prod.snd)
                          (fun pid c => if pid == aid then
                            (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
                            else Ω_mid_c.edgeChildTysOf pid c)
                          Ω_mid_c.abs ρ₂).vars = ρ₁.vars := by
                        rw [hc1.1, hw1.1]
                      have hρ₄_other : ∀ a, a ≠ cid →
                          (LLBCSharp.applyChildOutsITree aid
                            (fun cid' => ((LLBCSharp.sliceEdgeVals (substGAbsOf (fun _ => τ) keptIds A).edgeOutTys
                              (allOuts.drop 1)).find? (fun p => p.1 == cid')).elim [] Prod.snd)
                            (fun pid c => if pid == aid then
                              (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
                              else Ω_mid_c.edgeChildTysOf pid c)
                            Ω_mid_c.abs ρ₂).getBack a = ρ.getBack a := by
                        intro a ha
                        rw [hc1.2.1 a (hno_wait a ha), hw1.2.1 a (hno_pend a ha), hρ₁_back a]
                      have hBmid_all : B_mid.allInSlotData
                          (fun pid c => if pid == aid then
                            (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
                            else Ω_mid_c.edgeChildTysOf pid c) = [] :=
                        regionAbs_allInSlotData_nil_of_projLoans B_mid _ hBmid_vals
                          ⟨_, [0], hBmid_projs, hgb⟩ (fun pid => by rw [hBmid_id]; exact hedge_nil' pid cid)
                      have hBmid_rem_all : (B_mid.removeWaitsOn aid).allInSlotData
                          (fun pid c => if pid == aid then
                            (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
                            else Ω_mid_c.edgeChildTysOf pid c) = [] :=
                        regionAbs_allInSlotData_nil_of_projLoans (B_mid.removeWaitsOn aid) _ hBmid_vals
                          ⟨_, [0], hBmid_projs, hgb⟩ (fun pid => by
                            have hrem_id : (B_mid.removeWaitsOn aid).absId = cid := hBmid_id
                            rw [hrem_id]; exact hedge_nil' pid cid)
                      have hslice_nil : ((LLBCSharp.sliceEdgeVals (substGAbsOf (fun _ => τ) keptIds A).edgeOutTys
                          (allOuts.drop 1)).find? (fun p => p.1 == B_mid.absId)).elim [] Prod.snd = [] := by
                        rw [hedgeA]
                        exact sliceEdgeVals_map_nil _ (allOuts.drop 1) B_mid.absId
                      have hρ₄_cid : ∃ backC',
                          (LLBCSharp.applyChildOutsITree aid
                            (fun cid' => ((LLBCSharp.sliceEdgeVals (substGAbsOf (fun _ => τ) keptIds A).edgeOutTys
                              (allOuts.drop 1)).find? (fun p => p.1 == cid')).elim [] Prod.snd)
                            (fun pid c => if pid == aid then
                              (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
                              else Ω_mid_c.edgeChildTysOf pid c)
                            Ω_mid_c.abs ρ₂).getBack cid = some backC' ∧ backC' [] = backC [] := by
                        have := hc1.2.2 B_mid backC₁ hBmid_mem hBmid_wait hslice_nil hBmid_all hBmid_rem_all
                        rw [hBmid_id] at this
                        obtain ⟨backC', hbackC', hnil⟩ := this hρ₂_cid_eq
                        exact ⟨backC', hbackC', by rw [hnil, hρ₂_cid_nil]⟩
                      exact hk _ _ hρ₄_vars hρ₄_other hρ₄_cid

private theorem semEnv_setVar_vars_eq {E : Effect} {ρ₁ ρ₂ : LLBCSharp.SemEnv E}
    (h : ρ₁.vars = ρ₂.vars) (k : LLBCSharp.VarKey) (v : LLBC.DataVal) :
    (ρ₁.setVar k v).vars = (ρ₂.setVar k v).vars := by
  dsimp only [LLBCSharp.SemEnv.setVar]
  exact congrArg (fun m => m.set k v) h

private theorem semEnv_getVar_eq_of_vars_eq {E : Effect} {ρ₁ ρ₂ : LLBCSharp.SemEnv E}
    (h : ρ₁.vars = ρ₂.vars) (k : LLBCSharp.VarKey) :
    ρ₁.getVar k = ρ₂.getVar k := by
  dsimp only [LLBCSharp.SemEnv.getVar]
  exact congrArg (fun m => m.lookup? k) h

private theorem endMut_inVar_symB_step_eq {E : Effect} {R : Type}
    (θ : TySubst) (Ω : GState) (x : String) (u : LLBCSharp.Unnamed)
    (ℓ : LLBC.Loan) (σ : LLBCSharp.SymId) (τ_s : GTy)
    (hbor : Ω.lookupHole? (.inVar (.unnamed u) .hole) = some (.borrowMut ℓ (.symB σ τ_s)))
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    LLBCSharp.applyReorgEndMutITree (substGState swapViaGuardsGenDecl.tyParams θ Ω)
      (substGHole (.inVar (.var x) .hole)) (substGHole (.inVar (.unnamed u) .hole)) k ρ =
      ITree.bind (match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub)
        (fun dv => k (ρ.setVar (.prog x) dv)) := by
  dsimp only [LLBCSharp.applyReorgEndMutITree]
  rw [holeToITreeState_subst_inVar_borrowMut_symB swapViaGuardsGenDecl.tyParams θ hbor]
  rfl

private theorem svg_reorgB_eq {R : Type} (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    (b_d1_m1 b_d1_p0 b_d2_m1 b_d2_p0 : LLBCSharp.BackClosure SpecE)
    (k : LLBCSharp.ContITree SpecE R)
    (ρ : LLBCSharp.SemEnv SpecE)
    (hb3 : ρ.getBack 3 = some b_d1_m1) (hb4 : ρ.getBack 4 = some b_d1_p0)
    (hb6 : ρ.getBack 6 = some b_d2_m1) (hb7 : ρ.getBack 7 = some b_d2_p0)
    (rhs : LLBC.DataVal → LLBC.DataVal → ITree (BaseE ⊕ₑ SpecE) R)
    (hk : ∀ (dg1 dg2 : LLBC.DataVal) (ρ' : LLBCSharp.SemEnv SpecE),
      ρ'.vars = ((((((ρ.setVar (.sym 9) dg1).setVar (.anon 9) dg1).setVar
        (.sym 10) dg2).setVar (.anon 10) dg2).setVar (.prog "g1") dg1).setVar (.prog "g2") dg2).vars →
      (∀ a, a ≠ 4 → a ≠ 7 → ρ'.getBack a = ρ.getBack a) →
      (∃ b4' b7', ρ'.getBack 4 = some b4' ∧ b4' [] = b_d1_p0 [] ∧
        ρ'.getBack 7 = some b7' ∧ b7' [] = b_d2_p0 []) →
      k ρ' = rhs dg1 dg2) :
    lowerReorgGenCont swapViaGuardsGenDecl.tyParams (fun _ => τ)
      (splitReorgTrans svg_reorgAB).2.2 k ρ =
      ITree.bind (b_d1_m1 []) fun allOuts1 =>
        ITree.bind (b_d2_m1 []) fun allOuts2 =>
          let dflt := LLBCSharp.defaultDataVal (substGTySym (fun _ => τ)
            (.adt (gMutexGuardSpec 0 (.tvar 0))))
          rhs (allOuts1[0]?.getD dflt) (allOuts2[0]?.getD dflt) := by
  dsimp only [splitReorgTrans, svg_reorgAB]
  iterate 3 erw [lowerReorgGenCont_trans]
  dsimp only [lowerReorgGenCont, lowerReleaseValsAux, lowerReleaseProjsAux,
    Generic.bindShrReleasesITree?, Option.getD, id_eq]
  rw [not_isErased_of_regions_ne_nil_svg (θ := fun _ => τ)]
  · rw [substGRegionAbs?_not_erased_svg (θ := fun _ => τ)]
    · rw [hasBorrows_substGTySym_of_explicitReg0 (fun _ => τ) _ (by decide)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Generic.bindShrReleasesITree?]
      refine applyReorgEndAbsNestedITree_pipe_step τ ht_hb _ _ 9 4 9 _ 3 4 ?_ _ ρ b_d1_m1 b_d1_p0
        hb3 hb4
        (fun dg1 => ITree.bind (b_d2_m1 []) fun allOuts2 =>
          rhs dg1 (allOuts2[0]?.getD (LLBCSharp.defaultDataVal (substGTySym (fun _ => τ)
            (.adt (gMutexGuardSpec 0 (.tvar 0))))))) ?_
      · decide
      intro dg1 ρ₁ hρ₁_vars hρ₁_other ⟨b4', hb4'_eq, hb4'_nil⟩
      have hρ₁_6 : ρ₁.getBack 6 = some b_d2_m1 := by rw [hρ₁_other 6 (by decide), hb6]
      have hρ₁_7 : ρ₁.getBack 7 = some b_d2_p0 := by rw [hρ₁_other 7 (by decide), hb7]
      rw [not_isErased_of_regions_ne_nil_svg (θ := fun _ => τ)]
      · rw [substGRegionAbs?_not_erased_svg (θ := fun _ => τ)]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine applyReorgEndAbsNestedITree_pipe_step τ ht_hb _ _ 10 6 10 _ 6 7 ?_ _ ρ₁ b_d2_m1 b_d2_p0
            hρ₁_6 hρ₁_7 (fun dg2 => rhs dg1 dg2) ?_
          · decide
          intro dg2 ρ₂ hρ₂_vars hρ₂_other ⟨b7', hb7'_eq, hb7'_nil⟩
          rw [endMut_inVar_symB_step_eq (fun _ => τ) _ "g1" 9 4 9 (.adt (gMutexGuardSpec 0 (.tvar 0)))]
          · have hget9 : ρ₂.getVar (.sym 9) = some dg1 := by
              rw [semEnv_getVar_eq_of_vars_eq hρ₂_vars]
              have hlookup10 : ((((ρ₁.setVar (.sym 10) dg2).setVar (.anon 10) dg2)).getVar (.sym 9)) =
                  ρ₁.getVar (.sym 9) := by
                simp [LLBCSharp.SemEnv.getVar, LLBCSharp.SemEnv.setVar, DataEnv.lookup?_set]
              rw [hlookup10, semEnv_getVar_eq_of_vars_eq hρ₁_vars]
              simp [LLBCSharp.SemEnv.getVar, LLBCSharp.SemEnv.setVar, DataEnv.lookup?_set]
            rw [hget9]
            simp only [ITree.bind_ret]
            rw [endMut_inVar_symB_step_eq (fun _ => τ) _ "g2" 10 6 10 (.adt (gMutexGuardSpec 0 (.tvar 0)))]
            · have hget10 : (ρ₂.setVar (.prog "g1") dg1).getVar (.sym 10) = some dg2 := by
                have : (ρ₂.setVar (.prog "g1") dg1).getVar (.sym 10) = ρ₂.getVar (.sym 10) := by
                  simp [LLBCSharp.SemEnv.getVar, LLBCSharp.SemEnv.setVar, DataEnv.lookup?_set]
                rw [this, semEnv_getVar_eq_of_vars_eq hρ₂_vars]
                simp [LLBCSharp.SemEnv.getVar, LLBCSharp.SemEnv.setVar, DataEnv.lookup?_set]
              rw [hget10]
              simp only [ITree.bind_ret]
              have hfinal_vars : ((ρ₂.setVar (.prog "g1") dg1).setVar (.prog "g2") dg2).vars =
                  ((((((ρ.setVar (.sym 9) dg1).setVar (.anon 9) dg1).setVar
                    (.sym 10) dg2).setVar (.anon 10) dg2).setVar (.prog "g1") dg1).setVar (.prog "g2") dg2).vars := by
                apply semEnv_setVar_vars_eq
                apply semEnv_setVar_vars_eq
                rw [hρ₂_vars]
                apply semEnv_setVar_vars_eq
                apply semEnv_setVar_vars_eq
                exact hρ₁_vars
              have hfinal_other : ∀ a, a ≠ 4 → a ≠ 7 →
                  ((ρ₂.setVar (.prog "g1") dg1).setVar (.prog "g2") dg2).getBack a = ρ.getBack a := by
                intro a h4 h7
                change ρ₂.getBack a = ρ.getBack a
                rw [hρ₂_other a h7, hρ₁_other a h4]
              have hfinal_47 : ∃ b4' b7',
                  ((ρ₂.setVar (.prog "g1") dg1).setVar (.prog "g2") dg2).getBack 4 = some b4' ∧ b4' [] = b_d1_p0 [] ∧
                  ((ρ₂.setVar (.prog "g1") dg1).setVar (.prog "g2") dg2).getBack 7 = some b7' ∧ b7' [] = b_d2_p0 [] := by
                refine ⟨b4', b7', ?_, hb4'_nil, hb7'_eq, hb7'_nil⟩
                change ρ₂.getBack 4 = some b4'
                rw [hρ₂_other 4 (by decide), hb4'_eq]
              exact hk dg1 dg2 _ hfinal_vars hfinal_other hfinal_47
            · decide
          · decide
        · decide
      · decide
    · decide
  · decide

private theorem svg_reorgAB_eq {R : Type} (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    (b_d1_m1 b_d1_p0 b_d2_m1 b_d2_p0 b_s1 b_s2 : LLBCSharp.BackClosure SpecE)
    (k : LLBCSharp.ContITree SpecE R)
    (ρ : LLBCSharp.SemEnv SpecE)
    (hb3 : ρ.getBack 3 = some b_d1_m1) (hb4 : ρ.getBack 4 = some b_d1_p0)
    (hb6 : ρ.getBack 6 = some b_d2_m1) (hb7 : ρ.getBack 7 = some b_d2_p0)
    (hb9 : ρ.getBack 9 = some b_s1) (hb10 : ρ.getBack 10 = some b_s2)
    (rhs : LLBC.DataVal → LLBC.DataVal → ITree (BaseE ⊕ₑ SpecE) R)
    (hk : ∀ (dg1 dg2 : LLBC.DataVal) (ρ' : LLBCSharp.SemEnv SpecE),
      ρ'.getVar (.prog "g1") = some dg1 →
      ρ'.getVar (.prog "g2") = some dg2 →
      (∀ x, x ≠ .prog "g1" → x ≠ .prog "g2" → x ≠ .sym 7 → x ≠ .anon 7 →
        x ≠ .sym 8 → x ≠ .anon 8 → x ≠ .sym 9 → x ≠ .anon 9 →
        x ≠ .sym 10 → x ≠ .anon 10 → ρ'.getVar x = ρ.getVar x) →
      (∀ a, a ≠ 3 → a ≠ 4 → a ≠ 6 → a ≠ 7 → ρ'.getBack a = ρ.getBack a) →
      (∃ b4' b7', ρ'.getBack 4 = some b4' ∧ b4' [] = b_d1_p0 [] ∧
        ρ'.getBack 7 = some b7' ∧ b7' [] = b_d2_p0 []) →
      k ρ' = rhs dg1 dg2) :
    lowerReorgGenCont swapViaGuardsGenDecl.tyParams (fun _ => τ) svg_reorgAB k ρ =
      ITree.bind (b_s1 []) fun out_s1 =>
        ITree.bind (b_s2 []) fun out_s2 =>
          ITree.bind (b_d1_m1 [out_s1[0]?.getD (LLBCSharp.defaultDataVal (toSymbolicTy τ))]) fun allOuts1 =>
            ITree.bind (b_d2_m1 [out_s2[0]?.getD (LLBCSharp.defaultDataVal (toSymbolicTy τ))]) fun allOuts2 =>
              rhs
                (allOuts1[0]?.getD (LLBCSharp.defaultDataVal (substGTySym (fun _ => τ)
                  (.adt (gMutexGuardSpec 0 (.tvar 0))))))
                (allOuts2[0]?.getD (LLBCSharp.defaultDataVal (substGTySym (fun _ => τ)
                  (.adt (gMutexGuardSpec 0 (.tvar 0)))))) := by
  let dflt := LLBCSharp.defaultDataVal (toSymbolicTy τ)
  rw [lowerReorgGenCont_splitReorgTrans svg_reorgAB]
  refine (svg_reorgA_eq τ b_d1_m1 b_d2_m1 b_s1 b_s2 _ ρ hb3 hb6 hb9 hb10).trans ?_
  apply congrArg (ITree.bind (b_s1 []))
  funext out_s1
  apply congrArg (ITree.bind (b_s2 []))
  funext out_s2
  refine svg_reorgB_eq τ ht_hb
    (fun remVals => b_d1_m1 (out_s1[0]?.getD dflt :: remVals)) b_d1_p0
    (fun remVals => b_d2_m1 (out_s2[0]?.getD dflt :: remVals)) b_d2_p0
    k _ ?_ ?_ ?_ ?_ rhs ?_
  · simp only [LLBCSharp.SemEnv.getBack_setBack, show (3 = 6) = False from by decide, ↓reduceIte]; rfl
  · simp only [LLBCSharp.SemEnv.getBack_setBack, show (4 = 6) = False from by decide,
      show (4 = 3) = False from by decide, ↓reduceIte, LLBCSharp.SemEnv.getBack_setVar, hb4]
  · simp only [LLBCSharp.SemEnv.getBack_setBack, ↓reduceIte]; rfl
  · simp only [LLBCSharp.SemEnv.getBack_setBack, show (7 = 6) = False from by decide,
      show (7 = 3) = False from by decide, ↓reduceIte, LLBCSharp.SemEnv.getBack_setVar, hb7]
  · intro dg1 dg2 ρ' hρ'_vars hρ'_other hρ'_47
    apply hk dg1 dg2 ρ'
    · rw [semEnv_getVar_eq_of_vars_eq hρ'_vars]
      simp [LLBCSharp.SemEnv.getVar, LLBCSharp.SemEnv.setVar, DataEnv.lookup?_set]
    · rw [semEnv_getVar_eq_of_vars_eq hρ'_vars]
      simp [LLBCSharp.SemEnv.getVar, LLBCSharp.SemEnv.setVar, DataEnv.lookup?_set]
    · intro x hx1 hx2 h7 ha7 h8 ha8 h9 ha9 h10 ha10
      rw [semEnv_getVar_eq_of_vars_eq hρ'_vars]
      simp [LLBCSharp.SemEnv.getVar, LLBCSharp.SemEnv.setVar, LLBCSharp.SemEnv.setBack,
        DataEnv.lookup?_set, hx1, hx2, h7, ha7, h8, ha8, h9, ha9, h10, ha10]
    · intro a ha3 ha4 ha6 ha7
      rw [hρ'_other a ha4 ha7]
      simp [LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar,
        show (a = 6) = False from propext ⟨ha6, False.elim⟩,
        show (a = 3) = False from propext ⟨ha3, False.elim⟩]
    · exact hρ'_47

private def emptyNoWaitCheck (Ω : GState) (A : GRegionAbs) (aid : LLBCSharp.AbsId) : Bool :=
  !A.regions.isEmpty && decide (A.absId = aid) && A.vals.isEmpty && A.projs.all gProjIsGuardBorrow0 &&
  Ω.abs.all (fun C => !C.waitsOn.contains aid)

private theorem substGState_updateAbsProjs_edgeChildTysOf_nil (θ : TySubst) (Ω : GState)
    (aid ancId : LLBCSharp.AbsId) (pid cid : LLBCSharp.AbsId) :
    (((substGState swapViaGuardsGenDecl.tyParams θ Ω).removeAbs aid).updateAbsProjs ancId []).edgeChildTysOf
      pid cid = [] := by
  dsimp only [LLBCSharp.State.edgeChildTysOf, LLBCSharp.State.findAbs?,
    LLBCSharp.State.updateAbsProjs, LLBCSharp.State.removeAbs, substGState, substGStateWith]
  cases hfind : (List.map (fun A => if A.absId == ancId then { A with projs := [] } else A)
      ((Ω.abs.filterMap (substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ
        ((Ω.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId))).filter
        (fun A => A.absId != aid))).find? (fun A => A.absId == pid) with
  | none => rfl
  | some C =>
    have hmem := List.mem_of_find?_eq_some hfind
    rw [List.mem_map] at hmem
    obtain ⟨C1, hC1, hC1_eq⟩ := hmem
    rw [List.mem_filter] at hC1
    rw [List.mem_filterMap] at hC1
    obtain ⟨⟨Cg, _, hCg⟩, _⟩ := hC1
    unfold substGRegionAbsWith? at hCg
    split at hCg
    · cases hCg
    · injection hCg with hEq
      have hedge : ∃ ids : List LLBCSharp.AbsId,
          C.edgeOutTys = ids.map (·, ([] : List LLBCSharp.DataTy)) := by
        by_cases hif : (C1.absId == ancId) = true
        · have : C = { C1 with projs := [] } := by simpa [hif] using hC1_eq.symm
          rw [this, ← hEq]; exact ⟨_, rfl⟩
        · have : C = C1 := by simpa [hif] using hC1_eq.symm
          rw [this, ← hEq]; exact ⟨_, rfl⟩
      obtain ⟨ids, hids⟩ := hedge
      dsimp only [LLBCSharp.RegionAbs.edgeOutTysFor]
      rw [hids]
      exact edgeOutTysFor_eq_nil_of_map ids cid

private theorem empty_noWait_endAbs_step_eq {E : Effect} {R : Type}
    (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    (Ω : GState) (A : GRegionAbs) (aid ancId : LLBCSharp.AbsId)
    (hok : emptyNoWaitCheck Ω A aid = true)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (backA : LLBCSharp.BackClosure E) (hbA : ρ.getBack aid = some backA) :
    let keptIds := (Ω.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams (fun _ => τ))).map GRegionAbs.absId
    let Ω_rem := (substGState swapViaGuardsGenDecl.tyParams (fun _ => τ) Ω).removeAbs A.absId
    let Ω_p_c := Ω_rem.updateAbsProjs ancId []
    LLBCSharp.applyReorgEndAbsNestedITree (substGAbsOf (fun _ => τ) keptIds A)
      Ω_rem.abs Ω_p_c [] [] [] k ρ =
      ITree.bind (backA []) fun _ => k ρ := by
  intro keptIds Ω_rem Ω_p_c
  simp only [emptyNoWaitCheck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨hreg_e, haid⟩, hvals⟩, hprojs⟩, hno⟩
  have hreg : A.regions ≠ [] := fun h => by rw [h] at hreg_e; cases hreg_e
  have hlen : (substGAbsOf (fun _ => τ) keptIds A).allOutSlotData = [] :=
    allOutSlotData_substGAbsOf_guard_nil τ ht_hb keptIds A (List.isEmpty_iff.mpr hvals) hprojs
  have hno_rem : ∀ C ∈ Ω_rem.abs, aid ∉ C.waitsOn := by
    dsimp only [Ω_rem]
    rw [haid]
    apply state_abs_subst_noWaiter
    intro C hC _ hmem
    have h := List.all_eq_true.mp hno C hC
    simp [hmem] at h
  have hno_p : ∀ C ∈ Ω_p_c.abs, aid ∉ C.waitsOn := by
    intro C hC
    dsimp only [Ω_p_c, LLBCSharp.State.updateAbsProjs] at hC
    rw [List.mem_map] at hC
    obtain ⟨C1, hC1, rfl⟩ := hC
    by_cases hif : (C1.absId == ancId) = true
    · simpa [hif] using hno_rem C1 hC1
    · simpa [hif] using hno_rem C1 hC1
  dsimp only [LLBCSharp.applyReorgEndAbsNestedITree]
  have hAbsId : (substGAbsOf (fun _ => τ) keptIds A).absId = aid := haid
  rw [hAbsId, hbA]
  dsimp only
  apply congrArg (ITree.bind (backA []))
  funext allOuts
  rw [hlen]
  dsimp only [List.length_nil, List.take_zero, List.drop_zero, LLBCSharp.bindEndAbsPairs,
    LLBCSharp.applyPendingLoanWrapsITree, LLBCSharp.applyProjLinksNestedITree]
  rw [applyChildOutsITree_eq_self _ _ _ _ _ hno_p]

private def emptyPipeCheck (Ω : GState) (A : GRegionAbs) (aid cid : LLBCSharp.AbsId) : Bool :=
  !A.regions.isEmpty && decide (A.absId = aid) && decide (aid ≠ cid) &&
  decide (Ω.lookupAbs? aid = some A) && A.vals.isEmpty && A.projs.all gProjIsGuardBorrow0 &&
  (Ω.abs.map GRegionAbs.absId).Nodup &&
  (match Ω.lookupAbs? cid with
   | some B =>
     !B.regions.isEmpty && B.vals.isEmpty && decide (B.waitsOn = [aid]) && B.projs.all gProjIsGuardBorrow0
   | none => false) &&
  Ω.abs.all (fun C => C.absId == aid || C.absId == cid || !C.waitsOn.contains aid)

private theorem regionAbs_allInSlotData_nil_of_guardBorrow0 (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) (B : GRegionAbs)
    (edgeChildTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBCSharp.DataTy)
    (hv : B.vals = []) (hp : B.projs.all gProjIsGuardBorrow0 = true)
    (he : ∀ aid_p, edgeChildTys aid_p B.absId = [])
    (w' : List LLBCSharp.AbsId) :
    ({ substGAbsOf θ keptIds B with waitsOn := w' }.allInSlotData edgeChildTys) = [] := by
  have hbm : ({ substGAbsOf θ keptIds B with waitsOn := w' }.inSlotData) = [] := by
    have h1 : ({ substGAbsOf θ keptIds B with waitsOn := w' }.loansMutData) = [] := by
      simp [LLBCSharp.RegionAbs.loansMutData, substGAbsOf, hv]
    have h2 : ({ substGAbsOf θ keptIds B with waitsOn := w' }.projLoansData) = [] := by
      suffices ∀ ps : List GAbsProj, ps.all gProjIsGuardBorrow0 = true →
          (ps.filterMap (substGAbsProj? swapViaGuardsGenDecl.tyParams θ)).filterMap
            LLBCSharp.AbsProj.projLoansSlotData? = [] by
        simpa [LLBCSharp.RegionAbs.projLoansData, substGAbsOf] using this B.projs hp
      intro ps hps
      induction ps with
      | nil => rfl
      | cons p tl ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hps
        cases p with
        | projBorrows σ τp R =>
          dsimp only [List.filterMap_cons]
          by_cases he_r : (R.flatMap (mapRegion swapViaGuardsGenDecl.tyParams θ)).isEmpty = true
          · simp only [substGAbsProj?, he_r, ↓reduceIte]
            exact ih hps.2
          · simp only [substGAbsProj?, he_r, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
              LLBCSharp.AbsProj.projLoansSlotData?]
            exact ih hps.2
        | _ => simp [gProjIsGuardBorrow0] at hps
    simp [LLBCSharp.RegionAbs.inSlotData, h1, h2]
  have hpend : ({ substGAbsOf θ keptIds B with waitsOn := w' }.pendingProjLoansData) = [] := by
    suffices ∀ ps : List GAbsProj, ps.all gProjIsGuardBorrow0 = true →
        (ps.filterMap (substGAbsProj? swapViaGuardsGenDecl.tyParams θ)).filterMap
          LLBCSharp.AbsProj.pendingProjLoansSlotData? = [] by
      simpa [LLBCSharp.RegionAbs.pendingProjLoansData, substGAbsOf] using this B.projs hp
    intro ps hps
    induction ps with
    | nil => rfl
    | cons p tl ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hps
      cases p with
      | projBorrows σ τp R =>
        dsimp only [List.filterMap_cons]
        by_cases he_r : (R.flatMap (mapRegion swapViaGuardsGenDecl.tyParams θ)).isEmpty = true
        · simp only [substGAbsProj?, he_r, ↓reduceIte]
          exact ih hps.2
        · simp only [substGAbsProj?, he_r, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
            LLBCSharp.AbsProj.pendingProjLoansSlotData?]
          exact ih hps.2
      | _ => simp [gProjIsGuardBorrow0] at hps
  have hchild : ({ substGAbsOf θ keptIds B with waitsOn := w' }.childOutSlotData edgeChildTys) = [] := by
    simpa [LLBCSharp.RegionAbs.childOutSlotData, substGAbsOf] using (fun x _ => he x)
  simp [LLBCSharp.RegionAbs.allInSlotData, hbm, hpend, hchild]

private theorem substGState_rem_edgeChildTysOf_nil (θ : TySubst) (Ω : GState)
    (aid pid cid : LLBCSharp.AbsId) :
    ((substGState swapViaGuardsGenDecl.tyParams θ Ω).removeAbs aid).edgeChildTysOf pid cid = [] := by
  dsimp only [LLBCSharp.State.edgeChildTysOf, LLBCSharp.State.findAbs?,
    LLBCSharp.State.removeAbs, substGState, substGStateWith]
  cases hfind : ((Ω.abs.filterMap (substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ
      ((Ω.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId))).filter
      (fun A => A.absId != aid)).find? (fun A => A.absId == pid) with
  | none => rfl
  | some C =>
    have hmem := List.mem_of_find?_eq_some hfind
    rw [List.mem_filter, List.mem_filterMap] at hmem
    obtain ⟨⟨Cg, _, hCg⟩, _⟩ := hmem
    unfold substGRegionAbsWith? at hCg
    split at hCg
    · cases hCg
    · injection hCg with hEq
      have hedge : ∃ ids : List LLBCSharp.AbsId,
          C.edgeOutTys = ids.map (·, ([] : List LLBCSharp.DataTy)) := by
        rw [← hEq]; exact ⟨_, rfl⟩
      obtain ⟨ids, hids⟩ := hedge
      dsimp only [LLBCSharp.RegionAbs.edgeOutTysFor]
      rw [hids]
      exact edgeOutTysFor_eq_nil_of_map ids cid

private theorem empty_pipe_endAbs_step_eq {E : Effect} {R : Type}
    (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    (Ω : GState) (A : GRegionAbs) (aid cid : LLBCSharp.AbsId)
    (hok : emptyPipeCheck Ω A aid cid = true)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (backA backC : LLBCSharp.BackClosure E)
    (hbA : ρ.getBack aid = some backA) (hbC : ρ.getBack cid = some backC)
    (rhs : ITree (BaseE ⊕ₑ E) R)
    (hk : ∀ (ρ' : LLBCSharp.SemEnv E),
      ρ'.vars = ρ.vars →
      (∀ a, a ≠ cid → ρ'.getBack a = ρ.getBack a) →
      (∃ backC', ρ'.getBack cid = some backC' ∧ backC' [] = backC []) →
      k ρ' = rhs) :
    let keptIds := (Ω.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams (fun _ => τ))).map GRegionAbs.absId
    let Ω_rem := (substGState swapViaGuardsGenDecl.tyParams (fun _ => τ) Ω).removeAbs aid
    LLBCSharp.applyReorgEndAbsNestedITree (substGAbsOf (fun _ => τ) keptIds A)
      Ω_rem.abs Ω_rem [] [] [] k ρ =
      ITree.bind (backA []) fun _ => rhs := by
  intro keptIds Ω_rem
  simp only [emptyPipeCheck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hA_reg_e, hA_id⟩, hne_ac⟩, hlookA⟩, hA_vals⟩, hA_projs⟩, hnd_g⟩, hlookB⟩, hall⟩
  have hA_reg : A.regions ≠ [] := fun h => by rw [h] at hA_reg_e; cases hA_reg_e
  cases hB_eq : Ω.lookupAbs? cid with
  | none => simp [hB_eq] at hlookB
  | some B =>
    simp only [hB_eq, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, decide_eq_true_eq] at hlookB
    rcases hlookB with ⟨⟨⟨hB_reg_e, hB_vals⟩, hB_waits⟩, hB_projs⟩
    have hB_reg : B.regions ≠ [] := fun h => by rw [h] at hB_reg_e; cases hB_reg_e
    have hlen : (substGAbsOf (fun _ => τ) keptIds A).allOutSlotData = [] :=
      allOutSlotData_substGAbsOf_guard_nil τ ht_hb keptIds A (List.isEmpty_iff.mpr hA_vals) hA_projs
    have hnd_rem : (Ω_rem.abs.map LLBCSharp.RegionAbs.absId).Nodup :=
      list_nodup_filter_map_absId _ _ (substGState_abs_nodup (fun _ => τ) Ω hnd_g)
    have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hlookA
    have hA_ner : A.isErased swapViaGuardsGenDecl.tyParams (fun _ => τ) = false :=
      not_isErased_of_regions_ne_nil_svg (fun _ => τ) A hA_reg
    have haid_kept : keptIds.contains aid = true := by
      rw [List.contains_iff_exists_mem_beq]
      refine ⟨A.absId, List.mem_map.mpr ⟨A, List.mem_filter.mpr ⟨hA_mem, by simp [hA_ner]⟩, rfl⟩,
        by simp [hA_id]⟩
    have hB_mem : B ∈ Ω.abs := List.mem_of_find?_eq_some hB_eq
    have hB_id : B.absId = cid := by
      have := List.find?_some hB_eq
      simpa using this
    have hsubB : substGRegionAbs? swapViaGuardsGenDecl.tyParams (fun _ => τ) keptIds B =
        some (substGAbsOf (fun _ => τ) keptIds B) :=
      substGRegionAbs?_not_erased_svg (fun _ => τ) keptIds B hB_reg
    have hBc_mem_top : substGAbsOf (fun _ => τ) keptIds B ∈
        (substGState swapViaGuardsGenDecl.tyParams (fun _ => τ) Ω).abs := by
      dsimp only [substGState, substGStateWith]
      rw [List.mem_filterMap]
      refine ⟨B, hB_mem, ?_⟩
      simpa [substGRegionAbs?] using hsubB
    have hBc_mem_rem : substGAbsOf (fun _ => τ) keptIds B ∈ Ω_rem.abs := by
      refine List.mem_filter.mpr ⟨hBc_mem_top, ?_⟩
      have hBc_id : (substGAbsOf (fun _ => τ) keptIds B).absId = cid := hB_id
      simp [hBc_id, bne_iff_ne, Ne.symm hne_ac]
    have hBc_wait : aid ∈ (substGAbsOf (fun _ => τ) keptIds B).waitsOn := by
      change aid ∈ (B.waitsOn.filter (keptIds.contains ·))
      rw [hB_waits]
      exact List.mem_filter.mpr ⟨List.mem_cons_self, haid_kept⟩
    have hno_wait : ∀ a, a ≠ cid → ∀ C ∈ Ω_rem.abs, C.absId = a → aid ∉ C.waitsOn := by
      intro a hne C hC ha hmem_w
      dsimp only [Ω_rem, LLBCSharp.State.removeAbs, substGState, substGStateWith] at hC
      rw [List.mem_filter, List.mem_filterMap] at hC
      obtain ⟨⟨Cg, hCg_mem, hCg_sub⟩, hC_ne⟩ := hC
      have hCg_id : Cg.absId = a := by
        unfold substGRegionAbsWith? at hCg_sub
        split at hCg_sub
        · cases hCg_sub
        · injection hCg_sub with hEq
          rw [← hEq] at ha
          exact ha
      have hCg_ne_aid : Cg.absId ≠ aid := by
        have : C.absId != aid := hC_ne
        rw [ha, ← hCg_id] at this
        simpa [bne_iff_ne] using this
      have hCg_ne_cid : Cg.absId ≠ cid := by rw [hCg_id]; exact hne
      have hall_Cg := List.all_eq_true.mp hall Cg hCg_mem
      simp only [Bool.or_eq_true, beq_iff_eq, hCg_ne_aid, hCg_ne_cid, false_or, Bool.not_eq_true'] at hall_Cg
      have hC_waits : C.waitsOn = Cg.waitsOn.filter (keptIds.contains ·) := by
        unfold substGRegionAbsWith? at hCg_sub
        split at hCg_sub
        · cases hCg_sub
        · injection hCg_sub with hEq
          rw [← hEq]
      rw [hC_waits, List.mem_filter] at hmem_w
      have hcontains : Cg.waitsOn.contains aid = true := List.elem_eq_true_of_mem hmem_w.1
      rw [hcontains] at hall_Cg
      cases hall_Cg
    dsimp only [LLBCSharp.applyReorgEndAbsNestedITree]
    have hAbsId : (substGAbsOf (fun _ => τ) keptIds A).absId = aid := hA_id
    rw [hAbsId, hbA]
    dsimp only
    apply congrArg (ITree.bind (backA []))
    funext allOuts
    rw [hlen]
    dsimp only [List.length_nil, List.take_zero, List.drop_zero, LLBCSharp.bindEndAbsPairs,
      LLBCSharp.applyPendingLoanWrapsITree, LLBCSharp.applyProjLinksNestedITree]
    have hedge_nil : ∀ pid c,
        (if pid == aid then (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
         else Ω_rem.edgeChildTysOf pid c) = [] := by
      intro pid c
      split
      · have hE : ∃ ids : List LLBCSharp.AbsId,
            (substGAbsOf (fun _ => τ) keptIds A).edgeOutTys = ids.map (·, ([] : List LLBCSharp.DataTy)) :=
          ⟨_, rfl⟩
        obtain ⟨ids, hids⟩ := hE
        dsimp only [LLBCSharp.RegionAbs.edgeOutTysFor]
        rw [hids]
        exact edgeOutTysFor_eq_nil_of_map ids c
      · exact substGState_rem_edgeChildTysOf_nil (fun _ => τ) Ω aid pid c
    have hc1 := applyChildOutsITree_pipe_eq aid
      (fun cid' => ((LLBCSharp.sliceEdgeVals (substGAbsOf (fun _ => τ) keptIds A).edgeOutTys
        allOuts).find? (fun p => p.1 == cid')).elim [] Prod.snd)
      (fun pid c => if pid == aid then (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
        else Ω_rem.edgeChildTysOf pid c)
      Ω_rem.abs ρ hnd_rem
    have hBc_id : (substGAbsOf (fun _ => τ) keptIds B).absId = cid := hB_id
    have hslice_nil : ((LLBCSharp.sliceEdgeVals (substGAbsOf (fun _ => τ) keptIds A).edgeOutTys
        allOuts).find? (fun p => p.1 == (substGAbsOf (fun _ => τ) keptIds B).absId)).elim [] Prod.snd = [] := by
      have hE : ∃ ids : List LLBCSharp.AbsId,
          (substGAbsOf (fun _ => τ) keptIds A).edgeOutTys = ids.map (·, ([] : List LLBCSharp.DataTy)) :=
        ⟨_, rfl⟩
      obtain ⟨ids, hids⟩ := hE
      rw [hids]
      exact sliceEdgeVals_map_nil ids allOuts _
    have hBc_all : (substGAbsOf (fun _ => τ) keptIds B).allInSlotData
        (fun pid c => if pid == aid then (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
          else Ω_rem.edgeChildTysOf pid c) = [] := by
      simpa [beq_iff_eq] using regionAbs_allInSlotData_nil_of_guardBorrow0 (fun _ => τ) keptIds B _
        hB_vals hB_projs (fun pid => by rw [hB_id]; simpa [beq_iff_eq] using hedge_nil pid cid)
        (substGAbsOf (fun _ => τ) keptIds B).waitsOn
    have hBc_rem_all : ((substGAbsOf (fun _ => τ) keptIds B).removeWaitsOn aid).allInSlotData
        (fun pid c => if pid == aid then (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
          else Ω_rem.edgeChildTysOf pid c) = [] := by
      simpa [LLBCSharp.RegionAbs.removeWaitsOn, beq_iff_eq] using
        regionAbs_allInSlotData_nil_of_guardBorrow0 (fun _ => τ) keptIds B _ hB_vals hB_projs
          (fun pid => by rw [hB_id]; simpa [beq_iff_eq] using hedge_nil pid cid)
          ((substGAbsOf (fun _ => τ) keptIds B).waitsOn.filter (fun x => x != aid))
    have hρ_cid : ∃ backC',
        (LLBCSharp.applyChildOutsITree aid
          (fun cid' => ((LLBCSharp.sliceEdgeVals (substGAbsOf (fun _ => τ) keptIds A).edgeOutTys
            allOuts).find? (fun p => p.1 == cid')).elim [] Prod.snd)
          (fun pid c => if pid == aid then (substGAbsOf (fun _ => τ) keptIds A).edgeOutTysFor c
            else Ω_rem.edgeChildTysOf pid c)
          Ω_rem.abs ρ).getBack cid = some backC' ∧ backC' [] = backC [] := by
      have := hc1.2.2 (substGAbsOf (fun _ => τ) keptIds B) backC hBc_mem_rem hBc_wait hslice_nil hBc_all hBc_rem_all
      rw [hBc_id] at this
      exact this hbC
    exact hk _ hc1.1 (fun a ha => hc1.2.1 a (hno_wait a ha)) hρ_cid

private theorem svg_reorgC_eq {R : Type} (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    (b4' b_d1_p0 b_d1_m0 b7' b_d2_p0 b_d2_m0 : LLBCSharp.BackClosure SpecE)
    (k : LLBCSharp.ContITree SpecE R)
    (ρ : LLBCSharp.SemEnv SpecE)
    (hb11 : ρ.getBack 11 = some (fun _ => .ret []))
    (hb4 : ρ.getBack 4 = some b4') (hb4_nil : b4' [] = b_d1_p0 [])
    (hb5 : ρ.getBack 5 = some b_d1_m0)
    (hb12 : ρ.getBack 12 = some (fun _ => .ret []))
    (hb7 : ρ.getBack 7 = some b7') (hb7_nil : b7' [] = b_d2_p0 [])
    (hb8 : ρ.getBack 8 = some b_d2_m0)
    (rhs : ITree (BaseE ⊕ₑ SpecE) R)
    (hk : ∀ (ρ' : LLBCSharp.SemEnv SpecE),
      ρ'.vars = ρ.vars →
      (∀ a, a ≠ 5 → a ≠ 8 → ρ'.getBack a = ρ.getBack a) →
      k ρ' = rhs) :
    lowerReorgGenCont swapViaGuardsGenDecl.tyParams (fun _ => τ) svg_reorgC k ρ =
      ITree.bind (b_d1_p0 []) fun _ =>
        ITree.bind (b_d1_m0 []) fun _ =>
          ITree.bind (b_d2_p0 []) fun _ =>
            ITree.bind (b_d2_m0 []) fun _ =>
              rhs := by
  dsimp only [svg_reorgC]
  iterate 5 erw [lowerReorgGenCont_trans]
  dsimp only [lowerReorgGenCont, lowerReleaseValsAux, lowerReleaseProjsAux,
    Generic.bindShrReleasesITree?, Option.getD, id_eq]
  have hreg0 : ([0] : List LLBC.RegionVar).flatMap
      (mapRegion swapViaGuardsGenDecl.tyParams (fun _ => τ)) = [0] := by
    simp [mapRegion, swapViaGuardsGenDecl]
  have hgb : LLBCSharp.giveBackDataTy? [0]
      (substGTySym (fun _ => τ) (.adt (gMutexGuardSpec 0 (.tvar 0)))) = none := by
    have hτ_eq : substGTySym (fun _ => τ) (.adt (gMutexGuardSpec 0 (.tvar 0))) =
        toSymbolicTy (.adt (mutexGuardSpec 0 τ)) := by
      simp [substGTySym, substGTy, substGAdtSpec_gMutexGuardSpec]
    rw [hτ_eq]
    have h := giveBackDataTy?_mutexGuard_none [0] τ ht_hb
    simpa [toSymbolicTy] using h
  -- h1 (absId = 11)
  rw [not_isErased_of_regions_ne_nil_svg (θ := fun _ => τ)]
  · rw [substGRegionAbs?_not_erased_svg (θ := fun _ => τ)]
    · simp only [hreg0, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.filterMap_nil, List.append_nil]
      erw [hgb]
      dsimp only [Option.getD]
      rw [empty_noWait_endAbs_step_eq τ ht_hb _ _ 11 4 _ _ ρ _ hb11]
      · rw [ITree.bind_ret]
        -- h2 (absId = 4 -> cid = 5)
        rw [not_isErased_of_regions_ne_nil_svg (θ := fun _ => τ)]
        · rw [substGRegionAbs?_not_erased_svg (θ := fun _ => τ)]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine (empty_pipe_endAbs_step_eq τ ht_hb _ _ 4 5 ?_ _ ρ b4' b_d1_m0 hb4 hb5
              (ITree.bind (b_d1_m0 []) fun _ =>
                ITree.bind (b_d2_p0 []) fun _ =>
                  ITree.bind (b_d2_m0 []) fun _ => rhs) ?_).trans ?_
            · decide
            · intro ρ₁ hρ₁_vars hρ₁_other ⟨b5', hb5'_eq, hb5'_nil⟩
              have hρ₁_12 : ρ₁.getBack 12 = some (fun _ => .ret []) := by rw [hρ₁_other 12 (by decide), hb12]
              have hρ₁_7 : ρ₁.getBack 7 = some b7' := by rw [hρ₁_other 7 (by decide), hb7]
              have hρ₁_8 : ρ₁.getBack 8 = some b_d2_m0 := by rw [hρ₁_other 8 (by decide), hb8]
              -- h3 (absId = 5)
              rw [not_isErased_of_regions_ne_nil_svg (θ := fun _ => τ)]
              · rw [substGRegionAbs?_not_erased_svg (θ := fun _ => τ)]
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [empty_noWait_endAbs_step_eq τ ht_hb _ _ 5 1 _ _ ρ₁ b5' hb5'_eq]
                  · rw [hb5'_nil]
                    apply congrArg (ITree.bind (b_d1_m0 []))
                    funext _
                    -- h4 (absId = 12)
                    rw [not_isErased_of_regions_ne_nil_svg (θ := fun _ => τ)]
                    · rw [substGRegionAbs?_not_erased_svg (θ := fun _ => τ)]
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [empty_noWait_endAbs_step_eq τ ht_hb _ _ 12 7 _ _ ρ₁ _ hρ₁_12]
                        · rw [ITree.bind_ret]
                          -- h5 (absId = 7 -> cid = 8)
                          rw [not_isErased_of_regions_ne_nil_svg (θ := fun _ => τ)]
                          · rw [substGRegionAbs?_not_erased_svg (θ := fun _ => τ)]
                            · simp only [Bool.false_eq_true, ↓reduceIte]
                              refine (empty_pipe_endAbs_step_eq τ ht_hb _ _ 7 8 ?_ _ ρ₁ b7' b_d2_m0 hρ₁_7 hρ₁_8
                                (ITree.bind (b_d2_m0 []) fun _ => rhs) ?_).trans ?_
                              · decide
                              · intro ρ₂ hρ₂_vars hρ₂_other ⟨b8', hb8'_eq, hb8'_nil⟩
                                -- h6 (absId = 8)
                                rw [not_isErased_of_regions_ne_nil_svg (θ := fun _ => τ)]
                                · rw [substGRegionAbs?_not_erased_svg (θ := fun _ => τ)]
                                  · simp only [Bool.false_eq_true, ↓reduceIte]
                                    rw [empty_noWait_endAbs_step_eq τ ht_hb _ _ 8 2 _ _ ρ₂ b8' hb8'_eq]
                                    · rw [hb8'_nil]
                                      apply congrArg (ITree.bind (b_d2_m0 []))
                                      funext _
                                      exact hk ρ₂ (by rw [hρ₂_vars, hρ₁_vars]) (fun a h5 h8 => by
                                        rw [hρ₂_other a h8, hρ₁_other a h5])
                                    · decide
                                  · decide
                                · decide
                              · rw [hb7_nil]
                            · decide
                          · decide
                        · decide
                      · decide
                    · decide
                  · decide
                · decide
              · decide
            · rw [hb4_nil]
          · decide
        · decide
      · decide
    · decide
  · decide

private theorem holeOrFallbackReaderITree_subst_inVar_sym {E : Effect}
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {x : String}
    {σ : LLBCSharp.SymId} {τ_s : GTy} {v : LLBCSharp.Val}
    (hlook : Ω.lookupHole? (GHole.inVar (.var x) .hole) = some (.sym σ τ_s)) :
    holeOrFallbackReaderITree (E := E) (substGStateWith false (fun _ => 0) tps θ Ω)
      (substGHole (GHole.inVar (.var x) .hole)) v =
      fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub := by
  simp only [GState.lookupHole?, Option.bind_eq_some_iff, GHole.lookupVal?] at hlook
  obtain ⟨v₀, hid, hv₀⟩ := hlook
  injection hv₀ with hv₀; subst hv₀
  change holeOrFallbackReaderITree (E := E) (substGState tps θ Ω)
      (substGHole (GHole.inVar (.var x) .hole)) v = _
  simp [holeOrFallbackReaderITree, LLBCSharp.holeToITreeState, substGHole, substGValHole,
    LLBCSharp.State.lookup, substGState_lookupIdent?, hid, substGVal, substGValWith,
    LLBCSharp.Val.stripLoans]; rfl

private theorem synthStateRelGenITree_mergeAbs_step {E : Effect} {R : Type} (θ : TySubst)
    {Ω : GState} {A₀ A₁ A : GRegionAbs}
    {hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj
      hdisjProjBorrows huniqProjCancel hwaits₀ hwaits₁ hnoWaiter hnoCancelBorrow hnoCancelLoan
      hnoPending₀ hnoPending₁ hchild₀ hchild₁ hnoImpStatic}
    (id0 id1 id_out : LLBCSharp.AbsId)
    (hok : (decide (A₀.absId = id0) && decide (A₁.absId = id1) && decide (A.absId = id_out) &&
      !A₀.regions.isEmpty && !A₁.regions.isEmpty && !A.regions.isEmpty) = true)
    (k_r : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    {b0 b1 : LLBCSharp.BackClosure E} (hb0 : ρ.getBack id0 = some b0) (hb1 : ρ.getBack id1 = some b1)
    (rhs : ITree (BaseE ⊕ₑ E) R)
    (hk : ∀ (ρ' : LLBCSharp.SemEnv E),
      ρ'.vars = ρ.vars →
      (∀ a, a ≠ id_out → ρ'.getBack a = ρ.getBack a) →
      (∃ b_out, ρ'.getBack id_out = some b_out) →
      k_r ρ' = rhs) :
    synthStateRelGenITree false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ
      (@StateRelGen.mergeAbs swapViaGuardsGenDecl.tyParams Ω A₀ A₁ A
        hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj
        hdisjProjBorrows huniqProjCancel hwaits₀ hwaits₁ hnoWaiter hnoCancelBorrow hnoCancelLoan
        hnoPending₀ hnoPending₁ hchild₀ hchild₁ hnoImpStatic)
      k_r ρ = rhs := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hid0, hid1⟩, hid_out⟩, h0_e⟩, h1_e⟩, h_e⟩
  have h0_reg : A₀.regions ≠ [] := fun h => by rw [h] at h0_e; cases h0_e
  have h1_reg : A₁.regions ≠ [] := fun h => by rw [h] at h1_e; cases h1_e
  have h_reg : A.regions ≠ [] := fun h => by rw [h] at h_e; cases h_e
  have h0_ner := not_isErased_of_regions_ne_nil_svg θ A₀ h0_reg
  have h1_ner := not_isErased_of_regions_ne_nil_svg θ A₁ h1_reg
  dsimp only [synthStateRelGenITree]
  rw [h0_ner, h1_ner]
  simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  have hfind0 := substGStateWith_findAbs?_of_not_erased false (fun _ => 0)
    swapViaGuardsGenDecl.tyParams θ hA₀ h0_ner
  have hfind1 := substGStateWith_findAbs?_of_not_erased false (fun _ => 0)
    swapViaGuardsGenDecl.tyParams θ hA₁ h1_ner
  let keptOuter := (Ω.abs.filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId
  let keptInner := (((Ω.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
    (fun B => !B.isErased swapViaGuardsGenDecl.tyParams θ)).map GRegionAbs.absId ++ [A.absId]
  have hsub0 : substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ keptOuter A₀ =
      some (substGAbsOf θ keptOuter A₀) := by
    simpa [substGRegionAbs?] using substGRegionAbs?_not_erased_svg θ keptOuter A₀ h0_reg
  have hsub1 : substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ keptOuter A₁ =
      some (substGAbsOf θ keptOuter A₁) := by
    simpa [substGRegionAbs?] using substGRegionAbs?_not_erased_svg θ keptOuter A₁ h1_reg
  have hsubA : substGRegionAbsWith? false (fun _ => 0) swapViaGuardsGenDecl.tyParams θ keptInner A =
      some (substGAbsOf θ keptInner A) := by
    simpa [substGRegionAbs?] using substGRegionAbs?_not_erased_svg θ keptInner A h_reg
  rw [hfind0, hfind1, hsub0, hsub1, hsubA]
  dsimp only [LLBCSharp.synthesizeMergeAbsITree]
  have h0_id : (substGAbsOf θ keptOuter A₀).absId = id0 := hid0
  have h1_id : (substGAbsOf θ keptOuter A₁).absId = id1 := hid1
  have hA_id : (substGAbsOf θ keptInner A).absId = id_out := hid_out
  rw [h1_id, h0_id, hA_id, hb1, hb0]
  dsimp only
  have hb_self : ∀ f : LLBCSharp.BackClosure E, (ρ.setBack id_out f).getBack id_out = some f :=
    fun f => by simp
  exact hk _ rfl (fun a ha => by simp [LLBCSharp.SemEnv.getBack_setBack, ha]) ⟨_, hb_self _⟩

private theorem svg_rel_exit_eq (τ : LLBC.Ty) (ρ : LLBCSharp.SemEnv SpecE)
    (du3 du1 du2 : LLBC.DataVal)
    (hret : ρ.getVar (.prog "ret") = some (.lit .unit))
    (h6 : ρ.getVar (.sym 6) = some du3)
    (h11 : ρ.getVar (.sym 11) = some du1)
    (h12 : ρ.getVar (.sym 12) = some du2)
    (hb0 : ∃ b0, ρ.getBack 0 = some b0)
    (hb1 : ∃ b1, ρ.getBack 1 = some b1)
    (hb2 : ∃ b2, ρ.getBack 2 = some b2) :
    synthStateRelGenITree false (fun _ => 0) swapViaGuardsGenDecl.tyParams (fun _ => τ)
      svg_rel_exit_to_pre
      (fun ρ => ITree.bind (match ρ.getVar (.prog "ret") with | some dv => .ret dv | none => ITree.ub)
        (fun _ => ITree.ret (Sum.inl (LLBC.DataVal.lit .unit, ([] : List (LLBCSharp.BackClosure SpecE))) : LLBCSharp.FnOutcome SpecE))) ρ =
      ITree.ret (Sum.inl (LLBC.DataVal.lit .unit, ([] : List (LLBCSharp.BackClosure SpecE))) : LLBCSharp.FnOutcome SpecE) := by
  obtain ⟨b0, hb0_eq⟩ := hb0
  obtain ⟨b1, hb1_eq⟩ := hb1
  obtain ⟨b2, hb2_eq⟩ := hb2
  dsimp only [svg_rel_exit_to_pre]
  erw [synthStateRelGenITree_trans, synthStateRelGenITree_trans]
  -- svg_rel_vars1 (6 trans; clearUnnamedEmpty reduces definitionally)
  iterate 6 erw [synthStateRelGenITree_trans]
  -- svg_rel_vars2 (9 outer trans)
  iterate 9 erw [synthStateRelGenITree_trans]
  -- hcu3: moveValue u3 -> sym 6
  erw [synthStateRelGenITree_trans]
  dsimp only [synthStateRelGenITree, synthToAbsGenITree]
  rw [holeOrFallbackReaderITree_subst_inVar_sym (σ := 6) (τ_s := .unit) _ _ (by decide)]
  dsimp only
  rw [h6, ITree.bind_ret]
  -- hcu1: moveValue u1 -> sym 11
  rw [holeOrFallbackReaderITree_subst_inVar_sym (σ := 11) (τ_s := .unit) _ _ (by decide)]
  dsimp only
  have h11' : (ρ.setVar (.anon 14) du3).getVar (.sym 11) = some du1 := by
    simp only [LLBCSharp.SemEnv.getVar, LLBCSharp.SemEnv.setVar, DataEnv.lookup?_set,
      reduceCtorEq, ↓reduceIte]
    exact h11
  rw [h11', ITree.bind_ret]
  erw [synthStateRelGenITree_toAbs_empty]
  -- hcu2: moveValue u2 -> sym 12
  rw [holeOrFallbackReaderITree_subst_inVar_sym (σ := 12) (τ_s := .unit) _ _ (by decide)]
  dsimp only
  have h12' : ((ρ.setVar (.anon 14) du3).setVar (.anon 14) du1).getVar (.sym 12) = some du2 := by
    simp only [LLBCSharp.SemEnv.getVar, LLBCSharp.SemEnv.setVar, DataEnv.lookup?_set,
      reduceCtorEq, ↓reduceIte]
    exact h12
  rw [h12', ITree.bind_ret]
  erw [synthStateRelGenITree_toAbs_empty]
  -- svg_rel_pre (hm1: 0 + 1 -> 13; hm2: 13 + 2 -> 0)
  erw [synthStateRelGenITree_trans]
  let ρm := ((ρ.setVar (.anon 14) du3).setVar (.anon 14) du1).setVar (.anon 14) du2
  have hm_b0 : ρm.getBack 0 = some b0 := hb0_eq
  have hm_b1 : ρm.getBack 1 = some b1 := hb1_eq
  have hm_b2 : ρm.getBack 2 = some b2 := hb2_eq
  refine synthStateRelGenITree_mergeAbs_step (fun _ => τ) 0 1 13 ?_ _ ρm hm_b0 hm_b1 _ ?_
  · decide
  · intro ρ₁ hρ₁_vars hρ₁_other ⟨b13, hb13_eq⟩
    have hρ₁_2 : ρ₁.getBack 2 = some b2 := by rw [hρ₁_other 2 (by decide), hm_b2]
    refine synthStateRelGenITree_mergeAbs_step (fun _ => τ) 13 2 0 ?_ _ ρ₁ hb13_eq hρ₁_2 _ ?_
    · decide
    · intro ρ₂ hρ₂_vars _ _
      have hret₂ : ρ₂.getVar (.prog "ret") = some (.lit .unit) := by
        rw [semEnv_getVar_eq_of_vars_eq hρ₂_vars, semEnv_getVar_eq_of_vars_eq hρ₁_vars]
        simpa [ρm, LLBCSharp.SemEnv.getVar_setVar] using hret
      rw [hret₂, ITree.bind_ret]

private def peelSeqUnit :
    Nat → ∀ {Ω₀ : GState} {s : GStmt} {outs : List (LLBCSharp.Outcome × GState)},
    SymEvalStmtGen swapViaGuardsGenDecl.tyParams flagshipGProg gMutexGuardExternSigs Ω₀ s outs →
    PSigma fun Ω₁ => PSigma fun s₁ => PSigma fun outs₁ =>
      SymEvalStmtGen swapViaGuardsGenDecl.tyParams flagshipGProg gMutexGuardExternSigs Ω₁ s₁ outs₁
  | 0, Ω₀, s, outs, h => ⟨Ω₀, s, outs, h⟩
  | n + 1, _, .seq _ _, _, .seq _ (.consUnit h₂ (.nil _)) => peelSeqUnit n h₂
  | _ + 1, Ω₀, s, outs, h => ⟨Ω₀, s, outs, h⟩

private def svgNode1 :=
  match swapViaGuardsGenDeriv with
  | .mk _ (.postReorg (.join hj _ _) _ _) _ => peelSeqUnit 1 hj
  | .mk _ h _ => peelSeqUnit 0 h

private def svgNode2 :=
  match swapViaGuardsGenDeriv with
  | .mk _ (.postReorg (.join hj _ _) _ _) _ => peelSeqUnit 2 hj
  | .mk _ h _ => peelSeqUnit 0 h

private def svgNode3 :=
  match swapViaGuardsGenDeriv with
  | .mk _ (.postReorg (.join hj _ _) _ _) _ => peelSeqUnit 3 hj
  | .mk _ h _ => peelSeqUnit 0 h

private def svgNode4 :=
  match swapViaGuardsGenDeriv with
  | .mk _ (.postReorg (.join hj _ _) _ _) _ => peelSeqUnit 4 hj
  | .mk _ h _ => peelSeqUnit 0 h

private def svgNode5 :=
  match swapViaGuardsGenDeriv with
  | .mk _ (.postReorg (.join hj _ _) _ _) _ => peelSeqUnit 5 hj
  | .mk _ h _ => peelSeqUnit 0 h

private def svgNode6 :=
  match swapViaGuardsGenDeriv with
  | .mk _ (.postReorg (.join hj _ _) _ _) _ => peelSeqUnit 6 hj
  | .mk _ h _ => peelSeqUnit 0 h

private def svgTailDeriv :=
  match swapViaGuardsGenDeriv with
  | .mk _ (.postReorg (.join hj _ _) _ _) _ => peelSeqUnit 7 hj
  | .mk _ h _ => peelSeqUnit 0 h

private theorem borrowMutDataTys_substGAbsOf_guard_nil (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    (ks : List LLBCSharp.AbsId) (A : GRegionAbs)
    (hv : A.vals.isEmpty = true) (hp : A.projs.all gProjIsGuardBorrow0 = true) :
    (substGAbsOf (fun _ => τ) ks A).borrowMutDataTys = [] := by
  have h := allOutSlotData_substGAbsOf_guard_nil τ ht_hb ks A hv hp
  simp only [LLBCSharp.RegionAbs.allOutSlotData, List.append_eq_nil_iff] at h
  simp [LLBCSharp.RegionAbs.borrowMutDataTys, h.1]

private theorem svgSynthFnSem_tail_eq (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (externs : List (ExternFunNested SpecE))
    (hsvg_drop : (svgBaseProg externs).findFun? "guard_drop" =
      some (guardDropSigOf τ "guard_drop").toSymbolicStub)
    {f_drop : LLBCSharp.FnSem SpecE}
    (hf_drop : svgExtFnEnv externs "guard_drop" = some f_drop)
    (du3 : LLBC.DataVal)
    (b0 b1 b2 b_d1_m1 b_d1_p0 b_d1_m0 b_d2_m1 b_d2_p0 b_d2_m0 b_s1 b_s2 : LLBCSharp.BackClosure SpecE)
    (ρ : LLBCSharp.SemEnv SpecE)
    (h6_var : ρ.getVar (.sym 6) = some du3)
    (hb0 : ρ.getBack 0 = some b0) (hb1 : ρ.getBack 1 = some b1) (hb2 : ρ.getBack 2 = some b2)
    (hb3 : ρ.getBack 3 = some b_d1_m1) (hb4 : ρ.getBack 4 = some b_d1_p0) (hb5 : ρ.getBack 5 = some b_d1_m0)
    (hb6 : ρ.getBack 6 = some b_d2_m1) (hb7 : ρ.getBack 7 = some b_d2_p0) (hb8 : ρ.getBack 8 = some b_d2_m0)
    (hb9 : ρ.getBack 9 = some b_s1) (hb10 : ρ.getBack 10 = some b_s2) :
    let dflt := LLBCSharp.defaultDataVal (toSymbolicTy τ)
    let dfltG := LLBCSharp.defaultDataVal (toSymbolicTy (.adt (mutexGuardSpec 0 τ)))
    lowerReorgGenCont swapViaGuardsGenDecl.tyParams (fun _ => τ) svg_reorgAB
      (synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs) (fun _ => τ)
        svgTailDeriv.2.2.2
        [synthStateRelGenITree false (fun _ => 0) swapViaGuardsGenDecl.tyParams (fun _ => τ)
          svg_rel_exit_to_pre
          (fun ρ' =>
            ITree.bind (match ρ'.getVar (.prog "ret") with | some dv => .ret dv | none => ITree.ub)
              fun _ => ITree.ret (Sum.inl (LLBC.DataVal.lit .unit, ([] : List (LLBCSharp.BackClosure SpecE))) : LLBCSharp.FnOutcome SpecE))])
      ρ =
      ITree.bind (b_s1 []) fun out_s1 =>
        let v_s1 := out_s1[0]?.getD dflt
        ITree.bind (b_s2 []) fun out_s2 =>
          let v_s2 := out_s2[0]?.getD dflt
          ITree.bind (b_d1_m1 [v_s1]) fun out_d1 =>
            let dg1' := out_d1[0]?.getD dfltG
            ITree.bind (b_d2_m1 [v_s2]) fun out_d2 =>
              let dg2' := out_d2[0]?.getD dfltG
              ITree.bind (ITree.later (f_drop [dg1'])) (fun
                | .inl _ =>
                  ITree.bind (ITree.later (f_drop [dg2'])) (fun
                    | .inl _ =>
                      ITree.bind (b_d1_p0 []) fun _ =>
                        ITree.bind (b_d1_m0 []) fun _ =>
                          ITree.bind (b_d2_p0 []) fun _ =>
                            ITree.bind (b_d2_m0 []) fun _ =>
                              ITree.ret (Sum.inl (LLBC.DataVal.lit .unit, ([] : List (LLBCSharp.BackClosure SpecE))) : LLBCSharp.FnOutcome SpecE)
                    | .inr _ => ITree.ub)
                | .inr _ => ITree.ub) := by
  intro dflt dfltG
  have hdrop_mut := guardDrop_hasMutSig_false τ hnb
  have hdfltG : LLBCSharp.defaultDataVal (substGTySym (fun _ => τ)
      (.adt (gMutexGuardSpec 0 (.tvar 0)))) = dfltG := by
    simp [dfltG, substGTySym, substGTy, substGAdtSpec_gMutexGuardSpec]
  refine (svg_reorgAB_eq (R := LLBCSharp.FnOutcome SpecE) τ ht_hb b_d1_m1 b_d1_p0 b_d2_m1 b_d2_p0 b_s1 b_s2 _ ρ
    hb3 hb4 hb6 hb7 hb9 hb10
    (fun dg1' dg2' =>
      ITree.bind (ITree.later (f_drop [dg1'])) (fun
        | .inl _ =>
          ITree.bind (ITree.later (f_drop [dg2'])) (fun
            | .inl _ =>
              ITree.bind (b_d1_p0 []) fun _ =>
                ITree.bind (b_d1_m0 []) fun _ =>
                  ITree.bind (b_d2_p0 []) fun _ =>
                    ITree.bind (b_d2_m0 []) fun _ =>
                      ITree.ret (Sum.inl (LLBC.DataVal.lit .unit, ([] : List (LLBCSharp.BackClosure SpecE))) : LLBCSharp.FnOutcome SpecE)
            | .inr _ => ITree.ub)
        | .inr _ => ITree.ub)) ?_).trans ?_
  · intro dg1' dg2' ρ₈ hg1_var hg2_var hρ₈_var hρ₈_other ⟨b4', b7', hb4'_eq, hb4'_nil, hb7'_eq, hb7'_nil⟩
    repeat erw [synthSymEvalStmtGenITree_seq_consUnit_singleton]
    erw [synthSymEvalStmtGenITree_postReorg_singleton svgReorgHint svgRelHint
      (svgBaseProg externs) (svgExtFnEnv externs) (fun _ => τ) _ _ _ svgReorgHint_10_11]
    have h6_var' : ρ₈.getVar (.sym 6) = some du3 := by
      rw [hρ₈_var (.sym 6) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact h6_var
    -- Step 9: guard_drop g1
    erw [synthSymEvalStmtGenITree_callSymbolic]
    rw [hsvg_drop]
    dsimp only
    rw [substGPlaceSym_var, List.map_cons, List.map_nil, substGOperandSym_move,
      substGPlaceSym_var, substGVal_bot, substGVal_sym_eq]
    rw [svg_newAbs_1_eq (fun _ => τ)]
    · rw [applyCallSymbolicITree_var1_noMut (hmut := hdrop_mut) (hf := hf_drop)
        (hexp := expandShrLoans_sym _ _ _)]
      · rw [hg1_var, ITree.bind_ret]
        dsimp only [substGAbsOf]
        apply congrArg (ITree.bind (ITree.later (f_drop [dg1'])))
        funext out1
        rcases out1 with ⟨du1, backs_drop1⟩ | _; rotate_left 1; · rfl
        dsimp only
        rw [bindValSymsValITree_sym]
        have hg2_var' : ((ρ₈.setBack 11 (fun _ => .ret [])).setVar (.sym 11) du1 |>.setVar (.prog "u1") du1).getVar (.prog "g2") = some dg2' := by
          simpa [LLBCSharp.SemEnv.getVar_setBack, LLBCSharp.SemEnv.getVar_setVar] using hg2_var
        -- Step 10: guard_drop g2
        erw [synthSymEvalStmtGenITree_callSymbolic]
        rw [hsvg_drop]
        dsimp only
        rw [substGPlaceSym_var, List.map_cons, List.map_nil, substGOperandSym_move,
          substGPlaceSym_var, substGVal_bot, substGVal_sym_eq]
        rw [svg_newAbs_1_eq (fun _ => τ)]
        · rw [applyCallSymbolicITree_var1_noMut (hmut := hdrop_mut) (hf := hf_drop)
            (hexp := expandShrLoans_sym _ _ _)]
          · erw [hg2_var', ITree.bind_ret]
            dsimp only [substGAbsOf]
            apply congrArg (ITree.bind (ITree.later (f_drop [dg2'])))
            funext out2
            rcases out2 with ⟨du2, backs_drop2⟩ | _; rotate_left 1; · rfl
            dsimp only
            rw [bindValSymsValITree_sym]
            -- Step 11: svg_reorgC
            refine svg_reorgC_eq (R := LLBCSharp.FnOutcome SpecE) τ ht_hb b4' b_d1_p0 b_d1_m0 b7' b_d2_p0 b_d2_m0 _ _
              ?_ ?_ hb4'_nil ?_ ?_ ?_ hb7'_nil ?_ _ ?_
            · simp only [LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar]
              rw [ite_eq_right (by decide), ite_eq_left (by decide)]
            · simp only [LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar]
              rw [ite_eq_right (by decide), ite_eq_right (by decide), hb4'_eq]
            · simp only [LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar]
              rw [ite_eq_right (by decide), ite_eq_right (by decide),
                hρ₈_other 5 (by decide) (by decide) (by decide) (by decide), hb5]
            · simp only [LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar]
              rw [ite_eq_left (by decide)]
            · simp only [LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar]
              rw [ite_eq_right (by decide), ite_eq_right (by decide), hb7'_eq]
            · simp only [LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar]
              rw [ite_eq_right (by decide), ite_eq_right (by decide),
                hρ₈_other 8 (by decide) (by decide) (by decide) (by decide), hb8]
            intro ρ₁₁ hρ₁₁_vars hρ₁₁_other
            -- Step 12: ret := (); ret + svg_rel_exit_to_pre
            erw [synthSymEvalStmtGenITree_assign]
            rw [substGPlaceSym_var, substGRvalSym_op_unit]
            erw [applyAssignITree_var_litUnit]
            dsimp only [substGVal, substGValWith, LLBCSharp.bindValSymsValITree]
            erw [synthSymEvalStmtGenITree_ret]
            refine svg_rel_exit_eq τ _ du3 du1 du2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · simp [LLBCSharp.SemEnv.getVar_setVar]
            · rw [LLBCSharp.SemEnv.getVar_setVar]; simp only [reduceCtorEq, ↓reduceIte]
              rw [semEnv_getVar_eq_of_vars_eq hρ₁₁_vars]
              simpa [LLBCSharp.SemEnv.getVar_setBack, LLBCSharp.SemEnv.getVar_setVar] using h6_var'
            · rw [LLBCSharp.SemEnv.getVar_setVar]; simp only [reduceCtorEq, ↓reduceIte]
              rw [semEnv_getVar_eq_of_vars_eq hρ₁₁_vars]
              simp [LLBCSharp.SemEnv.getVar_setBack, LLBCSharp.SemEnv.getVar_setVar]
            · rw [LLBCSharp.SemEnv.getVar_setVar]; simp only [reduceCtorEq, ↓reduceIte]
              rw [semEnv_getVar_eq_of_vars_eq hρ₁₁_vars]
              simp [LLBCSharp.SemEnv.getVar_setVar]
            · refine ⟨b0, ?_⟩
              change ρ₁₁.getBack 0 = some _
              rw [hρ₁₁_other 0 (by decide) (by decide)]
              simp only [LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar]
              rw [ite_eq_right (by decide), ite_eq_right (by decide),
                hρ₈_other 0 (by decide) (by decide) (by decide) (by decide), hb0]
            · refine ⟨b1, ?_⟩
              change ρ₁₁.getBack 1 = some _
              rw [hρ₁₁_other 1 (by decide) (by decide)]
              simp only [LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar]
              rw [ite_eq_right (by decide), ite_eq_right (by decide),
                hρ₈_other 1 (by decide) (by decide) (by decide) (by decide), hb1]
            · refine ⟨b2, ?_⟩
              change ρ₁₁.getBack 2 = some _
              rw [hρ₁₁_other 2 (by decide) (by decide)]
              simp only [LLBCSharp.SemEnv.getBack_setBack, LLBCSharp.SemEnv.getBack_setVar]
              rw [ite_eq_right (by decide), ite_eq_right (by decide),
                hρ₈_other 2 (by decide) (by decide) (by decide) (by decide), hb2]
          · refine borrowMutDataTys_substGAbsOf_guard_nil τ ht_hb _ _ ?_ ?_ <;> decide
        · decide
      · refine borrowMutDataTys_substGAbsOf_guard_nil τ ht_hb _ _ ?_ ?_ <;> decide
    · decide
  · simp only [hdfltG]; rfl

private theorem substGAbsOf_isStatic_false (θ : TySubst) (keptIds : List LLBCSharp.AbsId)
    (A : GRegionAbs) (hns : A.regions.contains LLBCSharp.staticRegion = false) :
    (substGAbsOf θ keptIds A).isStatic = false := by
  have hregs : (substGAbsOf θ keptIds A).regions = A.regions := by
    dsimp only [substGAbsOf]
    induction A.regions with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons, show mapRegion swapViaGuardsGenDecl.tyParams θ r = [r] from rfl,
        List.singleton_append, ih]
  dsimp only [LLBCSharp.RegionAbs.isStatic]
  rw [hregs]
  cases h : A.regions with
  | nil => rfl
  | cons r rs =>
    rw [h] at hns
    cases rs with
    | cons _ _ => simp
    | nil =>
      simp only [List.contains_cons, List.contains_nil, Bool.or_false] at hns
      simpa [BEq.comm] using hns

private theorem svg_apply_lock_step {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω : LLBCSharp.State)
    (dest arg : String) (τ_d τ_a : LLBCSharp.Ty)
    (fnName : LLBCSharp.FunName) (fd : LLBCSharp.FunDecl)
    (hmut : fd.hasNonStaticMutSignature = false) (f_sem : LLBCSharp.FnSem E) (hf : fnEnv fnName = some f_sem)
    (A : LLBCSharp.RegionAbs) (aid : LLBCSharp.AbsId) (haid : A.absId = aid)
    (hb_mut : A.borrowMutDataTys = [])
    (σ : LLBCSharp.SymId) (τ_s : LLBCSharp.Ty)
    (τ_b : LLBCSharp.Ty) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (dv_arg : LLBC.DataVal) (harg : ρ.getVar (.prog arg) = some dv_arg) :
    LLBCSharp.applyCallSymbolicITree fnEnv Ω (.var dest τ_d) fnName [.move (.var arg τ_a)]
      fd [A] (if τ_s.hasBorrows = true then .symB σ τ_s else .sym σ τ_s) (.bot τ_b) u k ρ =
      ITree.bind (ITree.later (f_sem [dv_arg])) fun
        | .inl (dg, _) =>
          k (((ρ.setBack aid (fun _ => .ret [])).setVar (.sym σ) dg).setVar (.prog dest) dg)
        | .inr _ => ITree.ub := by
  subst haid
  rw [applyCallSymbolicITree_var1_noMut fnEnv Ω dest arg τ_d τ_a fnName fd hmut f_sem hf A hb_mut
    _ (expandShrLoans_ite_sym _ _ _ _) τ_b u k ρ]
  rw [harg, ITree.bind_ret]
  congr 1; funext out
  rcases out with ⟨dg, _⟩ | _; rotate_left 1; · rfl
  dsimp only
  rw [bindValSymsValITree_ite_sym]

private theorem svg_apply_deref_step {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω : LLBCSharp.State)
    (dest arg : String) (τ_d τ_a : LLBCSharp.Ty)
    (fnName : LLBCSharp.FunName) (fd : LLBCSharp.FunDecl)
    (hmut : fd.hasNonStaticMutSignature = true) (hni : fd.nestedInnerRegions = [0])
    (hregs : fd.regions = [1, 0]) (hmain_out : fd.mainOutDataTysAt 0 = [])
    (f_sem : LLBCSharp.FnSem E) (hf : fnEnv fnName = some f_sem)
    (A_m1 A_p0 A_m0 : LLBCSharp.RegionAbs)
    (aid0 aid1 aid2 : LLBCSharp.AbsId)
    (h0 : A_m1.absId = aid0) (h1 : A_p0.absId = aid1) (h2 : A_m0.absId = aid2)
    (hm0_out : A_m0.allOutSlotData = [])
    (hs0 : A_m1.isStatic = false) (hs1 : A_p0.isStatic = false) (hs2 : A_m0.isStatic = false)
    (ℓ : LLBC.Loan) (σ : LLBCSharp.SymId) (τ_s : LLBCSharp.Ty)
    (τ_b : LLBCSharp.Ty) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (dv_arg : LLBC.DataVal) (harg : ρ.getVar (.prog arg) = some dv_arg) :
    LLBCSharp.applyCallSymbolicITree fnEnv Ω (.var dest τ_d) fnName [.move (.var arg τ_a)]
      fd [A_m1, A_p0, A_m0] (.borrowMut ℓ (.sym σ τ_s)) (.bot τ_b) u k ρ =
      ITree.bind (ITree.later (f_sem [dv_arg])) fun
        | .inl (dp, [b_m1, b_p0, b_m0]) =>
          k ((((((ρ.setBack aid0 b_m1).setBack aid1 b_p0).setBack aid2 b_m0).setVar
            (.sym σ) dp).setVar (.prog dest) dp))
        | _ => ITree.ub := by
  subst h0 h1 h2
  rw [applyCallSymbolicITree_guardDerefMut fnEnv Ω dest arg τ_d τ_a fnName fd hmut hni hregs
    hmain_out f_sem hf A_m1 A_p0 A_m0 hm0_out hs0 hs1 hs2 _ (expandShrLoans_borrowMut_sym _ _ _ _) τ_b u k ρ]
  rw [harg, ITree.bind_ret]
  congr 1

private theorem svg_apply_deref_combined {R : Type}
    (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    (fnEnv : LLBCSharp.FnEnv SpecE) (Ω : LLBCSharp.State)
    (dest arg : String) (τ_d τ_a : LLBCSharp.Ty)
    (fnName : LLBCSharp.FunName) (fd : LLBCSharp.FunDecl)
    (hmut : fd.hasNonStaticMutSignature = true) (hni : fd.nestedInnerRegions = [0])
    (hregs : fd.regions = [1, 0]) (hmain_out : fd.mainOutDataTysAt 0 = [])
    (f_sem : LLBCSharp.FnSem SpecE) (hf : fnEnv fnName = some f_sem)
    (A_m1 A_p0 A_m0 : GRegionAbs) (aid0 aid1 aid2 : LLBCSharp.AbsId)
    (h0 : A_m1.absId = aid0) (h1 : A_p0.absId = aid1) (h2 : A_m0.absId = aid2)
    (hchk : (!A_m1.regions.isEmpty && !A_p0.regions.isEmpty && !A_m0.regions.isEmpty &&
      !A_m1.regions.contains LLBCSharp.staticRegion &&
      !A_p0.regions.contains LLBCSharp.staticRegion &&
      !A_m0.regions.contains LLBCSharp.staticRegion &&
      A_m0.vals.isEmpty && A_m0.projs.all gProjIsGuardBorrow0) = true)
    (ℓ : LLBC.Loan) (σ : LLBCSharp.SymId) (τ_s τ_b : LLBCSharp.Ty) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree SpecE R) (ρ : LLBCSharp.SemEnv SpecE)
    (dv_arg : LLBC.DataVal) (harg : ρ.getVar (.prog arg) = some dv_arg) :
    let ks := ([A_m1, A_p0, A_m0].filter (fun B => !B.isErased swapViaGuardsGenDecl.tyParams (fun _ => τ))).map GRegionAbs.absId
    LLBCSharp.applyCallSymbolicITree fnEnv Ω (.var dest τ_d) fnName [.move (.var arg τ_a)]
      fd ([A_m1, A_p0, A_m0].filterMap (substGRegionAbs? swapViaGuardsGenDecl.tyParams (fun _ => τ) ks))
      (.borrowMut ℓ (.sym σ τ_s)) (.bot τ_b) u k ρ =
      ITree.bind (ITree.later (f_sem [dv_arg])) fun
        | .inl (dp, [b_m1, b_p0, b_m0]) =>
          k ((((((ρ.setBack aid0 b_m1).setBack aid1 b_p0).setBack aid2 b_m0).setVar
            (.sym σ) dp).setVar (.prog dest) dp))
        | _ => ITree.ub := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  have h_r0 : A_m1.regions ≠ [] := by intro h; simp [h] at hchk
  have h_r1 : A_p0.regions ≠ [] := by intro h; simp [h] at hchk
  have h_r2 : A_m0.regions ≠ [] := by intro h; simp [h] at hchk
  have hns0 : A_m1.regions.contains LLBCSharp.staticRegion = false := hchk.1.1.1.1.2
  have hns1 : A_p0.regions.contains LLBCSharp.staticRegion = false := hchk.1.1.1.2
  have hns2 : A_m0.regions.contains LLBCSharp.staticRegion = false := hchk.1.1.2
  have hm0_v : A_m0.vals.isEmpty = true := hchk.1.2
  have hm0_p : A_m0.projs.all gProjIsGuardBorrow0 = true := hchk.2
  intro ks
  rw [svg_newAbs_3_eq (fun _ => τ) A_m1 A_p0 A_m0 h_r0 h_r1 h_r2]
  have hk := svg_apply_deref_step fnEnv Ω dest arg τ_d τ_a fnName fd hmut hni hregs hmain_out
    f_sem hf (substGAbsOf (fun _ => τ) ks A_m1) (substGAbsOf (fun _ => τ) ks A_p0)
    (substGAbsOf (fun _ => τ) ks A_m0) aid0 aid1 aid2 h0 h1 h2
    (allOutSlotData_substGAbsOf_guard_nil τ ht_hb ks A_m0 hm0_v hm0_p)
    (substGAbsOf_isStatic_false (fun _ => τ) ks A_m1 hns0)
    (substGAbsOf_isStatic_false (fun _ => τ) ks A_p0 hns1)
    (substGAbsOf_isStatic_false (fun _ => τ) ks A_m0 hns2)
    ℓ σ τ_s τ_b u k ρ dv_arg harg
  dsimp only [ks] at hk
  rw [hk]
  apply congrArg (ITree.bind (ITree.later (f_sem [dv_arg])))
  funext out
  rcases out with ⟨dp, backs⟩ | _
  · rcases backs with _ | ⟨b_m1, _ | ⟨b_p0, _ | ⟨b_m0, _ | _⟩⟩⟩ <;> rfl
  · rfl

private theorem svg_apply_swap_step {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω : LLBCSharp.State)
    (dest arg1 arg2 : String) (τ_d τ_1 τ_2 : LLBCSharp.Ty)
    (fnName : LLBCSharp.FunName) (fd : LLBCSharp.FunDecl)
    (hmut : fd.hasNonStaticMutSignature = true) (hni : fd.nestedInnerRegions = [])
    (f_sem : LLBCSharp.FnSem E) (hf : fnEnv fnName = some f_sem)
    (A0 A1 : LLBCSharp.RegionAbs) (aid0 aid1 : LLBCSharp.AbsId)
    (h0 : A0.absId = aid0) (h1 : A1.absId = aid1)
    (σ : LLBCSharp.SymId) (τ_s : LLBCSharp.Ty)
    (τ_b : LLBCSharp.Ty) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (dv1 dv2 : LLBC.DataVal)
    (harg1 : ρ.getVar (.prog arg1) = some dv1) (harg2 : ρ.getVar (.prog arg2) = some dv2)
    (hs0 : A0.isStatic = false := by rfl) (hs1 : A1.isStatic = false := by rfl) :
    LLBCSharp.applyCallSymbolicITree fnEnv Ω (.var dest τ_d) fnName
      [.move (.var arg1 τ_1), .move (.var arg2 τ_2)]
      fd [A0, A1] (.sym σ τ_s) (.bot τ_b) u k ρ =
      ITree.bind (ITree.later (f_sem [dv1, dv2])) fun
        | .inl (du, [b0, b1]) =>
          k ((((ρ.setBack aid0 b0).setBack aid1 b1).setVar (.sym σ) du).setVar (.prog dest) du)
        | _ => ITree.ub := by
  subst h0 h1
  rw [applyCallSymbolicITree_memSwap fnEnv Ω dest arg1 arg2 τ_d τ_1 τ_2 fnName fd hmut hni
    f_sem hf A0 A1 hs0 hs1 _ (expandShrLoans_sym _ _ _) τ_b u k ρ]
  rw [harg1, harg2, ITree.bind_ret, ITree.bind_ret]
  congr 1

private theorem svg_apply_drop_step {E : Effect} {R : Type}
    (fnEnv : LLBCSharp.FnEnv E) (Ω : LLBCSharp.State)
    (dest arg : String) (τ_d τ_a : LLBCSharp.Ty)
    (fnName : LLBCSharp.FunName) (fd : LLBCSharp.FunDecl)
    (hmut : fd.hasNonStaticMutSignature = false) (f_sem : LLBCSharp.FnSem E) (hf : fnEnv fnName = some f_sem)
    (A : LLBCSharp.RegionAbs) (aid : LLBCSharp.AbsId) (haid : A.absId = aid)
    (hb_mut : A.borrowMutDataTys = [])
    (σ : LLBCSharp.SymId) (τ_s : LLBCSharp.Ty)
    (τ_b : LLBCSharp.Ty) (u : LLBCSharp.Unnamed)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (dv_arg : LLBC.DataVal) (harg : ρ.getVar (.prog arg) = some dv_arg) :
    LLBCSharp.applyCallSymbolicITree fnEnv Ω (.var dest τ_d) fnName [.move (.var arg τ_a)]
      fd [A] (.sym σ τ_s) (.bot τ_b) u k ρ =
      ITree.bind (ITree.later (f_sem [dv_arg])) fun
        | .inl (du, _) =>
          k (((ρ.setBack aid (fun _ => .ret [])).setVar (.sym σ) du).setVar (.prog dest) du)
        | .inr _ => ITree.ub := by
  subst haid
  rw [applyCallSymbolicITree_var1_noMut fnEnv Ω dest arg τ_d τ_a fnName fd hmut f_sem hf A hb_mut
    _ (expandShrLoans_sym _ _ _) τ_b u k ρ]
  rw [harg, ITree.bind_ret]
  congr 1

private theorem synthSymEvalStmtGenITree_seq4_consUnit_singleton {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (reorgHint : ReorgHint tps) (relHint : RelHint tps)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    {Ω Ω₁ Ω₂ Ω₃ Ω₄ Ω₅ : GState} {s₀ s₁ s₂ s₃ s₄ : GStmt} {o' : LLBCSharp.Outcome}
    (h₀ : SymEvalStmtGen tps gprog gexterns Ω s₀ [(.unit, Ω₁)])
    (h₁ : SymEvalStmtGen tps gprog gexterns Ω₁ s₁ [(.unit, Ω₂)])
    (h₂ : SymEvalStmtGen tps gprog gexterns Ω₂ s₂ [(.unit, Ω₃)])
    (h₃ : SymEvalStmtGen tps gprog gexterns Ω₃ s₃ [(.unit, Ω₄)])
    (h₄ : SymEvalStmtGen tps gprog gexterns Ω₄ s₄ [(o', Ω₅)])
    (k : LLBCSharp.ContITree E R) :
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ
      (h₀.seq (SymEvalContGen.consUnit (h₁.seq (SymEvalContGen.consUnit
        (h₂.seq (SymEvalContGen.consUnit (h₃.seq (SymEvalContGen.consUnit h₄ (.nil s₄)))
          (.nil _))) (.nil _))) (.nil _))) [k] =
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ h₀
      [synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ h₁
        [synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ h₂
          [synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ h₃
            [synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ h₄ [k]]]]] := by
  iterate 4 rw [synthSymEvalStmtGenITree_seq_consUnit_singleton]

private theorem svg_init_step1_eq (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (externs : List (ExternFunNested SpecE))
    (hsvg_lock : (svgBaseProg externs).findFun? "mutex_lock" =
      some (mutexLockSigOf τ "mutex_lock").toSymbolicStub)
    {f_lock : LLBCSharp.FnSem SpecE}
    (hf_lock : svgExtFnEnv externs "mutex_lock" = some f_lock)
    (dv1 dv2 : LLBC.DataVal) :
    svgSynthFnSem τ externs [dv1, dv2] =
      ITree.bind (ITree.later (f_lock [dv1])) fun
        | .inl (dg1, _) =>
          synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
            (fun _ => τ) svgNode1.2.2.2
            [synthStateRelGenITree false (fun _ => 0) swapViaGuardsGenDecl.tyParams (fun _ => τ)
              svg_rel_exit_to_pre
              (fun ρ' =>
                ITree.bind (match ρ'.getVar (.prog "ret") with | some dv => .ret dv | none => ITree.ub)
                  fun _ => ITree.ret (Sum.inl (LLBC.DataVal.lit .unit, ([] : List (LLBCSharp.BackClosure SpecE))) : LLBCSharp.FnOutcome SpecE))]
            ((((((((LLBCSharp.SemEnv.empty.setVar (.prog "m1") dv1).setVar (.prog "m2") dv2).setVar
              (.sym 0) dv1).setVar (.sym 1) dv2).setBack 0 (fun vals => .ret vals)).setBack 1
              (fun _ => .ret [])).setVar (.sym 2) dg1).setVar (.prog "g1") dg1)
        | .inr _ => ITree.ub := by
  have hlock_mut := mutexLock_hasMutSig_false τ hnb
  conv =>
    lhs
    unfold svgSynthFnSem synthGenFnSemFlat
    erw [svg_initSymWrap_eq]
    erw [svg_k_exit_eq τ hnb]
    erw [synthSymEvalStmtGenITree_postReorg_singleton svgReorgHint svgRelHint
      (svgBaseProg externs) (svgExtFnEnv externs) (fun _ => τ) _ _ _ svgReorgHint_post]
    rw [svg_reorg_post_eq]
    erw [synthSymEvalStmtGenITree_join_singleton svgReorgHint svgRelHint
      (svgBaseProg externs) (svgExtFnEnv externs) (fun _ => τ) _ _ _ svgRelHint_exit_pre]
    erw [synthSymEvalStmtGenITree_seq_consUnit_singleton]
    erw [synthSymEvalStmtGenITree_callSymbolic]
    rw [hsvg_lock]
    dsimp only
    rw [substGPlaceSym_var, List.map_cons, List.map_nil, substGOperandSym_move, substGPlaceSym_var,
      substGVal_bot, substGVal_symB_ite]
    rw [svg_newAbs_1_eq (fun _ => τ) (hreg := by decide)]
  rw [svg_apply_lock_step (aid := 1) (haid := rfl) (hmut := hlock_mut) (hf := hf_lock) (dv_arg := dv1)]
  rotate_left 1
  · exact borrowMutDataTys_substGAbsOf_nil (fun _ => τ) _ _ (by decide) (by decide)
  · simp only [LLBCSharp.SemEnv.getVar_setBack, LLBCSharp.SemEnv.getVar_setVar,
      LLBCSharp.VarKey.prog.injEq, reduceCtorEq, ↓reduceIte, String.reduceEq]
  congr 1; funext out; rcases out with ⟨_, _⟩ | _ <;> rfl

private theorem svg_step2_eval (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (externs : List (ExternFunNested SpecE))
    (hsvg_lock : (svgBaseProg externs).findFun? "mutex_lock" =
      some (mutexLockSigOf τ "mutex_lock").toSymbolicStub)
    {f_lock : LLBCSharp.FnSem SpecE}
    (hf_lock : svgExtFnEnv externs "mutex_lock" = some f_lock)
    (dv2 : LLBC.DataVal) (ρ : LLBCSharp.SemEnv SpecE) (hm2 : ρ.getVar (.prog "m2") = some dv2)
    (k : LLBCSharp.ContITree SpecE (LLBCSharp.FnOutcome SpecE)) :
    synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
      (fun _ => τ) svgNode1.2.2.2 [k] ρ =
      ITree.bind (ITree.later (f_lock [dv2])) fun
        | .inl (dg2, _) =>
          synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
            (fun _ => τ) svgNode2.2.2.2 [k]
            (((ρ.setBack 2 (fun _ => .ret [])).setVar (.sym 4) dg2).setVar (.prog "g2") dg2)
        | .inr _ => ITree.ub := by
  have hlock_mut := mutexLock_hasMutSig_false τ hnb
  erw [synthSymEvalStmtGenITree_seq_consUnit_singleton]
  erw [synthSymEvalStmtGenITree_callSymbolic]
  rw [hsvg_lock]
  dsimp only
  rw [substGPlaceSym_var, List.map_cons, List.map_nil, substGOperandSym_move, substGPlaceSym_var,
    substGVal_bot, substGVal_symB_ite]
  rw [svg_newAbs_1_eq (fun _ => τ) (hreg := by decide)]
  rw [svg_apply_lock_step (aid := 2) (haid := rfl) (hmut := hlock_mut) (hf := hf_lock) (dv_arg := dv2)]
  rotate_left 1
  · exact borrowMutDataTys_substGAbsOf_nil (fun _ => τ) _ _ (by decide) (by decide)
  · exact hm2
  congr 1; funext out; rcases out with ⟨_, _⟩ | _ <;> rfl

private theorem svg_step3_eval (τ : LLBC.Ty) (externs : List (ExternFunNested SpecE))
    (dg1 : LLBC.DataVal) (ρ : LLBCSharp.SemEnv SpecE) (hg1 : ρ.getVar (.prog "g1") = some dg1)
    (k : LLBCSharp.ContITree SpecE (LLBCSharp.FnOutcome SpecE)) :
    synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
      (fun _ => τ) svgNode2.2.2.2 [k] ρ =
      synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
        (fun _ => τ) svgNode3.2.2.2 [k] (ρ.setVar (.prog "gm1") dg1) := by
  erw [synthSymEvalStmtGenITree_seq_consUnit_singleton]
  erw [synthSymEvalStmtGenITree_assign]
  rw [substGPlaceSym_var, substGRvalSym_mutBorrow, substGPlaceSym_var, substGVal_bot]
  rw [applyAssignITree_var_mutBorrow]
  rw [hg1, ITree.bind_ret]
  rfl

private theorem svg_step4_eval (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false) (ht_cr : ∀ ρ, τ.containsRegion ρ = false)
    (externs : List (ExternFunNested SpecE))
    (hsvg_deref : (svgBaseProg externs).findFun? "guard_deref_mut" =
      some (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub)
    {f_deref : LLBCSharp.FnSem SpecE}
    (hf_deref : svgExtFnEnv externs "guard_deref_mut" = some f_deref)
    (dg1 : LLBC.DataVal) (ρ : LLBCSharp.SemEnv SpecE) (hgm1 : ρ.getVar (.prog "gm1") = some dg1)
    (k : LLBCSharp.ContITree SpecE (LLBCSharp.FnOutcome SpecE)) :
    synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
      (fun _ => τ) svgNode3.2.2.2 [k] ρ =
      ITree.bind (ITree.later (f_deref [dg1])) fun
        | .inl (dp1, [b_d1_m1, b_d1_p0, b_d1_m0]) =>
          synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
            (fun _ => τ) svgNode4.2.2.2 [k]
            (((((ρ.setBack 3 b_d1_m1).setBack 4 b_d1_p0).setBack 5 b_d1_m0).setVar
              (.sym 3) dp1).setVar (.prog "p1") dp1)
        | _ => ITree.ub := by
  have hderef_ni := nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr "guard_deref_mut"
  have hderef_ni' : (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.nestedInnerRegions = [0] :=
    hderef_ni
  have hderef_main := guardDerefMut_mainOutDataTysAt_zero τ ht_hb
  erw [synthSymEvalStmtGenITree_seq_consUnit_singleton]
  erw [synthSymEvalStmtGenITree_callSymbolic]
  rw [hsvg_deref]
  dsimp only
  rw [substGPlaceSym_var, List.map_cons, List.map_nil, substGOperandSym_move,
    substGPlaceSym_var, substGVal_bot, substGVal_borrowMut_eq, substGVal_sym_eq]
  rw [svg_apply_deref_combined τ ht_hb (aid0 := 3) (aid1 := 4) (aid2 := 5)
    (h0 := rfl) (h1 := rfl) (h2 := rfl)
    (hmut := rfl) (hni := hderef_ni') (hregs := rfl)
    (hmain_out := hderef_main) (hf := hf_deref) (dv_arg := dg1) (hchk := by decide) (harg := hgm1)]
  apply congrArg (ITree.bind (ITree.later (f_deref [dg1])))
  funext out
  rcases out with ⟨dp1, backs_d1⟩ | _; rotate_left 1; · rfl
  rcases backs_d1 with _ | ⟨b_d1_m1, _ | ⟨b_d1_p0, _ | ⟨b_d1_m0, _ | _⟩⟩⟩ <;> rfl

private theorem svg_step5_eval (τ : LLBC.Ty) (externs : List (ExternFunNested SpecE))
    (dg2 : LLBC.DataVal) (ρ : LLBCSharp.SemEnv SpecE) (hg2 : ρ.getVar (.prog "g2") = some dg2)
    (k : LLBCSharp.ContITree SpecE (LLBCSharp.FnOutcome SpecE)) :
    synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
      (fun _ => τ) svgNode4.2.2.2 [k] ρ =
      synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
        (fun _ => τ) svgNode5.2.2.2 [k] (ρ.setVar (.prog "gm2") dg2) := by
  erw [synthSymEvalStmtGenITree_seq_consUnit_singleton]
  erw [synthSymEvalStmtGenITree_assign]
  rw [substGPlaceSym_var, substGRvalSym_mutBorrow, substGPlaceSym_var, substGVal_bot]
  rw [applyAssignITree_var_mutBorrow]
  rw [hg2, ITree.bind_ret]
  rfl

private theorem svg_step6_eval (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false) (ht_cr : ∀ ρ, τ.containsRegion ρ = false)
    (externs : List (ExternFunNested SpecE))
    (hsvg_deref : (svgBaseProg externs).findFun? "guard_deref_mut" =
      some (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub)
    {f_deref : LLBCSharp.FnSem SpecE}
    (hf_deref : svgExtFnEnv externs "guard_deref_mut" = some f_deref)
    (dg2 : LLBC.DataVal) (ρ : LLBCSharp.SemEnv SpecE) (hgm2 : ρ.getVar (.prog "gm2") = some dg2)
    (k : LLBCSharp.ContITree SpecE (LLBCSharp.FnOutcome SpecE)) :
    synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
      (fun _ => τ) svgNode5.2.2.2 [k] ρ =
      ITree.bind (ITree.later (f_deref [dg2])) fun
        | .inl (dp2, [b_d2_m1, b_d2_p0, b_d2_m0]) =>
          synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
            (fun _ => τ) svgNode6.2.2.2 [k]
            (((((ρ.setBack 6 b_d2_m1).setBack 7 b_d2_p0).setBack 8 b_d2_m0).setVar
              (.sym 5) dp2).setVar (.prog "p2") dp2)
        | _ => ITree.ub := by
  have hderef_ni := nestedInnerRegionsOf_guardDerefMut τ hnb ht_hb ht_cr "guard_deref_mut"
  have hderef_ni' : (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub.nestedInnerRegions = [0] :=
    hderef_ni
  have hderef_main := guardDerefMut_mainOutDataTysAt_zero τ ht_hb
  erw [synthSymEvalStmtGenITree_seq_consUnit_singleton]
  erw [synthSymEvalStmtGenITree_callSymbolic]
  rw [hsvg_deref]
  dsimp only
  rw [substGPlaceSym_var, List.map_cons, List.map_nil, substGOperandSym_move,
    substGPlaceSym_var, substGVal_bot, substGVal_borrowMut_eq, substGVal_sym_eq]
  rw [svg_apply_deref_combined τ ht_hb (aid0 := 6) (aid1 := 7) (aid2 := 8)
    (h0 := rfl) (h1 := rfl) (h2 := rfl)
    (hmut := rfl) (hni := hderef_ni') (hregs := rfl)
    (hmain_out := hderef_main) (hf := hf_deref) (dv_arg := dg2) (hchk := by decide) (harg := hgm2)]
  apply congrArg (ITree.bind (ITree.later (f_deref [dg2])))
  funext out
  rcases out with ⟨dp2, backs_d2⟩ | _; rotate_left 1; · rfl
  rcases backs_d2 with _ | ⟨b_d2_m1, _ | ⟨b_d2_p0, _ | ⟨b_d2_m0, _ | _⟩⟩⟩ <;> rfl

private theorem svg_step7_eval (τ : LLBC.Ty) (hnb : (toSymbolicTy τ).hasBorrows = false)
    (externs : List (ExternFunNested SpecE))
    (hsvg_swap : (svgBaseProg externs).findFun? "mem_swap" =
      some (memSwapSigOf τ "mem_swap").toSymbolicStub)
    {f_swap : LLBCSharp.FnSem SpecE}
    (hf_swap : svgExtFnEnv externs "mem_swap" = some f_swap)
    (dp1 dp2 : LLBC.DataVal) (ρ : LLBCSharp.SemEnv SpecE)
    (hp1 : ρ.getVar (.prog "p1") = some dp1) (hp2 : ρ.getVar (.prog "p2") = some dp2)
    (k : LLBCSharp.ContITree SpecE (LLBCSharp.FnOutcome SpecE)) :
    synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
      (fun _ => τ) svgNode6.2.2.2 [k] ρ =
      ITree.bind (ITree.later (f_swap [dp1, dp2])) fun
        | .inl (du3, [b_s1, b_s2]) =>
          lowerReorgGenCont swapViaGuardsGenDecl.tyParams (fun _ => τ) svg_reorgAB
            (synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
              (fun _ => τ) svgTailDeriv.2.2.2 [k])
            ((((ρ.setBack 9 b_s1).setBack 10 b_s2).setVar (.sym 6) du3).setVar (.prog "u3") du3)
        | _ => ITree.ub := by
  have hswap_ni := (callExpectedChildTys_memSwap τ hnb).1
  have hswap_ni' : (memSwapSigOf τ "mem_swap").toSymbolicStub.nestedInnerRegions = [] := hswap_ni
  erw [synthSymEvalStmtGenITree_seq_consUnit_singleton]
  erw [synthSymEvalStmtGenITree_postReorg_singleton svgReorgHint svgRelHint
    (svgBaseProg externs) (svgExtFnEnv externs) (fun _ => τ) _ _ _ svgReorgHint_7_8]
  erw [synthSymEvalStmtGenITree_callSymbolic]
  rw [hsvg_swap]
  dsimp only
  rw [substGPlaceSym_var, List.map_cons, List.map_cons, List.map_nil,
    substGOperandSym_move, substGOperandSym_move, substGPlaceSym_var, substGPlaceSym_var,
    substGVal_bot, substGVal_sym_eq]
  rw [svg_newAbs_2_eq (fun _ => τ) (h0 := by decide) (h1 := by decide)]
  rw [svg_apply_swap_step (aid0 := 9) (aid1 := 10) (h0 := rfl) (h1 := rfl)
    (hmut := rfl) (hni := hswap_ni') (hf := hf_swap) (dv1 := dp1) (dv2 := dp2)]
  rotate_left 1
  · exact hp1
  · exact hp2
  congr 1; funext out
  rcases out with ⟨du3, backs_s⟩ | _; rotate_left 1; · rfl
  rcases backs_s with _ | ⟨b_s1, _ | ⟨b_s2, _ | _⟩⟩ <;> rfl

private theorem svgSynthFnSem_tail7_eq (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (externs : List (ExternFunNested SpecE))
    (hsvg_swap : (svgBaseProg externs).findFun? "mem_swap" =
      some (memSwapSigOf τ "mem_swap").toSymbolicStub)
    (hsvg_drop : (svgBaseProg externs).findFun? "guard_drop" =
      some (guardDropSigOf τ "guard_drop").toSymbolicStub)
    {f_swap f_drop : LLBCSharp.FnSem SpecE}
    (hf_swap : svgExtFnEnv externs "mem_swap" = some f_swap)
    (hf_drop : svgExtFnEnv externs "guard_drop" = some f_drop)
    (dp1 dp2 : LLBC.DataVal)
    (b_d1_m1 b_d1_p0 b_d1_m0 b_d2_m1 b_d2_p0 b_d2_m0 : LLBCSharp.BackClosure SpecE)
    (ρ : LLBCSharp.SemEnv SpecE)
    (hp1_var : ρ.getVar (.prog "p1") = some dp1)
    (hp2_var : ρ.getVar (.prog "p2") = some dp2)
    (hb0 : ρ.getBack 0 = some (fun vals => .ret vals))
    (hb1 : ρ.getBack 1 = some (fun _ => .ret []))
    (hb2 : ρ.getBack 2 = some (fun _ => .ret []))
    (hb3 : ρ.getBack 3 = some b_d1_m1)
    (hb4 : ρ.getBack 4 = some b_d1_p0)
    (hb5 : ρ.getBack 5 = some b_d1_m0)
    (hb6 : ρ.getBack 6 = some b_d2_m1)
    (hb7 : ρ.getBack 7 = some b_d2_p0)
    (hb8 : ρ.getBack 8 = some b_d2_m0) :
    let dflt := LLBCSharp.defaultDataVal (toSymbolicTy τ)
    let dfltG := LLBCSharp.defaultDataVal (toSymbolicTy (.adt (mutexGuardSpec 0 τ)))
    synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
      (fun _ => τ) svgNode6.2.2.2
      [synthStateRelGenITree false (fun _ => 0) swapViaGuardsGenDecl.tyParams (fun _ => τ)
        svg_rel_exit_to_pre
        (fun ρ' =>
          ITree.bind (match ρ'.getVar (.prog "ret") with | some dv => .ret dv | none => ITree.ub)
            fun _ => ITree.ret (Sum.inl (LLBC.DataVal.lit .unit, ([] : List (LLBCSharp.BackClosure SpecE))) : LLBCSharp.FnOutcome SpecE))]
      ρ =
      ITree.bind (ITree.later (f_swap [dp1, dp2])) fun
        | .inl (_, [b_s1, b_s2]) =>
          ITree.bind (b_s1 []) fun out_s1 =>
            let v_s1 := out_s1[0]?.getD dflt
            ITree.bind (b_s2 []) fun out_s2 =>
              let v_s2 := out_s2[0]?.getD dflt
              ITree.bind (b_d1_m1 [v_s1]) fun out_d1 =>
                let dg1' := out_d1[0]?.getD dfltG
                ITree.bind (b_d2_m1 [v_s2]) fun out_d2 =>
                  let dg2' := out_d2[0]?.getD dfltG
                  ITree.bind (ITree.later (f_drop [dg1'])) (fun
                    | .inl _ =>
                      ITree.bind (ITree.later (f_drop [dg2'])) (fun
                        | .inl _ =>
                          ITree.bind (b_d1_p0 []) fun _ =>
                            ITree.bind (b_d1_m0 []) fun _ =>
                              ITree.bind (b_d2_p0 []) fun _ =>
                                ITree.bind (b_d2_m0 []) fun _ =>
                                  ITree.ret (.inl (.lit .unit, []))
                        | .inr _ => ITree.ub)
                    | .inr _ => ITree.ub)
        | _ => ITree.ub := by
  intro dflt dfltG
  rw [svg_step7_eval τ hnb externs hsvg_swap hf_swap dp1 dp2 _ hp1_var hp2_var]
  apply congrArg (ITree.bind (ITree.later (f_swap [dp1, dp2])))
  funext out
  rcases out with ⟨du3, backs_s⟩ | _; rotate_left 1; · rfl
  rcases backs_s with _ | ⟨b_s1, _ | ⟨b_s2, _ | _⟩⟩
  · rfl
  · rfl
  · dsimp only
    refine svgSynthFnSem_tail_eq τ hnb ht_hb externs hsvg_drop hf_drop du3
      (fun vals => .ret vals) (fun _ => .ret []) (fun _ => .ret [])
      b_d1_m1 b_d1_p0 b_d1_m0 b_d2_m1 b_d2_p0 b_d2_m0 b_s1 b_s2 _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [LLBCSharp.SemEnv.getVar_setVar, reduceCtorEq, ↓reduceIte]
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb0
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb1
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb2
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb3
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb4
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb5
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb6
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb7
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb8
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  · rfl

private theorem svgSynthFnSem_tail5_eq (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = false)
    (externs : List (ExternFunNested SpecE))
    (hsvg_deref : (svgBaseProg externs).findFun? "guard_deref_mut" =
      some (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub)
    (hsvg_swap : (svgBaseProg externs).findFun? "mem_swap" =
      some (memSwapSigOf τ "mem_swap").toSymbolicStub)
    (hsvg_drop : (svgBaseProg externs).findFun? "guard_drop" =
      some (guardDropSigOf τ "guard_drop").toSymbolicStub)
    {f_deref f_swap f_drop : LLBCSharp.FnSem SpecE}
    (hf_deref : svgExtFnEnv externs "guard_deref_mut" = some f_deref)
    (hf_swap : svgExtFnEnv externs "mem_swap" = some f_swap)
    (hf_drop : svgExtFnEnv externs "guard_drop" = some f_drop)
    (dg2 dp1 : LLBC.DataVal)
    (b_d1_m1 b_d1_p0 b_d1_m0 : LLBCSharp.BackClosure SpecE)
    (ρ : LLBCSharp.SemEnv SpecE)
    (hg2_var : ρ.getVar (.prog "g2") = some dg2)
    (hp1_var : ρ.getVar (.prog "p1") = some dp1)
    (hb0 : ρ.getBack 0 = some (fun vals => .ret vals))
    (hb1 : ρ.getBack 1 = some (fun _ => .ret []))
    (hb2 : ρ.getBack 2 = some (fun _ => .ret []))
    (hb3 : ρ.getBack 3 = some b_d1_m1)
    (hb4 : ρ.getBack 4 = some b_d1_p0)
    (hb5 : ρ.getBack 5 = some b_d1_m0) :
    let dflt := LLBCSharp.defaultDataVal (toSymbolicTy τ)
    let dfltG := LLBCSharp.defaultDataVal (toSymbolicTy (.adt (mutexGuardSpec 0 τ)))
    synthSymEvalStmtGenITree svgReorgHint svgRelHint (svgBaseProg externs) (svgExtFnEnv externs)
      (fun _ => τ) svgNode4.2.2.2
      [synthStateRelGenITree false (fun _ => 0) swapViaGuardsGenDecl.tyParams (fun _ => τ)
        svg_rel_exit_to_pre
        (fun ρ' =>
          ITree.bind (match ρ'.getVar (.prog "ret") with | some dv => .ret dv | none => ITree.ub)
            fun _ => ITree.ret (Sum.inl (LLBC.DataVal.lit .unit, ([] : List (LLBCSharp.BackClosure SpecE))) : LLBCSharp.FnOutcome SpecE))]
      ρ =
      ITree.bind (ITree.later (f_deref [dg2])) fun
        | .inl (dp2, [b_d2_m1, b_d2_p0, b_d2_m0]) =>
          ITree.bind (ITree.later (f_swap [dp1, dp2])) fun
            | .inl (_, [b_s1, b_s2]) =>
              ITree.bind (b_s1 []) fun out_s1 =>
                let v_s1 := out_s1[0]?.getD dflt
                ITree.bind (b_s2 []) fun out_s2 =>
                  let v_s2 := out_s2[0]?.getD dflt
                  ITree.bind (b_d1_m1 [v_s1]) fun out_d1 =>
                    let dg1' := out_d1[0]?.getD dfltG
                    ITree.bind (b_d2_m1 [v_s2]) fun out_d2 =>
                      let dg2' := out_d2[0]?.getD dfltG
                      ITree.bind (ITree.later (f_drop [dg1'])) (fun
                        | .inl _ =>
                          ITree.bind (ITree.later (f_drop [dg2'])) (fun
                            | .inl _ =>
                              ITree.bind (b_d1_p0 []) fun _ =>
                                ITree.bind (b_d1_m0 []) fun _ =>
                                  ITree.bind (b_d2_p0 []) fun _ =>
                                    ITree.bind (b_d2_m0 []) fun _ =>
                                      ITree.ret (.inl (.lit .unit, []))
                            | .inr _ => ITree.ub)
                        | .inr _ => ITree.ub)
            | _ => ITree.ub
        | _ => ITree.ub := by
  intro dflt dfltG
  rw [svg_step5_eval τ externs dg2 _ hg2_var]
  rw [svg_step6_eval τ hnb ht_hb ht_cr externs hsvg_deref hf_deref dg2]
  rotate_left 1
  · simp only [LLBCSharp.SemEnv.getVar_setVar, ↓reduceIte]
  apply congrArg (ITree.bind (ITree.later (f_deref [dg2])))
  funext out
  rcases out with ⟨dp2, backs_d2⟩ | _; rotate_left 1; · rfl
  rcases backs_d2 with _ | ⟨b_d2_m1, _ | ⟨b_d2_p0, _ | ⟨b_d2_m0, _ | _⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · dsimp only
    refine svgSynthFnSem_tail7_eq τ hnb ht_hb externs hsvg_swap hsvg_drop hf_swap hf_drop dp1 dp2
      b_d1_m1 b_d1_p0 b_d1_m0 b_d2_m1 b_d2_p0 b_d2_m0 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [LLBCSharp.SemEnv.getVar_setBack, LLBCSharp.SemEnv.getVar_setVar,
        LLBCSharp.VarKey.prog.injEq, reduceCtorEq, ↓reduceIte, String.reduceEq, hp1_var]
    · simp only [LLBCSharp.SemEnv.getVar_setVar, ↓reduceIte]
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb0
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb1
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb2
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb3
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb4
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      try exact hb5
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  · rfl

theorem svgSynthFnSem_eq (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (ht_cr : ∀ ρ, τ.containsRegion ρ = false)
    (externs : List (ExternFunNested SpecE))
    (hsvg_lock : (svgBaseProg externs).findFun? "mutex_lock" =
      some (mutexLockSigOf τ "mutex_lock").toSymbolicStub)
    (hsvg_deref : (svgBaseProg externs).findFun? "guard_deref_mut" =
      some (guardDerefMutSigOf τ "guard_deref_mut").toSymbolicStub)
    (hsvg_swap : (svgBaseProg externs).findFun? "mem_swap" =
      some (memSwapSigOf τ "mem_swap").toSymbolicStub)
    (hsvg_drop : (svgBaseProg externs).findFun? "guard_drop" =
      some (guardDropSigOf τ "guard_drop").toSymbolicStub)
    {f_lock f_deref f_swap f_drop : LLBCSharp.FnSem SpecE}
    (hf_lock : svgExtFnEnv externs "mutex_lock" = some f_lock)
    (hf_deref : svgExtFnEnv externs "guard_deref_mut" = some f_deref)
    (hf_swap : svgExtFnEnv externs "mem_swap" = some f_swap)
    (hf_drop : svgExtFnEnv externs "guard_drop" = some f_drop)
    (dv1 dv2 : LLBC.DataVal) :
    let dflt := LLBCSharp.defaultDataVal (toSymbolicTy τ)
    let dfltG := LLBCSharp.defaultDataVal (toSymbolicTy (.adt (mutexGuardSpec 0 τ)))
    svgSynthFnSem τ externs [dv1, dv2] =
      ITree.bind (ITree.later (f_lock [dv1])) (fun
        | .inl (dg1, _) =>
          ITree.bind (ITree.later (f_lock [dv2])) (fun
            | .inl (dg2, _) =>
              ITree.bind (ITree.later (f_deref [dg1])) fun
                | .inl (dp1, [b_d1_m1, b_d1_p0, b_d1_m0]) =>
                  ITree.bind (ITree.later (f_deref [dg2])) fun
                    | .inl (dp2, [b_d2_m1, b_d2_p0, b_d2_m0]) =>
                      ITree.bind (ITree.later (f_swap [dp1, dp2])) fun
                        | .inl (_, [b_s1, b_s2]) =>
                          ITree.bind (b_s1 []) fun out_s1 =>
                            let v_s1 := out_s1[0]?.getD dflt
                            ITree.bind (b_s2 []) fun out_s2 =>
                              let v_s2 := out_s2[0]?.getD dflt
                              ITree.bind (b_d1_m1 [v_s1]) fun out_d1 =>
                                let dg1' := out_d1[0]?.getD dfltG
                                ITree.bind (b_d2_m1 [v_s2]) fun out_d2 =>
                                  let dg2' := out_d2[0]?.getD dfltG
                                  ITree.bind (ITree.later (f_drop [dg1'])) (fun
                                    | .inl _ =>
                                      ITree.bind (ITree.later (f_drop [dg2'])) (fun
                                        | .inl _ =>
                                          ITree.bind (b_d1_p0 []) fun _ =>
                                            ITree.bind (b_d1_m0 []) fun _ =>
                                              ITree.bind (b_d2_p0 []) fun _ =>
                                                ITree.bind (b_d2_m0 []) fun _ =>
                                                  ITree.ret (.inl (.lit .unit, []))
                                        | .inr _ => ITree.ub)
                                    | .inr _ => ITree.ub)
                        | _ => ITree.ub
                    | _ => ITree.ub
                | _ => ITree.ub
            | .inr _ => ITree.ub)
        | .inr _ => ITree.ub) := by
  intro dflt dfltG
  rw [svg_init_step1_eq τ hnb externs hsvg_lock hf_lock dv1 dv2]
  apply congrArg (ITree.bind (ITree.later (f_lock [dv1])))
  funext out_l1
  rcases out_l1 with ⟨dg1, _⟩ | _; rotate_left 1; · rfl
  dsimp only
  rw [svg_step2_eval τ hnb externs hsvg_lock hf_lock dv2]
  rotate_left 1
  · simp only [LLBCSharp.SemEnv.getVar_setBack, LLBCSharp.SemEnv.getVar_setVar,
      LLBCSharp.VarKey.prog.injEq, reduceCtorEq, ↓reduceIte, String.reduceEq]
  apply congrArg (ITree.bind (ITree.later (f_lock [dv2])))
  funext out_l2
  rcases out_l2 with ⟨dg2, _⟩ | _; rotate_left 1; · rfl
  dsimp only
  rw [svg_step3_eval τ externs dg1]
  rotate_left 1
  · simp only [LLBCSharp.SemEnv.getVar_setBack, LLBCSharp.SemEnv.getVar_setVar,
      LLBCSharp.VarKey.prog.injEq, reduceCtorEq, ↓reduceIte, String.reduceEq]
  rw [svg_step4_eval τ hnb ht_hb ht_cr externs hsvg_deref hf_deref dg1]
  rotate_left 1
  · simp only [LLBCSharp.SemEnv.getVar_setVar, ↓reduceIte]
  apply congrArg (ITree.bind (ITree.later (f_deref [dg1])))
  funext out_d1
  rcases out_d1 with ⟨dp1, backs_d1⟩ | _; rotate_left 1; · rfl
  rcases backs_d1 with _ | ⟨b_d1_m1, _ | ⟨b_d1_p0, _ | ⟨b_d1_m0, _ | _⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · dsimp only
    refine svgSynthFnSem_tail5_eq τ hnb ht_hb ht_cr externs hsvg_deref hsvg_swap hsvg_drop
      hf_deref hf_swap hf_drop dg2 dp1 b_d1_m1 b_d1_p0 b_d1_m0 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [LLBCSharp.SemEnv.getVar_setBack, LLBCSharp.SemEnv.getVar_setVar,
        LLBCSharp.VarKey.prog.injEq, reduceCtorEq, ↓reduceIte, String.reduceEq]
    · simp only [LLBCSharp.SemEnv.getVar_setVar, ↓reduceIte]
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
    · simp only [LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack]
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
  · rfl

end SynthITreeEq

end LeanDev.LLBC.GenericSafe
