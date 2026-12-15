import LeanDev.LLBCSharp.Generic.SubstTop
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.GenericSafeAdequacyPure

/-!
# Closed Unconditional End-to-End `PL.Iris` Adequacy for 7 Pure Generic Callers (`Examples/GenericSafeInstPure.lean`)

Instantiates the 7 non-`id_mut_int` Pure (`Int` / `&'2 mut Int`) adequacy theorems from
`Examples/GenericSafeAdequacyPure.lean` directly from the single-pass generic borrow-check
derivations (`idGenDeriv`, `swapGenDeriv`, `chooseGenDeriv`, `fMut2GenDeriv`) via
`borrowChecksSafeNested_of_genDeriv_flat_with` (4 flat instances) and
`borrowChecksSafeNested_of_genDeriv_dag_with` (3 Stage 2b DAG instances), yielding 7 closed,
unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck` theorems with zero open hypotheses.
-/

namespace LeanDev.LLBC.GenericSafe

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.GenericSafeExterns
open LeanDev.LLBC.GenericSafeCallers
open LeanDev.LLBC.GenericSafeAdequacyPure
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Generic `FunDecl{Flat,Dag}SubstWF` & `GenDeriv` Instantiation Helpers -/

private theorem mem_of_list_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β}
    {l : List (α × β)} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.lookup] at h
    split at h
    · rename_i hbeq
      simp only [Option.some.injEq] at h
      subst h
      have := beq_iff_eq.mp hbeq
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem length_ge_two_of_mem_ne {α : Type} {a b : α} {l : List α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : 2 ≤ l.length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with h | hb'
      · exact absurd h.symm hne
      · have := List.length_pos_of_mem hb'; simp; omega
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have := List.length_pos_of_mem ha'; simp; omega
      · have := ih ha' hb'; simp; omega

private theorem concrete_subst_validSubstLoan {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {ℓ : LLBC.Loan}
    (hl : Ω.containsLoanMut ℓ = true := by decide)
    (h1 : Ω.env.all (fun p => decide (p.2.countBorrowMut ℓ ≤ 1)) = true := by decide)
    (h2 : (Ω.env.filter (fun p => p.2.containsBorrowMut ℓ)).length ≤ 1 := by decide)
    (h3 : Ω.absCountBorrowMut ℓ = 0 := by decide)
    (hls : Ω.containsLoanShr ℓ = false := by decide)
    (hbs : Ω.containsBorrowShrRes ℓ = false := by decide)
    (hnodup : (Ω.env.map Prod.fst).Nodup := by decide)
    (her : Ω.abs.all (fun A => !A.isErased tps θ ||
      (A.vals.isEmpty && A.projs.all fun p => (substGAbsProj? tps θ p).isNone)) = true := by decide)
    (hnoShrRec : (Ω.env.all (fun p => !p.2.containsLoanShrRec ℓ) &&
      Ω.abs.all (fun A => A.vals.all (fun v => !v.containsLoanShrRec ℓ))) = true := by decide) :
    (substGStateWith false (fun _ => 0) tps θ Ω).ValidSubstLoan ℓ := by
  have hvalid : Ω.ValidSubstLoan ℓ := by
    left
    refine ⟨hl, ⟨?_, ?_, by omega, ?_⟩, hls, hbs⟩
    · intro id v hlook
      have hmem := mem_of_list_lookup hlook
      rw [List.all_eq_true] at h1
      simpa [decide_eq_true_eq] using h1 (id, v) hmem
    · intro id₁ id₂ v₁ v₂ hne hl₁ hl₂ hb₁
      cases hb₂ : v₂.containsBorrowMut ℓ with
      | false => rfl
      | true =>
        have hm₁ : (id₁, v₁) ∈ Ω.env.filter (fun p => p.2.containsBorrowMut ℓ) :=
          List.mem_filter.mpr ⟨mem_of_list_lookup hl₁, hb₁⟩
        have hm₂ : (id₂, v₂) ∈ Ω.env.filter (fun p => p.2.containsBorrowMut ℓ) :=
          List.mem_filter.mpr ⟨mem_of_list_lookup hl₂, hb₂⟩
        have hge := length_ge_two_of_mem_ne hm₁ hm₂ (fun h => hne (congrArg Prod.fst h))
        omega
    · rintro ⟨_, hlt⟩; omega
  have her' : ErasedAbsEmptyVals tps θ Ω := by
    intro A hA hAe
    rw [List.all_eq_true] at her
    have hA' := her A hA
    simp only [hAe, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff,
      List.all_eq_true, Option.isNone_iff_eq_none] at hA'
    exact hA'
  simp only [Bool.and_eq_true] at hnoShrRec
  exact substGStateWith_validSubstLoan false (fun _ => 0) tps θ hnodup her' hvalid
    (fun h => by cases h) (fun _ => Or.inl hnoShrRec)

private theorem borrowChecksSafeNested_of_no_calls {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv₀ fnEnv₁ : FnEnv E} {fd : LLBCSharp.FunDecl}
    {fSem : FnSem E} (hno : fd.body.calledFuns = [])
    (hbc : BorrowChecksSafeNested prog fnEnv₀ fd fSem) :
    BorrowChecksSafeNested prog fnEnv₁ fd fSem := by
  have hcalls : ∀ fn, fd.body.callsFun? fn = true → fnEnv₁ fn = fnEnv₀ fn := by
    intro fn hc
    have hmem : fn ∈ fd.body.calledFuns := fd.body.callsFun?_mem_calledFuns fn hc
    rw [hno] at hmem
    cases hmem
  rcases hbc with hflat | hnest | ⟨hns, hdag⟩
  · exact .inl (BorrowChecksSem.congr_fnEnv hcalls hflat)
  · exact .inr (.inl (BorrowChecksSemNested.congr_fnEnv hcalls hnest))
  · exact .inr (.inr ⟨hns, BorrowChecksSemDag.congr_fnEnv hcalls hdag⟩)

private theorem flatSubstWF_single_tp0 {gfd : GFunDecl} {θ : TySubst}
    (outs : List LLBC.RegionVar)
    (htps : gfd.tyParams = [{ id := 0, implicitRegion := some 10, outlivesRegions := outs }])
    (hval : validTySubstBool gfd.tyParams gfd.regions θ = true)
    (hflat : SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ 0)) = true)
    (h1 : (∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true) ∧
      tvarIn gfd.tyParams gfd.retTy = true ∧
      (∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true) ∧
      explicitRegsIn gfd.regions gfd.retTy = true ∧
      (∀ p ∈ gfd.params, noMutAroundBorrows gfd.tyParams θ p.2 = true) ∧
      noMutAroundBorrows gfd.tyParams θ gfd.retTy = true ∧
      (∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true) ∧
      adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true ∧
      gfd.outlives = [])
    (hnotin : 10 ∉ gfd.regions)
    (hout_tp : (LLBCSharp.toSymbolicTy (θ 0)).hasBorrows = true → outs = [])
    (hs1 : gfd.regions.contains LLBCSharp.staticRegion = false := by decide)
    (hs2 : gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true := by decide)
    (hs3 : ∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true := by decide)
    (hs4 : ∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true := by decide)
    (hs5 : gfd.retTy.staticShapeOkOf gfd.tyParams = true := by decide)
    (hs6 : gfd.body.staticShapeOkOf gfd.tyParams = true := by decide) :
    FunDeclFlatSubstWF gfd θ := by
  refine ⟨validTySubstBool_sound hval, by simp [htps], ?_, ?_, ?_, ?_, ?_,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2, ?_,
    hs1, hs2, hs3, hs4, hs5, hs6⟩
  · intro tp htp _; rw [htps, List.mem_singleton] at htp; subst htp; exact ⟨10, rfl⟩
  · intro tp htp hnb; rw [htps, List.mem_singleton] at htp; subst htp; cases hnb
  · intro tp htp r_tp hr; rw [htps, List.mem_singleton] at htp; subst htp
    simp only [Option.some.injEq] at hr; subst hr; exact hnotin
  · intro tp htp tp' htp' hne; rw [htps, List.mem_singleton] at htp htp'
    subst htp; subst htp'; exact absurd rfl hne
  · intro tp htp _; rw [htps, List.mem_singleton] at htp; subst htp; exact hflat
  · intro tp htp _ hbor; rw [htps, List.mem_singleton] at htp; subst htp; exact hout_tp hbor

private theorem dagSubstWF_single_tp0 {gfd : GFunDecl} {θ : TySubst}
    (outs : List LLBC.RegionVar)
    (htps : gfd.tyParams = [{ id := 0, implicitRegion := some 10, outlivesRegions := outs }])
    (hval : validTySubstBool gfd.tyParams gfd.regions θ = true)
    (h1 : (∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true) ∧
      tvarIn gfd.tyParams gfd.retTy = true ∧
      (∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true) ∧
      explicitRegsIn gfd.regions gfd.retTy = true ∧
      (∀ p ∈ gfd.params, SubstInitFinalDag.gtyDagShapeOk gfd.tyParams p.2 = true) ∧
      SubstInitFinalDag.gtyDagShapeOk gfd.tyParams gfd.retTy = true ∧
      (∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true) ∧
      adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true ∧
      SubstInitFinalDag.explicitNotNestedInMut gfd = true ∧
      (∀ p ∈ gfd.params, SubstInitFinalDag.tvarSymProjOk gfd.tyParams θ p.2 = true) ∧
      SubstInitFinalDag.tvarSymProjOk gfd.tyParams θ gfd.retTy = true ∧
      gfd.outlives = [])
    (hnotin : 10 ∉ gfd.regions)
    (hout_dag : (LLBCSharp.toSymbolicTy (θ 0)).hasBorrows = true →
      ∀ rs ∈ outs, rs ∈ gfd.outerRegionsOfImplicit 10)
    (hdag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []) ∧
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true ∧
      (fd.hasNonStaticMutSignature = false → fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) ∧
      fd.isStage1bNested2Sig = false)
    (hs1 : gfd.regions.contains LLBCSharp.staticRegion = false := by decide)
    (hs2 : gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true := by decide)
    (hs3 : ∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true := by decide)
    (hs4 : ∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true := by decide)
    (hs5 : gfd.retTy.staticShapeOkOf gfd.tyParams = true := by decide)
    (hs6 : gfd.body.staticShapeOkOf gfd.tyParams = true := by decide) :
    FunDeclDagSubstWF gfd θ := by
  refine ⟨validTySubstBool_sound hval, by simp [htps], ?_, ?_, ?_, ?_,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2,
    ?_, ?_, hdag.1, hdag.2.1, hdag.2.2.1, hdag.2.2.2,
    hs1, hs2, hs3, hs4, hs5, hs6⟩
  · intro tp htp _; rw [htps, List.mem_singleton] at htp; subst htp; exact ⟨10, rfl⟩
  · intro tp htp hnb; rw [htps, List.mem_singleton] at htp; subst htp; cases hnb
  · intro tp htp r_tp hr; rw [htps, List.mem_singleton] at htp; subst htp
    simp only [Option.some.injEq] at hr; subst hr; exact hnotin
  · intro tp htp tp' htp' hne; rw [htps, List.mem_singleton] at htp htp'
    subst htp; subst htp'; exact absurd rfl hne
  · intro tp htp _ r_tp hr hbor rs hrs; rw [htps, List.mem_singleton] at htp; subst htp
    simp only [Option.some.injEq] at hr; subst hr; exact hout_dag hbor rs hrs
  · intro tp htp hnb; rw [htps, List.mem_singleton] at htp; subst htp; cases hnb

/-! ### Instantiation 1: `id_int` (`idGenDeriv`, `θ_int`) -/

private theorem id_flat_wf (θ : TySubst)
    (hval : validTySubstBool idGenDecl.tyParams idGenDecl.regions θ = true)
    (hflat : SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ 0)) = true)
    (hnm_p : ∀ p ∈ idGenDecl.params, noMutAroundBorrows idGenDecl.tyParams θ p.2 = true)
    (hnm_r : noMutAroundBorrows idGenDecl.tyParams θ idGenDecl.retTy = true) :
    FunDeclFlatSubstWF idGenDecl θ :=
  flatSubstWF_single_tp0 [] rfl hval hflat
    ⟨by decide, by decide, by decide, by decide, hnm_p, hnm_r, by decide, by decide, rfl⟩
    (by decide) (fun _ => rfl)

private theorem id_eval_valid (prog : LLBCSharp.Prog) (θ : TySubst) :
    symEvalStmtGen_valid (fun _ _ => none) (fun _ _ => none)
      prog idGenDecl.regions θ idGenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, idGenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

private theorem id_exit_valid (θ : TySubst)
    (habs : ∀ A_c,
      (substGStateWith false (fun _ => 0) idGenDecl.tyParams θ
        ((id_Ω_exit.eraseIdent (.unnamed 0)).substSymB 2 0)).findAbs? 1 = some A_c →
      A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup) :
    GenDerivFlatExitValid idFinalHint θ idGenDeriv.hinitOf idGenDeriv.hexitOf := by
  intro p hp hret
  simp only [GenDeriv.SOf, GenDeriv.hinitOf, idGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet]
  rw [pickFinal_some idFinalHint_exit]
  dsimp only [finalSymRelOf, idFinal, SubstInitFinal.finalMainImpIdsOf,
    SubstInitFinal.initMainImpIdsOf]
  refine ⟨rfl, ?_⟩
  dsimp only [StateRelGen.validForConcrete]
  repeat' constructor
  all_goals first
    | exact habs
    | exact fun (h : false = true) => Bool.noConfusion h
    | (intro _ h; simp at h)

noncomputable def idSem (θ : TySubst) (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none) prog fnEnv θ idGenDeriv idFinalHint

private theorem idInt_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv idIntSafeDecl.toSymbolicFunDecl (idSem θ_int prog fnEnv) := by
  have hwf : FunDeclFlatSubstWF idGenDecl θ_int :=
    id_flat_wf θ_int (by decide) (by decide) (by decide) (by decide)
  have habs : ∀ A_c,
      (substGStateWith false (fun _ => 0) idGenDecl.tyParams θ_int
        ((id_Ω_exit.eraseIdent (.unnamed 0)).substSymB 2 0)).findAbs? 1 = some A_c →
      A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup := by
    intro A_c hA; conv at hA => lhs; whnf
    cases hA
  exact borrowChecksSafeNested_of_genDeriv_flat_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv θ_int hwf idGenDeriv idFinalHint
    (id_eval_valid prog θ_int) (id_exit_valid θ_int habs)

noncomputable def f_sem_id_int : FnSem EmptyE :=
  idSem θ_int [] (fun _ => none)

theorem id_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_int" [])
      (initPLProgRtState (mainIdIntLinkedProg f_sem_id_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine mainIdInt_adequate f_sem_id_int (idInt_borrowChecksSafeNested _ _) (fun [_] v => ?_)
  istart
  unfold wpPure f_sem_id_int idSem synthGenFnSemFlat
  conv => arg 2; arg 3; congr; · whnf
  step_wp_itree

/-! ### Instantiation 2: `id_mut_int` lives in `Examples/GenericSafeInstIdMut.lean` -/

/-! ### Instantiation 3 & 4: `swap_int` (Flat) & `swap_mut_int` (DAG) (`swapGenDeriv`) -/

private theorem swap_eval_valid (prog : LLBCSharp.Prog) (θ : TySubst) :
    symEvalStmtGen_valid (fun _ _ => none) (fun _ _ => none)
      prog swapGenDecl.regions θ swapGenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, swapGenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

noncomputable def swapSemFlat (θ : TySubst) (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    FnSem EmptyE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none) prog fnEnv θ swapGenDeriv swapFinalHint

private theorem swapInt_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv swapIntSafeDecl.toSymbolicFunDecl
      (swapSemFlat θ_int prog fnEnv) := by
  have hwf : FunDeclFlatSubstWF swapGenDecl θ_int :=
    flatSubstWF_single_tp0 (gfd := swapGenDecl) [0] (by decide) (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
      (by decide) (fun h => by cases h)
  refine borrowChecksSafeNested_of_genDeriv_flat_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv θ_int hwf swapGenDeriv swapFinalHint
    (swap_eval_valid prog θ_int) ?_
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, swapGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [swapFinalHint_exit]
  refine ⟨rfl, ?_⟩
  dsimp only [StateRelGen.validForConcrete]
  repeat' apply And.intro
  all_goals first
    | exact trivial
    | (intro h; exact False.elim (Bool.false_ne_true h))
    | exact concrete_subst_validSubstLoan
    | (intro A_c hA; (conv at hA => lhs; whnf); first | (cases hA; done) | (cases hA; decide; done))
    | exact fun (h : false = true) => Bool.noConfusion h
    | (intro _ h; simp at h)
    | ((conv => whnf); decide)

noncomputable def f_sem_swap_int : FnSem EmptyE :=
  swapSemFlat θ_int [] (fun _ => none)

theorem swap_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_int" [])
      (initPLProgRtState (mainSwapIntLinkedProg f_sem_swap_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 100)]) := by
  refine mainSwapInt_adequate f_sem_swap_int (swapInt_borrowChecksSafeNested _ _)
    (fun [_] vx vy => ?_)
  istart
  unfold wpPure f_sem_swap_int swapSemFlat synthGenFnSemFlat
  conv => arg 2; arg 3; congr; · whnf
  step_wp_itree
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _
    isplitl []
    · ipureintro; rfl
    · iintro %wx %wy
      step_wp_itree

noncomputable def swapSemDag (θ : TySubst) (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    FnSem EmptyE :=
  synthGenFnSemDag (fun _ _ => none) (fun _ _ => none) prog fnEnv θ swapGenDeriv swapFinalHint

private theorem swapMutInt_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv swapMutIntSafeDecl.toSymbolicFunDecl
      (swapSemDag (θ_mutInt 2) prog fnEnv) := by
  have hwf : FunDeclDagSubstWF swapGenDecl (θ_mutInt 2) :=
    dagSubstWF_single_tp0 (gfd := swapGenDecl) [0] (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv (θ_mutInt 2) hwf swapGenDeriv swapFinalHint
    (swap_eval_valid prog (θ_mutInt 2)) ?_
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, swapGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [swapFinalHint_exit]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only [StateRelGen.validForConcrete]
    repeat' apply And.intro
    all_goals first
      | exact trivial
      | (intro h; exact False.elim (Bool.false_ne_true h))
      | exact concrete_subst_validSubstLoan
      | (intro A_c hA; (conv at hA => lhs; whnf); first | (cases hA; done) | (cases hA; decide; done))
      | exact fun (h : false = true) => Bool.noConfusion h
      | (intro _ h; simp at h)
      | ((conv => whnf); decide)
  · intro q hq c hc hne l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ swapGenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [] at hl; cases hl
  · intro q hq l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ swapGenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [] at hl; cases hl
  · intro c hc
    have hce : c = 2 :=
      (by decide : ∀ x ∈ (substGFunDecl (θ_mutInt 2) swapGenDecl).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2) c hc
    subst hce
    rfl

noncomputable def f_sem_swap_mut_int : FnSem EmptyE :=
  swapSemDag (θ_mutInt 2) [] (fun _ => none)

theorem swap_mut_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mut_int" [])
      (initPLProgRtState (mainSwapMutIntLinkedProg f_sem_swap_mut_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 100)]) := by
  refine mainSwapMutInt_adequate f_sem_swap_mut_int (swapMutInt_borrowChecksSafeNested _ _)
    (fun [_] vx vy => ?_)
  istart
  unfold wpPure f_sem_swap_mut_int swapSemDag synthGenFnSemDag
  conv => arg 2; arg 3; congr; · whnf
  step_wp_itree
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %u₀ %u₁; step_wp_itree
      · isplitl []
        · iintro %p₀ %p₁ %c₀ %c₁; step_wp_itree
        · iintro %wx %wy; step_wp_itree

/-! ### Instantiation 5 & 6: `f_mut2_int` (Flat) & `f_mut2_mut_int` (DAG) (`fMut2GenDeriv`) -/

private theorem fMut2_eval_valid (prog : LLBCSharp.Prog) (θ : TySubst) :
    symEvalStmtGen_valid (fun _ _ => none) (fun _ _ => none)
      prog fMut2GenDecl.regions θ fMut2GenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, fMut2GenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

noncomputable def fMut2SemFlat (θ : TySubst) (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    FnSem EmptyE :=
  synthGenFnSemFlat (fun _ _ => none) (fun _ _ => none) prog fnEnv θ fMut2GenDeriv fMut2FinalHint

private theorem fMut2Int_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv fMut2IntSafeDecl.toSymbolicFunDecl
      (fMut2SemFlat θ_int prog fnEnv) := by
  have hwf : FunDeclFlatSubstWF fMut2GenDecl θ_int :=
    flatSubstWF_single_tp0 (gfd := fMut2GenDecl) [0, 1] (by decide) (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
      (by decide) (fun h => by cases h)
  refine borrowChecksSafeNested_of_genDeriv_flat_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv θ_int hwf fMut2GenDeriv fMut2FinalHint
    (fMut2_eval_valid prog θ_int) ?_
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, fMut2GenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [fMut2FinalHint_exit]
  refine ⟨rfl, ?_⟩
  dsimp only [StateRelGen.validForConcrete]
  repeat' apply And.intro
  all_goals first
    | exact trivial
    | (intro h; exact False.elim (Bool.false_ne_true h))
    | exact concrete_subst_validSubstLoan
    | (intro A_c hA; (conv at hA => lhs; whnf); first | (cases hA; done) | (cases hA; decide; done))
    | exact fun (h : false = true) => Bool.noConfusion h
    | (intro _ h; simp at h)
    | ((conv => whnf); decide)

noncomputable def f_sem_fmut2_int : FnSem EmptyE :=
  fMut2SemFlat θ_int [] (fun _ => none)

theorem f_mut2_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_int" [])
      (initPLProgRtState (mainFMut2IntLinkedProg f_sem_fmut2_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) := by
  refine mainFMut2Int_adequate f_sem_fmut2_int (fMut2Int_borrowChecksSafeNested _ _)
    (fun [_] vx vy => ?_)
  istart
  unfold wpPure f_sem_fmut2_int fMut2SemFlat synthGenFnSemFlat
  conv => arg 2; arg 3; congr; · whnf
  step_wp_itree
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %wx; step_wp_itree
      · iintro %wy; step_wp_itree

noncomputable def fMut2SemDag (θ : TySubst) (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    FnSem EmptyE :=
  synthGenFnSemDag (fun _ _ => none) (fun _ _ => none) prog fnEnv θ fMut2GenDeriv fMut2FinalHint

private theorem fMut2MutInt_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv fMut2MutIntSafeDecl.toSymbolicFunDecl
      (fMut2SemDag (θ_mutInt 2) prog fnEnv) := by
  have hwf : FunDeclDagSubstWF fMut2GenDecl (θ_mutInt 2) :=
    dagSubstWF_single_tp0 (gfd := fMut2GenDecl) [0, 1] (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv (θ_mutInt 2) hwf fMut2GenDeriv fMut2FinalHint
    (fMut2_eval_valid prog (θ_mutInt 2)) ?_
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, fMut2GenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [fMut2FinalHint_exit]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · dsimp only [StateRelGen.validForConcrete]
    repeat' apply And.intro
    all_goals first
      | exact trivial
      | (intro h; exact False.elim (Bool.false_ne_true h))
      | exact concrete_subst_validSubstLoan
      | (intro A_c hA; (conv at hA => lhs; whnf); first | (cases hA; done) | (cases hA; decide; done))
      | exact fun (h : false = true) => Bool.noConfusion h
      | (intro _ h; simp at h)
      | ((conv => whnf); decide)
  · intro q hq c hc hne l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ fMut2GenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [] at hl; cases hl
  · intro q hq l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ fMut2GenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [] at hl; cases hl
  · intro c hc
    have hce : c = 2 :=
      (by decide : ∀ x ∈ (substGFunDecl (θ_mutInt 2) fMut2GenDecl).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2) c hc
    subst hce
    rfl

noncomputable def f_sem_fmut2_mut_int : FnSem EmptyE :=
  fMut2SemDag (θ_mutInt 2) [] (fun _ => none)

theorem f_mut2_mut_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_mut_int" [])
      (initPLProgRtState (mainFMut2MutIntLinkedProg f_sem_fmut2_mut_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) := by
  refine mainFMut2MutInt_adequate f_sem_fmut2_mut_int (fMut2MutInt_borrowChecksSafeNested _ _)
    (fun [_] vx vy => ?_)
  istart
  unfold wpPure f_sem_fmut2_mut_int fMut2SemDag synthGenFnSemDag
  conv => arg 2; arg 3; congr; · whnf
  step_wp_itree
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _, _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %wx; step_wp_itree
      · isplitl []
        · iintro %wy; step_wp_itree
        · isplitl []
          · iintro %p₀ %p₁ %c₀ %c₁; step_wp_itree
          · iintro %wx %wy; step_wp_itree

/-! ### Instantiation 7 & 8: `choose_int` (Flat) & `choose_mut_int` (DAG) (`chooseGenDeriv`) -/

@[simp] private theorem pickRelBranch_cons_hit {tps : List TyParamDecl} {relHint : RelHint tps}
    {p q : LLBCSharp.Outcome × GState} {qs : List (LLBCSharp.Outcome × GState)}
    (heq : p.1 = q.1) {h : StateRelGen tps p.2 q.2} (hopt : relHint p.2 q.2 = some h)
    (hex : ∃ q' ∈ q :: qs, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2)) :
    pickRelBranch relHint hex = ⟨⟨0, Nat.succ_pos _⟩, ⟨heq⟩, h⟩ :=
  pickRelBranch_of_find_some (findRelIdx?_cons_hit heq hopt) hex

private theorem validForConcrete_pickRelBranch_cons_hit {tps : List TyParamDecl}
    {relHint : RelHint tps} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    {o₀ o₁ : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState} {qs : List (LLBCSharp.Outcome × GState)}
    {h : StateRelGen tps Ω₀ Ω₁} (hopt : relHint Ω₀ Ω₁ = some h)
    (hp : p = (o₀, Ω₀)) (hS : S = (o₁, Ω₁) :: qs) (heq : o₀ = o₁)
    (hex : ∃ q' ∈ S, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2))
    (hvalid : h.validForConcrete false (fun _ => 0) tps fnRegs θ) :
    (pickRelBranch relHint hex).2.2.validForConcrete false (fun _ => 0) tps fnRegs θ := by
  subst hp; subst hS; subst heq
  let w := pickRelBranch relHint hex
  have hw : w = ⟨⟨0, Nat.succ_pos _⟩, ⟨rfl⟩, h⟩ :=
    pickRelBranch_cons_hit (p := (_, Ω₀)) (q := (_, Ω₁)) rfl hopt hex
  change w.2.2.validForConcrete false (fun _ => 0) tps fnRegs θ
  generalize hw' : w = w' at hw
  subst hw
  exact hvalid

@[simp] private theorem pickRelBack_cons_hit {tps : List TyParamDecl} {relHint : RelHint tps}
    {p q : LLBCSharp.Outcome × GState} {ps : List (LLBCSharp.Outcome × GState)}
    (heq : p.1 = q.1) {h : StateRelGen tps p.2 q.2} (hopt : relHint p.2 q.2 = some h)
    (hex : ∃ p' ∈ p :: ps, p'.1 = q.1 ∧ Nonempty (StateRelGen tps p'.2 q.2)) :
    pickRelBack relHint hex = ⟨p, ⟨List.mem_cons_self⟩, ⟨heq⟩, h⟩ := by
  dsimp only [pickRelBack]
  have hf : findRelBack? relHint q (p :: ps) = some ⟨p, ⟨heq⟩, h⟩ := by
    simp [findRelBack?, heq, hopt]
  split
  · next res heq' => rw [hf] at heq'; injection heq' with h0; cases h0; rfl
  · next heq' => rw [hf] at heq'; cases heq'

local macro "solve_rel_valid" : tactic =>
  `(tactic| (
    try dsimp only [StateRelGen.validForConcrete]
    repeat' apply And.intro
    all_goals first
      | exact trivial
      | (intro h; exact False.elim (Bool.false_ne_true h))
      | exact concrete_subst_validSubstLoan
      | (intro A_c hA; (conv at hA => lhs; whnf); first | (cases hA; done) | (cases hA; decide; done))
      | exact fun (h : false = true) => Bool.noConfusion h
      | (intro _ h; simp at h)
      | rfl
      | ((conv => whnf); decide)))

private theorem no_pending_splitPending_mutInt (R : List LLBC.RegionVar)
    (ℓ' : LLBC.Loan) (τ' : LLBCSharp.Ty) (R' : List LLBC.RegionVar) :
    AbsProj.pendingProjBorrows ℓ' τ' R' ∉
      (splitPendingByTyDag R
        (substGVal (θ_mutInt 2) (GVal.symB 7 (.tvar 0)))
        (substGTySym (θ_mutInt 2) (.tvar 0))).snd.snd := by
  intro h
  have h1 : substGVal (θ_mutInt 2) (GVal.symB 7 (.tvar 0)) = .symB 7 (.refMut 2 .int) := rfl
  have h2 : substGTySym (θ_mutInt 2) (.tvar 0) = .refMut 2 .int := rfl
  rw [h1, h2] at h
  simp only [splitPendingByTyDag] at h
  split at h <;> simp at h

private theorem choose_eval_valid_int (prog : LLBCSharp.Prog) :
    symEvalStmtGen_valid (fun _ _ => none) chooseRelHint
      prog chooseGenDecl.regions θ_int chooseGenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, chooseGenDeriv]
  repeat' apply And.intro
  all_goals first
    | rfl
    | trivial
    | (intro h; exact False.elim (Bool.false_ne_true h))
    | ((conv => whnf); decide)
    | (intro id v hlook
       have hmem := mem_of_list_lookup (k := id) (v := v) (l := choose_Ω₀.env) hlook
       first
       | exact (by decide : ∀ p ∈ choose_Ω₀.env, GVal.noSymB 5 p.2 = true) _ hmem
       | exact (by decide : ∀ p ∈ choose_Ω₀.env,
           GVal.symSizeMatches false (fun _ => 0) θ_int 5 (GVal.lit (.bool true)) p.2 = true) _ hmem
       | exact (by decide : ∀ p ∈ choose_Ω₀.env,
           GVal.symSizeMatches false (fun _ => 0) θ_int 5 (GVal.lit (.bool false)) p.2 = true) _ hmem)
    | (intro (i : Nat) hi
       rcases i with _ | _ | i
       · first
         | (exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
         | (refine validForConcrete_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_t rfl rfl rfl _ ?_; solve_rel_valid)
         | (refine validForConcrete_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_t_sub rfl rfl rfl _ ?_; solve_rel_valid)
         | (refine validForConcrete_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_f_sub rfl rfl rfl _ ?_; solve_rel_valid)
       · first
         | (exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
         | (refine validForConcrete_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_f rfl rfl rfl _ ?_; solve_rel_valid)
       · exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
    | (intro (q : LLBCSharp.Outcome × GState) hq
       have hq_eq : q = _ := List.mem_singleton.mp hq
       subst hq_eq
       dsimp only [pickRelBack]
       split
       · next res hfind =>
         dsimp only [findRelBack?, chooseRelHint] at hfind
         (conv at hfind => lhs; whnf)
         injection hfind with hres; cases hres
         solve_rel_valid
       · next hfind =>
         exfalso; revert hfind
         dsimp only [findRelBack?, chooseRelHint]
         (conv => arg 1; lhs; whnf)
         intro h; cases h)

noncomputable def chooseSemFlat (θ : TySubst) (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    FnSem EmptyE :=
  synthGenFnSemFlat (fun _ _ => none) chooseRelHint prog fnEnv θ chooseGenDeriv chooseFinalHint

private theorem chooseInt_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv chooseIntSafeDecl.toSymbolicFunDecl
      (chooseSemFlat θ_int prog fnEnv) := by
  have hwf : FunDeclFlatSubstWF chooseGenDecl θ_int :=
    flatSubstWF_single_tp0 (gfd := chooseGenDecl) [0] (by decide) (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
      (by decide) (fun h => by cases h)
  refine borrowChecksSafeNested_of_genDeriv_flat_with (fun _ _ => none) chooseRelHint
    prog fnEnv θ_int hwf chooseGenDeriv chooseFinalHint
    (choose_eval_valid_int prog) ?_
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, chooseGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [chooseFinalHint_exit]
  refine ⟨rfl, ?_⟩
  solve_rel_valid

noncomputable def f_sem_choose_int : FnSem EmptyE :=
  chooseSemFlat θ_int [] (fun _ => none)

theorem choose_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_int" [])
      (initPLProgRtState (mainChooseIntLinkedProg f_sem_choose_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) := by
  refine mainChooseInt_adequate f_sem_choose_int (chooseInt_borrowChecksSafeNested _ _)
    (fun [_] vx vy => ?_)
  istart
  unfold wpPure f_sem_choose_int chooseSemFlat synthGenFnSemFlat
  conv => arg 2; arg 3; congr; · whnf
  step_wp_itree
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _
    isplitl []
    · ipureintro; rfl
    · iintro %w; step_wp_itree

private theorem choose_eval_valid_mutInt (prog : LLBCSharp.Prog) :
    symEvalStmtGen_valid (fun _ _ => none) chooseRelHint
      prog chooseGenDecl.regions (θ_mutInt 2) chooseGenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, chooseGenDeriv]
  repeat' apply And.intro
  all_goals first
    | rfl
    | trivial
    | (intro _
       dsimp only [ReorgGen.splitPendingValid]
       repeat' apply And.intro
       all_goals first
         | rfl
         | decide
         | (intro t ht; simp only [List.mem_singleton] at ht; subst ht
            first | decide | (refine ⟨_, rfl, rfl, rfl, ?_⟩; decide))
         | (intro B hB p hp ⟨hp1, hlo⟩
            rcases hlo with hlo | ⟨t, ht, ℓ', τ', R', hmem, hlo⟩
            · revert B hB p hp hp1 hlo; decide
            · exact no_pending_splitPending_mutInt _ _ _ _ hmem)
         | (dsimp only [List.map]; exact List.pairwise_singleton _ _))
    | ((conv => whnf); decide)
    | (intro id v hlook
       have hmem := mem_of_list_lookup (k := id) (v := v) (l := choose_Ω₀.env) hlook
       first
       | exact (by decide : ∀ p ∈ choose_Ω₀.env, GVal.noSymB 5 p.2 = true) _ hmem
       | exact (by decide : ∀ p ∈ choose_Ω₀.env,
           GVal.symSizeMatches false (fun _ => 0) (θ_mutInt 2) 5 (GVal.lit (.bool true)) p.2 = true) _ hmem
       | exact (by decide : ∀ p ∈ choose_Ω₀.env,
           GVal.symSizeMatches false (fun _ => 0) (θ_mutInt 2) 5 (GVal.lit (.bool false)) p.2 = true) _ hmem)
    | (intro (i : Nat) hi
       rcases i with _ | _ | i
       · first
         | (exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
         | (refine validForConcrete_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_t rfl rfl rfl _ ?_; solve_rel_valid)
         | (refine validForConcrete_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_t_sub rfl rfl rfl _ ?_; solve_rel_valid)
         | (refine validForConcrete_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_f_sub rfl rfl rfl _ ?_; solve_rel_valid)
       · first
         | (exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
         | (refine validForConcrete_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_f rfl rfl rfl _ ?_; solve_rel_valid)
       · exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
    | (intro (q : LLBCSharp.Outcome × GState) hq
       have hq_eq : q = _ := List.mem_singleton.mp hq
       subst hq_eq
       dsimp only [pickRelBack]
       split
       · next res hfind =>
         dsimp only [findRelBack?, chooseRelHint] at hfind
         (conv at hfind => lhs; whnf)
         injection hfind with hres; cases hres
         solve_rel_valid
       · next hfind =>
         exfalso; revert hfind
         dsimp only [findRelBack?, chooseRelHint]
         (conv => arg 1; lhs; whnf)
         intro h; cases h)

noncomputable def chooseSemDag (θ : TySubst)
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemDag (fun _ _ => none) chooseRelHint prog fnEnv θ chooseGenDeriv chooseFinalHint

private theorem chooseMutInt_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv chooseMutIntSafeDecl.toSymbolicFunDecl
      (chooseSemDag (θ_mutInt 2) prog fnEnv) := by
  have hwf : FunDeclDagSubstWF chooseGenDecl (θ_mutInt 2) :=
    dagSubstWF_single_tp0 (gfd := chooseGenDecl) [0] (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_with (fun _ _ => none) chooseRelHint
    prog fnEnv (θ_mutInt 2) hwf chooseGenDeriv chooseFinalHint
    (choose_eval_valid_mutInt prog)
    ?_
    (heval_taint := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, GenDeriv.SOf, chooseGenDeriv,
        SymEvalStmtGenTaintOk, SymEvalContGenTaintOk]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (intro _ A hA; revert A hA; decide)
        | (intro i hi
           try simp only [List.length_cons, List.length_nil] at hi
           rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with h | h | h | h <;> subst h
           all_goals first
             | omega
             | (refine stateRelGenTaintOk_pickRelBranch_from_opt _ _ _ ?_
                try simp [findRelIdx?, List.getElem_cons_zero, List.getElem_cons_succ]
                try ((conv => arg 1; dsimp only [findRelIdx?]; whnf); dsimp only)
                repeat' first
                  | exact True.intro
                  | (intro _; exact True.intro)
                  | rfl
                  | apply And.intro
                  | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
                  | (simp only [StateRelGenTaintOk];
                     all_goals try (intro _; first | exact True.intro | decide))
                  | ((conv => arg 3; whnf);
                     first
                     | exact True.intro
                     | apply And.intro
                     | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
                     | (simp only [StateRelGenTaintOk];
                        all_goals try (intro _; first | exact True.intro | decide)))
                  | decide))
        | (intro q hq
           simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hq
           subst hq
           refine stateRelGenTaintOk_pickRelBack_from_opt _ _ _ ?_
           try simp [findRelBack?]
           try ((conv => arg 1; dsimp only [findRelBack?]; whnf); dsimp only)
           repeat' first
             | exact True.intro
             | (intro _; exact True.intro)
             | rfl
             | apply And.intro
             | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
             | (simp only [StateRelGenTaintOk];
                all_goals try (intro _; first | exact True.intro | decide))
             | ((conv => arg 3; whnf);
                first
                | exact True.intro
                | apply And.intro
                | rw [stateRelGenTaintOk_eq_rec_of_state_eq]
                | (simp only [StateRelGenTaintOk];
                   all_goals try (intro _; first | exact True.intro | decide)))
             | decide))
    (hsplit_taint := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, chooseGenDeriv,
        SymEvalStmtGenSplitTaintOk, SymEvalContGenSplitTaintOk]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (intro h; (conv at h => lhs; whnf); cases h; done)
        | (intro _; constructor
           · intro _ t ht
             try simp only [List.mem_singleton] at ht; try subst ht
             decide
           · intro hf
             (conv at hf => lhs; whnf); cases hf))
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, chooseGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [chooseFinalHint_exit]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · solve_rel_valid
  · intro q hq c hc hne l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ chooseGenDecl.implicitRegions, x.snd = 10) q hq
    have hq1 : q.fst.id = 0 :=
      (by decide : ∀ x ∈ chooseGenDecl.implicitRegions, x.fst.id = 0) q hq
    rw [hq1] at hc; (conv at hc => lhs; whnf); injection hc with hc; subst hc
    rw [hqe] at hl; change l ∈ [GInternalLink.symProj 7 (.tvar 0)] at hl
    simp only [List.mem_singleton] at hl; subst hl
    decide
  · intro q hq l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ chooseGenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [GInternalLink.symProj 7 (.tvar 0)] at hl
    simp only [List.mem_singleton] at hl; subst hl
    decide
  · intro c hc
    have hce : c = 2 :=
      (by decide : ∀ x ∈ (substGFunDecl (θ_mutInt 2) chooseGenDecl).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2) c hc
    subst hce
    rfl

noncomputable def f_sem_choose_mut_int : FnSem EmptyE :=
  chooseSemDag (θ_mutInt 2) [] (fun _ => none)

theorem choose_mut_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mut_int" [])
      (initPLProgRtState (mainChooseMutIntLinkedProg f_sem_choose_mut_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) := by
  refine mainChooseMutInt_adequate f_sem_choose_mut_int (chooseMutInt_borrowChecksSafeNested _ _)
    (fun [_] vx vy => ?_)
  istart
  unfold wpPure f_sem_choose_mut_int chooseSemDag synthGenFnSemDag
  conv => arg 2; arg 3; congr; · whnf
  step_wp_itree
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %w; step_wp_itree
      · isplitl []
        · iintro %p₀ %p₁ %c₀; step_wp_itree
        · iintro %wx %wy; step_wp_itree

end LeanDev.LLBC.GenericSafe