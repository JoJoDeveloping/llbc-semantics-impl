import LeanDev.LLBCSharp.Generic.SubstTop
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.GenericSafeShrCallers
import LeanDev.Examples.NormITreeLhs
import LeanDev.LinkedProgNestedAdequacy
import LeanDev.UnsafeAutomation
import LeanDev.ITree.Iris.Tactics

/-!
# Closed Unconditional End-to-End `PL.Iris` Adequacy for `&'2 Int` Generic Callers (`Examples/GenericSafeInstShr.lean`)

Instantiates the 3 Stage 3b-1 shared-borrow-in-type-parameter (`T = &'2 Int`) generic
callers from `Examples/GenericSafeShrCallers.lean` directly from the single-pass generic
borrow-check derivations (`swapGenDeriv`, `chooseGenDeriv`, `fMut2GenDeriv`) via
`borrowChecksSafeNested_of_genDeriv_dag_with`, yielding 3 closed, unconditional
`_root_.Iris.ProgramLogic.adequate .NotStuck` theorems with zero open hypotheses:
1. `swap_shr_int_adequate` (`main_swap_shr_int`, returns `300`)
2. `choose_shr_int_adequate` (`main_choose_shr_int`, returns `99`)
3. `f_mut2_shr_int_adequate` (`main_f_mut2_shr_int`, returns `200`)
-/

namespace LeanDev.LLBC.GenericSafe

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.GenericSafeExterns
open LeanDev.LLBC.GenericSafeShr
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Shared DAG Instantiation & Caller Adequacy Helpers -/

local elab "gen_wp_cont" : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt ← mvarId.getType
  let wpExpr := tgt.getAppArgs.back!
  let wpFn := wpExpr.getAppFn
  let wpArgs := wpExpr.getAppArgs
  if wpFn.isConstOf ``ITree.Iris.wp && wpArgs.size >= 1 then
    let k := wpArgs.back!
    let kTy ← Lean.Meta.inferType k
    let goalType ← Lean.Meta.withLocalDeclD `k_wp kTy fun kVar => do
      let wp' := Lean.mkAppN wpFn (wpArgs.set! (wpArgs.size - 1) kVar)
      let tgt' := Lean.mkAppN tgt.getAppFn (tgt.getAppArgs.set! (tgt.getAppArgs.size - 1) wp')
      let eqTy ← Lean.Meta.mkEq k kVar
      Lean.Meta.withLocalDeclD `hk_wp eqTy fun hkVar =>
        Lean.Meta.mkForallFVars #[kVar, hkVar] tgt'
    let newMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar goalType
    mvarId.assign (Lean.mkAppN newMVar #[k, ← Lean.Meta.mkEqRefl k])
    let (_, mvarId') ← newMVar.mvarId!.intro `k_wp
    let (_, mvarId'') ← mvarId'.intro `hk_wp
    Lean.Elab.Tactic.replaceMainGoal [mvarId'']

local macro "step_wp_itree" : tactic =>
  `(tactic| ((conv => arg 2; arg 3; norm_itree_lhs); try wp_pures))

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

private theorem borrowChecksSafeNested_congr_fnEnv {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv₀ fnEnv₁ : FnEnv E} {fd : LLBCSharp.FunDecl}
    {fSem : FnSem E}
    (h : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (hbc : BorrowChecksSafeNested prog fnEnv₀ fd fSem) :
    BorrowChecksSafeNested prog fnEnv₁ fd fSem := by
  have h' : ∀ fn, fd.body.callsFun? fn = true → fnEnv₁ fn = fnEnv₀ fn :=
    fun fn hc => h fn (fd.body.callsFun?_mem_calledFuns fn hc)
  rcases hbc with hflat | hnest | ⟨hnot1b, hdag⟩
  · exact .inl (BorrowChecksSem.congr_fnEnv h' hflat)
  · exact .inr (.inl (BorrowChecksSemNested.congr_fnEnv h' hnest))
  · exact .inr (.inr ⟨hnot1b, BorrowChecksSemDag.congr_fnEnv h' hdag⟩)

private def shrCallerLinkedProg (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem EmptyE) (f_sem_main : FnSem EmptyE) : LinkedProgNested EmptyE :=
  { externFuns := []
    safeFuns := [callee, SafeFunDecl.ofDecl mainFd]
    safeFnEnv := fun nm =>
      if nm == callee.decl.name then some f_sem_callee
      else if nm == mainFd.name then some f_sem_main
      else none }

private theorem shrCallerLinkedProg_nodup {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem EmptyE} (hne : callee.decl.name ≠ mainFd.name) :
    ((shrCallerLinkedProg callee mainFd f_sem_callee f_sem_main).allSigs.map (·.name)).Nodup := by
  simp [shrCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne]

private theorem shrCallerLinkedProg_safe_dag_wf {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem EmptyE}
    (hc : funDeclDagSigWF callee.toSymbolicFunDecl = true)
    (hm : funDeclDagSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true) :
    ∀ fd ∈ (shrCallerLinkedProg callee mainFd f_sem_callee f_sem_main).safeFuns,
      funDeclDagSigWF fd.toSymbolicFunDecl = true := by
  intro fd hfd
  simp only [shrCallerLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl <;> assumption

private theorem shrCallerDag_adequate_of_wp
    (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem EmptyE)
    (mainSem : FnEnv EmptyE → FnSem EmptyE)
    (n : Int)
    (hcallee_wf : funDeclDagSigWF callee.toSymbolicFunDecl = true)
    (hmain_wf : funDeclDagSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true)
    (hne : callee.decl.name ≠ mainFd.name)
    (hcalled : (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl.body.calledFuns = [callee.decl.name])
    (hbc_callee : BorrowChecksSafeNested
      (shrCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none))).toSymbolicProg
      (shrCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none))).fnEnv
      callee.toSymbolicFunDecl f_sem_callee)
    (hbc_main : let baseEnv : FnEnv EmptyE := fun nm => if nm == callee.decl.name then some f_sem_callee else none
      BorrowChecksSafeNested
        (shrCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)).toSymbolicProg
        baseEnv (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl (mainSem baseEnv))
    (hparams : mainFd.sig.params = [] := by rfl)
    (hnb : (toSymbolicTy mainFd.sig.retTy).hasBorrows = false := by rfl)
    (hout : mainFd.sig.outlives = [] := by rfl)
    (hwp : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        ITree.Iris.wp MagicSpecs.empty ⊤
          (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none) [])
          (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int n)) (fun _ => False)⌝))) :
    let baseEnv : FnEnv EmptyE := fun nm => if nm == callee.decl.name then some f_sem_callee else none
    let lp := shrCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainFd.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int n)]) := by
  intro baseEnv lp
  have hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [lp, shrCallerLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
    rcases hfd with rfl | rfl
    · exact ⟨f_sem_callee, by simp [lp, shrCallerLinkedProg, LinkedProgNested.fnEnv], hbc_callee⟩
    · refine ⟨mainSem baseEnv, by simp [lp, shrCallerLinkedProg, LinkedProgNested.fnEnv, hne.symm], ?_⟩
      refine borrowChecksSafeNested_congr_fnEnv (fun fn hmem => ?_) hbc_main
      rw [hcalled] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp [lp, shrCallerLinkedProg, LinkedProgNested.fnEnv, baseEnv]
  refine pl_adequate_lit_of_linkedProgDag_wp (GF := LLBC.Iris.LLBCS) (lp := lp)
    (shrCallerLinkedProg_nodup hne) (fun _ h => nomatch h)
    (shrCallerLinkedProg_safe_dag_wf hcallee_wf hmain_wf) hbc (.int n)
    (sig := mainFd.sig) (by simp [lp, LinkedProgNested.findSig?, shrCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne])
    hparams hnb (f_sem := mainSem baseEnv)
    (by simp [lp, shrCallerLinkedProg, LinkedProgNested.fnEnv, hne.symm])
    (fun [_] _ => ?_) hout
  imodintro; iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro; exact fun _ h => nomatch h
  · exact @hwp _

/-! ## Section 2: `swap<'0, &'2 Int>` (`swap_shr_int_adequate`, returns `300`) -/

private theorem swap_eval_valid_shr (prog : LLBCSharp.Prog) (θ : TySubst) :
    symEvalStmtGen_valid (fun _ _ => none) (fun _ _ => none)
      prog swapGenDecl.regions θ swapGenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, swapGenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

noncomputable def swapSemDagShr (θ : TySubst) (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    FnSem EmptyE :=
  synthGenFnSemDag (fun _ _ => none) (fun _ _ => none) prog fnEnv θ swapGenDeriv swapFinalHint

private theorem swapShrInt_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv swapShrIntSafeDecl.toSymbolicFunDecl
      (swapSemDagShr (θ_shrInt 2) prog fnEnv) := by
  have hwf : FunDeclDagSubstWF swapGenDecl (θ_shrInt 2) :=
    dagSubstWF_single_tp0 (gfd := swapGenDecl) [0] (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv (θ_shrInt 2) hwf swapGenDeriv swapFinalHint
    (swap_eval_valid_shr prog (θ_shrInt 2)) ?_
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, swapGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [swapFinalHint_exit]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · solve_rel_valid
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
      (by decide : ∀ x ∈ (substGFunDecl (θ_shrInt 2) swapGenDecl).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2) c hc
    subst hce
    rfl

noncomputable def f_sem_swap_shr_int : FnSem EmptyE :=
  swapSemDagShr (θ_shrInt 2) [] (fun _ => none)

def mainSwapShrIntLinkedProg (f_sem_swap : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "swap" then some f_sem_swap else none
  shrCallerLinkedProg swapShrIntSafeDecl mainSwapShrIntDecl f_sem_swap (mainSwapShrIntSem baseEnv)

theorem mainSwapShrInt_adequate (f_sem_swap : FnSem EmptyE)
    (hbc_swap : BorrowChecksSafeNested (mainSwapShrIntLinkedProg f_sem_swap).toSymbolicProg
      (mainSwapShrIntLinkedProg f_sem_swap).fnEnv swapShrIntSafeDecl.toSymbolicFunDecl f_sem_swap)
    (hwp_swap : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx vy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_swap [.lit (.int vx), .lit (.int vy)]) (fun r => Sum.casesOn r (fun r => iprop(
          ⌜r.1 = .pair (.lit (.int vy)) (.lit (.int vx))⌝ ∗
          ∃ b₀ b_pipe b_main, ⌜r.2 = [b₀, b_pipe, b_main]⌝ ∗
            (∀ (u₀ : Int) (u₁ : Int), wpPure ⊤ (b₀ [.lit (.int u₀), .lit (.int u₁)])
              (fun outs => iprop(⌜outs = [.lit (.int u₁), .lit (.int u₀)]⌝))) ∗
            wpPure ⊤ (b_pipe []) (fun outs => iprop(⌜outs = []⌝)) ∗
            wpPure ⊤ (b_main []) (fun outs => iprop(⌜outs = []⌝))))
          (fun _ => iprop(False)))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_shr_int" [])
      (initPLProgRtState (mainSwapShrIntLinkedProg f_sem_swap).toPLProg)
      (fun v _ => v = .val [.lit (.int 300)]) := by
  refine shrCallerDag_adequate_of_wp swapShrIntSafeDecl mainSwapShrIntDecl f_sem_swap mainSwapShrIntSem
    300 swapShrIntSafeDecl_wf (funDeclDagSigWF_of_nestedSigWF mainSwapShrIntDecl_wf)
    (by decide) (by decide) hbc_swap
    (mainSwapShrInt_borrowChecksSafeNested _) (hwp := fun [_] => ?_)
  istart
  unfold mainSwapShrIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => Sum.casesOn r (fun r => iprop(⌜r.1 = .pair (.lit (.int 20)) (.lit (.int 10))⌝ ∗
      ∃ b₀ b_pipe b_main, ⌜r.2 = [b₀, b_pipe, b_main]⌝ ∗
        (∀ (u₀ : Int) (u₁ : Int), wpPure ⊤ (b₀ [.lit (.int u₀), .lit (.int u₁)])
          (fun outs => iprop(⌜outs = [.lit (.int u₁), .lit (.int u₀)]⌝))) ∗
        wpPure ⊤ (b_pipe []) (fun outs => iprop(⌜outs = []⌝)) ∗
        wpPure ⊤ (b_main []) (fun outs => iprop(⌜outs = []⌝))))
      (fun _ => iprop(False))))
  · iintro %res Hres
    rcases res with ⟨rv, bs⟩ | pbs
    rotate_left 1
    · iexfalso; iexact Hres
    icases Hres with ⟨%hres, %b₀, %b_pipe, %b_main, %hbacks, Hb₀, Hb_pipe, Hb_main⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_bind
    ispecialize Hb₀ $$ %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 200), .lit (.int 100)]⌝)))
      $$ [Hb_pipe Hb_main] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀
    step_wp_itree
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = []⌝))) $$ [Hb_main] Hb_pipe
    iintro %outs₁ %houts₁
    subst houts₁
    step_wp_itree
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = []⌝))) $$ [] Hb_main
    iintro %outs₂ %houts₂
    subst houts₂
    step_wp_itree
  · iapply (hwp_swap 10 20)

theorem swap_shr_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_shr_int" [])
      (initPLProgRtState (mainSwapShrIntLinkedProg f_sem_swap_shr_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 300)]) := by
  refine mainSwapShrInt_adequate f_sem_swap_shr_int (swapShrInt_borrowChecksSafeNested _ _)
    (fun [_] vx vy => ?_)
  istart
  unfold wpPure f_sem_swap_shr_int swapSemDagShr synthGenFnSemDag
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
        · step_wp_itree
        · step_wp_itree

/-! ## Section 3: `choose<'0, &'2 Int>` (`choose_shr_int_adequate`, returns `99`) -/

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

private theorem no_pending_splitPending_shrInt (R : List LLBC.RegionVar)
    (ℓ' : LLBC.Loan) (τ' : LLBCSharp.Ty) (R' : List LLBC.RegionVar) :
    AbsProj.pendingProjBorrows ℓ' τ' R' ∉
      (splitPendingByTyDag R
        (substGVal (θ_shrInt 2) (GVal.symB 7 (.tvar 0)))
        (substGTySym (θ_shrInt 2) (.tvar 0))).snd.snd := by
  intro h
  have h1 : substGVal (θ_shrInt 2) (GVal.symB 7 (.tvar 0)) = .symB 7 (.ref 2 .int) := rfl
  have h2 : substGTySym (θ_shrInt 2) (.tvar 0) = .ref 2 .int := rfl
  rw [h1, h2] at h
  simp only [splitPendingByTyDag] at h
  split at h <;> simp at h

private theorem choose_eval_valid_shrInt (prog : LLBCSharp.Prog) :
    symEvalStmtGen_valid (fun _ _ => none) chooseRelHint
      prog chooseGenDecl.regions (θ_shrInt 2) chooseGenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, chooseGenDeriv]
  repeat' apply And.intro
  all_goals try first
    | rfl
    | trivial
    | ((conv => whnf); decide)
    | (intro id v hlook
       have hmem := mem_of_list_lookup (k := id) (v := v) (l := choose_Ω₀.env) hlook
       first
       | exact (by decide : ∀ p ∈ choose_Ω₀.env, GVal.noSymB 5 p.2 = true) _ hmem
       | exact (by decide : ∀ p ∈ choose_Ω₀.env,
           GVal.symSizeMatches false (fun _ => 0) (θ_shrInt 2) 5 (GVal.lit (.bool true)) p.2 = true) _ hmem
       | exact (by decide : ∀ p ∈ choose_Ω₀.env,
           GVal.symSizeMatches false (fun _ => 0) (θ_shrInt 2) 5 (GVal.lit (.bool false)) p.2 = true) _ hmem)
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
  all_goals (
    intro _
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
         · exact no_pending_splitPending_shrInt _ _ _ _ hmem)
      | (dsimp only [List.map]; exact List.pairwise_singleton _ _))

noncomputable def chooseSemDagShr (θ : TySubst)
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemDag (fun _ _ => none) chooseRelHint prog fnEnv θ chooseGenDeriv chooseFinalHint

private theorem chooseShrInt_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv chooseShrIntSafeDecl.toSymbolicFunDecl
      (chooseSemDagShr (θ_shrInt 2) prog fnEnv) := by
  have hwf : FunDeclDagSubstWF chooseGenDecl (θ_shrInt 2) :=
    dagSubstWF_single_tp0 (gfd := chooseGenDecl) [0] (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_with (fun _ _ => none) chooseRelHint
    prog fnEnv (θ_shrInt 2) hwf chooseGenDeriv chooseFinalHint
    (choose_eval_valid_shrInt prog) ?_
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
        | (intro _; constructor
           · intro _ t ht
             simp only [List.mem_singleton] at ht; subst ht
             decide
           · intro hf; (conv at hf => lhs; whnf); cases hf))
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
      (by decide : ∀ x ∈ (substGFunDecl (θ_shrInt 2) chooseGenDecl).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2) c hc
    subst hce
    rfl

noncomputable def f_sem_choose_shr_int : FnSem EmptyE :=
  chooseSemDagShr (θ_shrInt 2) [] (fun _ => none)

def mainChooseShrIntLinkedProg (f_sem_choose : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "choose" then some f_sem_choose else none
  shrCallerLinkedProg chooseShrIntSafeDecl mainChooseShrIntDecl f_sem_choose (mainChooseShrIntSem baseEnv)

theorem mainChooseShrInt_adequate (f_sem_choose : FnSem EmptyE)
    (hbc_choose : BorrowChecksSafeNested (mainChooseShrIntLinkedProg f_sem_choose).toSymbolicProg
      (mainChooseShrIntLinkedProg f_sem_choose).fnEnv chooseShrIntSafeDecl.toSymbolicFunDecl f_sem_choose)
    (hwp_choose : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx vy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_choose [.lit (.bool false), .lit (.int vx), .lit (.int vy)]) (fun r => Sum.casesOn r (fun r => iprop(
          ⌜r.1 = .lit (.int vy)⌝ ∗
          ∃ b₀ b_pipe b_main, ⌜r.2 = [b₀, b_pipe, b_main]⌝ ∗
            (∀ w : Int, wpPure ⊤ (b₀ [.lit (.int w)])
              (fun outs => iprop(⌜outs = [.lit (.int vx), .lit (.int w)]⌝))) ∗
            wpPure ⊤ (b_pipe []) (fun outs => iprop(⌜outs = []⌝)) ∗
            wpPure ⊤ (b_main []) (fun outs => iprop(⌜outs = []⌝))))
          (fun _ => iprop(False)))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_shr_int" [])
      (initPLProgRtState (mainChooseShrIntLinkedProg f_sem_choose).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) := by
  refine shrCallerDag_adequate_of_wp chooseShrIntSafeDecl mainChooseShrIntDecl f_sem_choose mainChooseShrIntSem
    99 chooseShrIntSafeDecl_wf (funDeclDagSigWF_of_nestedSigWF mainChooseShrIntDecl_wf)
    (by decide) (by decide) hbc_choose
    (mainChooseShrInt_borrowChecksSafeNested _) (hwp := fun [_] => ?_)
  istart
  unfold mainChooseShrIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => Sum.casesOn r (fun r => iprop(⌜r.1 = .lit (.int 20)⌝ ∗
      ∃ b₀ b_pipe b_main, ⌜r.2 = [b₀, b_pipe, b_main]⌝ ∗
        (∀ w : Int, wpPure ⊤ (b₀ [.lit (.int w)])
          (fun outs => iprop(⌜outs = [.lit (.int 10), .lit (.int w)]⌝))) ∗
        wpPure ⊤ (b_pipe []) (fun outs => iprop(⌜outs = []⌝)) ∗
        wpPure ⊤ (b_main []) (fun outs => iprop(⌜outs = []⌝))))
      (fun _ => iprop(False))))
  · iintro %res Hres
    rcases res with ⟨rv, bs⟩ | pbs
    rotate_left 1
    · iexfalso; iexact Hres
    icases Hres with ⟨%hres, %b₀, %b_pipe, %b_main, %hbacks, Hb₀, Hb_pipe, Hb_main⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_bind
    ispecialize Hb₀ $$ %(99 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 10), .lit (.int 99)]⌝)))
      $$ [Hb_pipe Hb_main] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀
    step_wp_itree
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = []⌝))) $$ [Hb_main] Hb_pipe
    iintro %outs₁ %houts₁
    subst houts₁
    step_wp_itree
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = []⌝))) $$ [] Hb_main
    iintro %outs₂ %houts₂
    subst houts₂
    step_wp_itree
  · iapply (hwp_choose 10 20)

private theorem f_sem_choose_shr_int_wp [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx vy : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_choose_shr_int [.lit (.bool false), .lit (.int vx), .lit (.int vy)]) (fun r => Sum.casesOn r (fun r => iprop(
        ⌜r.1 = .lit (.int vy)⌝ ∗
        ∃ b₀ b_pipe b_main, ⌜r.2 = [b₀, b_pipe, b_main]⌝ ∗
          (∀ w : Int, wpPure ⊤ (b₀ [.lit (.int w)])
            (fun outs => iprop(⌜outs = [.lit (.int vx), .lit (.int w)]⌝))) ∗
          wpPure ⊤ (b_pipe []) (fun outs => iprop(⌜outs = []⌝)) ∗
          wpPure ⊤ (b_main []) (fun outs => iprop(⌜outs = []⌝))))
        (fun _ => iprop(False))) := by
  istart
  unfold wpPure f_sem_choose_shr_int chooseSemDagShr synthGenFnSemDag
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
        · step_wp_itree
        · step_wp_itree

theorem choose_shr_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_shr_int" [])
      (initPLProgRtState (mainChooseShrIntLinkedProg f_sem_choose_shr_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) :=
  mainChooseShrInt_adequate f_sem_choose_shr_int (chooseShrInt_borrowChecksSafeNested _ _)
    (fun [_] vx vy => f_sem_choose_shr_int_wp vx vy)

/-! ## Section 4: `f_mut2<'0, '1, &'2 Int>` (`f_mut2_shr_int_adequate`, returns `200`) -/

private theorem fMut2_eval_valid_shr (prog : LLBCSharp.Prog) (θ : TySubst) :
    symEvalStmtGen_valid (fun _ _ => none) (fun _ _ => none)
      prog fMut2GenDecl.regions θ fMut2GenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, fMut2GenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

noncomputable def fMut2SemDagShr (θ : TySubst) (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    FnSem EmptyE :=
  synthGenFnSemDag (fun _ _ => none) (fun _ _ => none) prog fnEnv θ fMut2GenDeriv fMut2FinalHint

private theorem fMut2ShrInt_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv fMut2ShrIntSafeDecl.toSymbolicFunDecl
      (fMut2SemDagShr (θ_shrInt 2) prog fnEnv) := by
  have hwf : FunDeclDagSubstWF fMut2GenDecl (θ_shrInt 2) :=
    dagSubstWF_single_tp0 (gfd := fMut2GenDecl) [0, 1] (by decide) (by decide)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv (θ_shrInt 2) hwf fMut2GenDeriv fMut2FinalHint
    (fMut2_eval_valid_shr prog (θ_shrInt 2)) ?_
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, fMut2GenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [fMut2FinalHint_exit]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · solve_rel_valid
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
      (by decide : ∀ x ∈ (substGFunDecl (θ_shrInt 2) fMut2GenDecl).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2) c hc
    subst hce
    rfl

noncomputable def f_sem_fmut2_shr_int : FnSem EmptyE :=
  fMut2SemDagShr (θ_shrInt 2) [] (fun _ => none)

def mainFMut2ShrIntLinkedProg (f_sem_fmut2 : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "f_mut2" then some f_sem_fmut2 else none
  shrCallerLinkedProg fMut2ShrIntSafeDecl mainFMut2ShrIntDecl f_sem_fmut2 (mainFMut2ShrIntSem baseEnv)

theorem mainFMut2ShrInt_adequate (f_sem_fmut2 : FnSem EmptyE)
    (hbc_fmut2 : BorrowChecksSafeNested (mainFMut2ShrIntLinkedProg f_sem_fmut2).toSymbolicProg
      (mainFMut2ShrIntLinkedProg f_sem_fmut2).fnEnv fMut2ShrIntSafeDecl.toSymbolicFunDecl f_sem_fmut2)
    (hwp_fmut2 : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx vy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_fmut2 [.lit (.int vx), .lit (.int vy)]) (fun r => Sum.casesOn r (fun r => iprop(
          ⌜r.1 = .pair (.lit (.int vx)) (.lit (.int vy))⌝ ∗
          ∃ b₀ b₁ b_pipe b_main, ⌜r.2 = [b₀, b₁, b_pipe, b_main]⌝ ∗
            (∀ wx : Int, wpPure ⊤ (b₀ [.lit (.int wx)])
              (fun outs => iprop(⌜outs = [.lit (.int wx)]⌝))) ∗
            (∀ wy : Int, wpPure ⊤ (b₁ [.lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy)]⌝))) ∗
            wpPure ⊤ (b_pipe []) (fun outs => iprop(⌜outs = []⌝)) ∗
            wpPure ⊤ (b_main []) (fun outs => iprop(⌜outs = []⌝))))
          (fun _ => iprop(False)))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_shr_int" [])
      (initPLProgRtState (mainFMut2ShrIntLinkedProg f_sem_fmut2).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) := by
  refine shrCallerDag_adequate_of_wp fMut2ShrIntSafeDecl mainFMut2ShrIntDecl f_sem_fmut2 mainFMut2ShrIntSem
    200 fMut2ShrIntSafeDecl_wf (funDeclDagSigWF_of_nestedSigWF mainFMut2ShrIntDecl_wf)
    (by decide) (by decide) hbc_fmut2
    (mainFMut2ShrInt_borrowChecksSafeNested _) (hwp := fun [_] => ?_)
  istart
  unfold mainFMut2ShrIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => Sum.casesOn r (fun r => iprop(⌜r.1 = .pair (.lit (.int 10)) (.lit (.int 20))⌝ ∗
      ∃ b₀ b₁ b_pipe b_main, ⌜r.2 = [b₀, b₁, b_pipe, b_main]⌝ ∗
        (∀ wx : Int, wpPure ⊤ (b₀ [.lit (.int wx)])
          (fun outs => iprop(⌜outs = [.lit (.int wx)]⌝))) ∗
        (∀ wy : Int, wpPure ⊤ (b₁ [.lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wy)]⌝))) ∗
        wpPure ⊤ (b_pipe []) (fun outs => iprop(⌜outs = []⌝)) ∗
        wpPure ⊤ (b_main []) (fun outs => iprop(⌜outs = []⌝))))
      (fun _ => iprop(False))))
  · iintro %res Hres
    rcases res with ⟨rv, bs⟩ | pbs
    rotate_left 1
    · iexfalso; iexact Hres
    icases Hres with ⟨%hres, %b₀, %b₁, %b_pipe, %b_main, %hbacks, Hb₀, Hb₁, Hb_pipe, Hb_main⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_bind
    ispecialize Hb₁ $$ %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 200)]⌝))) $$ [Hb₀ Hb_pipe Hb_main] Hb₁
    iintro %outs₁ %houts₁
    subst houts₁
    step_wp_itree
    wp_bind
    ispecialize Hb₀ $$ %(100 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100)]⌝))) $$ [Hb_pipe Hb_main] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀
    step_wp_itree
    wp_bind
    gen_wp_cont
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = []⌝))) $$ [Hb_main] Hb_pipe
    iintro %outs_p %houts_p
    subst hk_wp
    dsimp only
    subst houts_p
    step_wp_itree
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = []⌝))) $$ [] Hb_main
    iintro %outs_m %houts_m
    subst houts_m
    step_wp_itree
  · iapply (hwp_fmut2 10 20)

theorem f_mut2_shr_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_shr_int" [])
      (initPLProgRtState (mainFMut2ShrIntLinkedProg f_sem_fmut2_shr_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) := by
  refine mainFMut2ShrInt_adequate f_sem_fmut2_shr_int (fMut2ShrInt_borrowChecksSafeNested _ _)
    (fun [_] vx vy => ?_)
  istart
  unfold wpPure f_sem_fmut2_shr_int fMut2SemDagShr synthGenFnSemDag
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
          · step_wp_itree
          · step_wp_itree

end LeanDev.LLBC.GenericSafe
