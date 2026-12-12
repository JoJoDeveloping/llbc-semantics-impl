import LeanDev.LLBCSharp.Generic.SubstTopFanout
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.LLBCSharp.Generic.InferRemSlots
import LeanDev.Examples.GenericSafeCallersMulti
import LeanDev.Examples.NormITreeLhs

/-!
# Multi-Lifetime `(&'2 mut Int, &'3 mut Int)` Generic Instantiations (`Examples/GenericSafeInstMulti.lean`)

Stage 3b-3 payoff instantiating the single-pass generic borrow-checking derivations
(`swapGenDeriv`, `chooseGenDeriv`, `fMut2GenDeriv`) at `θ_mutPair 2 3` (which maps type parameter
`T` to `(&'2 mut Int, &'3 mut Int)` with 2 distinct inner mutable lifetimes) via
`borrowChecksSafeNested_of_genDeriv_dag_fanout_with` and `synthGenFnSemDagFanout`, and proving
their full `wpPure` functional correctness specifications (zero monomorphic re-borrow-checking!).
-/

namespace LeanDev.LLBC.GenericSafeMultiInst

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.GenericSafeMulti
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Multi-Lifetime Type Substitution `θ_mutPair` & Shared WF Helpers -/

/-- Type substitution mapping type parameter `0` to `(&'r₁ mut Int, &'r₂ mut Int)`. -/
def θ_mutPair (r₁ r₂ : LLBC.RegionVar) : TySubst :=
  fun _ => .pair (.refMut r₁ .int) (.refMut r₂ .int)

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

private theorem concrete_state_validSubstLoan_mut_fanout {Ω : LLBCSharp.State} {ℓ : LLBC.Loan}
    (hlm : Ω.hasLoanMut ℓ = true := by decide)
    (h1 : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).all
      (fun p => decide (p.2.countBorrowMut ℓ ≤ 1)) = true := by decide)
    (h2 : ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filter
      (fun p => p.2.containsBorrowMut ℓ)).length ≤ 1 := by decide)
    (h3 : Ω.absCountBorrowMut ℓ = 0 := by decide)
    (hls : Ω.hasLoanShr ℓ = false := by decide)
    (hbs : Ω.hasBorrowShrRes ℓ = false := by decide) :
    Ω.ValidSubstLoan ℓ := by
  left
  have hclm : Ω.containsLoanMut ℓ := by
    simp only [LLBCSharp.State.hasLoanMut, Bool.or_eq_true, List.any_eq_true] at hlm
    rcases hlm with ⟨⟨id, v⟩, hmem, hlm⟩ | ⟨A, hA, hlm⟩
    · exact Or.inl ⟨id, v,
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem,
        hlm⟩
    · exact Or.inr ⟨A, hA, hlm⟩
  refine ⟨hclm, ⟨?_, ?_, by omega, ?_⟩,
    LLBCSharp.State.not_containsLoanShr_of_hasLoanShr_false hls,
    LLBCSharp.State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hbs⟩
  · intro id v hget
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    rw [List.all_eq_true] at h1
    simpa [decide_eq_true_eq] using h1 (id, v) hmem
  · intro id₁ id₂ v₁ v₂ hne hg₁ hg₂ hb₁
    cases hb₂ : v₂.containsBorrowMut ℓ with
    | false => rfl
    | true =>
      have hm₁ : (id₁, v₁) ∈ (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filter
          (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr
          ⟨(Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id₁) (v := v₁)).mpr hg₁, hb₁⟩
      have hm₂ : (id₂, v₂) ∈ (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filter
          (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr
          ⟨(Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id₂) (v := v₂)).mpr hg₂, hb₂⟩
      have hge := length_ge_two_of_mem_ne hm₁ hm₂ (fun h => hne (congrArg Prod.fst h))
      omega
  · rintro ⟨_, hlt⟩; omega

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

private theorem dagSubstWF_fanout_single_tp0 {gfd : GFunDecl} {θ : TySubst}
    (outs : List LLBC.RegionVar)
    (htps : gfd.tyParams = [{ id := 0, implicitRegion := some 10, outlivesRegions := outs }])
    (hval : validTySubstMultiBool gfd.tyParams gfd.regions θ = true)
    (h1 : (∀ p ∈ gfd.params, SubstInitFinalDagFanout.tvarIn gfd.tyParams p.2 = true) ∧
      SubstInitFinalDagFanout.tvarIn gfd.tyParams gfd.retTy = true ∧
      (∀ p ∈ gfd.params, SubstInitFinalDagFanout.explicitRegsIn gfd.regions p.2 = true) ∧
      SubstInitFinalDagFanout.explicitRegsIn gfd.regions gfd.retTy = true ∧
      (∀ p ∈ gfd.params, SubstInitFinalDagFanout.gtyDagShapeOk gfd.tyParams p.2 = true) ∧
      SubstInitFinalDagFanout.gtyDagShapeOk gfd.tyParams gfd.retTy = true ∧
      (∀ p ∈ gfd.params, SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams p.2 = true) ∧
      SubstInitFinalDagFanout.adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true ∧
      SubstInitFinalDagFanout.explicitNotNestedInMut gfd = true ∧
      (∀ p ∈ gfd.params, SubstInitFinalDagFanout.tvarSymProjOk gfd.tyParams θ p.2 = true) ∧
      SubstInitFinalDagFanout.tvarSymProjOk gfd.tyParams θ gfd.retTy = true ∧
      gfd.outlives = [])
    (hnotin : 10 ∉ gfd.regions)
    (hout_dag : (LLBCSharp.toSymbolicTy (θ 0)).hasBorrows = true →
      ∀ rs ∈ outs, rs ∈ gfd.outerRegionsOfImplicit 10)
    (hdag : let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
      ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []) ∧
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true ∧
      (fd.hasNonStaticMutSignature = false → fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) ∧
      fd.isStage1bNested2Sig = false)
    (hstatic : gfd.regions.contains LLBCSharp.staticRegion = false ∧
      gfd.tyParams.all (fun tp => tp.outlivesRegions.all (· != LLBCSharp.staticRegion)) = true ∧
      (∀ p ∈ gfd.params, p.2.staticShapeOkOf gfd.tyParams = true) ∧
      (∀ p ∈ gfd.locals, p.2.staticShapeOkOf gfd.tyParams = true) ∧
      gfd.retTy.staticShapeOkOf gfd.tyParams = true ∧
      gfd.body.staticShapeOkOf gfd.tyParams = true := by decide) :
    FunDeclDagSubstWFFanout gfd θ := by
  refine ⟨validTySubstMultiBool_sound hval, by simp [htps], ?_, ?_, ?_, ?_,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2,
    ?_, hdag.1, hdag.2.1, hdag.2.2.1, hdag.2.2.2,
    hstatic.1, hstatic.2.1, hstatic.2.2.1, hstatic.2.2.2.1, hstatic.2.2.2.2.1, hstatic.2.2.2.2.2⟩
  · intro tp htp _; rw [htps, List.mem_singleton] at htp; subst htp; exact ⟨10, rfl⟩
  · intro tp htp hnb; rw [htps, List.mem_singleton] at htp; subst htp; cases hnb
  · intro tp htp r_tp hr; rw [htps, List.mem_singleton] at htp; subst htp
    simp only [Option.some.injEq] at hr; subst hr; exact hnotin
  · intro tp htp tp' htp' hne; rw [htps, List.mem_singleton] at htp htp'
    subst htp; subst htp'; exact absurd rfl hne
  · intro tp htp _ r_tp hr hbor rs hrs; rw [htps, List.mem_singleton] at htp; subst htp
    simp only [Option.some.injEq] at hr; subst hr; exact hout_dag hbor rs hrs

local macro "solve_rel_valid_fanout" : tactic =>
  `(tactic| (
    try dsimp only [StateRelGen.validFanout]
    repeat' apply And.intro
    all_goals first
      | exact trivial
      | exact concrete_state_validSubstLoan_mut_fanout
      | (intro _idx A_c hA
         exact (by decide : ∀ B ∈ _,
           B.pendingProjLoansData.Nodup ∧ B.pendingProjBorrowsData.Nodup)
           A_c (List.mem_of_find?_eq_some hA))
      | (intro _ h; cases h)
      | rfl
      | decide))

local macro "solve_gty_bool" : tactic =>
  `(tactic| (
    try (intro a b hp
         first
         | (simp only [swapGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hp;
            rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩)
         | (simp only [fMut2GenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hp;
            rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩)
         | (simp only [chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hp;
            rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩))
    all_goals simp [swapGenDecl, fMut2GenDecl, chooseGenDecl,
      SubstInitFinalDagFanout.tvarIn, SubstInitFinalDagFanout.tvarInList,
      SubstInitFinalDagFanout.explicitRegsIn, SubstInitFinalDagFanout.explicitRegsInList,
      SubstInitFinalDagFanout.adtTyArgsNoBorrows, SubstInitFinalDagFanout.adtTyArgsNoBorrowsList,
      GTy.hasBorrowsOf]))

local macro "solve_taint_ok" : tactic =>
  `(tactic| (
    repeat' (
      first
      | exact True.intro
      | apply And.intro
      | (simp [StateRelGenTaintOk_fan]; done)
      | (conv => arg 3; whnf
         first
         | (simp [StateRelGenTaintOk_fan]; done)
         | (dsimp only [StateRelGenTaintOk_fan]; apply And.intro)))))

/-! ## Section 2: `swap_mut_pair` (`swapGenDeriv` at `θ_mutPair 2 3`) -/

private theorem swap_eval_valid_fanout (θ : TySubst) :
    symEvalStmtGen_validFanout (fun _ _ => none) (fun _ _ => none)
      θ swapGenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, swapGenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

noncomputable def swapSemDagFanout (θ : TySubst) (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    FnSem EmptyE :=
  synthGenFnSemDagFanout (fun _ _ => none) (fun _ _ => none) prog fnEnv θ
    swapGenDeriv swapFinalHint

theorem swapMutPair_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv swapMutPairSafeDecl.toSymbolicFunDecl
      (swapSemDagFanout (θ_mutPair 2 3) prog fnEnv) := by
  have hwf : FunDeclDagSubstWFFanout swapGenDecl (θ_mutPair 2 3) :=
    dagSubstWF_fanout_single_tp0 (gfd := swapGenDecl) [0] (by decide) (by decide)
      ⟨by solve_gty_bool, by solve_gty_bool, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_fanout_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv (θ_mutPair 2 3) hwf swapGenDeriv swapFinalHint
    (swap_eval_valid_fanout (θ_mutPair 2 3)) ?_
    (hexit_taint := by
      intro p hp hret
      dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf, swapGenDeriv] at hp hret ⊢
      simp only [List.mem_singleton] at hp; subst hp
      dsimp only [pickFinalRet, pickFinal]
      rw [swapFinalHint_exit]
      dsimp only [finalSymRelOf, swapFinal]
      solve_taint_ok)
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, swapGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [swapFinalHint_exit]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · solve_rel_valid_fanout
  · intro q hq c hc hne l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ swapGenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [] at hl; cases hl
  · intro q hq _ l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ swapGenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [] at hl; cases hl
  · intro c hc
    have hce : c = 2 ∨ c = 3 :=
      (by decide : ∀ x ∈ (substGFunDecl (θ_mutPair 2 3) swapGenDecl).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2 ∨ x = 3) c hc
    rcases hce with rfl | rfl <;> rfl

noncomputable def f_sem_swap_mut_pair : FnSem EmptyE :=
  swapSemDagFanout (θ_mutPair 2 3) [] (fun _ => none)

theorem swapMutPair_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (a b c d : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_swap_mut_pair [.pair (.lit (.int a)) (.lit (.int b)),
          .pair (.lit (.int c)) (.lit (.int d))]) (fun r => iprop(
        ⌜r.1 = .pair (.pair (.lit (.int c)) (.lit (.int d))) (.pair (.lit (.int a)) (.lit (.int b)))⌝ ∗
        ∃ b₀ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
          ⌜r.2 = [b₀, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
          (∀ (u₀₀ u₀₁ u₁₀ u₁₁ : Int), wpPure ⊤
            (b₀ [.pair (.lit (.int u₀₀)) (.lit (.int u₀₁)), .pair (.lit (.int u₁₀)) (.lit (.int u₁₁))])
            (fun outs => iprop(⌜outs = [
              .pair (.lit (.int u₁₀)) (.lit (.int u₁₁)),
              .pair (.lit (.int u₀₀)) (.lit (.int u₀₁)),
              .lit (.int u₀₀), .lit (.int u₁₀),
              .lit (.int u₀₁), .lit (.int u₁₁)]⌝))) ∗
          (∀ (p₀ p₁ c₀ c₁ : Int), wpPure ⊤
            (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
            (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
          (∀ (wx wy : Int), wpPure ⊤
            (b_main₂ [.lit (.int wx), .lit (.int wy)])
            (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))) ∗
          (∀ (p₀ p₁ c₀ c₁ : Int), wpPure ⊤
            (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
            (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
          (∀ (wx wy : Int), wpPure ⊤
            (b_main₃ [.lit (.int wx), .lit (.int wy)])
            (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))))) := by
  istart
  unfold wpPure f_sem_swap_mut_pair swapSemDagFanout synthGenFnSemDagFanout
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _, _, _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %u₀₀ %u₀₁ %u₁₀ %u₁₁
        simp only [pickFinalRet, pickFinal, swapFinalHint_exit]
        conv => arg 2; arg 3; norm_itree_lhs
        try wp_val
      · isplitl []
        · iintro %p₀ %p₁ %c₀ %c₁
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val
        · isplitl []
          · iintro %wx %wy
            simp only [pickFinalRet, pickFinal, swapFinalHint_exit]
            conv => arg 2; arg 3; norm_itree_lhs
            try wp_val
          · isplitl []
            · iintro %p₀ %p₁ %c₀ %c₁
              conv => arg 2; arg 3; norm_itree_lhs
              try wp_val
            · iintro %wx %wy
              simp only [pickFinalRet, pickFinal, swapFinalHint_exit]
              conv => arg 2; arg 3; norm_itree_lhs
              try wp_val

/-! ## Section 3: `f_mut2_mut_pair` (`fMut2GenDeriv` at `θ_mutPair 2 3`) -/

private theorem fMut2_eval_valid_fanout (θ : TySubst) :
    symEvalStmtGen_validFanout (fun _ _ => none) (fun _ _ => none)
      θ fMut2GenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, fMut2GenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

noncomputable def fMut2SemDagFanout (θ : TySubst) (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    FnSem EmptyE :=
  synthGenFnSemDagFanout (fun _ _ => none) (fun _ _ => none) prog fnEnv θ
    fMut2GenDeriv fMut2FinalHint

theorem fMut2MutPair_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv fMut2MutPairSafeDecl.toSymbolicFunDecl
      (fMut2SemDagFanout (θ_mutPair 2 3) prog fnEnv) := by
  have hwf : FunDeclDagSubstWFFanout fMut2GenDecl (θ_mutPair 2 3) :=
    dagSubstWF_fanout_single_tp0 (gfd := fMut2GenDecl) [0, 1] (by decide) (by decide)
      ⟨by solve_gty_bool, by solve_gty_bool, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_fanout_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv (θ_mutPair 2 3) hwf fMut2GenDeriv fMut2FinalHint
    (fMut2_eval_valid_fanout (θ_mutPair 2 3)) ?_
    (hexit_taint := by
      intro p hp hret
      dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf, fMut2GenDeriv] at hp hret ⊢
      simp only [List.mem_singleton] at hp; subst hp
      dsimp only [pickFinalRet, pickFinal]
      rw [fMut2FinalHint_exit]
      dsimp only [finalSymRelOf, fMut2Final]
      solve_taint_ok)
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, fMut2GenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [fMut2FinalHint_exit]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · solve_rel_valid_fanout
  · intro q hq c hc hne l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ fMut2GenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [] at hl; cases hl
  · intro q hq _ l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ fMut2GenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [] at hl; cases hl
  · intro c hc
    have hce : c = 2 ∨ c = 3 :=
      (by decide : ∀ x ∈ (substGFunDecl (θ_mutPair 2 3) fMut2GenDecl).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2 ∨ x = 3) c hc
    rcases hce with rfl | rfl <;> rfl

noncomputable def f_sem_fmut2_mut_pair : FnSem EmptyE :=
  fMut2SemDagFanout (θ_mutPair 2 3) [] (fun _ => none)

theorem fMut2MutPair_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (ax bx cy dy : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_fmut2_mut_pair [.pair (.lit (.int ax)) (.lit (.int bx)),
          .pair (.lit (.int cy)) (.lit (.int dy))]) (fun r => iprop(
        ⌜r.1 = .pair (.pair (.lit (.int ax)) (.lit (.int bx))) (.pair (.lit (.int cy)) (.lit (.int dy)))⌝ ∗
        ∃ b₀ b₁ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
          ⌜r.2 = [b₀, b₁, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
          (∀ (wx₀ wx₁ : Int), wpPure ⊤
            (b₀ [.pair (.lit (.int wx₀)) (.lit (.int wx₁))])
            (fun outs => iprop(⌜outs = [
              .pair (.lit (.int wx₀)) (.lit (.int wx₁)),
              .lit (.int wx₀), .lit (.int wx₁)]⌝))) ∗
          (∀ (wy₀ wy₁ : Int), wpPure ⊤
            (b₁ [.pair (.lit (.int wy₀)) (.lit (.int wy₁))])
            (fun outs => iprop(⌜outs = [
              .pair (.lit (.int wy₀)) (.lit (.int wy₁)),
              .lit (.int wy₀), .lit (.int wy₁)]⌝))) ∗
          (∀ (p₀ p₁ c₀ c₁ : Int), wpPure ⊤
            (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
            (fun outs => iprop(⌜outs = [.lit (.int p₀), .lit (.int p₁)]⌝))) ∗
          (∀ (wx wy : Int), wpPure ⊤
            (b_main₂ [.lit (.int wx), .lit (.int wy)])
            (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))) ∗
          (∀ (p₀ p₁ c₀ c₁ : Int), wpPure ⊤
            (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
            (fun outs => iprop(⌜outs = [.lit (.int p₀), .lit (.int p₁)]⌝))) ∗
          (∀ (wx wy : Int), wpPure ⊤
            (b_main₃ [.lit (.int wx), .lit (.int wy)])
            (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))))) := by
  istart
  unfold wpPure f_sem_fmut2_mut_pair fMut2SemDagFanout synthGenFnSemDagFanout
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _, _, _, _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %wx₀ %wx₁
        simp only [pickFinalRet, pickFinal, fMut2FinalHint_exit]
        conv => arg 2; arg 3; norm_itree_lhs
        try wp_val
      · isplitl []
        · iintro %wy₀ %wy₁
          simp only [pickFinalRet, pickFinal, fMut2FinalHint_exit]
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val
        · isplitl []
          · iintro %p₀ %p₁ %c₀ %c₁
            conv => arg 2; arg 3; norm_itree_lhs
            try wp_val
          · isplitl []
            · iintro %wx %wy
              simp only [pickFinalRet, pickFinal, fMut2FinalHint_exit]
              conv => arg 2; arg 3; norm_itree_lhs
              try wp_val
            · isplitl []
              · iintro %p₀ %p₁ %c₀ %c₁
                conv => arg 2; arg 3; norm_itree_lhs
                try wp_val
              · iintro %wx %wy
                simp only [pickFinalRet, pickFinal, fMut2FinalHint_exit]
                conv => arg 2; arg 3; norm_itree_lhs
                try wp_val

/-! ## Section 4: `choose_mut_pair` (`chooseGenDeriv` at `θ_mutPair 2 3`) -/

@[simp] private theorem pickRelBranch_cons_hit_mp {tps : List TyParamDecl} {relHint : RelHint tps}
    {p q : LLBCSharp.Outcome × GState} {qs : List (LLBCSharp.Outcome × GState)}
    (heq : p.1 = q.1) {h : StateRelGen tps p.2 q.2} (hopt : relHint p.2 q.2 = some h)
    (hex : ∃ q' ∈ q :: qs, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2)) :
    pickRelBranch relHint hex = ⟨⟨0, Nat.succ_pos _⟩, ⟨heq⟩, h⟩ := by
  simp only [pickRelBranch, findRelIdx?, heq, ↓reduceDIte, hopt]

private theorem validFanout_pickRelBranch_cons_hit_mp {tps : List TyParamDecl}
    {relHint : RelHint tps} {θ : TySubst}
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    {o₀ o₁ : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState} {qs : List (LLBCSharp.Outcome × GState)}
    {h : StateRelGen tps Ω₀ Ω₁} (hopt : relHint Ω₀ Ω₁ = some h)
    (hp : p = (o₀, Ω₀)) (hS : S = (o₁, Ω₁) :: qs) (heq : o₀ = o₁)
    (hex : ∃ q' ∈ S, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2))
    (hvalid : h.validFanout tps θ) :
    (pickRelBranch relHint hex).2.2.validFanout tps θ := by
  subst hp; subst hS; subst heq
  let w := pickRelBranch relHint hex
  have hw : w = ⟨⟨0, Nat.succ_pos _⟩, ⟨rfl⟩, h⟩ :=
    pickRelBranch_cons_hit_mp (p := (_, Ω₀)) (q := (_, Ω₁)) rfl hopt hex
  change w.2.2.validFanout tps θ
  generalize hw' : w = w' at hw
  subst hw
  exact hvalid

private theorem taintOk_pickRelBranch_cons_hit_mp {tps : List TyParamDecl}
    {relHint : RelHint tps} {ids : List LLBCSharp.AbsId} {b : Bool}
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    {o₀ o₁ : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState} {qs : List (LLBCSharp.Outcome × GState)}
    {h : StateRelGen tps Ω₀ Ω₁} (hopt : relHint Ω₀ Ω₁ = some h)
    (hp : p = (o₀, Ω₀)) (hS : S = (o₁, Ω₁) :: qs) (heq : o₀ = o₁)
    (hex : ∃ q' ∈ S, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2))
    (htok : StateRelGenTaintOk_fan ids b h) :
    StateRelGenTaintOk_fan ids b (pickRelBranch relHint hex).2.2 := by
  subst hp; subst hS; subst heq
  let w := pickRelBranch relHint hex
  have hw : w = ⟨⟨0, Nat.succ_pos _⟩, ⟨rfl⟩, h⟩ :=
    pickRelBranch_cons_hit_mp (p := (_, Ω₀)) (q := (_, Ω₁)) rfl hopt hex
  change StateRelGenTaintOk_fan ids b w.2.2
  generalize hw' : w = w' at hw
  subst hw
  exact htok

private theorem no_pending_splitPending_mutPair (R : List LLBC.RegionVar)
    (ℓ' : LLBC.Loan) (τ' : LLBCSharp.Ty) (R' : List LLBC.RegionVar) :
    AbsProj.pendingProjBorrows ℓ' τ' R' ∉
      (splitPendingByTyDag R
        (substGVal (θ_mutPair 2 3) (GVal.symB 7 (.tvar 0)))
        (substGTySym (θ_mutPair 2 3) (.tvar 0))).snd.snd := by
  intro h
  have h1 : substGVal (θ_mutPair 2 3) (GVal.symB 7 (.tvar 0)) =
      .symB 7 (.pair (.refMut 2 .int) (.refMut 3 .int)) := rfl
  have h2 : substGTySym (θ_mutPair 2 3) (.tvar 0) =
      .pair (.refMut 2 .int) (.refMut 3 .int) := rfl
  rw [h1, h2] at h
  simp only [splitPendingByTyDag] at h
  split at h <;> simp at h

private theorem choose_split_pairwise_aux (Ω : GState) (tgt : GSplitPendingTarget)
    (A_pipe : GRegionAbs) (htgt : tgt.R_reg = [10])
    (hlook : Ω.lookupAbs? tgt.pipeId = some A_pipe)
    (hreg : A_pipe.regions = [10]) (himp : A_pipe.isImplicit = true) :
    List.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg)
      (expandGSplitTargets chooseGenDecl.tyParams (θ_mutPair 2 3) Ω (.tvar 0) [tgt]) := by
  dsimp only [expandGSplitTargets]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hlook, htgt]
  have hmap : List.flatMap (mapRegion chooseGenDecl.tyParams (θ_mutPair 2 3)) [10] = [2, 3] := rfl
  have hty : substGTySym (θ_mutPair 2 3) (GTy.tvar 0) = .pair (.refMut 2 .int) (.refMut 3 .int) := rfl
  have hf1 : A_pipe.isErased chooseGenDecl.tyParams (θ_mutPair 2 3) = false := by
    simp [GRegionAbs.isErased, hreg, himp, hmap]
  have hf2 : A_pipe.isFannedOut = true := by
    simp [GRegionAbs.isFannedOut, hreg, himp]
  have hmap10 : mapRegion chooseGenDecl.tyParams (θ_mutPair 2 3) 10 = [2, 3] := rfl
  have hfr : A_pipe.fanoutRegions chooseGenDecl.tyParams (θ_mutPair 2 3) = [2, 3] := by
    simp [GRegionAbs.fanoutRegions, mapRegionDedup, hreg, hmap10]; decide
  simp only [hf1, hf2, hfr, Bool.false_eq_true, ↓reduceIte, hmap, hty,
    LLBCSharp.Ty.containsRegion, List.contains, List.elem]
  simp [List.pairwise_cons]

private theorem choose_eval_valid_mutPair :
    symEvalStmtGen_validFanout (fun _ _ => none) chooseRelHint
      (θ_mutPair 2 3) chooseGenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, GenDeriv.SOf, chooseGenDeriv]
  repeat' apply And.intro
  all_goals first
    | rfl
    | trivial
    | (intro _
       dsimp only [ReorgGen.splitPendingValidFanout]
       repeat' apply And.intro
       all_goals first
         | rfl
         | decide
         | (apply LLBCSharp.State.ext; · intro _; rfl; · decide)
         | (intro t ht; simp only [List.mem_singleton] at ht; subst ht
            exact ⟨_, rfl, rfl⟩)
         | (intro t ht; (conv at ht => rhs; cbv)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl <;> exact ⟨_, rfl, by decide, rfl, rfl⟩)
         | (intro B hB p hp ⟨hp1, hlo⟩
            rcases hlo with hlo | ⟨t, ht, ℓ', τ', R', hmem, hlo⟩
            · revert B hB p hp hp1 hlo; decide
            · exact no_pending_splitPending_mutPair _ _ _ _ hmem)
         | (intro t ht; (conv at ht => rhs; cbv)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl <;> decide)
         | exact choose_split_pairwise_aux _ _ _ rfl rfl rfl rfl
         | (intro ℓ_m hℓm; revert hℓm; decide))
    | (intro id v hlook
       have hmem := mem_of_list_lookup (k := id) (v := v) (l := choose_Ω₀.env) hlook
       first
       | exact (by decide : ∀ p ∈ choose_Ω₀.env, GVal.noSymB 5 p.2 = true) _ hmem
       | exact (by decide : ∀ p ∈ choose_Ω₀.env,
           GVal.symSizeMatches false (fun _ => 0) (θ_mutPair 2 3) 5 (GVal.lit (.bool true)) p.2 = true) _ hmem
       | exact (by decide : ∀ p ∈ choose_Ω₀.env,
           GVal.symSizeMatches false (fun _ => 0) (θ_mutPair 2 3) 5 (GVal.lit (.bool false)) p.2 = true) _ hmem)
    | (intro A hA v hv
       first
       | exact (by decide : ∀ A ∈ choose_Ω₀.abs, ∀ v ∈ A.vals, GVal.noSymB 5 v = true) A hA v hv
       | exact (by decide : ∀ A ∈ choose_Ω₀.abs, ∀ v ∈ A.vals,
           GVal.symSizeMatches false (fun _ => 0) (θ_mutPair 2 3) 5 (GVal.lit (.bool true)) v = true) A hA v hv
       | exact (by decide : ∀ A ∈ choose_Ω₀.abs, ∀ v ∈ A.vals,
           GVal.symSizeMatches false (fun _ => 0) (θ_mutPair 2 3) 5 (GVal.lit (.bool false)) v = true) A hA v hv)
    | (intro (i : Nat) hi
       rcases i with _ | _ | i
       · first
         | (exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
         | (refine validFanout_pickRelBranch_cons_hit_mp (relHint := chooseRelHint) (qs := []) chooseRelHint_t rfl rfl rfl _ ?_; solve_rel_valid_fanout)
         | (refine validFanout_pickRelBranch_cons_hit_mp (relHint := chooseRelHint) (qs := []) chooseRelHint_t_sub rfl rfl rfl _ ?_; solve_rel_valid_fanout)
         | (refine validFanout_pickRelBranch_cons_hit_mp (relHint := chooseRelHint) (qs := []) chooseRelHint_f_sub rfl rfl rfl _ ?_; solve_rel_valid_fanout)
       · first
         | (exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
         | (refine validFanout_pickRelBranch_cons_hit_mp (relHint := chooseRelHint) (qs := []) chooseRelHint_f rfl rfl rfl _ ?_; solve_rel_valid_fanout)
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
         solve_rel_valid_fanout
       · next hfind =>
         exfalso; revert hfind
         dsimp only [findRelBack?, chooseRelHint]
         (conv => arg 1; lhs; whnf)
         intro h; cases h)

noncomputable def chooseSemDagFanout (θ : TySubst)
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  synthGenFnSemDagFanout (fun _ _ => none) chooseRelHint prog fnEnv θ
    chooseGenDeriv chooseFinalHint

theorem chooseMutPair_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv chooseMutPairSafeDecl.toSymbolicFunDecl
      (chooseSemDagFanout (θ_mutPair 2 3) prog fnEnv) := by
  have hwf : FunDeclDagSubstWFFanout chooseGenDecl (θ_mutPair 2 3) :=
    dagSubstWF_fanout_single_tp0 (gfd := chooseGenDecl) [0] (by decide) (by decide)
      ⟨by solve_gty_bool, by solve_gty_bool, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_fanout_with (fun _ _ => none) chooseRelHint
    prog fnEnv (θ_mutPair 2 3) hwf chooseGenDeriv chooseFinalHint
    choose_eval_valid_mutPair ?_
    (heval_taint := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, GenDeriv.SOf, chooseGenDeriv,
        SymEvalStmtGenTaintOk_fan, SymEvalContGenTaintOk_fan]
      repeat' apply And.intro
      all_goals first
        | exact True.intro
        | (intro (i : Nat) hi
           rcases i with _ | _ | i
           · first
             | (exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
             | (refine taintOk_pickRelBranch_cons_hit_mp (relHint := chooseRelHint) (qs := []) chooseRelHint_t rfl rfl rfl _ ?_; solve_taint_ok)
             | (refine taintOk_pickRelBranch_cons_hit_mp (relHint := chooseRelHint) (qs := []) chooseRelHint_t_sub rfl rfl rfl _ ?_; solve_taint_ok)
             | (refine taintOk_pickRelBranch_cons_hit_mp (relHint := chooseRelHint) (qs := []) chooseRelHint_f_sub rfl rfl rfl _ ?_; solve_taint_ok)
           · first
             | (exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
             | (refine taintOk_pickRelBranch_cons_hit_mp (relHint := chooseRelHint) (qs := []) chooseRelHint_f rfl rfl rfl _ ?_; solve_taint_ok)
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
             solve_taint_ok
           · next hfind =>
             exfalso; revert hfind
             dsimp only [findRelBack?, chooseRelHint]
             (conv => arg 1; lhs; whnf)
             intro h; cases h))
    (hexit_taint := by
      intro p hp hret
      dsimp only [GenDeriv.SOf, GenDeriv.Ω₀Of, GenDeriv.hexitOf, chooseGenDeriv] at hp hret ⊢
      simp only [List.mem_singleton] at hp; subst hp
      dsimp only [pickFinalRet, pickFinal]
      rw [chooseFinalHint_exit]
      dsimp only [finalSymRelOf, chooseFinal]
      solve_taint_ok)
    (hsplit_taint := by
      dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, chooseGenDeriv,
        SymEvalStmtGenSplitTaintOk_fan, SymEvalContGenSplitTaintOk_fan]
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
  · solve_rel_valid_fanout
  · intro q hq c hc hne l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ chooseGenDecl.implicitRegions, x.snd = 10) q hq
    have hq1 : q.fst.id = 0 :=
      (by decide : ∀ x ∈ chooseGenDecl.implicitRegions, x.fst.id = 0) q hq
    rw [hq1] at hc
    have hcc : c = 2 ∨ c = 3 :=
      (by decide : ∀ x ∈ (LLBCSharp.toSymbolicTy (θ_mutPair 2 3 0)).allRegions, x = 2 ∨ x = 3) c hc
    rw [hqe] at hl; change l ∈ [GInternalLink.symProj 7 (.tvar 0)] at hl
    simp only [List.mem_singleton] at hl; subst hl
    rcases hcc with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro q hq _ l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ chooseGenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [GInternalLink.symProj 7 (.tvar 0)] at hl
    simp only [List.mem_singleton] at hl; subst hl
    decide
  · intro c hc
    have hce : c = 2 ∨ c = 3 :=
      (by decide : ∀ x ∈ (substGFunDeclAuto (θ_mutPair 2 3) chooseGenDecl).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2 ∨ x = 3) c hc
    rcases hce with rfl | rfl <;> rfl

noncomputable def f_sem_choose_mut_pair : FnSem EmptyE :=
  chooseSemDagFanout (θ_mutPair 2 3) [] (fun _ => none)

theorem chooseMutPair_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (ax bx cy dy : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_choose_mut_pair [.lit (.bool false),
          .pair (.lit (.int ax)) (.lit (.int bx)),
          .pair (.lit (.int cy)) (.lit (.int dy))]) (fun r => iprop(
        ⌜r.1 = .pair (.lit (.int cy)) (.lit (.int dy))⌝ ∗
        ∃ b₀ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
          ⌜r.2 = [b₀, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
          (∀ (w₀ w₁ : Int), wpPure ⊤
            (b₀ [.pair (.lit (.int w₀)) (.lit (.int w₁))])
            (fun outs => iprop(⌜outs = [
              .pair (.lit (.int ax)) (.lit (.int bx)),
              .pair (.lit (.int w₀)) (.lit (.int w₁)),
              .lit (.int w₀), .lit (.int w₁)]⌝))) ∗
          (∀ (p₀ p₁ c₀ : Int), wpPure ⊤
            (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀)])
            (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
          (∀ (wx wy : Int), wpPure ⊤
            (b_main₂ [.lit (.int wx), .lit (.int wy)])
            (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))) ∗
          (∀ (p₀ p₁ c₀ : Int), wpPure ⊤
            (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀)])
            (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
          (∀ (wx wy : Int), wpPure ⊤
            (b_main₃ [.lit (.int wx), .lit (.int wy)])
            (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))))) := by
  istart
  unfold wpPure f_sem_choose_mut_pair chooseSemDagFanout synthGenFnSemDagFanout
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _, _, _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %w₀ %w₁
        simp only [pickFinalRet, pickFinal, chooseFinalHint_exit]
        conv => arg 2; arg 3; norm_itree_lhs
        try wp_val
      · isplitl []
        · iintro %p₀ %p₁ %c₀
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val
        · isplitl []
          · iintro %wx %wy
            simp only [pickFinalRet, pickFinal, chooseFinalHint_exit]
            conv => arg 2; arg 3; norm_itree_lhs
            try wp_val
          · isplitl []
            · iintro %p₀ %p₁ %c₀
              conv => arg 2; arg 3; norm_itree_lhs
              try wp_val
            · iintro %wx %wy
              simp only [pickFinalRet, pickFinal, chooseFinalHint_exit]
              conv => arg 2; arg 3; norm_itree_lhs
              try wp_val

end LeanDev.LLBC.GenericSafeMultiInst
