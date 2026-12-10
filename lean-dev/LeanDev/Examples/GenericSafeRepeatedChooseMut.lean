import LeanDev.LLBCSharp.Generic.SubstTopFanout
import LeanDev.LLBCSharp.Generic.GenDerivs
import LeanDev.Examples.GenericSafeInstMulti
import LeanDev.Examples.NormITreeLhs
import LeanDev.Examples.NormITreeMulti
import LeanDev.Examples.Utils.BorrowCheckDag
import LeanDev.Examples.Utils.Ergonomics

/-!
# Repeated-Lifetime `choose` & Mixed-Borrow `swap` Adequacy (`Examples/GenericSafeRepeatedChooseMut.lean`)

Wave A companion file proving two closed, unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck`
theorems by instantiating `Decls.chooseGenDeriv` and `Decls.swapGenDeriv` directly via
`borrowChecksSafeNested_of_genDeriv_dag_fanout_with` (zero monomorphic `#compile_llbc_prog`):
1. `choose_same_mut_pair_adequate`: `choose<'0, (&'2 mut Int, &'2 mut Int)>`, returning `330`.
2. `swap_mixed_same_reg_adequate`: `swap<'0, (&'2 mut Int, &'2 Int)>`, returning `142`.
-/

namespace LeanDev.LLBC.GenericSafeRepeatedChooseMut

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.GenericSafeMultiInst
open LeanDev.LLBC.NormITreeMulti
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 0: Shared Fan-Out Helpers -/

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
    (h1 : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).all (fun p => decide (p.2.countBorrowMut ℓ ≤ 1)) = true := by decide)
    (h2 : ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filter (fun p => p.2.containsBorrowMut ℓ)).length ≤ 1 := by decide)
    (h3 : Ω.absCountBorrowMut ℓ = 0 := by decide)
    (hls : Ω.hasLoanShr ℓ = false := by decide)
    (hbs : Ω.hasBorrowShrRes ℓ = false := by decide) : Ω.ValidSubstLoan ℓ := by
  left
  have hclm : Ω.containsLoanMut ℓ := by
    simp only [LLBCSharp.State.hasLoanMut, Bool.or_eq_true, List.any_eq_true] at hlm
    rcases hlm with ⟨⟨id, v⟩, hmem, hlm⟩ | ⟨A, hA, hlm⟩
    · exact Or.inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem, hlm⟩
    · exact Or.inr ⟨A, hA, hlm⟩
  refine ⟨hclm, ⟨?_, ?_, by omega, ?_⟩,
    LLBCSharp.State.not_containsLoanShr_of_hasLoanShr_false hls,
    LLBCSharp.State.not_containsBorrowShrRes_of_hasBorrowShrRes_false hbs⟩
  · intro id v hget
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    rw [List.all_eq_true] at h1; simpa [decide_eq_true_eq] using h1 (id, v) hmem
  · intro id₁ id₂ v₁ v₂ hne hg₁ hg₂ hb₁
    cases hb₂ : v₂.containsBorrowMut ℓ with
    | false => rfl
    | true =>
      have hm₁ : (id₁, v₁) ∈ (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filter (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr ⟨(Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id₁) (v := v₁)).mpr hg₁, hb₁⟩
      have hm₂ : (id₂, v₂) ∈ (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filter (fun p => p.2.containsBorrowMut ℓ) :=
        List.mem_filter.mpr ⟨(Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id₂) (v := v₂)).mpr hg₂, hb₂⟩
      have hge := length_ge_two_of_mem_ne hm₁ hm₂ (fun h => hne (congrArg Prod.fst h)); omega
  · rintro ⟨_, hlt⟩; omega

private theorem mem_of_list_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β}
    {l : List (α × β)} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩; simp only [List.lookup] at h
    split at h
    · rename_i hbeq; simp only [Option.some.injEq] at h; subst h
      have := beq_iff_eq.mp hbeq; subst this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem dagSubstWF_fanout_single_tp0 {gfd : GFunDecl} {θ : TySubst}
    (outs : List LLBC.RegionVar) {rem : List (LLBC.RegionVar × List LLBC.Ty)}
    {remE : List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty)}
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
      SubstInitFinalDagFanout.tvarSymProjOk gfd.tyParams θ gfd.retTy = true ∧ gfd.outlives = [])
    (hnotin : 10 ∉ gfd.regions)
    (hout_dag : (LLBCSharp.toSymbolicTy (θ 0)).hasBorrows = true → ∀ rs ∈ outs, rs ∈ gfd.outerRegionsOfImplicit 10)
    (hdag : let fd := (substGFunDecl θ gfd rem remE).toSymbolicFunDecl
      ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []) ∧
      LLBCSharp.wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = true ∧
      (fd.hasMutSignature = false → fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) ∧ fd.isStage1bNested2Sig = false) :
    FunDeclDagSubstWFFanout gfd θ rem remE := by
  refine ⟨validTySubstMultiBool_sound hval, by simp [htps], ?_, ?_, ?_, ?_,
    h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2,
    ?_, hdag.1, hdag.2.1, hdag.2.2.1, hdag.2.2.2⟩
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
      | (intro _ h; cases h) | rfl | decide))

local macro "solve_gty_bool" : tactic =>
  `(tactic| (
    try (intro a b hp
         first
         | (simp only [swapGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hp;
            rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩)
         | (simp only [chooseGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false, Prod.mk.injEq] at hp;
            rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩))
    all_goals simp [swapGenDecl, chooseGenDecl,
      SubstInitFinalDagFanout.tvarIn, SubstInitFinalDagFanout.tvarInList,
      SubstInitFinalDagFanout.explicitRegsIn, SubstInitFinalDagFanout.explicitRegsInList,
      SubstInitFinalDagFanout.adtTyArgsNoBorrows, SubstInitFinalDagFanout.adtTyArgsNoBorrowsList, GTy.hasBorrowsOf]))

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

@[simp] private theorem pickRelBranch_cons_hit {tps : List TyParamDecl} {relHint : RelHint tps}
    {p q : LLBCSharp.Outcome × GState} {qs : List (LLBCSharp.Outcome × GState)}
    (heq : p.1 = q.1) {h : StateRelGen tps p.2 q.2} (hopt : relHint p.2 q.2 = some h)
    (hex : ∃ q' ∈ q :: qs, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2)) :
    pickRelBranch relHint hex = ⟨⟨0, Nat.succ_pos _⟩, ⟨heq⟩, h⟩ := by
  simp only [pickRelBranch, findRelIdx?, heq, ↓reduceDIte, hopt]

private theorem validFanout_pickRelBranch_cons_hit {tps : List TyParamDecl} {relHint : RelHint tps} {θ : TySubst}
    {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)} {o₀ o₁ : LLBCSharp.Outcome}
    {Ω₀ Ω₁ : GState} {qs : List (LLBCSharp.Outcome × GState)} {h : StateRelGen tps Ω₀ Ω₁}
    (hopt : relHint Ω₀ Ω₁ = some h) (hp : p = (o₀, Ω₀)) (hS : S = (o₁, Ω₁) :: qs) (heq : o₀ = o₁)
    (hex : ∃ q' ∈ S, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2)) (hvalid : h.validFanout tps θ) :
    (pickRelBranch relHint hex).2.2.validFanout tps θ := by
  subst hp; subst hS; subst heq; let w := pickRelBranch relHint hex
  have hw : w = ⟨⟨0, Nat.succ_pos _⟩, ⟨rfl⟩, h⟩ := pickRelBranch_cons_hit (p := (_, Ω₀)) (q := (_, Ω₁)) rfl hopt hex
  change w.2.2.validFanout tps θ; generalize hw' : w = w' at hw; subst hw; exact hvalid

private theorem taintOk_pickRelBranch_cons_hit {tps : List TyParamDecl} {relHint : RelHint tps}
    {ids : List LLBCSharp.AbsId} {b : Bool} {p : LLBCSharp.Outcome × GState} {S : List (LLBCSharp.Outcome × GState)}
    {o₀ o₁ : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState} {qs : List (LLBCSharp.Outcome × GState)}
    {h : StateRelGen tps Ω₀ Ω₁} (hopt : relHint Ω₀ Ω₁ = some h) (hp : p = (o₀, Ω₀))
    (hS : S = (o₁, Ω₁) :: qs) (heq : o₀ = o₁) (hex : ∃ q' ∈ S, p.1 = q'.1 ∧ Nonempty (StateRelGen tps p.2 q'.2))
    (htok : StateRelGenTaintOk_fan ids b h) : StateRelGenTaintOk_fan ids b (pickRelBranch relHint hex).2.2 := by
  subst hp; subst hS; subst heq; let w := pickRelBranch relHint hex
  have hw : w = ⟨⟨0, Nat.succ_pos _⟩, ⟨rfl⟩, h⟩ := pickRelBranch_cons_hit (p := (_, Ω₀)) (q := (_, Ω₁)) rfl hopt hex
  change StateRelGenTaintOk_fan ids b w.2.2; generalize hw' : w = w' at hw; subst hw; exact htok

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) := fun _ _ => none

private def rseq : List LLBC.Stmt → LLBC.Stmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (rseq rest)

local elab "cbv_norm_val " stx:term : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tm ← Lean.Elab.Term.elabTerm stx none
  Lean.withOptions (fun o => Lean.Meta.Tactic.Cbv.cbv.maxSteps.set o 1000000) do
    match ← Lean.Meta.Tactic.Cbv.cbvEntry tm with
    | .step e' _ _ _ => g.assign e'
    | .rfl _ _ => g.assign tm

/-! ## Section 1: `choose_same_mut_pair_adequate` (`choose<'0, (&'2 mut Int, &'2 mut Int)>`, `330`) -/

def θ_sameMutPair : TySubst := fun _ => .pair (.refMut 2 .int) (.refMut 2 .int)

abbrev sameMutPairTy : LLBC.Ty := .pair (.refMut 2 .int) (.refMut 2 .int)

def chooseSameMutPairSafeDecl : SafeFunDecl :=
  let rTy : LLBC.Ty := .refMut 0 sameMutPairTy
  { decl :=
      { name := "choose"
        regions := [0, 2]
        params := [("b", .bool), ("x", rTy), ("y", rTy)]
        locals := []
        retVar := "ret"
        retTy := rTy
        outlives := [(2, 0)]
        body :=
          .seq
            (.ite (.copy (.var "b" .bool))
              (.assign (.var "ret" rTy) (.op (.move (.var "x" rTy))))
              (.assign (.var "ret" rTy) (.op (.move (.var "y" rTy)))))
            .ret }
    remSlotTys := [(2, [.pair .int .int])]
    remEdgeSlotTys := [] }

theorem chooseSameMutPairSafeDecl_wf :
    funDeclDagSigWF chooseSameMutPairSafeDecl.toSymbolicFunDecl = true := by decide

private theorem no_pending_splitPending_sameMutPair (R : List LLBC.RegionVar)
    (ℓ' : LLBC.Loan) (τ' : LLBCSharp.Ty) (R' : List LLBC.RegionVar) :
    AbsProj.pendingProjBorrows ℓ' τ' R' ∉
      (splitPendingByTyDag R
        (substGVal θ_sameMutPair (GVal.symB 7 (.tvar 0)))
        (substGTySym θ_sameMutPair (.tvar 0))).snd.snd := by
  intro h
  have h1 : substGVal θ_sameMutPair (GVal.symB 7 (.tvar 0)) =
      .symB 7 (.pair (.refMut 2 .int) (.refMut 2 .int)) := rfl
  have h2 : substGTySym θ_sameMutPair (.tvar 0) =
      .pair (.refMut 2 .int) (.refMut 2 .int) := rfl
  rw [h1, h2] at h
  simp only [splitPendingByTyDag] at h
  split at h <;> simp at h

private theorem choose_split_pairwise_sameMutPair (Ω : GState) (tgt : GSplitPendingTarget)
    (A_pipe : GRegionAbs) (htgt : tgt.R_reg = [10])
    (hlook : Ω.lookupAbs? tgt.pipeId = some A_pipe)
    (hreg : A_pipe.regions = [10]) (himp : A_pipe.isImplicit = true) :
    List.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg)
      (expandGSplitTargets chooseGenDecl.tyParams θ_sameMutPair Ω (.tvar 0) [tgt]) := by
  dsimp only [expandGSplitTargets]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hlook, htgt]
  have hmap : List.flatMap (mapRegion chooseGenDecl.tyParams θ_sameMutPair) [10] = [2, 2] := rfl
  have hty : substGTySym θ_sameMutPair (GTy.tvar 0) = .pair (.refMut 2 .int) (.refMut 2 .int) := rfl
  have hf1 : A_pipe.isErased chooseGenDecl.tyParams θ_sameMutPair = false := by
    simp [GRegionAbs.isErased, hreg, himp, hmap]
  have hf2 : A_pipe.isFannedOut = true := by
    simp [GRegionAbs.isFannedOut, hreg, himp]
  have hmap10 : mapRegion chooseGenDecl.tyParams θ_sameMutPair 10 = [2, 2] := rfl
  have hfr : A_pipe.fanoutRegions chooseGenDecl.tyParams θ_sameMutPair = [2] := by
    simp [GRegionAbs.fanoutRegions, mapRegionDedup, hreg, hmap10]; decide
  simp only [hf1, hf2, hfr, Bool.false_eq_true, ↓reduceIte, hmap, hty,
    LLBCSharp.Ty.containsRegion, List.contains, List.elem]
  simp

private theorem choose_eval_valid_sameMutPair :
    symEvalStmtGen_validFanout (fun _ _ => none) chooseRelHint
      θ_sameMutPair chooseGenDeriv.hevalOf := by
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
            simp only [List.mem_singleton] at ht; subst ht
            exact ⟨_, rfl, by decide, rfl, rfl⟩)
         | (intro B hB p hp ⟨hp1, hlo⟩
            rcases hlo with hlo | ⟨t, ht, ℓ', τ', R', hmem, hlo⟩
            · revert B hB p hp hp1 hlo; decide
            · exact no_pending_splitPending_sameMutPair _ _ _ _ hmem)
         | (intro t ht; (conv at ht => rhs; cbv)
            simp only [List.mem_singleton] at ht; subst ht; decide)
         | exact choose_split_pairwise_sameMutPair _ _ _ rfl rfl rfl rfl
         | (intro ℓ_m hℓm; revert hℓm; decide))
    | (intro id v hlook
       have hmem := mem_of_list_lookup (k := id) (v := v) (l := choose_Ω₀.env) hlook
       first
       | exact (by decide : ∀ p ∈ choose_Ω₀.env, GVal.noSymB 5 p.2 = true) _ hmem
       | exact (by decide : ∀ p ∈ choose_Ω₀.env,
           GVal.symSizeMatches false (fun _ => 0) θ_sameMutPair 5 (GVal.lit (.bool true)) p.2 = true) _ hmem
       | exact (by decide : ∀ p ∈ choose_Ω₀.env,
           GVal.symSizeMatches false (fun _ => 0) θ_sameMutPair 5 (GVal.lit (.bool false)) p.2 = true) _ hmem)
    | (intro A hA v hv
       first
       | exact (by decide : ∀ A ∈ choose_Ω₀.abs, ∀ v ∈ A.vals, GVal.noSymB 5 v = true) A hA v hv
       | exact (by decide : ∀ A ∈ choose_Ω₀.abs, ∀ v ∈ A.vals,
           GVal.symSizeMatches false (fun _ => 0) θ_sameMutPair 5 (GVal.lit (.bool true)) v = true) A hA v hv
       | exact (by decide : ∀ A ∈ choose_Ω₀.abs, ∀ v ∈ A.vals,
           GVal.symSizeMatches false (fun _ => 0) θ_sameMutPair 5 (GVal.lit (.bool false)) v = true) A hA v hv)
    | (intro (i : Nat) hi
       rcases i with _ | _ | i
       · first
         | (exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
         | (refine validFanout_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_t rfl rfl rfl _ ?_; solve_rel_valid_fanout)
         | (refine validFanout_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_t_sub rfl rfl rfl _ ?_; solve_rel_valid_fanout)
         | (refine validFanout_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_f_sub rfl rfl rfl _ ?_; solve_rel_valid_fanout)
       · first
         | (exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
         | (refine validFanout_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_f rfl rfl rfl _ ?_; solve_rel_valid_fanout)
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

theorem chooseSameMutPair_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv chooseSameMutPairSafeDecl.toSymbolicFunDecl
      (chooseSemDagFanout θ_sameMutPair [(2, [.pair .int .int])] prog fnEnv) := by
  have hwf : FunDeclDagSubstWFFanout chooseGenDecl θ_sameMutPair [(2, [.pair .int .int])] [] :=
    dagSubstWF_fanout_single_tp0 (gfd := chooseGenDecl) [0] (by decide) (by decide)
      ⟨by solve_gty_bool, by solve_gty_bool, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_fanout_with (fun _ _ => none) chooseRelHint
    prog fnEnv θ_sameMutPair [(2, [.pair .int .int])] [] hwf chooseGenDeriv chooseFinalHint
    choose_eval_valid_sameMutPair ?_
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
             | (refine taintOk_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_t rfl rfl rfl _ ?_; solve_taint_ok)
             | (refine taintOk_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_t_sub rfl rfl rfl _ ?_; solve_taint_ok)
             | (refine taintOk_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_f_sub rfl rfl rfl _ ?_; solve_taint_ok)
           · first
             | (exfalso; simp only [List.length_cons, List.length_nil] at hi; omega)
             | (refine taintOk_pickRelBranch_cons_hit (relHint := chooseRelHint) (qs := []) chooseRelHint_f rfl rfl rfl _ ?_; solve_taint_ok)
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
    have hcc : c = 2 :=
      (by decide : ∀ x ∈ (LLBCSharp.toSymbolicTy (θ_sameMutPair 0)).allRegions, x = 2) c hc
    rw [hqe] at hl; change l ∈ [GInternalLink.symProj 7 (.tvar 0)] at hl
    simp only [List.mem_singleton] at hl; subst hl
    subst hcc; exact ⟨by decide, by decide⟩
  · intro q hq _ l hl
    have hqe : q.snd = 10 :=
      (by decide : ∀ x ∈ chooseGenDecl.implicitRegions, x.snd = 10) q hq
    rw [hqe] at hl; change l ∈ [GInternalLink.symProj 7 (.tvar 0)] at hl
    simp only [List.mem_singleton] at hl; subst hl
    decide
  · intro c hc
    have hce : c = 2 :=
      (by decide : ∀ x ∈ (substGFunDecl θ_sameMutPair chooseGenDecl [(2, [.pair .int .int])] []).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2) c hc
    subst hce; rfl

noncomputable def f_sem_choose_same_mut_pair : FnSem EmptyE :=
  chooseSemDagFanout θ_sameMutPair [(2, [.pair .int .int])] [] (fun _ => none)

private abbrev chooseSameSpec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (ax bx cy dy : Int) :
    LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE) → IProp LLBC.Iris.LLBCS :=
  fun r => iprop(
    ⌜r.1 = .pair (.lit (.int ax)) (.lit (.int bx))⌝ ∗
    ∃ b₀ b_pipe₂ b_main₂, ⌜r.2 = [b₀, b_pipe₂, b_main₂]⌝ ∗
      (∀ (w₀ w₁ : Int), wpPure ⊤ (b₀ [.pair (.lit (.int w₀)) (.lit (.int w₁))])
        (fun outs => iprop(⌜outs = [.pair (.lit (.int w₀)) (.lit (.int w₁)),
          .pair (.lit (.int cy)) (.lit (.int dy)), .pair (.lit (.int w₀)) (.lit (.int w₁))]⌝))) ∗
      (∀ (p₀₀ p₀₁ p₁₀ p₁₁ c₀₀ c₀₁ : Int), wpPure ⊤
        (b_pipe₂ [.pair (.lit (.int p₀₀)) (.lit (.int p₀₁)),
                  .pair (.lit (.int p₁₀)) (.lit (.int p₁₁)),
                  .pair (.lit (.int c₀₀)) (.lit (.int c₀₁))])
        (fun outs => iprop(⌜outs = [.pair (.lit (.int p₀₀)) (.lit (.int p₀₁)),
          .pair (.lit (.int p₁₀)) (.lit (.int p₁₁))]⌝))) ∗
      (∀ (wx₀ wx₁ wy₀ wy₁ : Int), wpPure ⊤
        (b_main₂ [.pair (.lit (.int wx₀)) (.lit (.int wx₁)),
                  .pair (.lit (.int wy₀)) (.lit (.int wy₁))])
        (fun outs => iprop(⌜outs = [.pair (.lit (.int wx₀)) (.lit (.int wx₁)),
          .pair (.lit (.int wy₀)) (.lit (.int wy₁))]⌝))))

theorem chooseSameMutPair_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (ax bx cy dy : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_choose_same_mut_pair [.lit (.bool true),
          .pair (.lit (.int ax)) (.lit (.int bx)),
          .pair (.lit (.int cy)) (.lit (.int dy))]) (chooseSameSpec ax bx cy dy) := by
  istart
  unfold wpPure f_sem_choose_same_mut_pair chooseSemDagFanout synthGenFnSemDagFanout
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %w₀ %w₁
        unfold wpPure
        simp only [pickFinalRet, pickFinal, chooseFinalHint_exit]
        conv => arg 2; arg 3; norm_itree_lhs
        try wp_val
      · isplitl []
        · iintro %p₀₀ %p₀₁ %p₁₀ %p₁₁ %c₀₀ %c₀₁
          unfold wpPure
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val
        · iintro %wx₀ %wx₁ %wy₀ %wy₁
          unfold wpPure
          simp only [pickFinalRet, pickFinal, chooseFinalHint_exit]
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val

private def mainChooseB0 : LLBC.Stmt :=
  let (x1, y1, x2, y2) := (Var.of "x1" .int, Var.of "y1" .int, Var.of "x2" .int, Var.of "y2" .int)
  let (rx1, ry1, rx2, ry2) :=
    (Var.of "rx1" (.refMut 2 .int), Var.of "ry1" (.refMut 2 .int),
     Var.of "rx2" (.refMut 2 .int), Var.of "ry2" (.refMut 2 .int))
  let (p1, p2) := (Var.of "p1" sameMutPairTy, Var.of "p2" sameMutPairTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 sameMutPairTy), Var.of "rp2" (.refMut 0 sameMutPairTy))
  let r := Var.of "r" (.refMut 0 sameMutPairTy)
  rseq [x1.assign_to (i 10), y1.assign_to (i 20), x2.assign_to (i 5), y2.assign_to (i 25),
    rx1.assign_to (x1.borrowed Mut), ry1.assign_to (y1.borrowed Mut),
    rx2.assign_to (x2.borrowed Mut), ry2.assign_to (y2.borrowed Mut),
    p1.assign_to (p rx1.moved ry1.moved), p2.assign_to (p rx2.moved ry2.moved),
    rp1.assign_to (p1.borrowed Mut), rp2.assign_to (p2.borrowed Mut),
    call r "choose" [Ergonomics.b true, rp1.moved, rp2.moved]]

private def mainChooseB1 : LLBC.Stmt :=
  let (x1, c1, r) := (Var.of "x1" .int, Var.of "c1" .bool, Var.of "r" (.refMut 0 sameMutPairTy))
  rseq [(r.deref.proj .fst).deref.assign_to (i 100), (r.deref.proj .snd).deref.assign_to (i 200),
    c1.assign_to (x1.copied.eq (i 100))]

private def mainChooseB2 : LLBC.Stmt :=
  let (x1, y1, x2, y2) := (Var.of "x1" .int, Var.of "y1" .int, Var.of "x2" .int, Var.of "y2" .int)
  let (c2, c3, c4) := (Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool)
  let (acc1, acc2, ret) := (Var.of "acc1" .int, Var.of "acc2" .int, Var.of "ret" .int)
  rseq [c2.assign_to (y1.copied.eq (i 200)), c3.assign_to (x2.copied.eq (i 5)),
    c4.assign_to (y2.copied.eq (i 25)), acc1.assign_to (x1.copied.add y1.copied),
    acc2.assign_to (x2.copied.add y2.copied), ret.assign_to (acc1.copied.add acc2.copied)]

private def mainChooseBLast : LLBC.Stmt :=
  let (c1, c2, c3, c4) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool)
  rseq [assert_ c1.copied, assert_ c2.copied, assert_ c3.copied, assert_ c4.copied, .ret]

def mainChooseSameMutPairDecl : LLBC.FunDecl :=
  let (x1, y1, x2, y2) := (Var.of "x1" .int, Var.of "y1" .int, Var.of "x2" .int, Var.of "y2" .int)
  let (rx1, ry1, rx2, ry2) :=
    (Var.of "rx1" (.refMut 2 .int), Var.of "ry1" (.refMut 2 .int),
     Var.of "rx2" (.refMut 2 .int), Var.of "ry2" (.refMut 2 .int))
  let (p1, p2) := (Var.of "p1" sameMutPairTy, Var.of "p2" sameMutPairTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 sameMutPairTy), Var.of "rp2" (.refMut 0 sameMutPairTy))
  let r := Var.of "r" (.refMut 0 sameMutPairTy)
  let (c1, c2, c3, c4) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool)
  let (acc1, acc2, ret) := (Var.of "acc1" .int, Var.of "acc2" .int, Var.of "ret" .int)
  { name := "main_choose_same_mut_pair", regions := [0, 2], params := [],
    locals := [x1.decl, y1.decl, x2.decl, y2.decl, rx1.decl, ry1.decl, rx2.decl, ry2.decl,
      p1.decl, p2.decl, rp1.decl, rp2.decl, r.decl, c1.decl, c2.decl, c3.decl, c4.decl, acc1.decl, acc2.decl]
    retVar := ret, retTy := .int, body := [mainChooseB0, mainChooseB1, mainChooseB2].foldr .seq mainChooseBLast }

def mainChooseSameMutPairProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [chooseSameMutPairSafeDecl, SafeFunDecl.ofDecl mainChooseSameMutPairDecl]

private def mainChooseΩ₀ : LLBCSharp.State :=
  ((SafeFunDecl.ofDecl mainChooseSameMutPairDecl).toSymbolicFunDecl.initStateAuto?.get rfl).2
private def mainChooseB0Res (fnEnv : FnEnv EmptyE) :
    List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseSameMutPairProg fnEnv
    (R := FnRetData EmptyE) mainChooseΩ₀ (toSymbolicStmt mainChooseB0) "ret").getD ([], fun _ => none)
private def mainChooseΩ₁ : LLBCSharp.State := by
  cbv_norm_val ((mainChooseB0Res (fun _ => none)).1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainChooseB0_eq (fnEnv : FnEnv EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseSameMutPairProg fnEnv (R := FnRetData EmptyE)
      mainChooseΩ₀ (toSymbolicStmt mainChooseB0) "ret" = some ([(.unit, mainChooseΩ₁)], (mainChooseB0Res fnEnv).2) := by rfl
private def mainChooseB1Res : List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainChooseSameMutPairProg
    (fun _ => none) (R := FnRetData EmptyE) mainChooseΩ₁ (toSymbolicStmt mainChooseB1) "ret").getD ([], fun _ => none)
private def mainChooseΩ₂ : LLBCSharp.State := by
  cbv_norm_val (mainChooseB1Res.1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainChooseB1_eq (fnEnv : FnEnv EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseSameMutPairProg fnEnv (R := FnRetData EmptyE)
      mainChooseΩ₁ (toSymbolicStmt mainChooseB1) "ret" = some ([(.unit, mainChooseΩ₂)], mainChooseB1Res.2) := by rfl
private def mainChooseB2Res : List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainChooseSameMutPairProg
    (fun _ => none) (R := FnRetData EmptyE) mainChooseΩ₂ (toSymbolicStmt mainChooseB2) "ret").getD ([], fun _ => none)
private def mainChooseΩ₃ : LLBCSharp.State := by
  cbv_norm_val (mainChooseB2Res.1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainChooseB2_eq (fnEnv : FnEnv EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseSameMutPairProg fnEnv (R := FnRetData EmptyE)
      mainChooseΩ₂ (toSymbolicStmt mainChooseB2) "ret" = some ([(.unit, mainChooseΩ₃)], mainChooseB2Res.2) := by rfl
private def mainChooseBLastRes : List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainChooseSameMutPairProg
    (fun _ => none) (R := FnRetData EmptyE) mainChooseΩ₃ (toSymbolicStmt mainChooseBLast) "ret").getD ([], fun _ => none)
private theorem mainChooseBLast_eq (fnEnv : FnEnv EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainChooseSameMutPairProg fnEnv (R := FnRetData EmptyE)
      mainChooseΩ₃ (toSymbolicStmt mainChooseBLast) "ret" = some (mainChooseBLastRes.1, mainChooseBLastRes.2) := by rfl
private def mainChooseK : List (ContITree EmptyE (FnRetData EmptyE)) := by
  cbv_norm_val (finalContsITree? (E := EmptyE)
    (SafeFunDecl.ofDecl mainChooseSameMutPairDecl).toSymbolicFunDecl mainChooseΩ₀ mainChooseBLastRes.1).getD []
private theorem mainChooseK_eq :
    finalContsITree? (E := EmptyE) (SafeFunDecl.ofDecl mainChooseSameMutPairDecl).toSymbolicFunDecl
      mainChooseΩ₀ mainChooseBLastRes.1 = some mainChooseK := by rfl
private def mainChooseKLast : ContITree EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (mainChooseBLastRes.2 mainChooseK).getD (fun _ => ITree.panic)
private def mainChooseK2 (k : ContITree EmptyE (FnRetData EmptyE)) : ContITree EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (mainChooseB2Res.2 [k]).getD (fun _ => ITree.panic)
private def mainChooseK1 (k : ContITree EmptyE (FnRetData EmptyE)) : ContITree EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (mainChooseB1Res.2 [k]).getD (fun _ => ITree.panic)

def mainChooseSameMutPairSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  initSymWrapITree (SafeFunDecl.ofDecl mainChooseSameMutPairDecl).toSymbolicFunDecl [0, 2] [] mainChooseΩ₀.abs
    (((mainChooseB0Res fnEnv).2 [mainChooseK1 (mainChooseK2 mainChooseKLast)]).getD (fun _ => ITree.panic))

private theorem mainChooseB0_app (fnEnv : FnEnv EmptyE) (k : ContITree EmptyE (FnRetData EmptyE)) :
    (mainChooseB0Res fnEnv).2 [k] = some (((mainChooseB0Res fnEnv).2 [k]).getD (fun _ => ITree.panic)) := by
  dsimp only [mainChooseB0Res]; cases fnEnv "choose" <;> rfl

theorem mainChooseSameMutPair_borrowChecksSafeNested (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested mainChooseSameMutPairProg fnEnv
      (SafeFunDecl.ofDecl mainChooseSameMutPairDecl).toSymbolicFunDecl (mainChooseSameMutPairSem fnEnv) := by
  have hinit : (SafeFunDecl.ofDecl mainChooseSameMutPairDecl).toSymbolicFunDecl.initStateAuto? =
      some ([], mainChooseΩ₀) := rfl
  obtain ⟨hlen, hbranches⟩ := finalContsITree?_spec mainChooseK_eq rfl
  have hkLast : mainChooseBLastRes.2 mainChooseK = some mainChooseKLast := by rfl
  have hk2 : mainChooseB2Res.2 [mainChooseKLast] = some (mainChooseK2 mainChooseKLast) := by rfl
  have hk1 : mainChooseB1Res.2 [mainChooseK2 mainChooseKLast] = some (mainChooseK1 (mainChooseK2 mainChooseKLast)) := by rfl
  have he_last := symEvalStmtITree_of_evalStmtWithPolicyITree? (mainChooseBLast_eq fnEnv) hkLast
  have he_2 := SymEvalStmtITree.seq
    (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainChooseB2_eq fnEnv) hk2)
    (by simpa using SymEvalContITree.consUnit he_last (.nil _))
  have he_1 := SymEvalStmtITree.seq
    (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainChooseB1_eq fnEnv) hk1)
    (by simpa using SymEvalContITree.consUnit he_2 (.nil _))
  have he_0 := SymEvalStmtITree.seq
    (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainChooseB0_eq fnEnv) (mainChooseB0_app fnEnv _))
    (by simpa using SymEvalContITree.consUnit he_1 (.nil _))
  exact borrowChecksSafeNested_of_flat_compiled
    ⟨(SafeFunDecl.ofDecl mainChooseSameMutPairDecl).toSymbolicFunDecl.regions,
      (SafeFunDecl.ofDecl mainChooseSameMutPairDecl).toSymbolicFunDecl.extAbs,
      [], mainChooseΩ₀, mainChooseBLastRes.1, mainChooseK, _,
      initSym_of_initStateAuto? hinit, he_0, hlen,
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ => rfl), hbranches, rfl⟩

private def chooseSameBody (f_sem_choose : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE)) := by
  cbv_norm_val (initSymWrapITree
    (SafeFunDecl.ofDecl mainChooseSameMutPairDecl).toSymbolicFunDecl [0, 2] [] mainChooseΩ₀.abs
    (((mainChooseB0Res (fun nm => if nm == "choose" then some f_sem_choose else none)).2
      [mainChooseK1 (mainChooseK2 mainChooseKLast)]).getD (fun _ => ITree.panic)) [])

private theorem chooseSameBody_eq (f_sem_choose : FnSem EmptyE) :
    mainChooseSameMutPairSem (fun nm => if nm == "choose" then some f_sem_choose else none) [] =
      chooseSameBody f_sem_choose := rfl

private theorem mainChooseSameMutPair_wp [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS]
    (f_sem_choose : FnSem EmptyE)
    (hwp_choose : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (ax bx cy dy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_choose [.lit (.bool true),
            .pair (.lit (.int ax)) (.lit (.int bx)),
            .pair (.lit (.int cy)) (.lit (.int dy))]) (chooseSameSpec ax bx cy dy)) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainChooseSameMutPairSem (fun nm => if nm == "choose" then some f_sem_choose else none) [])
        (fun r => iprop(⌜r.1 = .lit (.int 330)⌝)) := by
  istart
  rw [chooseSameBody_eq f_sem_choose]
  dsimp only [chooseSameBody]
  step_wp_itree_dag
  wp_step_later
  wp_bind
  gen_wp_cont
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := chooseSameSpec 10 20 5 25))
  · iintro %res ⟨%hres, %b₀, %b_pipe₂, %b_main₂, %hbacks, Hb₀, Hb_pipe₂, Hb_main₂⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks; subst hres hbacks hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    ispecialize Hb₀ $$ %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = [
        .pair (.lit (.int 100)) (.lit (.int 200)),
        .pair (.lit (.int 5)) (.lit (.int 25)),
        .pair (.lit (.int 100)) (.lit (.int 200))]⌝))) $$ [Hb_pipe₂ Hb_main₂] Hb₀
    iintro %outs₀ %houts₀; subst houts₀ hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    ispecialize Hb_pipe₂ $$ %(100 : Int) %(200 : Int) %(5 : Int) %(25 : Int) %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = [
        .pair (.lit (.int 100)) (.lit (.int 200)),
        .pair (.lit (.int 5)) (.lit (.int 25))]⌝))) $$ [Hb_main₂] Hb_pipe₂
    iintro %outs_p2 %houts_p2; subst houts_p2 hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    ispecialize Hb_main₂ $$ %(100 : Int) %(200 : Int) %(5 : Int) %(25 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = [
        .pair (.lit (.int 100)) (.lit (.int 200)),
        .pair (.lit (.int 5)) (.lit (.int 25))]⌝))) $$ [] Hb_main₂
    iintro %outs_m2 %houts_m2; subst houts_m2 hk_wp; dsimp only
    step_wp_itree_dag
  · iapply (hwp_choose 10 20 5 25)

theorem choose_same_mut_pair_adequate :
    let lp := multiCallerLinkedProg chooseSameMutPairSafeDecl mainChooseSameMutPairDecl
      f_sem_choose_same_mut_pair
      (mainChooseSameMutPairSem (fun nm => if nm == "choose" then some f_sem_choose_same_mut_pair else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_same_mut_pair" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 330)]) :=
  multiCallerDag_adequate_of_wp chooseSameMutPairSafeDecl mainChooseSameMutPairDecl
    f_sem_choose_same_mut_pair mainChooseSameMutPairSem 330
    chooseSameMutPairSafeDecl_wf (by decide) (by decide) (by decide)
    (chooseSameMutPair_borrowChecksSafeNested _ _)
    (mainChooseSameMutPair_borrowChecksSafeNested _)
    (hwp := fun [_] => mainChooseSameMutPair_wp f_sem_choose_same_mut_pair
      (fun [_] ax bx cy dy => chooseSameMutPair_wp_spec ax bx cy dy))

/-! ## Section 2: `swap_mixed_same_reg_adequate` (`swap<'0, (&'2 mut Int, &'2 Int)>`, `142`) -/

def θ_mixedSameReg : TySubst := fun _ => .pair (.refMut 2 .int) (.ref 2 .int)

abbrev mixedSameRegTy : LLBC.Ty := .pair (.refMut 2 .int) (.ref 2 .int)

def swapMixedSameRegSafeDecl : SafeFunDecl :=
  let rTy : LLBC.Ty := .refMut 0 mixedSameRegTy
  let pTy : LLBC.Ty := .pair rTy rTy
  { decl :=
      { name := "swap"
        regions := [0, 2]
        params := [("x", rTy), ("y", rTy)]
        locals := []
        retVar := "ret"
        retTy := pTy
        outlives := [(2, 0)]
        body :=
          .seq
            (.assign (.var "ret" pTy)
              (.op (.pair (.move (.var "y" rTy)) (.move (.var "x" rTy)))))
            .ret }
    remSlotTys := []
    remEdgeSlotTys := [] }

theorem swapMixedSameRegSafeDecl_wf :
    funDeclDagSigWF swapMixedSameRegSafeDecl.toSymbolicFunDecl = true := by decide

private theorem swap_eval_valid_fanout (θ : TySubst) :
    symEvalStmtGen_validFanout (fun _ _ => none) (fun _ _ => none)
      θ swapGenDeriv.hevalOf := by
  dsimp only [GenDeriv.hevalOf, swapGenDeriv]
  repeat' constructor
  all_goals first | rfl | trivial

theorem swapMixedSameReg_borrowChecksSafeNested (prog : LLBCSharp.Prog) (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested prog fnEnv swapMixedSameRegSafeDecl.toSymbolicFunDecl
      (swapSemDagFanout θ_mixedSameReg prog fnEnv) := by
  have hwf : FunDeclDagSubstWFFanout swapGenDecl θ_mixedSameReg [] [] :=
    dagSubstWF_fanout_single_tp0 (gfd := swapGenDecl) [0] (by decide) (by decide)
      ⟨by solve_gty_bool, by solve_gty_bool, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by solve_gty_bool, by solve_gty_bool,
        by decide, by decide, by decide, rfl⟩
      (by decide) (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩
  refine borrowChecksSafeNested_of_genDeriv_dag_fanout_with (fun _ _ => none) (fun _ _ => none)
    prog fnEnv θ_mixedSameReg [] [] hwf swapGenDeriv swapFinalHint
    (swap_eval_valid_fanout θ_mixedSameReg) ?_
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
    have hce : c = 2 :=
      (by decide : ∀ x ∈ (substGFunDecl θ_mixedSameReg swapGenDecl [] []).toSymbolicFunDecl.nestedInnerRegionsDag,
        x = 2) c hc
    subst hce; rfl

noncomputable def f_sem_swap_mixed_same_reg : FnSem EmptyE :=
  swapSemDagFanout θ_mixedSameReg [] (fun _ => none)

private abbrev swapMixedSpec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (m₁ s₁ m₂ s₂ : Int) :
    LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE) → IProp LLBC.Iris.LLBCS :=
  fun r => iprop(
    ⌜r.1 = .pair (.pair (.lit (.int m₂)) (.lit (.int s₂))) (.pair (.lit (.int m₁)) (.lit (.int s₁)))⌝ ∗
    ∃ b₀ b_pipe₂ b_main₂, ⌜r.2 = [b₀, b_pipe₂, b_main₂]⌝ ∗
      (∀ (u₀₀ u₀₁ u₁₀ u₁₁ : Int), wpPure ⊤
        (b₀ [.pair (.lit (.int u₀₀)) (.lit (.int u₀₁)), .pair (.lit (.int u₁₀)) (.lit (.int u₁₁))])
        (fun outs => iprop(⌜outs = [.pair (.lit (.int u₁₀)) (.lit (.int u₁₁)),
          .pair (.lit (.int u₀₀)) (.lit (.int u₀₁)), .lit (.int u₀₀), .lit (.int u₁₀)]⌝))) ∗
      (∀ (p₀ p₁ c₀ c₁ : Int), wpPure ⊤
        (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
        (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
      (∀ (wx wy : Int), wpPure ⊤ (b_main₂ [.lit (.int wx), .lit (.int wy)])
        (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))))

theorem swapMixedSameReg_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (m₁ s₁ m₂ s₂ : Int) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (f_sem_swap_mixed_same_reg [.pair (.lit (.int m₁)) (.lit (.int s₁)),
          .pair (.lit (.int m₂)) (.lit (.int s₂))]) (swapMixedSpec m₁ s₁ m₂ s₂) := by
  istart
  unfold wpPure f_sem_swap_mixed_same_reg swapSemDagFanout synthGenFnSemDagFanout
  conv => arg 2; arg 3; norm_itree_lhs
  try wp_val
  imodintro
  isplitl []
  · ipureintro; trivial
  · iexists _, _, _
    isplitl []
    · ipureintro; rfl
    · isplitl []
      · iintro %u₀₀ %u₀₁ %u₁₀ %u₁₁
        unfold wpPure
        simp only [pickFinalRet, pickFinal, swapFinalHint_exit]
        conv => arg 2; arg 3; norm_itree_lhs
        try wp_val
      · isplitl []
        · iintro %p₀ %p₁ %c₀ %c₁
          unfold wpPure
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val
        · iintro %wx %wy
          unfold wpPure
          simp only [pickFinalRet, pickFinal, swapFinalHint_exit]
          conv => arg 2; arg 3; norm_itree_lhs
          try wp_val

private def mainSwapMixedB0 : LLBC.Stmt :=
  let (m1, s1, m2, s2) := (Var.of "m1" .int, Var.of "s1" .int, Var.of "m2" .int, Var.of "s2" .int)
  let (rm1, rs1, rm2, rs2) :=
    (Var.of "rm1" (.refMut 2 .int), Var.of "rs1" (.ref 2 .int),
     Var.of "rm2" (.refMut 2 .int), Var.of "rs2" (.ref 2 .int))
  let (p1, p2) := (Var.of "p1" mixedSameRegTy, Var.of "p2" mixedSameRegTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 mixedSameRegTy), Var.of "rp2" (.refMut 0 mixedSameRegTy))
  let res := Var.of "res" (.pair (.refMut 0 mixedSameRegTy) (.refMut 0 mixedSameRegTy))
  rseq [
    m1.assign_to (i 1), s1.assign_to (i 10), m2.assign_to (i 2), s2.assign_to (i 32),
    rm1.assign_to (m1.borrowed Mut), rs1.assign_to (s1.borrowed Shr),
    rm2.assign_to (m2.borrowed Mut), rs2.assign_to (s2.borrowed Shr),
    p1.assign_to (p rm1.moved rs1.moved), p2.assign_to (p rm2.moved rs2.moved),
    rp1.assign_to (p1.borrowed Mut), rp2.assign_to (p2.borrowed Mut),
    call res "swap" [rp1.moved, rp2.moved]
  ]

private def mainSwapMixedB12 : LLBC.Stmt :=
  let res := Var.of "res" (.pair (.refMut 0 mixedSameRegTy) (.refMut 0 mixedSameRegTy))
  let tmp := Var.of "tmp" .int
  rseq [
    tmp.assign_to (.op ((res.toPlace.proj .fst).deref.proj .snd).deref.copied),
    ((res.toPlace.proj .fst).deref.proj .fst).deref.assign_to (tmp.copied.add (i 68)),
    tmp.assign_to (.op ((res.toPlace.proj .snd).deref.proj .snd).deref.copied),
    ((res.toPlace.proj .snd).deref.proj .fst).deref.assign_to (tmp.copied.add (i 32))
  ]

private def mainSwapMixedB3 : LLBC.Stmt :=
  let (m2, c1) := (Var.of "m2" .int, Var.of "c1" .bool)
  c1.assign_to (m2.copied.eq (i 100))

private def mainSwapMixedB4 : LLBC.Stmt :=
  let (m1, s1, m2, s2) := (Var.of "m1" .int, Var.of "s1" .int, Var.of "m2" .int, Var.of "s2" .int)
  let (c2, c3, c4, ret) := (Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool, Var.of "ret" .int)
  rseq [
    c2.assign_to (m1.copied.eq (i 42)),
    c3.assign_to (s1.copied.eq (i 10)),
    c4.assign_to (s2.copied.eq (i 32)),
    ret.assign_to (m1.copied.add m2.copied)
  ]

private def mainSwapMixedBLast : LLBC.Stmt :=
  let (c1, c2, c3, c4) := (Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool)
  rseq [assert_ c1.copied, assert_ c2.copied, assert_ c3.copied, assert_ c4.copied, .ret]

def mainSwapMixedSameRegDecl : LLBC.FunDecl :=
  let (m1, s1, m2, s2) := (Var.of "m1" .int, Var.of "s1" .int, Var.of "m2" .int, Var.of "s2" .int)
  let (rm1, rs1, rm2, rs2) :=
    (Var.of "rm1" (.refMut 2 .int), Var.of "rs1" (.ref 2 .int),
     Var.of "rm2" (.refMut 2 .int), Var.of "rs2" (.ref 2 .int))
  let (p1, p2) := (Var.of "p1" mixedSameRegTy, Var.of "p2" mixedSameRegTy)
  let (rp1, rp2) := (Var.of "rp1" (.refMut 0 mixedSameRegTy), Var.of "rp2" (.refMut 0 mixedSameRegTy))
  let res := Var.of "res" (.pair (.refMut 0 mixedSameRegTy) (.refMut 0 mixedSameRegTy))
  let (tmp, c1, c2, c3, c4, ret) :=
    (Var.of "tmp" .int, Var.of "c1" .bool, Var.of "c2" .bool, Var.of "c3" .bool, Var.of "c4" .bool, Var.of "ret" .int)
  { name := "main_swap_mixed_same_reg"
    regions := [0, 2]
    params := []
    locals := [m1.decl, s1.decl, m2.decl, s2.decl, rm1.decl, rs1.decl, rm2.decl, rs2.decl,
      p1.decl, p2.decl, rp1.decl, rp2.decl, res.decl, tmp.decl, c1.decl, c2.decl, c3.decl, c4.decl]
    retVar := ret
    retTy := .int
    body := [mainSwapMixedB0, mainSwapMixedB12, mainSwapMixedB3, mainSwapMixedB4].foldr
      .seq mainSwapMixedBLast }

def mainSwapMixedSameRegProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [swapMixedSameRegSafeDecl, SafeFunDecl.ofDecl mainSwapMixedSameRegDecl]

private def mainSwapMixedΩ₀ : LLBCSharp.State :=
  ((SafeFunDecl.ofDecl mainSwapMixedSameRegDecl).toSymbolicFunDecl.initStateAuto?.get rfl).2
private def mainSwapMixedB0Res (fnEnv : FnEnv EmptyE) :
    List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? noPol [0, 2] 50 mainSwapMixedSameRegProg fnEnv
    (R := FnRetData EmptyE) mainSwapMixedΩ₀ (toSymbolicStmt mainSwapMixedB0) "ret").getD ([], fun _ => none)
private def mainSwapMixedΩ₁ : LLBCSharp.State := by
  cbv_norm_val ((mainSwapMixedB0Res (fun _ => none)).1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainSwapMixedB0_eq (fnEnv : FnEnv EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainSwapMixedSameRegProg fnEnv (R := FnRetData EmptyE)
      mainSwapMixedΩ₀ (toSymbolicStmt mainSwapMixedB0) "ret" = some ([(.unit, mainSwapMixedΩ₁)], (mainSwapMixedB0Res fnEnv).2) := by rfl
private def mainSwapMixedB12Res : List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainSwapMixedSameRegProg
    (fun _ => none) (R := FnRetData EmptyE) mainSwapMixedΩ₁ (toSymbolicStmt mainSwapMixedB12) "ret").getD ([], fun _ => none)
private def mainSwapMixedΩ₃ : LLBCSharp.State := by
  cbv_norm_val (mainSwapMixedB12Res.1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainSwapMixedB12_eq (fnEnv : FnEnv EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainSwapMixedSameRegProg fnEnv (R := FnRetData EmptyE)
      mainSwapMixedΩ₁ (toSymbolicStmt mainSwapMixedB12) "ret" = some ([(.unit, mainSwapMixedΩ₃)], mainSwapMixedB12Res.2) := by rfl

private def swapMixedB3Pol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) :=
  fun _ _ => some
    [.splitPendingMut 6, .splitPendingMut 7, .endAbsNested 3,
     .expandSymPair (.step (.id (.unnamed 17)) .borrowMut),
     .expandSymRefMut (.step (.step (.id (.unnamed 17)) .borrowMut) .fst),
     .endMut 4, .endMut 12, .expandSymRef (.step (.id (.var "p1")) .snd),
     .endShrBor 12, .endShrLoan 12,
     .expandSymPair (.step (.id (.unnamed 18)) .borrowMut),
     .expandSymRefMut (.step (.step (.id (.unnamed 18)) .borrowMut) .fst),
     .endMut 5, .endMut 12, .expandSymRef (.step (.id (.var "p2")) .snd),
     .endShrBor 12, .endShrLoan 12, .endAbsNested 5,
     .endShrBor 8, .endShrLoan 8, .endMut 9, .endShrBor 10, .endShrLoan 10, .endMut 11,
     .endAbs 4, .endMut 2]

private def mainSwapMixedB3Res : List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) swapMixedB3Pol [0, 2] 50 mainSwapMixedSameRegProg
    (fun _ => none) (R := FnRetData EmptyE) mainSwapMixedΩ₃ (toSymbolicStmt mainSwapMixedB3) "ret").getD ([], fun _ => none)
private def mainSwapMixedΩ₄ : LLBCSharp.State := by
  cbv_norm_val (mainSwapMixedB3Res.1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainSwapMixedB3_eq (fnEnv : FnEnv EmptyE) :
    evalStmtWithPolicyITree? swapMixedB3Pol [0, 2] 50 mainSwapMixedSameRegProg fnEnv (R := FnRetData EmptyE)
      mainSwapMixedΩ₃ (toSymbolicStmt mainSwapMixedB3) "ret" = some ([(.unit, mainSwapMixedΩ₄)], mainSwapMixedB3Res.2) := by rfl
private def mainSwapMixedB4Res : List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainSwapMixedSameRegProg
    (fun _ => none) (R := FnRetData EmptyE) mainSwapMixedΩ₄ (toSymbolicStmt mainSwapMixedB4) "ret").getD ([], fun _ => none)
private def mainSwapMixedΩ₅ : LLBCSharp.State := by
  cbv_norm_val (mainSwapMixedB4Res.1.head?.getD (.unit, LLBCSharp.State.empty)).2
private theorem mainSwapMixedB4_eq (fnEnv : FnEnv EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainSwapMixedSameRegProg fnEnv (R := FnRetData EmptyE)
      mainSwapMixedΩ₄ (toSymbolicStmt mainSwapMixedB4) "ret" = some ([(.unit, mainSwapMixedΩ₅)], mainSwapMixedB4Res.2) := by rfl
private def mainSwapMixedBLastRes : List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (evalStmtWithPolicyITree? (E := EmptyE) noPol [0, 2] 50 mainSwapMixedSameRegProg
    (fun _ => none) (R := FnRetData EmptyE) mainSwapMixedΩ₅ (toSymbolicStmt mainSwapMixedBLast) "ret").getD ([], fun _ => none)
private theorem mainSwapMixedBLast_eq (fnEnv : FnEnv EmptyE) :
    evalStmtWithPolicyITree? noPol [0, 2] 50 mainSwapMixedSameRegProg fnEnv (R := FnRetData EmptyE)
      mainSwapMixedΩ₅ (toSymbolicStmt mainSwapMixedBLast) "ret" = some (mainSwapMixedBLastRes.1, mainSwapMixedBLastRes.2) := by rfl
private def mainSwapMixedK : List (ContITree EmptyE (FnRetData EmptyE)) := by
  cbv_norm_val (finalContsITree? (E := EmptyE)
    (SafeFunDecl.ofDecl mainSwapMixedSameRegDecl).toSymbolicFunDecl mainSwapMixedΩ₀ mainSwapMixedBLastRes.1).getD []
private theorem mainSwapMixedK_eq :
    finalContsITree? (E := EmptyE) (SafeFunDecl.ofDecl mainSwapMixedSameRegDecl).toSymbolicFunDecl
      mainSwapMixedΩ₀ mainSwapMixedBLastRes.1 = some mainSwapMixedK := by rfl
private def mainSwapMixedKLast : ContITree EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (mainSwapMixedBLastRes.2 mainSwapMixedK).getD (fun _ => ITree.panic)
private def mainSwapMixedK4 (k : ContITree EmptyE (FnRetData EmptyE)) : ContITree EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (mainSwapMixedB4Res.2 [k]).getD (fun _ => ITree.panic)
private def mainSwapMixedK3 (k : ContITree EmptyE (FnRetData EmptyE)) : ContITree EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (mainSwapMixedB3Res.2 [k]).getD (fun _ => ITree.panic)
private def mainSwapMixedK12 (k : ContITree EmptyE (FnRetData EmptyE)) : ContITree EmptyE (FnRetData EmptyE) := by
  cbv_norm_val (mainSwapMixedB12Res.2 [k]).getD (fun _ => ITree.panic)

def mainSwapMixedSameRegSem (fnEnv : FnEnv EmptyE) : FnSem EmptyE :=
  initSymWrapITree
    (SafeFunDecl.ofDecl mainSwapMixedSameRegDecl).toSymbolicFunDecl [0, 2] [] mainSwapMixedΩ₀.abs
    (((mainSwapMixedB0Res fnEnv).2
      [mainSwapMixedK12 (mainSwapMixedK3 (mainSwapMixedK4 mainSwapMixedKLast))]).getD
      (fun _ => ITree.panic))

private theorem mainSwapMixedB0_app (fnEnv : FnEnv EmptyE) (k : ContITree EmptyE (FnRetData EmptyE)) :
    (mainSwapMixedB0Res fnEnv).2 [k] =
      some (((mainSwapMixedB0Res fnEnv).2 [k]).getD (fun _ => ITree.panic)) := by
  dsimp only [mainSwapMixedB0Res]; cases fnEnv "swap" <;> rfl

theorem mainSwapMixedSameReg_borrowChecksSafeNested (fnEnv : FnEnv EmptyE) :
    BorrowChecksSafeNested mainSwapMixedSameRegProg fnEnv
      (SafeFunDecl.ofDecl mainSwapMixedSameRegDecl).toSymbolicFunDecl (mainSwapMixedSameRegSem fnEnv) := by
  have hinit : (SafeFunDecl.ofDecl mainSwapMixedSameRegDecl).toSymbolicFunDecl.initStateAuto? =
      some ([], mainSwapMixedΩ₀) := rfl
  obtain ⟨hlen, hbranches⟩ := finalContsITree?_spec mainSwapMixedK_eq rfl
  have hkLast : mainSwapMixedBLastRes.2 mainSwapMixedK = some mainSwapMixedKLast := by rfl
  have hk4 : mainSwapMixedB4Res.2 [mainSwapMixedKLast] = some (mainSwapMixedK4 mainSwapMixedKLast) := by rfl
  have hk3 : mainSwapMixedB3Res.2 [mainSwapMixedK4 mainSwapMixedKLast] =
      some (mainSwapMixedK3 (mainSwapMixedK4 mainSwapMixedKLast)) := by rfl
  have hk12 : mainSwapMixedB12Res.2 [mainSwapMixedK3 (mainSwapMixedK4 mainSwapMixedKLast)] =
      some (mainSwapMixedK12 (mainSwapMixedK3 (mainSwapMixedK4 mainSwapMixedKLast))) := by rfl
  have he_last := symEvalStmtITree_of_evalStmtWithPolicyITree? (mainSwapMixedBLast_eq fnEnv) hkLast
  have he_4 := SymEvalStmtITree.seq
    (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainSwapMixedB4_eq fnEnv) hk4)
    (by simpa using SymEvalContITree.consUnit he_last (.nil _))
  have he_3 := SymEvalStmtITree.seq
    (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainSwapMixedB3_eq fnEnv) hk3)
    (by simpa using SymEvalContITree.consUnit he_4 (.nil _))
  have he_12 := SymEvalStmtITree.seq
    (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainSwapMixedB12_eq fnEnv) hk12)
    (by simpa using SymEvalContITree.consUnit he_3 (.nil _))
  have he_0 := SymEvalStmtITree.seq
    (symEvalStmtITree_of_evalStmtWithPolicyITree? (mainSwapMixedB0_eq fnEnv) (mainSwapMixedB0_app fnEnv _))
    (by simpa using SymEvalContITree.consUnit he_12 (.nil _))
  exact borrowChecksSafeNested_of_flat_compiled
    ⟨(SafeFunDecl.ofDecl mainSwapMixedSameRegDecl).toSymbolicFunDecl.regions,
      (SafeFunDecl.ofDecl mainSwapMixedSameRegDecl).toSymbolicFunDecl.extAbs,
      [], mainSwapMixedΩ₀, mainSwapMixedBLastRes.1, mainSwapMixedK, _,
      initSym_of_initStateAuto? hinit, he_0, hlen,
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ => rfl), hbranches, rfl⟩

private def swapMixedBody (f_sem_swap : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE)) := by
  cbv_norm_val (initSymWrapITree
    (SafeFunDecl.ofDecl mainSwapMixedSameRegDecl).toSymbolicFunDecl [0, 2] [] mainSwapMixedΩ₀.abs
    (((mainSwapMixedB0Res (fun nm => if nm == "swap" then some f_sem_swap else none)).2
      [mainSwapMixedK12 (mainSwapMixedK3 (mainSwapMixedK4 mainSwapMixedKLast))]).getD
      (fun _ => ITree.panic)) [])

private theorem swapMixedBody_eq (f_sem_swap : FnSem EmptyE) :
    mainSwapMixedSameRegSem (fun nm => if nm == "swap" then some f_sem_swap else none) [] =
      swapMixedBody f_sem_swap := rfl

private theorem mainSwapMixedSameReg_wp [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS]
    (f_sem_swap : FnSem EmptyE)
    (hwp_swap : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (m₁ s₁ m₂ s₂ : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_swap [.pair (.lit (.int m₁)) (.lit (.int s₁)),
            .pair (.lit (.int m₂)) (.lit (.int s₂))]) (swapMixedSpec m₁ s₁ m₂ s₂)) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainSwapMixedSameRegSem (fun nm => if nm == "swap" then some f_sem_swap else none) [])
        (fun r => iprop(⌜r.1 = .lit (.int 142)⌝)) := by
  istart
  rw [swapMixedBody_eq f_sem_swap]
  dsimp only [swapMixedBody]
  step_wp_itree_dag
  wp_step_later
  wp_bind
  gen_wp_cont
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := swapMixedSpec 1 10 2 32))
  · iintro %res ⟨%hres, %b₀, %b_pipe₂, %b_main₂, %hbacks, Hb₀, Hb_pipe₂, Hb_main₂⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks; subst hres hbacks hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    ispecialize Hb₀ $$ %(100 : Int) %(32 : Int) %(42 : Int) %(10 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = [
        .pair (.lit (.int 42)) (.lit (.int 10)),
        .pair (.lit (.int 100)) (.lit (.int 32)),
        .lit (.int 100), .lit (.int 42)]⌝))) $$ [Hb_pipe₂ Hb_main₂] Hb₀
    iintro %outs₀ %houts₀; subst houts₀ hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    ispecialize Hb_pipe₂ $$ %(42 : Int) %(100 : Int) %(100 : Int) %(42 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = [.lit (.int 100), .lit (.int 42)]⌝))) $$ [Hb_main₂] Hb_pipe₂
    iintro %outs_p2 %houts_p2; subst houts_p2 hk_wp; dsimp only
    step_wp_itree_dag; wp_bind; gen_wp_cont
    ispecialize Hb_main₂ $$ %(100 : Int) %(42 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun (outs : List LLBC.DataVal) => iprop(⌜outs = [.lit (.int 42), .lit (.int 100)]⌝))) $$ [] Hb_main₂
    iintro %outs_m2 %houts_m2; subst houts_m2 hk_wp; dsimp only
    step_wp_itree_dag
  · iapply (hwp_swap 1 10 2 32)

theorem swap_mixed_same_reg_adequate :
    let lp := multiCallerLinkedProg swapMixedSameRegSafeDecl mainSwapMixedSameRegDecl
      f_sem_swap_mixed_same_reg
      (mainSwapMixedSameRegSem (fun nm => if nm == "swap" then some f_sem_swap_mixed_same_reg else none))
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mixed_same_reg" [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int 142)]) :=
  multiCallerDag_adequate_of_wp swapMixedSameRegSafeDecl mainSwapMixedSameRegDecl
    f_sem_swap_mixed_same_reg mainSwapMixedSameRegSem 142
    swapMixedSameRegSafeDecl_wf (by decide) (by decide) (by decide)
    (swapMixedSameReg_borrowChecksSafeNested _ _)
    (mainSwapMixedSameReg_borrowChecksSafeNested _)
    (hwp := fun [_] => mainSwapMixedSameReg_wp f_sem_swap_mixed_same_reg
      (fun [_] m₁ s₁ m₂ s₂ => swapMixedSameReg_wp_spec m₁ s₁ m₂ s₂))

end LeanDev.LLBC.GenericSafeRepeatedChooseMut
