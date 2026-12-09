import LeanDev.LLBCSharp.Generic.SubstTopNestedCall
import LeanDev.LLBCSharp.Generic.BoxLeakGenDeriv
import LeanDev.Examples.GenericSafeAdequacyBoxLeak

/-!
# Closed Unconditional End-to-End `PL.Iris` Adequacy for Generic `leak_and_swap` (`Examples/GenericSafeInstBoxLeak.lean`)

Stage 4 flagship end-to-end instances:
1. Lowers the single polymorphic `leakAndSwapGenDeriv` (`Generic/BoxLeakGenDeriv.lean`) via
   `borrowChecksSafeNested_of_genDeriv_flat_nc_with` (`Generic/SubstTopNestedCall.lean`) for any
   borrow-free (`'static`) concrete type `τ`.
2. Cleanly reduces `lasSynthFnSem τ` to the composition of `boxLeakValSem` and `memSwapSem`.
3. Connects to `Examples/GenericSafeAdequacyBoxLeak.lean` to export two closed, unconditional
   `_root_.Iris.ProgramLogic.adequate .NotStuck` theorems:
   - `leak_and_swap_int_adequate` (`T = Int`)
   - `leak_and_swap_cell_adequate` (`T = Cell<Int>`)
-/

namespace LeanDev.LLBC.GenericSafe

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic
open LeanDev.LLBCSharp.Generic.BoxLeak
open LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.BoxLeakValLib
open LeanDev.LLBC.MemSwapLib
open LeanDev.LLBC.GenericSafeBoxLeakCallers
open LeanDev.LLBC.GenericSafeAdequacyBoxLeak
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Parametric `FunDeclFlatSubstWF` & `BorrowChecksSafeNested` for `leak_and_swap` -/

private theorem leakAndSwapFinalHint_exit :
    leakAndSwapFinalHint las_Ω_exit = some ⟨lasFinalState, lasFinal⟩ := by
  simp only [leakAndSwapFinalHint, dite_true]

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

private theorem las_concrete_validSubstLoan {tps : List TyParamDecl} {θ : TySubst}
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

private theorem explicitRegScoped_las (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    (r : LLBC.RegionVar) :
    SubstInstSig.ExplicitRegScoped leakAndSwapGenDecl.tyParams (fun _ => τ) r := by
  refine ⟨fun tp htp => ?_, fun tp htp => ?_⟩
  · simp only [leakAndSwapGenDecl, List.mem_singleton] at htp; subst htp; simp
  · simp only [leakAndSwapGenDecl, List.mem_singleton] at htp; subst htp
    rw [allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ ht_hb]; simp

private theorem noMutAroundBorrows_las (τ : LLBC.Ty) :
    (∀ p ∈ leakAndSwapGenDecl.params,
      noMutAroundBorrows leakAndSwapGenDecl.tyParams (fun _ => τ) p.2 = true) ∧
    noMutAroundBorrows leakAndSwapGenDecl.tyParams (fun _ => τ) leakAndSwapGenDecl.retTy = true := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [leakAndSwapGenDecl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [noMutAroundBorrows]
  · simp [leakAndSwapGenDecl, noMutAroundBorrows]
    exact ⟨by decide, Or.inl (by decide)⟩

private theorem las_flatSubstWF (τ : LLBC.Ty)
    (hval : ValidTySubst leakAndSwapGenDecl.tyParams leakAndSwapGenDecl.regions (fun _ => τ)) :
    FunDeclFlatSubstWF leakAndSwapGenDecl (fun _ => τ) := by
  have hnm := noMutAroundBorrows_las τ
  refine ⟨hval, by decide, ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, by decide, by decide,
    hnm.1, hnm.2, by decide, by decide, rfl, ?_⟩
  · intro tp htp hnb'; simp only [leakAndSwapGenDecl, List.mem_singleton] at htp; subst htp; cases hnb'
  · intro tp htp _; simp only [leakAndSwapGenDecl, List.mem_singleton] at htp; subst htp; rfl
  · intro tp htp r_tp hr; simp only [leakAndSwapGenDecl, List.mem_singleton] at htp; subst htp; cases hr
  · intro tp htp tp' htp' hne _; simp only [leakAndSwapGenDecl, List.mem_singleton] at htp htp'; subst htp htp'; exact absurd rfl hne
  · intro tp htp hnb'; simp only [leakAndSwapGenDecl, List.mem_singleton] at htp; subst htp; cases hnb'
  · intro tp htp hnb'; simp only [leakAndSwapGenDecl, List.mem_singleton] at htp; subst htp; cases hnb'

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
  | _, _, .endMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | _, _, .endShrBorrow _ _ _ _ _ _ => true
  | _, _, .endSharedLoan _ _ _ _ _ _ => true
  | _, _, .activateReserved _ _ _ _ _ _ _ _ _ _ _ _ _ => true
  | _, _, .endAbstraction _ _ _ _ _ hrel _ _ => releaseNoShr hrel
  | _, _, .endAbstractionNested _ _ _ _ hrel _ _ _ => releaseNoShr hrel
  | _, _, .splitPendingMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => false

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
  | endMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨trivial, trivial⟩
  | endShrBorrow _ _ _ _ _ _ => exact ⟨trivial, trivial⟩
  | endSharedLoan _ _ _ _ _ _ => exact ⟨trivial, trivial⟩
  | activateReserved _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨trivial, trivial⟩
  | endAbstraction _ _ _ _ _ hrel _ _ =>
    refine ⟨trivial, fun _ => ?_⟩
    dsimp only
    rw [lowerReleaseValsAux_shrPairs_nil θ hrel hn _]; rfl
  | endAbstractionNested _ _ _ _ hrel _ _ _ =>
    refine ⟨trivial, fun _ => ?_⟩
    dsimp only
    rw [lowerReleaseValsAux_shrPairs_nil θ hrel hn _]; rfl
  | splitPendingMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hn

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

private theorem callExpectedChildTys_boxLeakVal (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_cor : ∀ r, (toSymbolicTy τ).collectNestedOuterRegions r = []) :
    LLBCSharp.nestedInnerRegionsOf (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.regions
      ((boxLeakValSigOf τ "box_leak_val").toSymbolicStub.params.map Prod.snd)
      (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.retTy = [] ∧
    (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.callExpectedChildTys = [[]] := by
  have hpair := nestedInner_nil_of_collect_nil
    (regions := (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.regions)
    (params := (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.params)
    (retTy := (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.retTy) (fun r hr => by
      simp only [LLBC.FunSig.toSymbolicStub, List.mem_singleton] at hr; subst hr
      simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.collectNestedOuterRegions, ht_cor 0])
  refine ⟨hpair.2, ?_⟩
  have hni : (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.nestedInnerRegions = [] := hpair.1
  dsimp only [LLBCSharp.FunDecl.callExpectedChildTys]
  rw [hni]
  simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter, hnb]

private theorem callExpectedChildTys_memSwap (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_cor : ∀ r, (toSymbolicTy τ).collectNestedOuterRegions r = []) :
    LLBCSharp.nestedInnerRegionsOf (memSwapSigOf τ "mem_swap").toSymbolicStub.regions
      ((memSwapSigOf τ "mem_swap").toSymbolicStub.params.map Prod.snd)
      (memSwapSigOf τ "mem_swap").toSymbolicStub.retTy = [] ∧
    (memSwapSigOf τ "mem_swap").toSymbolicStub.callExpectedChildTys = [[], []] := by
  have hpair := nestedInner_nil_of_collect_nil
    (regions := (memSwapSigOf τ "mem_swap").toSymbolicStub.regions)
    (params := (memSwapSigOf τ "mem_swap").toSymbolicStub.params)
    (retTy := (memSwapSigOf τ "mem_swap").toSymbolicStub.retTy) (fun r _ => by
      simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
        LLBCSharp.Ty.collectNestedOuterRegions, hnb, ht_cor])
  refine ⟨hpair.2, ?_⟩
  have hni : (memSwapSigOf τ "mem_swap").toSymbolicStub.nestedInnerRegions = [] := hpair.1
  dsimp only [LLBCSharp.FunDecl.callExpectedChildTys]
  rw [hni]
  simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
    LLBCSharp.FunDecl.outerChildDataTysAt, LLBCSharp.Ty.nestedMutInnerDataTysForOuter]

private theorem las_valid (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (ht_cor : ∀ r, (toSymbolicTy τ).collectNestedOuterRegions r = [])
    (prog : LLBCSharp.Prog)
    (hbox : prog.findFun? "box_leak_val" = some (boxLeakValSigOf τ "box_leak_val").toSymbolicStub)
    (hswap : prog.findFun? "mem_swap" = some (memSwapSigOf τ "mem_swap").toSymbolicStub) :
    symEvalStmtGen_valid_nc leakAndSwapReorgHint leakAndSwapRelHint prog
      leakAndSwapGenDecl.regions (fun _ => τ) leakAndSwapGenDeriv.hevalOf := by
  have hno_ns : ∀ tp ∈ leakAndSwapGenDecl.tyParams, (toSymbolicTy τ).noNestedMutInSum = true :=
    fun _ _ => noNestedMutInSum_of_hasBorrows_false (toSymbolicTy τ) hnb
  have hno_b : ∀ tp ∈ leakAndSwapGenDecl.tyParams, tp.noBorrows = false →
      SubstInstSig.flatTvarShapeOk false (toSymbolicTy τ) = true := by
    intro tp htp hnb'; simp only [leakAndSwapGenDecl, List.mem_singleton] at htp; subst htp; cases hnb'
  have hno_er : ∀ (sigRet : GTy) tp, tp ∈ leakAndSwapGenDecl.tyParams → tp.noBorrows = false →
      ∀ r_tp ∈ tp.implicitRegion,
        (sigRet.nestedMutInnerDataTysGen leakAndSwapGenDecl.tyParams r_tp).isEmpty = false →
        ∀ c ∈ (substGTySym (fun _ => τ) (.tvar tp.id)).allRegions,
          LLBCSharp.giveBackDataTy? [c] (substGTySym (fun _ => τ) (.tvar tp.id)) =
            some (LLBCSharp.eraseTyData (substGTySym (fun _ => τ) (.tvar tp.id))) := by
    intro _ tp htp hnb'; simp only [leakAndSwapGenDecl, List.mem_singleton] at htp; subst htp; cases hnb'
  have hchild_box := callExpectedChildTys_boxLeakVal τ hnb ht_cor
  have hchild_swap := callExpectedChildTys_memSwap τ hnb ht_cor
  dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, GenDeriv.SOf, leakAndSwapGenDeriv]
  conv => whnf
  simp only [symEvalStmtGen_valid_nc, symEvalContGen_valid_nc]
  refine ⟨?_, ?_, trivial⟩
  · -- las_step1: box_leak_val
    refine ⟨⟨rfl, trivial⟩, hno_b, hno_ns, (boxLeakValSigOf τ "box_leak_val").toSymbolicStub, hbox,
      rfl, rfl, rfl, rfl, rfl,
      (fun h => (by dsimp only [LLBCSharp.FunDecl.nestedInnerRegions] at h; exact absurd hchild_box.1 h)),
      fun r _ => explicitRegScoped_las τ ht_hb r,
      by decide, by decide, by decide, fun _ _ ρ _ => explicitRegScoped_las τ ht_hb ρ,
      ?_, by decide, fun ρ _ => explicitRegScoped_las τ ht_hb ρ,
      ?_, hno_er _, ?_, ?_,
      (fun c hc => by rw [hchild_box.1] at hc; cases hc), hchild_box.2⟩
    · intro τ' hτ' r hr
      simp only [gBoxLeakValSig, List.mem_map, Prod.exists, List.mem_singleton] at hτ'
      rcases hτ' with ⟨_, _, ⟨rfl, rfl⟩, rfl⟩
      cases hr
    · intro r hr
      change GTy.containsRegion leakAndSwapGenDecl.tyParams r (.refMut 0 (.tvar 0)) = true at hr
      simp [GTy.containsRegion, leakAndSwapGenDecl] at hr
      subst hr; decide
    · intro A hA σ τ_p R hp
      rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
    · intro A hA id hid
      rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      change id ∈ [] at hid; cases hid
  · -- steps 2..6
    refine ⟨rfl, ?_, trivial⟩
    refine ⟨trivial, ?_, trivial⟩
    refine ⟨trivial, ?_, trivial⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, trivial⟩
    · -- las_step5: mem_swap
      refine ⟨⟨rfl, rfl, trivial⟩, hno_b, hno_ns, (memSwapSigOf τ "mem_swap").toSymbolicStub, hswap,
        rfl, rfl, rfl, rfl, rfl,
        (fun h => (by dsimp only [LLBCSharp.FunDecl.nestedInnerRegions] at h; exact absurd hchild_swap.1 h)),
        fun r _ => explicitRegScoped_las τ ht_hb r,
        by decide, by decide, by decide, fun _ _ ρ _ => explicitRegScoped_las τ ht_hb ρ,
        ?_, by decide, fun ρ _ => explicitRegScoped_las τ ht_hb ρ,
        ?_, hno_er _, ?_, ?_,
        (fun c hc => by rw [hchild_swap.1] at hc; cases hc), hchild_swap.2⟩
      · intro τ' hτ' r hr
        simp only [gMemSwapSig, List.mem_map, Prod.exists, List.mem_cons, List.not_mem_nil, or_false] at hτ'
        rcases hτ' with ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
        · change GTy.containsRegion leakAndSwapGenDecl.tyParams r (.refMut 0 (.tvar 0)) = true at hr
          simp [GTy.containsRegion, leakAndSwapGenDecl] at hr; subst hr; decide
        · change GTy.containsRegion leakAndSwapGenDecl.tyParams r (.refMut 1 (.tvar 0)) = true at hr
          simp [GTy.containsRegion, leakAndSwapGenDecl] at hr; subst hr; decide
      · intro r hr
        change GTy.containsRegion leakAndSwapGenDecl.tyParams r .unit = true at hr; cases hr
      · intro A hA σ τ_p R hp
        rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
        have hi' : i < 2 := hi
        match i, hi' with
        | 0, _ | 1, _ => change GAbsProj.projLoans σ τ_p R ∈ [] at hp; cases hp
        | _ + 2, hi' => omega
      · intro A hA id hid
        rcases List.mem_iff_getElem.mp hA with ⟨i, hi, rfl⟩
        have hi' : i < 2 := hi
        match i, hi' with
        | 0, _ | 1, _ => change id ∈ [] at hid; cases hid
        | _ + 2, hi' => omega
    · intro i hi
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      exact pickReorgBranch_singleton_ok (h := las_reorg)
        (by simp only [leakAndSwapReorgHint, dite_true])
        _ (reorgGen_valid_of_noSplitNoShr (fun _ => τ) _ rfl)
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact pickReorgBack_singleton_ok (h := las_reorg)
        (by simp only [leakAndSwapReorgHint, dite_true])
        _ (reorgGen_valid_of_noSplitNoShr (fun _ => τ) _ rfl)
    · exact ⟨rfl, trivial, trivial⟩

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

private theorem las_Ω_exit_abs :
    las_Ω_exit.abs =
      [ { absId := 0, regions := [0], vals := [], projs := [],
          waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false },
        { absId := 1, regions := [0], vals := [.loanMut 0 (.tvar 0)], projs := [],
          waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false } ] := by
  decide

private theorem stateRel_validForConcrete_eq_rec_of_state_eq {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {Ω₀ Ω₀' Ω₁ Ω₁' : GState}
    (h₀ : Ω₀ = Ω₀') (h₁ : Ω₁ = Ω₁')
    (hp : StateRelGen tps Ω₀ Ω₁ = StateRelGen tps Ω₀' Ω₁')
    (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGen.validForConcrete false (fun _ => 0) tps fnRegs θ
        (@Eq.rec Type (StateRelGen tps Ω₀ Ω₁) (fun x _ => x) r (StateRelGen tps Ω₀' Ω₁') hp) ↔
      StateRelGen.validForConcrete false (fun _ => 0) tps fnRegs θ r := by
  subst h₀; subst h₁
  rw [Subsingleton.elim hp rfl]

private theorem stateRel_validForConcrete_eq_rec_gstate {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁) :
    StateRelGen.validForConcrete false (fun _ => 0) tps fnRegs θ
        (@Eq.rec GState Ω₁ (fun x _ => StateRelGen tps Ω₀ x) r Ω₂ h) ↔
      StateRelGen.validForConcrete false (fun _ => 0) tps fnRegs θ r := by
  subst h; rfl

private theorem findAbs?_substGStateWith_eq' {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {abs' : List GRegionAbs} {id id' : LLBCSharp.AbsId}
    (habs : Ω.abs = abs') (hid : id = id') :
    (substGStateWith false (fun _ => 0) tps θ Ω).findAbs? id =
      (substGStateWith false (fun _ => 0) tps θ
        { env := [], abs := abs', nextLoan := 0, nextSym := 0, nextAbs := 0 }).findAbs? id' := by
  subst hid; simp [substGStateWith, LLBCSharp.State.findAbs?, habs]

private theorem substGRegionAbsWith?_removeAbs2_eq {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {id₀ id₁ : LLBCSharp.AbsId} (hzero : ((Ω.removeAbs id₀).removeAbs id₁).abs = [])
    (A : GRegionAbs) :
    substGRegionAbsWith? false (fun _ => 0) tps θ
      (List.map GRegionAbs.absId
          (List.filter (fun B => !GRegionAbs.isErased tps θ B)
            ((Ω.removeAbs id₀).removeAbs id₁).abs) ++
        [A.absId]) A =
      substGRegionAbsWith? false (fun _ => 0) tps θ [A.absId] A := by
  rw [hzero]; rfl

private theorem stateRel_validForConcrete_trans {isDag : Bool}
    {loanOf : LLBCSharp.SymId → LLBC.Loan} {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {Ω₀ Ω₁ Ω₂ : GState}
    (r₁ : StateRelGen tps Ω₀ Ω₁) (r₂ : StateRelGen tps Ω₁ Ω₂) :
    StateRelGen.validForConcrete isDag loanOf tps fnRegs θ (StateRelGen.trans r₁ r₂) ↔
      StateRelGen.validForConcrete isDag loanOf tps fnRegs θ r₁ ∧
      StateRelGen.validForConcrete isDag loanOf tps fnRegs θ r₂ := by
  dsimp only [StateRelGen.validForConcrete]; rfl

private theorem stateRel_validForConcrete_toAbs_empty {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {Ω_l : GState} {u : LLBCSharp.Unnamed} {v : GVal}
    (hlook : Ω_l.lookupIdent? (.unnamed u) = some v) (habs : ToAbsGen tps v [])
    (hnodup : (([] : List GRegionAbs).map GRegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ ([] : List GRegionAbs), Ω_l.FreshAbsId A.absId) :
    StateRelGen.validForConcrete false (fun _ => 0) tps fnRegs θ
      (StateRelGen.toAbs hlook habs hnodup hfresh) := by
  dsimp only [StateRelGen.validForConcrete]
  repeat' constructor
  all_goals (intro _ h; cases h)

private def stateRelSimpleOk {tps : List TyParamDecl} :
    ∀ {Ω₀ Ω₁ : GState}, StateRelGen tps Ω₀ Ω₁ → Bool
  | _, _, .refl _ => true
  | _, _, .trans r₁ r₂ => stateRelSimpleOk r₁ && stateRelSimpleOk r₂
  | _, _, .toSymbolic .. => true
  | _, _, .moveValue .. => true
  | _, _, .toAbs (As := As) .. => As.isEmpty
  | _, _, _ => false

private theorem stateRelGen_validForConcrete_of_simpleOk {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} :
    ∀ {Ω₀ Ω₁ : GState} (r : StateRelGen tps Ω₀ Ω₁),
      stateRelSimpleOk r = true →
      r.validForConcrete false (fun _ => 0) tps fnRegs θ := by
  intro Ω₀ Ω₁ r hr
  induction r with
  | refl _ => dsimp only [StateRelGen.validForConcrete]
  | trans r₁ r₂ ih₁ ih₂ =>
    simp only [stateRelSimpleOk] at hr
    have h := Bool.and_eq_true _ _ |>.mp hr
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | toSymbolic => dsimp only [StateRelGen.validForConcrete]
  | moveValue => dsimp only [StateRelGen.validForConcrete]
  | @toAbs Ω_l u v As hlook habs hnodup hfresh =>
    dsimp only [stateRelSimpleOk] at hr
    rw [List.isEmpty_iff] at hr
    subst hr
    exact stateRel_validForConcrete_toAbs_empty hlook habs hnodup hfresh
  | toAbsSymB => cases hr
  | substSymBAt => cases hr
  | substLoan => cases hr
  | reborrowMutBorrow => cases hr
  | mergeAbs => cases hr
  | mergeAbsWaits => cases hr
  | mergeParentChildWaits => cases hr
  | absPerm => cases hr
  | absPermProjs => cases hr
  | absClearValue => cases hr
  | absTaintNoPureShr => cases hr

private theorem stateRel_validForConcrete_eq_rec_gstate_elim {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} {Ω₀ Ω₁ Ω₂ : GState}
    {h : Ω₁ = Ω₂} {r : StateRelGen tps Ω₀ Ω₁}
    (hr : stateRelSimpleOk r = true) :
    StateRelGen.validForConcrete false (fun _ => 0) tps fnRegs θ
        (@Eq.rec GState Ω₁ (fun x _ => StateRelGen tps Ω₀ x) r Ω₂ h) := by
  subst h; exact stateRelGen_validForConcrete_of_simpleOk r hr

private theorem las_exitValid (τ : LLBC.Ty) :
    GenDerivFlatExitValid leakAndSwapFinalHint (fun _ => τ)
      leakAndSwapGenDeriv.hinitOf leakAndSwapGenDeriv.hexitOf := by
  intro p hp hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, leakAndSwapGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [leakAndSwapFinalHint_exit]
  refine ⟨rfl, ?_⟩
  dsimp only [finalSymRelOf, lasFinal, las_rel_final]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- las_rel_vars1
    exact stateRelGen_validForConcrete_of_simpleOk _ rfl
  · -- las_rel_vars2
    exact stateRelGen_validForConcrete_of_simpleOk _ (by rfl)
  · -- hm (mergeAbs)
    dsimp only [StateRelGen.validForConcrete, MergeConcreteValid]
    constructor
    · intro h; rcases h with h | h <;> cases h
    · right
      have h_abs : (las_Ω_exit.abs =
          [ { absId := 0, regions := [0], vals := [], projs := [],
              waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false },
            { absId := 1, regions := [0], vals := [.loanMut 0 (.tvar 0)], projs := [],
              waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false, noPureShr := false } ]) :=
        las_Ω_exit_abs
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro B hB
        clear h_abs; revert B hB; decide
      · intro B hB
        clear h_abs; revert B hB; decide
      · intro r₁ hr₁ r₂ hr₂ hne
        change r₁ ∈ ([0, 0] : List LLBC.RegionVar) at hr₁
        change r₂ ∈ ([0, 0] : List LLBC.RegionVar) at hr₂
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hr₁ hr₂
        rcases hr₁ with rfl | rfl
        · rcases hr₂ with rfl | rfl <;> exact absurd rfl hne
        · rcases hr₂ with rfl | rfl <;> exact absurd rfl hne
      · intro σ τ_p R hp; cases hp
      · intro h; cases h
      · have h_env : ∀ p ∈
            [ ((.var "x" : LLBCSharp.Ident), (GVal.bot (.tvar 0))), (.var "y", .bot (.tvar 0)),
              (.var "r1", .bot (.refMut 0 (.tvar 0))), (.var "y_loc", .bot (.tvar 0)),
              (.var "r1_rb", .bot (.refMut 1 (.tvar 0))), (.var "r2", .bot (.refMut 2 (.tvar 0))),
              (.var "u", .bot .unit), (.var "ret", .borrowMut 0 (.sym 4 (.tvar 0))) ],
            ∀ ℓ, (substGValWith false (fun _ => 0) (fun _ => τ) p.2).containsLoanShr ℓ = false := by
          intro p hp ℓ
          simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        have hfind0 : (substGStateWith false (fun _ => 0) leakAndSwapGenDecl.tyParams (fun _ => τ)
            { env := [(.var "x", .bot (.tvar 0)), (.var "y", .bot (.tvar 0)),
                (.var "r1", .bot (.refMut 0 (.tvar 0))), (.var "y_loc", .bot (.tvar 0)),
                (.var "r1_rb", .bot (.refMut 1 (.tvar 0))), (.var "r2", .bot (.refMut 2 (.tvar 0))),
                (.var "u", .bot .unit), (.var "ret", .borrowMut 0 (.sym 4 (.tvar 0)))],
              abs := las_Ω_exit.abs, nextLoan := 0, nextSym := 0, nextAbs := 0 }).findAbs? 0 = some
            { absId := 0, regions := [0], vals := [], projs := [], waitsOn := [], noPureShr := false } := by
          dsimp only [substGStateWith, LLBCSharp.State.findAbs?]; rw [h_abs]
          simp [substGRegionAbsWith?, GRegionAbs.isErased, mapRegion, leakAndSwapGenDecl]
        have hfind1 : (substGStateWith false (fun _ => 0) leakAndSwapGenDecl.tyParams (fun _ => τ)
            { env := [(.var "x", .bot (.tvar 0)), (.var "y", .bot (.tvar 0)),
                (.var "r1", .bot (.refMut 0 (.tvar 0))), (.var "y_loc", .bot (.tvar 0)),
                (.var "r1_rb", .bot (.refMut 1 (.tvar 0))), (.var "r2", .bot (.refMut 2 (.tvar 0))),
                (.var "u", .bot .unit), (.var "ret", .borrowMut 0 (.sym 4 (.tvar 0)))],
              abs := las_Ω_exit.abs, nextLoan := 0, nextSym := 0, nextAbs := 0 }).findAbs? 1 = some
            { absId := 1, regions := [0], vals := [.loanMut 0 (toSymbolicTy τ)], projs := [],
              waitsOn := [], noPureShr := false } := by
          dsimp only [substGStateWith, LLBCSharp.State.findAbs?]; rw [h_abs]
          simp [substGRegionAbsWith?, GRegionAbs.isErased, mapRegion, substGValWith,
            leakAndSwapGenDecl]
          rfl
        rw [findAbs?_substGStateWith_eq' (abs' := las_Ω_exit.abs) (by decide) rfl]
        rw [findAbs?_substGStateWith_eq' (abs' := las_Ω_exit.abs) (by decide) rfl]
        erw [hfind0, hfind1]
        rw [substGRegionAbsWith?_removeAbs2_eq (by decide)]
        let A_m_c : LLBCSharp.RegionAbs :=
          { absId := 0, regions := [0], vals := [.loanMut 0 (toSymbolicTy τ)],
            projs := [], waitsOn := [], noPureShr := false }
        have hm_sub : substGRegionAbsWith? false (fun _ => 0) leakAndSwapGenDecl.tyParams (fun _ => τ) [0]
            { absId := 0, regions := [0], vals := [.loanMut 0 (.tvar 0)],
              projs := [], waitsOn := [], edgeOutIds := [],
              isImplicit := false, isPipe := false, noPureShr := false } =
            some A_m_c := by
          simp [A_m_c, substGRegionAbsWith?, GRegionAbs.isErased, mapRegion, substGValWith,
            leakAndSwapGenDecl]
          rfl
        erw [hm_sub]
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro ℓ h1; simp [RegionAbs.containsBorrowShrRes, LLBCSharp.Val.containsBorrowShrRes] at h1
        · intro ℓ h1; cases h1
        · intro ℓ h1; cases h1
        · intro _ _ _ _ _ hp; cases hp
        · intro p hp; cases hp
        · simp [LLBCSharp.RegionAbs.uniqProjCancel]
        · constructor
          · intro ℓ τ_1 R _ hmem
            rcases hmem with hmem | hmem
            · cases hmem
            · simp at hmem
          · constructor
            · intro ℓ _ _ _ hmem
              rcases hmem with hmem | hmem
              · cases hmem
              · exact hmem
            · repeat' first | (intro h; cases h) | constructor
  · -- hsl (substLoan)
    exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (Bool.false_ne_true h),
      las_concrete_validSubstLoan (her := by
        simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        intro x hx
        left
        have himp : x.isImplicit = false := by revert x hx; decide
        simp [GRegionAbs.isErased, himp])⟩
  · -- hts (toSymbolic)
    dsimp only [StateRelGen.validForConcrete]

private theorem las_borrowChecksSafeNested (τ : LLBC.Ty)
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE)
    (hval : ValidTySubst leakAndSwapGenDecl.tyParams leakAndSwapGenDecl.regions (fun _ => τ))
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (ht_cor : ∀ r, (toSymbolicTy τ).collectNestedOuterRegions r = [])
    (hbox : prog.findFun? "box_leak_val" = some (boxLeakValSigOf τ "box_leak_val").toSymbolicStub)
    (hswap : prog.findFun? "mem_swap" = some (memSwapSigOf τ "mem_swap").toSymbolicStub) :
    BorrowChecksSafeNested prog fnEnv
      (substGFunDecl (fun _ => τ) leakAndSwapGenDecl [] []).toSymbolicFunDecl
      (synthGenFnSemFlat leakAndSwapReorgHint leakAndSwapRelHint prog fnEnv
        (fun _ => τ) [] [] leakAndSwapGenDeriv leakAndSwapFinalHint) :=
  borrowChecksSafeNested_of_genDeriv_flat_nc_with leakAndSwapReorgHint leakAndSwapRelHint
    prog fnEnv (fun _ => τ) [] [] (las_flatSubstWF τ hval)
    leakAndSwapGenDeriv leakAndSwapFinalHint
    (las_valid τ hnb ht_hb ht_cor prog hbox hswap)
    (las_exitValid τ)

/-! ## Section 2: Clean Parametric ITree Reduction (`lasSynthFnSem_eq`) -/

private noncomputable def lasSynthFnSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE)
    (τ : LLBC.Ty) : FnSem SpecE :=
  synthGenFnSemFlat leakAndSwapReorgHint leakAndSwapRelHint prog fnEnv
    (fun _ => τ) [] [] leakAndSwapGenDeriv leakAndSwapFinalHint

private theorem synthSymEvalStmtGenITree_seq_consUnit_singleton {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    {reorgHint : ReorgHint tps} {relHint : RelHint tps}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E} {θ : TySubst}
    {Ω Ω₁ : GState} {s₀ s₁ : GStmt}
    {S₂ : List (LLBCSharp.Outcome × GState)}
    (heval₀ : SymEvalStmtGen tps gprog gexterns Ω s₀ [(LLBCSharp.Outcome.unit, Ω₁)])
    (heval₁ : SymEvalStmtGen tps gprog gexterns Ω₁ s₁ S₂)
    (hnil : SymEvalContGen tps gprog gexterns [] s₁ [])
    (k : LLBCSharp.ContITree E R)
    (hlen : S₂.length = 1) :
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ
        (.seq heval₀ (.consUnit heval₁ hnil)) [k] =
      synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval₀
        [synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval₁ [k]] := by
  cases hnil
  simp [synthSymEvalStmtGenITree, synthSymEvalContGenITree, hlen]

private theorem pickReorgBranch_singleton_eq {E : Effect} {R : Type}
    {tps : List TyParamDecl} {reorgHint : ReorgHint tps} {θ : TySubst}
    {o : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState}
    {h : ReorgGen tps Ω₀ Ω₁} (hopt : reorgHint Ω₀ Ω₁ = some h)
    (hex : ∃ q' ∈ [(o, Ω₁)], (o, Ω₀).1 = q'.1 ∧ Nonempty (ReorgGen tps (o, Ω₀).2 q'.2))
    (ks : List (LLBCSharp.ContITree E R)) :
    lowerReorgGenCont tps θ (pickReorgBranch reorgHint hex).2.2
        (ks.getD (pickReorgBranch reorgHint hex).1.1 (fun _ => ITree.panic)) =
      lowerReorgGenCont tps θ h (ks.headD (fun _ => ITree.panic)) := by
  have heq := pickReorgBranch_of_find_some
    (findReorgIdx?_cons_hit (p := (o, Ω₀)) (q := (o, Ω₁)) (qs := []) rfl hopt) hex
  generalize pickReorgBranch reorgHint hex = w at *
  subst heq
  cases ks <;> rfl

private theorem synthSymEvalStmtGenITree_postReorg_singleton {E : Effect} {R : Type}
    {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    {reorgHint : ReorgHint tps} {relHint : RelHint tps}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E} {θ : TySubst}
    {Ω : GState} {s : GStmt} {o : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState}
    (heval : SymEvalStmtGen tps gprog gexterns Ω s [(o, Ω₀)])
    (hreorg : ∀ p ∈ [(o, Ω₀)], ∃ q' ∈ [(o, Ω₁)], p.1 = q'.1 ∧ Nonempty (ReorgGen tps p.2 q'.2))
    (hback : ∀ q ∈ [(o, Ω₁)], ∃ p' ∈ [(o, Ω₀)], p'.1 = q.1 ∧ Nonempty (ReorgGen tps p'.2 q.2))
    {h : ReorgGen tps Ω₀ Ω₁} (hopt : reorgHint Ω₀ Ω₁ = some h)
    (k : LLBCSharp.ContITree E R) :
    synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ
        (.postReorg heval hreorg hback) [k] =
      synthSymEvalStmtGenITree reorgHint relHint prog fnEnv θ heval
        [lowerReorgGenCont tps θ h k] := by
  have h_fin : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
  dsimp only [synthSymEvalStmtGenITree, List.length_singleton]
  rw [h_fin, List.map_cons, List.map_nil, pickReorgBranch_singleton_eq hopt]
  rfl

private theorem synthExitContsFlat_singleton {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId} {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {paramVals : List GVal} {Ω₀ Ω_e Ω_f : GState}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀) (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ [(LLBCSharp.Outcome.ret, Ω_e)], p.1 = .panic ∨ ∃ Ω₁, p.1 = .ret ∧
      Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))
    {hf : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω_e Ω_f}
    (hopt : finalHint Ω_e = some ⟨Ω_f, hf⟩) :
    synthExitContsFlat (E := E) finalHint θ [] [] hinit hexit =
      [synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf hf)
        (LLBCSharp.finalContITree (substGFunDecl θ gfd [] []).toSymbolicFunDecl
          (SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)))] := by
  dsimp only [synthExitContsFlat, List.attach, List.attachWith, List.map_pmap, List.pmap,
    pickFinalRet, pickFinal]
  rw [List.map_cons, List.map_nil]
  dsimp only
  rw [hopt]

private def stateRelNoOp {tps : List TyParamDecl} :
    ∀ {Ω₀ Ω₁ : GState}, StateRelGen tps Ω₀ Ω₁ → Bool
  | _, _, .refl _ => true
  | _, _, .trans r₁ r₂ => stateRelNoOp r₁ && stateRelNoOp r₂
  | _, _, .toAbs (As := As) .. => As.isEmpty
  | _, _, .substLoan .. => true
  | _, _, _ => false

private theorem synthToAbsGenITree_of_nil {E : Effect} {R : Type}
    {expandRefMut : Bool} {loanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst} {keptIds : List LLBCSharp.AbsId}
    {m_u : LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBC.DataVal} :
    ∀ {v : GVal} {As : List GRegionAbs} (htoAbs : ToAbsGen tps v As),
      As = [] →
      ∀ (k : LLBCSharp.ContITree E R),
        synthToAbsGenITree expandRefMut loanOf tps θ keptIds m_u htoAbs k = k := by
  intro v As htoAbs hnil k
  induction htoAbs generalizing m_u k with
  | empty _ => rfl
  | sumLeft _ ih => subst hnil; exact ih rfl k
  | sumRight _ ih => subst hnil; exact ih rfl k
  | pair _ _ _ ih₀ ih₁ =>
    rw [List.append_eq_nil_iff] at hnil
    dsimp only [synthToAbsGenITree]
    rw [ih₁ hnil.2 k, ih₀ hnil.1 k]
  | plain => cases hnil
  | sharedBorrow => cases hnil
  | sharedLoan => cases hnil
  | mutLoan => cases hnil
  | mutBorrow => cases hnil
  | symB => cases hnil

private theorem synthStateRelGenITree_of_noOp {E : Effect} {R : Type}
    {expandRefMut : Bool} {loanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω₀ Ω₁ : GState} (r : StateRelGen tps Ω₀ Ω₁),
      stateRelNoOp r = true →
      ∀ (k : LLBCSharp.ContITree E R),
        synthStateRelGenITree expandRefMut loanOf tps θ r k = k := by
  intro Ω₀ Ω₁ r hr k
  induction r generalizing k with
  | refl _ => rfl
  | trans r₁ r₂ ih₁ ih₂ =>
    simp only [stateRelNoOp] at hr
    have h := Bool.and_eq_true _ _ |>.mp hr
    dsimp only [synthStateRelGenITree]
    rw [ih₂ h.2 k, ih₁ h.1 k]
  | @toAbs Ω_l u v As hlook htoAbs hnodup hfresh =>
    dsimp only [stateRelNoOp] at hr
    rw [List.isEmpty_iff] at hr
    exact synthToAbsGenITree_of_nil htoAbs hr k
  | substLoan => rfl
  | toSymbolic | moveValue | toAbsSymB | substSymBAt | reborrowMutBorrow |
    mergeAbs | mergeAbsWaits | mergeParentChildWaits | absPerm |
    absPermProjs | absClearValue | absTaintNoPureShr => cases hr

private theorem synthStateRelGenITree_eq_rec {E : Effect} {R : Type}
    {expandRefMut : Bool} {loanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁) (k : LLBCSharp.ContITree E R) :
    synthStateRelGenITree expandRefMut loanOf tps θ
      (@Eq.rec GState Ω₁ (fun x _ => StateRelGen tps Ω₀ x) r Ω₂ h) k =
    synthStateRelGenITree expandRefMut loanOf tps θ r k := by
  subst h; rfl

private theorem substGRegionAbs?_of_not_implicit {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId} {A : GRegionAbs} (h : A.isImplicit = false) :
    substGRegionAbs? tps θ keptIds A =
      some { absId := A.absId, regions := A.regions.flatMap (mapRegion tps θ),
             vals := A.vals.map (substGVal θ), projs := A.projs.filterMap (substGAbsProj? tps θ),
             waitsOn := A.waitsOn.filter (fun w => decide (w ∈ keptIds)),
             edgeOutTys := (A.edgeOutIds.filter (fun cid => decide (cid ∈ keptIds))).map (·, []),
             noPureShr := A.noPureShr } := by
  simp [substGRegionAbs?, substGRegionAbsWith?, GRegionAbs.isErased, h, substGVal]

private theorem isErased_of_not_implicit {tps : List TyParamDecl} {θ : TySubst}
    {A : GRegionAbs} (h : A.isImplicit = false) :
    GRegionAbs.isErased tps θ A = false := by
  simp [GRegionAbs.isErased, h]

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

private theorem lowerReorgGenCont_trans {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₁ Ω₂ : GState}
    (h₀₁ : ReorgGen tps Ω₀ Ω₁) (h₁₂ : ReorgGen tps Ω₁ Ω₂)
    (k : LLBCSharp.ContITree E R) :
    lowerReorgGenCont tps θ (.trans h₀₁ h₁₂) k =
      lowerReorgGenCont tps θ h₀₁ (lowerReorgGenCont tps θ h₁₂ k) := rfl

private theorem synthStateRelGenITree_trans {E : Effect} {R : Type}
    {expandRefMut : Bool} {loanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₁ Ω₂ : GState}
    (r₁ : StateRelGen tps Ω₀ Ω₁) (r₂ : StateRelGen tps Ω₁ Ω₂)
    (k : LLBCSharp.ContITree E R) :
    synthStateRelGenITree expandRefMut loanOf tps θ (.trans r₁ r₂) k =
      synthStateRelGenITree expandRefMut loanOf tps θ r₁
        (synthStateRelGenITree expandRefMut loanOf tps θ r₂ k) := rfl

private theorem gState_noWaiter_of_bool {Ω : GState} {aid : LLBCSharp.AbsId}
    (h : Ω.abs.all (fun C => decide (C.absId = aid ∨ aid ∉ C.waitsOn)) = true) :
    ∀ C ∈ Ω.abs, C.absId ≠ aid → aid ∉ C.waitsOn := by
  intro C hC hne hmem
  have h1 := List.all_eq_true.mp h C hC
  simp [hne, hmem] at h1

private theorem applyReorgEndAbsNestedITree_single_mutBorrow {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} {keptIds : List LLBCSharp.AbsId}
    {A : GRegionAbs} {u : LLBCSharp.Unnamed} {σ : LLBCSharp.SymId} {τ_r : LLBCSharp.Ty}
    {Ω_mid_c : LLBCSharp.State}
    (hner : A.isImplicit = false)
    (hprojs : A.projs = [])
    (hvals : (match A.vals with | [.borrowMut _ _] => true | _ => false) = true)
    (hedge : A.edgeOutIds = [])
    (hnoWait : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.waitsOn)
    (hmid_abs : Ω_mid_c.abs = ((substGState tps θ Ω).removeAbs A.absId).abs)
    {k : LLBCSharp.ContITree E R} {ρ : LLBCSharp.SemEnv E}
    {aid : LLBCSharp.AbsId} (haid : A.absId = aid)
    {backA : LLBCSharp.BackClosure E} (hb : ρ.getBack aid = some backA) :
    LLBCSharp.applyReorgEndAbsNestedITree
      { absId := A.absId, regions := A.regions.flatMap (mapRegion tps θ),
        vals := A.vals.map (substGVal θ), projs := A.projs.filterMap (substGAbsProj? tps θ),
        waitsOn := A.waitsOn.filter (fun w => decide (w ∈ keptIds)),
        edgeOutTys := (A.edgeOutIds.filter (fun cid => decide (cid ∈ keptIds))).map (·, []),
        noPureShr := A.noPureShr }
      ((substGState tps θ Ω).removeAbs A.absId).abs
      Ω_mid_c [] [(u, σ, τ_r)] [] k ρ =
      ITree.bind (backA []) fun outVals =>
        let dv := outVals[0]?.getD (LLBCSharp.defaultDataVal τ_r)
        k ((ρ.setVar (.sym σ) dv).setVar (.anon u) dv) := by
  have _ := hner
  dsimp only [LLBCSharp.applyReorgEndAbsNestedITree]
  have hedge_c :
      (A.edgeOutIds.filter (fun cid => decide (cid ∈ keptIds))).map (·, ([] : List LLBCSharp.DataTy)) = [] := by
    simp [hedge]
  have hlen :
      ({ absId := A.absId, regions := A.regions.flatMap (mapRegion tps θ),
         vals := A.vals.map (substGVal θ), projs := A.projs.filterMap (substGAbsProj? tps θ),
         waitsOn := A.waitsOn.filter (fun w => decide (w ∈ keptIds)),
         edgeOutTys := (A.edgeOutIds.filter (fun cid => decide (cid ∈ keptIds))).map (·, []),
         noPureShr := A.noPureShr } : LLBCSharp.RegionAbs).allOutSlotData.length = 1 := by
    rcases h_vs : A.vals with _ | ⟨v₀, _ | _⟩ <;> simp_all
    cases v₀ <;> simp_all [substGVal, substGValWith]
    rfl
  have hno_c : ∀ Bc ∈ ((substGState tps θ Ω).removeAbs A.absId).abs, A.absId ∉ Bc.waitsOn :=
    state_abs_subst_noWaiter hnoWait
  have hno_mid : ∀ Bc ∈ Ω_mid_c.abs, A.absId ∉ Bc.waitsOn := by
    rw [hmid_abs]; exact hno_c
  have hb' : ρ.getBack A.absId = some backA := haid ▸ hb
  rw [hb', hlen]
  dsimp only
  congr 1; funext outVals
  simp only [hedge_c, LLBCSharp.sliceEdgeVals, List.find?, Option.elim]
  dsimp only [LLBCSharp.applyPendingLoanWrapsITree, LLBCSharp.applyProjLinksNestedITree]
  rw [applyChildOutsITree_eq_self _ _ _ _ _ hno_mid]
  cases outVals <;> rfl

private theorem holeToITreeState_subst_inVar_borrowMut_sym {E : Effect}
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {u : LLBCSharp.Unnamed}
    {ℓ : LLBC.Loan} {σ : LLBCSharp.SymId} {τ_s : GTy}
    (hbor : Ω.lookupHole? (GHole.inVar (.unnamed u) .hole) = some (.borrowMut ℓ (.sym σ τ_s))) :
    LLBCSharp.holeToITreeState (E := E) (substGState tps θ Ω) (substGHole (GHole.inVar (.unnamed u) .hole)) =
      some (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.panic) := by
  simp only [GState.lookupHole?, Option.bind_eq_some_iff, GHole.lookupVal?] at hbor
  obtain ⟨v₀, hid, hv₀⟩ := hbor
  injection hv₀ with hv₀; subst hv₀
  simp [LLBCSharp.holeToITreeState, substGHole, substGValHole, LLBCSharp.State.lookup,
    substGState_lookupIdent?, hid, substGVal, substGValWith, LLBCSharp.Val.stripLoans]; rfl

private theorem applyReorgEndMutITree_inVar_sym {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState}
    {x : String} {u : LLBCSharp.Unnamed} {ℓ : LLBC.Loan} {σ : LLBCSharp.SymId} {τ_s : GTy}
    (hbor : Ω.lookupHole? (GHole.inVar (.unnamed u) .hole) = some (.borrowMut ℓ (.sym σ τ_s)))
    (h_inner : GHole)
    (h_root : (substGHole (GHole.inVar (.var x) h_inner)).root = .id (.var x))
    (h_upd : ∀ {m : LLBCSharp.SemEnv E → ITree (BaseE ⊕ₑ E) LLBC.DataVal},
      LLBCSharp.holeUpdateITree (substGHole (GHole.inVar (.var x) h_inner)) m = some (LLBCSharp.Ident.var x, m))
    {k : LLBCSharp.ContITree E R} {ρ : LLBCSharp.SemEnv E} :
    LLBCSharp.applyReorgEndMutITree (substGState tps θ Ω)
      (substGHole (GHole.inVar (.var x) h_inner))
      (substGHole (GHole.inVar (.unnamed u) .hole)) k ρ =
      ITree.bind (match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.panic)
        (fun dv => k (ρ.setVar (.prog x) dv)) := by
  dsimp only [LLBCSharp.applyReorgEndMutITree]
  rw [holeToITreeState_subst_inVar_borrowMut_sym tps θ hbor, h_root]
  dsimp only
  rw [h_upd]
  rfl

private theorem lowerReorgGenCont_las_reorg_eq {E : Effect} {R : Type} (τ : LLBC.Ty)
    (b2 b3 : LLBCSharp.BackClosure E)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (hb2 : ρ.getBack 2 = some b2) (hb3 : ρ.getBack 3 = some b3) :
    lowerReorgGenCont leakAndSwapGenDecl.tyParams (fun _ => τ) las_reorg k ρ =
      ITree.bind (b2 []) fun out2 =>
        let dv2 := out2[0]?.getD (LLBCSharp.defaultDataVal (toSymbolicTy τ))
        ITree.bind (b3 []) fun out3 =>
          let dv3 := out3[0]?.getD (LLBCSharp.defaultDataVal (toSymbolicTy τ))
          k (((((((ρ.setVar (.sym 4) dv2).setVar (.anon 5) dv2).setVar
            (.sym 5) dv3).setVar (.anon 6) dv3).setVar (.prog "r1") dv2).setVar
            (.prog "y_loc") dv3)) := by
  dsimp only [las_reorg]
  iterate 3 rw [lowerReorgGenCont_trans]
  dsimp only [lowerReorgGenCont, lowerReleaseValsAux, Generic.bindShrReleasesITree?,
    Option.getD, id_eq]
  rw [isErased_of_not_implicit (by decide), substGRegionAbs?_of_not_implicit (by decide)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [applyReorgEndAbsNestedITree_single_mutBorrow
    (by decide) (by decide) (by decide) (by decide)
    (gState_noWaiter_of_bool (by decide)) (hmid_abs := ?_) (aid := 2) (by decide) hb2]
  · apply congrArg (ITree.bind (b2 [])); funext out2
    rw [isErased_of_not_implicit (by decide), substGRegionAbs?_of_not_implicit (by decide)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [applyReorgEndAbsNestedITree_single_mutBorrow
      (by decide) (by decide) (by decide) (by decide)
      (gState_noWaiter_of_bool (by decide)) (hmid_abs := ?_) (aid := 3) (by decide)]
    · apply congrArg (ITree.bind (b3 [])); funext out3
      rw [applyReorgEndMutITree_inVar_sym _ _ (ℓ := 1) (σ := 4) (τ_s := .tvar 0)
        (by decide) (.borrowMut 0 .hole) rfl rfl]
      simp only [LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.VarKey.sym.injEq,
        reduceCtorEq, ↓reduceIte, show (4 = 5) = False from by decide, ITree.bind_ret]
      rw [applyReorgEndMutITree_inVar_sym _ _ (ℓ := 2) (σ := 5) (τ_s := .tvar 0)
        (by decide) .hole rfl rfl]
      simp only [LLBCSharp.SemEnv.getVar_setVar, reduceCtorEq, ↓reduceIte, ITree.bind_ret]
      rfl
    · simp only [LLBCSharp.SemEnv.getBack_setVar, hb3]
    · rfl
  · rfl

private theorem semEnv_getBack_setBack_of_eq {E : Effect} (ρ : LLBCSharp.SemEnv E)
    {id₁ id₂ : LLBCSharp.AbsId} (h : id₁ = id₂) (b : LLBCSharp.BackClosure E) :
    (ρ.setBack id₁ b).getBack id₂ = some b := by
  subst h; simp [LLBCSharp.SemEnv.getBack_setBack]

private theorem semEnv_getBack_setBack_of_ne {E : Effect} (ρ : LLBCSharp.SemEnv E)
    {id₁ id₂ : LLBCSharp.AbsId} (h : id₁ ≠ id₂) (b : LLBCSharp.BackClosure E) :
    (ρ.setBack id₁ b).getBack id₂ = ρ.getBack id₂ := by
  simp [LLBCSharp.SemEnv.getBack_setBack, h.symm]

private theorem synthStateRelGenITree_eq_rec_of_noOp {E : Effect} {R : Type}
    {expandRefMut : Bool} {loanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁) (hr : stateRelNoOp r = true)
    (k : LLBCSharp.ContITree E R) :
    synthStateRelGenITree expandRefMut loanOf tps θ
      (@Eq.rec GState Ω₁ (fun x _ => StateRelGen tps Ω₀ x) r Ω₂ h) k = k := by
  subst h; exact synthStateRelGenITree_of_noOp r hr k

private theorem holeOrFallbackReaderITree_subst_inVar_hole_sym {E : Effect}
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {x : String}
    {σ : LLBCSharp.SymId} {τ_s : GTy}
    (hlook : Ω.lookupHole? (GHole.inVar (.var x) .hole) = some (.sym σ τ_s))
    (v : GVal) (ρ : LLBCSharp.SemEnv E) :
    holeOrFallbackReaderITree (substGStateWith false (fun _ => 0) tps θ Ω)
      (substGHole (GHole.inVar (.var x) .hole))
      (substGValWith false (fun _ => 0) θ v) ρ =
      match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.panic := by
  simp only [GState.lookupHole?, Option.bind_eq_some_iff, GHole.lookupVal?] at hlook
  obtain ⟨v₀, hid, hv₀⟩ := hlook
  injection hv₀ with hv₀; subst hv₀
  have hsub :
      LLBCSharp.holeToITreeState (E := E) (substGStateWith false (fun _ => 0) tps θ Ω)
        (substGHole (GHole.inVar (.var x) .hole)) =
        some (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.panic) := by
    simp [LLBCSharp.holeToITreeState, substGHole, substGValHole, LLBCSharp.State.lookup,
      substGStateWith_lookupIdent?, hid, substGValWith, LLBCSharp.Val.stripLoans]; rfl
  simp [holeOrFallbackReaderITree, hsub]

private theorem holeOrFallbackReaderITree_subst_inVar_borrowMut_sym {E : Effect}
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {x : String} {ℓ : LLBC.Loan}
    {σ : LLBCSharp.SymId} {τ_s : GTy}
    (hlook : Ω.lookupHole? (GHole.inVar (.var x) (.borrowMut ℓ .hole)) = some (.sym σ τ_s))
    (v : GVal) (ρ : LLBCSharp.SemEnv E) :
    holeOrFallbackReaderITree (substGStateWith false (fun _ => 0) tps θ Ω)
      (substGHole (GHole.inVar (.var x) (.borrowMut ℓ .hole)))
      (substGValWith false (fun _ => 0) θ v) ρ =
      match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.panic := by
  simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
  obtain ⟨v₀, hv_hole⟩ := hlook
  have hid : Ω.lookupIdent? (.var x) = some v₀ := hv_hole.1
  have hsub :
      LLBCSharp.holeToITreeState (E := E) (substGStateWith false (fun _ => 0) tps θ Ω)
        (substGHole (GHole.inVar (.var x) (.borrowMut ℓ .hole))) =
        some (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.panic) := by
    cases v₀ with
    | borrowMut ℓ' v₁ =>
      have h1 := hv_hole.2
      simp only [GHole.lookupVal?] at h1
      injection h1 with hv₁; subst hv₁
      simp [LLBCSharp.holeToITreeState, substGHole, substGValHole, LLBCSharp.State.lookup,
        substGStateWith_lookupIdent?, hid, substGValWith, LLBCSharp.Val.stripLoans]; rfl
    | _ => simp [GHole.lookupVal?] at hv_hole
  simp [holeOrFallbackReaderITree, hsub]

private theorem filterMap_find?_of_mem_unique {α β : Type} (f : α → Option β) (p : β → Bool)
    {l : List α} {a : α} {b : β}
    (ha : a ∈ l) (hfa : f a = some b) (hpb : p b = true)
    (huniq : ∀ a' ∈ l, ∀ b', f a' = some b' → p b' = true → a' = a) :
    (l.filterMap f).find? p = some b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp [hfa, hpb]
    · simp only [List.filterMap_cons]
      cases hfx : f x with
      | none => exact ih ha' (fun a' ha'' b' hfa' hpb' => huniq a' (List.mem_cons_of_mem _ ha'') b' hfa' hpb')
      | some bx =>
        simp only [List.find?_cons]
        cases hpbx : p bx with
        | false => exact ih ha' (fun a' ha'' b' hfa' hpb' => huniq a' (List.mem_cons_of_mem _ ha'') b' hfa' hpb')
        | true =>
          have hxeq : x = a := huniq x List.mem_cons_self bx hfx hpbx
          subst hxeq
          simp only
          rw [← hfx, hfa]

private theorem substGRegionAbsWith?_of_not_implicit {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId} {A : GRegionAbs} (h : A.isImplicit = false) :
    substGRegionAbsWith? false (fun _ => 0) tps θ keptIds A =
      some { absId := A.absId, regions := A.regions.flatMap (mapRegion tps θ),
             vals := A.vals.map (substGVal θ), projs := A.projs.filterMap (substGAbsProj? tps θ),
             waitsOn := A.waitsOn.filter (fun w => decide (w ∈ keptIds)),
             edgeOutTys := (A.edgeOutIds.filter (fun cid => decide (cid ∈ keptIds))).map (·, []),
             noPureShr := A.noPureShr } :=
  substGRegionAbs?_of_not_implicit h

private theorem substGStateWith_findAbs?_eq {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {A : GRegionAbs}
    (hmem : A ∈ Ω.abs) (hner : A.isImplicit = false)
    (huniq : Ω.abs.all (fun B => decide (B.absId ≠ A.absId ∨ B = A)) = true) :
    (substGStateWith false (fun _ => 0) tps θ Ω).findAbs? A.absId =
      substGRegionAbsWith? false (fun _ => 0) tps θ
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A := by
  rw [substGRegionAbsWith?_of_not_implicit hner]
  let kept := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
  let Ac : LLBCSharp.RegionAbs :=
    { absId := A.absId, regions := A.regions.flatMap (mapRegion tps θ),
      vals := A.vals.map (substGVal θ), projs := A.projs.filterMap (substGAbsProj? tps θ),
      waitsOn := A.waitsOn.filter (fun w => decide (w ∈ kept)),
      edgeOutTys := (A.edgeOutIds.filter (fun cid => decide (cid ∈ kept))).map (·, []),
      noPureShr := A.noPureShr }
  have hsub : substGRegionAbsWith? false (fun _ => 0) tps θ kept A = some Ac :=
    substGRegionAbsWith?_of_not_implicit hner
  dsimp only [LLBCSharp.State.findAbs?, substGStateWith]
  refine filterMap_find?_of_mem_unique _ _ hmem hsub (by simp) ?_
  intro B hB Bc hBsub hBaid
  have hBeq : Bc.absId = B.absId := by
    unfold substGRegionAbsWith? at hBsub
    split at hBsub
    · cases hBsub
    · injection hBsub with hEq; rw [← hEq]
  have h1 := List.all_eq_true.mp huniq B hB
  simp only [decide_eq_true_eq] at h1
  rcases h1 with hne | hEq
  · exact absurd (by simpa [hBeq] using hBaid) hne
  · exact hEq

private theorem semEnv_getBack_eq_of_eq {E : Effect} (ρ : LLBCSharp.SemEnv E)
    {id₁ id₂ : LLBCSharp.AbsId} (h : id₁ = id₂) {b : LLBCSharp.BackClosure E}
    (hb : ρ.getBack id₂ = some b) : ρ.getBack id₁ = some b := by
  subst h; exact hb

private theorem regionAbs_outSlotData_eq_nil_of_no_borrows {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId} {A : GRegionAbs}
    (hp : A.projs = [])
    (hv : (A.vals.all fun | .loanMut _ _ => true | _ => false) = true) :
    ({ absId := A.absId, regions := A.regions.flatMap (mapRegion tps θ),
       vals := A.vals.map (substGVal θ), projs := A.projs.filterMap (substGAbsProj? tps θ),
       waitsOn := A.waitsOn.filter (fun w => decide (w ∈ keptIds)),
       edgeOutTys := (A.edgeOutIds.filter (fun cid => decide (cid ∈ keptIds))).map (·, []),
       noPureShr := A.noPureShr } : LLBCSharp.RegionAbs).outSlotData = [] := by
  simp only [LLBCSharp.RegionAbs.outSlotData, LLBCSharp.RegionAbs.projBorrowsData,
    LLBCSharp.RegionAbs.borrowsMutData, hp, List.filterMap_nil, List.append_nil]
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp'
  simp only [List.mem_map, List.mem_flatMap] at hp'
  rcases hp' with ⟨_, ⟨w, hw, hw'⟩, _⟩
  rcases hw with ⟨g, hg, rfl⟩
  have hlg := List.all_eq_true.mp hv g hg
  cases g <;> simp_all [substGVal, substGValWith, LLBCSharp.Val.activeBorrowsMutData]

private theorem synthStateRelGenITree_lasFinal_eq {E : Effect} {R : Type} (τ : LLBC.Ty)
    {k : LLBCSharp.ContITree E R} {ρ : LLBCSharp.SemEnv E}
    (hb0 : ρ.getBack 0 = some (fun vals => ITree.ret vals))
    (hb1 : ρ.getBack 1 = some (fun _ => ITree.ret []))
    (h5 : ∃ dv5, ρ.getVar (.sym 5) = some dv5)
    (h3 : ∃ dv3, ρ.getVar (.sym 3) = some dv3)
    (dv_ret : LLBC.DataVal) (h4 : ρ.getVar (.sym 4) = some dv_ret) :
    synthStateRelGenITree false (fun _ => 0) leakAndSwapGenDecl.tyParams (fun _ => τ)
        (finalSymRelOf lasFinal) k ρ =
      k ((((ρ.setVar (.anon 8) h5.choose).setVar (.anon 8) h3.choose).setBack 0
            (fun _ => ITree.ret [])).setVar (.sym 6) dv_ret) := by
  dsimp only [finalSymRelOf, lasFinal, las_rel_final, synthStateRelGenITree]
  rw [synthStateRelGenITree_of_noOp _ (by (conv => lhs; arg 1; whnf); rfl)]
  conv => lhs; arg 5; whnf
  dsimp only [synthStateRelGenITree]
  conv =>
    lhs
    arg 1
    rw [holeOrFallbackReaderITree_subst_inVar_hole_sym _ _ (σ := 5) (τ_s := .tvar 0) (by decide),
      h5.choose_spec]
  dsimp only [Pure.pure]
  apply Eq.trans (ITree.bind_ret _ _)
  conv => lhs; arg 5; whnf
  dsimp only [synthStateRelGenITree, synthToAbsGenITree]
  have h3' : (ρ.setVar (.anon 8) h5.choose).getVar (.sym 3) = some h3.choose := by
    rw [LLBCSharp.SemEnv.getVar_setVar]; simp only [reduceCtorEq, ↓reduceIte]; exact h3.choose_spec
  conv =>
    lhs
    arg 1
    rw [holeOrFallbackReaderITree_subst_inVar_hole_sym _ _ (σ := 3) (τ_s := .unit) (by decide),
      h3']
  dsimp only [Pure.pure]
  apply Eq.trans (ITree.bind_ret _ _)
  conv => lhs; arg 5; whnf
  dsimp only [synthStateRelGenITree, synthToAbsGenITree]
  rw [isErased_of_not_implicit (by decide), isErased_of_not_implicit (by decide)]
  simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  rw [substGStateWith_findAbs?_eq (by decide) (by decide) (by decide),
    substGStateWith_findAbs?_eq (by decide) (by decide) (by decide),
    substGRegionAbsWith?_of_not_implicit (by decide),
    substGRegionAbsWith?_of_not_implicit (by decide),
    substGRegionAbsWith?_of_not_implicit (by decide)]
  dsimp only [LLBCSharp.synthesizeMergeAbsITree]
  rw [semEnv_getBack_eq_of_eq _ (id₂ := 1) (b := fun _ => ITree.ret []) (by decide)
      (by simp only [LLBCSharp.SemEnv.getBack_setVar, hb1]),
    semEnv_getBack_eq_of_eq _ (id₂ := 0) (b := fun vals => ITree.ret vals) (by decide)
      (by simp only [LLBCSharp.SemEnv.getBack_setVar, hb0])]
  dsimp only
  conv =>
    lhs
    arg 1
    rw [holeOrFallbackReaderITree_subst_inVar_borrowMut_sym _ _ (ℓ := 3) (σ := 4) (τ_s := .tvar 0)
      (by decide)]
    simp only [LLBCSharp.SemEnv.getVar_setBack, LLBCSharp.SemEnv.getVar_setVar, reduceCtorEq,
      ↓reduceIte, h4]
  apply Eq.trans (ITree.bind_ret _ _)
  rw [regionAbs_outSlotData_eq_nil_of_no_borrows (by decide) (by decide)]
  have h_aid_m : ∀ (A : GRegionAbs) (hA : A.absId = 0) (v : LLBCSharp.BackClosure E)
      (ρ' : LLBCSharp.SemEnv E), ρ'.setBack A.absId v = ρ'.setBack 0 v := by
    intro A hA v ρ'; rw [hA]
  rw [h_aid_m _ (by decide)]
  conv =>
    lhs
    arg 1; arg 1; arg 3
    ext inVals
    dsimp only [Pure.pure, List.map]
    rw [ITree.bind_ret, ITree.bind_ret]
  rfl

private theorem lasSynthFnSem_eq (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (ht_cor : ∀ r, (toSymbolicTy τ).collectNestedOuterRegions r = [])
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE)
    (hbox : prog.findFun? "box_leak_val" = some (boxLeakValSigOf τ "box_leak_val").toSymbolicStub)
    (hswap : prog.findFun? "mem_swap" = some (memSwapSigOf τ "mem_swap").toSymbolicStub)
    (hfn_box : fnEnv "box_leak_val" = some boxLeakValSem)
    (hfn_swap : fnEnv "mem_swap" = some memSwapSem)
    (dv_x dv_y : LLBC.DataVal) :
    lasSynthFnSem prog fnEnv τ [dv_x, dv_y] =
      ITree.later (ITree.later (ITree.ret (dv_y, [fun _ => ITree.ret []]))) := by
  have hbox_flat : (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.nestedInnerRegions = [] := by
    have hpair := nestedInner_nil_of_collect_nil
      (regions := (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.regions)
      (params := (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.params)
      (retTy := (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.retTy) (fun r hr => by
        simp only [LLBC.FunSig.toSymbolicStub, List.mem_singleton] at hr; subst hr
        simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.collectNestedOuterRegions, ht_cor 0])
    exact hpair.1
  have hswap_flat : (memSwapSigOf τ "mem_swap").toSymbolicStub.nestedInnerRegions = [] := by
    have hpair := nestedInner_nil_of_collect_nil
      (regions := (memSwapSigOf τ "mem_swap").toSymbolicStub.regions)
      (params := (memSwapSigOf τ "mem_swap").toSymbolicStub.params)
      (retTy := (memSwapSigOf τ "mem_swap").toSymbolicStub.retTy) (fun r _ => by
        simp [LLBC.FunSig.toSymbolicStub, toSymbolicTy,
          LLBCSharp.Ty.collectNestedOuterRegions, hnb, ht_cor])
    exact hpair.1
  have hbox_mut : (boxLeakValSigOf τ "box_leak_val").toSymbolicStub.hasMutSignature = true := by
    simp [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, toSymbolicTy]
  have hswap_mut : (memSwapSigOf τ "mem_swap").toSymbolicStub.hasMutSignature = true := by
    simp [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, toSymbolicTy]
  dsimp only [lasSynthFnSem, synthGenFnSemFlat, GenDeriv.absIdsOf, GenDeriv.A_extOf,
    GenDeriv.P_extOf, GenDeriv.M_extOf, GenDeriv.paramValsOf, GenDeriv.Ω₀Of,
    GenDeriv.hinitOf, GenDeriv.hevalOf, GenDeriv.hexitOf, leakAndSwapGenDeriv]
  apply Eq.trans (congrArg (fun ks => LLBCSharp.initSymWrapITree _ _ _ _
    (synthSymEvalStmtGenITree leakAndSwapReorgHint leakAndSwapRelHint prog fnEnv (fun _ => τ) _ ks)
    [dv_x, dv_y]) (synthExitContsFlat_singleton _ _ _ _ leakAndSwapFinalHint_exit))
  conv => lhs; arg 5; arg 6; whnf
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree]
  conv => lhs; arg 5; arg 6; whnf
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree]
  have h_imp_nil :
      List.filterMap
        (fun tp : TyParamDecl =>
          if tp.noBorrows = true then none else Option.map (fun r => (tp, r)) tp.implicitRegion)
        leakAndSwapGenDecl.tyParams = [] := rfl
  conv => lhs; arg 1; dsimp only [leakAndSwapGenDecl]
  dsimp only [LLBCSharp.initSymWrapITree, SubstInitFinal.flatAbsIds, SubstInitFinal.keptImpMainIds,
    SubstInitFinal.initMainImpIdsOf, substGFunDecl, substGFunSig, SafeFunDecl.toSymbolicFunDecl,
    toSymbolicFunDecl, toSymbolicVarTy, GFunDecl.implicitRegions, TyParamDecl.implicitRegion,
    List.flatMap, List.filterMap, List.map, List.zip, List.zipWith,
    List.foldr, List.foldl, List.append, List.headD, List.take, List.length_cons, List.length_nil]
  simp only [h_imp_nil, List.zipWith_nil_right, List.filter_nil, List.map_nil, List.append_nil]
  dsimp only [List.foldl, LLBCSharp.Val.expandShrLoans, LLBCSharp.Val.expandShrLoansStep,
    LLBCSharp.bindValSymsValITree, substGVal, substGValWith, substGTySym]
  conv => lhs; pattern (prog.findFun? "box_leak_val"); rw [hbox]
  dsimp only [LLBCSharp.applyCallSymbolicITree, LLBCSharp.Val.isBot,
    LLBCSharp.EvalArgsListITree, LLBCSharp.translateOperandITree, LLBCSharp.translatePlaceITree,
    substGOperandSym, substGOperand, toSymbolicOperand, substGPlaceSym, substGPlace,
    toSymbolicPlace]
  simp only [↓reduceIte, LLBCSharp.SemEnv.getVar_setBack, LLBCSharp.SemEnv.getVar_setVar,
    VarKey.prog.injEq, String.reduceEq, reduceCtorEq, ITree.bind_ret, hfn_box, boxLeakValSem,
    ITree.bind_later]
  congr 1
  dsimp only [LLBCSharp.bindCallBacksFor, LLBCSharp.bindCallBacks,
    LLBCSharp.bindValSymsValITree, LLBCSharp.Val.expandShrLoans, LLBCSharp.Val.expandShrLoansStep,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.Place.rootVar, substGPlaceSym, substGPlace,
    toSymbolicPlace]
  simp only [hbox_mut, hbox_flat, List.isEmpty, ↓reduceIte, ITree.bind_ret]
  rw [substGRegionAbs?_of_not_implicit (by decide)]
  dsimp only [LLBCSharp.bindCallBacks]
  -- Step 2: y_loc := move y
  conv => lhs; arg 6; whnf
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree, List.headD,
    LLBCSharp.applyAssignITree, LLBCSharp.Val.isBot, LLBCSharp.translateRvalITree,
    LLBCSharp.translateOperandITree, LLBCSharp.translatePlaceITree,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.bindValSymsValITree,
    LLBCSharp.Place.rootVar, substGRvalSym, substGRval, substGOperandSym, substGOperand,
    substGPlaceSym, substGPlace, substGVal, substGValWith, substGTySym,
    toSymbolicRval, toSymbolicOperand, toSymbolicPlace]
  simp only [↓reduceIte, LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
    VarKey.prog.injEq, String.reduceEq, reduceCtorEq, ITree.bind_ret]
  -- Step 3: r1_rb := &mut *r1
  conv => lhs; arg 6; whnf
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree, List.headD,
    LLBCSharp.applyAssignITree, LLBCSharp.Val.isBot, LLBCSharp.translateRvalITree,
    LLBCSharp.translateOperandITree, LLBCSharp.translatePlaceITree,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.bindValSymsValITree,
    LLBCSharp.Place.rootVar, substGRvalSym, substGRval, substGOperandSym, substGOperand,
    substGPlaceSym, substGPlace, substGVal, substGValWith, substGTySym,
    toSymbolicRval, toSymbolicOperand, toSymbolicPlace]
  simp only [↓reduceIte, LLBCSharp.SemEnv.getVar_setVar,
    VarKey.prog.injEq, String.reduceEq, reduceCtorEq, ITree.bind_ret]
  -- Step 4: r2 := &mut y_loc
  conv => lhs; arg 6; whnf
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree, List.headD,
    LLBCSharp.applyAssignITree, LLBCSharp.Val.isBot, LLBCSharp.translateRvalITree,
    LLBCSharp.translateOperandITree, LLBCSharp.translatePlaceITree,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.bindValSymsValITree,
    LLBCSharp.Place.rootVar, substGRvalSym, substGRval, substGOperandSym, substGOperand,
    substGPlaceSym, substGPlace, substGVal, substGValWith, substGTySym,
    toSymbolicRval, toSymbolicOperand, toSymbolicPlace]
  simp only [↓reduceIte, LLBCSharp.SemEnv.getVar_setVar,
    VarKey.prog.injEq, String.reduceEq, ITree.bind_ret]
  -- Step 5: call mem_swap
  conv => lhs; arg 6; whnf
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree]
  conv => lhs; pattern (prog.findFun? "mem_swap"); rw [hswap]
  dsimp only [LLBCSharp.applyCallSymbolicITree, substGVal, substGValWith, substGTySym,
    LLBCSharp.EvalArgsListITree, LLBCSharp.translateOperandITree, LLBCSharp.translatePlaceITree,
    substGOperandSym, substGOperand, toSymbolicOperand, substGPlaceSym, substGPlace,
    toSymbolicPlace, List.map]
  dsimp only [LLBCSharp.Val.isBot, LLBCSharp.EvalArgsListITree, LLBCSharp.translateOperandITree,
    LLBCSharp.translatePlaceITree]
  simp only [↓reduceIte, LLBCSharp.SemEnv.getVar_setVar,
    VarKey.prog.injEq, String.reduceEq, ITree.bind_ret, hfn_swap, memSwapSem,
    ITree.bind_later]
  congr 1
  dsimp only [LLBCSharp.bindCallBacksFor, LLBCSharp.bindCallBacks,
    LLBCSharp.bindValSymsValITree, LLBCSharp.Val.expandShrLoans, LLBCSharp.Val.expandShrLoansStep,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.Place.rootVar, substGPlaceSym, substGPlace,
    toSymbolicPlace]
  simp only [hswap_mut, hswap_flat, List.isEmpty, ↓reduceIte, ITree.bind_ret]
  dsimp only [List.filterMap, List.map, List.filter]
  rw [substGRegionAbs?_of_not_implicit (by decide), substGRegionAbs?_of_not_implicit (by decide)]
  dsimp only [LLBCSharp.bindCallBacks, List.filterMap]
  have hreorg_opt : leakAndSwapReorgHint _ _ = some las_reorg := by
    simp [leakAndSwapReorgHint]
  have h_fin1 : List.finRange (0 + 1) = [⟨0, Nat.zero_lt_one⟩] := rfl
  rw [h_fin1, List.map_cons, List.map_nil, List.headD_cons, pickReorgBranch_singleton_eq hreorg_opt]
  rw [lowerReorgGenCont_las_reorg_eq τ (fun _ => pure [dv_y]) (fun _ => pure [dv_x]) _ _
    (by simp only [LLBCSharp.SemEnv.getBack_setVar]
        rw [semEnv_getBack_setBack_of_ne _ (by decide)]
        exact semEnv_getBack_setBack_of_eq _ (by decide) _)
    (by simp only [LLBCSharp.SemEnv.getBack_setVar]
        exact semEnv_getBack_setBack_of_eq _ (by decide) _)]
  dsimp only [Pure.pure, List.headD]
  simp only [ITree.bind_ret, List.getElem?_cons_zero, Option.getD_some]
  -- Step 6: ret := move r1; return
  conv => lhs; arg 6; whnf
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree, List.headD,
    LLBCSharp.applyAssignITree, LLBCSharp.Val.isBot, LLBCSharp.translateRvalITree,
    LLBCSharp.translateOperandITree, LLBCSharp.translatePlaceITree,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.bindValSymsValITree,
    LLBCSharp.Place.rootVar, substGRvalSym, substGRval, substGOperandSym, substGOperand,
    substGPlaceSym, substGPlace, substGVal, substGValWith, substGTySym,
    toSymbolicRval, toSymbolicOperand, toSymbolicPlace]
  simp only [↓reduceIte, LLBCSharp.SemEnv.getVar_setVar,
    VarKey.prog.injEq, String.reduceEq, ITree.bind_ret]
  conv => lhs; arg 6; whnf
  dsimp only [synthSymEvalStmtGenITree, List.length_cons, List.length_nil, List.take,
    Nat.add_zero, List.headD]
  have hmk : ∀ (ρ : LLBCSharp.SemEnv SpecE) (k : VarKey) (v : LLBC.DataVal),
      ({ vars := ρ.vars.set k v, backs := ρ.backs } : LLBCSharp.SemEnv SpecE) = ρ.setVar k v :=
    fun _ _ _ => rfl
  rw [hmk]
  rw [synthStateRelGenITree_lasFinal_eq τ
    (by simp only [LLBCSharp.SemEnv.getBack_setVar]
        rw [semEnv_getBack_setBack_of_ne _ (by decide),
          semEnv_getBack_setBack_of_ne _ (by decide)]
        simp only [LLBCSharp.SemEnv.getBack_setVar]
        rw [semEnv_getBack_setBack_of_ne _ (by decide)]
        simp [LLBCSharp.SemEnv.getBack_setBack])
    (by simp only [LLBCSharp.SemEnv.getBack_setVar]
        rw [semEnv_getBack_setBack_of_ne _ (by decide),
          semEnv_getBack_setBack_of_ne _ (by decide)]
        exact semEnv_getBack_setBack_of_eq _ (by decide) _)
    ⟨dv_x, by simp [LLBCSharp.SemEnv.getVar_setVar]⟩
    ⟨.lit .unit, by simp [LLBCSharp.SemEnv.getVar_setVar]⟩
    dv_y (by simp [LLBCSharp.SemEnv.getVar_setVar])]
  dsimp only [LLBCSharp.finalContITree, LLBCSharp.normalizeFinalBacks, LLBCSharp.normalizeBackIn,
    leakAndSwapGenDecl, substGFunDecl, substGFunSig, substGTy, toSymbolicFunDecl,
    SafeFunDecl.toSymbolicFunDecl, toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature,
    LLBCSharp.Ty.hasMutBorrows, SubstInitFinal.flatAbsIds, SubstInitFinal.keptImpMainIds,
    SubstInitFinal.initMainImpIdsOf, GFunDecl.implicitRegions, TyParamDecl.implicitRegion,
    instRegions, mapRegion, LLBCSharp.lookupBacksITree, List.map, List.filterMap, List.flatMap,
    List.zip, List.length_cons, List.length_nil, List.append]
  rw [allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ ht_hb]
  simp only [beq_iff_eq, reduceCtorEq, Bool.or_true, ↓reduceIte,
    LLBCSharp.SemEnv.getVar_setVar, LLBCSharp.SemEnv.getVar_setBack,
    LLBCSharp.SemEnv.getBack_setVar, LLBCSharp.SemEnv.getBack_setBack,
    ITree.bind_ret]
  rfl

/-! ## Section 3: Closed Unconditional End-to-End `PL.Iris` Adequacy (`Int` & `Cell<Int>`) -/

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

private def boxLeakIntExtFnEnv : FnEnv SpecE :=
  fun nm => (boxLeakIntExterns.find? (·.sig.name == nm)).map (·.fSem)

private def boxLeakCellExtFnEnv : FnEnv SpecE :=
  fun nm => (boxLeakCellExterns.find? (·.sig.name == nm)).map (·.fSem)

noncomputable def f_sem_las_int : FnSem SpecE :=
  lasSynthFnSem mainLeakAndSwapIntProg boxLeakIntExtFnEnv .int

noncomputable def f_sem_las_cell : FnSem SpecE :=
  lasSynthFnSem mainLeakAndSwapCellProg boxLeakCellExtFnEnv (.adt (CellLib.cellSpec .int))

/-- Closed, unconditional end-to-end `PL.Iris` adequacy theorem for `leak_and_swap<Int>`. -/
theorem leak_and_swap_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_leak_and_swap_int" [])
      (initPLProgRtState (mainLeakAndSwapIntLinkedProg f_sem_las_int).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) := by
  refine mainLeakAndSwapInt_adequate f_sem_las_int ?_ ?_
  · have hbc0 := las_borrowChecksSafeNested .int mainLeakAndSwapIntProg boxLeakIntExtFnEnv
      (validTySubstBool_sound (by decide)) rfl rfl (fun _ => rfl) rfl rfl
    refine borrowChecksSafeNested_congr_fnEnv (fun fn hfn => ?_) hbc0
    have hcf : leakAndSwapIntSafeDecl.toSymbolicFunDecl.body.calledFuns =
        ["box_leak_val", "mem_swap"] := rfl
    rw [hcf] at hfn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl <;> rfl
  · intro _ MSpec vx vy
    istart
    rw [f_sem_las_int, lasSynthFnSem_eq .int rfl rfl (fun _ => rfl)
      mainLeakAndSwapIntProg boxLeakIntExtFnEnv rfl rfl rfl rfl]
    rw [ITree.Iris.wp, wpWith_later]; imodintro; inext
    rw [wpWith_later]; imodintro; inext
    rw [wpWith_ret]; imodintro
    isplitl []
    · ipureintro; rfl
    · iexists (fun _ => ITree.ret [])
      isplitl []
      · ipureintro; rfl
      · iintro %w
        rw [ITree.Iris.wp, wpWith_ret]; imodintro; ipureintro; rfl

/-- Closed, unconditional end-to-end `PL.Iris` adequacy theorem for `leak_and_swap<Cell<Int>>`. -/
theorem leak_and_swap_cell_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_leak_and_swap_cell" [])
      (initPLProgRtState (mainLeakAndSwapCellLinkedProg f_sem_las_cell).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) := by
  refine mainLeakAndSwapCell_adequate f_sem_las_cell ?_ ?_
  · have hbc0 := las_borrowChecksSafeNested (.adt (CellLib.cellSpec .int))
      mainLeakAndSwapCellProg boxLeakCellExtFnEnv
      (validTySubstBool_sound (by decide)) rfl rfl (fun _ => rfl) rfl rfl
    refine borrowChecksSafeNested_congr_fnEnv (fun fn hfn => ?_) hbc0
    have hcf : leakAndSwapCellIntSafeDecl.toSymbolicFunDecl.body.calledFuns =
        ["box_leak_val", "mem_swap"] := rfl
    rw [hcf] at hfn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl <;> rfl
  · intro _ MSpec cid₁ cid₂
    istart
    rw [f_sem_las_cell, lasSynthFnSem_eq (.adt (CellLib.cellSpec .int)) rfl rfl (fun _ => rfl)
      mainLeakAndSwapCellProg boxLeakCellExtFnEnv rfl rfl rfl rfl]
    rw [ITree.Iris.wp, wpWith_later]; imodintro; inext
    rw [wpWith_later]; imodintro; inext
    rw [wpWith_ret]; imodintro
    isplitl []
    · ipureintro; rfl
    · iexists (fun _ => ITree.ret [])
      isplitl []
      · ipureintro; rfl
      · iintro %w
        rw [ITree.Iris.wp, wpWith_ret]; imodintro; ipureintro; rfl

end LeanDev.LLBC.GenericSafe