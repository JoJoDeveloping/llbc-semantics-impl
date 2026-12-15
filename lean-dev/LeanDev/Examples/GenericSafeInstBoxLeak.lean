import LeanDev.LLBCSharp.Generic.SubstTopNestedCall
import LeanDev.Examples.GenericSafeAdequacyBoxLeak
import LeanDev.LLBCSharp.Generic.BoxLeakGenDeriv

/-!
# Closed Unconditional End-to-End `PL.Iris` Adequacy for Generic `'static` `leak_and_swap` (`Examples/GenericSafeInstBoxLeak.lean`)

Stage 4 flagship end-to-end instances:
1. Lowers the single polymorphic regionless `leakAndSwapGenDeriv` (`Generic/BoxLeakGenDeriv.lean`)
   via `borrowChecksSafeNested_of_genDeriv_flat_nc_with` (`Generic/SubstTopNestedCall.lean`) for any
   borrow-free (`'static`) concrete type `τ`.
2. Cleanly reduces `lasSynthFnSem τ` to the composition of `boxLeakStaticSem` (`0` backward closures)
   and `memSwapSem`, returning `(dv_y, [])`.
3. Connects to `Examples/GenericSafeAdequacyBoxLeak.lean` to export two closed, unconditional
   `_root_.Iris.ProgramLogic.adequate .NotStuck` theorems over regionless `main` functions:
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
  · simp only [leakAndSwapGenDecl, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
    rcases hp with rfl | rfl <;> simp [noMutAroundBorrows]
  · simp [leakAndSwapGenDecl, noMutAroundBorrows]
    exact ⟨by decide, Or.inl (by decide)⟩

private theorem las_flatSubstWF (τ : LLBC.Ty)
    (hval : ValidTySubst leakAndSwapGenDecl.tyParams leakAndSwapGenDecl.regions (fun _ => τ)) :
    FunDeclFlatSubstWF leakAndSwapGenDecl (fun _ => τ) := by
  have hnm := noMutAroundBorrows_las τ
  refine ⟨hval, by decide, ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, by decide, by decide,
    hnm.1, hnm.2, by decide, by decide, rfl, ?_,
    rfl, rfl, by decide, by decide, rfl, by decide⟩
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
    dsimp only [reorgNoSplitNoShr] at hn
    rw [Bool.and_eq_true] at hn
    exact ⟨⟨(ih₀₁ hn.1).1, (ih₁₂ hn.2).1⟩, ⟨(ih₀₁ hn.1).2, (ih₁₂ hn.2).2⟩⟩
  | endMutBorrow | endShrBorrow | endSharedLoan | activateReserved
  | dropStaticMut | dropStaticLoanMut | freezeStatic | clearStaticAbs =>
    exact ⟨trivial, trivial⟩
  | dropStaticLoanShr => cases hn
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
  | splitPendingMutBorrow => cases hn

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

private theorem callExpectedChildTys_boxLeakStatic (τ : LLBC.Ty) :
    LLBCSharp.nestedInnerRegionsOf (boxLeakStaticSigOf τ "box_leak_val").toSymbolicStub.regions
      ((boxLeakStaticSigOf τ "box_leak_val").toSymbolicStub.params.map Prod.snd)
      (boxLeakStaticSigOf τ "box_leak_val").toSymbolicStub.retTy = [] ∧
    (boxLeakStaticSigOf τ "box_leak_val").toSymbolicStub.callExpectedChildTys = [] :=
  ⟨rfl, rfl⟩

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
    (hbox : prog.findFun? "box_leak_val" = some (boxLeakStaticSigOf τ "box_leak_val").toSymbolicStub)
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
  have hchild_box := callExpectedChildTys_boxLeakStatic τ
  have hchild_swap := callExpectedChildTys_memSwap τ hnb ht_cor
  dsimp only [GenDeriv.hevalOf, GenDeriv.Ω₀Of, GenDeriv.SOf, leakAndSwapGenDeriv]
  conv => whnf
  simp only [symEvalStmtGen_valid_nc, symEvalContGen_valid_nc]
  refine ⟨?_, ?_, trivial⟩
  · -- las_step1: box_leak_val
    refine ⟨⟨rfl, trivial⟩, hno_b, hno_ns, (boxLeakStaticSigOf τ "box_leak_val").toSymbolicStub, hbox,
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
      change GTy.containsRegion leakAndSwapGenDecl.tyParams r (.refMut LLBCSharp.staticRegion (.tvar 0)) = true at hr
      simp [GTy.containsRegion, leakAndSwapGenDecl] at hr
      subst hr; decide
    · intro A hA _ _ _ _
      cases hA
    · intro A hA _ _
      cases hA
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
        simp only [gMemSwapSig, List.mem_map, Prod.exists, List.mem_cons, List.not_mem_nil,
          _root_.or_false] at hτ'
        rcases hτ' with ⟨_, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
        · change GTy.containsRegion leakAndSwapGenDecl.tyParams r (.refMut 0 (.tvar 0)) = true at hr
          simp [GTy.containsRegion, leakAndSwapGenDecl] at hr; subst hr; decide
        · change GTy.containsRegion leakAndSwapGenDecl.tyParams r (.refMut 1 (.tvar 0)) = true at hr
          simp [GTy.containsRegion, leakAndSwapGenDecl] at hr; subst hr; decide
      · intro r hr
        change GTy.containsRegion leakAndSwapGenDecl.tyParams r .unit = true at hr; cases hr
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
  | toAbsSymB | substSymBAt | substLoan | reborrowMutBorrow | mergeAbs | mergeAbsWaits
  | mergeParentChildWaits | absPerm | absPermProjs | absClearValue | absTaintNoPureShr
  | dropStaticMut | dropStaticLoanMut | dropStaticLoanShr | dropStaticShr
  | clearStaticAbs | introEmptyAbs => cases hr

private theorem gstate_push_nil (Ω : GState) :
    Ω.pushAbsList [] = Ω := by
  cases Ω; simp [GState.pushAbsList]

private theorem validForConcrete_toAbs_empty_ap
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (Ω_l : GState) (u : LLBCSharp.Unnamed) (v : GVal)
    (hlook : Ω_l.lookupIdent? (.unnamed u) = some v) (habs : ToAbsGen tps v [])
    (hnodup : (([] : List GRegionAbs).map GRegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ ([] : List GRegionAbs), Ω_l.FreshAbsId A.absId) :
    StateRelGen.validForConcrete false (fun _ => 0) tps fnRegs θ
      (StateRelGen.toAbs hlook habs hnodup hfresh) :=
  stateRel_validForConcrete_toAbs_empty hlook habs hnodup hfresh

private theorem validForConcrete_gstate_eq_rec {tps : List TyParamDecl}
    (fnRegs : List LLBC.RegionVar) (θ : TySubst) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁)
    (hr : r.validForConcrete false (fun _ => 0) tps fnRegs θ) :
    (@Eq.rec GState Ω₁ (fun x _ => StateRelGen tps Ω₀ x) r Ω₂ h).validForConcrete
      false (fun _ => 0) tps fnRegs θ := by
  cases h; exact hr

private theorem validForConcrete_of_eq_mp {tps : List TyParamDecl}
    (fnRegs : List LLBC.RegionVar) (θ : TySubst) {Ω₀ Ω₁ Ω₂ : GState}
    (hg : Ω₁ = Ω₂)
    (heq : StateRelGen tps Ω₀ Ω₁ = StateRelGen tps Ω₀ Ω₂)
    (x : StateRelGen tps Ω₀ Ω₁)
    (hx : x.validForConcrete false (fun _ => 0) tps fnRegs θ) :
    (Eq.mp heq x).validForConcrete false (fun _ => 0) tps fnRegs θ := by
  have hsub : heq = congrArg (StateRelGen tps Ω₀) hg := Subsingleton.elim _ _
  subst hsub; cases hg; exact hx

private theorem validForConcrete_of_eq_mpr {tps : List TyParamDecl}
    (fnRegs : List LLBC.RegionVar) (θ : TySubst) {Ω₀ Ω₁ Ω₂ : GState}
    (hg : Ω₂ = Ω₁)
    (heq : StateRelGen tps Ω₀ Ω₁ = StateRelGen tps Ω₀ Ω₂)
    (x : StateRelGen tps Ω₀ Ω₂)
    (hx : x.validForConcrete false (fun _ => 0) tps fnRegs θ) :
    (Eq.mpr heq x).validForConcrete false (fun _ => 0) tps fnRegs θ := by
  have hsub : heq = congrArg (StateRelGen tps Ω₀) hg.symm := Subsingleton.elim _ _
  subst hsub; cases hg; exact hx

private theorem validForConcrete_of_type_eq_rec {tps : List TyParamDecl}
    (fnRegs : List LLBC.RegionVar) (θ : TySubst) {Ω₀ Ω₁ Ω₂ : GState}
    (hg : Ω₁ = Ω₂)
    (heq : StateRelGen tps Ω₀ Ω₁ = StateRelGen tps Ω₀ Ω₂)
    (x : StateRelGen tps Ω₀ Ω₁)
    (hx : x.validForConcrete false (fun _ => 0) tps fnRegs θ) :
    (@Eq.rec Type (StateRelGen tps Ω₀ Ω₁) (fun α _ => α) x (StateRelGen tps Ω₀ Ω₂) heq).validForConcrete
      false (fun _ => 0) tps fnRegs θ := by
  have hsub : heq = congrArg (StateRelGen tps Ω₀) hg := Subsingleton.elim _ _
  subst hsub; cases hg; exact hx

private meta def mkErasePushNilEq (tySrc tyDst : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let Ω₁ := tySrc.appArg!
  let Ω₂ := tyDst.appArg!
  if Ω₁ == Ω₂ then
    return ← Lean.Meta.mkEqRefl Ω₁
  if Ω₁.isAppOfArity ``GState.pushAbsList 2 then
    return ← Lean.Meta.mkAppM ``gstate_push_nil #[Ω₁.appFn!.appArg!]
  if Ω₂.isAppOfArity ``GState.pushAbsList 2 then
    return ← Lean.Meta.mkEqSymm (← Lean.Meta.mkAppM ``gstate_push_nil #[Ω₂.appFn!.appArg!])
  throwError "mkErasePushNilEq: unexpected GState pair {Ω₁} vs {Ω₂}"

private meta partial def proveValidRel (regsE thetaE e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e := e.consumeMData
  if e.isHeadBetaTarget then
    return ← proveValidRel regsE thetaE e.headBeta
  if let .letE n t v b nondep := e then
    if nondep then
      return ← proveValidRel regsE thetaE (b.instantiate1 v)
    else
      return ← Lean.Meta.withLetDecl n t v fun fvar => do
        let pf ← proveValidRel regsE thetaE (b.instantiate1 fvar)
        Lean.Meta.mkLetFVars #[fvar] pf
  if e.isAppOfArity ``StateRelGen.trans 6 then
    let args := e.getAppArgs
    let p1 ← proveValidRel regsE thetaE args[4]!
    let p2 ← proveValidRel regsE thetaE args[5]!
    return ← Lean.Meta.mkAppM ``And.intro #[p1, p2]
  if e.isAppOf ``StateRelGen.moveValue || e.isAppOf ``StateRelGen.toSymbolic || e.isAppOf ``StateRelGen.refl then
    return Lean.mkConst ``True.intro
  if e.isAppOfArity ``StateRelGen.toAbs 9 then
    let args := e.getAppArgs
    return Lean.mkAppN (Lean.mkConst ``validForConcrete_toAbs_empty_ap)
      #[args[0]!, regsE, thetaE, args[1]!, args[2]!, args[3]!, args[5]!, args[6]!, args[7]!, args[8]!]
  if e.isAppOfArity ``Eq.mp 4 then
    let args := e.getAppArgs
    let hg ← mkErasePushNilEq args[0]! args[1]!
    let hx ← proveValidRel regsE thetaE args[3]!
    return ← Lean.Meta.mkAppM ``validForConcrete_of_eq_mp #[regsE, thetaE, hg, args[2]!, args[3]!, hx]
  if e.isAppOfArity ``Eq.mpr 4 then
    let args := e.getAppArgs
    let hg ← mkErasePushNilEq args[1]! args[0]!
    let hx ← proveValidRel regsE thetaE args[3]!
    return ← Lean.Meta.mkAppM ``validForConcrete_of_eq_mpr #[regsE, thetaE, hg, args[2]!, args[3]!, hx]
  if e.isAppOfArity ``Eq.rec 6 || e.isAppOfArity ``Eq.ndrec 6 then
    let args := e.getAppArgs
    if args[0]!.isSort then
      let hg ← mkErasePushNilEq args[1]! args[4]!
      let hx ← proveValidRel regsE thetaE args[3]!
      return ← Lean.Meta.mkAppM ``validForConcrete_of_type_eq_rec #[regsE, thetaE, hg, args[5]!, args[3]!, hx]
    else
      let hx ← proveValidRel regsE thetaE args[3]!
      return ← Lean.Meta.mkAppM ``validForConcrete_gstate_eq_rec #[regsE, thetaE, args[5]!, args[3]!, hx]
  if let some e' ← Lean.Meta.unfoldDefinition? e then
    return ← proveValidRel regsE thetaE e'
  throwError "proveValidRel: unhandled StateRelGen term {e}"

private meta partial def peelToEqRecParts (e : Lean.Expr) :
    Lean.MetaM (Lean.Expr × Lean.Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Eq.rec 6 || e.isAppOfArity ``Eq.ndrec 6 then
    let args := e.getAppArgs
    return (args[3]!, args[5]!)
  if e.isHeadBetaTarget then
    return ← peelToEqRecParts e.headBeta
  if let .letE n t v b _ := e then
    return ← Lean.Meta.withLetDecl n t v fun fvar => do
      let (r, h) ← peelToEqRecParts (b.instantiate1 fvar)
      return (← Lean.Meta.mkLetFVars #[fvar] r, h)
  if let some e' ← Lean.Meta.unfoldDefinition? e then
    return ← peelToEqRecParts e'
  throwError "peelToEqRecParts: expected Eq.rec, got {e}"

private meta partial def peelToTrans (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e := e.consumeMData
  if e.isAppOfArity ``StateRelGen.trans 6 then
    return e
  if e.isHeadBetaTarget then
    return ← peelToTrans e.headBeta
  if let .letE _ _ v b _ := e then
    return ← peelToTrans (b.instantiate1 v)
  if let some e' ← Lean.Meta.unfoldDefinition? e then
    return ← peelToTrans e'
  throwError "peelToTrans: expected StateRelGen.trans, got {e}"

scoped elab "exact_valid_eq_rec " regs:term " ; " theta:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let gTy ← Lean.instantiateMVars (← g.getType)
    let some relExpr ← gTy.getAppArgs.findM? (fun a => do
      return (← Lean.Meta.inferType a).isAppOf ``StateRelGen)
      | throwError "exact_valid_eq_rec: StateRelGen argument not found"
    let regsE ← Lean.Elab.Tactic.elabTerm regs (some (← Lean.Meta.mkAppM ``List #[Lean.mkConst ``LLBC.RegionVar]))
    let thetaE ← Lean.Elab.Tactic.elabTerm theta (some (Lean.mkConst ``TySubst))
    let pf ← proveValidRel regsE thetaE relExpr
    g.assign pf
    Lean.Elab.Tactic.replaceMainGoal []

private theorem las_Ω_exit_abs :
    las_Ω_exit.abs =
      [ { absId := 0, regions := [LLBCSharp.staticRegion], vals := [.loanMut 0 (.tvar 0)],
          projs := [], waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false,
          noPureShr := false } ] := by
  decide

private def las_Ω_clean_flat : GState :=
  { env :=
      [ (.var "x", .bot (.tvar 0)), (.var "y", .bot (.tvar 0)),
        (.var "r1", .bot (.refMut LLBCSharp.staticRegion (.tvar 0))), (.var "y_loc", .bot (.tvar 0)),
        (.var "r1_rb", .bot (.refMut 1 (.tvar 0))), (.var "r2", .bot (.refMut 2 (.tvar 0))),
        (.var "u", .bot .unit), (.var "ret", .borrowMut 0 (.sym 4 (.tvar 0))) ]
    abs :=
      [ { absId := 0, regions := [LLBCSharp.staticRegion], vals := [.loanMut 0 (.tvar 0)],
          projs := [], waitsOn := [], edgeOutIds := [], isImplicit := false, isPipe := false,
          noPureShr := false } ]
    nextLoan := 0, nextSym := 0, nextAbs := 0 }

section ExitValid
attribute [local irreducible] las_Ω_exit

private theorem las_exitValid (τ : LLBC.Ty) :
    GenDerivFlatExitValid leakAndSwapFinalHint (fun _ => τ)
      leakAndSwapGenDeriv.hinitOf leakAndSwapGenDeriv.hexitOf := by
  intro p hp _hret
  dsimp only [GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hexitOf, leakAndSwapGenDeriv] at hp ⊢
  simp only [List.mem_singleton] at hp
  subst hp
  dsimp only [pickFinalRet, pickFinal]
  rw [leakAndSwapFinalHint_exit]
  refine ⟨rfl, ?_⟩
  dsimp only [finalSymRelOf, lasFinal, las_rel_final]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- las_rel_vars1
    exact_valid_eq_rec leakAndSwapGenDecl.regions ; (fun _ => τ)
  · -- las_rel_vars2
    exact_valid_eq_rec leakAndSwapGenDecl.regions ; (fun _ => τ)
  · -- hsl (substLoan)
    dsimp only [StateRelGen.validForConcrete]
    refine ⟨fun h => False.elim (Bool.false_ne_true h),
      fun h => False.elim (Bool.false_ne_true h), ?_⟩
    have hclean_eq :
        substGStateWith false (fun _ => 0) leakAndSwapGenDecl.tyParams (fun _ => τ)
          { env :=
              [ (.var "x", .bot (.tvar 0)), (.var "y", .bot (.tvar 0)),
                (.var "r1", .bot (.refMut LLBCSharp.staticRegion (.tvar 0))), (.var "y_loc", .bot (.tvar 0)),
                (.var "r1_rb", .bot (.refMut 1 (.tvar 0))), (.var "r2", .bot (.refMut 2 (.tvar 0))),
                (.var "u", .bot .unit), (.var "ret", .borrowMut 0 (.sym 4 (.tvar 0))) ]
            abs := las_Ω_exit.abs
            nextLoan := 0, nextSym := 0, nextAbs := 0 } =
        substGStateWith false (fun _ => 0) leakAndSwapGenDecl.tyParams (fun _ => τ) las_Ω_clean_flat := by
      dsimp only [substGStateWith, las_Ω_clean_flat]
      rw [las_Ω_exit_abs]
    erw [hclean_eq]
    exact las_concrete_validSubstLoan (her := by
      simp [las_Ω_clean_flat, GRegionAbs.isErased])
  · -- hts (toSymbolic)
    exact_valid_eq_rec leakAndSwapGenDecl.regions ; (fun _ => τ)

end ExitValid

private theorem las_borrowChecksSafeNested (τ : LLBC.Ty)
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE)
    (hval : ValidTySubst leakAndSwapGenDecl.tyParams leakAndSwapGenDecl.regions (fun _ => τ))
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (ht_cor : ∀ r, (toSymbolicTy τ).collectNestedOuterRegions r = [])
    (hbox : prog.findFun? "box_leak_val" = some (boxLeakStaticSigOf τ "box_leak_val").toSymbolicStub)
    (hswap : prog.findFun? "mem_swap" = some (memSwapSigOf τ "mem_swap").toSymbolicStub) :
    BorrowChecksSafeNested prog fnEnv
      (substGFunDecl (fun _ => τ) leakAndSwapGenDecl).toSymbolicFunDecl
      (synthGenFnSemFlat leakAndSwapReorgHint leakAndSwapRelHint prog fnEnv
        (fun _ => τ) leakAndSwapGenDeriv leakAndSwapFinalHint) :=
  borrowChecksSafeNested_of_genDeriv_flat_nc_with leakAndSwapReorgHint leakAndSwapRelHint
    prog fnEnv (fun _ => τ) (las_flatSubstWF τ hval)
    leakAndSwapGenDeriv leakAndSwapFinalHint
    (las_valid τ hnb ht_hb ht_cor prog hbox hswap)
    (las_exitValid τ)

/-! ## Section 2: Clean Parametric ITree Reduction (`lasSynthFnSem_eq`) -/

private noncomputable def lasSynthFnSem (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE)
    (τ : LLBC.Ty) : FnSem SpecE :=
  synthGenFnSemFlat leakAndSwapReorgHint leakAndSwapRelHint prog fnEnv
    (fun _ => τ) leakAndSwapGenDeriv leakAndSwapFinalHint

private theorem pickReorgBranch_singleton_eq {E : Effect} {R : Type}
    {tps : List TyParamDecl} {reorgHint : ReorgHint tps} {θ : TySubst}
    {o : LLBCSharp.Outcome} {Ω₀ Ω₁ : GState}
    {h : ReorgGen tps Ω₀ Ω₁} (hopt : reorgHint Ω₀ Ω₁ = some h)
    (hex : ∃ q' ∈ [(o, Ω₁)], (o, Ω₀).1 = q'.1 ∧ Nonempty (ReorgGen tps (o, Ω₀).2 q'.2))
    (ks : List (LLBCSharp.ContITree E R)) :
    lowerReorgGenCont tps θ (pickReorgBranch reorgHint hex).2.2
        (ks.getD (pickReorgBranch reorgHint hex).1.1 (fun _ => ITree.ub)) =
      lowerReorgGenCont tps θ h (ks.headD (fun _ => ITree.ub)) := by
  have heq := pickReorgBranch_of_find_some
    (findReorgIdx?_cons_hit (p := (o, Ω₀)) (q := (o, Ω₁)) (qs := []) rfl hopt) hex
  generalize pickReorgBranch reorgHint hex = w at *
  subst heq
  cases ks <;> rfl

private theorem synthExitContsFlat_singleton {E : Effect} {gfd : GFunDecl}
    {absIds : List LLBCSharp.AbsId} {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_ext M_ext : LLBC.RegionVar → List GAbsProj} {paramVals : List GVal} {Ω₀ Ω_e Ω_f : GState}
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀) (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ [(LLBCSharp.Outcome.ret, Ω_e)],
      (∃ Ω₁_p, p.1 = .panic ∧
        Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
      ∃ Ω₁, p.1 = .ret ∧
        Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))
    {hf : FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω_e Ω_f}
    (hopt : finalHint Ω_e = some ⟨Ω_f, hf⟩) :
    synthExitContsFlat (E := E) finalHint θ hinit hexit =
      [synthStateRelGenITree false (fun _ => 0) gfd.tyParams θ (finalSymRelOf hf)
        (LLBCSharp.finalContITree (substGFunDecl θ gfd).toSymbolicFunDecl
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
  | plain | sharedBorrow | sharedLoan | mutLoan | mutBorrow | symB => cases hnil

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
    absPermProjs | absClearValue | absTaintNoPureShr |
    dropStaticMut | dropStaticLoanMut | dropStaticLoanShr | dropStaticShr |
    clearStaticAbs | introEmptyAbs => cases hr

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

private theorem regionAbs_isStatic_false_of_gabs {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId} {A : GRegionAbs}
    (hr : A.regions = [0] ∨ A.regions = [1])
    (himp : A.regions.all (fun r => (tps.find? (fun tp => tp.implicitRegion == some r)).isNone) = true) :
    LLBCSharp.RegionAbs.isStatic
      { absId := A.absId, regions := A.regions.flatMap (mapRegion tps θ),
        vals := A.vals.map (substGVal θ), projs := A.projs.filterMap (substGAbsProj? tps θ),
        waitsOn := A.waitsOn.filter (fun w => decide (w ∈ keptIds)),
        edgeOutTys := (A.edgeOutIds.filter (fun cid => decide (cid ∈ keptIds))).map (·, []),
        noPureShr := A.noPureShr } = false := by
  rcases hr with hr | hr <;> rw [hr] at himp ⊢ <;> simp only [List.all_cons, List.all_nil,
    Bool.and_true, Option.isNone_iff_eq_none] at himp <;>
    simp [LLBCSharp.RegionAbs.isStatic, mapRegion, himp] <;> decide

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

private theorem lowerReorgGenCont_trans {E : Effect} {R : Type}
    {tps : List TyParamDecl} {θ : TySubst} {Ω₀ Ω₁ Ω₂ : GState}
    (h₀₁ : ReorgGen tps Ω₀ Ω₁) (h₁₂ : ReorgGen tps Ω₁ Ω₂)
    (k : LLBCSharp.ContITree E R) :
    lowerReorgGenCont tps θ (.trans h₀₁ h₁₂) k =
      lowerReorgGenCont tps θ h₀₁ (lowerReorgGenCont tps θ h₁₂ k) := rfl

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
      some (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub) := by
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
      ITree.bind (match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub)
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

private theorem holeOrFallbackReaderITree_subst_inVar_hole_sym {E : Effect}
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {x : String}
    {σ : LLBCSharp.SymId} {τ_s : GTy}
    (hlook : Ω.lookupHole? (GHole.inVar (.var x) .hole) = some (.sym σ τ_s))
    (v : GVal) (ρ : LLBCSharp.SemEnv E) :
    holeOrFallbackReaderITree (substGStateWith false (fun _ => 0) tps θ Ω)
      (substGHole (GHole.inVar (.var x) .hole))
      (substGValWith false (fun _ => 0) θ v) ρ =
      match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub := by
  simp only [GState.lookupHole?, Option.bind_eq_some_iff, GHole.lookupVal?] at hlook
  obtain ⟨v₀, hid, hv₀⟩ := hlook
  injection hv₀ with hv₀; subst hv₀
  have hsub :
      LLBCSharp.holeToITreeState (E := E) (substGStateWith false (fun _ => 0) tps θ Ω)
        (substGHole (GHole.inVar (.var x) .hole)) =
        some (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub) := by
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
      match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub := by
  simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
  obtain ⟨v₀, hv_hole⟩ := hlook
  have hid : Ω.lookupIdent? (.var x) = some v₀ := hv_hole.1
  have hsub :
      LLBCSharp.holeToITreeState (E := E) (substGStateWith false (fun _ => 0) tps θ Ω)
        (substGHole (GHole.inVar (.var x) (.borrowMut ℓ .hole))) =
        some (fun ρ => match ρ.getVar (.sym σ) with | some dv => .ret dv | none => ITree.ub) := by
    cases v₀ with
    | borrowMut ℓ' v₁ =>
      have h1 := hv_hole.2
      simp only [GHole.lookupVal?] at h1
      injection h1 with hv₁; subst hv₁
      simp [LLBCSharp.holeToITreeState, substGHole, substGValHole, LLBCSharp.State.lookup,
        substGStateWith_lookupIdent?, hid, substGValWith, LLBCSharp.Val.stripLoans]; rfl
    | _ => simp [GHole.lookupVal?] at hv_hole
  simp [holeOrFallbackReaderITree, hsub]

private def retLookupCont {E : Effect} (ρ : LLBCSharp.SemEnv E) :
    ITree (BaseE ⊕ₑ E) (LLBCSharp.FnOutcome E) :=
  match ρ.getVar (.prog "ret") with
  | some d => ITree.ret (.inl (d, []))
  | none => ITree.ub

private theorem retLookupCont_eq {E : Effect} {ρ : LLBCSharp.SemEnv E} {dv : LLBC.DataVal}
    (h : ρ.getVar (.prog "ret") = some dv) :
    retLookupCont ρ = ITree.ret (.inl (dv, [])) := by
  dsimp only [retLookupCont]; rw [h]

private theorem semEnv_getVar_setVar_ne {E : Effect} {ρ : LLBCSharp.SemEnv E}
    {k k' : VarKey} {v : LLBC.DataVal} {res : Option LLBC.DataVal}
    (hne : k ≠ k') (h : ρ.getVar k = res) :
    (ρ.setVar k' v).getVar k = res := by
  rw [LLBCSharp.SemEnv.getVar_setVar]; simp [hne, h]

private theorem semEnv_getVar_setVar_hit {E : Effect} {ρ : LLBCSharp.SemEnv E}
    {k k' : VarKey} {v : LLBC.DataVal} (heq : k = k') :
    (ρ.setVar k' v).getVar k = some v := by
  subst heq; simp [LLBCSharp.SemEnv.getVar_setVar]

private theorem synthStateRelGenITree_trans_ap {E : Effect} {R : Type}
    {tps : List TyParamDecl} (θ : TySubst) {Ω₀ Ω₁ Ω₂ : GState}
    (h₀₁ : StateRelGen tps Ω₀ Ω₁) (h₁₂ : StateRelGen tps Ω₁ Ω₂)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    synthStateRelGenITree false (fun _ => 0) tps θ (.trans h₀₁ h₁₂) k ρ =
      synthStateRelGenITree false (fun _ => 0) tps θ h₀₁
        (synthStateRelGenITree false (fun _ => 0) tps θ h₁₂ k) ρ := rfl

private theorem synthStateRelGenITree_eq_rec_ap {E : Effect} {R : Type}
    {tps : List TyParamDecl} (θ : TySubst) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E) :
    synthStateRelGenITree false (fun _ => 0) tps θ
      (@Eq.rec GState Ω₁ (fun x _ => StateRelGen tps Ω₀ x) r Ω₂ h) k ρ =
      synthStateRelGenITree false (fun _ => 0) tps θ r k ρ := by
  cases h; rfl

scoped elab "step_synth_eq_rec " theta:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let gTy ← Lean.instantiateMVars (← g.getType)
    let some (_, lhs, rhs) := gTy.eq? | throwError "step_synth_eq_rec: expected equality goal"
    let ρ := lhs.appArg!
    let k := lhs.appFn!.appArg!
    let relExpr := lhs.appFn!.appFn!.appArg!
    let thetaE ← Lean.Elab.Tactic.elabTerm theta (some (Lean.mkConst ``TySubst))
    let (r, h) ← peelToEqRecParts relExpr
    let stepPf ← Lean.Meta.mkAppM ``synthStateRelGenITree_eq_rec_ap #[thetaE, h, r, k, ρ]
    let stepTy ← Lean.Meta.inferType stepPf
    let some (_, _, mid) := stepTy.eq? | unreachable!
    let newGoalTy ← Lean.Meta.mkEq mid rhs
    let newGoal ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar newGoalTy
    let fullPf ← Lean.Meta.mkEqTrans stepPf newGoal
    g.assign fullPf
    Lean.Elab.Tactic.replaceMainGoal [newGoal.mvarId!]

scoped elab "step_synth_trans " theta:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let gTy ← Lean.instantiateMVars (← g.getType)
    let some (_, lhs, rhs) := gTy.eq? | throwError "step_synth_trans: expected equality goal"
    let ρ := lhs.appArg!
    let k := lhs.appFn!.appArg!
    let relExpr := lhs.appFn!.appFn!.appArg!
    let thetaE ← Lean.Elab.Tactic.elabTerm theta (some (Lean.mkConst ``TySubst))
    let tr ← peelToTrans relExpr
    let trArgs := tr.getAppArgs
    let h01 := trArgs[4]!
    let h12 := trArgs[5]!
    let stepPf ← Lean.Meta.mkAppM ``synthStateRelGenITree_trans_ap #[thetaE, h01, h12, k, ρ]
    let stepTy ← Lean.Meta.inferType stepPf
    let some (_, _, mid) := stepTy.eq? | unreachable!
    let newGoalTy ← Lean.Meta.mkEq mid rhs
    let newGoal ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar newGoalTy
    let fullPf ← Lean.Meta.mkEqTrans stepPf newGoal
    g.assign fullPf
    Lean.Elab.Tactic.replaceMainGoal [newGoal.mvarId!]

private noncomputable abbrev synthRelFlat {E : Effect} {R : Type}
    {tps : List TyParamDecl} (θ : TySubst) {Ω₀ Ω₁ : GState}
    (r : StateRelGen tps Ω₀ Ω₁) (k : LLBCSharp.ContITree E R) : LLBCSharp.ContITree E R :=
  synthStateRelGenITree false (fun _ => 0) tps θ r k

private theorem synthStateRelGenITree_noop_trans {E : Effect} {R : Type}
    {tps : List TyParamDecl} (θ : TySubst) {Ω₀ Ω₁ Ω₂ : GState}
    (h₀₁ : StateRelGen tps Ω₀ Ω₁) (h₁₂ : StateRelGen tps Ω₁ Ω₂)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (p₁ : synthStateRelGenITree false (fun _ => 0) tps θ h₀₁
      (synthRelFlat θ h₁₂ k) ρ = synthRelFlat θ h₁₂ k ρ)
    (p₂ : synthStateRelGenITree false (fun _ => 0) tps θ h₁₂ k ρ = k ρ) :
    synthStateRelGenITree false (fun _ => 0) tps θ (.trans h₀₁ h₁₂) k ρ = k ρ :=
  Eq.trans p₁ p₂

private theorem synthStateRelGenITree_noop_gstate_eq_rec {E : Effect} {R : Type}
    {tps : List TyParamDecl} (θ : TySubst) {Ω₀ Ω₁ Ω₂ : GState}
    (h : Ω₁ = Ω₂) (r : StateRelGen tps Ω₀ Ω₁)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (hr : synthStateRelGenITree false (fun _ => 0) tps θ r k ρ = k ρ) :
    synthStateRelGenITree false (fun _ => 0) tps θ
      (@Eq.rec GState Ω₁ (fun x _ => StateRelGen tps Ω₀ x) r Ω₂ h) k ρ = k ρ := by
  cases h; exact hr

private theorem synthStateRelGenITree_of_eq_mp {E : Effect} {R : Type}
    {tps : List TyParamDecl} (θ : TySubst) {Ω₀ Ω₁ Ω₂ : GState}
    (hg : Ω₁ = Ω₂)
    (heq : StateRelGen tps Ω₀ Ω₁ = StateRelGen tps Ω₀ Ω₂)
    (x : StateRelGen tps Ω₀ Ω₁)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (hx : synthStateRelGenITree false (fun _ => 0) tps θ x k ρ = k ρ) :
    synthStateRelGenITree false (fun _ => 0) tps θ (Eq.mp heq x) k ρ = k ρ := by
  have hsub : heq = congrArg (StateRelGen tps Ω₀) hg := Subsingleton.elim _ _
  subst hsub; cases hg; exact hx

private theorem synthStateRelGenITree_of_eq_mpr {E : Effect} {R : Type}
    {tps : List TyParamDecl} (θ : TySubst) {Ω₀ Ω₁ Ω₂ : GState}
    (hg : Ω₂ = Ω₁)
    (heq : StateRelGen tps Ω₀ Ω₁ = StateRelGen tps Ω₀ Ω₂)
    (x : StateRelGen tps Ω₀ Ω₂)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (hx : synthStateRelGenITree false (fun _ => 0) tps θ x k ρ = k ρ) :
    synthStateRelGenITree false (fun _ => 0) tps θ (Eq.mpr heq x) k ρ = k ρ := by
  have hsub : heq = congrArg (StateRelGen tps Ω₀) hg.symm := Subsingleton.elim _ _
  subst hsub; cases hg; exact hx

private theorem synthStateRelGenITree_of_type_eq_rec {E : Effect} {R : Type}
    {tps : List TyParamDecl} (θ : TySubst) {Ω₀ Ω₁ Ω₂ : GState}
    (hg : Ω₁ = Ω₂)
    (heq : StateRelGen tps Ω₀ Ω₁ = StateRelGen tps Ω₀ Ω₂)
    (x : StateRelGen tps Ω₀ Ω₁)
    (k : LLBCSharp.ContITree E R) (ρ : LLBCSharp.SemEnv E)
    (hx : synthStateRelGenITree false (fun _ => 0) tps θ x k ρ = k ρ) :
    synthStateRelGenITree false (fun _ => 0) tps θ
      (@Eq.rec Type (StateRelGen tps Ω₀ Ω₁) (fun α _ => α) x (StateRelGen tps Ω₀ Ω₂) heq) k ρ = k ρ := by
  have hsub : heq = congrArg (StateRelGen tps Ω₀) hg := Subsingleton.elim _ _
  subst hsub; cases hg; exact hx

private theorem synthStateRelGenITree_noop_toAbs_empty_spec
    (tps : List TyParamDecl) (θ : TySubst) (Ω_l : GState) (u : LLBCSharp.Unnamed) (v : GVal)
    (hlook : Ω_l.lookupIdent? (.unnamed u) = some v)
    (hplain : v.hasNoLoansOrBorrows tps = true)
    (hnodup : (([] : List GRegionAbs).map GRegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ ([] : List GRegionAbs), Ω_l.FreshAbsId A.absId)
    (k : LLBCSharp.ContITree SpecE (LLBCSharp.FnOutcome SpecE))
    (ρ : LLBCSharp.SemEnv SpecE) :
    synthStateRelGenITree false (fun _ => 0) tps θ
      (StateRelGen.toAbs hlook (.empty hplain) hnodup hfresh) k ρ = k ρ := rfl

private meta partial def proveSynthNoOp (thetaE k ρ e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e := e.consumeMData
  if e.isHeadBetaTarget then
    return ← proveSynthNoOp thetaE k ρ e.headBeta
  if let .letE n t v b nondep := e then
    if nondep then
      return ← proveSynthNoOp thetaE k ρ (b.instantiate1 v)
    else
      return ← Lean.Meta.withLetDecl n t v fun fvar => do
        let pf ← proveSynthNoOp thetaE k ρ (b.instantiate1 fvar)
        Lean.Meta.mkLetFVars #[fvar] pf
  if e.isAppOfArity ``StateRelGen.trans 6 then
    let args := e.getAppArgs
    let h01 := args[4]!
    let h12 := args[5]!
    let kMid ← Lean.Meta.mkAppM ``synthRelFlat #[thetaE, h12, k]
    let p1 ← proveSynthNoOp thetaE kMid ρ h01
    let p2 ← proveSynthNoOp thetaE k ρ h12
    return ← Lean.Meta.mkAppM ``synthStateRelGenITree_noop_trans #[thetaE, h01, h12, k, ρ, p1, p2]
  if e.isAppOfArity ``StateRelGen.toAbs 9 then
    let args := e.getAppArgs
    return Lean.mkAppN (Lean.mkConst ``synthStateRelGenITree_noop_toAbs_empty_spec)
      #[args[0]!, thetaE, args[1]!, args[2]!, args[3]!, args[5]!, args[6]!.appArg!, args[7]!, args[8]!, k, ρ]
  if e.isAppOfArity ``Eq.mp 4 then
    let args := e.getAppArgs
    let hg ← mkErasePushNilEq args[0]! args[1]!
    let hx ← proveSynthNoOp thetaE k ρ args[3]!
    return ← Lean.Meta.mkAppM ``synthStateRelGenITree_of_eq_mp #[thetaE, hg, args[2]!, args[3]!, k, ρ, hx]
  if e.isAppOfArity ``Eq.mpr 4 then
    let args := e.getAppArgs
    let hg ← mkErasePushNilEq args[1]! args[0]!
    let hx ← proveSynthNoOp thetaE k ρ args[3]!
    return ← Lean.Meta.mkAppM ``synthStateRelGenITree_of_eq_mpr #[thetaE, hg, args[2]!, args[3]!, k, ρ, hx]
  if e.isAppOfArity ``Eq.rec 6 || e.isAppOfArity ``Eq.ndrec 6 then
    let args := e.getAppArgs
    if args[0]!.isSort then
      let hg ← mkErasePushNilEq args[1]! args[4]!
      let hx ← proveSynthNoOp thetaE k ρ args[3]!
      return ← Lean.Meta.mkAppM ``synthStateRelGenITree_of_type_eq_rec #[thetaE, hg, args[5]!, args[3]!, k, ρ, hx]
    else
      let hx ← proveSynthNoOp thetaE k ρ args[3]!
      return ← Lean.Meta.mkAppM ``synthStateRelGenITree_noop_gstate_eq_rec #[thetaE, args[5]!, args[3]!, k, ρ, hx]
  if let some e' ← Lean.Meta.unfoldDefinition? e then
    return ← proveSynthNoOp thetaE k ρ e'
  throwError "proveSynthNoOp: unhandled StateRelGen term {e}"

scoped elab "step_synth_noop " theta:term : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let gTy ← Lean.instantiateMVars (← g.getType)
    let some (eqTy, lhs, rhs) := gTy.eq? | throwError "step_synth_noop: expected equality goal"
    let ρ := lhs.appArg!
    let k := lhs.appFn!.appArg!
    let relExpr := lhs.appFn!.appFn!.appArg!
    let thetaE ← Lean.Elab.Tactic.elabTerm theta (some (Lean.mkConst ``TySubst))
    let stepPf ← proveSynthNoOp thetaE k ρ relExpr
    let mid := (Lean.mkApp k ρ).headBeta
    let newGoalTy ← Lean.Meta.mkEq mid rhs
    let newGoal ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar newGoalTy
    let u ← Lean.Meta.getLevel eqTy
    let fullPf := Lean.mkAppN (Lean.mkConst ``Eq.trans [u]) #[eqTy, lhs, mid, rhs, stepPf, newGoal]
    g.assign fullPf
    Lean.Elab.Tactic.replaceMainGoal [newGoal.mvarId!]

section ExitValidSynth
attribute [local irreducible] las_Ω_exit

private theorem synthStateRelGenITree_lasFinal_retLookup (τ : LLBC.Ty)
    {ρ : LLBCSharp.SemEnv SpecE} {dv5 dv3 dv_ret : LLBC.DataVal}
    (h5 : ρ.getVar (.sym 5) = some dv5)
    (h3 : ρ.getVar (.sym 3) = some dv3)
    (h4 : ρ.getVar (.sym 4) = some dv_ret)
    (hret : ρ.getVar (.prog "ret") = some dv_ret) :
    synthStateRelGenITree false (fun _ => 0) leakAndSwapGenDecl.tyParams (fun _ => τ)
        (finalSymRelOf lasFinal) retLookupCont ρ =
      ITree.ret (.inl (dv_ret, [])) := by
  dsimp only [finalSymRelOf, lasFinal, las_rel_final, synthStateRelGenITree]
  step_synth_noop (fun _ => τ)
  step_synth_trans (fun _ => τ)
  step_synth_eq_rec (fun _ => τ)
  dsimp only [synthStateRelGenITree, synthToAbsGenITree]
  conv =>
    lhs
    arg 1
    rw [holeOrFallbackReaderITree_subst_inVar_hole_sym _ _ (σ := 5) (τ_s := .tvar 0) rfl, h5]
  dsimp only [Pure.pure]
  apply Eq.trans (ITree.bind_ret _ _)
  step_synth_noop (fun _ => τ)
  have h3' : (ρ.setVar (.anon 8) dv5).getVar (.sym 3) = some dv3 :=
    semEnv_getVar_setVar_ne (by decide) h3
  conv =>
    lhs
    arg 1
    rw [holeOrFallbackReaderITree_subst_inVar_hole_sym _ _ (σ := 3) (τ_s := .unit) rfl, h3']
  dsimp only [Pure.pure]
  apply Eq.trans (ITree.bind_ret _ _)
  step_synth_noop (fun _ => τ)
  step_synth_eq_rec (fun _ => τ)
  dsimp only [synthStateRelGenITree]
  have h4' : ((ρ.setVar (.anon 8) dv5).setVar (.anon 8) dv3).getVar (.sym 4) = some dv_ret :=
    semEnv_getVar_setVar_ne (by decide) (semEnv_getVar_setVar_ne (by decide) h4)
  conv =>
    lhs
    arg 1
    rw [holeOrFallbackReaderITree_subst_inVar_borrowMut_sym _ _ (ℓ := 3) (σ := 4) (τ_s := .tvar 0)
      rfl, h4']
  apply Eq.trans (ITree.bind_ret _ _)
  refine retLookupCont_eq ?_
  refine semEnv_getVar_setVar_ne (by decide) ?_
  refine semEnv_getVar_setVar_ne (by decide) ?_
  exact semEnv_getVar_setVar_ne (by decide) hret

private theorem bindDefaultCallBacks_loanMut_singleton {E : Effect} {tps : List TyParamDecl}
    {θ : TySubst} {keptIds : List LLBCSharp.AbsId} {A : GRegionAbs} (ρ : LLBCSharp.SemEnv E)
    (himp : A.isImplicit = false) (haid : A.absId = 0) (hp : A.projs = [])
    (hv : (A.vals.all fun | .loanMut _ _ => true | _ => false) = true) :
    LLBCSharp.bindDefaultCallBacks
      (List.filterMap (substGRegionAbs? tps θ keptIds) [A]) ρ =
      ρ.setBack 0 (fun _ => ITree.ret []) := by
  dsimp only [List.filterMap]
  rw [substGRegionAbs?_of_not_implicit himp]
  dsimp only [LLBCSharp.bindDefaultCallBacks]
  rw [haid]
  have hbm :
      ({ absId := 0, regions := A.regions.flatMap (mapRegion tps θ),
         vals := A.vals.map (substGVal θ), projs := A.projs.filterMap (substGAbsProj? tps θ),
         waitsOn := A.waitsOn.filter (fun w => decide (w ∈ keptIds)),
         edgeOutTys := (A.edgeOutIds.filter (fun cid => decide (cid ∈ keptIds))).map (·, []),
         noPureShr := A.noPureShr } : LLBCSharp.RegionAbs).borrowMutDataTys = [] := by
    simp only [LLBCSharp.RegionAbs.borrowMutDataTys, LLBCSharp.RegionAbs.outSlotData,
      LLBCSharp.RegionAbs.projBorrowsData, LLBCSharp.RegionAbs.borrowsMutData,
      hp, List.filterMap_nil, List.append_nil, List.map_eq_nil_iff]
    rw [List.eq_nil_iff_forall_not_mem]
    intro p' hp'
    simp only [List.mem_flatMap, List.mem_map] at hp'
    rcases hp' with ⟨_, ⟨g, hg, rfl⟩, hw⟩
    have hlg := List.all_eq_true.mp hv g hg
    cases g <;> simp_all [substGVal, substGValWith, LLBCSharp.Val.activeBorrowsMutData]
  rw [hbm]; rfl

private theorem bindCallBacksFor_two_flat {E : Effect} {tps : List TyParamDecl}
    {θ : TySubst} {keptIds : List LLBCSharp.AbsId} {fd : LLBCSharp.FunDecl} {A₂ A₃ : GRegionAbs}
    (b₂ b₃ : LLBCSharp.BackClosure E) (ρ : LLBCSharp.SemEnv E)
    (hflat : fd.nestedInnerRegions = [])
    (himp₂ : A₂.isImplicit = false) (himp₃ : A₃.isImplicit = false)
    (haid₂ : A₂.absId = 2) (haid₃ : A₃.absId = 3)
    (hr₂ : A₂.regions = [0] ∨ A₂.regions = [1])
    (hr₃ : A₃.regions = [0] ∨ A₃.regions = [1])
    (hno₂ : A₂.regions.all (fun r => (tps.find? (fun tp => tp.implicitRegion == some r)).isNone) = true)
    (hno₃ : A₃.regions.all (fun r => (tps.find? (fun tp => tp.implicitRegion == some r)).isNone) = true) :
    LLBCSharp.bindCallBacksFor fd
      (List.filterMap (substGRegionAbs? tps θ keptIds) [A₂, A₃])
      [b₂, b₃] ρ =
      some ((ρ.setBack 2 b₂).setBack 3 b₃) := by
  dsimp only [LLBCSharp.bindCallBacksFor, List.filterMap]
  rw [substGRegionAbs?_of_not_implicit himp₂, substGRegionAbs?_of_not_implicit himp₃]
  dsimp only [LLBCSharp.bindStaticCallBacks, List.filter]
  rw [regionAbs_isStatic_false_of_gabs hr₂ hno₂, regionAbs_isStatic_false_of_gabs hr₃ hno₃]
  simp [hflat, LLBCSharp.bindCallBacks, haid₂, haid₃]

private theorem finalContITree_las_eq (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false)
    (absIds : List LLBCSharp.AbsId) :
    LLBCSharp.finalContITree (E := SpecE)
      (substGFunDecl (fun _ => τ) leakAndSwapGenDecl).toSymbolicFunDecl absIds =
      retLookupCont := by
  funext ρ
  have hns_τ : (toSymbolicTy τ).hasNonStaticMutBorrows = false :=
    LLBCSharp.Ty.hasNonStaticMutBorrows_eq_false_of_nonStaticRegions_nil
      (by simp [LLBCSharp.Ty.nonStaticRegions, allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ ht_hb])
  have hlas_nomut :
      (substGFunDecl (fun _ => τ) leakAndSwapGenDecl).toSymbolicFunDecl.hasNonStaticMutSignature = false := by
    simp [leakAndSwapGenDecl, substGFunDecl, SafeFunDecl.toSymbolicFunDecl, toSymbolicFunDecl,
      toSymbolicVarTy, substGTy, toSymbolicTy, LLBCSharp.FunDecl.hasNonStaticMutSignature,
      LLBCSharp.Ty.hasNonStaticMutBorrows, hns_τ]
  have hnot_unit :
      ((substGFunDecl (fun _ => τ) leakAndSwapGenDecl).toSymbolicFunDecl.retTy == .unit) = false := rfl
  have hretVar :
      (substGFunDecl (fun _ => τ) leakAndSwapGenDecl).toSymbolicFunDecl.retVar = "ret" := rfl
  dsimp only [LLBCSharp.finalContITree, retLookupCont]
  rw [hlas_nomut, hnot_unit, hretVar]
  cases ρ.getVar (.prog "ret") <;> simp [ITree.bind_ret]

private theorem las_exitConts_spec (τ : LLBC.Ty) (ht_hb : τ.hasBorrows = false) :
    ∃ k_exit : LLBCSharp.ContITree SpecE (LLBCSharp.FnOutcome SpecE),
      synthExitContsFlat (E := SpecE) leakAndSwapFinalHint (fun _ => τ)
        leakAndSwapGenDeriv.hinitOf leakAndSwapGenDeriv.hexitOf = [k_exit] ∧
      ∀ (ρ : LLBCSharp.SemEnv SpecE) (dv5 dv3 dv_ret : LLBC.DataVal),
        ρ.getVar (.sym 5) = some dv5 →
        ρ.getVar (.sym 3) = some dv3 →
        ρ.getVar (.sym 4) = some dv_ret →
        ρ.getVar (.prog "ret") = some dv_ret →
        k_exit ρ = ITree.ret (.inl (dv_ret, [])) := by
  refine ⟨_, ?_, fun ρ dv5 dv3 dv_ret h5 h3 h4 hret =>
    synthStateRelGenITree_lasFinal_retLookup τ h5 h3 h4 hret⟩
  apply Eq.trans (synthExitContsFlat_singleton _ _ _ _ leakAndSwapFinalHint_exit)
  rw [finalContITree_las_eq τ ht_hb]

end ExitValidSynth

private theorem lasSynthFnSem_eq (τ : LLBC.Ty)
    (hnb : (toSymbolicTy τ).hasBorrows = false)
    (ht_hb : τ.hasBorrows = false)
    (ht_cor : ∀ r, (toSymbolicTy τ).collectNestedOuterRegions r = [])
    (prog : LLBCSharp.Prog) (fnEnv : FnEnv SpecE)
    (hbox : prog.findFun? "box_leak_val" = some (boxLeakStaticSigOf τ "box_leak_val").toSymbolicStub)
    (hswap : prog.findFun? "mem_swap" = some (memSwapSigOf τ "mem_swap").toSymbolicStub)
    (hfn_box : fnEnv "box_leak_val" = some boxLeakStaticSem)
    (hfn_swap : fnEnv "mem_swap" = some memSwapSem)
    (dv_x dv_y : LLBC.DataVal) :
    lasSynthFnSem prog fnEnv τ [dv_x, dv_y] =
      ITree.later (ITree.later (ITree.ret (.inl (dv_y, [])))) := by
  have hswap_flat : (memSwapSigOf τ "mem_swap").toSymbolicStub.nestedInnerRegions = [] :=
    (callExpectedChildTys_memSwap τ hnb ht_cor).1
  have hns_τ : (toSymbolicTy τ).hasNonStaticMutBorrows = false :=
    LLBCSharp.Ty.hasNonStaticMutBorrows_eq_false_of_nonStaticRegions_nil
      (by simp [LLBCSharp.Ty.nonStaticRegions, allRegions_toSymbolicTy_eq_nil_of_hasBorrows_false τ ht_hb])
  have hbox_nomut : (boxLeakStaticSigOf τ "box_leak_val").toSymbolicStub.hasNonStaticMutSignature = false := by
    simp [LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
      toSymbolicTy, hns_τ]
  have hswap_mut : (memSwapSigOf τ "mem_swap").toSymbolicStub.hasNonStaticMutSignature = true := by
    simp [LLBC.FunSig.toSymbolicStub,
      LLBCSharp.FunDecl.hasNonStaticMutSignature, LLBCSharp.Ty.hasNonStaticMutBorrows,
      toSymbolicTy]
  obtain ⟨k_exit, hk_exit, hk_ret⟩ := las_exitConts_spec τ ht_hb
  dsimp only [lasSynthFnSem, synthGenFnSemFlat]
  erw [hk_exit]
  dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf,
    GenDeriv.P_extOf, GenDeriv.M_extOf, GenDeriv.paramValsOf, GenDeriv.Ω₀Of,
    GenDeriv.hinitOf, GenDeriv.hevalOf, GenDeriv.hexitOf, leakAndSwapGenDeriv]
  conv => lhs; arg 5; arg 6; whnf
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree]
  conv => lhs; arg 5; arg 6; whnf
  dsimp only [synthSymEvalStmtGenITree, synthSymEvalContGenITree]
  conv => lhs; arg 1; dsimp only [leakAndSwapGenDecl]
  dsimp only [LLBCSharp.initSymWrapITree, SubstInitFinal.flatAbsIds, SubstInitFinal.keptImpMainIds,
    SubstInitFinal.initMainImpIdsOf, substGFunDecl, substGFunSig, SafeFunDecl.toSymbolicFunDecl,
    toSymbolicFunDecl, toSymbolicVarTy, GFunDecl.implicitRegions, TyParamDecl.implicitRegion,
    List.flatMap, List.map, List.zip, List.zipWith,
    List.foldr, List.foldl, List.append, List.headD, List.take, List.length_cons, List.length_nil]
  simp only [List.append_nil]
  rw [show (substGState leakAndSwapGenDecl.tyParams (fun _ => τ) las_Ω₀).abs = [] from rfl]
  dsimp only [List.map, List.foldl, LLBCSharp.Val.expandShrLoans, LLBCSharp.Val.expandShrLoansStep,
    LLBCSharp.bindValSymsValITree, substGVal, substGValWith, substGTySym]
  conv => lhs; pattern (prog.findFun? "box_leak_val"); rw [hbox]
  dsimp only [LLBCSharp.applyCallSymbolicITree, LLBCSharp.Val.isBot,
    LLBCSharp.EvalArgsListITree, LLBCSharp.translateOperandITree, LLBCSharp.translatePlaceITree,
    substGOperandSym, substGOperand, toSymbolicOperand, substGPlaceSym, substGPlace,
    toSymbolicPlace]
  simp only [↓reduceIte, LLBCSharp.SemEnv.getVar_setVar,
    VarKey.prog.injEq, String.reduceEq, reduceCtorEq, ITree.bind_ret, hfn_box, boxLeakStaticSem,
    ITree.bind_later]
  congr 1
  dsimp only [LLBCSharp.runCallOkBranch]
  simp only [hbox_nomut, Bool.false_eq_true, ↓reduceIte]
  rw [bindDefaultCallBacks_loanMut_singleton _ rfl rfl rfl rfl]
  dsimp only [LLBCSharp.bindValSymsValITree, LLBCSharp.Val.expandShrLoans,
    LLBCSharp.Val.expandShrLoansStep,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.Place.rootVar, substGPlaceSym, substGPlace,
    toSymbolicPlace]
  simp only [ITree.bind_ret]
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
  dsimp only [LLBCSharp.runCallOkBranch]
  simp only [hswap_mut, ↓reduceIte]
  rw [bindCallBacksFor_two_flat _ _ _ hswap_flat
    rfl rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl]
  dsimp only [LLBCSharp.bindValSymsValITree, LLBCSharp.Val.expandShrLoans,
    LLBCSharp.Val.expandShrLoansStep,
    LLBCSharp.translatePlaceUpdateITree, LLBCSharp.Place.rootVar, substGPlaceSym, substGPlace,
    toSymbolicPlace]
  simp only [ITree.bind_ret]
  have hreorg_opt : leakAndSwapReorgHint _ _ = some las_reorg := by
    simp only [leakAndSwapReorgHint, dite_true]
  have h_fin1 : List.finRange (0 + 1) = [⟨0, Nat.zero_lt_one⟩] := rfl
  rw [h_fin1, List.map_cons, List.map_nil, List.headD_cons, pickReorgBranch_singleton_eq hreorg_opt]
  rw [lowerReorgGenCont_las_reorg_eq τ (fun _ => pure [dv_y]) (fun _ => pure [dv_x]) _ _
    (by simp only [LLBCSharp.SemEnv.getBack_setVar]
        rw [semEnv_getBack_setBack_of_ne _ (by decide)]
        exact semEnv_getBack_setBack_of_eq _ rfl _)
    (by simp only [LLBCSharp.SemEnv.getBack_setVar]
        exact semEnv_getBack_setBack_of_eq _ rfl _)]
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
  refine hk_ret _ dv_x (.lit .unit) dv_y ?_ ?_ ?_ ?_
  · iterate 5 refine semEnv_getVar_setVar_ne (by decide) ?_
    exact semEnv_getVar_setVar_hit rfl
  · iterate 9 refine semEnv_getVar_setVar_ne (by decide) ?_
    exact semEnv_getVar_setVar_hit rfl
  · refine semEnv_getVar_setVar_ne (by decide) (semEnv_getVar_setVar_hit rfl)
  · exact semEnv_getVar_setVar_hit rfl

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

/-- Closed, unconditional end-to-end `PL.Iris` adequacy theorem for regionless `leak_and_swap<Int>`. -/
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
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfn
    rcases hfn with rfl | rfl <;> rfl
  · intro _ MSpec vx vy
    istart
    rw [f_sem_las_int, lasSynthFnSem_eq .int rfl rfl (fun _ => rfl)
      mainLeakAndSwapIntProg boxLeakIntExtFnEnv rfl rfl rfl rfl]
    wp_step_later; wp_step_later; wp_val

/-- Closed, unconditional end-to-end `PL.Iris` adequacy theorem for regionless `leak_and_swap<Cell<Int>>`. -/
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
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfn
    rcases hfn with rfl | rfl <;> rfl
  · intro _ MSpec cid₁ cid₂
    istart
    rw [f_sem_las_cell, lasSynthFnSem_eq (.adt (CellLib.cellSpec .int)) rfl rfl (fun _ => rfl)
      mainLeakAndSwapCellProg boxLeakCellExtFnEnv rfl rfl rfl rfl]
    wp_step_later; wp_step_later; wp_val

end LeanDev.LLBC.GenericSafe
