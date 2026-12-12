import LeanDev.LLBCSharp.IrisWP.StmtSoundNested
import LeanDev.LLBCSharp.IrisWP.ReorgSoundNestedLift
import LeanDev.LLBCSharp.IrisWP.FnSoundBase

/-!
# `'static` Lifetime Callee Entry & Exit Helpers (`FnSoundStatic`)

Companion module for Stage 1a (`InitSym.mk` / `FinalSym.mk`), Stage 1b
(`InitSym.mkNested` / `FinalSym.mkNested`), and Stage 2b DAG
(`InitSymDag.mk` / `FinalSymDag.mk`) function-body soundness with first-class
`'static` lifetimes:
1. Region-membership, nodup, and `hasNonStaticMutSignature` / `staticShapeOk`
   slot-emptiness lemmas over `staticRegion :: fd.regions`.
2. `mkStaticOutAbs`, `filter (!·.isStatic)`, and non-static `RegionAbs.isStatic`
   helpers.
3. Entry shared-context (`initShrCtxStatic`), `shrExtFullFold`, `initLoanExt`,
   `initShrExt`, `foldAbsFrac`, and `initSymEnv` backward-closure lookup helpers.
4. `OwnAbsEntryNested` / `OwnAbsListNested` entry & exit wrappers for
   `mkStaticOutAbs`, `HandoffEdgesWF`, `NestedResCtx.consumers`, and
   `adaptFinalBacks{Nested,Dag}` invariance under appending `mkStaticOutAbs`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Region Membership, `staticShapeOk`, & `hasNonStaticMutSignature` Helpers -/

theorem mem_static_cons_regions_of_allRegions {regions : List RegionVar} {τ : Ty}
    (hns : ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions) {r : RegionVar} (hr : r ∈ τ.allRegions) :
    r ∈ staticRegion :: regions := by
  by_cases h : r = staticRegion
  · exact h ▸ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hns r (List.mem_filter.mpr ⟨hr, bne_iff_ne.mpr h⟩))

theorem mem_regions_of_allRegions_ne_static {regions : List RegionVar} {τ : Ty}
    (hns : ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions) {r : RegionVar}
    (hr : r ∈ τ.allRegions) (hne : r ≠ staticRegion) :
    r ∈ regions :=
  hns r (List.mem_filter.mpr ⟨hr, bne_iff_ne.mpr hne⟩)

theorem nodup_static_cons_regions {regions : List RegionVar}
    (hnd : regions.Nodup) (hno : regions.contains staticRegion = Bool.false) :
    (staticRegion :: regions).Nodup :=
  List.nodup_cons.mpr
    ⟨(fun hm => by rw [List.contains_iff_mem.mpr hm] at hno; cases hno), hnd⟩

theorem regionsStaticWF_params_allRegions {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    ∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ staticRegion :: fd.regions :=
  fun p hp _ hρ =>
    mem_static_cons_regions_of_allRegions
      (FunDecl.regionsStaticWF_params_nonStaticRegions hwf p hp) hρ

theorem regionsStaticWF_ret_allRegions {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ staticRegion :: fd.regions :=
  fun _ hρ =>
    mem_static_cons_regions_of_allRegions
      (FunDecl.regionsStaticWF_ret_nonStaticRegions hwf) hρ

theorem regionsStaticWF_params_staticShapeOk_all {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true := by
  rw [List.all_eq_true]
  intro τ hτ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
  exact FunDecl.regionsStaticWF_params_staticShapeOk hwf p hp

theorem ne_staticRegion_of_mem_regions {regions : List RegionVar}
    (hno : regions.contains staticRegion = Bool.false) {r : RegionVar} (hr : r ∈ regions) :
    r ≠ staticRegion := by
  intro heq
  subst heq
  rw [List.contains_iff_mem.mpr hr] at hno
  cases hno

theorem llbcLoansAt_eq_nil_of_hasNonStaticMutBorrows_false {r : RegionVar}
    (hne : r ≠ staticRegion) :
    ∀ {τ : Ty} (v : LLBC.Val), τ.hasNonStaticMutBorrows = Bool.false → llbcLoansAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hno
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hno
    cases v with
    | pair v₀ v₁ => simp [llbcLoansAt, ih₀ v₀ hno.1, ih₁ v₁ hno.2]
    | _ => rfl
  | refMut ρ' τ _ =>
    intro v hno
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hno
    have hrf : (ρ' == r) = Bool.false := beq_false_of_ne (hno.1 ▸ hne.symm)
    cases v with
    | borrowMut _ _ => simp [llbcLoansAt, hrf]
    | _ => rfl
  | _ => intro _ _; rfl

theorem llbcBorrowsOutAt_eq_nil_of_hasNonStaticMutBorrows_false {r : RegionVar}
    (hne : r ≠ staticRegion) :
    ∀ {τ : Ty} (v : LLBC.Val), τ.hasNonStaticMutBorrows = Bool.false → llbcBorrowsOutAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hno
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hno
    cases v with
    | pair v₀ v₁ => simp [llbcBorrowsOutAt, ih₀ v₀ hno.1, ih₁ v₁ hno.2]
    | _ => rfl
  | refMut ρ' τ _ =>
    intro v hno
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hno
    have hrf : (ρ' == r) = Bool.false := beq_false_of_ne (hno.1 ▸ hne.symm)
    cases v with
    | borrowMut _ _ => simp [llbcBorrowsOutAt, hrf]
    | _ => rfl
  | _ => intro _ _; rfl

theorem llbcBorrowsOutAtNested_eq_nil_of_hasNonStaticMutBorrows_false {r : RegionVar}
    (hne : r ≠ staticRegion) :
    ∀ {τ : Ty} (v : LLBC.Val), τ.hasNonStaticMutBorrows = Bool.false →
      llbcBorrowsOutAtNested r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hno
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hno
    cases v with
    | pair v₀ v₁ => simp [llbcBorrowsOutAtNested, ih₀ v₀ hno.1, ih₁ v₁ hno.2]
    | _ => rfl
  | refMut ρ' τ _ =>
    intro v hno
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hno
    have hrf : (ρ' == r) = Bool.false := beq_false_of_ne (hno.1 ▸ hne.symm)
    cases v with
    | borrowMut _ _ => simp [llbcBorrowsOutAtNested, hrf]
    | _ => rfl
  | _ => intro _ _; rfl

theorem llbcBorrowsOutListAtNested_eq_nil_of_hasNonStaticMutBorrows_false {r : RegionVar}
    (hne : r ≠ staticRegion) :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val},
      (∀ p ∈ ps, p.2.hasNonStaticMutBorrows = Bool.false) →
      llbcBorrowsOutListAtNested r ps vs = []
  | [], _, _ | _ :: _, [], _ => rfl
  | (_, τ) :: ps, v :: vs, hno => by
    simp [llbcBorrowsOutListAtNested,
      llbcBorrowsOutAtNested_eq_nil_of_hasNonStaticMutBorrows_false hne v (hno _ (.head _)),
      llbcBorrowsOutListAtNested_eq_nil_of_hasNonStaticMutBorrows_false hne
        (fun p hp => hno p (.tail _ hp))]

theorem llbcMutProjSlotsAt_eq_nil_of_hasNonStaticMutBorrows_false {r : RegionVar} :
    ∀ {τ : Ty} (v : LLBC.Val),
      τ.staticShapeOk = Bool.true →
      τ.hasNonStaticMutBorrows = Bool.false →
      llbcMutProjSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v hs hno
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hno
    cases v with
    | pair v₀ v₁ => simp [llbcMutProjSlotsAt, ih₀ v₀ hs.1 hno.1, ih₁ v₁ hs.2 hno.2]
    | _ => rfl
  | sum τ₀ τ₁ _ _ =>
    intro v hs hno
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    have hnc : (!(.sum τ₀ τ₁ : Ty).containsRegion staticRegion) = Bool.true := by
      simp [Ty.containsRegion, hs.1.1.1, hs.1.1.2]
    have hm : (.sum τ₀ τ₁ : Ty).hasMutBorrows = Bool.false := by
      rwa [← Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic hnc]
    exact llbcMutProjSlotsAt_eq_nil_of_hasMutBorrows_false (r := r) hm
  | adt s =>
    intro v hs hno
    have hnc : (!(.adt s : Ty).containsRegion staticRegion) = Bool.true := hs
    have hm : (.adt s : Ty).hasMutBorrows = Bool.false := by
      rwa [← Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic hnc]
    exact llbcMutProjSlotsAt_eq_nil_of_hasMutBorrows_false (r := r) hm
  | _ => intro _ _ _; rfl

theorem collectNestedOuterRegions_eq_nil_of_hasNonStaticMutBorrows_false (ρ : RegionVar) :
    ∀ {τ : Ty},
      τ.staticShapeOk = Bool.true →
      τ.hasNonStaticMutBorrows = Bool.false →
      τ.collectNestedOuterRegions ρ = [] := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _ _; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro hs hno
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hno
    simp [Ty.collectNestedOuterRegions, ih₀ hs.1 hno.1, ih₁ hs.2 hno.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro hs hno
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hno
    simp [Ty.collectNestedOuterRegions, ih₀ hs.1.2 hno.1, ih₁ hs.2 hno.2]
  | ref ρ' τ ih =>
    intro hs hno
    dsimp only [Ty.staticShapeOk] at hs
    by_cases hst : (ρ' == staticRegion) = Bool.true
    · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
      exact ih (Ty.staticShapeOk_of_hasBorrows_false (τ := τ) hs.1) hno
    · simp only [Bool.not_eq_true] at hst
      simp only [hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hs
      exact ih hs.2 hno
  | unsafeCell τ ih =>
    intro hs hno
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    exact ih hs.2 hno
  | refMut ρ' τ ih =>
    intro hs hno
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hno
    dsimp only [Ty.staticShapeOk] at hs
    have hst : (ρ' == staticRegion) = Bool.true := beq_iff_eq.mpr hno.1
    simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
    have hrec := ih (Ty.staticShapeOk_of_hasBorrows_false (τ := τ) hs.1) hno.2
    simp [Ty.collectNestedOuterRegions, hs.1, hrec]

theorem collectNestedOuterRegionsDag_eq_nil_of_hasNonStaticMutBorrows_false (ρ : RegionVar) :
    ∀ {τ : Ty},
      τ.staticShapeOk = Bool.true →
      τ.hasNonStaticMutBorrows = Bool.false →
      τ.collectNestedOuterRegionsDag ρ = [] := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _ _; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro hs hno
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hno
    simp [Ty.collectNestedOuterRegionsDag, ih₀ hs.1 hno.1, ih₁ hs.2 hno.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro hs hno
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hno
    simp [Ty.collectNestedOuterRegionsDag, ih₀ hs.1.2 hno.1, ih₁ hs.2 hno.2]
  | ref ρ' τ ih =>
    intro hs hno
    dsimp only [Ty.staticShapeOk] at hs
    by_cases hst : (ρ' == staticRegion) = Bool.true
    · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
      exact ih (Ty.staticShapeOk_of_hasBorrows_false (τ := τ) hs.1) hno
    · simp only [Bool.not_eq_true] at hst
      simp only [hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hs
      exact ih hs.2 hno
  | unsafeCell τ ih =>
    intro hs hno
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    exact ih hs.2 hno
  | refMut ρ' τ ih =>
    intro hs hno
    simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hno
    dsimp only [Ty.staticShapeOk] at hs
    have hst : (ρ' == staticRegion) = Bool.true := beq_iff_eq.mpr hno.1
    simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
    have hrec := ih (Ty.staticShapeOk_of_hasBorrows_false (τ := τ) hs.1) hno.2
    simp [Ty.collectNestedOuterRegionsDag, hs.1, hrec]

theorem hasNonStaticMutSignature_true_of_nestedInner_ne_nil (fd : FunDecl)
    (hne : fd.nestedInnerRegions ≠ [])
    (hp_shape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    (hr_shape : fd.retTy.staticShapeOk = Bool.true) :
    fd.hasNonStaticMutSignature = Bool.true := by
  by_cases hm : fd.hasNonStaticMutSignature = Bool.true
  · exact hm
  · exfalso
    have hmf : fd.hasNonStaticMutSignature = Bool.false := Bool.eq_false_iff.mpr hm
    obtain ⟨_, hp_no, hr_no⟩ := (FunDecl.hasNonStaticMutSignature_eq_false_iff fd).mp hmf
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil fd.nestedInnerRegions hne
    have hni := (List.mem_filter.mp hr).2
    simp only [isNestedInnerRegion, outerRegionsOfInner] at hni
    have hp_no' : ∀ p ∈ fd.params, p.2.collectNestedOuterRegions r = [] := fun p hp => by
      have hp_f : p.2.hasNonStaticMutBorrows = Bool.false :=
        Bool.eq_false_iff.mpr (by simpa using List.any_eq_false.mp hp_no p hp)
      exact collectNestedOuterRegions_eq_nil_of_hasNonStaticMutBorrows_false r
        (List.all_eq_true.mp hp_shape p.2 (List.mem_map_of_mem hp)) hp_f
    have hr_no' : fd.retTy.collectNestedOuterRegions r = [] :=
      collectNestedOuterRegions_eq_nil_of_hasNonStaticMutBorrows_false r hr_shape hr_no
    have hemp : (fd.params.flatMap (fun x => x.2.collectNestedOuterRegions r) ++
        fd.retTy.collectNestedOuterRegions r) = [] := by
      rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
      exact ⟨fun p hp => hp_no' p hp, hr_no'⟩
    rw [hemp] at hni; cases hni

theorem nestedInnerRegionsDag_eq_nil_of_hasNonStaticMutSignature_false (fd : FunDecl)
    (hm : fd.hasNonStaticMutSignature = Bool.false)
    (hp_shape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true)
    (hr_shape : fd.retTy.staticShapeOk = Bool.true) :
    fd.nestedInnerRegionsDag = [] := by
  obtain ⟨_, hp_no, hr_no⟩ := (FunDecl.hasNonStaticMutSignature_eq_false_iff fd).mp hm
  rw [List.any_eq_false] at hp_no
  dsimp only [FunDecl.nestedInnerRegionsDag, nestedInnerRegionsDagOf]
  rw [List.filter_eq_nil_iff]
  intro ρ _
  have houter : outerRegionsOfInnerDag ((fd.params.map Prod.snd).map fun τ => ("", τ)) fd.retTy ρ = [] := by
    dsimp only [outerRegionsOfInnerDag]
    have h1 : ((fd.params.map Prod.snd).map fun τ => ("", τ)).flatMap
        (fun x => x.2.collectNestedOuterRegionsDag ρ) = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro q hq
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
      have hno : p.2.hasNonStaticMutBorrows = Bool.false := Bool.eq_false_iff.mpr (hp_no p hp)
      exact collectNestedOuterRegionsDag_eq_nil_of_hasNonStaticMutBorrows_false ρ
        (List.all_eq_true.mp hp_shape p.2 (List.mem_map_of_mem hp)) hno
    rw [h1, collectNestedOuterRegionsDag_eq_nil_of_hasNonStaticMutBorrows_false ρ hr_shape hr_no]; rfl
  rw [show ((fd.params.map Prod.snd).map fun τ => ("", τ)) =
      fd.params.map ((fun τ => ("", τ)) ∘ Prod.snd) by rw [List.map_map]] at houter
  simp [isNestedInnerRegionDag, houter]

theorem nestedMutInnerDataTysAt_staticRegion_eq_nil :
    ∀ {τ : Ty}, τ.staticShapeOk = Bool.true → τ.nestedMutInnerDataTysAt staticRegion = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _
  | .adt _, _ | .sum _ _, _ | .ref _ _, _ => rfl
  | .pair τ₀ τ₁, hs => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    simp [Ty.nestedMutInnerDataTysAt,
      nestedMutInnerDataTysAt_staticRegion_eq_nil hs.1,
      nestedMutInnerDataTysAt_staticRegion_eq_nil hs.2]
  | .refMut ρ' τ_in, hs => by
    dsimp only [Ty.staticShapeOk] at hs
    by_cases hst : (ρ' == staticRegion) = Bool.true
    · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp [Ty.nestedMutInnerDataTysAt, hs.1]
    · simp only [Bool.not_eq_true] at hst
      simp only [hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp [Ty.nestedMutInnerDataTysAt, hs.1]

theorem nestedMutInnerDataTysAtDag_staticRegion_eq_nil :
    ∀ {τ : Ty}, τ.staticShapeOk = Bool.true → τ.nestedMutInnerDataTysAtDag staticRegion = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _
  | .adt _, _ | .sum _ _, _ | .ref _ _, _ => rfl
  | .pair τ₀ τ₁, hs => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
    simp [Ty.nestedMutInnerDataTysAtDag,
      nestedMutInnerDataTysAtDag_staticRegion_eq_nil hs.1,
      nestedMutInnerDataTysAtDag_staticRegion_eq_nil hs.2]
  | .refMut ρ' τ_in, hs => by
    dsimp only [Ty.staticShapeOk] at hs
    by_cases hst : (ρ' == staticRegion) = Bool.true
    · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp [Ty.nestedMutInnerDataTysAtDag, hs.1]
    · simp only [Bool.not_eq_true] at hst
      simp only [hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp [Ty.nestedMutInnerDataTysAtDag, hs.1]

theorem refMut_inner_region_ne_static_of_staticShapeOk {τ : Ty} {r ρ_in : RegionVar}
    {v : LLBC.Val} {ℓ : LLBC.Loan} {τ_in : Ty}
    (hs : τ.staticShapeOk = Bool.true)
    (hmem : (ℓ, τ_in) ∈ llbcLoansAt r τ v)
    (hcr : τ_in.containsRegion ρ_in = Bool.true) :
    ρ_in ≠ staticRegion := by
  induction τ generalizing v with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.staticShapeOk, Bool.and_eq_true] at hs
      simp only [llbcLoansAt, List.mem_append] at hmem
      exact hmem.elim (ih₀ hs.1) (ih₁ hs.2)
    | _ => simp [llbcLoansAt] at hmem
  | refMut ρ' τ' =>
    cases v with
    | borrowMut _ _ =>
      simp only [llbcLoansAt] at hmem
      split at hmem
      · simp only [List.mem_singleton] at hmem
        obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
        dsimp only [Ty.staticShapeOk] at hs
        by_cases hst : (ρ' == staticRegion) = Bool.true
        · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
          rw [Ty.containsRegion_false_of_hasBorrows_false ρ_in hs.1] at hcr
          cases hcr
        · simp only [Bool.not_eq_true] at hst
          simp only [hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
          intro heq; subst heq; rw [hs.1] at hcr; cases hcr
      · cases hmem
    | _ => simp [llbcLoansAt] at hmem
  | _ => cases v <;> simp [llbcLoansAt] at hmem

/-! ## Section 2: `mkStaticOutAbs` & `RegionAbs.isStatic` Structural Helpers -/

theorem isStatic_false_of_regions_singleton_ne {A : RegionAbs} {r : RegionVar}
    (hreg : A.regions = [r]) (hne : r ≠ staticRegion) :
    A.isStatic = Bool.false := by
  unfold RegionAbs.isStatic
  rw [hreg]
  cases heq : ([r] == [staticRegion]) with
  | false => rfl
  | true =>
    have hcons : [r] = [staticRegion] := eq_of_beq heq
    exact False.elim (hne (List.cons.inj hcons).1)

theorem isStatic_false_of_mem_buildNestedAbsList
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy} {noPureShr : Bool}
    (hnoStatic : regions.contains staticRegion = Bool.false) {A : RegionAbs}
    (hA : A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr) :
    A.isStatic = Bool.false := by
  simp only [buildNestedAbsList, List.mem_flatMap] at hA
  obtain ⟨ρ, hρ, hmem⟩ := hA
  have hne : ρ ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStatic hρ
  split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl | rfl <;> exact isStatic_false_of_regions_singleton_ne rfl hne
  · subst hmem; exact isStatic_false_of_regions_singleton_ne rfl hne

theorem isStatic_false_of_mem_buildDagAbsList
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy} {noPureShr : Bool}
    (hnoStatic : regions.contains staticRegion = Bool.false) {A : RegionAbs}
    (hA : A ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr) :
    A.isStatic = Bool.false := by
  dsimp only [buildDagAbsList] at hA
  obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
  have hne : ρ ≠ staticRegion := ne_staticRegion_of_mem_regions hnoStatic hρ
  split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl | rfl <;> exact isStatic_false_of_regions_singleton_ne rfl hne
  · subst hmem; exact isStatic_false_of_regions_singleton_ne rfl hne

theorem filter_not_isStatic_buildNestedAbsList
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy} {noPureShr : Bool}
    (hnoStatic : regions.contains staticRegion = Bool.false) :
    (buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr).filter (!·.isStatic) =
    buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr :=
  List.filter_eq_self.mpr fun _ hA => by
    rw [isStatic_false_of_mem_buildNestedAbsList hnoStatic hA]; rfl

theorem filter_not_isStatic_buildDagAbsList
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy} {noPureShr : Bool}
    (hnoStatic : regions.contains staticRegion = Bool.false) :
    (buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr).filter
        (!·.isStatic) =
    buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr :=
  List.filter_eq_self.mpr fun _ hA => by
    rw [isStatic_false_of_mem_buildDagAbsList hnoStatic hA]; rfl

theorem filter_not_isStatic_append_mkStaticOutAbs {As : List RegionAbs}
    (staticId : AbsId) (vals : List Val)
    (hns : As.filter (!·.isStatic) = As) :
    (As ++ mkStaticOutAbs staticId vals).filter (!·.isStatic) = As := by
  rw [List.filter_append, hns, mkStaticOutAbs_filter_not_isStatic, List.append_nil]

theorem absSumCnt_mkStaticOutAbs_static (cnt : Val → Nat) (staticId : AbsId) (ws : List Val) :
    absSumCnt cnt (mkStaticOutAbs staticId ws) = listSumCnt cnt ws := by
  dsimp only [mkStaticOutAbs]
  cases h : ws.isEmpty
  · simp [absSumCnt, listSumCnt]
  · have hnil : ws = [] := List.isEmpty_iff.mp h
    subst hnil
    rfl

theorem nodup_absId_append_mkStaticOutAbs {As : List RegionAbs} {staticId : AbsId} {vals : List Val}
    (hnd : (As.map RegionAbs.absId).Nodup)
    (hdisj : ∀ A ∈ As, A.absId ≠ staticId) :
    ((As ++ mkStaticOutAbs staticId vals).map RegionAbs.absId).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hnd, mkStaticOutAbs_absId_nodup staticId vals, fun a ha b hb heq => ?_⟩
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp ha
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hb
  rw [(mem_mkStaticOutAbs_absId hB).1] at heq
  exact hdisj A hA heq

theorem containsTopBorrowShrRes_false_of_staticWF {A : RegionAbs}
    (hwf : A.staticWF = Bool.true) (ℓ : Loan) :
    A.containsTopBorrowShrRes ℓ = Bool.false := by
  obtain ⟨_, _, _, _, hvals⟩ := (RegionAbs.staticWF_iff A).mp hwf
  unfold RegionAbs.containsTopBorrowShrRes
  rw [List.any_eq_false]
  intro v hv
  have hsv := hvals v hv
  cases v <;> simp_all [Val.isStaticAbsVal, Val.containsTopBorrowShrRes]

/-! ## Section 3: Entry Shared-Context (`initShrCtxStatic`), `shrExtFullFold`, & `initSymEnv` Helpers -/

/-- Entry `ShrCtx` pairing non-`'static` external borrow loans (`initShrExt`) and all
    parameter-output shared loans (`ℓ_out`, including `'static`) with `(u_pl, hv)`,
    so `ShrCtxLocalEvalAgree` holds when `'static` external borrows are omitted from `qTargets`. -/
def initShrCtxStatic (shrs : List InitShrLeaf) (ℓ : Loan) : Option (LLBC.Val × DataVal) :=
  match initShrExt shrs ℓ with
  | some p => some p
  | none => (shrs.find? (fun e => e.ℓ_out == ℓ)).map fun e => (e.u_pl, e.hv)

theorem shrExtFullFold_apply_static {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_ext).Nodup) (ℓ : Loan) :
    shrExtFullFold es ℓ =
      ((es.find? (fun e => e.ρ != staticRegion && e.ℓ_ext == ℓ)).map fun e => e.q.toShrFrac) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hnot, hnd_es⟩ := List.nodup_cons.mp hnd
    dsimp only [shrExtFullFold]
    rw [List.find?_cons]
    by_cases hst : (e.ρ == staticRegion) = Bool.true
    · have hne_f : (e.ρ != staticRegion) = Bool.false := by
        rw [bne, hst]; rfl
      simp only [hst, hne_f, Bool.false_and, ↓reduceIte]
      exact ih hnd_es
    · simp only [Bool.not_eq_true] at hst
      have hne_t : (e.ρ != staticRegion) = Bool.true := by
        rw [bne, hst]; rfl
      simp only [hst, hne_t, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        FracMap.add_apply, FracMap.single_apply]
      by_cases h : (e.ℓ_ext == ℓ) = Bool.true
      · have heq := beq_iff_eq.mp h; subst heq
        have hnone : es.find? (fun e' => e'.ρ != staticRegion && e'.ℓ_ext == e.ℓ_ext) = none :=
          List.find?_eq_none.mpr fun e' he' hc =>
            hnot ((beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).2) ▸ List.mem_map_of_mem he')
        rw [ih hnd_es, hnone]; simp [optQpAdd]
      · simp only [Bool.not_eq_true] at h
        have hne_l : ℓ ≠ e.ℓ_ext := fun he => by
          rw [he, beq_self_eq_true] at h; cases h
        simp [hne_l, h, ih hnd_es, optQpAdd]

theorem shrExtFullFold_cons_of_ne_static {e : InitShrLeaf}
    (hne : e.ρ ≠ staticRegion) (es : List InitShrLeaf) :
    shrExtFullFold (e :: es) =
      FracMap.add (FracMap.single e.ℓ_ext e.q.toShrFrac) (shrExtFullFold es) := by
  have hrf : (e.ρ == staticRegion) = Bool.false := beq_false_of_ne hne
  dsimp only [shrExtFullFold]
  rw [hrf]; rfl

theorem shrExtFullFold_apply_of_all_nonStatic {es : List InitShrLeaf}
    (hns : ∀ e ∈ es, e.ρ ≠ staticRegion)
    (hnd : (es.map InitShrLeaf.ℓ_ext).Nodup) (ℓ : Loan) :
    shrExtFullFold es ℓ = ((es.find? (fun e => e.ℓ_ext == ℓ)).map fun e => e.q.toShrFrac) := by
  rw [shrExtFullFold_apply_static hnd]
  have hcongr : ∀ (xs : List InitShrLeaf), (∀ e ∈ xs, e.ρ ≠ staticRegion) →
      xs.find? (fun e => e.ρ != staticRegion && e.ℓ_ext == ℓ) =
        xs.find? (fun e => e.ℓ_ext == ℓ) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      have hne : (e.ρ != staticRegion) = Bool.true := bne_iff_ne.mpr (hxs e (.head _))
      simp only [List.find?_cons, hne, Bool.true_and]
      cases e.ℓ_ext == ℓ
      · exact ih fun e' he' => hxs e' (.tail _ he')
      · rfl
  rw [hcongr es hns]

theorem shrExtFullFold_apply_mem_nonStatic {es : List InitShrLeaf}
    (hnd : (es.map InitShrLeaf.ℓ_ext).Nodup) {e : InitShrLeaf}
    (he : e ∈ es) (hne : e.ρ ≠ staticRegion) :
    shrExtFullFold es e.ℓ_ext = some e.q.toShrFrac := by
  induction es with
  | nil => cases he
  | cons x xs ih =>
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp he with rfl | htl
    · rw [shrExtFullFold_cons_of_ne_static hne, FracMap.add_apply, FracMap.single_apply]
      have hnone : shrExtFullFold xs e.ℓ_ext = none := by
        rw [shrExtFullFold_apply_static hnd_xs]
        have hfn : xs.find? (fun e' => e'.ρ != staticRegion && e'.ℓ_ext == e.ℓ_ext) = none :=
          List.find?_eq_none.mpr fun e' he' hc =>
            hx_not ((beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).2) ▸ List.mem_map_of_mem he')
        rw [hfn]; rfl
      simp [hnone, optQpAdd]
    · have hne_l : e.ℓ_ext ≠ x.ℓ_ext := fun h => hx_not (h ▸ List.mem_map_of_mem htl)
      dsimp only [shrExtFullFold]
      split
      · exact ih hnd_xs htl
      · simp [FracMap.add_apply, FracMap.single_apply, hne_l, optQpAdd, ih hnd_xs htl]

theorem shrExtFullFold_isSome_iff_static :
    ∀ {es : List InitShrLeaf} {ℓ : Loan},
      (shrExtFullFold es ℓ).isSome = Bool.true ↔
        ∃ e ∈ es, e.ρ ≠ staticRegion ∧ e.ℓ_ext = ℓ
  | [], _ => by simp [shrExtFullFold, FracMap.empty]
  | e :: es, ℓ => by
    dsimp only [shrExtFullFold]
    by_cases hst : (e.ρ == staticRegion) = Bool.true
    · have heq_r : e.ρ = staticRegion := beq_iff_eq.mp hst
      simp only [hst, ↓reduceIte, shrExtFullFold_isSome_iff_static]
      exact ⟨fun ⟨e', he', hne, hl⟩ => ⟨e', .tail _ he', hne, hl⟩,
        fun ⟨e', he', hne, hl⟩ => by
          rcases List.mem_cons.mp he' with rfl | htl
          · exact False.elim (hne heq_r)
          · exact ⟨e', htl, hne, hl⟩⟩
    · simp only [Bool.not_eq_true] at hst
      have hne_r : e.ρ ≠ staticRegion := fun h => by rw [h, beq_self_eq_true] at hst; cases hst
      simp only [hst, Bool.false_eq_true, ↓reduceIte, FracMap.add_apply, FracMap.single_apply]
      by_cases hl : e.ℓ_ext = ℓ
      · subst hl
        simp only [beq_self_eq_true, ↓reduceIte]
        have hs : (optQpAdd (some e.q.toShrFrac) (shrExtFullFold es e.ℓ_ext)).isSome = Bool.true := by
          cases shrExtFullFold es e.ℓ_ext <;> rfl
        exact ⟨fun _ => ⟨e, .head _, hne_r, rfl⟩, fun _ => hs⟩
      · have hl' : (ℓ == e.ℓ_ext) = Bool.false := beq_false_of_ne (Ne.symm hl)
        simp only [hl', Bool.false_eq_true, ↓reduceIte, optQpAdd_none_left, shrExtFullFold_isSome_iff_static]
        exact ⟨fun ⟨e', he', hne', hl''⟩ => ⟨e', .tail _ he', hne', hl''⟩,
          fun ⟨e', he', hne', hl''⟩ => by
            rcases List.mem_cons.mp he' with rfl | htl
            · exact False.elim (hl hl'')
            · exact ⟨e', htl, hne', hl''⟩⟩

theorem list_find?_filter_key_unique {α : Type _} (p : α → Bool) (key : α → Loan)
    {xs : List α} (hnd : (xs.map key).Nodup) {x : α} (hx : x ∈ xs) :
    xs.find? (fun y => p y && key y == key x) = if p x then some x else none := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    obtain ⟨hy_not, hnd_ys⟩ := List.nodup_cons.mp hnd
    rw [List.find?_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · cases hp : p x <;> simp
      exact fun z hz _ hkeq => hy_not (hkeq ▸ List.mem_map_of_mem hz)
    · have hne : (key y == key x) = Bool.false :=
        beq_false_of_ne fun he => hy_not (he ▸ List.mem_map_of_mem htl)
      simp only [hne, Bool.and_false]
      exact ih hnd_ys htl

theorem list_find?_filter_eq_none_of_find?_none {α : Type _} (p : α → Bool) (q : α → Bool)
    {xs : List α} (h : xs.find? q = none) :
    xs.find? (fun y => p y && q y) = none := by
  rw [List.find?_eq_none] at h ⊢
  intro y hy hc
  exact h y hy (Bool.and_eq_true_iff.mp hc).2

theorem list_find?_filter_some_inv {α : Type _} (p : α → Bool) (key : α → Loan)
    {xs : List α} {ℓ : Loan} {x : α}
    (hf : xs.find? (fun y => p y && key y == ℓ) = some x) :
    x ∈ xs ∧ p x = Bool.true ∧ key x = ℓ := by
  have hm := List.mem_of_find?_eq_some hf
  have hpred := List.find?_some (p := fun y => p y && key y == ℓ) hf
  obtain ⟨hp, hk⟩ := Bool.and_eq_true_iff.mp hpred
  exact ⟨hm, hp, beq_iff_eq.mp hk⟩

theorem foldAbsFrac_mkStaticOutAbs_eq_empty {fracsOut : AbsId → FracMap}
    {staticId : AbsId} {vals : List Val}
    (hnone : ∀ A ∈ mkStaticOutAbs staticId vals, ∀ ℓ, fracsOut A.absId ℓ = none) :
    foldAbsFrac (mkStaticOutAbs staticId vals) fracsOut = FracMap.empty := by
  funext ℓ
  dsimp only [mkStaticOutAbs]
  split
  · rfl
  · rename_i hne
    simp only [foldAbsFrac_cons, foldAbsFrac_nil, FracMap.add_apply]
    have hmem : ({ absId := staticId, regions := [staticRegion], vals := vals, projs := [] } : RegionAbs) ∈
        mkStaticOutAbs staticId vals := by
      simp [mkStaticOutAbs, hne]
    have hn := hnone _ hmem ℓ
    simp [hn, FracMap.empty, optQpAdd]

theorem foldAbsFrac_append_mkStaticOutAbs {As : List RegionAbs} {fracsOut : AbsId → FracMap}
    {staticId : AbsId} {vals : List Val}
    (hnone : ∀ A ∈ mkStaticOutAbs staticId vals, ∀ ℓ, fracsOut A.absId ℓ = none) :
    foldAbsFrac (As ++ mkStaticOutAbs staticId vals) fracsOut = foldAbsFrac As fracsOut := by
  rw [foldAbsFrac_append, foldAbsFrac_mkStaticOutAbs_eq_empty hnone, FracMap.add_empty]

theorem getBack_initSymEnv_nonStatic_of_nodup {E : LeanDev.ITree.Effect}
    (fd : FunDecl) (paramVals : List Val) (As : List RegionAbs) (argVals : List DataVal)
    (hnd : (As.map RegionAbs.absId).Nodup) {A : RegionAbs}
    (hA : A ∈ As) (hns : A.isStatic = Bool.false) :
    (initSymEnv (E := E) fd (As.map RegionAbs.absId) paramVals As argVals).getBack A.absId =
      some (fun vals => .ret vals) := by
  refine getBack_initSymEnv_of_mem_nonStatic fd (As.map RegionAbs.absId) paramVals As argVals
    (List.mem_map_of_mem hA) ?_
  rw [list_find?_unique_key RegionAbs.absId hnd hA]
  simpa using hns

theorem getBack_initSymEnv_static_of_nodup {E : LeanDev.ITree.Effect}
    (fd : FunDecl) (paramVals : List Val) (As : List RegionAbs) (argVals : List DataVal)
    (hnd : (As.map RegionAbs.absId).Nodup) {A : RegionAbs}
    (hA : A ∈ As) (hs : A.isStatic = Bool.true) :
    (initSymEnv (E := E) fd (As.map RegionAbs.absId) paramVals As argVals).getBack A.absId =
      some (fun _ => .ret []) := by
  refine getBack_initSymEnv_of_mem_static fd (As.map RegionAbs.absId) paramVals As argVals
    (List.mem_map_of_mem hA) ?_
  rw [list_find?_unique_key RegionAbs.absId hnd hA]
  simpa using hs

/-! ## Section 4: `OwnAbsEntryNested` & `OwnAbsListNested` Static Entry / Exit Helpers -/

section OwnAbsStaticHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

theorem ownAbsEntryNested_of_not_isStatic
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts : List (AbsId × (List DataVal → IProp GF))}
    {extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts : List (AbsId × IProp GF)}
    {extraShrIn : List (AbsId × IProp GF)}
    (hns : A.isStatic = Bool.false) :
    OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A
      extraOuts extraIn extraShrOuts extraShrIn =
    iprop(TriplesAddrAgree L S (NestedShrTriple A.vals) ∗
      ∃ (v_back : BackClosure Eff) (rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val))
        (appliedTable : List ((LLBCSharp.SlotKey × DataTy) × DataVal))
        (projShrHeld projMutHeld resHeld : IProp GF),
      ⌜ρ.getBack A.absId = some v_back ∧
       (∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true) ∧
       (∀ e ∈ appliedTable, ∀ aid ∈ A.waitsOn, ∀ i, e.1.1 ≠ LLBCSharp.SlotKey.childOut aid A.absId i) ∧
       (∀ p ∈ extraIn, p.1 ∈ A.waitsOn)⌝ ∗
      rawShrTokBag γt rawHeld ∗
      projShrHeld ∗
      projMutHeld ∗
      resHeld ∗
      InterpAbsNested γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
        projShrHeld projMutHeld resHeld f_out extraOuts extraIn extraShrOuts extraShrIn) := by
  unfold OwnAbsEntryNested
  rw [hns]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem ownAbsEntryNested_extract_fout_dom_static
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {eo ei : List (AbsId × (List DataVal → IProp GF))}
    {eso esi : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) (Eff := Eff) γt M L S S_sym ρ ctx q_req f_out A eo ei eso esi ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A eo ei eso esi ∗
      ⌜∀ ℓ, (f_out ℓ).isSome = A.containsTopBorrowShrRes ℓ⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  unfold OwnAbsEntryNested
  cases hs : A.isStatic with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold InterpAbsNested
    iintro ⟨_, %_, %_, %_, %_, %_, %_, _, _, _, _, _, %hf, _⟩
    ipureintro; exact hf
  | true =>
    simp only [↓reduceIte]
    iintro ⟨_, %_, %⟨_, _, hf_none, hwf, _⟩⟩
    ipureintro
    intro ℓ
    rw [hf_none ℓ, containsTopBorrowShrRes_false_of_staticWF hwf ℓ]
    rfl

theorem ownAbsEntryNested_extract_qreq_dom_static
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {eo ei : List (AbsId × (List DataVal → IProp GF))}
    {eso esi : List (AbsId × IProp GF)} :
    OwnAbsEntryNested (GF := GF) (Eff := Eff) γt M L S S_sym ρ ctx q_req f_out A eo ei eso esi ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx q_req f_out A eo ei eso esi ∗
      ⌜∀ ℓ, (q_req ℓ).isSome = Bool.true → A.containsLoanShr ℓ = Bool.true⌝ := by
  refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
  unfold OwnAbsEntryNested
  cases hs : A.isStatic with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨_, %_, %_, %_, %_, %_, %_, %hp, _⟩
    ipureintro; exact hp.2.1
  | true =>
    simp only [↓reduceIte]
    iintro ⟨_, %_, %⟨_, hq_none, _⟩⟩
    ipureintro
    intro ℓ hs'
    rw [hq_none ℓ] at hs'
    cases hs'

theorem mkStaticOutAbs_ownAbsListNested_entry
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {staticId : AbsId} {vals : List Val}
    (hvals_wf : ∀ v ∈ vals, v.isStaticAbsVal = Bool.true)
    (hnoNested : ∀ v ∈ vals, valNoNestedLoanShr v = Bool.true)
    (hback : ∀ A ∈ mkStaticOutAbs staticId vals, ∃ v_back, ρ.getBack A.absId = some v_back)
    (hq_req : ∀ ℓ, fracsReq staticId ℓ = none)
    (hf_out : ∀ ℓ, fracsOut staticId ℓ = none) :
    ⊢@{IProp GF} OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut
      (mkStaticOutAbs staticId vals) := by
  have hst := mkStaticOutAbs_staticWF (id := staticId) hvals_wf
  dsimp only [mkStaticOutAbs, OwnAbsListNested]
  split
  · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  · rename_i hne
    have hmem : ({ absId := staticId, regions := [staticRegion], vals := vals, projs := [] } : RegionAbs) ∈
        mkStaticOutAbs staticId vals := by
      simp [mkStaticOutAbs, hne]
    obtain ⟨his, hswf⟩ := hst _ hmem
    obtain ⟨v_back, hvb⟩ := hback _ hmem
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl []
    · unfold OwnAbsEntryNested
      rw [his]
      simp only [↓reduceIte]
      isplitl []
      · iapply TriplesAddrAgree.of_noNested
        exact hnoNested
      · iexists v_back
        ipureintro
        exact ⟨hvb, hq_req, hf_out, hswf, trivial, trivial, trivial, trivial⟩
    · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

theorem ownAbsListNested_append_mkStaticOutAbs
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {As : List RegionAbs} {staticId : AbsId} {vals : List Val}
    (hvals_wf : ∀ v ∈ vals, v.isStaticAbsVal = Bool.true)
    (hnoNested : ∀ v ∈ vals, valNoNestedLoanShr v = Bool.true)
    (hback : ∀ A ∈ mkStaticOutAbs staticId vals, ∃ v_back, ρ.getBack A.absId = some v_back)
    (hq_req : ∀ ℓ, fracsReq staticId ℓ = none)
    (hf_out : ∀ ℓ, fracsOut staticId ℓ = none) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut As ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut
        (As ++ mkStaticOutAbs staticId vals) := by
  ihave Hstat := mkStaticOutAbs_ownAbsListNested_entry
    (γt := γt) (M := M) (L := L) (S := S) (S_sym := S_sym) (ρ := ρ) (ctx := ctx)
    hvals_wf hnoNested hback hq_req hf_out
  unfold OwnAbsListNested
  iintro HAs
  iapply BI.BigSepL.bigSepL_append.mpr
  iframe HAs Hstat

theorem ownAbsListNested_drop_mkStaticOutAbs
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (As : List RegionAbs) (staticId : AbsId) (vals : List Val) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut
        (As ++ mkStaticOutAbs staticId vals)
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊢
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut As
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf := by
  unfold OwnAbsListNested
  iintro H
  icases BI.BigSepL.bigSepL_append.mp $$ H with ⟨HAs, _⟩
  iexact HAs

/-! ## Section 5: `HandoffEdgesWF`, `consumers`, & `adaptFinalBacks{Nested,Dag}` Helpers -/

theorem handoffEdgesWF_drop_mkStaticOutAbs {fd : FunDecl} {v_out : Val}
    {As : List RegionAbs} {staticId : AbsId} {vals : List Val}
    {edges : List (HandoffEdge GF)}
    (hwaits_disj : ∀ C ∈ As, staticId ∉ C.waitsOn)
    (hwf : HandoffEdgesWF (fd.finalSymState v_out (As ++ mkStaticOutAbs staticId vals)) edges) :
    HandoffEdgesWF (fd.finalSymState v_out As) edges := by
  intro e he
  obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hwf e he
  rw [FunDecl.finalSymState_abs] at hP hC ⊢
  have hC_as : C ∈ As := by
    rcases List.mem_append.mp hC with hCa | hCs
    · exact hCa
    · dsimp only [mkStaticOutAbs] at hCs
      split at hCs
      · cases hCs
      · simp only [List.mem_singleton] at hCs
        subst hCs; cases hCw
  have hP_as : P ∈ As := by
    rcases List.mem_append.mp hP with hPa | hPs
    · exact hPa
    · have hPs_id := (mem_mkStaticOutAbs_absId hPs).1
      rw [hPid] at hPs_id
      exact False.elim (hwaits_disj C hC_as (hPs_id ▸ hCw))
  exact ⟨⟨P, hP_as, hPid⟩, ⟨C, hC_as, hCid, hCw⟩⟩

theorem consumers_wf_append_mkStaticOutAbs {ctx : NestedResCtx GF}
    {As : List RegionAbs} {staticId : AbsId} {vals : List Val}
    (hwaits_disj : ∀ C ∈ As, staticId ∉ C.waitsOn)
    (hcons_static : ctx.consumers staticId = [])
    (hedges_static : ∀ cid, ctx.edgeChildTys staticId cid = [])
    (hAs : ∀ P ∈ As,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ As, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers) :
    ∀ P ∈ As ++ mkStaticOutAbs staticId vals,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔
        ∃ C ∈ As ++ mkStaticOutAbs staticId vals, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers := by
  intro P hP
  rcases List.mem_append.mp hP with hPa | hPs
  · obtain ⟨h1, h2, h3, h4⟩ := hAs P hPa
    refine ⟨h1, fun cid => ⟨fun hc => ?_, fun ⟨C, hC, hCid, hCw⟩ => ?_⟩, h3, h4⟩
    · obtain ⟨C, hC, hCid, hCw⟩ := (h2 cid).mp hc
      exact ⟨C, List.mem_append_left _ hC, hCid, hCw⟩
    · rcases List.mem_append.mp hC with hCa | hCs
      · exact (h2 cid).mpr ⟨C, hCa, hCid, hCw⟩
      · dsimp only [mkStaticOutAbs] at hCs
        split at hCs
        · cases hCs
        · simp only [List.mem_singleton] at hCs; subst hCs; cases hCw
  · dsimp only [mkStaticOutAbs] at hPs
    split at hPs
    · cases hPs
    · simp only [List.mem_singleton] at hPs
      subst hPs
      refine ⟨by rw [hcons_static]; exact List.nodup_nil, fun cid => ?_,
        fun cid => hedges_static cid, hcons_static⟩
      rw [hcons_static]
      refine ⟨by nofun, fun ⟨C, hC, _, hCw⟩ => False.elim ?_⟩
      rcases List.mem_append.mp hC with hCa | hCs
      · exact hwaits_disj C hCa hCw
      · dsimp only [mkStaticOutAbs] at hCs
        split at hCs
        · cases hCs
        · simp only [List.mem_singleton] at hCs; subst hCs; cases hCw

theorem consumers_wf_drop_mkStaticOutAbs {ctx : NestedResCtx GF}
    {As : List RegionAbs} {staticId : AbsId} {vals : List Val}
    (hfull : ∀ P ∈ As ++ mkStaticOutAbs staticId vals,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔
        ∃ C ∈ As ++ mkStaticOutAbs staticId vals, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers) :
    ∀ P ∈ As,
      (ctx.consumers P.absId).Nodup ∧
      (∀ cid, cid ∈ ctx.consumers P.absId ↔ ∃ C ∈ As, C.absId = cid ∧ P.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx.edgeChildTys P.absId cid = P.edgeOutTysFor cid) ∧
      ctx.consumers P.absId = P.consumers := by
  intro P hP
  obtain ⟨h1, h2, h3, h4⟩ := hfull P (List.mem_append_left _ hP)
  refine ⟨h1, fun cid => ⟨fun hc => ?_, fun ⟨C, hC, hCid, hCw⟩ => (h2 cid).mpr ⟨C, List.mem_append_left _ hC, hCid, hCw⟩⟩, h3, h4⟩
  obtain ⟨C, hC, hCid, hCw⟩ := (h2 cid).mp hc
  rcases List.mem_append.mp hC with hCa | hCs
  · exact ⟨C, hCa, hCid, hCw⟩
  · dsimp only [mkStaticOutAbs] at hCs
    split at hCs
    · cases hCs
    · simp only [List.mem_singleton] at hCs; subst hCs; cases hCw

end OwnAbsStaticHelpers

section AdaptFinalBacksStaticHelpers

theorem findAbs?_finalSymState_append_mkStaticOutAbs_of_ne
    (fd : FunDecl) (v_out : Val) (As : List RegionAbs)
    (staticId : AbsId) (vals : List Val) {id : AbsId} (hne : id ≠ staticId) :
    (fd.finalSymState v_out (As ++ mkStaticOutAbs staticId vals)).findAbs? id =
      (fd.finalSymState v_out As).findAbs? id := by
  unfold State.findAbs?
  rw [FunDecl.finalSymState_abs, FunDecl.finalSymState_abs, List.find?_append]
  cases As.find? (fun A => A.absId == id) with
  | some _ => rfl
  | none =>
    simp only [Option.none_or]
    refine List.find?_eq_none.mpr fun B hB hc => ?_
    rw [(mem_mkStaticOutAbs_absId hB).1] at hc
    exact hne (beq_iff_eq.mp hc).symm

theorem adaptFinalBacksNested_append_mkStaticOutAbs {E : LeanDev.ITree.Effect}
    (fd : FunDecl) (v_out : Val) (As : List RegionAbs)
    (staticId : AbsId) (vals : List Val) (allAbsIds : List AbsId)
    (hdisj : staticId ∉ allAbsIds) (backs : List (BackClosure E)) :
    adaptFinalBacksNested fd (fd.finalSymState v_out (As ++ mkStaticOutAbs staticId vals)) allAbsIds backs =
      adaptFinalBacksNested fd (fd.finalSymState v_out As) allAbsIds backs := by
  dsimp only [adaptFinalBacksNested]
  split
  · rfl
  · suffices haux : ∀ (rs : List RegionVar) (ids : List AbsId) (bs : List (BackClosure E)),
        staticId ∉ ids →
        adaptFinalBacksNestedAux fd (fd.finalSymState v_out (As ++ mkStaticOutAbs staticId vals)) rs ids bs =
          adaptFinalBacksNestedAux fd (fd.finalSymState v_out As) rs ids bs from
      haux fd.regions allAbsIds backs hdisj
    intro rs
    induction rs with
    | nil => intro _ _ _; rfl
    | cons r rs ih =>
      intro ids bs hnot
      cases ids with
      | nil => cases bs <;> rfl
      | cons id₀ ids' =>
        cases ids' with
        | nil =>
          cases bs with
          | nil => rfl
          | cons b₀ bs' => cases bs' <;> dsimp only [adaptFinalBacksNestedAux] <;> (try split) <;> rfl
        | cons id₁ ids'' =>
          cases bs with
          | nil => rfl
          | cons b₀ bs' =>
            cases bs' with
            | nil => rfl
            | cons b₁ bs'' =>
              simp only [List.mem_cons, not_or] at hnot
              dsimp only [adaptFinalBacksNestedAux]
              split
              · have hf : permMainNestedIn fd (fd.finalSymState v_out (As ++ mkStaticOutAbs staticId vals)) id₁ r =
                    permMainNestedIn fd (fd.finalSymState v_out As) id₁ r := by
                  funext mainIns
                  dsimp only [permMainNestedIn]
                  rw [findAbs?_finalSymState_append_mkStaticOutAbs_of_ne fd v_out As staticId vals (Ne.symm hnot.2.1)]
                rw [hf, ih ids'' bs'' hnot.2.2]
              · rw [ih (id₁ :: ids'') (b₁ :: bs'') (by simp [hnot.2.1, hnot.2.2])]

theorem adaptFinalBacksDag_append_mkStaticOutAbs {E : LeanDev.ITree.Effect}
    (fd : FunDecl) (v_out : Val) (As : List RegionAbs)
    (staticId : AbsId) (vals : List Val) (allAbsIds : List AbsId)
    (hdisj : staticId ∉ allAbsIds) (backs : List (BackClosure E)) :
    adaptFinalBacksDag fd (fd.finalSymState v_out (As ++ mkStaticOutAbs staticId vals)) allAbsIds backs =
      adaptFinalBacksDag fd (fd.finalSymState v_out As) allAbsIds backs := by
  dsimp only [adaptFinalBacksDag]
  split
  · rfl
  · suffices haux : ∀ (rs : List RegionVar) (ids : List AbsId) (bs : List (BackClosure E)),
        staticId ∉ ids →
        adaptFinalBacksDagAux fd (fd.finalSymState v_out (As ++ mkStaticOutAbs staticId vals)) rs ids bs =
          adaptFinalBacksDagAux fd (fd.finalSymState v_out As) rs ids bs from
      haux fd.regions allAbsIds backs hdisj
    intro rs
    induction rs with
    | nil => intro _ _ _; rfl
    | cons r rs ih =>
      intro ids bs hnot
      dsimp only [adaptFinalBacksDagAux]
      split
      · cases ids with
        | nil => rfl
        | cons id_p ids₁ =>
          cases ids₁ with
          | nil => rfl
          | cons id_m ids₂ =>
            cases bs with
            | nil => rfl
            | cons b_p bs₁ =>
              cases bs₁ with
              | nil => rfl
              | cons b_m bs₂ =>
                simp only [List.mem_cons, not_or] at hnot
                dsimp only
                have hpm_in : permMainDagIn fd (fd.finalSymState v_out (As ++ mkStaticOutAbs staticId vals))
                    (some id_p) id_m r =
                    permMainDagIn fd (fd.finalSymState v_out As) (some id_p) id_m r := by
                  funext mainIns
                  dsimp only [permMainDagIn]
                  rw [findAbs?_finalSymState_append_mkStaticOutAbs_of_ne fd v_out As staticId vals (Ne.symm hnot.1),
                    findAbs?_finalSymState_append_mkStaticOutAbs_of_ne fd v_out As staticId vals (Ne.symm hnot.2.1)]
                have hpm_out : permMainDagOut fd (fd.finalSymState v_out (As ++ mkStaticOutAbs staticId vals)) id_m r =
                    permMainDagOut fd (fd.finalSymState v_out As) id_m r := by
                  funext mainIns outVals
                  dsimp only [permMainDagOut]
                  rw [findAbs?_finalSymState_append_mkStaticOutAbs_of_ne fd v_out As staticId vals (Ne.symm hnot.2.1)]
                rw [hpm_in, hpm_out, ih ids₂ bs₂ hnot.2.2]
      · cases ids with
        | nil => rfl
        | cons id_m ids₁ =>
          cases bs with
          | nil => rfl
          | cons b_m bs₁ =>
            simp only [List.mem_cons, not_or] at hnot
            dsimp only
            have hpm_in : permMainDagIn fd (fd.finalSymState v_out (As ++ mkStaticOutAbs staticId vals))
                none id_m r =
                permMainDagIn fd (fd.finalSymState v_out As) none id_m r := by
              funext mainIns
              dsimp only [permMainDagIn]
              rw [findAbs?_finalSymState_append_mkStaticOutAbs_of_ne fd v_out As staticId vals (Ne.symm hnot.1)]
            have hpm_out : permMainDagOut fd (fd.finalSymState v_out (As ++ mkStaticOutAbs staticId vals)) id_m r =
                permMainDagOut fd (fd.finalSymState v_out As) id_m r := by
              funext mainIns outVals
              dsimp only [permMainDagOut]
              rw [findAbs?_finalSymState_append_mkStaticOutAbs_of_ne fd v_out As staticId vals (Ne.symm hnot.1)]
            rw [hpm_in, hpm_out, ih ids₁ bs₁ hnot.2]

end AdaptFinalBacksStaticHelpers

end LeanDev.LLBCSharp.IrisWP
