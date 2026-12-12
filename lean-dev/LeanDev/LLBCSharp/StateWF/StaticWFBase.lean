/-
  LLBC# — Base `'static` Region Abstraction Well-Formedness (`State.StaticRegionsWF`),
  `ProjOutput*` Shape Lemmas, and Standalone Base `StateWF` Preservation
  ==============================================================================

  Companion module below `RefinementBase` / `SemanticsBase` proving:
  1. `State.StaticRegionsWF` definition, basic accessors, and `mkStaticOutAbs` /
     `collectNestedOuterRegions{,Dag}` `'static` helpers;
  2. `ProjOutput{,List,Nested,NestedList,Dag,DagList}.staticRegion_spec` under
     `Ty.staticShapeOk = Bool.true`;
  3. Standalone base `StateWF` preservation bundles (`AllUniqueAbs`, `NoMixedLoans`,
     `UniqueSym`, `UniqueLoanMut`, `UniqueBorrowMut`, `NoStackedLoanShr`, `EnvIsEnvVal`,
     `SharedLoansTyped`, `LoanShrClean`, `UniqueLoanShr`) for the 6 new `'static`
     reorganization and refinement rules, plus `freshSharedLoan_preserves_loanShr`.
-/
import LeanDev.LLBCSharp.StateWF.EvalCoherent

namespace LeanDev.LLBCSharp

/-! ## 1. `State.StaticRegionsWF` Definition & Basic `'static` Helpers -/

/-- Global `'static` region abstraction invariant: every abstraction mentioning `staticRegion`
    is strictly a `[staticRegion]` abstraction satisfying `RegionAbs.staticWF`. -/
def State.StaticRegionsWF (Ω : State) : Prop :=
  ∀ A ∈ Ω.abs, A.regions.contains staticRegion = Bool.true →
    A.isStatic = Bool.true ∧ A.staticWF = Bool.true

theorem RegionAbs.contains_staticRegion_of_isStatic {A : RegionAbs}
    (h : A.isStatic = Bool.true) : A.regions.contains staticRegion = Bool.true := by
  rw [(RegionAbs.isStatic_iff A).mp h]
  simp

theorem State.StaticRegionsWF.staticWF_of_isStatic {Ω : State} (hwf : Ω.StaticRegionsWF)
    {A : RegionAbs} (hA : A ∈ Ω.abs) (hs : A.isStatic = Bool.true) :
    A.staticWF = Bool.true :=
  (hwf A hA (RegionAbs.contains_staticRegion_of_isStatic hs)).2

theorem State.StaticRegionsWF.not_contains_staticRegion_of_not_isStatic {Ω : State}
    (hwf : Ω.StaticRegionsWF) {A : RegionAbs} (hA : A ∈ Ω.abs)
    (hns : A.isStatic = Bool.false) :
    A.regions.contains staticRegion = Bool.false := by
  cases hc : A.regions.contains staticRegion with
  | false => rfl
  | true =>
    have := (hwf A hA hc).1
    rw [hns] at this
    cases this

theorem State.StaticRegionsWF.not_contains_staticRegion_of_not_staticWF {Ω : State}
    (hwf : Ω.StaticRegionsWF) {A : RegionAbs} (hA : A ∈ Ω.abs)
    (hnw : A.staticWF = Bool.false) :
    A.regions.contains staticRegion = Bool.false := by
  cases hc : A.regions.contains staticRegion with
  | false => rfl
  | true =>
    have := (hwf A hA hc).2
    rw [hnw] at this
    cases this

theorem State.StaticRegionsWF.not_isStatic_of_projs_ne_nil {Ω : State}
    (hwf : Ω.StaticRegionsWF) {A : RegionAbs} (hA : A ∈ Ω.abs)
    (hp : A.projs ≠ []) :
    A.isStatic = Bool.false ∧ A.regions.contains staticRegion = Bool.false := by
  have hnw : A.staticWF = Bool.false := by
    cases hs : A.staticWF with
    | false => rfl
    | true => exact False.elim (hp ((RegionAbs.staticWF_iff A).mp hs).1)
  have hnc := hwf.not_contains_staticRegion_of_not_staticWF hA hnw
  refine ⟨?_, hnc⟩
  cases his : A.isStatic with
  | false => rfl
  | true =>
    rw [RegionAbs.contains_staticRegion_of_isStatic his] at hnc
    cases hnc

theorem State.eq_of_findAbs?_of_uniqueAbsAt {Ω : State} {absId : AbsId} {A B : RegionAbs}
    (hfind : Ω.findAbs? absId = some A) (huniq : Ω.UniqueAbsAt absId)
    (hB : B ∈ Ω.abs) (hid : (B.absId == absId) = Bool.true) :
    B = A := by
  unfold State.findAbs? at hfind
  unfold State.UniqueAbsAt at huniq
  generalize Ω.abs = As at hfind huniq hB
  induction As with
  | nil => cases hB
  | cons C Cs ih =>
    rw [List.find?_cons] at hfind
    rw [List.countP_cons] at huniq
    by_cases hC : (C.absId == absId) = Bool.true
    · simp only [hC, ↓reduceIte] at hfind huniq
      injection hfind with hCA; subst hCA
      rcases List.mem_cons.mp hB with rfl | hB_cs
      · rfl
      · have hz : Cs.countP (fun D => D.absId == absId) = 0 := by omega
        exact False.elim (by
          have := List.countP_eq_zero.mp hz B hB_cs
          rw [hid] at this; exact this rfl)
    · simp only [Bool.not_eq_true] at hC
      simp only [hC] at hfind
      simp only [hC, Bool.false_eq_true, ↓reduceIte] at huniq
      rcases List.mem_cons.mp hB with rfl | hB_cs
      · rw [hid] at hC; cases hC
      · exact ih hfind huniq hB_cs

theorem Val.isPlainVal_mkSym_of_hasBorrows_false (σ : SymId) {τ : Ty}
    (hnoBor : τ.hasBorrows = Bool.false) :
    (Val.mkSym σ τ).isPlainVal = Bool.true := by
  unfold Val.mkSym
  simp [hnoBor, Val.isPlainVal]

theorem Val.isStaticAbsVal_loanShr_of_isPlainVal (ℓ : Loan) {v : Val}
    (hp : v.isPlainVal = Bool.true) :
    (Val.loanShr ℓ v).isStaticAbsVal = Bool.true := by
  simp [Val.isStaticAbsVal, Val.outerLoanShr?_isNone_of_isPlainVal hp,
    Val.isStaticShrPayload_of_isPlainVal hp]

theorem mkStaticOutAbs_staticWF {id : AbsId} {vals : List Val}
    (hvals : ∀ v ∈ vals, v.isStaticAbsVal = Bool.true) :
    ∀ A ∈ mkStaticOutAbs id vals,
      A.isStatic = Bool.true ∧ A.staticWF = Bool.true := by
  intro A hA
  obtain ⟨_, rfl⟩ := mem_mkStaticOutAbs hA
  refine ⟨rfl, (RegionAbs.staticWF_iff _).mpr ⟨rfl, rfl, rfl, rfl, hvals⟩⟩

theorem mem_mkStaticOutAbs_of_mem_vals {id : AbsId} {vals : List Val} {u : Val}
    (hu : u ∈ vals) :
    { absId := id, regions := [staticRegion], vals := vals, projs := [] } ∈
      mkStaticOutAbs id vals := by
  cases vals with
  | nil => cases hu
  | cons _ _ => simp [mkStaticOutAbs]

private theorem collectNestedOuterRegions_nil_of_hasBorrows_false (ρ : RegionVar) {τ : Ty}
    (h : τ.hasBorrows = Bool.false) :
    τ.collectNestedOuterRegions ρ = [] ∧ τ.collectNestedOuterRegionsDag ρ = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => exact ⟨rfl, rfl⟩
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at h
  | unsafeCell _ ih => exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    exact ⟨by simp [Ty.collectNestedOuterRegions, (ih₀ h.1).1, (ih₁ h.2).1],
      by simp [Ty.collectNestedOuterRegionsDag, (ih₀ h.1).2, (ih₁ h.2).2]⟩

theorem Ty.staticRegion_not_mem_collectNestedOuterRegions {τ : Ty} (ρ : RegionVar)
    (hshape : τ.staticShapeOk = Bool.true) :
    staticRegion ∉ τ.collectNestedOuterRegions ρ := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => simp [Ty.collectNestedOuterRegions]
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, ih₀ hshape.1, ih₁ hshape.2]
  | sum _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp [Ty.collectNestedOuterRegions, List.mem_eraseDups, ih₀ hshape.1.2, ih₁ hshape.2]
  | unsafeCell _ ih =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    exact ih hshape.2
  | ref ρ' τ₀ ih =>
    dsimp only [Ty.staticShapeOk, Ty.collectNestedOuterRegions] at hshape ⊢
    split at hshape
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hshape
      rw [(collectNestedOuterRegions_nil_of_hasBorrows_false ρ hshape.1).1]
      simp
    · simp only [Bool.and_eq_true] at hshape
      exact ih hshape.2
  | refMut ρ' τ₀ ih =>
    dsimp only [Ty.staticShapeOk, Ty.collectNestedOuterRegions] at hshape ⊢
    by_cases hEq : (ρ' == staticRegion) = Bool.true
    · simp only [hEq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hshape
      simp [hshape.1, (collectNestedOuterRegions_nil_of_hasBorrows_false ρ hshape.1).1]
    · simp only [Bool.not_eq_true] at hEq
      simp only [hEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hshape
      have hne : staticRegion ≠ ρ' := fun he => by rw [← he, beq_self_eq_true] at hEq; cases hEq
      split
      · simp [List.mem_eraseDups, hne, ih hshape.2]
      · exact ih hshape.2

theorem Ty.staticRegion_not_mem_collectNestedOuterRegionsDag {τ : Ty} (ρ : RegionVar)
    (hshape : τ.staticShapeOk = Bool.true) :
    staticRegion ∉ τ.collectNestedOuterRegionsDag ρ := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => simp [Ty.collectNestedOuterRegionsDag]
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp [Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, ih₀ hshape.1, ih₁ hshape.2]
  | sum _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp [Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, ih₀ hshape.1.2, ih₁ hshape.2]
  | unsafeCell _ ih =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    exact ih hshape.2
  | ref ρ' τ₀ ih =>
    dsimp only [Ty.staticShapeOk, Ty.collectNestedOuterRegionsDag] at hshape ⊢
    split at hshape
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hshape
      rw [(collectNestedOuterRegions_nil_of_hasBorrows_false ρ hshape.1).2]
      simp
    · simp only [Bool.and_eq_true] at hshape
      exact ih hshape.2
  | refMut ρ' τ₀ ih =>
    dsimp only [Ty.staticShapeOk, Ty.collectNestedOuterRegionsDag] at hshape ⊢
    by_cases hEq : (ρ' == staticRegion) = Bool.true
    · simp only [hEq, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hshape
      simp [hshape.1, (collectNestedOuterRegions_nil_of_hasBorrows_false ρ hshape.1).2]
    · simp only [Bool.not_eq_true] at hEq
      simp only [hEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hshape
      have hne : staticRegion ≠ ρ' := fun he => by rw [← he, beq_self_eq_true] at hEq; cases hEq
      split
      · simp [List.mem_eraseDups, hne, ih hshape.2]
      · exact ih hshape.2

/-! ## 2. `ProjOutput{,Nested,Dag}` `'static` Shape Lemmas -/

theorem Ty.containsRegion_static_false_of_isSymProjHead {τ : Ty}
    (hhead : τ.isSymProjHead = Bool.true) (hshape : τ.staticShapeOk = Bool.true) :
    τ.containsRegion staticRegion = Bool.false := by
  cases τ <;> simp [Ty.isSymProjHead] at hhead
  · simp only [Ty.staticShapeOk, Bool.and_eq_true, Bool.not_eq_true'] at hshape
    simp [Ty.containsRegion, hshape.1.1.1, hshape.1.1.2]
  · simp only [Ty.staticShapeOk, Bool.not_eq_true'] at hshape
    exact hshape

theorem Ty.containsRegion_static_false_of_isSymProjHeadDag {τ : Ty}
    (hhead : τ.isSymProjHeadDag = Bool.true) (hshape : τ.staticShapeOk = Bool.true) :
    τ.containsRegion staticRegion = Bool.false := by
  cases τ <;> simp [Ty.isSymProjHeadDag] at hhead
  · simp only [Ty.staticShapeOk, Bool.and_eq_true, Bool.not_eq_true'] at hshape
    simp [Ty.containsRegion, hshape.1.1.1, hshape.1.1.2]
  · simp only [Ty.staticShapeOk, Bool.not_eq_true'] at hshape
    exact hshape

theorem Ty.ref_hasBorrows_staticShapeOk {ρ : RegionVar} {τ : Ty}
    (hbor : τ.hasBorrows = Bool.true)
    (hshape : (Ty.ref ρ τ).staticShapeOk = Bool.true ∨ (Ty.refMut ρ τ).staticShapeOk = Bool.true) :
    (staticRegion == ρ) = Bool.false ∧
      τ.containsRegion staticRegion = Bool.false ∧
      τ.staticShapeOk = Bool.true := by
  have hs : (if ρ == staticRegion then !τ.hasBorrows && τ.noRawPtrRegions
      else !τ.containsRegion staticRegion && τ.staticShapeOk) = Bool.true := by
    rcases hshape with h | h <;> exact h
  by_cases hEq : (ρ == staticRegion) = Bool.true
  · simp [hEq, hbor] at hs
  · simp only [Bool.not_eq_true] at hEq
    simp only [hEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hs
    refine ⟨?_, hs.1, hs.2⟩
    cases hsr : staticRegion == ρ with
    | false => rfl
    | true =>
      have : (ρ == staticRegion) = Bool.true := beq_iff_eq.mpr (eq_of_beq hsr).symm
      rw [hEq] at this; cases this

/-- Under `τ.staticShapeOk = Bool.true`, `ProjOutput` emits zero projectors at `staticRegion`
    and every value emitted at `staticRegion` satisfies `Val.isStaticAbsVal`. -/
theorem ProjOutput.staticRegion_spec {Ω : State} {τ : Ty} {v : Val}
    {A_out : RegionVar → List Val × List AbsProj}
    (hproj : ProjOutput Ω τ v A_out) (hshape : τ.staticShapeOk = Bool.true) :
    (A_out staticRegion).2 = [] ∧
      ∀ w ∈ (A_out staticRegion).1, w.isStaticAbsVal = Bool.true := by
  induction hproj with
  | symbolic _ _ => exact ⟨rfl, fun _ h => nomatch h⟩
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    obtain ⟨hp₀, hv₀⟩ := ih₀ hshape.1
    obtain ⟨hp₁, hv₁⟩ := ih₁ hshape.2
    refine ⟨by simp [hp₀, hp₁], fun w hw => ?_⟩
    rcases List.mem_append.mp hw with h₀ | h₁
    · exact hv₀ w h₀
    · exact hv₁ w h₁
  | @shared ρ τ₀ σ ℓ _ _ _ _ _ =>
    refine ⟨rfl, fun w hw => ?_⟩
    dsimp only at hw
    by_cases hEq : (staticRegion == ρ) = Bool.true
    · simp only [hEq, ↓reduceIte, List.mem_singleton] at hw
      subst hw
      have hρ : (ρ == staticRegion) = Bool.true := beq_iff_eq.mpr (eq_of_beq hEq).symm
      dsimp only [Ty.staticShapeOk] at hshape
      simp only [hρ, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hshape
      exact Val.isStaticAbsVal_loanShr_of_isPlainVal ℓ
        (Val.isPlainVal_mkSym_of_hasBorrows_false σ hshape.1)
    · simp [hEq] at hw
  | sharedUnfold hbor _ _ _ _ ih =>
    obtain ⟨hne, _, hs_in⟩ := Ty.ref_hasBorrows_staticShapeOk hbor (Or.inl hshape)
    obtain ⟨hp_in, hv_in⟩ := ih hs_in
    refine ⟨hp_in, fun w hw => ?_⟩
    dsimp only at hw
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
    exact hv_in w hw
  | @«mut» ρ τ₀ σ ℓ _ _ _ =>
    refine ⟨rfl, fun w hw => ?_⟩
    dsimp only at hw
    by_cases hEq : (staticRegion == ρ) = Bool.true
    · simp only [hEq, ↓reduceIte, List.mem_singleton] at hw
      subst hw
      have hρ : (ρ == staticRegion) = Bool.true := beq_iff_eq.mpr (eq_of_beq hEq).symm
      dsimp only [Ty.staticShapeOk] at hshape
      simp only [hρ, ↓reduceIte] at hshape
      exact hshape
    · simp [hEq] at hw
  | symProj _ _ _ hhead _ =>
    have hnc := Ty.containsRegion_static_false_of_isSymProjHead hhead hshape
    simp [hnc]

theorem ProjOutputList.staticRegion_spec {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj}
    (hproj : ProjOutputList Ω τs vs A_out)
    (hshape : τs.all Ty.staticShapeOk = Bool.true) :
    (A_out staticRegion).2 = [] ∧
      ∀ w ∈ (A_out staticRegion).1, w.isStaticAbsVal = Bool.true := by
  induction hproj with
  | nil => exact ⟨rfl, fun _ h => nomatch h⟩
  | cons hhead _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hshape
    obtain ⟨hp₀, hv₀⟩ := hhead.staticRegion_spec hshape.1
    obtain ⟨hp₁, hv₁⟩ := ih hshape.2
    refine ⟨by simp [hp₀, hp₁], fun w hw => ?_⟩
    rcases List.mem_append.mp hw with h₀ | h₁
    · exact hv₀ w h₀
    · exact hv₁ w h₁

/-- Under `τ.staticShapeOk = Bool.true`, `ProjOutputNested` emits zero main/pipe projectors at
    `staticRegion` and every value emitted at `staticRegion` satisfies `Val.isStaticAbsVal`. -/
theorem ProjOutputNested.staticRegion_spec {Ω : State} {τ : Ty} {v : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputNested Ω τ v A_out P_out) (hshape : τ.staticShapeOk = Bool.true) :
    (A_out staticRegion).2 = [] ∧ P_out staticRegion = [] ∧
      ∀ w ∈ (A_out staticRegion).1, w.isStaticAbsVal = Bool.true := by
  induction hproj with
  | base h =>
    obtain ⟨hp, hv⟩ := h.staticRegion_spec hshape
    exact ⟨hp, rfl, hv⟩
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    obtain ⟨hp₀, hP₀, hv₀⟩ := ih₀ hshape.1
    obtain ⟨hp₁, hP₁, hv₁⟩ := ih₁ hshape.2
    refine ⟨by simp [hp₀, hp₁], by simp [hP₀, hP₁], fun w hw => ?_⟩
    rcases List.mem_append.mp hw with h₀ | h₁
    · exact hv₀ w h₀
    · exact hv₁ w h₁
  | refMutNested hbor _ _ _ _ _ =>
    obtain ⟨hne, hnc, _⟩ := Ty.ref_hasBorrows_staticShapeOk hbor (Or.inr hshape)
    simp [hne, hnc]

theorem ProjOutputNestedList.staticRegion_spec {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputNestedList Ω τs vs A_out P_out)
    (hshape : τs.all Ty.staticShapeOk = Bool.true) :
    (A_out staticRegion).2 = [] ∧ P_out staticRegion = [] ∧
      ∀ w ∈ (A_out staticRegion).1, w.isStaticAbsVal = Bool.true := by
  induction hproj with
  | nil => exact ⟨rfl, rfl, fun _ h => nomatch h⟩
  | cons hhead _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hshape
    obtain ⟨hp₀, hP₀, hv₀⟩ := hhead.staticRegion_spec hshape.1
    obtain ⟨hp₁, hP₁, hv₁⟩ := ih hshape.2
    refine ⟨by simp [hp₀, hp₁], by simp [hP₀, hP₁], fun w hw => ?_⟩
    rcases List.mem_append.mp hw with h₀ | h₁
    · exact hv₀ w h₀
    · exact hv₁ w h₁

/-- Under `τ.staticShapeOk = Bool.true`, `ProjOutputDag` emits zero main/pipe projectors at
    `staticRegion` and every value emitted at `staticRegion` satisfies `Val.isStaticAbsVal`. -/
theorem ProjOutputDag.staticRegion_spec {Ω : State} {τ : Ty} {v : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputDag Ω τ v A_out P_out) (hshape : τ.staticShapeOk = Bool.true) :
    (A_out staticRegion).2 = [] ∧ P_out staticRegion = [] ∧
      ∀ w ∈ (A_out staticRegion).1, w.isStaticAbsVal = Bool.true := by
  induction hproj with
  | symbolic _ _ => exact ⟨rfl, rfl, fun _ h => nomatch h⟩
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    obtain ⟨hp₀, hP₀, hv₀⟩ := ih₀ hshape.1
    obtain ⟨hp₁, hP₁, hv₁⟩ := ih₁ hshape.2
    refine ⟨by simp [hp₀, hp₁], by simp [hP₀, hP₁], fun w hw => ?_⟩
    rcases List.mem_append.mp hw with h₀ | h₁
    · exact hv₀ w h₀
    · exact hv₁ w h₁
  | @shared ρ τ₀ σ ℓ _ _ _ _ _ =>
    refine ⟨rfl, rfl, fun w hw => ?_⟩
    dsimp only at hw
    by_cases hEq : (staticRegion == ρ) = Bool.true
    · simp only [hEq, ↓reduceIte, List.mem_singleton] at hw
      subst hw
      have hρ : (ρ == staticRegion) = Bool.true := beq_iff_eq.mpr (eq_of_beq hEq).symm
      dsimp only [Ty.staticShapeOk] at hshape
      simp only [hρ, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hshape
      exact Val.isStaticAbsVal_loanShr_of_isPlainVal ℓ
        (Val.isPlainVal_mkSym_of_hasBorrows_false σ hshape.1)
    · simp [hEq] at hw
  | sharedUnfold hbor _ _ _ _ ih =>
    obtain ⟨hne, _, hs_in⟩ := Ty.ref_hasBorrows_staticShapeOk hbor (Or.inl hshape)
    obtain ⟨hp_in, hP_in, hv_in⟩ := ih hs_in
    refine ⟨hp_in, hP_in, fun w hw => ?_⟩
    dsimp only at hw
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hw
    exact hv_in w hw
  | @«mut» ρ τ₀ σ ℓ _ _ _ =>
    refine ⟨rfl, rfl, fun w hw => ?_⟩
    dsimp only at hw
    by_cases hEq : (staticRegion == ρ) = Bool.true
    · simp only [hEq, ↓reduceIte, List.mem_singleton] at hw
      subst hw
      have hρ : (ρ == staticRegion) = Bool.true := beq_iff_eq.mpr (eq_of_beq hEq).symm
      dsimp only [Ty.staticShapeOk] at hshape
      simp only [hρ, ↓reduceIte] at hshape
      exact hshape
    · simp [hEq] at hw
  | refMutNested hbor _ _ _ _ _ =>
    obtain ⟨hne, hnc, _⟩ := Ty.ref_hasBorrows_staticShapeOk hbor (Or.inr hshape)
    simp [hne, hnc]
  | symProj _ _ _ hhead _ =>
    have hnc := Ty.containsRegion_static_false_of_isSymProjHeadDag hhead hshape
    simp [hnc]

theorem ProjOutputDagList.staticRegion_spec {Ω : State} {τs : List Ty} {vs : List Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    (hproj : ProjOutputDagList Ω τs vs A_out P_out)
    (hshape : τs.all Ty.staticShapeOk = Bool.true) :
    (A_out staticRegion).2 = [] ∧ P_out staticRegion = [] ∧
      ∀ w ∈ (A_out staticRegion).1, w.isStaticAbsVal = Bool.true := by
  induction hproj with
  | nil => exact ⟨rfl, rfl, fun _ h => nomatch h⟩
  | cons hhead _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hshape
    obtain ⟨hp₀, hP₀, hv₀⟩ := hhead.staticRegion_spec hshape.1
    obtain ⟨hp₁, hP₁, hv₁⟩ := ih hshape.2
    refine ⟨by simp [hp₀, hp₁], by simp [hP₀, hP₁], fun w hw => ?_⟩
    rcases List.mem_append.mp hw with h₀ | h₁
    · exact hv₀ w h₀
    · exact hv₁ w h₁

/-! ## 3. Standalone Base `StateWF` Preservation for the 6 `'static` Rules -/

private theorem allUniqueAbs_pushAbs {Ω : State} {A : RegionAbs}
    (h : Ω.AllUniqueAbs) (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).AllUniqueAbs := by
  unfold State.AllUniqueAbs at h ⊢
  simp only [State.pushAbs, List.map_append, List.map_singleton, List.nodup_append,
    List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, true_and]
  refine ⟨h, fun a ha b hb hEq => ?_⟩
  subst hEq
  simp only [List.mem_singleton] at hb
  subst hb
  obtain ⟨B, hB, hBid⟩ := List.mem_map.mp ha
  exact hfresh ⟨B, hB, hBid⟩

private theorem allUniqueAbs_removeAbs {Ω : State} (h : Ω.AllUniqueAbs) (a : AbsId) :
    (Ω.removeAbs a).AllUniqueAbs := by
  unfold State.AllUniqueAbs at h ⊢
  simp only [State.removeAbs]
  generalize Ω.abs = As at h ⊢
  induction As with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases h with ⟨hnot, hBs⟩
    simp only [List.filter_cons]
    cases B.absId != a
    · exact ih hBs
    · simp only [↓reduceIte, List.map_cons, List.nodup_cons, List.mem_map]
      exact ⟨fun ⟨C, hC, hCB⟩ => hnot ⟨C, (List.mem_filter.mp hC).1, hCB⟩, ih hBs⟩

/-- Relocating a subvalue `u_old` from an environment hole `h` (`!h.insideAbs`, replaced by `u_bot`
    with `cnt u_bot = 0`) into an abstraction slot `A.vals` (`v_old ↦ v_new` with
    `cnt v_new ≤ cnt u_old + cnt v_old`) preserves `AtMostOneOf cnt`. -/
theorem AtMostOneOf.of_env_hole_to_absVals {cnt : Val → Nat} (hadd : ValHoleAdditive cnt)
    {Ω Ω₁ : State} {h : Hole} {u_old u_bot v_old v_new : Val}
    {A : RegionAbs} {pre suf : List Val}
    (hamo : AtMostOneOf cnt Ω)
    (hlook : Ω.lookup h = some u_old)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h u_bot = some Ω₁)
    (hbot : cnt u_bot = 0)
    (hA : Ω₁.findAbs? A.absId = some A)
    (huniq : Ω₁.UniqueAbsAt A.absId)
    (hvals : A.vals = pre ++ [v_old] ++ suf)
    (hbound : cnt v_new ≤ cnt u_old + cnt v_old) :
    AtMostOneOf cnt (Ω₁.updateAbsVals A.absId (pre ++ [v_new] ++ suf)) := by
  have huniq_h := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hnotInAbs
  by_cases hcz : cnt u_old = 0
  · have h₁ := hamo.of_hole_update_le hadd hlook hupd huniq_h (by omega)
    refine h₁.of_updateAbsVals_le hA huniq ?_
    simp only [hvals, listSumCnt, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · obtain ⟨id₀, root_old, root_new, hget₀, rfl, hle_u, heq_r⟩ :=
      (state_update_hole_balance hadd hlook hupd huniq_h).1 hnotInAbs
    rcases hamo with ⟨hcnt, hpair, habs, hcross⟩
    have hro_le : cnt root_old ≤ 1 := hcnt id₀ root_old hget₀
    have hu_eq : cnt u_old = 1 := by omega
    have hrn_eq : cnt root_new = 0 := by omega
    have habs_z : absSumCnt cnt Ω.abs = 0 := by
      cases ha : absSumCnt cnt Ω.abs with
      | zero => rfl
      | succ n =>
        exact False.elim (hcross ⟨⟨id₀, root_old, hget₀, by omega⟩, by omega⟩)
    have hvo_z : cnt v_old = 0 := by
      have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
      have hAs_z := list_sum_eq_zero_iff.mp habs_z _ (List.mem_map_of_mem hA_mem)
      have hv_mem : v_old ∈ A.vals := by
        rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      exact list_sum_eq_zero_iff.mp hAs_z _ (List.mem_map_of_mem hv_mem)
    have henv₁_z : ∀ id w, (Ω.set id₀ root_new) id = some w → cnt w = 0 := by
      intro id w hg
      by_cases heq : id = id₀
      · subst heq; rw [State.set_self] at hg; injection hg with hEq; subst hEq; exact hrn_eq
      · rw [State.set_ne _ _ heq] at hg
        exact hpair id₀ id root_old w (Ne.symm heq) hget₀ hg (by omega)
    obtain ⟨_, heq_abs⟩ :=
      absSumCnt_updateAbsVals_eq cnt (pre ++ [v_new] ++ suf) hA huniq
    have hlist_diff :
        listSumCnt cnt (pre ++ [v_new] ++ suf) = listSumCnt cnt A.vals + cnt v_new := by
      simp only [hvals, listSumCnt, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, hvo_z]
      omega
    have habs'_le :
        absSumCnt cnt ((Ω.set id₀ root_new).updateAbsVals A.absId (pre ++ [v_new] ++ suf)).abs ≤ 1 := by
      change absSumCnt cnt ((Ω.set id₀ root_new).abs.map _) ≤ 1
      have : absSumCnt cnt (Ω.set id₀ root_new).abs = 0 := habs_z
      omega
    refine ⟨fun id w hg => by have := henv₁_z id w hg; omega,
      fun _ id₂ _ w₂ _ _ h₂ _ => henv₁_z id₂ w₂ h₂,
      habs'_le,
      fun ⟨⟨id, w, hg, _⟩, _⟩ => by have := henv₁_z id w hg; omega⟩

theorem insideSharedValue_false_of_insideBorrowedValue_false {h : Hole}
    (hnb : h.insideBorrowedValue = Bool.false) : h.insideSharedValue = Bool.false := by
  induction h with
  | id _ | abs _ _ => rfl
  | step h δ ih =>
    cases δ <;> simp only [Hole.insideBorrowedValue, Hole.insideSharedValue] at hnb ⊢
    · exact ih hnb
    · exact ih hnb
    · exact ih hnb
    · exact ih hnb
    · cases hnb
    · cases hnb

/-- Standalone `UniqueLoanShr` & `LoanShrClean` preservation for minting a fresh `.loanShr ℓ v`
    at any hole `h` (even inside a shared value or finite abstraction, used by `EvalRval`). -/
theorem freshSharedLoan_preserves_loanShr {Ω Ω' : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hfreshLoan : Ω.FreshLoan ℓ)
    (hupd : Ω.update h (.loanShr ℓ v) = some Ω')
    (huniq : h.UniqueAbsIn Ω) (hcan : v.canTakeImmBor = Bool.true)
    (hu : Ω.UniqueLoanShr) (hz : Ω.LoanShrClean) :
    Ω'.UniqueLoanShr ∧ Ω'.LoanShrClean := by
  refine ⟨fun ℓ' => ?_,
    isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inr (Nat.le_refl _))
      (by simp [Val.badLoanShrClean, Val.badInShared_eq_zero_iff_canTakeImmBor.mpr hcan])⟩
  by_cases he : ℓ' = ℓ
  · subst he
    have hz_cnt : IsZeroOf (Val.countLoanShr ℓ') Ω := by
      refine ⟨fun id w hgw => Val.countLoanShr_eq_zero_of_containsLoanShr_false (by
          cases hc : w.containsLoanShr ℓ' with
          | false => rfl
          | true => exact False.elim (hfreshLoan (State.containsLoan_of_containsLoanShr (.inl ⟨id, w, hgw, hc⟩)))),
        list_sum_eq_zero_iff.mpr fun _ hx => ?_⟩
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
      refine list_sum_eq_zero_iff.mpr fun _ hy => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      exact Val.countLoanShr_eq_zero_of_containsLoanShr_false (by
        cases hc : w.containsLoanShr ℓ' with
        | false => rfl
        | true => exact False.elim (hfreshLoan (State.containsLoan_of_containsLoanShr
            (.inr ⟨A, hA, List.any_eq_true.mpr ⟨w, hw, hc⟩⟩))))
    have hvz : v.countLoanShr ℓ' = 0 := by
      cases hc : v.countLoanShr ℓ' with
      | zero => rfl
      | succ _ =>
        exact False.elim (IsZeroOf.not_of_lookup_pos (valHoleAdditive_countLoanShr ℓ') hlook huniq (by omega) hz_cnt)
    exact AtMostOneOf.of_zero_hole_update (valHoleAdditive_countLoanShr ℓ') hz_cnt hlook hupd huniq
      (by simp [Val.countLoanShr, hvz])
  · exact (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd huniq
      (by simp [Val.countLoanShr, beq_false_of_ne he])

theorem val_treeSum_zero_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.treeSum (fLoanShr ℓ) = 0 ∧ v.treeSum (fLoanMut ℓ) = 0 ∧ v.treeSum (fBorMut ℓ) = 0 ∧
      v.countLoanMut ℓ = 0 ∧ v.countBorrowMut ℓ = 0 ∧ v.countLoanShr ℓ = 0 ∧
      v.badInShared = 0 ∧ v.badLoanShrClean = 0 ∧ v.noStackedLoanShr = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | symB _ _ | ignored _ =>
    simp [Val.isPlainVal] at hp
  | left u τ ih | right u τ ih =>
    simpa [Val.treeSum, fLoanShr, fLoanMut, fBorMut, Val.countLoanMut, Val.countBorrowMut,
      Val.countLoanShr, Val.badInShared, Val.badLoanShrClean, Val.noStackedLoanShr] using ih hp
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    obtain ⟨a₀, b₀, c₀, d₀, e₀, f₀, g₀, h₀, i₀⟩ := ih₀ hp.1
    obtain ⟨a₁, b₁, c₁, d₁, e₁, f₁, g₁, h₁, i₁⟩ := ih₁ hp.2
    simp [Val.treeSum, Val.countLoanMut, Val.countBorrowMut, Val.countLoanShr,
      Val.badInShared, Val.badLoanShrClean, Val.noStackedLoanShr,
      a₀, b₀, c₀, d₀, e₀, f₀, g₀, h₀, i₀, a₁, b₁, c₁, d₁, e₁, f₁, g₁, h₁, i₁]

private theorem noMixedLoans_of_hole_to_bot {Ω Ω' : State} {h : Hole} {τ : Ty}
    (hupd : Ω.update h (.bot τ) = some Ω') (hno : Ω.NoMixedLoans) :
    Ω'.NoMixedLoans := by
  have hf_shr : ∀ ℓ, (∀ l, fLoanShr ℓ (.lit l) = 0) ∧ (∀ τ, fLoanShr ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fLoanShr ℓ (.sym σ τ) = 0) ∧ (∀ τ, fLoanShr ℓ (.ignored τ) = 0) ∧
      (∀ ℓ' τ, fLoanShr ℓ (.borrowShr ℓ' τ) = 0) ∧ (∀ ℓ' τ, fLoanShr ℓ (.borrowRes ℓ' τ) = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hf_lm : ∀ ℓ, (∀ l, fLoanMut ℓ (.lit l) = 0) ∧ (∀ τ, fLoanMut ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fLoanMut ℓ (.sym σ τ) = 0) ∧ (∀ τ, fLoanMut ℓ (.ignored τ) = 0) ∧
      (∀ ℓ' τ, fLoanMut ℓ (.borrowShr ℓ' τ) = 0) ∧ (∀ ℓ' τ, fLoanMut ℓ (.borrowRes ℓ' τ) = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hf_bm : ∀ ℓ, (∀ l, fBorMut ℓ (.lit l) = 0) ∧ (∀ τ, fBorMut ℓ (.bot τ) = 0) ∧
      (∀ σ τ, fBorMut ℓ (.sym σ τ) = 0) ∧ (∀ τ, fBorMut ℓ (.ignored τ) = 0) ∧
      (∀ ℓ' τ, fBorMut ℓ (.borrowShr ℓ' τ) = 0) ∧ (∀ ℓ' τ, fBorMut ℓ (.borrowRes ℓ' τ) = 0) :=
    fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro ℓ hshr
  have hshr_l : Ω.containsLoanShr ℓ := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
    (State.anyValTree_subset_of_step (hf_shr ℓ) ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr)
      (Or.inl ⟨h, .bot τ, hupd, rfl⟩))
  obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
  exact ⟨fun hm => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_lm ℓ) ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hm)
        (Or.inl ⟨h, .bot τ, hupd, rfl⟩))),
    fun hm => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
      (State.anyValTree_subset_of_step (hf_bm ℓ) ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hm)
        (Or.inl ⟨h, .bot τ, hupd, rfl⟩)))⟩

/-- Base `StateWF` preservation bundle for `dropStaticMut` and `dropStaticShr`:
    overwriting an environment hole `h` (`!h.insideBorrowedValue`, `!h.insideAbs`) with `.bot τ_bot`. -/
theorem dropStaticBor_preserves_baseWF {Ω Ω' : State} {h : Hole} {u : Val} {τ_bot : Ty}
    (hlook : Ω.lookup h = some u)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h (.bot τ_bot) = some Ω') :
    (Ω.AllUniqueAbs → Ω'.AllUniqueAbs) ∧
    (Ω.NoMixedLoans → Ω'.NoMixedLoans) ∧
    (Ω.UniqueSym → Ω'.UniqueSym) ∧
    (Ω.UniqueLoanMut → Ω'.UniqueLoanMut) ∧
    (Ω.UniqueBorrowMut → Ω'.UniqueBorrowMut) ∧
    (Ω.NoStackedLoanShr → Ω'.NoStackedLoanShr) ∧
    (Ω.EnvIsEnvVal → Ω'.EnvIsEnvVal) ∧
    (Ω.SharedLoansTyped → Ω'.SharedLoansTyped) ∧
    (Ω.LoanShrClean → Ω'.LoanShrClean) ∧
    (Ω.UniqueLoanShr → Ω'.UniqueLoanShr) := by
  have huniq := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hnotInAbs
  have hnotInShr := insideSharedValue_false_of_insideBorrowedValue_false hnotInBor
  refine ⟨?_, noMixedLoans_of_hole_to_bot hupd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hall; unfold State.AllUniqueAbs at hall ⊢; rwa [State.abs_map_absId_update hupd]
  · intro hsym σ; rw [atMostOneSym_iff]
    exact ((atMostOneSym_iff.mp (hsym σ)).of_update_le (valStepAdditive_countSym σ) hlook hupd huniq (Nat.zero_le _))
  · intro hlm ℓ; rw [atMostOneLoanMut_iff]
    exact ((atMostOneLoanMut_iff.mp (hlm ℓ)).of_update_le (valStepAdditive_countLoanMut ℓ) hlook hupd huniq (Nat.zero_le _))
  · intro hbm ℓ; rw [atMostOneBorrowMut_iff]
    exact ((atMostOneBorrowMut_iff.mp (hbm ℓ)).of_update_le (valStepAdditive_countBorrowMut ℓ) hlook hupd huniq (Nat.zero_le _))
  · intro hns; exact State.NoStackedLoanShr.of_update hns hupd rfl (Or.inl rfl)
  · intro henv; exact State.EnvIsEnvVal.of_update henv hupd (fun _ => rfl)
  · intro hslt ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref,
      isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq (Or.inl hnotInShr) (Nat.zero_le _),
      hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq (Nat.zero_le _)⟩
  · intro hz
    exact isZeroOf_badLoanShrClean_of_update_le hz hlook hupd huniq (Or.inl hnotInShr) (Nat.zero_le _)
  · intro hu ℓ
    exact (hu ℓ).of_hole_update_le (valHoleAdditive_countLoanShr ℓ) hlook hupd huniq (Nat.zero_le _)

/-- Base `StateWF` preservation bundle for `dropStaticLoanMut`:
    dropping `.loanMut ℓ₀ τ₀` from `A.vals = pre ++ [.loanMut ℓ₀ τ₀] ++ suf`. -/
theorem dropStaticLoanMut_preserves_baseWF {Ω : State} {A : RegionAbs} {ℓ₀ : Loan} {τ₀ : Ty}
    {pre suf : List Val}
    (hA : Ω.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.loanMut ℓ₀ τ₀] ++ suf)
    (huniq : Ω.UniqueAbsAt A.absId) :
    let Ω' := Ω.updateAbsVals A.absId (pre ++ suf)
    (Ω.AllUniqueAbs → Ω'.AllUniqueAbs) ∧
    (Ω.NoMixedLoans → Ω'.NoMixedLoans) ∧
    (Ω.UniqueSym → Ω'.UniqueSym) ∧
    (Ω.UniqueLoanMut → Ω'.UniqueLoanMut) ∧
    (Ω.UniqueBorrowMut → Ω'.UniqueBorrowMut) ∧
    (Ω.NoStackedLoanShr → Ω'.NoStackedLoanShr) ∧
    (Ω.EnvIsEnvVal → Ω'.EnvIsEnvVal) ∧
    (Ω.SharedLoansTyped → Ω'.SharedLoansTyped) ∧
    (Ω.LoanShrClean → Ω'.LoanShrClean) ∧
    (Ω.UniqueLoanShr → Ω'.UniqueLoanShr) := by
  have hsub : ∀ v ∈ pre ++ suf, v ∈ A.vals := fun v hv => by
    rw [hvals]
    rcases List.mem_append.mp hv with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  have hany_sub : ∀ {f : Val → Nat}, State.AnyValTree f (Ω.updateAbsVals A.absId (pre ++ suf)) →
      State.AnyValTree f Ω := by
    rintro f (⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hp⟩)
    · exact Or.inl ⟨id, v, hg, hv⟩
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases heq : (B.absId == A.absId) = Bool.true
      · simp only [heq, ↓reduceIte] at hv
        have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB heq
        subst hBA
        exact Or.inr ⟨B, hB, v, hsub v hv, hp⟩
      · simp only [Bool.not_eq_true] at heq
        simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv
        exact Or.inr ⟨B, hB, v, hv, hp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hall; unfold State.AllUniqueAbs at hall ⊢; rwa [State.abs_map_absId_updateAbsVals]
  · intro hno ℓ hshr
    have hshr_l : Ω.containsLoanShr ℓ :=
      (State.containsLoanShr_iff_anyValTree _ ℓ).mpr (hany_sub ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun hm => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr (hany_sub ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hm))),
      fun hm => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr (hany_sub ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hm)))⟩
  · intro hsym σ; rw [atMostOneSym_iff]
    exact (atMostOneSym_iff.mp (hsym σ)).of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])
  · intro hlm ℓ; rw [atMostOneLoanMut_iff]
    exact (atMostOneLoanMut_iff.mp (hlm ℓ)).of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])
  · intro hbm ℓ; rw [atMostOneBorrowMut_iff]
    exact (atMostOneBorrowMut_iff.mp (hbm ℓ)).of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])
  · intro hns
    exact hns.updateAbsVals A.absId (pre ++ suf) fun v hv =>
      hns.2 A (List.mem_of_find?_eq_some hA) v (hsub v hv)
  · intro henv; exact henv.updateAbsVals _ _
  · intro hslt ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref,
      hzl.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt]),
      hzb.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])⟩
  · intro hz; exact hz.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])
  · intro hu ℓ; exact (hu ℓ).of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt])

/-- Base `StateWF` preservation bundle for `introEmptyAbs`:
    pushing `{ absId := absId, regions := regions, vals := [] }` with `Ω.FreshAbsId absId`. -/
theorem introEmptyAbs_preserves_baseWF {Ω : State} {absId : AbsId} {regions : List RegionVar}
    (hfresh : Ω.FreshAbsId absId) :
    let Ω' := Ω.pushAbs { absId := absId, regions := regions, vals := [] }
    (Ω.AllUniqueAbs → Ω'.AllUniqueAbs) ∧
    (Ω.NoMixedLoans → Ω'.NoMixedLoans) ∧
    (Ω.UniqueSym → Ω'.UniqueSym) ∧
    (Ω.UniqueLoanMut → Ω'.UniqueLoanMut) ∧
    (Ω.UniqueBorrowMut → Ω'.UniqueBorrowMut) ∧
    (Ω.NoStackedLoanShr → Ω'.NoStackedLoanShr) ∧
    (Ω.EnvIsEnvVal → Ω'.EnvIsEnvVal) ∧
    (Ω.SharedLoansTyped → Ω'.SharedLoansTyped) ∧
    (Ω.LoanShrClean → Ω'.LoanShrClean) ∧
    (Ω.UniqueLoanShr → Ω'.UniqueLoanShr) := by
  have hloan_iff : ∀ {f : Val → Nat},
      State.AnyValTree f (Ω.pushAbs { absId := absId, regions := regions, vals := [] }) ↔
        State.AnyValTree f Ω := by
    intro f; constructor
    · rintro (⟨id, v, hg, hv⟩ | ⟨B, hB, v, hv, hp⟩)
      · exact Or.inl ⟨id, v, hg, hv⟩
      · rcases List.mem_append.mp hB with hB | hB
        · exact Or.inr ⟨B, hB, v, hv, hp⟩
        · simp only [List.mem_singleton] at hB; subst hB; cases hv
    · rintro (⟨id, v, hg, hv⟩ | ⟨B, hB, v, hv, hp⟩)
      · exact Or.inl ⟨id, v, hg, hv⟩
      · exact Or.inr ⟨B, List.mem_append_left _ hB, v, hv, hp⟩
  refine ⟨fun h => allUniqueAbs_pushAbs h hfresh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hno ℓ hshr
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (hloan_iff.mp ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun hm => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hloan_iff.mp ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hm))),
      fun hm => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hloan_iff.mp ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hm)))⟩
  · intro hsym σ; rw [atMostOneSym_iff]
    exact (atMostOneSym_iff.mp (hsym σ)).of_pushAbs_zero rfl
  · intro hlm ℓ; rw [atMostOneLoanMut_iff]
    exact (atMostOneLoanMut_iff.mp (hlm ℓ)).of_pushAbs_zero rfl
  · intro hbm ℓ; rw [atMostOneBorrowMut_iff]
    exact (atMostOneBorrowMut_iff.mp (hbm ℓ)).of_pushAbs_zero rfl
  · intro hns; exact hns.pushAbs _ (fun _ h => nomatch h)
  · intro henv; exact henv.pushAbs _
  · intro hslt ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, hzl.of_pushAbs_zero rfl, hzb.of_pushAbs_zero rfl⟩
  · intro hz; exact hz.of_pushAbs_zero rfl
  · intro hu ℓ; exact (hu ℓ).of_pushAbs_zero rfl

/-- Base `StateWF` preservation bundle for `clearStaticAbs`:
    removing an empty abstraction `absId` via `Ω.removeAbs absId`. -/
theorem clearStaticAbs_preserves_baseWF {Ω : State} (absId : AbsId) :
    let Ω' := Ω.removeAbs absId
    (Ω.AllUniqueAbs → Ω'.AllUniqueAbs) ∧
    (Ω.NoMixedLoans → Ω'.NoMixedLoans) ∧
    (Ω.UniqueSym → Ω'.UniqueSym) ∧
    (Ω.UniqueLoanMut → Ω'.UniqueLoanMut) ∧
    (Ω.UniqueBorrowMut → Ω'.UniqueBorrowMut) ∧
    (Ω.NoStackedLoanShr → Ω'.NoStackedLoanShr) ∧
    (Ω.EnvIsEnvVal → Ω'.EnvIsEnvVal) ∧
    (Ω.SharedLoansTyped → Ω'.SharedLoansTyped) ∧
    (Ω.LoanShrClean → Ω'.LoanShrClean) ∧
    (Ω.UniqueLoanShr → Ω'.UniqueLoanShr) := by
  have hany_sub : ∀ {f : Val → Nat}, State.AnyValTree f (Ω.removeAbs absId) → State.AnyValTree f Ω := by
    rintro f (⟨id, v, hg, hv⟩ | ⟨B, hB, v, hv, hp⟩)
    · exact Or.inl ⟨id, v, hg, hv⟩
    · exact Or.inr ⟨B, (List.mem_filter.mp hB).1, v, hv, hp⟩
  refine ⟨fun h => allUniqueAbs_removeAbs h absId, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hno ℓ hshr
    have hshr_l := (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
      (hany_sub ((State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr))
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_l
    exact ⟨fun hm => hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hany_sub ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hm))),
      fun hm => hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hany_sub ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hm)))⟩
  · intro hsym σ; rw [atMostOneSym_iff]; exact (atMostOneSym_iff.mp (hsym σ)).of_removeAbs absId
  · intro hlm ℓ; rw [atMostOneLoanMut_iff]; exact (atMostOneLoanMut_iff.mp (hlm ℓ)).of_removeAbs absId
  · intro hbm ℓ; rw [atMostOneBorrowMut_iff]; exact (atMostOneBorrowMut_iff.mp (hbm ℓ)).of_removeAbs absId
  · intro hns; exact hns.removeAbs absId
  · intro henv; exact henv.removeAbs absId
  · intro hslt ℓ; obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    exact ⟨τ_ref, hzl.of_removeAbs absId, hzb.of_removeAbs absId⟩
  · intro hz; exact hz.of_removeAbs absId
  · intro hu ℓ; exact (hu ℓ).of_removeAbs absId

/-- Base `StateWF` preservation bundle for `ReorgCoreI.freezeStatic`:
    relocating `.loanShr ℓ_s v_plain` out of `.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)` at `h_bor`
    into `A.vals` (replacing `.loanMut ℓ_leak τ`). -/
theorem freezeStatic_preserves_baseWF {Ω Ω₁ : State} {h_bor : Hole} {ℓ_leak ℓ_s : Loan}
    {v_plain : Val} {A : RegionAbs} {τ : Ty} {pre suf : List Val}
    (hlook : Ω.lookup h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)))
    (hnotInBor : h_bor.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_bor.insideAbs = Bool.false)
    (hplainTy : v_plain.hasPlainTy τ = Bool.true)
    (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁)
    (hA : Ω₁.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf)
    (huniq : Ω₁.UniqueAbsAt A.absId) :
    let Ω' := Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)
    (Ω.AllUniqueAbs → Ω'.AllUniqueAbs) ∧
    (Ω.NoMixedLoans → Ω'.NoMixedLoans) ∧
    (Ω.UniqueSym → Ω'.UniqueSym) ∧
    (Ω.UniqueLoanMut → Ω'.UniqueLoanMut) ∧
    (Ω.UniqueBorrowMut → Ω'.UniqueBorrowMut) ∧
    (Ω.NoStackedLoanShr → Ω'.NoStackedLoanShr) ∧
    (Ω.EnvIsEnvVal → Ω'.EnvIsEnvVal) ∧
    (Ω.SharedLoansTyped → Ω'.SharedLoansTyped) ∧
    (Ω.LoanShrClean → Ω'.LoanShrClean) ∧
    (Ω.UniqueLoanShr → Ω'.UniqueLoanShr) := by
  have hplain : v_plain.isPlainVal = Bool.true := Val.isPlainVal_of_hasPlainTy hplainTy
  have hbor_step := dropStaticBor_preserves_baseWF hlook hnotInBor hnotInAbs hupd
  have huniq_h := Hole.uniqueAbsIn_of_insideAbs_false (Ω := Ω) hnotInAbs
  have hsub_old : ∀ v ∈ pre ++ suf, v ∈ A.vals := fun v hv => by
    rw [hvals]
    rcases List.mem_append.mp hv with hp | hs
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hall
    have hall₁ := hbor_step.1 hall
    unfold State.AllUniqueAbs at hall₁ ⊢
    rwa [State.abs_map_absId_updateAbsVals]
  · intro hno ℓ hshr
    have hzp := val_treeSum_zero_of_isPlainVal hplain ℓ
    have hany_lm : ∀ {f : Val → Nat}, (Val.loanShr ℓ_s v_plain).treeSum f = 0 →
        State.AnyValTree f (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)) →
        State.AnyValTree f Ω₁ := by
      rintro f hzf (⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hp⟩)
      · exact Or.inl ⟨id, v, hg, hv⟩
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases heq : (B.absId == A.absId) = Bool.true
        · simp only [heq, ↓reduceIte] at hv
          have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB heq
          subst hBA
          rcases List.mem_append.mp hv with hpre | hsuf
          · rcases List.mem_append.mp hpre with hp₀ | hmid
            · exact Or.inr ⟨B, hB, v, hsub_old v (List.mem_append_left _ hp₀), hp⟩
            · simp only [List.mem_singleton] at hmid; subst hmid; rw [hzf] at hp; omega
          · exact Or.inr ⟨B, hB, v, hsub_old v (List.mem_append_right _ hsuf), hp⟩
        · simp only [Bool.not_eq_true] at heq
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv
          exact Or.inr ⟨B, hB, v, hv, hp⟩
    have hshr_Ω : Ω.containsLoanShr ℓ := by
      have habs_eq := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
      rcases (State.containsLoanShr_iff_anyValTree _ ℓ).mp hshr with
        ⟨id, v, hg, hv⟩ | ⟨B', hB', v, hv, hp⟩
      · exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
          (State.anyValTree_subset_of_step (Ω_r := Ω₁)
            ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
            (Or.inl ⟨id, v, hg, hv⟩)
            (Or.inl ⟨h_bor, .bot (.refMut 0 v_plain.ty), hupd, rfl⟩))
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        have hB_Ω : B ∈ Ω.abs := habs_eq ▸ hB
        by_cases heq : (B.absId == A.absId) = Bool.true
        · simp only [heq, ↓reduceIte] at hv
          have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB heq
          subst hBA
          rcases List.mem_append.mp hv with hpre | hsuf
          · rcases List.mem_append.mp hpre with hp₀ | hmid
            · exact Or.inr ⟨B, hB_Ω, List.any_eq_true.mpr
                ⟨v, hsub_old v (List.mem_append_left _ hp₀),
                 (Val.containsLoanShr_iff_treeSum_pos ℓ v).mpr hp⟩⟩
            · simp only [List.mem_singleton] at hmid; subst hmid
              exact (State.containsLoanShr_iff_anyValTree _ ℓ).mpr
                (State.AnyValTree.of_lookup hlook (by simpa [Val.treeSum, fLoanShr] using hp))
          · exact Or.inr ⟨B, hB_Ω, List.any_eq_true.mpr
              ⟨v, hsub_old v (List.mem_append_right _ hsuf),
               (Val.containsLoanShr_iff_treeSum_pos ℓ v).mpr hp⟩⟩
        · simp only [Bool.not_eq_true] at heq
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at hv
          exact Or.inr ⟨B, hB_Ω, List.any_eq_true.mpr
            ⟨v, hv, (Val.containsLoanShr_iff_treeSum_pos ℓ v).mpr hp⟩⟩
    obtain ⟨hlm, hbm⟩ := hno ℓ hshr_Ω
    have hlm₁ : ¬ Ω₁.containsLoanMut ℓ := fun hm =>
      hlm ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step
          ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hm)
          (Or.inl ⟨h_bor, .bot (.refMut 0 v_plain.ty), hupd, rfl⟩)))
    have hbm₁ : ¬ Ω₁.containsBorrowMut ℓ := fun hm =>
      hbm ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (State.anyValTree_subset_of_step
          ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
          ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hm)
          (Or.inl ⟨h_bor, .bot (.refMut 0 v_plain.ty), hupd, rfl⟩)))
    exact ⟨fun hm => hlm₁ ((State.containsLoanMut_iff_anyValTree _ ℓ).mpr
        (hany_lm (by simp [Val.treeSum, fLoanMut, hzp.2.1])
          ((State.containsLoanMut_iff_anyValTree _ ℓ).mp hm))),
      fun hm => hbm₁ ((State.containsBorrowMut_iff_anyValTree _ ℓ).mpr
        (hany_lm (by simp [Val.treeSum, fBorMut, hzp.2.2.1])
          ((State.containsBorrowMut_iff_anyValTree _ ℓ).mp hm)))⟩
  · intro hsym σ; rw [atMostOneSym_iff]
    exact AtMostOneOf.of_env_hole_to_absVals (valStepAdditive_countSym σ).toHoleAdditive
      (atMostOneSym_iff.mp (hsym σ)) hlook hnotInAbs hupd rfl hA huniq hvals
      (by simp [Val.countSym])
  · intro hlm ℓ; rw [atMostOneLoanMut_iff]
    have h₁ := atMostOneLoanMut_iff.mp (hbor_step.2.2.2.1 hlm ℓ)
    have hzp := (val_treeSum_zero_of_isPlainVal hplain ℓ).2.2.2.1
    exact h₁.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt, Val.countLoanMut, hzp])
  · intro hbm ℓ; rw [atMostOneBorrowMut_iff]
    have h₁ := atMostOneBorrowMut_iff.mp (hbor_step.2.2.2.2.1 hbm ℓ)
    have hzp := (val_treeSum_zero_of_isPlainVal hplain ℓ).2.2.2.2.1
    exact h₁.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt, Val.countBorrowMut, hzp])
  · intro hns
    have hns₁ := hbor_step.2.2.2.2.2.1 hns
    refine hns₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf) fun v hv => ?_
    rcases List.mem_append.mp hv with hpre | hsuf
    · rcases List.mem_append.mp hpre with hp | hmid
      · exact hns₁.2 A (List.mem_of_find?_eq_some hA) v (hsub_old v (List.mem_append_left _ hp))
      · simp only [List.mem_singleton] at hmid; subst hmid
        have hns_p := (val_treeSum_zero_of_isPlainVal hplain 0).2.2.2.2.2.2.2.2
        have hno_out : v_plain.outerLoanShr?.isNone = Bool.true := by
          cases v_plain <;> simp_all [Val.isPlainVal, Val.outerLoanShr?]
        simp [Val.noStackedLoanShr, hno_out, hns_p]
    · exact hns₁.2 A (List.mem_of_find?_eq_some hA) v (hsub_old v (List.mem_append_right _ hsuf))
  · intro henv; exact (hbor_step.2.2.2.2.2.2.1 henv).updateAbsVals _ _
  · intro hslt ℓ
    obtain ⟨τ_ref, hzl, hzb⟩ := hslt ℓ
    have hvl : (Val.loanShr ℓ_s v_plain).badLoanShrTy ℓ τ_ref = 0 := by
      have hbm_z : (Val.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)).badLoanShrTy ℓ τ_ref = 0 :=
        Classical.byContradiction fun hnz =>
          not_isZeroOf_badLoanShrTy_of_lookup_pos hlook huniq_h (by omega) hzl
      exact hbm_z
    have hvb : (Val.loanShr ℓ_s v_plain).badBorrowShrResTy ℓ τ_ref = 0 := by
      have hbm_z : (Val.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)).badBorrowShrResTy ℓ τ_ref = 0 :=
        Classical.byContradiction fun hnz =>
          IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook huniq_h (by omega) hzb
      exact hbm_z
    have hnotInShr := insideSharedValue_false_of_insideBorrowedValue_false hnotInBor
    have hzl₁ := isZeroOf_badLoanShrTy_of_update_le hzl hlook hupd huniq_h (Or.inl hnotInShr) (Nat.zero_le _)
    have hzb₁ := hzb.of_hole_update_le (valHoleAdditive_badBorrowShrResTy ℓ τ_ref) hlook hupd huniq_h (Nat.zero_le _)
    exact ⟨τ_ref,
      hzl₁.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt, hvl]),
      hzb₁.of_updateAbsVals_le hA huniq (by simp [hvals, listSumCnt, hvb])⟩
  · intro hz
    have hz₁ := hbor_step.2.2.2.2.2.2.2.2.1 hz
    have hzp := val_treeSum_zero_of_isPlainVal hplain 0
    exact hz₁.of_updateAbsVals_le hA huniq
      (by simp [hvals, listSumCnt, Val.badLoanShrClean, hzp.2.2.2.2.2.2.1, hzp.2.2.2.2.2.2.2.1])
  · intro hu ℓ
    exact AtMostOneOf.of_env_hole_to_absVals (valHoleAdditive_countLoanShr ℓ)
      (hu ℓ) hlook hnotInAbs hupd rfl hA huniq hvals
      (by simp [Val.countLoanShr])

end LeanDev.LLBCSharp
