/-
  LLBC# — `'static` Region Abstraction Well-Formedness (`State.StaticRegionsWF`),
  `InitExtern*` Shape Lemmas, Full `StaticRegionsWF` Preservation, and W3 Helpers
  ===============================================================================

  Top-level `StateWF` companion module (importing `StateWF.DagWF`) proving:
  1. Value substitution & `State.StaticRegionsWF` structural and `ValSubholeUpdate`
     hole-update preservation helpers;
  2. `InitExtern{,List,Nested,NestedList,Dag,DagList}` `'static`-region shape lemmas;
  3. Initialization and preservation of `State.StaticRegionsWF` across `ToAbs*`,
     `MergeAbs*`, `InitSym{,Dag}`, `FinalSym{,Dag}`, `InstSig{,Dag}`, `EvalOp`,
     `EvalArgs`, `EvalRval`, `ReleaseAbs*`, `ReorgCoreI`/`ReorgITreeM`,
     `StateRelCoreI`/`StateRelITree`, and `SymEvalStmtITree`;
  4. Standalone `PendingProjWF`, `findSharedLoanVal?`, and `FunDecl.regionsStaticWF`
     helper lemmas for Wave 3 (`IrisWP`).
-/
import LeanDev.LLBCSharp.StateWF.DagWF

namespace LeanDev.LLBCSharp

/-! ## 1. Value Substitution & `State.StaticRegionsWF` Structural / Hole-Update Helpers -/

@[simp] theorem Val.isPlainVal_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).isPlainVal = v.isPlainVal := by
  induction v <;> simp_all [Val.substLoan, Val.isPlainVal]

@[simp] theorem Val.isStaticShrPayload_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).isStaticShrPayload = v.isStaticShrPayload := by
  induction v <;> simp_all [Val.substLoan, Val.isStaticShrPayload, Val.outerLoanShr?_isNone_substLoan]

@[simp] theorem Val.isStaticAbsVal_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).isStaticAbsVal = v.isStaticAbsVal := by
  cases v <;> simp [Val.substLoan, Val.isStaticAbsVal, Val.outerLoanShr?_isNone_substLoan]

@[simp] theorem Val.isPlainVal_substSymB (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).isPlainVal = v.isPlainVal := by
  induction v <;> simp_all [Val.substSymB, Val.isPlainVal]

@[simp] theorem Val.isStaticShrPayload_substSymB (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).isStaticShrPayload = v.isStaticShrPayload := by
  induction v <;> simp_all [Val.substSymB, Val.isStaticShrPayload]

@[simp] theorem Val.isStaticAbsVal_substSymB (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).isStaticAbsVal = v.isStaticAbsVal := by
  cases v <;> simp [Val.substSymB, Val.isStaticAbsVal]

theorem Val.isPlainVal_substSym (σ : SymId) {w v : Val}
    (hw : w.isPlainVal = Bool.true) (hv : v.isPlainVal = Bool.true) :
    (Val.substSym σ w v).isPlainVal = Bool.true := by
  induction v with
  | sym σ' τ' => simp only [Val.substSym]; split <;> assumption
  | lit _ | rawPtr _ _ _ => rfl
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | symB _ _ | ignored _ => simp [Val.isPlainVal] at hv
  | left u τ ih | right u τ ih => exact ih hv
  | pair u₀ u₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hv
    simp [Val.substSym, Val.isPlainVal, ih₀ hv.1, ih₁ hv.2]

theorem Val.outerLoanShr?_isNone_substSym (σ : SymId) {w v : Val}
    (hw : w.isPlainVal = Bool.true) (hv : v.outerLoanShr?.isNone = Bool.true) :
    (Val.substSym σ w v).outerLoanShr?.isNone = Bool.true := by
  cases v with
  | sym _ _ | symB _ _ =>
    dsimp only [Val.substSym]; split
    · exact Val.outerLoanShr?_isNone_of_isPlainVal hw
    · rfl
  | loanShr _ _ => simp [Val.outerLoanShr?] at hv
  | _ => rfl

theorem Val.isStaticShrPayload_substSym (σ : SymId) {w v : Val}
    (hw : w.isPlainVal = Bool.true) (hv : v.isStaticShrPayload = Bool.true) :
    (Val.substSym σ w v).isStaticShrPayload = Bool.true := by
  induction v with
  | sym _ _ =>
    dsimp only [Val.substSym]; split
    · exact Val.isStaticShrPayload_of_isPlainVal hw
    · rfl
  | lit _ | rawPtr _ _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih hv
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isStaticShrPayload, Bool.and_eq_true] at hv
    simp [Val.substSym, Val.isStaticShrPayload, ih₀ hv.1, ih₁ hv.2]
  | loanShr _ _ ih =>
    simp only [Val.isStaticShrPayload, Bool.and_eq_true] at hv
    simp [Val.substSym, Val.isStaticShrPayload,
      Val.outerLoanShr?_isNone_substSym σ hw hv.1, ih hv.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [Val.isStaticShrPayload] at hv

theorem Val.isStaticAbsVal_substSym (σ : SymId) {w v : Val}
    (hw : w.isPlainVal = Bool.true) (hv : v.isStaticAbsVal = Bool.true) :
    (Val.substSym σ w v).isStaticAbsVal = Bool.true := by
  cases v with
  | loanMut _ _ => exact hv
  | loanShr _ _ =>
    simp only [Val.isStaticAbsVal, Bool.and_eq_true] at hv
    simp [Val.substSym, Val.isStaticAbsVal,
      Val.outerLoanShr?_isNone_substSym σ hw hv.1, Val.isStaticShrPayload_substSym σ hw hv.2]
  | _ => simp [Val.isStaticAbsVal] at hv

theorem SharedReborrowVal.isPlainVal_of_isPlainVal {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (hp : v.isPlainVal = Bool.true) :
    v_k.isPlainVal = Bool.true ∧ v_f.isPlainVal = Bool.true := by
  induction hpart with
  | lit _ | rawPtr _ _ _ => exact ⟨rfl, rfl⟩
  | sym hplain _ _ _ => exact ⟨hplain, rfl⟩
  | borrowShr _ _ | loanShr_keep _ _ | loanShr_fresh _ _
  | loanShr_split_keep _ _ | loanShr_split_fresh _ _ => simp [Val.isPlainVal] at hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    exact ⟨by simp [Val.isPlainVal, (ih₁ hp.1).1, (ih₂ hp.2).1],
      by simp [Val.isPlainVal, (ih₁ hp.1).2, (ih₂ hp.2).2]⟩

private theorem sharedReborrowVal_isStaticShrPayload_core {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (hp : v.isStaticShrPayload = Bool.true) :
    v_k.isStaticShrPayload = Bool.true ∧ v_f.isStaticShrPayload = Bool.true := by
  induction hpart with
  | lit _ | rawPtr _ _ _ => exact ⟨rfl, rfl⟩
  | sym hplain _ _ _ => exact ⟨Val.isStaticShrPayload_of_isPlainVal hplain, rfl⟩
  | borrowShr _ _ => simp [Val.isStaticShrPayload] at hp
  | left _ _ ih | right _ _ ih => exact ih hp
  | pair _ _ _ ih₁ ih₂ =>
    simp only [Val.isStaticShrPayload, Bool.and_eq_true] at hp
    exact ⟨by simp [Val.isStaticShrPayload, (ih₁ hp.1).1, (ih₂ hp.2).1],
      by simp [Val.isStaticShrPayload, (ih₁ hp.1).2, (ih₂ hp.2).2]⟩
  | loanShr_keep hinner ih =>
    simp only [Val.isStaticShrPayload, Bool.and_eq_true] at hp
    have ho := (hinner.outerLoanShr?_isNone_of_isNone (Val.noStackedLoanShr_of_isStaticShrPayload hp.2)).1 hp.1
    exact ⟨by simp [Val.isStaticShrPayload, ho.1, (ih hp.2).1], (ih hp.2).2⟩
  | loanShr_fresh hinner ih =>
    simp only [Val.isStaticShrPayload, Bool.and_eq_true] at hp
    have ho := (hinner.outerLoanShr?_isNone_of_isNone (Val.noStackedLoanShr_of_isStaticShrPayload hp.2)).1 hp.1
    exact ⟨(ih hp.2).1, by simp [Val.isStaticShrPayload, ho.2, (ih hp.2).2]⟩
  | loanShr_split_keep hinner ih | loanShr_split_fresh hinner ih =>
    simp only [Val.isStaticShrPayload, Bool.and_eq_true] at hp
    have ho := (hinner.outerLoanShr?_isNone_of_isNone (Val.noStackedLoanShr_of_isStaticShrPayload hp.2)).1 hp.1
    exact ⟨by simp [Val.isStaticShrPayload, ho.1, (ih hp.2).1],
      by simp [Val.isStaticShrPayload, ho.2, (ih hp.2).2]⟩

theorem SharedReborrowVal.isStaticShrPayload_of_isStaticShrPayload {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)}
    (hpart : SharedReborrowVal Ω v v_k v_f splits) (hp : v.isStaticShrPayload = Bool.true) :
    (v.outerLoanShr?.isNone = Bool.true →
      v_k.outerLoanShr?.isNone = Bool.true ∧ v_f.outerLoanShr?.isNone = Bool.true) ∧
    v_k.isStaticShrPayload = Bool.true ∧ v_f.isStaticShrPayload = Bool.true :=
  ⟨(hpart.outerLoanShr?_isNone_of_isNone (Val.noStackedLoanShr_of_isStaticShrPayload hp)).1,
   sharedReborrowVal_isStaticShrPayload_core hpart hp⟩

theorem State.StaticRegionsWF.empty : State.empty.StaticRegionsWF := fun _ hA => nomatch hA
theorem State.StaticRegionsWF.set {Ω : State} (hwf : Ω.StaticRegionsWF) (id : Ident) (v : Val) :
    (Ω.set id v).StaticRegionsWF := hwf
theorem State.StaticRegionsWF.erase {Ω : State} (hwf : Ω.StaticRegionsWF) (id : Ident) :
    (Ω.erase id).StaticRegionsWF := hwf
theorem State.StaticRegionsWF.removeAbs {Ω : State} (hwf : Ω.StaticRegionsWF) (absId : AbsId) :
    (Ω.removeAbs absId).StaticRegionsWF := fun A hA hc => hwf A (List.mem_filter.mp hA).1 hc

theorem State.StaticRegionsWF.pushAbs {Ω : State} (hwf : Ω.StaticRegionsWF) {A : RegionAbs}
    (hA : A.regions.contains staticRegion = Bool.true → A.isStatic = Bool.true ∧ A.staticWF = Bool.true) :
    (Ω.pushAbs A).StaticRegionsWF := by
  intro B hB hc; rcases List.mem_append.mp hB with hB | hB
  · exact hwf B hB hc
  · rw [List.mem_singleton.mp hB] at hc ⊢; exact hA hc

theorem State.StaticRegionsWF.pushAbs_nonStatic {Ω : State} (hwf : Ω.StaticRegionsWF)
    {A : RegionAbs} (hnc : A.regions.contains staticRegion = Bool.false) :
    (Ω.pushAbs A).StaticRegionsWF :=
  hwf.pushAbs (fun hc => by rw [hnc] at hc; cases hc)

theorem State.StaticRegionsWF.pushAbsList {Ω : State} (hwf : Ω.StaticRegionsWF) {As : List RegionAbs}
    (hAs : ∀ A ∈ As, A.regions.contains staticRegion = Bool.true → A.isStatic = Bool.true ∧ A.staticWF = Bool.true) :
    (Ω.pushAbsList As).StaticRegionsWF := by
  intro B hB hc; rcases List.mem_append.mp hB with hB | hB
  · exact hwf B hB hc
  · exact hAs B hB hc

theorem State.StaticRegionsWF.removeWaitsOnAll {Ω : State} (hwf : Ω.StaticRegionsWF)
    (aid : AbsId) : (Ω.removeWaitsOnAll aid).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
  obtain ⟨his, hst⟩ := hwf A hA hc; obtain ⟨hp, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff A).mp hst
  exact ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨hp, by simp [RegionAbs.removeWaitsOn, hw], he, hn, hv⟩⟩

theorem State.StaticRegionsWF.rewriteWaitsOnAll {Ω : State} (hwf : Ω.StaticRegionsWF)
    (a_new a_old : AbsId) : (Ω.rewriteWaitsOnAll a_new a_old).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
  obtain ⟨his, hst⟩ := hwf A hA hc; obtain ⟨hp, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff A).mp hst
  exact ⟨his, (RegionAbs.staticWF_iff _).mpr
    ⟨hp, by simp [RegionAbs.rewriteWaitsOn, hw], by simp [RegionAbs.rewriteWaitsOn, he], hn, hv⟩⟩

theorem State.StaticRegionsWF.updateAbsVals {Ω : State} (hwf : Ω.StaticRegionsWF)
    {absId : AbsId} {vals : List Val}
    (hvals : ∀ B ∈ Ω.abs, (B.absId == absId) = Bool.true →
      B.regions.contains staticRegion = Bool.true → ∀ v ∈ vals, v.isStaticAbsVal = Bool.true) :
    (Ω.updateAbsVals absId vals).StaticRegionsWF := by
  intro B' hB' hc; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
  by_cases heq : (B.absId == absId) = Bool.true
  · simp only [heq, ↓reduceIte] at hc ⊢
    obtain ⟨his, hst⟩ := hwf B hB hc; obtain ⟨hp, hw, he, hn, _⟩ := (RegionAbs.staticWF_iff B).mp hst
    exact ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨hp, hw, he, hn, hvals B hB heq hc⟩⟩
  · simp only [Bool.not_eq_true] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact hwf B hB hc

theorem State.StaticRegionsWF.updateAbsVals_sublist {Ω : State} (hwf : Ω.StaticRegionsWF)
    {A : RegionAbs} {vals : List Val}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId) (hsub : ∀ v ∈ vals, v ∈ A.vals) :
    (Ω.updateAbsVals A.absId vals).StaticRegionsWF := by
  refine hwf.updateAbsVals fun B hB heq hc v hv => ?_
  have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB heq; subst hBA
  exact ((RegionAbs.staticWF_iff B).mp (hwf B hB hc).2).2.2.2.2 v (hsub v hv)

theorem State.StaticRegionsWF.updateAbsProjs_of_nonStatic {Ω : State} (hwf : Ω.StaticRegionsWF)
    {absId : AbsId} {A : RegionAbs} {projs : List AbsProj}
    (hA : Ω.findAbs? absId = some A) (huniq : Ω.UniqueAbsAt absId)
    (hprojs : A.regions.contains staticRegion = Bool.true → projs = []) :
    (Ω.updateAbsProjs absId projs).StaticRegionsWF := by
  intro B' hB' hc; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
  by_cases heq : (B.absId == absId) = Bool.true
  · simp only [heq, ↓reduceIte] at hc ⊢
    have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB heq; subst hBA
    obtain ⟨his, hst⟩ := hwf B hB hc; obtain ⟨_, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff B).mp hst
    exact ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨hprojs hc, hw, he, hn, hv⟩⟩
  · simp only [Bool.not_eq_true] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact hwf B hB hc

theorem State.StaticRegionsWF.updateAbs_of_nonStatic {Ω : State} (hwf : Ω.StaticRegionsWF)
    {absId : AbsId} {A : RegionAbs} {vals : List Val} {projs : List AbsProj}
    (hA : Ω.findAbs? absId = some A) (huniq : Ω.UniqueAbsAt absId)
    (hnc : A.regions.contains staticRegion = Bool.false) :
    (Ω.updateAbs absId vals projs).StaticRegionsWF := by
  intro B' hB' hc; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
  by_cases heq : (B.absId == absId) = Bool.true
  · simp only [heq, ↓reduceIte] at hc
    have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB heq; subst hBA; rw [hnc] at hc; cases hc
  · simp only [Bool.not_eq_true] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact hwf B hB hc

theorem State.StaticRegionsWF.updateAbsNoPureShr_of_nonStatic {Ω : State} (hwf : Ω.StaticRegionsWF)
    {absId : AbsId} {A : RegionAbs} {b : Bool}
    (hA : Ω.findAbs? absId = some A) (huniq : Ω.UniqueAbsAt absId)
    (hnc : A.regions.contains staticRegion = Bool.false) :
    (Ω.updateAbsNoPureShr absId b).StaticRegionsWF := by
  intro B' hB' hc; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
  by_cases heq : (B.absId == absId) = Bool.true
  · simp only [heq, ↓reduceIte] at hc
    have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB heq; subst hBA; rw [hnc] at hc; cases hc
  · simp only [Bool.not_eq_true] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact hwf B hB hc

theorem State.StaticRegionsWF.substLoan {Ω : State} (hwf : Ω.StaticRegionsWF)
    (ℓ_new ℓ_old : Loan) : (Ω.substLoan ℓ_new ℓ_old).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
  obtain ⟨his, hst⟩ := hwf A hA hc; obtain ⟨hp, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff A).mp hst
  refine ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨by simp [RegionAbs.substLoan, hp], hw, he, hn, ?_⟩⟩
  intro v' hv'; obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hv'
  rw [Val.isStaticAbsVal_substLoan]; exact hv v hv_mem

theorem State.StaticRegionsWF.substSymB {Ω : State} (hwf : Ω.StaticRegionsWF)
    (σ_new σ_old : SymId) : (Ω.substSymB σ_new σ_old).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
  obtain ⟨his, hst⟩ := hwf A hA hc; obtain ⟨hp, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff A).mp hst
  refine ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨by simp [RegionAbs.substSymB, hp], hw, he, hn, ?_⟩⟩
  intro v' hv'; obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hv'
  rw [Val.isStaticAbsVal_substSymB]; exact hv v hv_mem

theorem State.StaticRegionsWF.substSym {Ω : State} (hwf : Ω.StaticRegionsWF)
    (σ : SymId) {w : Val} (hw_plain : w.isPlainVal = Bool.true) :
    (Ω.substSym σ w).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
  obtain ⟨his, hst⟩ := hwf A hA hc; obtain ⟨hp, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff A).mp hst
  refine ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨hp, hw, he, hn, ?_⟩⟩
  intro v' hv'; obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hv'
  exact Val.isStaticAbsVal_substSym σ hw_plain (hv v hv_mem)

theorem State.StaticRegionsWF.resolvePendingLoanProjs {Ω : State} (hwf : Ω.StaticRegionsWF)
    (ℓ : Loan) (σ_new : SymId) : (Ω.resolvePendingLoanProjs ℓ σ_new).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
  obtain ⟨his, hst⟩ := hwf A hA hc; obtain ⟨hp, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff A).mp hst
  exact ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨by simp [hp], hw, he, hn, hv⟩⟩

theorem State.StaticRegionsWF.expandSymPairProjs {Ω : State} (hwf : Ω.StaticRegionsWF)
    (σ σ₀ σ₁ : SymId) (τ₀ τ₁ : Ty) : (Ω.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
  obtain ⟨his, hst⟩ := hwf A hA hc; obtain ⟨hp, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff A).mp hst
  exact ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨by simp [RegionAbs.expandSymPair, hp], hw, he, hn, hv⟩⟩

theorem State.StaticRegionsWF.expandSymSumLeftProjs {Ω : State} (hwf : Ω.StaticRegionsWF)
    (σ σ₀ : SymId) (τ₀ : Ty) : (Ω.expandSymSumLeftProjs σ σ₀ τ₀).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
  obtain ⟨his, hst⟩ := hwf A hA hc; obtain ⟨hp, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff A).mp hst
  exact ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨by simp [RegionAbs.expandSymSumLeft, hp], hw, he, hn, hv⟩⟩

theorem State.StaticRegionsWF.expandSymSumRightProjs {Ω : State} (hwf : Ω.StaticRegionsWF)
    (σ σ₁ : SymId) (τ₁ : Ty) : (Ω.expandSymSumRightProjs σ σ₁ τ₁).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
  obtain ⟨his, hst⟩ := hwf A hA hc; obtain ⟨hp, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff A).mp hst
  exact ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨by simp [RegionAbs.expandSymSumRight, hp], hw, he, hn, hv⟩⟩

theorem State.StaticRegionsWF.expandSymRefProjs {Ω : State} (hwf : Ω.StaticRegionsWF)
    {ownerId : AbsId} {A_owner : RegionAbs}
    (howner : Ω.findAbs? ownerId = some A_owner) (huniqOwner : Ω.UniqueAbsAt ownerId)
    (hprojs_ne : A_owner.projs ≠ []) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) :
    (Ω.expandSymRefProjs ownerId ℓ σ σ₀ r τ₀).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, hEq⟩ := List.mem_map.mp hB
  by_cases heq : (A.absId == ownerId) = Bool.true
  · have hAA := State.eq_of_findAbs?_of_uniqueAbsAt howner huniqOwner hA heq; subst hAA
    simp only [heq, ↓reduceIte] at hEq; subst hEq
    have hnc := (hwf.not_isStatic_of_projs_ne_nil hA hprojs_ne).2
    rw [show ({ (A.expandSymRef σ σ₀ r τ₀) with vals := _ } : RegionAbs).regions = A.regions from rfl, hnc] at hc
    cases hc
  · simp only [Bool.not_eq_true] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq
    obtain ⟨his, hst⟩ := hwf A hA hc; obtain ⟨hp, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff A).mp hst
    exact ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨by simp [RegionAbs.expandSymRef, hp], hw, he, hn, hv⟩⟩

theorem State.StaticRegionsWF.expandSymRefMutNestedProjs {Ω : State} (hwf : Ω.StaticRegionsWF)
    {ownerId : AbsId} {A_owner : RegionAbs}
    (howner : Ω.findAbs? ownerId = some A_owner) (huniqOwner : Ω.UniqueAbsAt ownerId)
    (hprojs_ne : A_owner.projs ≠ []) (ℓ : Loan) (σ σ₀ : SymId) (r : RegionVar) (τ₀ : Ty) :
    (Ω.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, hEq⟩ := List.mem_map.mp hB
  by_cases heq : (A.absId == ownerId) = Bool.true
  · have hAA := State.eq_of_findAbs?_of_uniqueAbsAt howner huniqOwner hA heq; subst hAA
    simp only [heq, ↓reduceIte] at hEq; subst hEq
    rw [(hwf.not_isStatic_of_projs_ne_nil hA hprojs_ne).2] at hc; cases hc
  · simp only [Bool.not_eq_true] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte] at hEq; subst hEq
    obtain ⟨his, hst⟩ := hwf A hA hc; obtain ⟨hp, hw, he, hn, hv⟩ := (RegionAbs.staticWF_iff A).mp hst
    exact ⟨his, (RegionAbs.staticWF_iff _).mpr ⟨by simp [hp], hw, he, hn, hv⟩⟩

theorem State.StaticRegionsWF.updateAbsListMulti {Ω : State} (hwf : Ω.StaticRegionsWF)
    {targets : List SplitPendingTarget} {v_gb : Val} {τ_in : Ty}
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω.findAbs? t.pipeId = some A_pipe ∧ Ω.UniqueAbsAt t.pipeId ∧ A_pipe.projs ≠ []) :
    (updateAbsListMulti Ω targets v_gb τ_in).StaticRegionsWF := by
  intro B hB hc; obtain ⟨A, hA, hEq⟩ := List.mem_map.mp hB
  cases hf : targets.find? (fun t => t.pipeId == A.absId) with
  | none => simp only [hf] at hEq; subst hEq; exact hwf A hA hc
  | some t =>
    simp only [hf] at hEq; subst hEq
    have ht_beq : (A.absId == t.pipeId) = Bool.true :=
      beq_iff_eq.mpr (eq_of_beq (List.find?_some (p := fun t : SplitPendingTarget => t.pipeId == A.absId) hf)).symm
    obtain ⟨A_pipe, hfind, huniq, hpne⟩ := hpipes t (List.mem_of_find?_eq_some hf)
    have hAA := State.eq_of_findAbs?_of_uniqueAbsAt hfind huniq hA ht_beq; subst hAA
    dsimp only at hc; rw [(hwf.not_isStatic_of_projs_ne_nil hA hpne).2] at hc; cases hc

/-- Top-down witness that `u` is looked up at a sub-hole of `vr` and replacing `u` by `w` yields `vr'`. -/
inductive ValSubholeUpdate : Val → Val → Val → Val → Prop where
  | here (u w : Val) : ValSubholeUpdate u w u w
  | fst {a a' b u w : Val} (h : ValSubholeUpdate a a' u w) : ValSubholeUpdate (.pair a b) (.pair a' b) u w
  | snd {a b b' u w : Val} (h : ValSubholeUpdate b b' u w) : ValSubholeUpdate (.pair a b) (.pair a b') u w
  | left {a a' u w : Val} {τ : Ty} (h : ValSubholeUpdate a a' u w) : ValSubholeUpdate (.left a τ) (.left a' τ) u w
  | right {a a' u w : Val} {τ : Ty} (h : ValSubholeUpdate a a' u w) : ValSubholeUpdate (.right a τ) (.right a' τ) u w
  | borrowMut {a a' u w : Val} {ℓ : Loan} (h : ValSubholeUpdate a a' u w) :
      ValSubholeUpdate (.borrowMut ℓ a) (.borrowMut ℓ a') u w
  | loanShr {a a' u w : Val} {ℓ : Loan} (h : ValSubholeUpdate a a' u w) :
      ValSubholeUpdate (.loanShr ℓ a) (.loanShr ℓ a') u w

theorem ValSubholeUpdate.trans {vr vr' mid mid' u w : Val}
    (h₁ : ValSubholeUpdate vr vr' mid mid') (h₂ : ValSubholeUpdate mid mid' u w) :
    ValSubholeUpdate vr vr' u w := by
  induction h₁ with
  | here => exact h₂
  | fst _ ih => exact .fst (ih h₂)
  | snd _ ih => exact .snd (ih h₂)
  | left _ ih => exact .left (ih h₂)
  | right _ ih => exact .right (ih h₂)
  | borrowMut _ ih => exact .borrowMut (ih h₂)
  | loanShr _ ih => exact .loanShr (ih h₂)

theorem ValSubholeUpdate.isPlainVal_spec {vp vp' u w : Val}
    (h : ValSubholeUpdate vp vp' u w) (hvp : vp.isPlainVal = Bool.true) :
    u.isPlainVal = Bool.true ∧ (w.isPlainVal = Bool.true → vp'.isPlainVal = Bool.true) := by
  induction h with
  | here => exact ⟨hvp, fun hw => hw⟩
  | fst _ ih =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hvp
    exact ⟨(ih hvp.1).1, fun hw => by simp [Val.isPlainVal, (ih hvp.1).2 hw, hvp.2]⟩
  | snd _ ih =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hvp
    exact ⟨(ih hvp.2).1, fun hw => by simp [Val.isPlainVal, hvp.1, (ih hvp.2).2 hw]⟩
  | left _ ih | right _ ih => exact ih hvp
  | borrowMut _ _ | loanShr _ _ => simp [Val.isPlainVal] at hvp

theorem ValSubholeUpdate.isStaticShrPayload_spec {vp vp' u w : Val}
    (h : ValSubholeUpdate vp vp' u w) (hvp : vp.isStaticShrPayload = Bool.true) :
    u.isStaticShrPayload = Bool.true ∧
    ((w.isStaticShrPayload = Bool.true ∧
      (u.outerLoanShr?.isNone = Bool.true → w.outerLoanShr?.isNone = Bool.true)) →
      vp'.isStaticShrPayload = Bool.true ∧
      (vp.outerLoanShr?.isNone = Bool.true → vp'.outerLoanShr?.isNone = Bool.true)) := by
  induction h with
  | here => exact ⟨hvp, id⟩
  | fst _ ih =>
    simp only [Val.isStaticShrPayload, Bool.and_eq_true] at hvp
    exact ⟨(ih hvp.1).1, fun hr => ⟨by simp [Val.isStaticShrPayload, ((ih hvp.1).2 hr).1, hvp.2], fun _ => rfl⟩⟩
  | snd _ ih =>
    simp only [Val.isStaticShrPayload, Bool.and_eq_true] at hvp
    exact ⟨(ih hvp.2).1, fun hr => ⟨by simp [Val.isStaticShrPayload, hvp.1, ((ih hvp.2).2 hr).1], fun _ => rfl⟩⟩
  | left _ ih | right _ ih =>
    exact ⟨(ih hvp).1, fun hr => ⟨((ih hvp).2 hr).1, fun _ => rfl⟩⟩
  | borrowMut _ _ => simp [Val.isStaticShrPayload] at hvp
  | loanShr _ ih =>
    simp only [Val.isStaticShrPayload, Bool.and_eq_true] at hvp
    exact ⟨(ih hvp.2).1, fun hr =>
      ⟨by simp [Val.isStaticShrPayload, ((ih hvp.2).2 hr).2 hvp.1, ((ih hvp.2).2 hr).1],
       fun ho => by simp [Val.outerLoanShr?] at ho⟩⟩

theorem ValSubholeUpdate.isStaticAbsVal_spec {vr vr' u w : Val}
    (h : ValSubholeUpdate vr vr' u w) (hvr : vr.isStaticAbsVal = Bool.true) :
    (u = vr ∧ vr' = w) ∨
      (u.isStaticShrPayload = Bool.true ∧
        ((w.isStaticShrPayload = Bool.true ∧
          (u.outerLoanShr?.isNone = Bool.true → w.outerLoanShr?.isNone = Bool.true)) →
          vr'.isStaticAbsVal = Bool.true)) := by
  cases h with
  | here => exact Or.inl ⟨rfl, rfl⟩
  | loanShr hsub =>
    simp only [Val.isStaticAbsVal, Bool.and_eq_true] at hvr
    obtain ⟨hup, himp⟩ := hsub.isStaticShrPayload_spec hvr.2
    exact Or.inr ⟨hup, fun hr => by simp [Val.isStaticAbsVal, (himp hr).2 hvr.1, (himp hr).1]⟩
  | fst _ | snd _ | left _ | right _ | borrowMut _ => simp [Val.isStaticAbsVal] at hvr

private theorem hole_abs_subholeUpdate {Ω Ω' : State} {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (hinAbs : h.insideAbs = Bool.true) :
    ∃ (absId : AbsId) (idx : Nat) (A : RegionAbs) (vr vr' : Val),
      h.absId? = some absId ∧ Ω.findAbs? absId = some A ∧
      A.vals[idx]? = some vr ∧ idx < A.vals.length ∧
      Ω' = Ω.updateAbsVals absId (A.vals.set idx vr') ∧ ValSubholeUpdate vr vr' u w := by
  induction h generalizing u w Ω' with
  | id _ => cases hinAbs
  | abs absId idx =>
    simp only [State.lookup, State.update] at hlook hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook hupd
      have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hlook).1
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hupd; subst hupd
      exact ⟨absId, idx, A, u, w, rfl, hA, hlook, hlt, rfl, .here u w⟩
  | step h δ ih =>
    have hin_h : h.insideAbs = Bool.true := hinAbs
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd <;>
      (split at hlook <;> try contradiction)
    · rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      obtain ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub⟩ := ih hpair hupd hin_h
      exact ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub.trans (.fst (.here v₀ w))⟩
    · rename_i v₀ v₁ hpair; injection hlook with hu; subst hu; rw [hpair] at hupd
      obtain ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub⟩ := ih hpair hupd hin_h
      exact ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub.trans (.snd (.here v₁ w))⟩
    · rename_i v₀ τ hleft; injection hlook with hu; subst hu; rw [hleft] at hupd
      obtain ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub⟩ := ih hleft hupd hin_h
      exact ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub.trans (.left (.here v₀ w))⟩
    · rename_i v₀ τ hright; injection hlook with hu; subst hu; rw [hright] at hupd
      obtain ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub⟩ := ih hright hupd hin_h
      exact ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub.trans (.right (.here v₀ w))⟩
    · rename_i ℓ v₀ hbor; injection hlook with hu; subst hu; rw [hbor] at hupd
      obtain ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub⟩ := ih hbor hupd hin_h
      exact ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub.trans (.borrowMut (.here v₀ w))⟩
    · rename_i ℓ v₀ hloan; injection hlook with hu; subst hu; rw [hloan] at hupd
      obtain ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub⟩ := ih hloan hupd hin_h
      exact ⟨aid, idx, A, vr, vr', hid, hA, hg, hlt, hΩ', hsub.trans (.loanShr (.here v₀ w))⟩

theorem State.StaticRegionsWF.of_update_not_insideAbs {Ω Ω' : State} (hwf : Ω.StaticRegionsWF)
    {h : Hole} {w : Val} (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h w = some Ω') : Ω'.StaticRegionsWF := by
  intro A hA; rw [State.update_abs_eq_of_not_insideAbs hnotAbs hupd] at hA; exact hwf A hA

theorem State.StaticRegionsWF.of_update_val_rule {Ω Ω' : State} (hwf : Ω.StaticRegionsWF)
    {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hrule : (u.isStaticAbsVal = Bool.true → w.isStaticAbsVal = Bool.true) ∧
      (u.isStaticShrPayload = Bool.true →
        w.isStaticShrPayload = Bool.true ∧
        (u.outerLoanShr?.isNone = Bool.true → w.outerLoanShr?.isNone = Bool.true))) :
    Ω'.StaticRegionsWF := by
  cases hin : h.insideAbs with
  | false => exact hwf.of_update_not_insideAbs hin hupd
  | true =>
    obtain ⟨aid, idx, A, vr, vr', hid, hA, hg, _, rfl, hsub⟩ := hole_abs_subholeUpdate hlook hupd hin
    have huniqA : Ω.UniqueAbsAt aid := by simpa [Hole.UniqueAbsIn, hid] using huniq
    refine hwf.updateAbsVals fun B hB heq hc v' hv' => ?_
    have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniqA hB heq; subst hBA
    have hall := ((RegionAbs.staticWF_iff B).mp (hwf B hB hc).2).2.2.2.2
    rcases List.mem_or_eq_of_mem_set hv' with hv_old | rfl
    · exact hall v' hv_old
    · have hvr : vr.isStaticAbsVal = Bool.true := hall vr (List.mem_of_getElem? hg)
      rcases hsub.isStaticAbsVal_spec hvr with ⟨rfl, rfl⟩ | ⟨hup, hw_imp⟩
      · exact hrule.1 hvr
      · exact hw_imp (hrule.2 hup)

theorem State.StaticRegionsWF.of_update_not_insideStaticAbs {Ω Ω' : State}
    (hwf : Ω.StaticRegionsWF) {h : Hole} {u w : Val}
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') (huniq : h.UniqueAbsIn Ω)
    (hnotStatic : h.insideStaticAbs Ω = Bool.false) :
    Ω'.StaticRegionsWF := by
  cases hin : h.insideAbs with
  | false => exact hwf.of_update_not_insideAbs hin hupd
  | true =>
    obtain ⟨aid, _, A, _, _, hid, hA, _, _, rfl, _⟩ := hole_abs_subholeUpdate hlook hupd hin
    have huniqA : Ω.UniqueAbsAt aid := by simpa [Hole.UniqueAbsIn, hid] using huniq
    have hisA : A.isStatic = Bool.false := by simpa [Hole.insideStaticAbs, hid, hA] using hnotStatic
    have hncA := hwf.not_contains_staticRegion_of_not_isStatic (List.mem_of_find?_eq_some hA) hisA
    refine hwf.updateAbsVals fun B hB heq hc => ?_
    have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniqA hB heq; subst hBA; rw [hncA] at hc; cases hc

/-- Ending a shared loan `.loanShr ℓ v ↦ v` preserves `StaticRegionsWF` whenever `h` is not a
    top-level `'static` abstraction entry (`h.insideStaticAbs Ω = true → h.insideSharedValue = true`). -/
theorem State.StaticRegionsWF.of_update_endInnerSharedLoan {Ω Ω' : State}
    (hwf : Ω.StaticRegionsWF) {h : Hole} {ℓ : Loan} {v : Val}
    (hlook : Ω.lookup h = some (.loanShr ℓ v)) (hupd : Ω.update h v = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hnotTopStatic : h.insideStaticAbs Ω = Bool.true → h.insideSharedValue = Bool.true) :
    Ω'.StaticRegionsWF := by
  cases hst : h.insideStaticAbs Ω with
  | false => exact hwf.of_update_not_insideStaticAbs hlook hupd huniq hst
  | true =>
    have hshr := hnotTopStatic hst
    cases h with
    | id _ | abs _ _ => cases hshr
    | step h₀ δ =>
      have huniq₀ : h₀.UniqueAbsIn Ω := huniq
      cases δ <;> simp only [State.lookup, State.update] at hlook hupd <;>
        (split at hlook <;> try contradiction)
      · rename_i v₀ v₁ hp; injection hlook with hu; subst hu; rw [hp] at hupd
        exact hwf.of_update_val_rule hp hupd huniq₀
          ⟨fun h => by simp [Val.isStaticAbsVal] at h,
           fun h => by simp only [Val.isStaticShrPayload, Bool.and_eq_true] at h
                       exact ⟨by simp [Val.isStaticShrPayload, h.1.2, h.2], fun _ => rfl⟩⟩
      · rename_i v₀ v₁ hp; injection hlook with hu; subst hu; rw [hp] at hupd
        exact hwf.of_update_val_rule hp hupd huniq₀
          ⟨fun h => by simp [Val.isStaticAbsVal] at h,
           fun h => by simp only [Val.isStaticShrPayload, Bool.and_eq_true] at h
                       exact ⟨by simp [Val.isStaticShrPayload, h.1, h.2.2], fun _ => rfl⟩⟩
      · rename_i v₀ τ hp; injection hlook with hu; subst hu; rw [hp] at hupd
        exact hwf.of_update_val_rule hp hupd huniq₀
          ⟨fun h => by simp [Val.isStaticAbsVal] at h,
           fun h => by simp only [Val.isStaticShrPayload, Bool.and_eq_true] at h; exact ⟨h.2, fun _ => rfl⟩⟩
      · rename_i v₀ τ hp; injection hlook with hu; subst hu; rw [hp] at hupd
        exact hwf.of_update_val_rule hp hupd huniq₀
          ⟨fun h => by simp [Val.isStaticAbsVal] at h,
           fun h => by simp only [Val.isStaticShrPayload, Bool.and_eq_true] at h; exact ⟨h.2, fun _ => rfl⟩⟩
      · rename_i ℓ' v₀ hp; injection hlook with hu; subst hu; rw [hp] at hupd
        exact hwf.of_update_val_rule hp hupd huniq₀
          ⟨fun h => by simp [Val.isStaticAbsVal] at h, fun h => by simp [Val.isStaticShrPayload] at h⟩
      · rename_i ℓ' v₀ hp; injection hlook with hu; subst hu; rw [hp] at hupd
        exact hwf.of_update_val_rule hp hupd huniq₀
          ⟨fun h => by simp [Val.isStaticAbsVal, Val.outerLoanShr?] at h,
           fun h => by simp [Val.isStaticShrPayload, Val.outerLoanShr?] at h⟩

/-- Minting a fresh non-stacked shared loan `u ↦ .loanShr ℓ u` preserves `StaticRegionsWF`
    (used by `StateRelCoreI.freshSharedLoan`, `EvalRval.sharedBorrow`, and `IrisWP`). -/
theorem freshSharedLoan_preserves_staticRegionsWF {Ω Ω' : State} {h : Hole} {u : Val} {ℓ : Loan}
    (hwf : Ω.StaticRegionsWF)
    (hlook : Ω.lookup h = some u) (hupd : Ω.update h (.loanShr ℓ u) = some Ω')
    (huniq : h.UniqueAbsIn Ω)
    (hnotLoanShr : ∀ ℓ₀ w, u ≠ .loanShr ℓ₀ w)
    (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
    (hcan : u.canTakeImmBor = Bool.true) :
    Ω'.StaticRegionsWF := by
  have hu_out : u.outerLoanShr?.isNone = Bool.true := Val.outerLoanShr?_isNone_iff.mpr hnotLoanShr
  cases h with
  | id _ => exact hwf.of_update_not_insideAbs rfl hupd
  | abs absId idx =>
    cases hst : (Hole.abs absId idx).insideStaticAbs Ω with
    | false => exact hwf.of_update_not_insideStaticAbs hlook hupd huniq hst
    | true =>
      exfalso
      simp only [State.lookup, Hole.insideStaticAbs, Hole.absId?, Option.bind_some] at hlook hst
      cases hA : Ω.findAbs? absId with
      | none => rw [hA] at hst; cases hst
      | some A =>
        rw [hA] at hlook hst
        have hu := ((RegionAbs.staticWF_iff A).mp
          (hwf.staticWF_of_isStatic (List.mem_of_find?_eq_some hA) hst)).2.2.2.2 u (List.mem_of_getElem? hlook)
        cases u with
        | loanMut _ _ => simp [Val.canTakeImmBor] at hcan
        | loanShr ℓ₀ w => exact hnotLoanShr ℓ₀ w rfl
        | _ => simp [Val.isStaticAbsVal] at hu
  | step h₀ δ =>
    have huniq₀ : h₀.UniqueAbsIn Ω := huniq
    cases δ <;> simp only [State.lookup, State.update] at hlook hupd <;>
      (try (split at hlook <;> try contradiction))
    · rename_i v₀ v₁ hp; injection hlook with hu; subst hu; rw [hp] at hupd
      exact hwf.of_update_val_rule hp hupd huniq₀
        ⟨fun h => by simp [Val.isStaticAbsVal] at h,
         fun h => by simp only [Val.isStaticShrPayload, Bool.and_eq_true] at h
                     exact ⟨by simp [Val.isStaticShrPayload, hu_out, h.1, h.2], fun _ => rfl⟩⟩
    · rename_i v₀ v₁ hp; injection hlook with hu; subst hu; rw [hp] at hupd
      exact hwf.of_update_val_rule hp hupd huniq₀
        ⟨fun h => by simp [Val.isStaticAbsVal] at h,
         fun h => by simp only [Val.isStaticShrPayload, Bool.and_eq_true] at h
                     exact ⟨by simp [Val.isStaticShrPayload, h.1, hu_out, h.2], fun _ => rfl⟩⟩
    · rename_i v₀ τ hp; injection hlook with hu; subst hu; rw [hp] at hupd
      exact hwf.of_update_val_rule hp hupd huniq₀
        ⟨fun h => by simp [Val.isStaticAbsVal] at h,
         fun h => ⟨by simpa [Val.isStaticShrPayload, hu_out] using h, fun _ => rfl⟩⟩
    · rename_i v₀ τ hp; injection hlook with hu; subst hu; rw [hp] at hupd
      exact hwf.of_update_val_rule hp hupd huniq₀
        ⟨fun h => by simp [Val.isStaticAbsVal] at h,
         fun h => ⟨by simpa [Val.isStaticShrPayload, hu_out] using h, fun _ => rfl⟩⟩
    · rename_i ℓ' v₀ hp; injection hlook with hu; subst hu; rw [hp] at hupd
      exact hwf.of_update_val_rule hp hupd huniq₀
        ⟨fun h => by simp [Val.isStaticAbsVal] at h, fun h => by simp [Val.isStaticShrPayload] at h⟩
    · exact False.elim (hnotStepShr h₀ rfl)

theorem RewriteBorrowShr.preserves_staticRegionsWF {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) (hwf : Ω₁.StaticRegionsWF) : Ω₂.StaticRegionsWF := by
  induction hrew with
  | refl => exact hwf
  | step _ hlook hupd huniq ih =>
    exact ih.of_update_val_rule hlook hupd huniq
      ⟨fun h => by simp [Val.isStaticAbsVal] at h, fun h => by simp [Val.isStaticShrPayload] at h⟩

theorem RewriteBorrowShrRes.preserves_staticRegionsWF {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) (hwf : Ω₁.StaticRegionsWF) : Ω₂.StaticRegionsWF := by
  induction hrew with
  | refl => exact hwf
  | stepShr _ hlook hupd huniq ih | stepRes _ hlook hupd huniq ih =>
    exact ih.of_update_val_rule hlook hupd huniq
      ⟨fun h => by simp [Val.isStaticAbsVal] at h, fun h => by simp [Val.isStaticShrPayload] at h⟩

theorem RewriteBorrowShrList.preserves_staticRegionsWF {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (hrew : RewriteBorrowShrList splits Ω₁ Ω₂) (hwf : Ω₁.StaticRegionsWF) : Ω₂.StaticRegionsWF := by
  induction hrew with
  | nil _ => exact hwf
  | cons hstep _ ih => exact ih (hstep.preserves_staticRegionsWF hwf)

/-! ## 2. `InitExtern{,Nested,Dag}` `'static`-Region Shape Lemmas -/

theorem InitExtern.staticRegion_projs_nil {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    (hext : InitExtern Ω τ A_ext) (hshape : τ.staticShapeOk = Bool.true) :
    (A_ext staticRegion).2 = [] := by
  induction hext with
  | symbolic _ | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ => dsimp only; try split <;> rfl
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape; simp [ih₀ hshape.1, ih₁ hshape.2]
  | sharedUnfold hbor _ _ _ _ ih => exact ih (Ty.ref_hasBorrows_staticShapeOk hbor (Or.inl hshape)).2.2
  | symProj _ _ _ hhead _ => simp [Ty.containsRegion_static_false_of_isSymProjHead hhead hshape]

theorem InitExtern.staticRegion_empty_of_not_contains {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    (hext : InitExtern Ω τ A_ext) (hnc : τ.containsRegion staticRegion = Bool.false) :
    A_ext staticRegion = ([], []) := by
  induction hext with
  | symbolic _ => rfl
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc; simp [ih₀ hnc.1, ih₁ hnc.2]
  | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc; simp [hnc.1]
  | sharedUnfold _ _ _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc; simp [hnc.1, ih hnc.2]
  | symProj _ _ _ _ _ => simp [hnc]

theorem InitExternList.staticRegion_projs_nil {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    (hext : InitExternList Ω τs A_ext) (hshape : τs.all Ty.staticShapeOk = Bool.true) :
    (A_ext staticRegion).2 = [] := by
  induction hext with
  | nil => rfl
  | cons hhead _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hshape
    simp [hhead.staticRegion_projs_nil hshape.1, ih hshape.2]

theorem InitExternList.staticRegion_empty_of_not_contains {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val × List AbsProj}
    (hext : InitExternList Ω τs A_ext)
    (hnc : ∀ τ ∈ τs, τ.containsRegion staticRegion = Bool.false) :
    A_ext staticRegion = ([], []) := by
  induction hext with
  | nil => rfl
  | cons hhead _ _ _ ih =>
    simp [hhead.staticRegion_empty_of_not_contains (hnc _ List.mem_cons_self),
      ih (fun τ hτ => hnc τ (List.mem_cons_of_mem _ hτ))]

theorem InitExternNested.staticRegion_projs_nil {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    (hext : InitExternNested Ω τ A_ext P_ext) (hshape : τ.staticShapeOk = Bool.true) :
    (A_ext staticRegion).2 = [] ∧ P_ext staticRegion = [] := by
  induction hext with
  | base h => exact ⟨h.staticRegion_projs_nil hshape, rfl⟩
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp [(ih₀ hshape.1).1, (ih₀ hshape.1).2, (ih₁ hshape.2).1, (ih₁ hshape.2).2]
  | refMutNested hbor _ _ _ _ _ => simp [(Ty.ref_hasBorrows_staticShapeOk hbor (Or.inr hshape)).2.1]

theorem InitExternNested.staticRegion_empty_of_not_contains {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    (hext : InitExternNested Ω τ A_ext P_ext) (hnc : τ.containsRegion staticRegion = Bool.false) :
    A_ext staticRegion = ([], []) ∧ P_ext staticRegion = [] := by
  induction hext with
  | base h => exact ⟨h.staticRegion_empty_of_not_contains hnc, rfl⟩
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    simp [(ih₀ hnc.1).1, (ih₀ hnc.1).2, (ih₁ hnc.2).1, (ih₁ hnc.2).2]
  | refMutNested _ _ _ _ _ _ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc; simp [hnc.1, hnc.2]

theorem InitExternNestedList.staticRegion_projs_nil {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    (hext : InitExternNestedList Ω τs A_ext P_ext) (hshape : τs.all Ty.staticShapeOk = Bool.true) :
    (A_ext staticRegion).2 = [] ∧ P_ext staticRegion = [] := by
  induction hext with
  | nil => exact ⟨rfl, rfl⟩
  | cons hhead _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hshape
    simp [(hhead.staticRegion_projs_nil hshape.1).1, (hhead.staticRegion_projs_nil hshape.1).2,
      (ih hshape.2).1, (ih hshape.2).2]

theorem InitExternDag.staticRegion_projs_nil {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    (hext : InitExternDag Ω τ A_ext P_ext) (hshape : τ.staticShapeOk = Bool.true) :
    (A_ext staticRegion).2 = [] ∧ P_ext staticRegion = [] := by
  induction hext with
  | symbolic _ | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ =>
    refine ⟨?_, rfl⟩; dsimp only; try split <;> rfl
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp [(ih₀ hshape.1).1, (ih₀ hshape.1).2, (ih₁ hshape.2).1, (ih₁ hshape.2).2]
  | sharedUnfold hbor _ _ _ _ ih => exact ih (Ty.ref_hasBorrows_staticShapeOk hbor (Or.inl hshape)).2.2
  | refMutNested hbor _ _ _ _ _ => simp [(Ty.ref_hasBorrows_staticShapeOk hbor (Or.inr hshape)).2.1]
  | symProj _ _ _ hhead _ => simp [Ty.containsRegion_static_false_of_isSymProjHeadDag hhead hshape]

theorem InitExternDag.staticRegion_empty_of_not_contains {Ω : State} {τ : Ty}
    {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    (hext : InitExternDag Ω τ A_ext P_ext) (hnc : τ.containsRegion staticRegion = Bool.false) :
    A_ext staticRegion = ([], []) ∧ P_ext staticRegion = [] := by
  induction hext with
  | symbolic _ => exact ⟨rfl, rfl⟩
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    simp [(ih₀ hnc.1).1, (ih₀ hnc.1).2, (ih₁ hnc.2).1, (ih₁ hnc.2).2]
  | shared _ _ | sharedOpaque _ _ _ _ _ | «mut» _ _ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc; simp [hnc.1]
  | sharedUnfold _ _ _ _ _ ih =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    simp [hnc.1, (ih hnc.2).1, (ih hnc.2).2]
  | refMutNested _ _ _ _ _ _ =>
    simp only [Ty.containsRegion, Bool.or_eq_false_iff] at hnc; simp [hnc.1, hnc.2]
  | symProj _ _ _ _ _ => simp [hnc]

theorem InitExternDagList.staticRegion_projs_nil {Ω : State} {τs : List Ty}
    {A_ext : RegionVar → List Val × List AbsProj} {P_ext : RegionVar → List AbsProj}
    (hext : InitExternDagList Ω τs A_ext P_ext) (hshape : τs.all Ty.staticShapeOk = Bool.true) :
    (A_ext staticRegion).2 = [] ∧ P_ext staticRegion = [] := by
  induction hext with
  | nil => exact ⟨rfl, rfl⟩
  | cons hhead _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hshape
    simp [(hhead.staticRegion_projs_nil hshape.1).1, (hhead.staticRegion_projs_nil hshape.1).2,
      (ih hshape.2).1, (ih hshape.2).2]

/-! ## 3. Initialization & Preservation of `State.StaticRegionsWF` -/

theorem ToAbs.not_contains_staticRegion {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) : ∀ A ∈ As, A.regions.contains staticRegion = Bool.false := by
  induction hto with
  | empty _ => intro _ h; nomatch h
  | plain _ _ _ hns | sharedBorrow _ _ _ _ hns | sharedLoan _ _ _ _ hns
  | mutLoan _ _ _ _ hns | mutBorrow _ _ _ _ _ _ _ hns _ | symB _ _ _ _ _ _ hns _ =>
    intro A hA; rw [List.mem_singleton.mp hA]; exact hns
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA; rcases List.mem_append.mp hA with hl | hr
    · exact ihl A hl
    · exact ihr A hr

theorem ToAbsITree.not_contains_staticRegion {E : LeanDev.ITree.Effect} {R : Type}
    {m_u : SemEnv E → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal}
    {v : Val} {As : List RegionAbs} {k k_out : ContITree E R} (hto : ToAbsITree m_u v As k k_out) :
    ∀ A ∈ As, A.regions.contains staticRegion = Bool.false :=
  hto.toToAbs.not_contains_staticRegion

theorem MergeAbs.preserves_staticRegionsWF {A₀ A₁ A : RegionAbs} (hmerge : MergeAbs A₀ A₁ A)
    (h₀ : A₀.regions.contains staticRegion = Bool.true → A₀.isStatic = Bool.true ∧ A₀.staticWF = Bool.true)
    (h₁ : A₁.regions.contains staticRegion = Bool.true → A₁.isStatic = Bool.true ∧ A₁.staticWF = Bool.true) :
    A.regions.contains staticRegion = Bool.true → A.isStatic = Bool.true ∧ A.staticWF = Bool.true := by
  intro hc
  have hcompat := hmerge.static_compat
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcompat
  rcases hcompat with ⟨hnc₀, hnc₁⟩ | ⟨his₀, his₁⟩
  · rw [hmerge.regions_eq, List.contains_iff_mem, List.mem_eraseDups, List.mem_append] at hc
    rcases hc with h | h
    · rw [List.contains_iff_mem.mpr h] at hnc₀; cases hnc₀
    · rw [List.contains_iff_mem.mpr h] at hnc₁; cases hnc₁
  · obtain ⟨_, hst₀⟩ := h₀ (RegionAbs.contains_staticRegion_of_isStatic his₀)
    obtain ⟨_, hst₁⟩ := h₁ (RegionAbs.contains_staticRegion_of_isStatic his₁)
    obtain ⟨hp₀, hw₀, he₀, hn₀, hv₀⟩ := (RegionAbs.staticWF_iff A₀).mp hst₀
    obtain ⟨hp₁, hw₁, he₁, hn₁, hv₁⟩ := (RegionAbs.staticWF_iff A₁).mp hst₁
    refine ⟨hmerge.isStatic_eq.1.trans his₀, (RegionAbs.staticWF_iff A).mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · exact List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
        rcases hmerge.projs_subset hp with h | h <;> simp [hp₀, hp₁] at h
    · exact List.eq_nil_iff_forall_not_mem.mpr fun w hw => by
        rcases (hmerge.waitsOn_subset hw).1 with h | h <;> simp [hw₀, hw₁] at h
    · rw [hmerge.edgeOutTys_eq, he₀, he₁]; rfl
    · rw [hmerge.noPureShr_eq, hn₀, hn₁]; rfl
    · intro v hv; rcases hmerge.vals_subset hv with h | h
      · exact hv₀ v h
      · exact hv₁ v h

private theorem not_contains_staticRegion_of_mem_zip_map
    {absIds : List AbsId} {regions : List RegionVar} {f : AbsId × RegionVar → RegionAbs}
    (hnoStatic : regions.contains staticRegion = Bool.false)
    (hreg : ∀ p ∈ absIds.zip regions, (f p).regions = [p.2])
    {A : RegionAbs} (hA : A ∈ (absIds.zip regions).map f) :
    A.regions.contains staticRegion = Bool.false := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA; rw [hreg p hp]
  have hρ : p.2 ∈ regions := (List.of_mem_zip hp).2
  cases hc : ([p.2] : List RegionVar).contains staticRegion with
  | false => rfl
  | true =>
    simp only [List.contains_iff_mem, List.mem_singleton] at hc
    rw [List.contains_iff_mem.mpr (hc ▸ hρ)] at hnoStatic; cases hnoStatic

private theorem not_contains_staticRegion_of_mem_buildNestedAbsList
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy} {noPureShr : Bool}
    (hnoStatic : regions.contains staticRegion = Bool.false) {A : RegionAbs}
    (hA : A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr) :
    A.regions.contains staticRegion = Bool.false := by
  simp only [buildNestedAbsList, List.mem_flatMap] at hA; obtain ⟨ρ, hρ, hmem⟩ := hA
  have hne : staticRegion ≠ ρ := fun heq => by rw [heq, List.contains_iff_mem.mpr hρ] at hnoStatic; cases hnoStatic
  have hrf : ([ρ] : List RegionVar).contains staticRegion = Bool.false := by simp [hne]
  split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl | rfl <;> exact hrf
  · subst hmem; exact hrf

private theorem not_contains_staticRegion_of_mem_buildDagAbsList
    {regions nestedInner : List RegionVar} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlivesEdgeTys : RegionVar → RegionVar → List DataTy} {noPureShr : Bool}
    (hnoStatic : regions.contains staticRegion = Bool.false) {A : RegionAbs}
    (hA : A ∈ buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlivesEdgeTys noPureShr) :
    A.regions.contains staticRegion = Bool.false := by
  dsimp only [buildDagAbsList] at hA; obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
  have hne : staticRegion ≠ ρ := fun heq => by rw [heq, List.contains_iff_mem.mpr hρ] at hnoStatic; cases hnoStatic
  have hrf : ([ρ] : List RegionVar).contains staticRegion = Bool.false := by simp [hne]
  split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl | rfl <;> exact hrf
  · subst hmem; exact hrf

theorem InitSym.staticRegionsWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) : Ω₀.StaticRegionsWF := by
  cases hinit with
  | mk _ _ _ hparams _ _ hA_in _ _ _ _ _ _ hnoStatic hparamShape =>
    intro A hA hc; rw [FunDecl.initSymState_abs, hA_in, List.mem_append] at hA
    rcases hA with hfin | hstat
    · rw [not_contains_staticRegion_of_mem_zip_map hnoStatic (fun _ _ => rfl) hfin] at hc; cases hc
    · exact mkStaticOutAbs_staticWF (hparams.staticRegion_spec hparamShape).2 A hstat
  | mkNested _ _ _ _ _ _ hparams _ _ hA_in _ _ _ _ _ hnoStatic hparamShape =>
    intro A hA hc; rw [FunDecl.initSymState_abs, hA_in, List.mem_append] at hA
    rcases hA with hfin | hstat
    · rw [not_contains_staticRegion_of_mem_buildNestedAbsList hnoStatic hfin] at hc; cases hc
    · exact mkStaticOutAbs_staticWF (hparams.staticRegion_spec hparamShape).2.2 A hstat

theorem InitSymDag.staticRegionsWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSymDag fd absIds A_ext paramVals Ω₀) : Ω₀.StaticRegionsWF := by
  cases hinit with
  | mk _ _ _ _ _ _ hparams _ _ hA_in _ _ _ _ hnoStatic hparamShape =>
    intro A hA hc; rw [FunDecl.initSymState_abs, hA_in, List.mem_append] at hA
    rcases hA with hfin | hstat
    · rw [not_contains_staticRegion_of_mem_buildDagAbsList hnoStatic hfin] at hc; cases hc
    · exact mkStaticOutAbs_staticWF (hparams.staticRegion_spec hparamShape).2.2 A hstat

theorem FinalSym.staticRegionsWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (hfin : FinalSym fd absIds A_ext Ω₀ Ω' Ω_fin) : Ω_fin.StaticRegionsWF := by
  cases hfin with
  | mk hret₀ _ hA_sig _ _ _ hnoStatic hretShape =>
    intro A hA hc; rw [FunDecl.finalSymState_abs, hA_sig, List.mem_append] at hA
    rcases hA with hfin | hstat
    · rw [not_contains_staticRegion_of_mem_zip_map hnoStatic (fun _ _ => rfl) hfin] at hc; cases hc
    · exact mkStaticOutAbs_staticWF (hret₀.staticRegion_spec hretShape).2 A hstat
  | mkNested _ _ _ _ _ hret₀ _ _ _ _ _ hA_sig _ hnoStatic hretShape =>
    intro A hA hc; rw [FunDecl.finalSymState_abs, hA_sig, List.mem_append] at hA
    rcases hA with hfin | hstat
    · rw [not_contains_staticRegion_of_mem_buildNestedAbsList hnoStatic hfin] at hc; cases hc
    · exact mkStaticOutAbs_staticWF (hret₀.staticRegion_spec hretShape).2.2 A hstat

theorem FinalSymDag.staticRegionsWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (hfin : FinalSymDag fd absIds A_ext Ω₀ Ω' Ω_fin) : Ω_fin.StaticRegionsWF := by
  cases hfin with
  | mk _ _ _ _ _ hret₀ _ _ _ _ _ _ _ _ _ _ _ _ hA_sig _ hnoStatic hretShape =>
    intro A hA hc; rw [FunDecl.finalSymState_abs, hA_sig, List.mem_append] at hA
    rcases hA with hfin | hstat
    · rw [not_contains_staticRegion_of_mem_buildDagAbsList hnoStatic hfin] at hc; cases hc
    · exact mkStaticOutAbs_staticWF (hret₀.staticRegion_spec hretShape).2.2 A hstat

theorem FinalSymPanic.staticRegionsWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (hfin : FinalSymPanic fd absIds A_ext Ω₀ Ω' Ω_fin) : Ω_fin.StaticRegionsWF := by
  cases hfin with
  | mk hA_sig _ _ hnoStatic _ =>
    intro A hA hc; rw [FunDecl.finalSymState_abs, hA_sig] at hA
    rw [not_contains_staticRegion_of_mem_zip_map hnoStatic (fun _ _ => rfl) hA] at hc; cases hc
  | mkNested _ _ _ _ _ _ _ _ _ hA_sig hnoStatic _ =>
    intro A hA hc; rw [FunDecl.finalSymState_abs, hA_sig] at hA
    rw [not_contains_staticRegion_of_mem_buildNestedAbsList hnoStatic hA] at hc; cases hc

theorem FinalSymDagPanic.staticRegionsWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {Ω₀ Ω' Ω_fin : State}
    (hfin : FinalSymDagPanic fd absIds A_ext Ω₀ Ω' Ω_fin) : Ω_fin.StaticRegionsWF := by
  cases hfin with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA_sig hnoStatic _ =>
    intro A hA hc; rw [FunDecl.finalSymState_abs, hA_sig] at hA
    rw [not_contains_staticRegion_of_mem_buildDagAbsList hnoStatic hA] at hc; cases hc

theorem InstSig.staticRegionsWF_list {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) :
    ∀ A ∈ As, A.regions.contains staticRegion = Bool.true → A.isStatic = Bool.true ∧ A.staticWF = Bool.true := by
  cases hinst with
  | mk _ _ _ _ _ hout _ _ _ _ _ _ _ _ _ _ hnoStatic _ hretShape =>
    intro A hA hc; rcases List.mem_append.mp hA with hfin | hstat
    · rw [not_contains_staticRegion_of_mem_zip_map hnoStatic (fun _ _ => rfl) hfin] at hc; cases hc
    · exact mkStaticOutAbs_staticWF (hout.staticRegion_spec hretShape).2 A hstat
  | mkNested _ _ _ _ _ _ _ _ _ _ hout _ _ _ _ _ _ _ _ _ _ _ _ hnoStatic _ hretShape =>
    intro A hA hc; rcases List.mem_append.mp hA with hfin | hstat
    · rw [not_contains_staticRegion_of_mem_buildNestedAbsList hnoStatic hfin] at hc; cases hc
    · exact mkStaticOutAbs_staticWF (hout.staticRegion_spec hretShape).2.2 A hstat

theorem InstSig.preserves_staticRegionsWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSig Ω regions paramTys argVals retTy As v_out) (hwf : Ω.StaticRegionsWF) :
    (Ω.pushAbsList As).StaticRegionsWF := hwf.pushAbsList hinst.staticRegionsWF_list

theorem InstSigDag.staticRegionsWF_list {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out) :
    ∀ A ∈ As, A.regions.contains staticRegion = Bool.true → A.isStatic = Bool.true ∧ A.staticWF = Bool.true := by
  cases hinst with
  | mk _ _ _ _ _ _ _ _ _ _ hout _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStatic _ hretShape =>
    intro A hA hc; rcases List.mem_append.mp hA with hfin | hstat
    · rw [not_contains_staticRegion_of_mem_buildDagAbsList hnoStatic hfin] at hc; cases hc
    · exact mkStaticOutAbs_staticWF (hout.staticRegion_spec hretShape).2.2 A hstat

theorem InstSigDag.preserves_staticRegionsWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω regions paramTys argVals retTy outlives As v_out) (hwf : Ω.StaticRegionsWF) :
    (Ω.pushAbsList As).StaticRegionsWF := hwf.pushAbsList hinst.staticRegionsWF_list

theorem InstSigPanic.staticRegionsWF_list {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs}
    (hinst : InstSigPanic Ω regions paramTys argVals retTy As) :
    ∀ A ∈ As, A.regions.contains staticRegion = Bool.true → A.isStatic = Bool.true ∧ A.staticWF = Bool.true := by
  cases hinst with
  | mk _ _ _ _ _ _ _ _ _ _ hnoStatic _ _ =>
    intro A hA hc
    rw [not_contains_staticRegion_of_mem_zip_map hnoStatic (fun _ _ => rfl) hA] at hc; cases hc
  | mkNested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStatic _ _ =>
    intro A hA hc
    rw [not_contains_staticRegion_of_mem_buildNestedAbsList hnoStatic hA] at hc; cases hc

theorem InstSigPanic.preserves_staticRegionsWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty} {As : List RegionAbs}
    (hinst : InstSigPanic Ω regions paramTys argVals retTy As) (hwf : Ω.StaticRegionsWF) :
    (Ω.pushAbsList As).StaticRegionsWF := hwf.pushAbsList hinst.staticRegionsWF_list

theorem InstSigDagPanic.staticRegionsWF_list {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs}
    (hinst : InstSigDagPanic Ω regions paramTys argVals retTy outlives As) :
    ∀ A ∈ As, A.regions.contains staticRegion = Bool.true → A.isStatic = Bool.true ∧ A.staticWF = Bool.true := by
  cases hinst with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStatic _ _ =>
    intro A hA hc
    rw [not_contains_staticRegion_of_mem_buildDagAbsList hnoStatic hA] at hc; cases hc

theorem InstSigDagPanic.preserves_staticRegionsWF {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)} {As : List RegionAbs}
    (hinst : InstSigDagPanic Ω regions paramTys argVals retTy outlives As) (hwf : Ω.StaticRegionsWF) :
    (Ω.pushAbsList As).StaticRegionsWF := hwf.pushAbsList hinst.staticRegionsWF_list

theorem EvalOp.preserves_staticRegionsWF {m : SymMode} {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp m Ω op v Ω') (hwf : Ω.StaticRegionsWF) : Ω'.StaticRegionsWF := by
  induction heval with
  | copy _ _ | const _ => exact hwf
  | move hres _ _ hupd _ => exact hwf.of_update_not_insideAbs (hres.insideAbs_false_of_ne_imm (by decide)) hupd
  | sumLeft _ ih | sumRight _ ih => exact ih hwf
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ hwf)

theorem EvalArgs.preserves_staticRegionsWF {m : SymMode} {Ω Ω' : State}
    {ops : List Operand} {vs : List Val}
    (hargs : EvalArgs m Ω ops vs Ω') (hwf : Ω.StaticRegionsWF) : Ω'.StaticRegionsWF := by
  induction hargs with
  | nil => exact hwf
  | cons hhead _ ih => exact ih (hhead.preserves_staticRegionsWF hwf)

theorem EvalRval.preserves_staticRegionsWF {m : SymMode} {Ω Ω' : State} {rv : Rval} {v : Val}
    (hrv : EvalRval m Ω rv v Ω') (hwf : Ω.StaticRegionsWF) :
    Ω'.StaticRegionsWF := by
  cases hrv with
  | op heval | unOpNeg heval | unOpNot heval
  | unOpNegSym _ heval _ | unOpNotSym _ heval _ => exact heval.preserves_staticRegionsWF hwf
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ =>
    exact h₁.preserves_staticRegionsWF (h₀.preserves_staticRegionsWF hwf)
  | mutBorrow hres _ _ _ hupd _ _ | reservedBorrow hres _ _ _ hupd =>
    exact hwf.of_update_not_insideAbs (hres.insideAbs_false_of_ne_imm (by decide)) hupd
  | sharedBorrow hres hlook hcan hloan hupd huniq =>
    rcases hloan with ⟨_, rfl, rfl⟩ | ⟨hnot, _, rfl⟩
    · rw [State.update_self_of_lookup_uniqueAbsIn huniq hlook] at hupd
      injection hupd with heq; subst heq; exact hwf
    · exact freshSharedLoan_preserves_staticRegionsWF hwf hlook hupd huniq hnot
        (fun h' heq => ResolvePlace.ne_step_loanShr_of_not_loanShr (heq ▸ hres) (heq ▸ hlook) hnot) hcan

theorem ReleaseAbsValsI.preserves_staticRegionsWF {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsI Ω vs Ω' pairs shrPairs) (hwf : Ω.StaticRegionsWF) : Ω'.StaticRegionsWF := by
  intro A hA; rw [hrel.abs_eq] at hA; exact hwf A hA

theorem ReleaseAbsProjsI.preserves_staticRegionsWF {Ω Ω' : State} {ps : List AbsProj}
    {links : List ProjReleaseLink}
    (hrel : ReleaseAbsProjsI Ω ps Ω' links) (hwf : Ω.StaticRegionsWF) : Ω'.StaticRegionsWF := by
  induction hrel with
  | nil _ => exact hwf
  | projBorrows hanc huniq hprojs _ _ _ _ _ _ _ ih
  | projBorrowsEmpty hanc huniq hprojs _ _ _ _ _ _ _ ih =>
    have hnc := (hwf.not_isStatic_of_projs_ne_nil (List.mem_of_find?_eq_some hanc)
      (by intro hnil; rw [hnil] at hprojs; simp at hprojs)).2
    exact ih (hwf.updateAbsProjs_of_nonStatic hanc huniq (fun hc => by rw [hnc] at hc; cases hc))

theorem ReleaseAbsValsNestedI.preserves_staticRegionsWF {projs : List AbsProj}
    {Ω Ω' : State} {vs : List Val} {pairs : List (Unnamed × SymId × Ty)}
    {nestedPairs : List (Unnamed × Loan × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (hrel : ReleaseAbsValsNestedI projs Ω vs Ω' pairs nestedPairs shrPairs)
    (hwf : Ω.StaticRegionsWF) : Ω'.StaticRegionsWF := by
  induction hrel with
  | nil _ => exact hwf
  | plain _ _ ih => exact ih hwf
  | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ _ ih => exact ih (hwf.set _ _)
  | mutBorrowPending _ _ _ _ _ _ _ ih => exact ih ((hwf.set _ _).resolvePendingLoanProjs _ _)

private theorem dedupRegionsAux_mem_sub (f : List RegionVar → List RegionVar → List RegionVar)
    (hnil : ∀ seen, f seen [] = [])
    (hcons : ∀ seen r rs,
      f seen (r :: rs) = if seen.contains r then f seen rs else r :: f (r :: seen) rs) :
    ∀ (rs seen : List RegionVar) {ρ : RegionVar}, ρ ∈ f seen rs → ρ ∈ rs
  | [], seen, _, h => by rw [hnil] at h; cases h
  | r :: rs, seen, ρ, h => by
    rw [hcons] at h; split at h
    · exact List.mem_cons_of_mem _ (dedupRegionsAux_mem_sub f hnil hcons rs seen h)
    · rcases List.mem_cons.mp h with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (dedupRegionsAux_mem_sub f hnil hcons rs (r :: seen) hm)

private theorem not_contains_staticRegion_distinctRegions {τ : Ty}
    (hnc : τ.containsRegion staticRegion = Bool.false) :
    τ.distinctRegions.contains staticRegion = Bool.false := by
  cases hc : τ.distinctRegions.contains staticRegion with
  | false => rfl
  | true =>
    have hall : staticRegion ∈ τ.allRegions :=
      dedupRegionsAux_mem_sub _ (fun _ => rfl) (fun _ _ _ => rfl) τ.allRegions [] (List.contains_iff_mem.mp hc)
    rw [(Ty.mem_allRegions_iff_containsRegion staticRegion τ).mp hall] at hnc; cases hnc

private theorem lookup_eq_of_abs_eq_of_insideAbs {Ω₁ Ω₂ : State}
    (habs : Ω₁.abs = Ω₂.abs) {h : Hole} (hin : h.insideAbs = Bool.true) : Ω₁.lookup h = Ω₂.lookup h := by
  induction h with
  | id _ => cases hin
  | abs aid idx => simp [State.lookup, State.findAbs?, habs]
  | step h δ ih => cases δ <;> simp [State.lookup, ih hin]

private theorem uniqueAbsIn_of_abs_eq {Ω₁ Ω₂ : State}
    (habs : Ω₁.abs = Ω₂.abs) {h : Hole} (hu : h.UniqueAbsIn Ω₂) : h.UniqueAbsIn Ω₁ := by
  unfold Hole.UniqueAbsIn at hu ⊢
  cases hid : h.absId? with
  | none => trivial
  | some aid => simp only [hid] at hu; unfold State.UniqueAbsAt at hu ⊢; rwa [habs]

private theorem insideStaticAbs_eq_of_abs_eq {Ω₁ Ω₂ : State}
    (habs : Ω₁.abs = Ω₂.abs) (h : Hole) : h.insideStaticAbs Ω₁ = h.insideStaticAbs Ω₂ := by
  unfold Hole.insideStaticAbs
  have hf : Ω₁.findAbs? = Ω₂.findAbs? := by funext aid; simp [State.findAbs?, habs]
  rw [hf]

private theorem findAbs?_updateAbs_self {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hfind : Ω.findAbs? absId = some A) (vals : List Val) (projs : List AbsProj) :
    (Ω.updateAbs absId vals projs).findAbs? absId = some { A with vals := vals, projs := projs } := by
  unfold State.findAbs? at hfind; unfold State.findAbs? State.updateAbs; dsimp only
  generalize Ω.abs = As at hfind ⊢
  induction As with
  | nil => cases hfind
  | cons B Bs ih =>
    rw [List.find?_cons] at hfind
    by_cases hB : (B.absId == absId) = Bool.true
    · simp only [hB] at hfind; injection hfind with hEq; subst hEq
      rw [List.map_cons, List.find?_cons]; simp only [hB, ↓reduceIte]
    · simp only [Bool.not_eq_true] at hB; simp only [hB] at hfind
      rw [List.map_cons, List.find?_cons]; simp only [hB, Bool.false_eq_true, ↓reduceIte]; exact ih hfind

private theorem uniqueAbsAt_updateAbs {Ω : State} {absId : AbsId}
    (huniq : Ω.UniqueAbsAt absId) (vals : List Val) (projs : List AbsProj) :
    (Ω.updateAbs absId vals projs).UniqueAbsAt absId := by
  unfold State.UniqueAbsAt at huniq; unfold State.UniqueAbsAt State.updateAbs; dsimp only
  have hcnt : ∀ (As : List RegionAbs),
      (As.map fun A => if A.absId == absId then { A with vals := vals, projs := projs } else A).countP
        (fun B => B.absId == absId) = As.countP (fun B => B.absId == absId) := fun As => by
    induction As with
    | nil => rfl
    | cons B Bs ih => simp only [List.map_cons, List.countP_cons, ih]; congr 1; split <;> rfl
  rwa [hcnt]

theorem ReorgCoreI.preserves_staticRegionsWF {m : SymMode} {Ω Ω' : State}
    (hreorg : ReorgCoreI m Ω Ω') (hwf : Ω.StaticRegionsWF) : Ω'.StaticRegionsWF := by
  induction hreorg with
  | none => exact hwf
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hwf)
  | @endMutBorrow Ω₀ Ω₁ _ h_loan _ _ _ _ hloan _ _ hnotInAbs _ hupd₁ hupd₂ _ _ huniq _ _ _ hnotStatic =>
    have habs_eq := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd₁
    have hwf₁ := hwf.of_update_not_insideAbs hnotInAbs hupd₁
    cases hin : h_loan.insideAbs with
    | false => exact hwf₁.of_update_not_insideAbs hin hupd₂
    | true =>
      exact hwf₁.of_update_not_insideStaticAbs
        ((lookup_eq_of_abs_eq_of_insideAbs habs_eq hin).trans hloan) hupd₂
        (uniqueAbsIn_of_abs_eq habs_eq huniq)
        ((insideStaticAbs_eq_of_abs_eq habs_eq h_loan).trans hnotStatic)
  | endSharedReservedBorrow _ _ _ hnotInAbs _ hupd => exact hwf.of_update_not_insideAbs hnotInAbs hupd
  | endSharedLoan hlook _ hupd _ huniq _ hnotTopStatic =>
    exact hwf.of_update_endInnerSharedLoan hlook hupd huniq hnotTopStatic
  | activateReserved _ _ hloanNotAbs hborNotAbs _ _ _ _ _ hupd₁ hupd₂ _ _ =>
    exact (hwf.of_update_not_insideAbs hborNotAbs hupd₁).of_update_not_insideAbs hloanNotAbs hupd₂
  | expandPair _ hlook _ _ _ hupd huniq =>
    exact hwf.of_update_val_rule hlook hupd huniq
      ⟨fun h => by simp [Val.isStaticAbsVal] at h, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  | expandSymPair _ hlook _ _ _ hupd huniq _ =>
    exact (hwf.of_update_val_rule hlook hupd huniq
      ⟨fun h => by simp [Val.isStaticAbsVal] at h,
       fun h => by simp [Val.isStaticShrPayload] at h⟩).expandSymPairProjs _ _ _ _ _
  | @expandSymRefMut _ _ _ ownerId A_owner _ _ _ _ _ _ _ _ _ _ _ _ _ hupd _ howner huniqOwner hprojs _ _ hnotAbs =>
    have hwf₁ := hwf.of_update_not_insideAbs hnotAbs hupd
    have hpne : A_owner.projs ≠ [] := by rw [hprojs]; simp
    exact hwf₁.updateAbs_of_nonStatic howner huniqOwner
      (hwf₁.not_isStatic_of_projs_ne_nil (List.mem_of_find?_eq_some howner) hpne).2
  | @expandSymRefMutNested _ _ _ ownerId A_owner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hupd _ howner huniqOwner hprojs _ _ _ hnotAbs =>
    exact (hwf.of_update_not_insideAbs hnotAbs hupd).expandSymRefMutNestedProjs howner huniqOwner
      (by rw [hprojs]; simp) _ _ _ _ _
  | @expandSymRef _ _ _ ownerId A_owner _ _ _ _ _ _ hlook _ _ _ _ hupd huniq howner huniqOwner hhasOwn _ =>
    exact (hwf.of_update_val_rule hlook hupd huniq
      ⟨fun h => by simp [Val.isStaticAbsVal] at h,
       fun h => by simp [Val.isStaticShrPayload] at h⟩).expandSymRefProjs howner huniqOwner
      (fun hnil => by simp [hnil] at hhasOwn) _ _ _ _ _
  | endAbstraction _ _ _ _ _ hrel hrelProjs _ _ =>
    exact hrelProjs.preserves_staticRegionsWF (hrel.preserves_staticRegionsWF (hwf.removeAbs _))
  | endAbstractionNested _ _ _ _ hrel hrelProjs _ _ =>
    exact (hrelProjs.preserves_staticRegionsWF
      (hrel.preserves_staticRegionsWF (hwf.removeAbs _))).removeWaitsOnAll _
  | @splitPendingMutBorrow Ω₀ Ω₁ Ω₂ h_loan _ pipeId A_pipe _ τ_in v_gb R_reg pre_p suf_p hloan _ _ _ hnotInAbs hborTy _ hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe _ _ _ =>
    have habs_eq := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd₁
    have hwf₁ := hwf.of_update_not_insideAbs hnotInAbs hupd₁
    have hwf₂ : Ω₂.StaticRegionsWF := by
      cases hin : h_loan.insideAbs with
      | false => exact hwf₁.of_update_not_insideAbs hin hupd₂
      | true =>
        exact hwf₁.of_update_val_rule
          ((lookup_eq_of_abs_eq_of_insideAbs habs_eq hin).trans hloan) hupd₂
          (uniqueAbsIn_of_abs_eq habs_eq huniqLoan)
          ⟨fun h => by simp [Val.isStaticAbsVal, hborTy.1] at h, fun h => by simp [Val.isStaticShrPayload] at h⟩
    have hnc := (hwf₂.not_isStatic_of_projs_ne_nil (List.mem_of_find?_eq_some hpipe) (by rw [hpending]; simp)).2
    let newVals := A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1
    let newProjs := pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2
    exact (hwf₂.updateAbs_of_nonStatic (vals := newVals) (projs := newProjs) hpipe huniqPipe hnc).updateAbsNoPureShr_of_nonStatic
      (findAbs?_updateAbs_self hpipe newVals newProjs) (uniqueAbsAt_updateAbs huniqPipe newVals newProjs) hnc
  | @splitPendingMutBorrowMulti Ω₀ Ω₁ Ω₂ h_loan _ _ _ _ _ _ _ _ hloan _ _ _ hnotInAbs hborTy _ hupd₁ hupd₂ hpipes huniqLoan _ _ _ _ =>
    have habs_eq := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd₁
    have hwf₁ := hwf.of_update_not_insideAbs hnotInAbs hupd₁
    have hwf₂ : Ω₂.StaticRegionsWF := by
      cases hin : h_loan.insideAbs with
      | false => exact hwf₁.of_update_not_insideAbs hin hupd₂
      | true =>
        exact hwf₁.of_update_val_rule
          ((lookup_eq_of_abs_eq_of_insideAbs habs_eq hin).trans hloan) hupd₂
          (uniqueAbsIn_of_abs_eq habs_eq huniqLoan)
          ⟨fun h => by simp [Val.isStaticAbsVal, hborTy.1] at h, fun h => by simp [Val.isStaticShrPayload] at h⟩
    refine hwf₂.updateAbsListMulti fun t ht => ?_
    obtain ⟨A_pipe, hfind, huniqP, hprojsP, _⟩ := hpipes t ht
    exact ⟨A_pipe, hfind, huniqP, by rw [hprojsP]; simp⟩
  | dropStaticMut _ _ hnotInAbs _ _ _ _ _ _ hupd => exact hwf.of_update_not_insideAbs hnotInAbs hupd
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact hwf.updateAbsVals_sublist hA huniq fun v hv => by
      rw [hvals]; rcases List.mem_append.mp hv with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | @freezeStatic _ Ω₁ _ _ ℓ_s v_plain A _ pre suf _ _ hnotInAbs hplainTy hupd _ hA _ hvals _ _ huniq _ _ =>
    have hwf₁ := hwf.of_update_not_insideAbs hnotInAbs hupd
    refine hwf₁.updateAbsVals fun B hB heq hc v hv => ?_
    have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB heq; subst hBA
    have hall := ((RegionAbs.staticWF_iff B).mp (hwf₁ B hB hc).2).2.2.2.2
    rcases List.mem_append.mp hv with hpre | hsuf
    · rcases List.mem_append.mp hpre with hp | hmid
      · exact hall v (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp))
      · rw [List.mem_singleton.mp hmid]
        exact Val.isStaticAbsVal_loanShr_of_isPlainVal ℓ_s (Val.isPlainVal_of_hasPlainTy hplainTy)
    · exact hall v (by rw [hvals]; exact List.mem_append_right _ hsuf)
  | clearStaticAbs _ _ _ _ _ _ => exact hwf.removeAbs _

theorem ReorgITreeM.preserves_staticRegionsWF {E : LeanDev.ITree.Effect} {R : Type}
    {m : SymMode} {Ω Ω' : State} {k e : ContITree E R}
    (hreorg : ReorgITreeM m Ω Ω' k e) (hwf : Ω.StaticRegionsWF) : Ω'.StaticRegionsWF :=
  hreorg.toCoreI.preserves_staticRegionsWF hwf

theorem StateRelCoreI.preserves_staticRegionsWF {Ω_l Ω_r : State}
    (hrel : StateRelCoreI Ω_l Ω_r) (hwf : Ω_l.StaticRegionsWF) : Ω_r.StaticRegionsWF := by
  induction hrel with
  | refl => exact hwf
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hwf)
  | @toSymbolic _ _ _ v _ _ hlook hplain _ hupd _ _ huniq =>
    exact hwf.of_update_val_rule hlook hupd huniq
      ⟨fun h => by cases v <;> simp_all [Val.isPlainVal, Val.isStaticAbsVal], fun _ => ⟨rfl, fun _ => rfl⟩⟩
  | moveValue _ _ _ hnotInAbs hupd _ _ _ _ => exact (hwf.of_update_not_insideAbs hnotInAbs hupd).set _ _
  | toAbs _ htoAbs _ _ =>
    exact (hwf.erase _).pushAbsList fun A hA hc => by rw [htoAbs.not_contains_staticRegion A hA] at hc; cases hc
  | mergeAbs hA₀ hA₁ _ hmerge _ _ _ _ _ =>
    exact ((hwf.removeAbs _).removeAbs _).pushAbs
      (hmerge.preserves_staticRegionsWF
        (hwf _ (List.mem_of_find?_eq_some hA₀)) (hwf _ (List.mem_of_find?_eq_some hA₁)))
  | mergeAbsWaits hA₀ hA₁ _ hmerge _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ((((hwf.removeAbs _).removeAbs _).rewriteWaitsOnAll _ _).rewriteWaitsOnAll _ _).pushAbs
      (hmerge.preserves_staticRegionsWF
        (hwf _ (List.mem_of_find?_eq_some hA₀)) (hwf _ (List.mem_of_find?_eq_some hA₁)))
  | @mergeParentChildWaits Ω₀ A₀ A₁ A' hA₀ _ _ hchild _ _ _ hmerge _ _ _ _ _ _ _ _ _ _ =>
    have hnw₀ : A₀.staticWF = Bool.false := by
      cases hs : A₀.staticWF with
      | false => rfl
      | true => rw [((RegionAbs.staticWF_iff A₀).mp hs).2.1] at hchild; cases hchild
    have hnc₀ := hwf.not_contains_staticRegion_of_not_staticWF (List.mem_of_find?_eq_some hA₀) hnw₀
    have hnc₁ : A₁.regions.contains staticRegion = Bool.false := by
      have hcomp := hmerge.static_compat
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcomp
      rcases hcomp with ⟨_, h₁⟩ | ⟨hs₀, _⟩
      · exact h₁
      · rw [RegionAbs.contains_staticRegion_of_isStatic hs₀] at hnc₀; cases hnc₀
    have hncA' : ({ A' with edgeOutTys := A₀.edgeOutTys } : RegionAbs).regions.contains staticRegion = Bool.false := by
      dsimp only; rw [hmerge.regions_eq]
      cases hc : ((A₀.regions ++ A₁.regions).eraseDups).contains staticRegion with
      | false => rfl
      | true =>
        rw [List.contains_iff_mem, List.mem_eraseDups, List.mem_append] at hc
        rcases hc with h | h
        · rw [List.contains_iff_mem.mpr h] at hnc₀; cases hnc₀
        · rw [List.contains_iff_mem.mpr h] at hnc₁; cases hnc₁
    exact ((((hwf.removeAbs _).removeAbs _).rewriteWaitsOnAll _ _).rewriteWaitsOnAll _ _).pushAbs_nonStatic hncA'
  | absTaintNoPureShr hA _ huniq _ hnotStatic =>
    exact hwf.updateAbsNoPureShr_of_nonStatic hA huniq
      (hwf.not_contains_staticRegion_of_not_isStatic (List.mem_of_find?_eq_some hA) hnotStatic)
  | clearAbs _ _ _ _ _ => exact hwf.removeAbs _
  | freshMutLoan _ _ hupd _ _ _ hnotInAbs _ => exact (hwf.of_update_not_insideAbs hnotInAbs hupd).set _ _
  | freshSharedLoan hlook _ hupd hnotLoanShr huniq hnotStepShr hcan _ =>
    exact freshSharedLoan_preserves_staticRegionsWF hwf hlook hupd huniq hnotLoanShr hnotStepShr hcan
  | reborrowMutBorrow hlook _ hupd _ _ huniq _ =>
    exact (hwf.of_update_val_rule hlook hupd huniq
      ⟨fun h => by simp [Val.isStaticAbsVal] at h, fun h => by simp [Val.isStaticShrPayload] at h⟩).set _ _
  | freshSharedBorrow _ _ _ => exact hwf.set _ _
  | reborrowSharedLoan hlook hpart _ _ hupd _ hrew _ _ _ huniq _ _ _ hrewSplits hnoStaticReg =>
    have hwf₁ := hwf.of_update_val_rule hlook hupd huniq
      ⟨fun h => by
         simp only [Val.isStaticAbsVal, Bool.and_eq_true] at h
         have ⟨ho, _, hp⟩ := hpart.isStaticShrPayload_of_isStaticShrPayload h.2
         simp [Val.isStaticAbsVal, (ho h.1).2, hp],
       fun h => by
         simp only [Val.isStaticShrPayload, Bool.and_eq_true] at h
         have ⟨ho, _, hp⟩ := hpart.isStaticShrPayload_of_isStaticShrPayload h.2
         exact ⟨by simp [Val.isStaticShrPayload, (ho h.1).2, hp],
           fun ho_top => by simp [Val.outerLoanShr?] at ho_top⟩⟩
    exact (hrewSplits.preserves_staticRegionsWF (hrew.preserves_staticRegionsWF hwf₁)).pushAbs_nonStatic hnoStaticReg
  | absEndSharedLoan _ hlook _ hupd _ huniq _ hnotTopStatic =>
    exact hwf.of_update_endInnerSharedLoan hlook hupd huniq hnotTopStatic
  | absEndSharedLoanDrop hA hvals _ _ _ huniq _ =>
    exact hwf.updateAbsVals_sublist hA huniq fun v hv => by
      rw [hvals]; rcases List.mem_append.mp hv with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | absEndDupSharedBorrow hA hvals _ huniq =>
    exact hwf.updateAbsVals_sublist hA huniq fun v hv => by
      rw [hvals]; rcases List.mem_append.mp hv with hp | hs
      · rcases List.mem_append.mp hp with hp₀ | hm
        · exact List.mem_append_left _ (List.mem_append_left _ hp₀)
        · rw [List.mem_singleton.mp hm]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      · exact List.mem_append_right _ hs
  | reborrowSharedBorrow hloan hpart _ _ hupd hrew _ _ huniq _ _ _ hrewSplits hnoStaticReg =>
    have hwf₁ := hwf.of_update_val_rule hloan hupd huniq
      ⟨fun h => by
         simp only [Val.isStaticAbsVal, Bool.and_eq_true] at h
         have ⟨ho, hp, _⟩ := hpart.isStaticShrPayload_of_isStaticShrPayload h.2
         simp [Val.isStaticAbsVal, (ho h.1).1, hp],
       fun h => by
         simp only [Val.isStaticShrPayload, Bool.and_eq_true] at h
         have ⟨ho, hp, _⟩ := hpart.isStaticShrPayload_of_isStaticShrPayload h.2
         exact ⟨by simp [Val.isStaticShrPayload, (ho h.1).1, hp],
           fun ho_top => by simp [Val.outerLoanShr?] at ho_top⟩⟩
    exact (hrewSplits.preserves_staticRegionsWF (hrew.preserves_staticRegionsWF hwf₁)).pushAbs_nonStatic hnoStaticReg
  | absClearValue hA _ hvals huniq | absClearSymB hA hvals huniq =>
    exact hwf.updateAbsVals_sublist hA huniq fun v hv => by
      rw [hvals]; rcases List.mem_append.mp hv with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | @absDeconstructPair _ A v₀ v₁ _ _ hA hvals _ _ huniq =>
    refine hwf.updateAbsVals fun B hB heq hc => ?_
    have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB heq; subst hBA
    have hbad := ((RegionAbs.staticWF_iff B).mp (hwf B hB hc).2).2.2.2.2 (.pair v₀ v₁)
      (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    simp [Val.isStaticAbsVal] at hbad
  | @absDeconstructSum _ A w _ _ _ _ hA hw hvals _ huniq =>
    refine hwf.updateAbsVals fun B hB heq hc => ?_
    have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB heq; subst hBA
    have hbad := ((RegionAbs.staticWF_iff B).mp (hwf B hB hc).2).2.2.2.2 w
      (by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
    rcases hw with rfl | rfl <;> simp [Val.isStaticAbsVal] at hbad
  | anonValue _ _ => exact hwf.set _ _
  | absPerm hA hperm huniq => exact hwf.updateAbsVals_sublist hA huniq fun _ hv => hperm.mem_iff.mpr hv
  | @absPermProjs _ A _ hA hperm _ huniq =>
    refine hwf.updateAbsProjs_of_nonStatic hA huniq fun hc => ?_
    have hp := ((RegionAbs.staticWF_iff A).mp (hwf A (List.mem_of_find?_eq_some hA) hc).2).1
    rw [hp] at hperm; exact hperm.nil_eq.symm
  | substLoan _ _ => exact hwf.substLoan _ _
  | botCongr hlook hupd _ huniq _ =>
    exact hwf.of_update_val_rule hlook hupd huniq
      ⟨fun h => by simp [Val.isStaticAbsVal] at h, fun h => by simp [Val.isStaticShrPayload] at h⟩
  | borrowCongr hv hlook hupd _ huniq _ =>
    exact hwf.of_update_val_rule hlook hupd huniq
      ⟨fun h => by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Val.isStaticAbsVal] at h,
       fun h => by rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Val.isStaticShrPayload] at h⟩
  | toSymbolicWithBorrows _ _ _ _ _ _ hnotInAbs _ _ hupd _ _ _ _ _ _ _ _ hnoStaticReg _ =>
    exact (hwf.of_update_not_insideAbs hnotInAbs hupd).pushAbs_nonStatic hnoStaticReg
  | substSymB _ _ _ => exact hwf.substSymB _ _
  | joinNestedMutBor _ _ _ _ hnotInAbs _ _ _ hupd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnoStaticReg hnoStaticTy =>
    have hnc_dist := not_contains_staticRegion_distinctRegions hnoStaticTy
    exact (((hwf.of_update_not_insideAbs hnotInAbs hupd).pushAbs_nonStatic hnoStaticReg).pushAbs_nonStatic
      hnc_dist).pushAbs_nonStatic hnc_dist
  | @splitProjLoans _ A _ _ _ _ _ _ _ _ _ hA huniq hprojs _ _ _ _ _ _ _ _
  | @splitProjBorrows _ A _ _ _ _ _ _ _ _ _ hA huniq hprojs _ _ _ _ _ _ _ =>
    have hnc := (hwf.not_isStatic_of_projs_ne_nil (List.mem_of_find?_eq_some hA) (by rw [hprojs]; simp)).2
    exact hwf.updateAbsProjs_of_nonStatic hA huniq (fun hc => by rw [hnc] at hc; cases hc)
  | dropStaticMut _ _ hnotInAbs _ _ _ _ _ _ hupd | dropStaticShr _ _ hnotInAbs _ _ _ hupd =>
    exact hwf.of_update_not_insideAbs hnotInAbs hupd
  | dropStaticLoanMut hA _ hvals _ _ huniq =>
    exact hwf.updateAbsVals_sublist hA huniq fun v hv => by
      rw [hvals]; rcases List.mem_append.mp hv with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | introEmptyAbs _ hstaticReg =>
    refine hwf.pushAbs fun hc => ?_
    dsimp only at hc; simp only [hc, Bool.not_true, Bool.false_or] at hstaticReg
    exact ⟨hstaticReg, (RegionAbs.staticWF_iff _).mpr ⟨rfl, rfl, rfl, rfl, fun _ h => nomatch h⟩⟩

theorem StateRelITree.preserves_staticRegionsWF {E : LeanDev.ITree.Effect} {R : Type}
    {Ω_l Ω_r : State} {k_r k_l : ContITree E R}
    (hrel : StateRelITree Ω_l Ω_r k_r k_l) (hwf : Ω_l.StaticRegionsWF) : Ω_r.StaticRegionsWF :=
  hrel.toCoreI.preserves_staticRegionsWF hwf

theorem SymEvalStmtITree.preserves_staticRegionsWF {E : LeanDev.ITree.Effect}
    {prog : Prog} {fnEnv : FnEnv E} {R : Type}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {K : List (ContITree E R)} {k : ContITree E R}
    (heval : SymEvalStmtITree prog fnEnv Ω s S K k)
    (hwf : Ω.StaticRegionsWF) : ∀ r Ω_out, (r, Ω_out) ∈ S → Ω_out.StaticRegionsWF := by
  refine SymEvalStmtITree.rec
    (motive_1 := fun {_} Ω _ S _ _ _ => Ω.StaticRegionsWF → ∀ r Ω_out, (r, Ω_out) ∈ S → Ω_out.StaticRegionsWF)
    (motive_2 := fun {_} S₀ _ S _ _ _ =>
      (∀ r Ω₀, (r, Ω₀) ∈ S₀ → Ω₀.StaticRegionsWF) → ∀ r Ω_out, (r, Ω_out) ∈ S → Ω_out.StaticRegionsWF)
    (motive_3 := fun {_} S_body _ S _ _ _ =>
      (∀ r Ω₀, (r, Ω₀) ∈ S_body → Ω₀.StaticRegionsWF) → ∀ r Ω_out, (r, Ω_out) ∈ S → Ω_out.StaticRegionsWF)
    (fun hreorg _ ih hwf => ih (hreorg.preserves_staticRegionsWF hwf))
    (fun _ _ _ hwf _ _ hm => by cases List.mem_singleton.mp hm; exact hwf)
    (fun _ _ ih₀ ihc hwf => ihc (ih₀ hwf))
    (fun hcond _ _ ih hwf => ih (hcond.preserves_staticRegionsWF hwf))
    (fun hcond _ _ ih hwf => ih (hcond.preserves_staticRegionsWF hwf))
    (fun hcond _ _ _ _ ih₀ ih₁ hwf r Ω_out hm => by
      have hwf' := hcond.preserves_staticRegionsWF hwf
      rcases List.mem_append.mp hm with h₀ | h₁
      · exact ih₀ (hwf'.substSym _ rfl) r Ω_out h₀
      · exact ih₁ (hwf'.substSym _ rfl) r Ω_out h₁)
    (fun _ _ _ ih hwf => ih hwf)
    (fun _ _ _ _ _ _ ih₀ ih₁ hwf r Ω_out hm => by
      rcases List.mem_append.mp hm with h₀ | h₁
      · exact ih₀ (hwf.substSym _ rfl) r Ω_out h₀
      · exact ih₁ (hwf.substSym _ rfl) r Ω_out h₁)
    (fun _ _ hwf _ _ hm => by cases List.mem_singleton.mp hm; exact hwf)
    (fun hrv hres _ _ hupd _ _ _ _ _ _ _ hwf _ _ hm => by
      cases List.mem_singleton.mp hm
      exact ((hrv.preserves_staticRegionsWF hwf).of_update_not_insideAbs
        (hres.insideAbs_false_of_ne_imm (by decide)) hupd).set _ _)
    (fun _ _ _ hwf _ _ hm => by cases List.mem_singleton.mp hm; exact hwf)
    (fun _ _ _ hwf _ _ hm => by cases List.mem_singleton.mp hm; exact hwf)
    (fun _ _ _ _ _ hm => nomatch hm)
    (fun _ _ _ _ hwf _ _ hm => by cases List.mem_singleton.mp hm; exact hwf)
    (fun _ _ _ _ hwf _ _ hm => by cases List.mem_singleton.mp hm; exact hwf)
    (fun _ _ ihb ihc hwf => ihc (ihb hwf))
    (fun _ hargs hinst habs hres _ _ hupd _ _ _ _ _ _ _ _ _ _ _ hwf _ _ hm => by
      cases List.mem_singleton.mp hm
      have hwf_abs := habs ▸ hinst.preserves_staticRegionsWF (hargs.preserves_staticRegionsWF hwf)
      exact (hwf_abs.of_update_not_insideAbs (hres.insideAbs_false_of_ne_imm (by decide)) hupd).set _ _)
    (fun _ hargs hinst habs hres _ _ hupd _ _ _ _ _ _ _ _ _ _ _ hwf _ _ hm => by
      cases List.mem_singleton.mp hm
      have hwf_abs := habs ▸ hinst.preserves_staticRegionsWF (hargs.preserves_staticRegionsWF hwf)
      exact (hwf_abs.of_update_not_insideAbs (hres.insideAbs_false_of_ne_imm (by decide)) hupd).set _ _)
    (fun _ hargs hinst habs hres _ _ hupd _ _ _ _ _ _ _ _ _ _ _ hinst_p _ _ _ ih_unw hwf r Ω_out hm => by
      have hwf_n := hargs.preserves_staticRegionsWF hwf
      rcases List.mem_cons.mp hm with hEq | h_unw
      · cases hEq
        have hwf_abs := habs ▸ hinst.preserves_staticRegionsWF hwf_n
        exact (hwf_abs.of_update_not_insideAbs (hres.insideAbs_false_of_ne_imm (by decide)) hupd).set _ _
      · exact ih_unw (hinst_p.preserves_staticRegionsWF hwf_n) r Ω_out h_unw)
    (fun _ hargs hinst habs hres _ _ hupd _ _ _ _ _ _ _ _ _ _ _ hinst_p _ _ _ _ ih_unw hwf r Ω_out hm => by
      have hwf_n := hargs.preserves_staticRegionsWF hwf
      rcases List.mem_cons.mp hm with hEq | h_unw
      · cases hEq
        have hwf_abs := habs ▸ hinst.preserves_staticRegionsWF hwf_n
        exact (hwf_abs.of_update_not_insideAbs (hres.insideAbs_false_of_ne_imm (by decide)) hupd).set _ _
      · exact ih_unw (hinst_p.preserves_staticRegionsWF hwf_n) r Ω_out h_unw)
    (fun {Ω₀ Ω_m₀ Ω_m₁ h σ σ₀ σ₁ τ₀ τ₁ _ _ _ _ _ _ _ _} hlook _ _ hupd₀ hupd₁ huniq _ _ _ ih₀ ih₁ hwf r Ω_out hm => by
      have hwf₀ := (hwf.of_update_val_rule hlook hupd₀ huniq
        ⟨fun h => by simp [Val.isStaticAbsVal] at h,
         fun h => by simp [Val.isStaticShrPayload] at h⟩).expandSymSumLeftProjs σ σ₀ τ₀
      have hwf₁ := (hwf.of_update_val_rule hlook hupd₁ huniq
        ⟨fun h => by simp [Val.isStaticAbsVal] at h,
         fun h => by simp [Val.isStaticShrPayload] at h⟩).expandSymSumRightProjs σ σ₁ τ₁
      rcases List.mem_append.mp hm with h₀ | h₁
      · exact ih₀ hwf₀ r Ω_out h₀
      · exact ih₁ hwf₁ r Ω_out h₁)
    (fun _ _ _ _ hback ih hwf r Ω₁ hm => by
      obtain ⟨Ω₀', _, _, hm₀, hrel⟩ := hback r Ω₁ hm; exact hrel.preserves_staticRegionsWF (ih hwf r Ω₀' hm₀))
    (fun hinit _ _ _ hexit _ ihb ihc hwf =>
      ihc (fun r Ω' hm => ihb (hinit.preserves_staticRegionsWF hwf) r Ω' (hexit r Ω' hm)))
    (fun _ _ _ _ hback ih hwf r Ω₁ hm => by
      obtain ⟨Ω₀', _, _, hm₀, hreorg⟩ := hback r Ω₁ hm; exact hreorg.preserves_staticRegionsWF (ih hwf r Ω₀' hm₀))
    (fun _ _ ih hwf => ih hwf)
    (fun _ _ _ _ _ hm => by cases hm)
    (fun _ _ ih₁ ihr hwf₀ r Ω_out hm => by
      rcases List.mem_append.mp hm with h₁ | hr
      · exact ih₁ (hwf₀ .unit _ List.mem_cons_self) r Ω_out h₁
      · exact ihr (fun r' Ω' h' => hwf₀ r' Ω' (List.mem_cons_of_mem _ h')) r Ω_out hr)
    (fun _ _ ihr hwf₀ r Ω_out hm => by
      rcases List.mem_cons.mp hm with hEq | hr
      · cases hEq; exact hwf₀ _ _ List.mem_cons_self
      · exact ihr (fun r' Ω' h' => hwf₀ r' Ω' (List.mem_cons_of_mem _ h')) r Ω_out hr)
    (fun _ _ _ _ _ hm => by cases hm)
    (fun _ ihr hwf₀ r Ω_out hm => by
      rcases List.mem_cons.mp hm with hEq | hr
      · cases hEq; exact hwf₀ _ _ List.mem_cons_self
      · exact ihr (fun r' Ω' h' => hwf₀ r' Ω' (List.mem_cons_of_mem _ h')) r Ω_out hr)
    (fun _ ihr hwf₀ r Ω_out hm => by
      rcases List.mem_cons.mp hm with hEq | hr
      · cases hEq; exact hwf₀ _ _ List.mem_cons_self
      · exact ihr (fun r' Ω' h' => hwf₀ r' Ω' (List.mem_cons_of_mem _ h')) r Ω_out hr)
    (fun _ _ ihl ihr hwf₀ r Ω_out hm => by
      rcases List.mem_append.mp hm with hl | hr
      · exact ihl (hwf₀ _ _ List.mem_cons_self) r Ω_out hl
      · exact ihr (fun r' Ω' h' => hwf₀ r' Ω' (List.mem_cons_of_mem _ h')) r Ω_out hr)
    (fun _ ihr hwf₀ r Ω_out hm => by
      rcases List.mem_cons.mp hm with hEq | hr
      · cases hEq; exact hwf₀ _ _ List.mem_cons_self
      · exact ihr (fun r' Ω' h' => hwf₀ r' Ω' (List.mem_cons_of_mem _ h')) r Ω_out hr)
    (fun _ ihr hwf₀ r Ω_out hm => by
      rcases List.mem_cons.mp hm with hEq | hr
      · cases hEq; exact hwf₀ _ _ List.mem_cons_self
      · exact ihr (fun r' Ω' h' => hwf₀ r' Ω' (List.mem_cons_of_mem _ h')) r Ω_out hr)
    (fun _ ihr hwf₀ r Ω_out hm => by
      rcases List.mem_cons.mp hm with hEq | hr
      · cases hEq; exact hwf₀ _ _ List.mem_cons_self
      · exact ihr (fun r' Ω' h' => hwf₀ r' Ω' (List.mem_cons_of_mem _ h')) r Ω_out hr)
    heval hwf

/-! ## 4. Standalone W3 (`IrisWP`) `PendingProjWF`, `findSharedLoanVal?`, & `regionsStaticWF` Helpers -/

private theorem valHoleAdditive_treeSum_fLoanMut (ℓ : Loan) :
    ValHoleAdditive (fun v => v.treeSum (fLoanMut ℓ)) where
  pair_add _ _ := by simp [Val.treeSum]
  left_eq _ _ := by simp [Val.treeSum]
  right_eq _ _ := by simp [Val.treeSum]
  borrowMut_ge _ _ := by simp [Val.treeSum, fLoanMut]
  borrowMut_diff _ _ _ := by simp [Val.treeSum, fLoanMut]; omega
  loanShr_ge _ _ := by simp [Val.treeSum, fLoanMut]
  loanShr_diff _ _ _ := by simp [Val.treeSum, fLoanMut]; omega

private theorem pendingProjWF_of_env_hole_to_bot {Ω Ω' : State} {h : Hole} {u : Val} {τ_b : Ty}
    (hlook : Ω.lookup h = some u) (hnotInAbs : h.insideAbs = Bool.false)
    (hupd : Ω.update h (.bot τ_b) = some Ω')
    (hu_zero : ∀ ℓ', u.treeSum (fLoanMut ℓ') = 0) (hwf : Ω.PendingProjWF) : Ω'.PendingProjWF := by
  have habs : Ω'.abs = Ω.abs := State.update_abs_eq_of_not_insideAbs hnotInAbs hupd
  exact {
    loan_ty := fun A hA => hwf.loan_ty A (habs ▸ hA)
    loan_borrow := fun A hA ℓ τ R hp => by
      obtain ⟨B, hB, hbm, hBw⟩ := hwf.loan_borrow A (habs ▸ hA) ℓ τ R hp; exact ⟨B, habs ▸ hB, hbm, hBw⟩
    borrow_ty := fun A hA => hwf.borrow_ty A (habs ▸ hA)
    borrow_loan := fun A hA ℓ τ R hp => by
      obtain ⟨id₀, v₀, v_new, hid₀, hset, _, hbal⟩ :=
        (state_update_hole_balance (valHoleAdditive_treeSum_fLoanMut ℓ) hlook hupd
          (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)).1 hnotInAbs
      rcases hwf.borrow_loan A (habs ▸ hA) ℓ τ R hp with ⟨id, z, hid, hz⟩ | ⟨B, hB, hb⟩
      · by_cases he : id = id₀
        · subst he; rw [hid₀] at hid; cases hid
          have hpz := (Val.containsLoanMut_iff_treeSum_pos ℓ v₀).mp hz
          have huz := hu_zero ℓ
          have hbot : (Val.bot τ_b).treeSum (fLoanMut ℓ) = 0 := rfl
          exact .inl ⟨id, v_new, by rw [hset, State.set_self],
            (Val.containsLoanMut_iff_treeSum_pos ℓ v_new).mpr (by omega)⟩
        · exact .inl ⟨id, z, by rw [hset, State.set_ne _ _ he, hid], hz⟩
      · exact .inr ⟨B, habs ▸ hB, hb⟩
  }

theorem dropStaticMut_preserves_pendingProjWF {Ω Ω' : State} {h : Hole} {ℓ₀ : Loan} {v_plain : Val}
    (hlook : Ω.lookup h = some (.borrowMut ℓ₀ v_plain)) (hnotInAbs : h.insideAbs = Bool.false)
    (hplain : v_plain.isPlainVal = Bool.true)
    (hupd : Ω.update h (.bot (.refMut 0 v_plain.ty)) = some Ω') (hwf : Ω.PendingProjWF) : Ω'.PendingProjWF :=
  pendingProjWF_of_env_hole_to_bot hlook hnotInAbs hupd
    (fun ℓ' => by simp [Val.treeSum, fLoanMut, (val_treeSum_zero_of_isPlainVal hplain ℓ').2.1]) hwf

theorem clearStaticAbs_preserves_pendingProjWF {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (hempty : A.vals = [] ∧ A.projs = [])
    (hnoWaiter : ∀ B ∈ Ω.abs, A.absId ∉ B.waitsOn) (huniq : Ω.UniqueAbsAt A.absId)
    (hwf : Ω.PendingProjWF) : (Ω.removeAbs A.absId).PendingProjWF :=
  StateRelITree.clearAbs_preserves_pendingProjWF hA hempty hnoWaiter huniq hwf

theorem freezeStatic_preserves_pendingProjWF {Ω Ω₁ : State} {h_bor : Hole}
    {ℓ_leak ℓ_s : Loan} {v_plain : Val} {A : RegionAbs} {τ : Ty} {pre suf : List Val}
    (hlook : Ω.lookup h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)))
    (hnotInAbs : h_bor.insideAbs = Bool.false) (hplainTy : v_plain.hasPlainTy τ = Bool.true)
    (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁)
    (hA : Ω₁.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf)
    (huniq : Ω₁.UniqueAbsAt A.absId)
    (hfreshLeak : (Ω₁.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ_leak) (hwf : Ω.PendingProjWF) :
    (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)).PendingProjWF := by
  have hplain := Val.isPlainVal_of_hasPlainTy hplainTy
  have hwf₁ : Ω₁.PendingProjWF := pendingProjWF_of_env_hole_to_bot hlook hnotInAbs hupd
    (fun ℓ' => by simp [Val.treeSum, fLoanMut, (val_treeSum_zero_of_isPlainVal hplain ℓ').2.1]) hwf
  have hwf_drop := dropStaticLoanMut_preserves_pendingProjWF hA hvals hfreshLeak huniq hwf₁
  exact {
    loan_ty := fun B' hB' ℓ' τ' R' hp => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      exact hwf₁.loan_ty B hB ℓ' τ' R' (by split at hp <;> exact hp)
    loan_borrow := fun B' hB' ℓ' τ' R' hp => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      have hpB : AbsProj.pendingProjLoans ℓ' τ' R' ∈ B.projs := by split at hp <;> exact hp
      obtain ⟨C, hC, hbm, hCw⟩ := hwf_drop.loan_borrow
        (if B.absId == A.absId then { B with vals := pre ++ suf } else B)
        (List.mem_map.mpr ⟨B, hB, rfl⟩) ℓ' τ' R' (by split <;> exact hpB)
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      have hCw₀ : C₀.absId ∈ B.waitsOn := by split at hCw <;> (try split at hCw) <;> exact hCw
      refine ⟨_, List.mem_map.mpr ⟨C₀, hC₀, rfl⟩, ?_, by split <;> (try split) <;> exact hCw₀⟩
      by_cases he : (C₀.absId == A.absId) = Bool.true
      · simp only [he, ↓reduceIte] at hbm ⊢
        rcases List.mem_append.mp hbm with hp₀ | hs₀
        · exact List.mem_append_left _ (List.mem_append_left _ hp₀)
        · exact List.mem_append_right _ hs₀
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hbm ⊢; exact hbm
    borrow_ty := fun B' hB' ℓ' τ' R' hp => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      exact hwf₁.borrow_ty B hB ℓ' τ' R' (by split at hp <;> exact hp)
    borrow_loan := fun B' hB' ℓ' τ' R' hp => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      have hpB : AbsProj.pendingProjBorrows ℓ' τ' R' ∈ B.projs := by split at hp <;> exact hp
      rcases hwf_drop.borrow_loan
          (if B.absId == A.absId then { B with vals := pre ++ suf } else B)
          (List.mem_map.mpr ⟨B, hB, rfl⟩) ℓ' τ' R' (by split <;> exact hpB) with
        ⟨id, z, hid, hz⟩ | ⟨C, hC, hc⟩
      · exact .inl ⟨id, z, hid, hz⟩
      · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        refine .inr ⟨_, List.mem_map.mpr ⟨C₀, hC₀, rfl⟩, ?_⟩
        by_cases he : (C₀.absId == A.absId) = Bool.true
        · simp only [he, ↓reduceIte, RegionAbs.containsLoanMut, List.any_append, List.any_cons,
            List.any_nil, Bool.or_false, Bool.or_eq_true] at hc ⊢
          rcases hc with hp₀ | hs₀
          · exact .inl (.inl hp₀)
          · exact .inr hs₀
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hc
  }

private theorem findSharedLoan?_eq_none_of_isPlainVal {v : Val}
    (hp : v.isPlainVal = Bool.true) (ℓ : Loan) : v.findSharedLoan? ℓ = none :=
  Val.findSharedLoan?_eq_none_iff.mpr (val_treeSum_zero_of_isPlainVal hp ℓ).2.2.2.2.2.1

theorem dropStaticMut_findSharedLoanVal? {Ω Ω' : State} {h : Hole} {ℓ₀ : Loan} {v_plain : Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hlook : Ω.lookup h = some (.borrowMut ℓ₀ v_plain)) (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hplain : v_plain.isPlainVal = Bool.true)
    (hupd : Ω.update h (.bot (.refMut 0 v_plain.ty)) = some Ω') (ℓ : Loan) :
    Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
  update_preserves_findSharedLoanVal?_of_find_eq hall hu
    (insideSharedValue_false_of_insideBorrowedValue_false hnotInBor) hlook hupd (Nat.zero_le _)
    (by simp [Val.findSharedLoan?, findSharedLoan?_eq_none_of_isPlainVal hplain ℓ])

theorem dropStaticShr_findSharedLoanVal? {Ω Ω' : State} {h : Hole} {ℓ₀ : Loan} {τ₀ : Ty}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hlook : Ω.lookup h = some (.borrowShr ℓ₀ τ₀)) (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hupd : Ω.update h (.bot (.ref 0 τ₀)) = some Ω') (ℓ : Loan) :
    Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
  update_preserves_findSharedLoanVal?_of_find_eq hall hu
    (insideSharedValue_false_of_insideBorrowedValue_false hnotInBor) hlook hupd (Nat.zero_le _) rfl

theorem clearStaticAbs_findSharedLoanVal? {Ω : State} {A : RegionAbs}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hA : Ω.findAbs? A.absId = some A) (hempty : A.vals = [] ∧ A.projs = []) (ℓ : Loan) :
    (Ω.removeAbs A.absId).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
  findSharedLoanVal?_clearAbs hall hu hA hempty ℓ

theorem dropStaticLoanMut_findSharedLoanVal? {Ω : State} {A : RegionAbs}
    {ℓ₀ : Loan} {τ₀ : Ty} {pre suf : List Val}
    (hu : Ω.UniqueLoanShr) (hA : Ω.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.loanMut ℓ₀ τ₀] ++ suf) (huniq : Ω.UniqueAbsAt A.absId) (ℓ : Loan) :
    (Ω.updateAbsVals A.absId (pre ++ suf)).findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ := by
  have hu' := (dropStaticLoanMut_preserves_baseWF hA hvals huniq).2.2.2.2.2.2.2.2.2 hu
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff (hu' ℓ), State.findSharedLoanVal?_eq_some_iff (hu ℓ)]
  constructor
  · rintro (hE | ⟨B', hB', z, hz, hf⟩)
    · exact .inl hE
    · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases he : (B.absId == A.absId) = Bool.true
      · simp only [he, ↓reduceIte] at hz
        have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        refine .inr ⟨B, hB, z, ?_, hf⟩
        rw [hvals]; rcases List.mem_append.mp hz with hp | hs
        · exact List.mem_append_left _ (List.mem_append_left _ hp)
        · exact List.mem_append_right _ hs
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz; exact .inr ⟨B, hB, z, hz, hf⟩
  · rintro (hE | ⟨B, hB, z, hz, hf⟩)
    · exact .inl hE
    · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, z, ?_, hf⟩
      by_cases he : (B.absId == A.absId) = Bool.true
      · simp only [he, ↓reduceIte]
        have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
        rw [hvals] at hz; rcases List.mem_append.mp hz with hpre | hs
        · rcases List.mem_append.mp hpre with hp | hmid
          · exact List.mem_append_left _ hp
          · rw [List.mem_singleton.mp hmid] at hf; cases hf
        · exact List.mem_append_right _ hs
      · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hz

theorem introEmptyAbs_findSharedLoanVal? {Ω : State} {absId : AbsId} {regions : List RegionVar}
    (hfresh : Ω.FreshAbsId absId) (hu : Ω.UniqueLoanShr) (ℓ : Loan) :
    (Ω.pushAbs { absId := absId, regions := regions, vals := [] }).findSharedLoanVal? ℓ =
      Ω.findSharedLoanVal? ℓ := by
  have hu' := (introEmptyAbs_preserves_baseWF (regions := regions) hfresh).2.2.2.2.2.2.2.2.2 hu
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff (hu' ℓ), State.findSharedLoanVal?_eq_some_iff (hu ℓ)]
  refine ⟨?_, fun h => h.imp id fun ⟨B, hB, z, hz, hf⟩ => ⟨B, List.mem_append_left _ hB, z, hz, hf⟩⟩
  rintro (hE | ⟨B, hB, z, hz, hf⟩)
  · exact .inl hE
  · rcases List.mem_append.mp hB with hB | hB
    · exact .inr ⟨B, hB, z, hz, hf⟩
    · rw [List.mem_singleton.mp hB] at hz; cases hz

theorem freezeStatic_findSharedLoanVal? {Ω Ω₁ : State} {h_bor : Hole}
    {ℓ_leak ℓ_s : Loan} {v_plain : Val} {A : RegionAbs} {τ : Ty} {pre suf : List Val}
    (hall : Ω.AllUniqueAbs) (hu : Ω.UniqueLoanShr)
    (hlook : Ω.lookup h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)))
    (hnotInBor : h_bor.insideBorrowedValue = Bool.false) (hnotInAbs : h_bor.insideAbs = Bool.false)
    (hplainTy : v_plain.hasPlainTy τ = Bool.true)
    (hupd : Ω.update h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁)
    (hA : Ω₁.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf)
    (huniq : Ω₁.UniqueAbsAt A.absId) (ℓ : Loan) :
    (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf)).findSharedLoanVal? ℓ =
      Ω.findSharedLoanVal? ℓ := by
  have hplain := Val.isPlainVal_of_hasPlainTy hplainTy
  have hu' := (freezeStatic_preserves_baseWF hlook hnotInBor hnotInAbs hplainTy hupd hA hvals huniq).2.2.2.2.2.2.2.2.2 hu
  by_cases hℓ : ℓ = ℓ_s
  · subst hℓ
    rw [State.findSharedLoanVal?_of_lookup (w := v_plain) (hu ℓ) hlook (hall.uniqueAbsIn h_bor)
      (by simp [Val.findSharedLoan?])]
    exact (State.findSharedLoanVal?_eq_some_iff (hu' ℓ)).mpr
      (.inr ⟨{ A with vals := pre ++ [.loanShr ℓ v_plain] ++ suf },
        List.mem_map.mpr ⟨A, List.mem_of_find?_eq_some hA, by simp⟩,
        .loanShr ℓ v_plain,
        List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
        by simp [Val.findSharedLoan?]⟩)
  · have hne : (ℓ_s == ℓ) = Bool.false := beq_false_of_ne (Ne.symm hℓ)
    have hu₁ := (dropStaticBor_preserves_baseWF hlook hnotInBor hnotInAbs hupd).2.2.2.2.2.2.2.2.2 hu
    have h₁ : Ω₁.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ :=
      update_preserves_findSharedLoanVal?_of_find_eq hall hu
        (insideSharedValue_false_of_insideBorrowedValue_false hnotInBor) hlook hupd (Nat.zero_le _)
        (by simp [Val.findSharedLoan?, hne, findSharedLoan?_eq_none_of_isPlainVal hplain ℓ])
    rw [← h₁]; apply Option.ext; intro w
    rw [State.findSharedLoanVal?_eq_some_iff (hu' ℓ), State.findSharedLoanVal?_eq_some_iff (hu₁ ℓ)]
    constructor
    · rintro (hE | ⟨B', hB', z, hz, hf⟩)
      · exact .inl hE
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        by_cases he : (B.absId == A.absId) = Bool.true
        · simp only [he, ↓reduceIte] at hz
          have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
          rcases List.mem_append.mp hz with hpre | hs
          · rcases List.mem_append.mp hpre with hp | hmid
            · exact .inr ⟨B, hB, z, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp), hf⟩
            · rw [List.mem_singleton.mp hmid] at hf
              simp [Val.findSharedLoan?, hne, findSharedLoan?_eq_none_of_isPlainVal hplain ℓ] at hf
          · exact .inr ⟨B, hB, z, by rw [hvals]; exact List.mem_append_right _ hs, hf⟩
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte] at hz; exact .inr ⟨B, hB, z, hz, hf⟩
    · rintro (hE | ⟨B, hB, z, hz, hf⟩)
      · exact .inl hE
      · refine .inr ⟨_, List.mem_map.mpr ⟨B, hB, rfl⟩, z, ?_, hf⟩
        by_cases he : (B.absId == A.absId) = Bool.true
        · simp only [he, ↓reduceIte]
          have hBA := State.eq_of_findAbs?_of_uniqueAbsAt hA huniq hB he; subst hBA
          rw [hvals] at hz; rcases List.mem_append.mp hz with hpre | hs
          · rcases List.mem_append.mp hpre with hp | hmid
            · exact List.mem_append_left _ (List.mem_append_left _ hp)
            · rw [List.mem_singleton.mp hmid] at hf; cases hf
          · exact List.mem_append_right _ hs
        · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte]; exact hz

theorem InitSym.borrowsHaveLoan_of_regionsStaticWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) (hwf : fd.regionsStaticWF = Bool.true) :
    Ω₀.EnvBorrowsHaveLoan ∧ Ω₀.SharedLoansBorrowsHaveLoan :=
  hinit.borrowsHaveLoan (FunDecl.regionsStaticWF_params_nonStaticRegions hwf)

theorem InitSymDag.borrowsHaveLoan_of_regionsStaticWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSymDag fd absIds A_ext paramVals Ω₀) (hwf : fd.regionsStaticWF = Bool.true) :
    Ω₀.EnvBorrowsHaveLoan ∧ Ω₀.SharedLoansBorrowsHaveLoan :=
  hinit.borrowsHaveLoan (FunDecl.regionsStaticWF_params_nonStaticRegions hwf)

theorem InitSym.pendingProjWF_of_regionsStaticWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) (hwf : fd.regionsStaticWF = Bool.true) :
    Ω₀.PendingProjWF :=
  hinit.pendingProjWF (FunDecl.regionsStaticWF_params_nonStaticRegions hwf)

theorem InitSymDag.pendingProjWF_of_regionsStaticWF {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (hinit : InitSymDag fd absIds A_ext paramVals Ω₀) (hwf : fd.regionsStaticWF = Bool.true) :
    Ω₀.PendingProjWF :=
  hinit.pendingProjWF (FunDecl.regionsStaticWF_params_nonStaticRegions hwf)

end LeanDev.LLBCSharp
