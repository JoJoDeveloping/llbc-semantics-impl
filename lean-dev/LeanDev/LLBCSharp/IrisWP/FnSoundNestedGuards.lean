import LeanDev.LLBCSharp.IrisWP.FnSoundNestedTop

/-!
# Stage 1b Function-Exit Guards (`FnSoundNestedGuards`)

Defines the decidable exit-signature predicate `FunDecl.stage1bExitSigOK` (and its helper
`FunDecl.innerPerOuterLe1`) and proves `stage1bExitGuards_of_finalSym`, which derives all
non-vacuous exit guards required by `finalSym_mkNested_exit_to_funSpecPostNested` from:
- `ProjOutputNested` and `mutBeforeSymProj` on `FinalSym.mkNested`,
- `wellShapedNested2Sig`, and
- `FunDecl.stage1bExitSigOK = Bool.true`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

/-! ## Section 1: Decidable Exit-Signature Predicates -/

/-- Decidable check that each declared region is the outer parent of at most one inner region. -/
def _root_.LeanDev.LLBCSharp.FunDecl.innerPerOuterLe1 (fd : FunDecl) : Bool :=
  fd.regions.all fun ρ_out =>
    decide ((fd.nestedInnerRegions.filter fun ρ_in =>
      (fd.outerRegionsOfInner ρ_in).contains ρ_out).length ≤ 1)

/-- Decidable Stage 1b exit-signature guard: either flat (`nestedInnerRegions = []`),
    or return type has no borrows, parameters have no shared borrows, and `innerPerOuterLe1`. -/
def _root_.LeanDev.LLBCSharp.FunDecl.stage1bExitSigOK (fd : FunDecl) : Bool :=
  fd.nestedInnerRegions.isEmpty ||
    (!fd.retTy.hasBorrows && !(fd.params.any fun p => p.2.hasShrBorrows) && fd.innerPerOuterLe1)

/-! ## Section 2: Structural & Exit-Guard Lemmas -/

theorem wellShapedNested2Sig_outer_le1 {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty}
    {paramKP : List (Nat × List RegionVar)}
    (hws2 : wellShapedNested2Sig regions paramTys retTy paramKP = Bool.true) :
    ∀ ρ ∈ nestedInnerRegionsOf regions paramTys retTy,
      (outerRegionsOfInnerTys paramTys retTy ρ).length ≤ 1 := by
  by_cases hne : nestedInnerRegionsOf regions paramTys retTy = []
  · intro ρ hρ; rw [hne] at hρ; cases hρ
  · have hne_f : (nestedInnerRegionsOf regions paramTys retTy).isEmpty = Bool.false :=
      List.isEmpty_eq_false_iff.mpr hne
    dsimp only [wellShapedNested2Sig] at hws2
    rw [hne_f] at hws2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hws2
    intro ρ hρ
    exact decide_eq_true_eq.mp (hws2.1.2 ρ hρ).2

theorem sortedMutThenSymProj_of_mutBeforeSymProj :
    ∀ {ls : List InternalLink}, InternalLink.mutBeforeSymProj ls = Bool.true →
      sortedMutThenSymProj ls ∧
      ∀ l ∈ ls, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ
  | [], _ => ⟨trivial, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | .mutLoan ℓ τ :: rest, h => by
    simp only [InternalLink.mutBeforeSymProj, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hsort, hmem⟩ := sortedMutThenSymProj_of_mutBeforeSymProj h.2
    refine ⟨⟨h.1, hsort⟩, fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | htl
    · exact .inl ⟨ℓ, τ, rfl, h.1⟩
    · exact hmem l htl
  | .symProj σ τ :: rest, h => by
    simp only [InternalLink.mutBeforeSymProj, Bool.and_eq_true, List.all_eq_true] at h
    have hrest : ∀ l ∈ rest, ∃ σ' τ', l = .symProj σ' τ' := fun l hl => by
      have h' := h.2 l hl
      cases l with
      | symProj σ' τ' => exact ⟨σ', τ', rfl⟩
      | mutLoan _ _ | pendingMut _ _ => simp at h'
    refine ⟨hrest, fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | htl
    · exact .inr ⟨σ, τ, rfl⟩
    · exact .inr (hrest l htl)
  | .pendingMut _ _ :: _, h => by
    simp [InternalLink.mutBeforeSymProj] at h

theorem ProjOutput.projs_nil_of_noBorrows {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj}
    (h : ProjOutput Ω τ v A) (hnb : τ.hasBorrows = Bool.false) : ∀ r, A r = ([], []) := by
  induction h with
  | symbolic _ _ => intro _; rfl
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    intro r
    simp [ih₀ hnb.1 r, ih₁ hnb.2 r]
  | shared | «mut» => simp [Ty.hasBorrows] at hnb
  | symProj hbor => rw [hbor] at hnb; cases hnb

theorem ProjOutputNested.pipe_nil_of_noBorrows {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v A P) (hnb : τ.hasBorrows = Bool.false) : ∀ r, P r = [] := by
  induction h with
  | base _ => intro _; rfl
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    intro r
    simp [ih₀ hnb.1 r, ih₁ hnb.2 r]
  | refMutNested => simp [Ty.hasBorrows] at hnb

theorem ProjOutputNested.main_nil_of_noBorrows {Ω : State} {τ : Ty} {v : Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v A P) (hnb : τ.hasBorrows = Bool.false) : ∀ r, (A r).2 = [] := by
  induction h with
  | base hb =>
    intro r
    rw [ProjOutput.projs_nil_of_noBorrows hb hnb r]
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    intro r
    simp [ih₀ hnb.1 r, ih₁ hnb.2 r]
  | refMutNested => simp [Ty.hasBorrows] at hnb

theorem _root_.LeanDev.LLBCSharp.Ty.nestedMutInnerDataTysForOuter_nil_of_noBorrows
    {τ : Ty} (hnb : τ.hasBorrows = Bool.false) :
    ∀ ρ_out ρ_in, τ.nestedMutInnerDataTysForOuter ρ_out ρ_in = [] := by
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    intro ρ_out ρ_in
    simp [Ty.nestedMutInnerDataTysForOuter, ih₀ hnb.1, ih₁ hnb.2]
  | refMut _ _ => simp [Ty.hasBorrows] at hnb
  | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
    intro _ _; rfl

theorem _root_.LeanDev.LLBCSharp.FunDecl.outerChildDataTysAt_nil_of_noBorrows {fd : FunDecl}
    (hnb : fd.retTy.hasBorrows = Bool.false) : ∀ r, fd.outerChildDataTysAt r = [] := by
  intro r
  dsimp only [FunDecl.outerChildDataTysAt]
  rw [List.flatMap_eq_nil_iff]
  intro ρ_in _
  exact fd.retTy.nestedMutInnerDataTysForOuter_nil_of_noBorrows hnb r ρ_in

theorem _root_.LeanDev.LLBCSharp.FunDecl.filter_length_le1_of_innerPerOuterLe1 {fd : FunDecl}
    (h : fd.innerPerOuterLe1 = Bool.true)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy fd.paramKeyPreserving = Bool.true) :
    ∀ ρ_out, (fd.nestedInnerRegions.filter fun ρ_in => (fd.outerRegionsOfInner ρ_in).contains ρ_out).length ≤ 1 := by
  intro ρ_out
  by_cases hreg : ρ_out ∈ fd.regions
  · dsimp only [FunDecl.innerPerOuterLe1] at h
    rw [List.all_eq_true] at h
    exact decide_eq_true_eq.mp (h ρ_out hreg)
  · by_cases hne : fd.nestedInnerRegions = []
    · simp [hne]
    · have hne' : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] := by
        simpa [nestedInnerRegionsOf_eq, FunDecl.nestedInnerRegions] using hne
      have hfacts := (wellShapedNested2Sig_facts hne' hws2).1
      have hem : (fd.nestedInnerRegions.filter fun ρ_in =>
          (fd.outerRegionsOfInner ρ_in).contains ρ_out) = [] := by
        rw [List.filter_eq_nil_iff]
        intro ρ_in hρ_in hc
        have hρ_in' : ρ_in ∈ nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
          simpa [nestedInnerRegionsOf_eq, FunDecl.nestedInnerRegions] using hρ_in
        have hρ_out' : ρ_out ∈ outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ_in := by
          rw [outerRegionsOfInnerTys_eq]
          exact List.contains_iff_mem.mp (by simpa [FunDecl.outerRegionsOfInner] using hc)
        exact hreg (hfacts ρ_in hρ_in' ρ_out hρ_out').1
      rw [hem]
      exact Nat.zero_le _

theorem _root_.LeanDev.LLBCSharp.FunDecl.stage1bExitSigOK_params_noShr {fd : FunDecl}
    (hexit : fd.stage1bExitSigOK = Bool.true) (hne : fd.nestedInnerRegions ≠ []) :
    (fd.params.any fun p => p.2.hasShrBorrows) = Bool.false := by
  dsimp only [FunDecl.stage1bExitSigOK] at hexit
  rw [List.isEmpty_eq_false_iff.mpr hne] at hexit
  simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hexit
  exact hexit.1.2

/-! ## Section 3: Main Exit-Guard Bundle -/

theorem stage1bExitGuards_of_finalSym {fd : FunDecl} {Ω₀ : State} {v_out : Val}
    {A_out_ret_main : RegionVar → List Val × List AbsProj} {A_out_ret_pipe : RegionVar → List AbsProj}
    {links : RegionVar → List InternalLink}
    (hret₀ : ProjOutputNested Ω₀ fd.retTy v_out A_out_ret_main A_out_ret_pipe)
    (houter_links : ∀ ρ, ρ ∉ fd.nestedInnerRegions → links ρ = [])
    (hlinksOrder : ∀ ρ ∈ fd.nestedInnerRegions, InternalLink.mutBeforeSymProj (links ρ) = Bool.true)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy fd.paramKeyPreserving = Bool.true)
    (hexit : fd.stage1bExitSigOK = Bool.true)
    (hne : fd.nestedInnerRegions ≠ []) :
    (∀ r, r ∉ fd.nestedInnerRegions → links r = []) ∧
    (∀ r, r ∉ fd.nestedInnerRegions → fd.outerChildDataTysAt r = []) ∧
    (∀ r ∈ fd.nestedInnerRegions, A_out_ret_pipe r = []) ∧
    (∀ r ∈ fd.nestedInnerRegions, (fd.outerRegionsOfInner r).length ≤ 1) ∧
    (∀ ρ_out, (fd.nestedInnerRegions.filter fun ρ_in => (fd.outerRegionsOfInner ρ_in).contains ρ_out).length ≤ 1) ∧
    (∀ r ∈ fd.nestedInnerRegions,
      sortedMutThenSymProj (links r) ∧
      ∀ l ∈ links r, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ) ∧
    (∀ r ∈ fd.nestedInnerRegions, (A_out_ret_main r).2 = [] ∨ ∀ l ∈ links r, ∃ σ τ, l = .symProj σ τ) := by
  dsimp only [FunDecl.stage1bExitSigOK] at hexit
  rw [List.isEmpty_eq_false_iff.mpr hne] at hexit
  simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hexit
  obtain ⟨⟨hret_nb, _⟩, hper_le1⟩ := hexit
  refine ⟨houter_links, fun r _ => fd.outerChildDataTysAt_nil_of_noBorrows hret_nb r,
    fun r _ => ProjOutputNested.pipe_nil_of_noBorrows hret₀ hret_nb r, fun r hr => ?_,
    fd.filter_length_le1_of_innerPerOuterLe1 hper_le1 hws2,
    fun r hr => sortedMutThenSymProj_of_mutBeforeSymProj (hlinksOrder r hr),
    fun r _ => .inl (ProjOutputNested.main_nil_of_noBorrows hret₀ hret_nb r)⟩
  dsimp only [FunDecl.outerRegionsOfInner]
  rw [← outerRegionsOfInnerTys_eq]
  refine wellShapedNested2Sig_outer_le1 hws2 r ?_
  simpa [nestedInnerRegionsOf_eq, FunDecl.nestedInnerRegions] using hr

end LeanDev.LLBCSharp.IrisWP
