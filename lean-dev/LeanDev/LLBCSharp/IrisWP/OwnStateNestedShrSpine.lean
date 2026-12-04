import LeanDev.LLBCSharp.IrisWP.OwnStateNested

/-!
# Shared-Spine Residuals for Nested Shared-Borrow-Free Projectors (`OwnStateNestedShrSpine`)

Provides structural spine infrastructure showing that whenever `τ.hasShrBorrows = false` and
`v` has the matching pair/sum spine (`ShrSpineOK τ v = true`), the shared projector residual
`ProjResShr γt R shr τ v` (and hence `projShrAtom`, `absProjShrInputs`, `absProjShrOutputs`)
is entailed by `emp`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: Structural Spine Predicate & `adtShrBackIdxs` Elimination -/

/-- Structural spine requirement of `ProjResShr` on `v` for types `τ` with `τ.hasShrBorrows = false`:
    pairs match `.pair`, sums match `.left`/`.right` recursively, `.ref` is `false`, and
    primitives, `.rawPtr`, `.unsafeCell`, `.refMut`, and `.adt` are `true`. -/
def ShrSpineOK : LLBCSharp.Ty → LLBC.Val → Bool
  | .pair τ₀ τ₁, .pair v₀ v₁ => ShrSpineOK τ₀ v₀ && ShrSpineOK τ₁ v₁
  | .pair _ _, _ => Bool.false
  | .sum τ₀ _, .left v₀ _ => ShrSpineOK τ₀ v₀
  | .sum _ τ₁, .right v₁ _ => ShrSpineOK τ₁ v₁
  | .sum _ _, _ => Bool.false
  | .ref _ _, _ => Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _
  | .unsafeCell _, _ | .refMut _ _, _ | .adt _, _ => Bool.true

theorem adtShrBackIdxs_nil_of_noShr (R : List LLBCSharp.RegionVar) {s : LLBC.AdtSpec}
    (hno : s.hasShrBorrows = Bool.false) : adtShrBackIdxs R s = [] := by
  rw [LLBC.AdtSpec.hasShrBorrows_eq, Bool.or_eq_false_iff] at hno
  have hnone := List.any_eq_false.mp hno.1
  dsimp only [adtShrBackIdxs]
  rw [List.filter_eq_nil_iff]
  intro idx _
  cases h1 : s.regionArgs[idx]? <;> cases h2 : s.regionBackModels[idx]? <;> simp
  rename_i bm
  cases bm with
  | none =>
    have hmem : (none : Option _) ∈ s.regionBackModels := List.mem_of_getElem? h2
    exact absurd (hnone none hmem) (by simp)
  | some _ => simp

/-! ## Section 2: `ProjResShr` & `ShrSpineOK` Bridging Lemmas -/

theorem ProjResShr_of_noShr_spine {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (R : List LLBCSharp.RegionVar) (shr : ShrList) :
    ∀ {τ : LLBCSharp.Ty} {v : LLBC.Val},
      τ.hasShrBorrows = Bool.false → ShrSpineOK τ v = Bool.true →
      ⊢@{IProp GF} ProjResShr γt R shr τ v
  | .bool, _, _, _ => by dsimp only [ProjResShr]; ipureintro; trivial
  | .int, _, _, _ => by dsimp only [ProjResShr]; ipureintro; trivial
  | .unit, _, _, _ => by dsimp only [ProjResShr]; ipureintro; trivial
  | .rawPtr _, _, _, _ => by dsimp only [ProjResShr]; ipureintro; trivial
  | .unsafeCell _, _, _, _ => by dsimp only [ProjResShr]; ipureintro; trivial
  | .refMut _ _, _, _, _ => by dsimp only [ProjResShr]; ipureintro; trivial
  | .ref _ _, _, hnb, _ => by simp [LLBCSharp.Ty.hasShrBorrows] at hnb
  | .adt s, v, hnb, _ => by
    simp only [LLBCSharp.Ty.hasShrBorrows] at hnb
    have hem : (adtShrBackIdxs R s).isEmpty = Bool.true := by
      rw [adtShrBackIdxs_nil_of_noShr R hnb]; rfl
    simp only [ProjResShr, hem, ↓reduceIte]
    ipureintro; trivial
  | .pair τ₀ τ₁, v, hnb, hsp => by
    simp only [LLBCSharp.Ty.hasShrBorrows, Bool.or_eq_false_iff] at hnb
    cases v with
    | pair v₀ v₁ =>
      simp only [ShrSpineOK, Bool.and_eq_true] at hsp
      dsimp only [ProjResShr]
      isplitl []
      · iapply (ProjResShr_of_noShr_spine γt R (shr.take (symShrLeafCount τ₀ v₀)) hnb.1 hsp.1)
      · iapply (ProjResShr_of_noShr_spine γt R (shr.drop (symShrLeafCount τ₀ v₀)) hnb.2 hsp.2)
    | _ => simp [ShrSpineOK] at hsp
  | .sum τ₀ τ₁, v, hnb, hsp => by
    simp only [LLBCSharp.Ty.hasShrBorrows, Bool.or_eq_false_iff] at hnb
    cases v with
    | left v₀ _ => exact ProjResShr_of_noShr_spine γt R shr (τ := τ₀) hnb.1 hsp
    | right v₁ _ => exact ProjResShr_of_noShr_spine γt R shr (τ := τ₁) hnb.2 hsp
    | _ => simp [ShrSpineOK] at hsp

theorem ShrSpineOK_of_OwnPlainValTy {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : OwnPlainValTy τ v hv) : ShrSpineOK τ v = Bool.true := by
  induction h with
  | bool | int | unit | rawPtr | unsafeCell | adt => rfl
  | pair _ _ ih₀ ih₁ => simp [ShrSpineOK, ih₀, ih₁]
  | left _ _ ih => exact ih
  | right _ _ ih => exact ih

theorem ShrSpineOK_of_SymTyMatchesOwn {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesOwn τ v hv) (hno : τ.hasShrBorrows = Bool.false) :
    ShrSpineOK τ v = Bool.true := by
  induction h with
  | bool | int | unit | rawPtr | unsafeCell | adt | refMut => rfl
  | ref _ => simp [LLBCSharp.Ty.hasShrBorrows] at hno
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasShrBorrows, Bool.or_eq_false_iff] at hno
    simp [ShrSpineOK, ih₀ hno.1, ih₁ hno.2]
  | left _ _ ih =>
    simp only [LLBCSharp.Ty.hasShrBorrows, Bool.or_eq_false_iff] at hno
    exact ih hno.1
  | right _ _ ih =>
    simp only [LLBCSharp.Ty.hasShrBorrows, Bool.or_eq_false_iff] at hno
    exact ih hno.2

/-! ## Section 3: `projShrAtom` & `absProjShrInputs`/`absProjShrOutputs` Introduction -/

theorem projShrAtom_intro_noShr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {σ : LLBCSharp.SymId}
    {sr : SymReal} {τ : LLBCSharp.Ty} {R : List LLBCSharp.RegionVar}
    (hS : S_sym σ = some sr)
    (hno : τ.hasShrBorrows = Bool.false)
    (hsp : ShrSpineOK τ sr.lv = Bool.true) :
    ⊢@{IProp GF} projShrAtom γt S_sym σ τ R := by
  dsimp only [projShrAtom]
  rw [hS]
  exact ProjResShr_of_noShr_spine γt R sr.shrOrig hno hsp

theorem absProjShrInputs_links_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {ps : List LLBCSharp.AbsProj}
    (h : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
      ∃ sr, S_sym σ = some sr ∧ τ.hasShrBorrows = Bool.false ∧ ShrSpineOK τ sr.lv = Bool.true) :
    ⊢@{IProp GF} absProjShrInputs γt S_sym ps := by
  induction ps with
  | nil => dsimp only [absProjShrInputs]; ipureintro; trivial
  | cons p ps ih =>
    have htl : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
        ∃ sr, S_sym σ = some sr ∧ τ.hasShrBorrows = Bool.false ∧ ShrSpineOK τ sr.lv = Bool.true :=
      fun σ τ R hm => h σ τ R (List.mem_cons_of_mem _ hm)
    cases p with
    | projLoans σ τ R =>
      obtain ⟨sr, hS, hno, hsp⟩ := h σ τ R (.head _)
      dsimp only [absProjShrInputs]
      isplitl []
      · iapply (projShrAtom_intro_noShr hS hno hsp)
      · exact ih htl
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [absProjShrInputs]
      exact ih htl

theorem absProjShrOutputs_links_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {ps : List LLBCSharp.AbsProj}
    (h : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
      ∃ sr, S_sym σ = some sr ∧ τ.hasShrBorrows = Bool.false ∧ ShrSpineOK τ sr.lv = Bool.true) :
    ⊢@{IProp GF} absProjShrOutputs γt S_sym ps := by
  induction ps with
  | nil => dsimp only [absProjShrOutputs]; ipureintro; trivial
  | cons p ps ih =>
    have htl : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
        ∃ sr, S_sym σ = some sr ∧ τ.hasShrBorrows = Bool.false ∧ ShrSpineOK τ sr.lv = Bool.true :=
      fun σ τ R hm => h σ τ R (List.mem_cons_of_mem _ hm)
    cases p with
    | projBorrows σ τ R =>
      obtain ⟨sr, hS, hno, hsp⟩ := h σ τ R (.head _)
      dsimp only [absProjShrOutputs]
      isplitl []
      · iapply (projShrAtom_intro_noShr hS hno hsp)
      · exact ih htl
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [absProjShrOutputs]
      exact ih htl

theorem absProjShrInputs_symProjLinks_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : LLBCSharp.RegionVar}
    {ls : List LLBCSharp.InternalLink}
    (h : ∀ σ τ, LLBCSharp.InternalLink.symProj σ τ ∈ ls →
      ∃ sr, S_sym σ = some sr ∧ τ.hasShrBorrows = Bool.false ∧ ShrSpineOK τ sr.lv = Bool.true) :
    ⊢@{IProp GF} absProjShrInputs γt S_sym (ls.flatMap (LLBCSharp.InternalLink.mainProjs r)) := by
  refine absProjShrInputs_links_intro fun σ τ R hm => ?_
  obtain ⟨l, hl, hlp⟩ := List.mem_flatMap.mp hm
  cases l with
  | symProj σ' τ' =>
    simp only [LLBCSharp.InternalLink.mainProjs, List.mem_singleton] at hlp
    cases hlp
    exact h σ τ hl
  | mutLoan _ _ | pendingMut _ _ =>
    simp [LLBCSharp.InternalLink.mainProjs] at hlp

end LeanDev.LLBCSharp.IrisWP
