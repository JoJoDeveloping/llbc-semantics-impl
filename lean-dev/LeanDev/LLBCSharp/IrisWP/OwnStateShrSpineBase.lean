import LeanDev.LLBCSharp.IrisWP.OwnVal

/-!
# Base Shared-Spine Predicate & Lemmas (`OwnStateShrSpineBase`)

Pure structural spine predicate `ShrSpineOK` and `ProjResShr` elimination lemmas depending
only on `OwnVal`. Split out of `OwnStateNestedShrSpine` so `OwnStateNested` can reference
`ShrSpineOK` without creating an import cycle.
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

theorem ShrSpineOK_of_ShrPlainValTy {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ v hv) : ShrSpineOK τ v = Bool.true := by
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

theorem ShrSpineOK_of_SymTyMatchesShr {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : DataVal}
    (h : SymTyMatchesShr τ v hv) (hno : τ.hasShrBorrows = Bool.false) :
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

end LeanDev.LLBCSharp.IrisWP
