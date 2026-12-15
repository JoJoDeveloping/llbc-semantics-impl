import LeanDev.LLBCSharp.IrisWP.StateRelSoundNestedLift5

/-!
# Stage 1b Nested Lifting of `toSymbolicWithBorrows` (`StateRelSoundNestedLift6`)

Lifts Stage 1a `StateRelITree.toSymbolicWithBorrows` directly onto `NestedReorgBaseWF` and
`OwnStateNestedBaseFrameAt` (without `StateNoNestedRef`, `noPendingProjs`, or `noWaitsOn`),
producing `stateRel_toSymbolicWithBorrows_nested_sound`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LeanDev.LLBCSharp

section NestedToSymbolicWithBorrows

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-! ### Pure `EqUpToRegions` & `SymTyMatchesShr` Helpers -/

private theorem eqUpToRegions_sizeof_eq_tsb :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.sizeof = τ₂.sizeof
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp [Ty.sizeof, eqUpToRegions_sizeof_eq_tsb h₀, eqUpToRegions_sizeof_eq_tsb h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [Ty.sizeof, eqUpToRegions_sizeof_eq_tsb h₀, eqUpToRegions_sizeof_eq_tsb h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by simp [Ty.sizeof, eqUpToRegions_sizeof_eq_tsb h]
  | .adt _, .adt _, .adt h => by
    cases h with | mk hlen hargs =>
    simp [Ty.sizeof, LLBC.AdtSpec.sizeof]

private theorem llbc_eqUpToRegions_hasBorrows_tsb :
    ∀ t₁ : LLBC.Ty, ∀ t₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions t₁ t₂ → t₁.hasBorrows = t₂.hasBorrows :=
  @LLBC.Ty.rec
    (motive_1 := fun l₁ => ∀ l₂, LLBC.TyList.EqUpToRegions l₁ l₂ → l₁.hasBorrows = l₂.hasBorrows)
    (motive_2 := fun s₁ => ∀ s₂, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁.hasBorrows = s₂.hasBorrows)
    (motive_3 := fun t₁ => ∀ t₂, LLBC.Ty.EqUpToRegions t₁ t₂ → t₁.hasBorrows = t₂.hasBorrows)
    (fun _ hl => by cases hl; rfl)
    (fun _ _ ih₀ ih₁ _ hl => by
      cases hl with | cons ha hb => simp [LLBC.TyList.hasBorrows, ih₀ _ ha, ih₁ _ hb])
    (fun _ _ _ _ _ rs _ iha _ hs => by
      cases hs with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs]
      cases rs <;> cases rs' <;> simp at hlen ⊢
      all_goals exact iha _ hargs)
    (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl)
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | pair h₀ h₁ => simp [LLBC.Ty.hasBorrows, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | sum h₀ h₁ => simp [LLBC.Ty.hasBorrows, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ hh => by cases hh; rfl) (fun _ _ _ _ hh => by cases hh; rfl)
    (fun _ _ _ hh => by cases hh; rfl)
    (fun _ ih _ hh => by cases hh with | unsafeCell h₀ => simp [LLBC.Ty.hasBorrows, ih _ h₀])
    (fun _ ih _ hh => by cases hh with | adt hs => exact ih _ hs)

private theorem eqUpToRegions_hasBorrows_tsb :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp [Ty.hasBorrows, eqUpToRegions_hasBorrows_tsb h₀, eqUpToRegions_hasBorrows_tsb h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [Ty.hasBorrows, eqUpToRegions_hasBorrows_tsb h₀, eqUpToRegions_hasBorrows_tsb h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by
    simp [Ty.hasBorrows, eqUpToRegions_hasBorrows_tsb h]
  | .adt _, .adt _, .adt h =>
    llbc_eqUpToRegions_hasBorrows_tsb (.adt _) (.adt _) (.adt h)

private theorem llbc_eq_of_eqUpToRegions_of_hasNoRegions_tsb :
    ∀ τ₁ : LLBC.Ty, llbcHasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ := by
  refine @LLBC.Ty.rec
    (motive_1 := fun τs₁ => llbcListHasNoRegions τs₁ = Bool.true →
      ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
    (motive_2 := fun s₁ => llbcAdtHasNoRegions s₁ = Bool.true →
      ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
    (motive_3 := fun τ₁ => llbcHasNoRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ihhd ihtl hem _ h => by
      cases h with | cons hhd htl =>
      simp only [llbcListHasNoRegions, Bool.and_eq_true] at hem
      rw [ihhd hem.1 _ hhd, ihtl hem.2 _ htl])
    (fun _ _ _ _ _ _ _ iha hem _ h => by
      cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [llbcAdtHasNoRegions, Bool.and_eq_true, List.isEmpty_iff] at hem
      rcases hem with ⟨rfl, ha⟩
      have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hrs₂
      rw [iha ha _ hargs])
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ h => by cases h; rfl)
    (fun _ _ ih₀ ih₁ hem _ h => by
      cases h with | pair h₀ h₁ =>
      simp only [llbcHasNoRegions, Bool.and_eq_true] at hem
      rw [ih₀ hem.1 _ h₀, ih₁ hem.2 _ h₁])
    (fun _ _ ih₀ ih₁ hem _ h => by
      cases h with | sum h₀ h₁ =>
      simp only [llbcHasNoRegions, Bool.and_eq_true] at hem
      rw [ih₀ hem.1 _ h₀, ih₁ hem.2 _ h₁])
    (fun _ _ _ hem _ _ => by simp [llbcHasNoRegions] at hem)
    (fun _ _ _ hem _ _ => by simp [llbcHasNoRegions] at hem)
    (fun _ ih hem _ h => by
      cases h with | rawPtr h₀ =>
      simp only [llbcHasNoRegions] at hem; rw [ih hem _ h₀])
    (fun _ ih hem _ h => by
      cases h with | unsafeCell h₀ =>
      simp only [llbcHasNoRegions] at hem; rw [ih hem _ h₀])
    (fun _ ih hem _ h => by
      cases h with | adt ha =>
      simp only [llbcHasNoRegions] at hem; rw [ih hem _ ha])

private theorem eq_of_eqUpToRegions_of_hasNoRegions_tsb :
    ∀ {τ₁ τ₂ : Ty}, τ₁.hasNoRegions = Bool.true → EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _ | .int, .int, _, _ | .unit, .unit, _, _ => rfl
  | .pair _ _, .pair _ _, hem, .pair h₀ h₁ => by
    simp only [Ty.hasNoRegions, Bool.and_eq_true] at hem
    rw [eq_of_eqUpToRegions_of_hasNoRegions_tsb hem.1 h₀,
      eq_of_eqUpToRegions_of_hasNoRegions_tsb hem.2 h₁]
  | .sum _ _, .sum _ _, hem, .sum h₀ h₁ => by
    simp only [Ty.hasNoRegions, Bool.and_eq_true] at hem
    rw [eq_of_eqUpToRegions_of_hasNoRegions_tsb hem.1 h₀,
      eq_of_eqUpToRegions_of_hasNoRegions_tsb hem.2 h₁]
  | .ref _ _, _, hem, _ | .refMut _ _, _, hem, _ => by simp [Ty.hasNoRegions] at hem
  | .rawPtr _, .rawPtr _, hem, .rawPtr h₀ => by
    simp only [Ty.hasNoRegions] at hem; rw [eq_of_eqUpToRegions_of_hasNoRegions_tsb hem h₀]
  | .unsafeCell _, .unsafeCell _, hem, .unsafeCell h₀ => by
    simp only [Ty.hasNoRegions] at hem; rw [eq_of_eqUpToRegions_of_hasNoRegions_tsb hem h₀]
  | .adt _, .adt _, hem, .adt ha => by
    simp only [Ty.hasNoRegions] at hem
    have := llbc_eq_of_eqUpToRegions_of_hasNoRegions_tsb (.adt _) hem (.adt _) (.adt ha)
    cases this; rfl

private theorem llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false_tsb :
    ∀ s₁ : LLBC.AdtSpec, s₁.hasBorrows = Bool.false → adtSpecNoRawPtrRegions s₁ = Bool.true →
      ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂ := by
  have hrec : ∀ τ₁ : LLBC.Ty, τ₁.hasBorrows = Bool.false → llbcTyNoRawPtrRegions τ₁ = Bool.true →
      ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂ :=
    @LLBC.Ty.rec
      (motive_1 := fun τs₁ => τs₁.hasBorrows = Bool.false → llbcTyListNoRawPtrRegions τs₁ = Bool.true →
        ∀ τs₂ : LLBC.TyList, LLBC.TyList.EqUpToRegions τs₁ τs₂ → τs₁ = τs₂)
      (motive_2 := fun s₁ => s₁.hasBorrows = Bool.false → adtSpecNoRawPtrRegions s₁ = Bool.true →
        ∀ s₂ : LLBC.AdtSpec, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁ = s₂)
      (motive_3 := fun τ₁ => τ₁.hasBorrows = Bool.false → llbcTyNoRawPtrRegions τ₁ = Bool.true →
        ∀ τ₂ : LLBC.Ty, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁ = τ₂)
      (fun _ _ _ h => by cases h; rfl)
      (fun _ _ ihhd ihtl hnb hnr _ h => by
        cases h with | cons hhd htl =>
        simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbcTyListNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ihhd hnb.1 hnr.1 _ hhd, ihtl hnb.2 hnr.2 _ htl])
      (fun _ _ _ _ _ _ _ iha hnb hnr _ h => by
        cases h with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
        simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
          Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hnb
        simp only [adtSpecNoRawPtrRegions] at hnr
        rcases hnb with ⟨rfl, ha⟩
        have hrs₂ : rs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
        subst hrs₂
        rw [iha ha hnr _ hargs])
      (fun _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h; rfl)
      (fun _ _ ih₀ ih₁ hnb hnr _ h => by
        cases h with | pair h₀ h₁ =>
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ih₀ hnb.1 hnr.1 _ h₀, ih₁ hnb.2 hnr.2 _ h₁])
      (fun _ _ ih₀ ih₁ hnb hnr _ h => by
        cases h with | sum h₀ h₁ =>
        simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
        simp only [llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr
        rw [ih₀ hnb.1 hnr.1 _ h₀, ih₁ hnb.2 hnr.2 _ h₁])
      (fun _ _ _ hnb _ _ _ => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ hnb _ _ _ => by simp [LLBC.Ty.hasBorrows] at hnb)
      (fun _ _ _ hnr _ h => by
        cases h with | rawPtr h₀ =>
        simp only [llbcTyNoRawPtrRegions] at hnr
        rw [llbc_eq_of_eqUpToRegions_of_hasNoRegions_tsb _ hnr _ h₀])
      (fun _ ih hnb hnr _ h => by
        cases h with | unsafeCell h₀ =>
        simp only [LLBC.Ty.hasBorrows] at hnb
        simp only [llbcTyNoRawPtrRegions] at hnr
        rw [ih hnb hnr _ h₀])
      (fun _ ih hnb hnr _ h => by
        cases h with | adt ha =>
        simp only [LLBC.Ty.hasBorrows] at hnb
        simp only [llbcTyNoRawPtrRegions] at hnr
        rw [ih hnb hnr _ ha])
  intro s₁ hnb hnr s₂ ha
  have := hrec (.adt s₁) hnb hnr (.adt s₂) (.adt ha)
  cases this; rfl

private theorem eq_of_eqUpToRegions_of_hasBorrows_false_tsb :
    ∀ {τ₁ τ₂ : Ty}, τ₁.hasBorrows = Bool.false → τ₁.noRawPtrRegions = Bool.true →
      EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _, _ | .int, .int, _, _, _ | .unit, .unit, _, _, _ => rfl
  | .pair _ _, .pair _ _, hnb, hnr, .pair h₀ h₁ => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rw [eq_of_eqUpToRegions_of_hasBorrows_false_tsb hnb.1 hnr.1 h₀,
      eq_of_eqUpToRegions_of_hasBorrows_false_tsb hnb.2 hnr.2 h₁]
  | .sum _ _, .sum _ _, hnb, hnr, .sum h₀ h₁ => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rw [eq_of_eqUpToRegions_of_hasBorrows_false_tsb hnb.1 hnr.1 h₀,
      eq_of_eqUpToRegions_of_hasBorrows_false_tsb hnb.2 hnr.2 h₁]
  | .ref _ _, _, hnb, _, _ | .refMut _ _, _, hnb, _, _ => by simp [Ty.hasBorrows] at hnb
  | .rawPtr _, .rawPtr _, _, hnr, .rawPtr h₀ => by
    simp only [Ty.noRawPtrRegions] at hnr
    rw [eq_of_eqUpToRegions_of_hasNoRegions_tsb hnr h₀]
  | .unsafeCell _, .unsafeCell _, hnb, hnr, .unsafeCell h₀ => by
    simp only [Ty.hasBorrows] at hnb
    simp only [Ty.noRawPtrRegions] at hnr
    rw [eq_of_eqUpToRegions_of_hasBorrows_false_tsb hnb hnr h₀]
  | .adt _, .adt _, hnb, hnr, .adt ha => by
    simp only [Ty.hasBorrows] at hnb
    simp only [Ty.noRawPtrRegions] at hnr
    rw [llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false_tsb _ hnb hnr _ ha]

private theorem llbc_eqUpToRegions_hasNoRegions_tsb :
    ∀ t₁ : LLBC.Ty, ∀ t₂ : LLBC.Ty,
      LLBC.Ty.EqUpToRegions t₁ t₂ → llbcHasNoRegions t₁ = llbcHasNoRegions t₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun a => ∀ b, LLBC.TyList.EqUpToRegions a b → llbcListHasNoRegions a = llbcListHasNoRegions b)
    (motive_2 := fun a => ∀ b, LLBC.AdtSpec.EqUpToRegions a b → llbcAdtHasNoRegions a = llbcAdtHasNoRegions b)
    (motive_3 := fun a => ∀ b, LLBC.Ty.EqUpToRegions a b → llbcHasNoRegions a = llbcHasNoRegions b)
    (fun _ hb => by cases hb; rfl)
    (fun _ _ ih₀ ih₁ _ hb => by
      cases hb with | cons h₀ h₁ => simp [llbcListHasNoRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ _ rs _ iha _ hb => by
      cases hb with | @mk _ _ _ _ _ _ _ rs' _ hlen hargs =>
      simp only [llbcAdtHasNoRegions]
      cases rs <;> cases rs' <;> simp at hlen ⊢
      all_goals exact iha _ hargs)
    (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl)
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | pair h₀ h₁ => simp [llbcHasNoRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | sum h₀ h₁ => simp [llbcHasNoRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ hh => by cases hh; rfl) (fun _ _ _ _ hh => by cases hh; rfl)
    (fun _ ih _ hh => by cases hh with | rawPtr h₀ => simp [llbcHasNoRegions, ih _ h₀])
    (fun _ ih _ hh => by cases hh with | unsafeCell h₀ => simp [llbcHasNoRegions, ih _ h₀])
    (fun _ ih _ hh => by cases hh with | adt hs => exact ih _ hs)

private theorem llbc_eqUpToRegions_tyNoRawPtrRegions_tsb :
    ∀ t₁ : LLBC.Ty, ∀ t₂ : LLBC.Ty,
      LLBC.Ty.EqUpToRegions t₁ t₂ → llbcTyNoRawPtrRegions t₁ = llbcTyNoRawPtrRegions t₂ :=
  @LLBC.Ty.rec
    (motive_1 := fun a => ∀ b, LLBC.TyList.EqUpToRegions a b → llbcTyListNoRawPtrRegions a = llbcTyListNoRawPtrRegions b)
    (motive_2 := fun a => ∀ b, LLBC.AdtSpec.EqUpToRegions a b → adtSpecNoRawPtrRegions a = adtSpecNoRawPtrRegions b)
    (motive_3 := fun a => ∀ b, LLBC.Ty.EqUpToRegions a b → llbcTyNoRawPtrRegions a = llbcTyNoRawPtrRegions b)
    (fun _ hb => by cases hb; rfl)
    (fun _ _ ih₀ ih₁ _ hb => by
      cases hb with | cons h₀ h₁ => simp [llbcTyListNoRawPtrRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ _ _ _ _ _ iha _ hb => by
      cases hb with | mk _ hargs => exact iha _ hargs)
    (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl) (fun _ hh => by cases hh; rfl)
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | pair h₀ h₁ => simp [llbcTyNoRawPtrRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih₀ ih₁ _ hh => by cases hh with | sum h₀ h₁ => simp [llbcTyNoRawPtrRegions, ih₀ _ h₀, ih₁ _ h₁])
    (fun _ _ ih _ hh => by cases hh with | ref _ _ h₀ => simpa [llbcTyNoRawPtrRegions] using ih _ h₀)
    (fun _ _ ih _ hh => by cases hh with | refMut _ _ h₀ => simpa [llbcTyNoRawPtrRegions] using ih _ h₀)
    (fun _ _ _ hh => by cases hh with | rawPtr h₀ => simpa [llbcTyNoRawPtrRegions] using llbc_eqUpToRegions_hasNoRegions_tsb _ _ h₀)
    (fun _ ih _ hh => by cases hh with | unsafeCell h₀ => simpa [llbcTyNoRawPtrRegions] using ih _ h₀)
    (fun _ ih _ hh => by cases hh with | adt hs => exact ih _ hs)

private theorem eqUpToRegions_hasNoRegions_tsb :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasNoRegions = τ₂.hasNoRegions
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions_tsb h₀, eqUpToRegions_hasNoRegions_tsb h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions_tsb h₀, eqUpToRegions_hasNoRegions_tsb h₁]
  | .rawPtr _, .rawPtr _, .rawPtr h => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions_tsb h]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions_tsb h]
  | .adt _, .adt _, .adt hs => llbc_eqUpToRegions_hasNoRegions_tsb (.adt _) (.adt _) (.adt hs)

private theorem eqUpToRegions_noRawPtrRegions_tsb :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.noRawPtrRegions = τ₂.noRawPtrRegions
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions_tsb h₀, eqUpToRegions_noRawPtrRegions_tsb h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions_tsb h₀, eqUpToRegions_noRawPtrRegions_tsb h₁]
  | .ref _ _, .ref _ _, .ref _ _ h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions_tsb h]
  | .refMut _ _, .refMut _ _, .refMut _ _ h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions_tsb h]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions_tsb h]
  | .rawPtr _, .rawPtr _, .rawPtr h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_hasNoRegions_tsb h]
  | .adt _, .adt _, .adt hs => llbc_eqUpToRegions_tyNoRawPtrRegions_tsb (.adt _) (.adt _) (.adt hs)

private theorem symTyMatchesShr_of_eqUpToRegions_tsb {τ₁ τ₂ : Ty} {v : LLBC.Val} {hv : DataVal}
    (heq : EqUpToRegions τ₁ τ₂) (hnr : τ₁.noRawPtrRegions = Bool.true)
    (h : SymTyMatchesShr τ₁ v hv) : SymTyMatchesShr τ₂ v hv := by
  induction h generalizing τ₂ with
  | bool b => cases heq; exact .bool b
  | int n => cases heq; exact .int n
  | unit => cases heq; exact .unit
  | rawPtr bi off _ => cases heq; exact .rawPtr bi off _
  | unsafeCell hsz hnb =>
    cases heq with | unsafeCell heq₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    exact .unsafeCell (hsz.trans (eqUpToRegions_sizeof_eq_tsb heq₀))
      (fun hnb₂ => by
        have hnb₁ : _ := eqUpToRegions_hasBorrows_tsb heq₀ ▸ hnb₂
        have heq' := eq_of_eqUpToRegions_of_hasBorrows_false_tsb hnb₁ hnr heq₀
        subst heq'; exact hnb hnb₁)
  | @adt s s_llbc mv shrAux hadt hmv hnb =>
    cases heq with | @adt _ s' hadt₂ =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hname : s.name = s'.name := by cases hadt₂; rfl
    rw [hname]
    exact .adt (hadt.trans hadt₂) hmv (fun hnb₂ => by
      have hnb₁ : s.hasBorrows = Bool.false :=
        (eqUpToRegions_hasBorrows_tsb (.adt hadt₂)).trans hnb₂
      have hs := hnb hnb₁; subst hs
      exact llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false_tsb _ hnb₁ hnr _ hadt₂)
  | ref ht =>
    cases heq with | ref _ _ heq₀ =>
    exact .ref (eraseTyData_eq_of_eqUpToRegions heq₀ ▸ ht)
  | refMut his houter hnoshr hsz ht hplain _ hshr_ih =>
    cases heq with | refMut _ _ heq₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    exact .refMut his houter hnoshr (hsz.trans (eqUpToRegions_sizeof_eq_tsb heq₀))
      (eraseTyData_eq_of_eqUpToRegions heq₀ ▸ ht)
      (fun hnb₂ => by
        have hnb₁ : _ := eqUpToRegions_hasBorrows_tsb heq₀ ▸ hnb₂
        have heq' := eq_of_eqUpToRegions_of_hasBorrows_false_tsb hnb₁ hnr heq₀
        subst heq'; exact hplain hnb₁)
      (fun hhref₂ => hshr_ih ((eqUpToRegions_hasBorrows_tsb heq₀).trans hhref₂) heq₀ hnr)
  | pair _ _ ih₀ ih₁ =>
    cases heq with | pair heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .pair (ih₀ heq₀ hnr.1) (ih₁ heq₁ hnr.2)
  | left _ hsz₁ ih =>
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .left (ih heq₀ hnr.1) (hsz₁.trans (eqUpToRegions_sizeof_eq_tsb heq₁))
  | right _ hsz₀ ih =>
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .right (ih heq₁ hnr.2) (hsz₀.trans (eqUpToRegions_sizeof_eq_tsb heq₀))

private theorem shrPlainValTy_llbc_props_tsb {τ : Ty} {u : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ u hv) :
    u.isLLBC = Bool.true ∧ u.hasOuterLoan = Bool.false := by
  induction h with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ =>
    exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih₀, ih₁]
  | left _ _ ih => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih]
  | right _ _ ih => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih]

private theorem symTyMatchesShr_of_valMatchesLLBCShr_tsb {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {w : Val} {τ : Ty} {u_pl : LLBC.Val} {hv : DataVal},
      w.canTakeImmBor = Bool.true →
      τ.hasTopRef = Bool.false →
      τ.flatMut = Bool.true →
      τ.noRawPtrRegions = Bool.true →
      EqUpToRegions w.ty τ →
      u_pl.hasNoLoanShr = Bool.true →
      ValMatchesLLBCShr L S ρ w u_pl hv S_sym →
      SymTyMatchesShr τ u_pl hv ∧ u_pl.sizeof = τ.sizeof := by
  intro w
  induction w with
  | lit l =>
    intro τ u_pl hv _ _ _ _ heq _ hm
    rcases hm with ⟨rfl, rfl⟩
    cases l <;> cases heq <;> exact ⟨by constructor, rfl⟩
  | rawPtr bi off τ_p =>
    intro τ u_pl hv _ _ _ _ heq _ hm
    rcases hm with ⟨rfl, rfl⟩
    cases heq; exact ⟨.rawPtr bi off _, rfl⟩
  | bot _ | loanMut _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ hc; simp [Val.canTakeImmBor] at hc
  | loanShr _ _ ih =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm
    exact ih hc htop hflat hnr heq hns hm.2
  | borrowShr _ _ =>
    intro τ _ _ _ htop _ _ heq
    cases heq; simp [Ty.hasTopRef] at htop
  | sym _ τ_w =>
    intro τ u_pl hv _ _ _ hnr heq _ hm
    rcases hm with ⟨_, hsp, hsz⟩
    have hnr_w : τ_w.noRawPtrRegions = Bool.true := (eqUpToRegions_noRawPtrRegions_tsb heq).trans hnr
    exact ⟨symTyMatchesShr_of_eqUpToRegions_tsb heq hnr_w (SymTyMatchesShr.of_shrPlainValTy hsp),
      hsz.trans (eqUpToRegions_sizeof_eq_tsb heq)⟩
  | symB _ τ_w =>
    intro τ u_pl hv _ _ _ hnr heq _ hm
    rcases hm with ⟨_, _, _, hsym, _, hsz⟩
    have hnr_w : τ_w.noRawPtrRegions = Bool.true := (eqUpToRegions_noRawPtrRegions_tsb heq).trans hnr
    exact ⟨symTyMatchesShr_of_eqUpToRegions_tsb heq hnr_w hsym,
      hsz.trans (eqUpToRegions_sizeof_eq_tsb heq)⟩
  | left w₀ τ₁_w ih =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rcases hm with ⟨u₀, τ₁_llbc, hv₀, rfl, hsz₁, rfl, hm₀⟩
    obtain ⟨hs₀, hsz₀⟩ := ih (u_pl := u₀) hc htop.1 hflat.1 hnr.1 heq₀ hns hm₀
    have hsz₁' := hsz₁.trans (eqUpToRegions_sizeof_eq_tsb heq₁)
    exact ⟨.left hs₀ hsz₁', by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁']⟩
  | right w₁ τ₀_w ih =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rcases hm with ⟨u₁, τ₀_llbc, hv₁, rfl, hsz₀, rfl, hm₁⟩
    obtain ⟨hs₁, hsz₁⟩ := ih (u_pl := u₁) hc htop.2 hflat.2 hnr.2 heq₁ hns hm₁
    have hsz₀' := hsz₀.trans (eqUpToRegions_sizeof_eq_tsb heq₀)
    exact ⟨.right hs₁ hsz₀', by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₁, hsz₀']⟩
  | pair w₀ w₁ ih₀ ih₁ =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm
    cases heq with | pair heq₀ heq₁ =>
    simp only [Val.canTakeImmBor, Bool.and_eq_true] at hc
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    simp only [LLBC.Val.hasNoLoanShr, Bool.and_eq_true] at hns
    obtain ⟨hs₀, hsz₀⟩ := ih₀ hc.1 htop.1 hflat.1 hnr.1 heq₀ hns.1 hm₀
    obtain ⟨hs₁, hsz₁⟩ := ih₁ hc.2 htop.2 hflat.2 hnr.2 heq₁ hns.2 hm₁
    exact ⟨.pair hs₀ hs₁, by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁]⟩
  | borrowMut ℓ_w w_in ih =>
    intro τ u_pl hv hc _ hflat hnr heq hns hm
    cases heq with | @refMut _ _ ρ_t τ_in heq_in =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    simp only [Ty.noRawPtrRegions] at hnr
    rcases hm with ⟨u_in, rfl, hm_in⟩
    have hnoBor_props : ∀ t : Ty, t.hasBorrows = Bool.false → t.hasTopRef = Bool.false ∧ t.flatMut = Bool.true := by
      intro t ht
      induction t with
      | bool | int | unit | rawPtr _ => exact ⟨rfl, rfl⟩
      | pair t₀ t₁ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        simp [Ty.hasTopRef, Ty.flatMut, (ih₀ ht.1).1, (ih₀ ht.1).2, (ih₁ ht.2).1, (ih₁ ht.2).2]
      | sum t₀ t₁ ih₀ ih₁ =>
        simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
        simp [Ty.hasTopRef, Ty.flatMut, (ih₀ ht.1).1, (ih₀ ht.1).2, (ih₁ ht.2).1, (ih₁ ht.2).2]
      | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at ht
      | unsafeCell t₀ =>
        simp only [Ty.hasBorrows] at ht
        simp [Ty.hasTopRef, Ty.flatMut, ht]
      | adt s =>
        simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq,
          Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
        simp [Ty.hasTopRef, Ty.flatMut, LLBC.AdtSpec.flatMut_eq, ht.2]
    obtain ⟨htop_in, hflat_in⟩ := hnoBor_props τ_in hflat
    have hns_in : u_in.hasNoLoanShr = Bool.true := hns
    obtain ⟨hs_in, hsz_in⟩ := ih (u_pl := u_in) hc htop_in hflat_in hnr heq_in hns_in hm_in
    have hsp := SymTyMatchesShr.to_shrPlainValTy hs_in hflat
    obtain ⟨his, houter⟩ := shrPlainValTy_llbc_props_tsb hsp
    exact ⟨.refMut his houter hns_in hsz_in hs_in.valHasType (fun _ => hsp)
      (fun hhref => by rw [hflat] at hhref; cases hhref), rfl⟩

/-! ### `canMove`, `ToAbs`, and `State` Helpers -/

private theorem canMove_hasNoSymB_props_tsb : ∀ {v : Val},
    v.canMove = Bool.true → v.hasNoSymB = Bool.true →
    v.hasOuterLoan = Bool.false ∧ v.isBot = Bool.false ∧
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
    (∀ ℓ, v.findSharedLoan? ℓ = none) ∧
    valAllSymBs v = [] := by
  intro v hm hn
  induction v with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ =>
    exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ => simp [Val.hasNoSymB] at hn
  | left w _ ih | right w _ ih =>
    rcases ih hm hn with ⟨h1, _, h3, h4, h6, h7⟩
    exact ⟨h1, rfl, h3, h4, h6, h7⟩
  | borrowMut _ w ih =>
    rcases ih hm hn with ⟨_, _, h3, h4, h6, h7⟩
    exact ⟨rfl, rfl, h3, h4, h6, h7⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
    rcases ih₀ hm.1 hn.1 with ⟨a1, _, a3, a4, a6, a7⟩
    rcases ih₁ hm.2 hn.2 with ⟨b1, _, b3, b4, b6, b7⟩
    exact ⟨by simp [Val.hasOuterLoan, a1, b1], rfl,
      fun ℓ => by simp [Val.containsLoanShr, a3 ℓ, b3 ℓ],
      fun ℓ => by simp [Val.containsLoanMut, a4 ℓ, b4 ℓ],
      fun ℓ => by simp [Val.findSharedLoan?, a6 ℓ, b6 ℓ],
      by simp [valAllSymBs, a7, b7]⟩

private theorem isPlainVal_noRefs_tsb {v : Val} (h : v.isPlainVal = Bool.true) :
    (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
    activeLoanMutTys v = [] ∧ activeBorrowMutTys v = [] ∧ v.activeBorrowsMutData = [] := by
  induction v <;> simp_all [Val.isPlainVal, Val.containsBorrowShrRes, Val.containsLoanShr,
    Val.containsLoanMut, activeLoanMutTys, activeBorrowMutTys, Val.activeBorrowsMutData]

private theorem toAbs_isPlainVal_props_tsb {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (hp : v.isPlainVal = Bool.true) :
    As.flatMap RegionAbs.projs = [] ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, w.isPlainVal = Bool.true) := by
  induction hto with
  | empty _ => exact ⟨rfl, fun _ h => nomatch h⟩
  | plain _ _ _ => exact ⟨rfl, fun A hA w hw => by
      rcases List.mem_singleton.mp hA with rfl
      rcases List.mem_singleton.mp hw with rfl; exact hp⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hp
  | pair _ _ _ ihl ihr =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hp
    obtain ⟨pl, vl⟩ := ihl hp.1; obtain ⟨pr, vr⟩ := ihr hp.2
    refine ⟨by simp [List.flatMap_append, pl, pr], fun A hA w hw => ?_⟩
    rcases List.mem_append.mp hA with hl | hr
    · exact vl A hl w hw
    · exact vr A hr w hw
  | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ | mutBorrow _ _ _ _ _ _ _ | symB _ _ _ _ _ _ =>
    simp [Val.isPlainVal] at hp

private theorem toAbs_valAllSymBs_imp_tsb {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ, σ ∈ valAllSymBs w → σ ∈ valAllSymBs v := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    intro A hA w hw σ hs
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hw with rfl; exact hs
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA w hw σ hs; simp only [valAllSymBs, List.mem_append]
    rcases List.mem_append.mp hA with h | h
    · exact .inl (ihl A h w hw σ hs)
    · exact .inr (ihr A h w hw σ hs)
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    intro A hA w hw σ hs; rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_cons.mp hw with rfl | hmem
    · simp [valAllSymBs] at hs
    · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hmem
      simpa [valAllSymBs] using ih B hB w hwB σ hs
  | symB => intro A hA _ hw; rcases List.mem_singleton.mp hA with rfl; cases hw

private theorem toAbs_containsSym_imp_tsb {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    ∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ, w.containsSym σ = Bool.true → v.containsSym σ = Bool.true := by
  induction h with
  | empty => intro _ hA; cases hA
  | plain | sharedBorrow | sharedLoan | mutLoan =>
    intro A hA w hw σ hs
    rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_singleton.mp hw with rfl; exact hs
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    intro A hA w hw σ hs; simp only [Val.containsSym, Bool.or_eq_true]
    rcases List.mem_append.mp hA with h | h
    · exact .inl (ihl A h w hw σ hs)
    · exact .inr (ihr A h w hw σ hs)
  | mutBorrow _ _ _ _ _ _ _ _ ih =>
    intro A hA w hw σ hs; rcases List.mem_singleton.mp hA with rfl
    rcases List.mem_cons.mp hw with rfl | hmem
    · cases hs
    · obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hmem
      exact ih B hB w hwB σ hs
  | symB => intro A hA _ hw; rcases List.mem_singleton.mp hA with rfl; cases hw

private theorem toAbs_of_canMove_hasNoSymB_props_tsb {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (hm : v.canMove = Bool.true) (hn : v.hasNoSymB = Bool.true)
    (hmp : v.mutBorrowPayloadsPlain = Bool.true) :
    As.flatMap RegionAbs.projs = [] ∧
    (∀ ℓ, (As.flatMap RegionAbs.vals).any (Val.containsBorrowShrRes ℓ) = v.containsBorrowShrRes ℓ) ∧
    (∀ ℓ, (As.flatMap RegionAbs.vals).any (Val.containsLoanShr ℓ) = Bool.false) ∧
    (∀ ℓ, (As.flatMap RegionAbs.vals).any (Val.containsLoanMut ℓ) = Bool.false) ∧
    (As.flatMap RegionAbs.vals).flatMap activeLoanMutTys = [] ∧
    (As.flatMap RegionAbs.vals).flatMap activeBorrowMutTys = activeBorrowMutTys v ∧
    (As.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMutData = v.activeBorrowsMutData := by
  have hnoBor_props : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true →
      (∀ ℓ, w.containsBorrowShrRes ℓ = Bool.false) ∧
      activeBorrowMutTys w = [] ∧ w.activeBorrowsMutData = [] := by
    intro w hno
    induction w with
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ =>
      exact ⟨fun _ => rfl, rfl, rfl⟩
    | left u _ ih | right u _ ih => exact ih hno
    | pair v₀ v₁ ih₀ ih₁ =>
      simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hno
      obtain ⟨a1, a2, a3⟩ := ih₀ hno.1
      obtain ⟨b1, b2, b3⟩ := ih₁ hno.2
      exact ⟨fun ℓ => by simp [Val.containsBorrowShrRes, a1 ℓ, b1 ℓ],
        by simp [activeBorrowMutTys, a2, b2],
        by simp [Val.activeBorrowsMutData, a3, b3]⟩
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
      simp [Val.hasNoLoansOrBorrows] at hno
  induction hto with
  | @empty v' hno =>
    obtain ⟨hbr, hbm, hbmd⟩ := hnoBor_props v' hno
    exact ⟨rfl, fun ℓ => by simp [hbr ℓ], fun _ => rfl, fun _ => rfl, rfl, hbm.symm, hbmd.symm⟩
  | plain _ _ hp =>
    obtain ⟨hbr, hls, hlm, hal, hab, hbd⟩ := isPlainVal_noRefs_tsb hp
    exact ⟨rfl, fun ℓ => by simp [hbr ℓ], fun ℓ => by simp [hls ℓ], fun ℓ => by simp [hlm ℓ],
      by simp [hal], by simp [hab], by simp [hbd]⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hm hn hmp
  | pair _ _ _ ihl ihr =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
    simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
    rcases ihl hm.1 hn.1 hmp.1 with ⟨a1, a2, a3, a4, a6, a7, a8⟩
    rcases ihr hm.2 hn.2 hmp.2 with ⟨b1, b2, b3, b4, b6, b7, b8⟩
    refine ⟨by simp [List.flatMap_append, a1, b1],
      fun ℓ => by simp [List.flatMap_append, List.any_append, a2 ℓ, b2 ℓ, Val.containsBorrowShrRes],
      fun ℓ => by simp [List.flatMap_append, List.any_append, a3 ℓ, b3 ℓ],
      fun ℓ => by simp [List.flatMap_append, List.any_append, a4 ℓ, b4 ℓ],
      by simp [List.flatMap_append, a6, b6],
      by simp [List.flatMap_append, a7, b7, activeBorrowMutTys],
      by simp [List.flatMap_append, a8, b8, Val.activeBorrowsMutData]⟩
  | sharedBorrow _ _ ℓ τ =>
    exact ⟨rfl, fun ℓ' => by simp [Val.containsBorrowShrRes], fun _ => rfl, fun _ => rfl,
      rfl, rfl, rfl⟩
  | sharedLoan _ _ _ _ | mutLoan _ _ _ _ => simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ _ _ _ _ => simp [Val.hasNoSymB] at hn
  | @mutBorrow ℓ w As_in absId regions τ_m hnoBor hinner _ _ hty =>
    have hp_w : w.isPlainVal = Bool.true := hmp
    obtain ⟨hp_in, hw_in⟩ := toAbs_isPlainVal_props_tsb hinner hp_w
    have hw_props := isPlainVal_noRefs_tsb hp_w
    have hbr_in : ∀ ℓ', (As_in.flatMap RegionAbs.vals).any (Val.containsBorrowShrRes ℓ') = Bool.false := fun ℓ' => by
      simp only [List.any_eq_false, List.mem_flatMap, Bool.not_eq_true]; rintro z ⟨B, hB, hz⟩
      exact (isPlainVal_noRefs_tsb (hw_in B hB z hz)).1 ℓ'
    have hls_in : ∀ ℓ', (As_in.flatMap RegionAbs.vals).any (Val.containsLoanShr ℓ') = Bool.false := fun ℓ' => by
      simp only [List.any_eq_false, List.mem_flatMap, Bool.not_eq_true]; rintro z ⟨B, hB, hz⟩
      exact (isPlainVal_noRefs_tsb (hw_in B hB z hz)).2.1 ℓ'
    have hlm_in : ∀ ℓ', (As_in.flatMap RegionAbs.vals).any (Val.containsLoanMut ℓ') = Bool.false := fun ℓ' => by
      simp only [List.any_eq_false, List.mem_flatMap, Bool.not_eq_true]; rintro z ⟨B, hB, hz⟩
      exact (isPlainVal_noRefs_tsb (hw_in B hB z hz)).2.2.1 ℓ'
    have hal_in : (As_in.flatMap RegionAbs.vals).flatMap activeLoanMutTys = [] := by
      rw [List.flatMap_eq_nil_iff]; intro z hz; obtain ⟨B, hB, hzB⟩ := List.mem_flatMap.mp hz
      exact (isPlainVal_noRefs_tsb (hw_in B hB z hzB)).2.2.2.1
    have hab_in : (As_in.flatMap RegionAbs.vals).flatMap activeBorrowMutTys = [] := by
      rw [List.flatMap_eq_nil_iff]; intro z hz; obtain ⟨B, hB, hzB⟩ := List.mem_flatMap.mp hz
      exact (isPlainVal_noRefs_tsb (hw_in B hB z hzB)).2.2.2.2.1
    have hbd_in : (As_in.flatMap RegionAbs.vals).flatMap Val.activeBorrowsMutData = [] := by
      rw [List.flatMap_eq_nil_iff]; intro z hz; obtain ⟨B, hB, hzB⟩ := List.mem_flatMap.mp hz
      exact (isPlainVal_noRefs_tsb (hw_in B hB z hzB)).2.2.2.2.2
    refine ⟨by simp [List.flatMap_cons, hp_in],
      fun ℓ' => by simp [List.flatMap_cons, hbr_in ℓ', hw_props.1 ℓ', Val.containsBorrowShrRes],
      fun ℓ' => by simp [List.flatMap_cons, hls_in ℓ', Val.containsLoanShr],
      fun ℓ' => by simp [List.flatMap_cons, hlm_in ℓ', Val.containsLoanMut],
      by simp [List.flatMap_cons, hal_in, activeLoanMutTys],
      by simp [List.flatMap_cons, hab_in, activeBorrowMutTys, Val.ty, hty],
      by simp [List.flatMap_cons, hbd_in, Val.activeBorrowsMutData, Val.ty, hty]⟩

private theorem isNestedMutSlot_false_of_flatMut_tsb :
    ∀ {v : Val} {τ : Ty}, EqUpToRegions v.ty τ → τ.flatMut = Bool.true →
      ∀ p ∈ activeBorrowMutTys v, isNestedMutSlot p.2 = Bool.false := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro _ _ _ _ hp; simp [activeBorrowMutTys] at hp
  | left w _ ih =>
    intro τ heq hflat p hp
    cases heq with | sum heq₀ _ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    exact ih heq₀ hflat.1 p hp
  | right w _ ih =>
    intro τ heq hflat p hp
    cases heq with | sum _ heq₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    exact ih heq₁ hflat.2 p hp
  | loanShr _ w ih =>
    intro τ heq hflat p hp
    exact ih heq hflat p hp
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ heq hflat p hp
    cases heq with | pair heq₀ heq₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [activeBorrowMutTys, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ih₀ heq₀ hflat.1 p hp
    · exact ih₁ heq₁ hflat.2 p hp
  | borrowMut ℓ w _ =>
    intro τ heq hflat p hp
    cases heq with | @refMut _ _ _ τ_in heq_in =>
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    simp only [activeBorrowMutTys, List.mem_singleton] at hp
    subst hp
    have hnb : w.ty.hasBorrows = Bool.false := (eqUpToRegions_hasBorrows_tsb heq_in).trans hflat
    simp [isNestedMutSlot, hnb]

private theorem readHoleStateData?_of_ownValLoanFrac_tsb {Eff : LeanDev.ITree.Effect}
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : SemEnv Eff}
    {h : Hole} {id : Ident} {v : Val} {fb fl : FracMap} {v_llbc : LLBC.Val} {hv_root hu : DataVal}
    {S_sym : SymCtx}
    (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hlook : Ω.lookup h = some v) (hmove : v.canMove = Bool.true) (hnoSymB : v.hasNoSymB = Bool.true)
    (hρ : ρ.vars.lookup? (identKey id) = some hv_root)
    (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    OwnValLoanFrac (GF := GF) γt L S ρ.vars fb fl v v_llbc hu S_sym ⊢
      ⌜readHoleStateData? Ω ρ.vars h = some hu⌝ := by
  have hstrip : v.stripLoans = v := by
    have hno := (canMove_hasNoSymB_props_tsb hmove hnoSymB).1
    cases v <;> simp [Val.hasOuterLoan] at hno <;> rfl
  have heval_prev : evalHolePrevData? ρ.vars h = some hu := by
    clear hlook hmove hnoSymB hstrip
    induction h generalizing hu with
    | id x =>
      dsimp only [Hole.root] at hr; cases hr
      dsimp only [holeToValHole, dataValLookup?] at hlk; cases hlk; exact hρ
    | abs _ _ => simp [Hole.insideAbs] at hna
    | step h δ ih =>
      cases δ <;> simp only [Hole.insideAbs, Hole.root, holeToValHole, evalHolePrevData?, dataValLookup?] at hna hr hlk ⊢
      · cases hp : dataValLookup? hv_root (holeToValHole h) with
        | none => rw [hp] at hlk; cases hlk
        | some w =>
          rw [ih hna hr hp]; rw [hp] at hlk
          cases w <;> simp at hlk; subst hlk; rfl
      · cases hp : dataValLookup? hv_root (holeToValHole h) with
        | none => rw [hp] at hlk; cases hlk
        | some w =>
          rw [ih hna hr hp]; rw [hp] at hlk
          cases w <;> simp at hlk; subst hlk; rfl
      · cases hp : dataValLookup? hv_root (holeToValHole h) with
        | none => rw [hp] at hlk; cases hlk
        | some w =>
          rw [ih hna hr hp]; rw [hp] at hlk
          cases w <;> simp at hlk; subst hlk; rfl
      · cases hp : dataValLookup? hv_root (holeToValHole h) with
        | none => rw [hp] at hlk; cases hlk
        | some w =>
          rw [ih hna hr hp]; rw [hp] at hlk
          cases w <;> simp at hlk; subst hlk; rfl
      · exact ih hna hr hlk
      · exact ih hna hr hlk
  cases v with
  | sym σ₀ τ₀ =>
    dsimp only [OwnValLoanFrac]
    iintro H
    icases H with ⟨%hρσ, _⟩
    ipureintro; simp [readHoleStateData?, hlook, hstrip, hρσ]
  | borrowMut ℓ₀ w₀ =>
    cases w₀ with
    | sym σ₀ τ₀ =>
      dsimp only [OwnValLoanFrac]
      iintro H
      icases H with ⟨%v_in, _, %hρσ, _⟩
      ipureintro; simp [readHoleStateData?, hlook, hstrip, hρσ]
    | bot _ | loanMut _ _ => simp [Val.canMove, Val.canTakeMutBor] at hmove
    | symB _ _ => simp [Val.hasNoSymB] at hnoSymB
    | lit _ | rawPtr _ _ _ | loanShr _ _ | borrowMut _ _
    | borrowShr _ _ | borrowRes _ _ | pair _ _ | left _ _ | right _ _ | ignored _ =>
      iintro _
      ipureintro
      dsimp only [readHoleStateData?]; rw [hlook, Option.map_some, hstrip]
      exact heval_prev
  | bot _ | loanMut _ _ => simp [Val.canMove, Val.canTakeMutBor] at hmove
  | symB _ _ => simp [Val.hasNoSymB] at hnoSymB
  | lit _ | rawPtr _ _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _
  | pair _ _ | left _ _ | right _ _ | ignored _ =>
    iintro _
    ipureintro
    dsimp only [readHoleStateData?]; rw [hlook, Option.map_some, hstrip]
    exact heval_prev

private theorem eqUpToRegions_trans_tsb {τ₁ τ₂ τ₃ : Ty}
    (h₁ : EqUpToRegions τ₁ τ₂) (h₂ : EqUpToRegions τ₂ τ₃) : EqUpToRegions τ₁ τ₃ :=
  eqUpToRegions_iff_eraseRegions_eq.mpr
    ((eqUpToRegions_iff_eraseRegions_eq.mp h₁).trans (eqUpToRegions_iff_eraseRegions_eq.mp h₂))

private theorem eqUpToRegions_symm_tsb {τ₁ τ₂ : Ty}
    (h : EqUpToRegions τ₁ τ₂) : EqUpToRegions τ₂ τ₁ :=
  eqUpToRegions_iff_eraseRegions_eq.mpr (eqUpToRegions_iff_eraseRegions_eq.mp h).symm

private def borrowMutLLBCMatch_tsb (L : Loan → LLBC.Loan) : Val → LLBC.Val → Prop
  | .pair v₀ v₁, .pair u₀ u₁ => borrowMutLLBCMatch_tsb L v₀ u₀ ∧ borrowMutLLBCMatch_tsb L v₁ u₁
  | .left v₀ _, .left u₀ _ | .right v₀ _, .right u₀ _ => borrowMutLLBCMatch_tsb L v₀ u₀
  | .borrowMut ℓ _, .borrowMut ℓ_pl _ => L ℓ = ℓ_pl
  | .lit _, _ | .rawPtr _ _ _, _ | .sym _ _, _ | .borrowShr _ _, _
  | .symB _ _, _ | .bot _, _ | .loanMut _ _, _ | .loanShr _ _, _
  | .borrowRes _ _, _ | .ignored _, _ => True
  | _, _ => False

private abbrev ShrOrigEntry_tsb := Loan × LLBC.Loan × PosFrac × LLBC.Val × DataVal

private def shrOfEntries_tsb (xs : List ShrOrigEntry_tsb) : ShrList :=
  xs.map fun (_, ℓ_pl, q, u_pl, _) => (ℓ_pl, q, u_pl)

private def fracOfEntries_tsb (xs : List ShrOrigEntry_tsb) : FracMap :=
  xs.foldr (fun (ℓ, _, q, _, _) acc => FracMap.add (FracMap.single ℓ q.toShrFrac) acc) FracMap.empty

private theorem shrOfEntries_append_tsb (xs ys : List ShrOrigEntry_tsb) :
    shrOfEntries_tsb (xs ++ ys) = shrOfEntries_tsb xs ++ shrOfEntries_tsb ys :=
  List.map_append ..

private theorem fracOfEntries_append_tsb (xs ys : List ShrOrigEntry_tsb) :
    fracOfEntries_tsb (xs ++ ys) = FracMap.add (fracOfEntries_tsb xs) (fracOfEntries_tsb ys) := by
  induction xs with
  | nil => simp [fracOfEntries_tsb, FracMap.empty_add]
  | cons x xs ih =>
    change FracMap.add (FracMap.single x.1 x.2.2.1.toShrFrac) (fracOfEntries_tsb (xs ++ ys)) =
      FracMap.add (FracMap.add (FracMap.single x.1 x.2.2.1.toShrFrac) (fracOfEntries_tsb xs)) (fracOfEntries_tsb ys)
    rw [ih, FracMap.add_assoc]

private theorem ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions_tsb :
    ∀ {τ₁ τ₂ : Ty} {v : LLBC.Val} {hv : DataVal},
      OwnPlainValTy τ₁ v hv → EqUpToRegions τ₁ τ₂ → τ₂.noRawPtrRegions = Bool.true →
      SymTyMatchesOwn τ₂ v hv ∧ symShrLeaves τ₂ v hv = [] ∧ v.sizeof = τ₂.sizeof
  | .bool, .bool, _, _, h, _, _ => by
    cases h with | bool b => exact ⟨.bool b, rfl, rfl⟩
  | .int, .int, _, _, h, _, _ => by
    cases h with | int n => exact ⟨.int n, rfl, rfl⟩
  | .unit, .unit, _, _, h, _, _ => by
    cases h; exact ⟨.unit, rfl, rfl⟩
  | .rawPtr _, .rawPtr _, _, _, h, _, _ => by
    cases h with | rawPtr bi off _ => exact ⟨.rawPtr bi off _, rfl, rfl⟩
  | .unsafeCell τ₀, .unsafeCell τ', _, _, h, .unsafeCell heq₀, hnr => by
    cases h with | unsafeCell hlen =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hnr₀ : τ₀.noRawPtrRegions = Bool.true := (eqUpToRegions_noRawPtrRegions_tsb heq₀).trans hnr
    refine ⟨.unsafeCell ((sizeof_toLLBCTy τ₀).trans (eqUpToRegions_sizeof_eq_tsb heq₀))
      (hlen.trans (eqUpToRegions_sizeof_eq_tsb heq₀)) (fun hnb' => by
        have hnb₀ : τ₀.hasBorrows = Bool.false := (eqUpToRegions_hasBorrows_tsb heq₀).trans hnb'
        rw [eq_of_eqUpToRegions_of_hasBorrows_false_tsb hnb₀ hnr₀ heq₀]),
      rfl, by simp [LLBC.Val.sizeof, Ty.sizeof, eqUpToRegions_sizeof_eq_tsb heq₀]⟩
  | .adt s₀, .adt s', _, _, h, .adt hadt, hnr => by
    cases h with | adt hmv hlen =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hnr₀ : adtSpecNoRawPtrRegions s₀ = Bool.true :=
      (llbc_eqUpToRegions_tyNoRawPtrRegions_tsb (.adt s₀) (.adt s') (.adt hadt)).trans hnr
    have hname : s₀.name = s'.name := by cases hadt; rfl
    have hsz_s : s₀.sizeof = s'.sizeof := by cases hadt; simp [LLBC.AdtSpec.sizeof]
    rw [hname]
    refine ⟨.adt hadt hmv hlen (fun hnb' => by
        have hnb₀ : s₀.hasBorrows = Bool.false :=
          (eqUpToRegions_hasBorrows_tsb (.adt hadt)).trans hnb'
        exact llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false_tsb _ hnb₀ hnr₀ _ hadt),
      rfl, by simp [LLBC.Val.sizeof, Ty.sizeof, hsz_s]⟩
  | .pair a₀ a₁, .pair b₀ b₁, _, _, .pair h₀ h₁, .pair heq₀ heq₁, hnr => by
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    obtain ⟨s₀, l₀, sz₀⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions_tsb h₀ heq₀ hnr.1
    obtain ⟨s₁, l₁, sz₁⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions_tsb h₁ heq₁ hnr.2
    exact ⟨.pair s₀ s₁, by simp [symShrLeaves, l₀, l₁], by simp [LLBC.Val.sizeof, Ty.sizeof, sz₀, sz₁]⟩
  | .sum a₀ a₁, .sum b₀ b₁, _, _, .left h₀ hsz₁, .sum heq₀ heq₁, hnr => by
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    obtain ⟨s₀, l₀, sz₀⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions_tsb h₀ heq₀ hnr.1
    have hsz₁' := hsz₁.trans (eqUpToRegions_sizeof_eq_tsb heq₁)
    exact ⟨.left s₀ hsz₁', by simpa [symShrLeaves] using l₀,
      by simp [LLBC.Val.sizeof, Ty.sizeof, sz₀, hsz₁']⟩
  | .sum a₀ a₁, .sum b₀ b₁, _, _, .right h₁ hsz₀, .sum heq₀ heq₁, hnr => by
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    obtain ⟨s₁, l₁, sz₁⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions_tsb h₁ heq₁ hnr.2
    have hsz₀' := hsz₀.trans (eqUpToRegions_sizeof_eq_tsb heq₀)
    exact ⟨.right s₁ hsz₀', by simpa [symShrLeaves] using l₁,
      by simp [LLBC.Val.sizeof, Ty.sizeof, sz₁, hsz₀']⟩

private theorem toSymbolicWithBorrows_prep_tsb {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {fb fl : FracMap},
      v.canMove = Bool.true →
      v.hasNoSymB = Bool.true →
      v.mutBorrowPayloadsPlain = Bool.true →
      τ.flatMut = Bool.true →
      τ.noRawPtrRegions = Bool.true →
      τ.noRefInRef = Bool.true →
      EqUpToRegions v.ty τ →
      (∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s,
          w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          v.badBorrowShrResTy ℓ τ_ref = 0 ∧
          S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym) →
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
        ∃ (xs : List ShrOrigEntry_tsb),
          ⌜SymTyMatchesOwn τ v_llbc hv ∧
           SymShrTokMatch (shrOfEntries_tsb xs) (symShrLeaves τ v_llbc hv) ∧
           v_llbc.sizeof = τ.sizeof ∧
           fb = fracOfEntries_tsb xs ∧
           fl = FracMap.empty ∧
           borrowMutLLBCMatch_tsb L v v_llbc ∧
           (∀ p ∈ xs, L p.1 = p.2.1 ∧ S p.1 = some (p.2.2.2.1, p.2.2.2.2))⌝ ∗
          symRawShrTokBag γt (shrOfEntries_tsb xs) := by
  intro v
  induction v with
  | lit l =>
    intro τ v_llbc hv fb fl _ _ _ _ _ _ heq _
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    iexists []
    isplit
    · ipureintro
      refine ⟨by cases l <;> cases heq <;> constructor, by simp [shrOfEntries_tsb, symShrLeaves],
        by cases l <;> cases heq <;> rfl, rfl, rfl, trivial, fun _ h => nomatch h⟩
    · simp only [shrOfEntries_tsb, List.map_nil, symRawShrTokBag]; ipureintro; trivial
  | rawPtr bi off τ_p =>
    intro τ v_llbc hv fb fl _ _ _ _ _ _ heq _
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    cases heq
    iexists []
    isplit
    · ipureintro
      refine ⟨.rawPtr bi off _, by simp [shrOfEntries_tsb, symShrLeaves],
        rfl, rfl, rfl, trivial, fun _ h => nomatch h⟩
    · simp only [shrOfEntries_tsb, List.map_nil, symRawShrTokBag]; ipureintro; trivial
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ _ _ hm; simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ =>
    intro _ _ _ _ _ _ hn; simp [Val.hasNoSymB] at hn
  | sym σ_w τ_w =>
    intro τ v_llbc hv fb fl _ _ _ _ hnr _ heq _
    dsimp only [OwnValLoanFrac]
    iintro %hp; rcases hp with ⟨_, hplain, _, rfl, rfl⟩
    obtain ⟨hsym, hleaves, hsz'⟩ := ownPlainValTy_to_symTyMatchesOwn_of_eqUpToRegions_tsb hplain heq hnr
    iexists []
    isplit
    · ipureintro
      refine ⟨hsym, by simp [shrOfEntries_tsb, hleaves], hsz', rfl, rfl, trivial, fun _ h => nomatch h⟩
    · simp only [shrOfEntries_tsb, List.map_nil, symRawShrTokBag]; ipureintro; trivial
  | left w τ₁_w ih =>
    intro τ v_llbc hv fb fl hm hn hmp hflat hnr hnoRef heq hshr
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v₀, %τ₁_llbc, %hv₀, %⟨rfl, hsz₁, rfl⟩, Hv₀⟩
    have hshr₀ : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          w.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ hc => by
      obtain ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩ := hshr ℓ hc
      exact ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩
    icases ih hm hn hmp hflat.1 hnr.1 hnoRef.1 heq₀ hshr₀ $$ Hv₀ with
      ⟨%xs, ⟨%hm₀, %htok₀, %hsz₀, %hfb, %hfl, %hbm₀, %hxs⟩, Hbag⟩
    have hsz₁' : τ₁_llbc.sizeof = _ := hsz₁.trans (eqUpToRegions_sizeof_eq_tsb heq₁)
    iexists xs
    isplitl []
    · ipureintro
      refine ⟨.left hm₀ hsz₁', by simpa [symShrLeaves] using htok₀,
        by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁'], hfb, hfl, hbm₀, hxs⟩
    · iexact Hbag
  | right w τ₀_w ih =>
    intro τ v_llbc hv fb fl hm hn hmp hflat hnr hnoRef heq hshr
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v₁, %τ₀_llbc, %hv₁, %⟨rfl, hsz₀, rfl⟩, Hv₁⟩
    have hshr₁ : ∀ ℓ, w.containsBorrowShrRes ℓ = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          w.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ hc => by
      obtain ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩ := hshr ℓ hc
      exact ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩
    icases ih hm hn hmp hflat.2 hnr.2 hnoRef.2 heq₁ hshr₁ $$ Hv₁ with
      ⟨%xs, ⟨%hm₁, %htok₁, %hsz₁, %hfb, %hfl, %hbm₁, %hxs⟩, Hbag⟩
    have hsz₀' : τ₀_llbc.sizeof = _ := hsz₀.trans (eqUpToRegions_sizeof_eq_tsb heq₀)
    iexists xs
    isplitl []
    · ipureintro
      refine ⟨.right hm₁ hsz₀', by simpa [symShrLeaves] using htok₁,
        by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₁, hsz₀'], hfb, hfl, hbm₁, hxs⟩
    · iexact Hbag
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ v_llbc hv fb fl hm hn hmp hflat hnr hnoRef heq hshr
    cases heq with | pair heq₀ heq₁ =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
    simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    simp only [Ty.noRefInRef, Bool.and_eq_true] at hnoRef
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %⟨rfl, rfl, rfl, rfl⟩, Hv₀, Hv₁⟩
    have hshr₀ : ∀ ℓ, v₀.containsBorrowShrRes ℓ = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          v₀.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ hc => by
      obtain ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩ :=
        hshr ℓ (by simp [Val.containsBorrowShrRes, hc])
      simp only [Val.badBorrowShrResTy] at hbad
      exact ⟨ws, τr, up, hs, hc1, hc3, Nat.eq_zero_of_add_eq_zero_right hbad, hc4, hc5, hc6⟩
    have hshr₁ : ∀ ℓ, v₁.containsBorrowShrRes ℓ = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          v₁.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ hc => by
      obtain ⟨ws, τr, up, hs, hc1, hc3, hbad, hc4, hc5, hc6⟩ :=
        hshr ℓ (by simp [Val.containsBorrowShrRes, hc])
      simp only [Val.badBorrowShrResTy] at hbad
      exact ⟨ws, τr, up, hs, hc1, hc3, Nat.eq_zero_of_add_eq_zero_left hbad, hc4, hc5, hc6⟩
    icases ih₀ hm.1 hn.1 hmp.1 hflat.1 hnr.1 hnoRef.1 heq₀ hshr₀ $$ Hv₀ with
      ⟨%xs₀, ⟨%hm₀, %htok₀, %hsz₀, %hfb₀, %hfl₀, %hbm₀, %hxs₀⟩, Hbag₀⟩
    icases ih₁ hm.2 hn.2 hmp.2 hflat.2 hnr.2 hnoRef.2 heq₁ hshr₁ $$ Hv₁ with
      ⟨%xs₁, ⟨%hm₁, %htok₁, %hsz₁, %hfb₁, %hfl₁, %hbm₁, %hxs₁⟩, Hbag₁⟩
    iexists (xs₀ ++ xs₁)
    isplitl []
    · ipureintro
      refine ⟨.pair hm₀ hm₁, ?_, by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁],
        by rw [fracOfEntries_append_tsb, hfb₀, hfb₁], by simp [hfl₀, hfl₁, FracMap.add_empty], ⟨hbm₀, hbm₁⟩, ?_⟩
      · rw [shrOfEntries_append_tsb]; simp only [symShrLeaves]
        exact htok₀.append htok₁
      · intro p hp; rcases List.mem_append.mp hp with hp₀ | hp₁
        · exact hxs₀ p hp₀
        · exact hxs₁ p hp₁
    · rw [shrOfEntries_append_tsb]
      iapply (symRawShrTokBag_append γt (shrOfEntries_tsb xs₀) (shrOfEntries_tsb xs₁)).mpr
      iframe Hbag₀ Hbag₁
  | borrowShr ℓ τ_w =>
    intro τ v_llbc hv fb fl _ _ _ hflat hnr hnoRef heq hshr
    cases heq with | @ref _ r_t _ τ_b heq_b =>
    simp only [Ty.flatMut] at hflat
    simp only [Ty.noRawPtrRegions] at hnr
    simp only [Ty.noRefInRef, Bool.and_eq_true, Bool.not_eq_true'] at hnoRef
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q, %a_pl, %u_pl, %hv_s, %hp, Hshr, #Haddr⟩
    rcases hp with ⟨rfl, hS, rfl, rfl, rfl⟩
    obtain ⟨w_shr, τ_ref, u_pl', hv_s', hcan, heq_w, hbad, hS', hnoshr', hval⟩ :=
      hshr ℓ (by simp [Val.containsBorrowShrRes])
    rw [hS] at hS'; cases hS'
    have heq_wref : EqUpToRegions τ_w τ_ref := by
      simp only [Val.badBorrowShrResTy, beq_self_eq_true, Bool.true_and] at hbad
      cases hd : decide (EqUpToRegions τ_w τ_ref) with
      | true => exact of_decide_eq_true hd
      | false => simp [hd] at hbad
    have heq_wb : EqUpToRegions w_shr.ty τ_b :=
      eqUpToRegions_trans_tsb heq_w (eqUpToRegions_trans_tsb (eqUpToRegions_symm_tsb heq_wref) heq_b)
    obtain ⟨hsym_shr, hsz_shr⟩ :=
      symTyMatchesShr_of_valMatchesLLBCShr_tsb hcan hnoRef.1 hflat hnr heq_wb hnoshr' hval
    iexists [(ℓ, L ℓ, q, u_pl, hv)]
    isplitl []
    · ipureintro
      refine ⟨.ref hsym_shr.valHasType, ?_, rfl, by simp [fracOfEntries_tsb, FracMap.add_empty], rfl,
        trivial, fun p hp => ?_⟩
      · have hhref : τ_b.hasRef = Bool.false := by
          have go : ∀ t : Ty, t.hasTopRef = Bool.false → t.flatMut = Bool.true → t.hasRef = Bool.false := by
            intro t htop hfl; induction t with
            | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
            | ref _ _ => simp [Ty.hasTopRef] at htop
            | refMut _ t₀ _ =>
              simp only [Ty.flatMut, Bool.not_eq_true'] at hfl
              simp only [Ty.hasRef]
              exact Ty.hasRef_eq_false_of_hasBorrows_false hfl
            | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
              simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
              simp only [Ty.flatMut, Bool.and_eq_true] at hfl
              simp [Ty.hasRef, ih₀ htop.1 hfl.1, ih₁ htop.2 hfl.2]
          exact go τ_b hnoRef.1 hflat
        simp only [shrOfEntries_tsb, List.map_cons, List.map_nil, symShrLeaves,
          SymShrTokMatch_cons_cons, hhref, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch_nil_nil]
        exact ⟨trivial, hsym_shr, hsz_shr, trivial⟩
      · rcases List.mem_singleton.mp hp with rfl; exact ⟨rfl, hS⟩
    · simp only [shrOfEntries_tsb, List.map_cons, List.map_nil, symRawShrTokBag, symRawShrTok]
      isplitr []; · iexists a_pl; iframe Hshr Haddr
      · ipureintro; trivial
  | borrowMut ℓ w ih =>
    intro τ v_llbc hv fb fl hm hn hmp hflat hnr hnoRef heq hshr
    cases heq with | @refMut _ r_t _ τ_in heq_in =>
    simp only [Val.canMove, Val.canTakeMutBor] at hm
    simp only [Val.hasNoSymB] at hn
    have hplain_w : w.isPlainVal = Bool.true := hmp
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    simp only [Ty.noRawPtrRegions] at hnr
    simp only [Ty.noRefInRef] at hnoRef
    have hnb_w : w.ty.hasBorrows = Bool.false :=
      (eqUpToRegions_hasBorrows_tsb heq_in).trans hflat
    have hnr_w : w.ty.noRawPtrRegions = Bool.true :=
      (eqUpToRegions_noRawPtrRegions_tsb heq_in).trans hnr
    have hw_eq : w.ty = τ_in :=
      eq_of_eqUpToRegions_of_hasBorrows_false_tsb hnb_w hnr_w heq_in
    have hflat_in : τ_in.flatMut = Bool.true := by
      have hfm : ∀ t : Ty, t.hasBorrows = Bool.false → t.flatMut = Bool.true := by
        intro t ht
        induction t with
        | bool | int | unit | rawPtr _ => rfl
        | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at ht
        | pair t₀ t₁ ih₀ ih₁ =>
          simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
          simp [Ty.flatMut, ih₀ ht.1, ih₁ ht.2]
        | sum t₀ t₁ ih₀ ih₁ =>
          simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at ht
          simp [Ty.flatMut, ih₀ ht.1, ih₁ ht.2]
        | unsafeCell t₀ =>
          simp only [Ty.hasBorrows] at ht; simp [Ty.flatMut, ht]
        | adt s =>
          simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq,
            Bool.or_eq_false_iff, Bool.not_eq_false'] at ht
          simp [Ty.flatMut, LLBC.AdtSpec.flatMut_eq, ht.2]
      exact hfm τ_in hflat
    have hmp_in : w.mutBorrowPayloadsPlain = Bool.true := by
      have hmpp : ∀ u : Val, u.isPlainVal = Bool.true → u.mutBorrowPayloadsPlain = Bool.true := by
        intro u hu
        induction u with
        | lit _ | rawPtr _ _ _ | sym _ _ => rfl
        | pair _ _ ih₀ ih₁ =>
          simp only [Val.isPlainVal, Bool.and_eq_true] at hu
          simp [Val.mutBorrowPayloadsPlain, ih₀ hu.1, ih₁ hu.2]
        | left _ _ ih₀ | right _ _ ih₀ => exact ih₀ hu
        | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _
        | borrowRes _ _ | symB _ _ | ignored _ => simp [Val.isPlainVal] at hu
      exact hmpp w hplain_w
    have hno_br_w : ∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.false :=
      (isPlainVal_noRefs_tsb hplain_w).1
    have hshr_in : ∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.true →
        ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
          EqUpToRegions w_shr.ty τ_ref ∧
          w.badBorrowShrResTy ℓ' τ_ref = 0 ∧ S ℓ' = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
          ValMatchesLLBCShr L S ρ w_shr u_pl hv_s S_sym := fun ℓ' hc => by
      rw [hno_br_w ℓ'] at hc; cases hc
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v_in, %rfl, Hv_in⟩
    icases ih hm hn hmp_in hflat_in hnr hnoRef heq_in hshr_in $$ Hv_in with
      ⟨%xs, ⟨%hm_in, %htok_in, %hsz_in, %hfb_in, %hfl_in, _, %hxs⟩, Hbag⟩
    have hplain_in : OwnPlainValTy τ_in v_in hv := hm_in.to_ownPlainValTy hflat
    have his : v_in.isLLBC = Bool.true := hm_in.isLLBC
    have houter : v_in.hasOuterLoan = Bool.false := hm_in.hasOuterLoan_false
    have hnoshr : v_in.hasNoLoanShr = Bool.true := hm_in.hasNoLoanShr
    have hno_shr_bag : symShrLeaves τ_in v_in hv = [] := by
      have hleaves_nil : ∀ {t u d}, OwnPlainValTy t u d → symShrLeaves t u d = [] := by
        intro t u d hp; induction hp with
        | bool | int | unit | rawPtr | unsafeCell | adt => rfl
        | pair _ _ ih₀ ih₁ => simp [symShrLeaves, ih₀, ih₁]
        | left _ _ ih₀ | right _ _ ih₀ => simpa [symShrLeaves] using ih₀
      exact hleaves_nil hplain_in
    rw [hno_shr_bag] at htok_in
    have hxs_nil : xs = [] := by
      cases xs with
      | nil => rfl
      | cons _ _ =>
        simp only [shrOfEntries_tsb, List.map_cons, SymShrTokMatch_cons_nil] at htok_in
    subst hxs_nil
    iexists []
    isplitl []
    · ipureintro
      refine ⟨.refMut his houter hnoshr hsz_in hm_in.valHasType (fun _ => hplain_in)
          (fun hhref => by rw [hflat] at hhref; cases hhref),
        by
          have hhref : τ_in.hasRef = Bool.false := Ty.hasRef_eq_false_of_hasBorrows_false hflat
          simp [shrOfEntries_tsb, symShrLeaves, hhref],
        rfl, hfb_in, hfl_in, rfl, fun _ h => nomatch h⟩
    · iexact Hbag

/-! ### `ProjResShr`, `ProjResMut`, and Back-Closure Helpers -/

private theorem bigSepL_extract_mem_tsb {α : Type} [DecidableEq α] {P : α → IProp GF}
    {xs : List α} {a : α} (_hnd : xs.Nodup) (hmem : a ∈ xs) :
    ([∗list] x ∈ xs, P x) ⊢ P a ∗ ([∗list] x ∈ xs.erase a, P x) := by
  have hperm : xs.Perm (a :: xs.erase a) := List.perm_cons_erase hmem
  iintro H
  ihave Hperm := (BI.BigSepL.bigSepL_perm hperm).mp $$ H
  icases BI.BigSepL.bigSepL_cons.mp $$ Hperm with ⟨Ha, Hrest⟩
  iframe Ha Hrest

private theorem projResShrCore_ref_self_tsb {allowAdt : Bool} {γt : LLBC.ThreadId} {ρ : RegionVar}
    {p : LLBC.Loan × PosFrac × LLBC.Val} {τ₀ : Ty} {v_llbc : LLBC.Val} :
    ProjResShrCore (GF := GF) allowAdt γt [ρ] [p] (.ref ρ τ₀) v_llbc ⊢ symRawShrTok γt p.1 p.2.1 p.2.2 := by
  rcases p with ⟨ℓ_pl, q, u_pl⟩
  rw [ProjResShrCore_ref]
  cases v_llbc with
  | borrowShr _ =>
    cases τ₀.hasRef
    · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.false_eq_true]
      iintro ⟨_, Hraw⟩; iexact Hraw
    · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      iintro ⟨⟨_, Hraw⟩, _⟩; iexact Hraw
  | _ =>
    cases τ₀.hasRef <;> simp <;> (iintro H; iexfalso; iexact H)

private theorem ne_of_mem_erase_tsb {α : Type} [DecidableEq α] {a : α} :
    ∀ {xs : List α}, xs.Nodup → ∀ {r : α}, r ∈ xs.erase a → r ≠ a
  | [], _, _, hr => by cases hr
  | x :: xs, hnd, r, hr => by
    rw [List.nodup_cons] at hnd
    by_cases hxa : x == a
    · have heq := beq_iff_eq.mp hxa; subst heq
      rw [List.erase_cons_head] at hr
      exact fun he => hnd.1 (he ▸ hr)
    · rw [List.erase_cons_tail (by simpa using hxa)] at hr
      rcases List.mem_cons.mp hr with rfl | htl
      · exact fun he => hxa (beq_iff_eq.mpr he)
      · exact ne_of_mem_erase_tsb hnd.2 htl

private theorem projResShrCore_distinctRegions_to_symRawShrTokBag_tsb_aux {γt : LLBC.ThreadId} :
    ∀ (n : Nat),
      (∀ {allowAdt : Bool} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList} {rs : List RegionVar},
        shr.length ≤ n →
        rs.Nodup → (∀ ρ ∈ τ.allRegions, ρ ∈ rs) →
        SymTyMatchesOwn τ v_llbc hv → SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
        ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr τ v_llbc) ⊢ symRawShrTokBag γt shr) ∧
      (∀ {allowAdt : Bool} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList} {rs : List RegionVar},
        shr.length ≤ n →
        rs.Nodup → (∀ ρ ∈ τ.allRegions, ρ ∈ rs) →
        SymTyMatchesShr τ v_llbc hv → SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
        ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr τ v_llbc) ⊢ symRawShrTokBag γt shr) := by
  intro n
  refine Nat.strongRecOn n (fun n ih_n => ?_)
  have hshr_part : ∀ {allowAdt : Bool} {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList} {rs : List RegionVar},
      shr.length ≤ n → rs.Nodup → (∀ ρ ∈ τ.allRegions, ρ ∈ rs) →
      SymTyMatchesShr τ v_llbc hv → SymShrTokMatch shr (symShrLeaves τ v_llbc hv) →
      ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr τ v_llbc) ⊢ symRawShrTokBag γt shr := by
    intro allowAdt τ v_llbc hv shr rs hlen hnd hsub hm
    induction hm generalizing allowAdt shr rs with
    | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ | adt _ _ _ =>
      intro htok
      simp only [symShrLeaves, SymShrTokMatch.nil_iff] at htok
      subst htok; dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
    | @ref ρ τ' ℓ hv' _ =>
      intro htok
      cases shr with
      | nil => simp [symShrLeaves] at htok
      | cons p rest =>
        rcases p with ⟨ℓ_pl, q, u_pl⟩
        simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
        rcases htok with ⟨_, hshr_u, _, htail⟩
        iintro H
        icases bigSepL_extract_mem_tsb hnd (hsub ρ (by simp [Ty.allRegions])) $$ H with ⟨Hρ, Hrest_rs⟩
        cases hhs : τ'.hasRef
        · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail
          subst htail
          ihave Hraw := projResShrCore_ref_self_tsb $$ Hρ
          dsimp only [symRawShrTokBag]; isplitl [Hraw]; · iexact Hraw
          · ipureintro; trivial
        · simp only [hhs, ↓reduceIte] at htail
          cases hsp : splitShrFor τ' u_pl rest with
          | none => rw [hsp] at htail; cases htail
          | some q_sp =>
            rcases q_sp with ⟨shr_sub, shr_after⟩
            rw [hsp] at htail; dsimp only at htail
            rcases htail with ⟨htok_sub, hafter⟩
            rw [SymShrTokMatch.nil_iff] at hafter; subst hafter
            have happ := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at happ; subst happ
            have hlt : shr_sub.length < n := by simp at hlen; omega
            have Hρ' : ProjResShrCore (GF := GF) allowAdt γt [ρ] ((ℓ_pl, q, u_pl) :: shr_sub) (.ref ρ τ') (.borrowShr ℓ) ⊢
                symRawShrTok γt ℓ_pl q u_pl ∗ ProjResShrCore Bool.false γt [ρ] shr_sub τ' u_pl := by
              rw [ProjResShrCore_ref]; simp only [hhs, ↓reduceIte, List.contains_cons, beq_self_eq_true, Bool.true_or]
              iintro ⟨⟨_, Hraw⟩, Hp⟩; iframe Hraw Hp
            have Hother' : ([∗list] r ∈ rs.erase ρ, ProjResShrCore (GF := GF) allowAdt γt [r] ((ℓ_pl, q, u_pl) :: shr_sub) (.ref ρ τ') (.borrowShr ℓ)) ⊢
                ([∗list] r ∈ rs.erase ρ, ProjResShrCore Bool.false γt [r] shr_sub τ' u_pl) := by
              refine BI.BigSepL.bigSepL_mono (fun {_ r} hr => ?_)
              have hne : r ≠ ρ := ne_of_mem_erase_tsb hnd (List.mem_of_getElem? hr)
              have hc : ([r].contains ρ) = Bool.false := by simp [Ne.symm hne]
              rw [ProjResShrCore_ref]; simp only [hhs, ↓reduceIte, hc, Bool.false_eq_true]
              iintro ⟨_, Hp⟩; iexact Hp
            icases Hρ' $$ Hρ with ⟨Hraw, Hp_ρ⟩
            ihave Hp_other := Hother' $$ Hrest_rs
            ihave Hp_all : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) Bool.false γt [r] shr_sub τ' u_pl) $$ [Hp_ρ Hp_other]
            · iapply (BI.BigSepL.bigSepL_perm (List.perm_cons_erase (hsub ρ (by simp [Ty.allRegions])))).mpr
              iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hp_ρ Hp_other
            ihave Hbag_rest := (ih_n shr_sub.length hlt).2 (Nat.le_refl _) hnd
              (fun r hr => hsub r (by simp [Ty.allRegions, hr])) hshr_u htok_sub $$ Hp_all
            dsimp only [symRawShrTokBag]; iframe Hraw Hbag_rest
    | @refMut ρ τ_in ℓ u_in hv' _ _ _ _ _ _ _ ih_shr =>
      intro htok
      cases hhs : τ_in.hasRef
      · simp only [symShrLeaves, hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htok
        subst htok; dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
      · simp only [symShrLeaves, hhs, ↓reduceIte] at htok
        iintro H
        have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.refMut ρ τ_in) (.borrowMut ℓ u_in)) ⊢
            ([∗list] r ∈ rs, ProjResShrCore Bool.false γt [r] shr τ_in u_in) :=
          BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_refMut]; simp [hhs])
        ihave H'' := H' $$ H
        iapply (ih_shr (Ty.hasBorrows_of_hasRef hhs) hlen hnd (fun r hr => hsub r (by simp [Ty.allRegions, hr])) htok) $$ H''
    | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ hm₀ hm₁ ih₀ ih₁ =>
      intro htok
      simp only [symShrLeaves, symShrTokMatch_append_iff] at htok
      obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := htok
      have hsp : splitShrFor τ₀ v₀ (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
        splitShrListFor_append_right (rem := shr₁) _ (SymShrTokMatch_splitShrFor_eq_some_of_shr hm₀ htok₀)
      have hlen₀ : shr₀.length ≤ n := by simp at hlen; omega
      have hlen₁ : shr₁.length ≤ n := by simp at hlen; omega
      iintro H
      have hsplit : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] (shr₀ ++ shr₁) (.pair τ₀ τ₁) (.pair v₀ v₁)) ⊢
          ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr₀ τ₀ v₀) ∗
          ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr₁ τ₁ v₁) := by
        refine (BI.BigSepL.bigSepL_mono (fun {_ _} _ => ?_)).trans BI.BigSepL.bigSepL_sep_eqv.1
        rw [ProjResShrCore_pair, hsp]
      icases hsplit $$ H with ⟨H₀, H₁⟩
      ihave Hb₀ := ih₀ hlen₀ hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) htok₀ $$ H₀
      ihave Hb₁ := ih₁ hlen₁ hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) htok₁ $$ H₁
      iapply (symRawShrTokBag_append γt shr₀ shr₁).mpr; iframe Hb₀ Hb₁
    | @left τ₀ τ₁ u τ₁_llbc _ hm₀ _ ih₀ =>
      intro htok; iintro H
      have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.sum τ₀ τ₁) (.left u τ₁_llbc)) ⊢
          ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr τ₀ u) :=
        BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_sum_left])
      ihave H'' := H' $$ H
      iapply (ih₀ hlen hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) (by simpa [symShrLeaves] using htok)) $$ H''
    | @right τ₀ τ₁ u τ₀_llbc _ hm₁ _ ih₁ =>
      intro htok; iintro H
      have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.sum τ₀ τ₁) (.right u τ₀_llbc)) ⊢
          ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr τ₁ u) :=
        BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_sum_right])
      ihave H'' := H' $$ H
      iapply (ih₁ hlen hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) (by simpa [symShrLeaves] using htok)) $$ H''
  refine ⟨?_, hshr_part⟩
  intro allowAdt τ v_llbc hv shr rs hlen hnd hsub hm
  induction hm generalizing allowAdt shr rs with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ _ _ _ =>
    intro htok
    simp only [symShrLeaves, SymShrTokMatch.nil_iff] at htok
    subst htok; dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
  | @ref ρ τ' ℓ hv' _ =>
    intro htok
    cases shr with
    | nil => simp [symShrLeaves] at htok
    | cons p rest =>
      rcases p with ⟨ℓ_pl, q, u_pl⟩
      simp only [symShrLeaves, SymShrTokMatch_cons_cons] at htok
      rcases htok with ⟨_, hshr_u, _, htail⟩
      iintro H
      icases bigSepL_extract_mem_tsb hnd (hsub ρ (by simp [Ty.allRegions])) $$ H with ⟨Hρ, Hrest_rs⟩
      cases hhs : τ'.hasRef
      · simp only [hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htail
        subst htail
        ihave Hraw := projResShrCore_ref_self_tsb $$ Hρ
        dsimp only [symRawShrTokBag]; isplitl [Hraw]; · iexact Hraw
        · ipureintro; trivial
      · simp only [hhs, ↓reduceIte] at htail
        cases hsp : splitShrFor τ' u_pl rest with
        | none => rw [hsp] at htail; cases htail
        | some q_sp =>
          rcases q_sp with ⟨shr_sub, shr_after⟩
          rw [hsp] at htail; dsimp only at htail
          rcases htail with ⟨htok_sub, hafter⟩
          rw [SymShrTokMatch.nil_iff] at hafter; subst hafter
          have happ := (splitShrListFor_eq_some_append _ hsp).1
          rw [List.append_nil] at happ; subst happ
          have hlt : shr_sub.length < n := by simp at hlen; omega
          have Hρ' : ProjResShrCore (GF := GF) allowAdt γt [ρ] ((ℓ_pl, q, u_pl) :: shr_sub) (.ref ρ τ') (.borrowShr ℓ) ⊢
              symRawShrTok γt ℓ_pl q u_pl ∗ ProjResShrCore Bool.false γt [ρ] shr_sub τ' u_pl := by
            rw [ProjResShrCore_ref]; simp only [hhs, ↓reduceIte, List.contains_cons, beq_self_eq_true, Bool.true_or]
            iintro ⟨⟨_, Hraw⟩, Hp⟩; iframe Hraw Hp
          have Hother' : ([∗list] r ∈ rs.erase ρ, ProjResShrCore (GF := GF) allowAdt γt [r] ((ℓ_pl, q, u_pl) :: shr_sub) (.ref ρ τ') (.borrowShr ℓ)) ⊢
              ([∗list] r ∈ rs.erase ρ, ProjResShrCore Bool.false γt [r] shr_sub τ' u_pl) := by
            refine BI.BigSepL.bigSepL_mono (fun {_ r} hr => ?_)
            have hne : r ≠ ρ := ne_of_mem_erase_tsb hnd (List.mem_of_getElem? hr)
            have hc : ([r].contains ρ) = Bool.false := by simp [Ne.symm hne]
            rw [ProjResShrCore_ref]; simp only [hhs, ↓reduceIte, hc, Bool.false_eq_true]
            iintro ⟨_, Hp⟩; iexact Hp
          icases Hρ' $$ Hρ with ⟨Hraw, Hp_ρ⟩
          ihave Hp_other := Hother' $$ Hrest_rs
          ihave Hp_all : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) Bool.false γt [r] shr_sub τ' u_pl) $$ [Hp_ρ Hp_other]
          · iapply (BI.BigSepL.bigSepL_perm (List.perm_cons_erase (hsub ρ (by simp [Ty.allRegions])))).mpr
            iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hp_ρ Hp_other
          ihave Hbag_rest := (ih_n shr_sub.length hlt).2 (Nat.le_refl _) hnd
            (fun r hr => hsub r (by simp [Ty.allRegions, hr])) hshr_u htok_sub $$ Hp_all
          dsimp only [symRawShrTokBag]; iframe Hraw Hbag_rest
  | @refMut ρ τ_in ℓ v_in hv' _ _ _ _ _ _ _ ih_own =>
    intro htok
    cases hhs : τ_in.hasRef
    · simp only [symShrLeaves, hhs, Bool.false_eq_true, ↓reduceIte, SymShrTokMatch.nil_iff] at htok
      subst htok; dsimp only [symRawShrTokBag]; iintro _; ipureintro; trivial
    · simp only [symShrLeaves, hhs, ↓reduceIte] at htok
      iintro H
      have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.refMut ρ τ_in) (.borrowMut ℓ v_in)) ⊢
          ([∗list] r ∈ rs, ProjResShrCore Bool.false γt [r] shr τ_in v_in) :=
        BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_refMut]; simp [hhs])
      ihave H'' := H' $$ H
      iapply (ih_own (Ty.hasBorrows_of_hasRef hhs) hlen hnd (fun r hr => hsub r (by simp [Ty.allRegions, hr])) htok) $$ H''
  | @pair τ₀ τ₁ v₀ v₁ hv₀ hv₁ hm₀ hm₁ ih₀ ih₁ =>
    intro htok
    simp only [symShrLeaves, symShrTokMatch_append_iff] at htok
    obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := htok
    have hsp : splitShrFor τ₀ v₀ (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
      splitShrListFor_append_right (rem := shr₁) _ (SymShrTokMatch_splitShrFor_eq_some hm₀ htok₀)
    have hlen₀ : shr₀.length ≤ n := by simp at hlen; omega
    have hlen₁ : shr₁.length ≤ n := by simp at hlen; omega
    iintro H
    have hsplit : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] (shr₀ ++ shr₁) (.pair τ₀ τ₁) (.pair v₀ v₁)) ⊢
        ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr₀ τ₀ v₀) ∗
        ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr₁ τ₁ v₁) := by
      refine (BI.BigSepL.bigSepL_mono (fun {_ _} _ => ?_)).trans BI.BigSepL.bigSepL_sep_eqv.1
      rw [ProjResShrCore_pair, hsp]
    icases hsplit $$ H with ⟨H₀, H₁⟩
    ihave Hb₀ := ih₀ hlen₀ hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) htok₀ $$ H₀
    ihave Hb₁ := ih₁ hlen₁ hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) htok₁ $$ H₁
    iapply (symRawShrTokBag_append γt shr₀ shr₁).mpr; iframe Hb₀ Hb₁
  | @left τ₀ τ₁ v τ₁_llbc _ hm₀ _ ih₀ =>
    intro htok; iintro H
    have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.sum τ₀ τ₁) (.left v τ₁_llbc)) ⊢
        ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr τ₀ v) :=
      BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_sum_left])
    ihave H'' := H' $$ H
    iapply (ih₀ hlen hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) (by simpa [symShrLeaves] using htok)) $$ H''
  | @right τ₀ τ₁ v τ₀_llbc _ hm₁ _ ih₁ =>
    intro htok; iintro H
    have H' : ([∗list] r ∈ rs, ProjResShrCore (GF := GF) allowAdt γt [r] shr (.sum τ₀ τ₁) (.right v τ₀_llbc)) ⊢
        ([∗list] r ∈ rs, ProjResShrCore allowAdt γt [r] shr τ₁ v) :=
      BI.BigSepL.bigSepL_mono (fun {_ _} _ => by rw [ProjResShrCore_sum_right])
    ihave H'' := H' $$ H
    iapply (ih₁ hlen hnd (fun ρ hρ => hsub ρ (by simp [Ty.allRegions, hρ])) (by simpa [symShrLeaves] using htok)) $$ H''

private theorem projResShr_distinctRegions_to_symRawShrTokBag_tsb {γt : LLBC.ThreadId}
    {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal} {shr : ShrList} {rs : List RegionVar}
    (hnd : rs.Nodup)
    (hsub : ∀ ρ ∈ τ.allRegions, ρ ∈ rs)
    (hmatch : SymTyMatchesOwn τ v_llbc hv)
    (htok : SymShrTokMatch shr (symShrLeaves τ v_llbc hv)) :
    ([∗list] r ∈ rs, ProjResShr (GF := GF) γt [r] shr τ v_llbc) ⊢ symRawShrTokBag γt shr :=
  (projResShrCore_distinctRegions_to_symRawShrTokBag_tsb_aux shr.length).1
    (Nat.le_refl _) hnd hsub hmatch htok

private theorem symRawShrTokBag_to_shrTokBag_tsb {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} :
    ∀ {xs : List ShrOrigEntry_tsb},
      (∀ p ∈ xs, L p.1 = p.2.1 ∧ S p.1 = some (p.2.2.2.1, p.2.2.2.2)) →
      symRawShrTokBag (GF := GF) γt (shrOfEntries_tsb xs) ⊢
        ∃ ls_out : List Loan,
          ⌜ls_out.Nodup ∧ ∀ ℓ, (fracOfEntries_tsb xs ℓ).isSome = Bool.true → ℓ ∈ ls_out⌝ ∗
          shrTokBag γt L S (fracOfEntries_tsb xs) ls_out
  | [], _ => by
    iintro _
    iexists []
    isplit
    · ipureintro; exact ⟨List.nodup_nil, fun ℓ h => by simp [fracOfEntries_tsb, FracMap.empty] at h⟩
    · dsimp only [fracOfEntries_tsb, List.foldr_nil]
      iapply shrTokBag_empty
  | (ℓ, ℓ_pl, q, u_pl, hv_s) :: rest, hxs => by
    obtain ⟨hL, hS⟩ := hxs (ℓ, ℓ_pl, q, u_pl, hv_s) List.mem_cons_self
    have hrest := symRawShrTokBag_to_shrTokBag_tsb (γt := γt) (L := L) (S := S)
      (xs := rest) (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
    change symRawShrTokBag (GF := GF) γt ((ℓ_pl, q, u_pl) :: shrOfEntries_tsb rest) ⊢ _
    have hfe : fracOfEntries_tsb ((ℓ, ℓ_pl, q, u_pl, hv_s) :: rest) =
        FracMap.add (FracMap.single ℓ q.toShrFrac) (fracOfEntries_tsb rest) := rfl
    rw [hfe]
    dsimp only [symRawShrTokBag]
    iintro ⟨Hraw, Hbag⟩
    ihave Htok : optShrTok (GF := GF) γt L S ℓ (some q.toShrFrac) $$ [Hraw]
    · iapply (symRawShrTok_to_optShrTok γt L S ℓ ℓ_pl q u_pl hv_s hL hS) $$ Hraw
    icases hrest $$ Hbag with ⟨%ls, ⟨%hnd, %hcov⟩, Hls⟩
    let ls' := if ℓ ∈ ls then ls else ℓ :: ls
    have hnd' : ls'.Nodup := by
      by_cases hm : ℓ ∈ ls
      · simp [ls', hm, hnd]
      · simp [ls', hm, hnd]
    have hcov' : ∀ ℓ', (FracMap.add (FracMap.single ℓ q.toShrFrac) (fracOfEntries_tsb rest) ℓ').isSome = Bool.true → ℓ' ∈ ls' := by
      intro ℓ' hs
      by_cases he : ℓ' = ℓ
      · subst he
        by_cases hm : ℓ' ∈ ls
        · simp [ls', hm]
        · simp [ls', hm]
      · have hs' : (fracOfEntries_tsb rest ℓ').isSome = Bool.true := by
          simp only [FracMap.add, FracMap.single, beq_false_of_ne he] at hs; exact hs
        have hmem := hcov ℓ' hs'
        by_cases hm : ℓ ∈ ls
        · simp [ls', hm, hmem]
        · simp [ls', hm, hmem]
    iexists ls'
    isplit
    · ipureintro; exact ⟨hnd', hcov'⟩
    · iapply (shrTokBag_deposit_single γt L S ℓ q.toShrFrac hnd hcov)
      iframe Htok Hls

private theorem nodup_fst_filterMap_tsb {α : Type} (f : RegionVar × DataVal → Option α)
    (g : α → RegionVar) (hg : ∀ p a, f p = some a → g a = p.1)
    {xs : List (RegionVar × DataVal)} (hnd : (xs.map Prod.fst).Nodup) :
    ((xs.filterMap f).map g).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filterMap_cons]
    cases hf : f x with
    | none => exact ih hnd.2
    | some a =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, ih hnd.2⟩
      obtain ⟨b, hb, hgb⟩ := List.mem_map.mp hmem
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hb
      have hxy : x.1 = y.1 := (hg x a hf).symm.trans (hgb.symm.trans (hg y b hfy))
      rw [hxy]
      exact List.mem_map_of_mem hy

private theorem projResMut_pair_none_some_tsb {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ u₁ : LLBC.Val} {dv : DataVal} {dt₁ : DataTy}
    (h0 : giveBackDataTy? R τ₀ = none) (h1 : giveBackDataTy? R τ₁ = some dt₁) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair u₀ u₁) dv ⊢ ProjResMut γt R τ₁ u₁ dv := by
  dsimp only [ProjResMut]; rw [h0, h1]

private theorem projResMut_pair_some_none_tsb {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ u₁ : LLBC.Val} {dv : DataVal} {dt₀ : DataTy}
    (h0 : giveBackDataTy? R τ₀ = some dt₀) (h1 : giveBackDataTy? R τ₁ = none) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair u₀ u₁) dv ⊢ ProjResMut γt R τ₀ u₀ dv := by
  dsimp only [ProjResMut]; rw [h0, h1]

private theorem projResMut_pair_some_some_tsb {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ u₁ : LLBC.Val} {dv₀ dv₁ : DataVal} {dt₀ dt₁ : DataTy}
    (h0 : giveBackDataTy? R τ₀ = some dt₀) (h1 : giveBackDataTy? R τ₁ = some dt₁) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair u₀ u₁) (.pair dv₀ dv₁) ⊢
      ProjResMut γt R τ₀ u₀ dv₀ ∗ ProjResMut γt R τ₁ u₁ dv₁ := by
  dsimp only [ProjResMut]; rw [h0, h1]

private theorem projResMut_pair_some_some_elim_tsb {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ u₁ : LLBC.Val} {dv : DataVal} {dt₀ dt₁ : DataTy}
    (h0 : giveBackDataTy? R τ₀ = some dt₀) (h1 : giveBackDataTy? R τ₁ = some dt₁)
    (hnp : ∀ a b, dv ≠ .pair a b) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair u₀ u₁) dv ⊢ ⌜False⌝ := by
  cases dv with
  | pair a b => exact absurd rfl (hnp a b)
  | _ => dsimp only [ProjResMut]; rw [h0, h1]

private theorem projResMut_list_split_pair_tsb {γt : LLBC.ThreadId}
    {τ₀ τ₁ : Ty} {u₀ u₁ : LLBC.Val} :
    ∀ regVals : List (RegionVar × DataVal),
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] (.pair τ₀ τ₁) (.pair u₀ u₁) p.2) ⊢
        ⌜(∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₀).isSome = Bool.true →
            ∃ dv₀, (r, dv₀) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).1.map (r, ·)) ∧
         (∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₁).isSome = Bool.true →
            ∃ dv₁, (r, dv₁) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).2.map (r, ·))⌝ ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).1.map (r, ·),
          ProjResMut γt [p.1] τ₀ u₀ p.2) ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀ τ₁ dv).2.map (r, ·),
          ProjResMut γt [p.1] τ₁ u₁ p.2)
  | [] => by
    iintro _
    isplit
    · ipureintro; exact ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    · simp only [List.filterMap_nil]
      isplitl [] <;> (iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial)
  | (r, dv) :: rest => by
    have ih := projResMut_list_split_pair_tsb (γt := γt) (τ₀ := τ₀) (τ₁ := τ₁) (u₀ := u₀) (u₁ := u₁) rest
    dsimp only [List.filterMap_cons]
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    icases ih $$ Htl with ⟨⟨%hp₀, %hp₁⟩, Ht₀, Ht₁⟩
    dsimp only [splitRegGBsPair]
    cases h0 : giveBackDataTy? [r] τ₀ <;> cases h1 : giveBackDataTy? [r] τ₁
    · simp only [Option.map_none]
      isplit
      · ipureintro
        refine ⟨fun r' dv' hm hg => ?_, fun r' dv' hm hg => ?_⟩
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; simp [h0] at hg
          · exact hp₀ r' dv' ht hg
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; simp [h1] at hg
          · exact hp₁ r' dv' ht hg
      · iframe Ht₀ Ht₁
    · simp only [Option.map_none, Option.map_some]
      ihave Hhd₁ := projResMut_pair_none_some_tsb h0 h1 $$ Hhd
      isplit
      · ipureintro
        refine ⟨fun r' dv' hm hg => ?_, fun r' dv' hm hg => ?_⟩
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; simp [h0] at hg
          · exact hp₀ r' dv' ht hg
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; exact ⟨dv, List.mem_cons_self⟩
          · exact (hp₁ r' dv' ht hg).imp fun _ h => List.mem_cons_of_mem _ h
      · isplitl [Ht₀]; · iexact Ht₀
        · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₁ Ht₁
    · simp only [Option.map_none, Option.map_some]
      ihave Hhd₀ := projResMut_pair_some_none_tsb h0 h1 $$ Hhd
      isplit
      · ipureintro
        refine ⟨fun r' dv' hm hg => ?_, fun r' dv' hm hg => ?_⟩
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; exact ⟨dv, List.mem_cons_self⟩
          · exact (hp₀ r' dv' ht hg).imp fun _ h => List.mem_cons_of_mem _ h
        · rcases List.mem_cons.mp hm with he | ht
          · cases he; simp [h1] at hg
          · exact hp₁ r' dv' ht hg
      · isplitr [Ht₁]; · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₀ Ht₀
        · iexact Ht₁
    · cases dv with
      | pair dv₀ dv₁ =>
        simp only [Option.map_some]
        icases projResMut_pair_some_some_tsb h0 h1 $$ Hhd with ⟨H₀, H₁⟩
        isplit
        · ipureintro
          refine ⟨fun r' dv' hm hg => ?_, fun r' dv' hm hg => ?_⟩
          · rcases List.mem_cons.mp hm with he | ht
            · cases he; exact ⟨dv₀, List.mem_cons_self⟩
            · exact (hp₀ r' dv' ht hg).imp fun _ h => List.mem_cons_of_mem _ h
          · rcases List.mem_cons.mp hm with he | ht
            · cases he; exact ⟨dv₁, List.mem_cons_self⟩
            · exact (hp₁ r' dv' ht hg).imp fun _ h => List.mem_cons_of_mem _ h
        · isplitl [H₀ Ht₀]
          · iapply BI.BigSepL.bigSepL_cons.mpr; iframe H₀ Ht₀
          · iapply BI.BigSepL.bigSepL_cons.mpr; iframe H₁ Ht₁
      | _ =>
        all_goals
          icases projResMut_pair_some_some_elim_tsb h0 h1 (fun _ _ h => by cases h) $$ Hhd with %hf
          cases hf

private theorem projResMut_sum_left_some_tsb {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {dv₀ : DataVal} {dt : DataTy}
    (hg : giveBackDataTy? R (.sum τ₀ τ₁) = some dt) :
    ProjResMut (GF := GF) γt R (.sum τ₀ τ₁) (.left u₀ τ₁_llbc) (.inl dv₀) ⊢
      ProjResMut γt R τ₀ u₀ dv₀ := by
  dsimp only [ProjResMut]; rw [hg]

private theorem projResMut_sum_left_elim_tsb {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} {dv : DataVal} {dt : DataTy}
    (hg : giveBackDataTy? R (.sum τ₀ τ₁) = some dt)
    (hni : ∀ a, dv ≠ .inl a) :
    ProjResMut (GF := GF) γt R (.sum τ₀ τ₁) (.left u₀ τ₁_llbc) dv ⊢ ⌜False⌝ := by
  cases dv with
  | inl a => exact absurd rfl (hni a)
  | _ => dsimp only [ProjResMut]; rw [hg]

private theorem projResMut_sum_right_some_tsb {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {dv₁ : DataVal} {dt : DataTy}
    (hg : giveBackDataTy? R (.sum τ₀ τ₁) = some dt) :
    ProjResMut (GF := GF) γt R (.sum τ₀ τ₁) (.right u₁ τ₀_llbc) (.inr dv₁) ⊢
      ProjResMut γt R τ₁ u₁ dv₁ := by
  dsimp only [ProjResMut]; rw [hg]

private theorem projResMut_sum_right_elim_tsb {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ₀ τ₁ : Ty} {u₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} {dv : DataVal} {dt : DataTy}
    (hg : giveBackDataTy? R (.sum τ₀ τ₁) = some dt)
    (hnr : ∀ a, dv ≠ .inr a) :
    ProjResMut (GF := GF) γt R (.sum τ₀ τ₁) (.right u₁ τ₀_llbc) dv ⊢ ⌜False⌝ := by
  cases dv with
  | inr a => exact absurd rfl (hnr a)
  | _ => dsimp only [ProjResMut]; rw [hg]

private theorem projResMut_list_split_left_tsb {γt : LLBC.ThreadId}
    {τ₀ τ₁ : Ty} {u₀ : LLBC.Val} {τ₁_llbc : LLBC.Ty} :
    ∀ regVals : List (RegionVar × DataVal),
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] (.sum τ₀ τ₁) (.left u₀ τ₁_llbc) p.2) ⊢
        ⌜∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₀).isSome = Bool.true →
            ∃ dv₀, (r, dv₀) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsLeft [r] τ₀ τ₁ dv).map (r, ·)⌝ ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsLeft [r] τ₀ τ₁ dv).map (r, ·),
          ProjResMut γt [p.1] τ₀ u₀ p.2)
  | [] => by
    iintro _
    isplit
    · ipureintro; exact fun _ _ h => (nomatch h)
    · simp only [List.filterMap_nil]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | (r, dv) :: rest => by
    have ih := projResMut_list_split_left_tsb (γt := γt) (τ₀ := τ₀) (τ₁ := τ₁) (u₀ := u₀) (τ₁_llbc := τ₁_llbc) rest
    dsimp only [List.filterMap_cons]
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    icases ih $$ Htl with ⟨%hp, Ht₀⟩
    dsimp only [splitRegGBsLeft]
    cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁) with
    | none =>
      have hg₀ : giveBackDataTy? [r] τ₀ = none := by
        dsimp only [giveBackDataTy?] at hg
        cases h0 : giveBackDataTy? [r] τ₀ <;> cases h1 : giveBackDataTy? [r] τ₁ <;> simp [h0, h1] at hg ⊢
      rw [hg₀]; simp only [Option.map_none]
      isplit
      · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
        · cases he; simp [hg₀] at hg'
        · exact hp r' dv' ht hg'
      · iexact Ht₀
    | some _ =>
      cases dv with
      | inl dv₀ =>
        cases h0 : giveBackDataTy? [r] τ₀ with
        | none =>
          simp only [Option.map_none]
          isplit
          · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; simp [h0] at hg'
            · exact hp r' dv' ht hg'
          · iexact Ht₀
        | some _ =>
          simp only [Option.map_some]
          ihave Hhd₀ := projResMut_sum_left_some_tsb hg $$ Hhd
          isplit
          · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; exact ⟨dv₀, List.mem_cons_self⟩
            · exact (hp r' dv' ht hg').imp fun _ h => List.mem_cons_of_mem _ h
          · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₀ Ht₀
      | _ =>
        all_goals
          icases projResMut_sum_left_elim_tsb hg (fun _ h => by cases h) $$ Hhd with %hf
          cases hf

private theorem projResMut_list_split_right_tsb {γt : LLBC.ThreadId}
    {τ₀ τ₁ : Ty} {u₁ : LLBC.Val} {τ₀_llbc : LLBC.Ty} :
    ∀ regVals : List (RegionVar × DataVal),
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] (.sum τ₀ τ₁) (.right u₁ τ₀_llbc) p.2) ⊢
        ⌜∀ r dv, (r, dv) ∈ regVals → (giveBackDataTy? [r] τ₁).isSome = Bool.true →
            ∃ dv₁, (r, dv₁) ∈ regVals.filterMap fun (r, dv) => (splitRegGBsRight [r] τ₀ τ₁ dv).map (r, ·)⌝ ∗
        ([∗list] p ∈ regVals.filterMap fun (r, dv) => (splitRegGBsRight [r] τ₀ τ₁ dv).map (r, ·),
          ProjResMut γt [p.1] τ₁ u₁ p.2)
  | [] => by
    iintro _
    isplit
    · ipureintro; exact fun _ _ h => (nomatch h)
    · simp only [List.filterMap_nil]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | (r, dv) :: rest => by
    have ih := projResMut_list_split_right_tsb (γt := γt) (τ₀ := τ₀) (τ₁ := τ₁) (u₁ := u₁) (τ₀_llbc := τ₀_llbc) rest
    dsimp only [List.filterMap_cons]
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
    icases ih $$ Htl with ⟨%hp, Ht₁⟩
    dsimp only [splitRegGBsRight]
    cases hg : giveBackDataTy? [r] (.sum τ₀ τ₁) with
    | none =>
      have hg₁ : giveBackDataTy? [r] τ₁ = none := by
        dsimp only [giveBackDataTy?] at hg
        cases h0 : giveBackDataTy? [r] τ₀ <;> cases h1 : giveBackDataTy? [r] τ₁ <;> simp [h0, h1] at hg ⊢
      rw [hg₁]; simp only [Option.map_none]
      isplit
      · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
        · cases he; simp [hg₁] at hg'
        · exact hp r' dv' ht hg'
      · iexact Ht₁
    | some _ =>
      cases dv with
      | inr dv₁ =>
        cases h1 : giveBackDataTy? [r] τ₁ with
        | none =>
          simp only [Option.map_none]
          isplit
          · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; simp [h1] at hg'
            · exact hp r' dv' ht hg'
          · iexact Ht₁
        | some _ =>
          simp only [Option.map_some]
          ihave Hhd₁ := projResMut_sum_right_some_tsb hg $$ Hhd
          isplit
          · ipureintro; intro r' dv' hm hg'; rcases List.mem_cons.mp hm with he | ht
            · cases he; exact ⟨dv₁, List.mem_cons_self⟩
            · exact (hp r' dv' ht hg').imp fun _ h => List.mem_cons_of_mem _ h
          · iapply BI.BigSepL.bigSepL_cons.mpr; iframe Hhd₁ Ht₁
      | _ =>
        all_goals
          icases projResMut_sum_right_elim_tsb hg (fun _ h => by cases h) $$ Hhd with %hf
          cases hf

private theorem projSymBRegVal?_eq_some_of_mem_tsb {r : RegionVar} {dv : DataVal} :
    ∀ {regVals : List (RegionVar × DataVal)},
      (regVals.map Prod.fst).Nodup → (r, dv) ∈ regVals →
      projSymBRegVal? regVals r = some dv
  | [], _, hmem => nomatch hmem
  | (r', dv') :: rest, hnd, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    dsimp only [projSymBRegVal?]
    simp only [List.find?]
    rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htl
    · simp
    · have hmem_fst : r ∈ rest.map Prod.fst := List.mem_map_of_mem htl
      have hne : (r' == r) = Bool.false := beq_false_of_ne (fun heq => hnd.1 (heq ▸ hmem_fst))
      simp only [hne]
      exact projSymBRegVal?_eq_some_of_mem_tsb hnd.2 htl

private theorem absMutBorrowOutputs_append_tsb {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {slots₀ slots₁ : List (Loan × Ty)} {hvs₀ hvs₁ : List DataVal},
      slots₀.length = hvs₀.length →
      absMutBorrowOutputs (GF := GF) γt L slots₀ hvs₀ ∗
        absMutBorrowOutputs γt L slots₁ hvs₁ ⊢
        absMutBorrowOutputs γt L (slots₀ ++ slots₁) (hvs₀ ++ hvs₁)
  | [], slots₁, hvs₀, hvs₁, hlen => by
    cases hvs₀ with
    | nil =>
      simp only [List.nil_append]
      iintro ⟨_, H₁⟩; iexact H₁
    | cons _ _ => cases hlen
  | _ :: _, _, [], _, hlen => by cases hlen
  | (ℓ, τ) :: rest, slots₁, hv :: hvs₀, hvs₁, hlen => by
    dsimp only [List.cons_append, absMutBorrowOutputs]
    iintro ⟨⟨Hhd, Htl⟩, H₁⟩
    isplitl [Hhd]; · iexact Hhd
    · iapply (absMutBorrowOutputs_append_tsb (Nat.succ.inj hlen)); iframe Htl H₁

private theorem projResMut_collectHelperOutTable_tsb {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {v : Val} {τ : Ty} {u_llbc : LLBC.Val} {hu : DataVal}
      {regVals : List (RegionVar × DataVal)},
      v.canMove = Bool.true →
      v.mutBorrowPayloadsPlain = Bool.true →
      EqUpToRegions v.ty τ →
      τ.flatMut = Bool.true →
      τ.noRawPtrRegions = Bool.true →
      SymTyMatchesOwn τ u_llbc hu →
      borrowMutLLBCMatch_tsb L v u_llbc →
      (regVals.map Prod.fst).Nodup →
      (∀ r ∈ τ.allRegions, (giveBackDataTy? [r] τ).isSome = Bool.true →
        ∃ dv, (r, dv) ∈ regVals) →
      ([∗list] p ∈ regVals, ProjResMut (GF := GF) γt [p.1] τ u_llbc p.2) ⊢
        ∃ outTable : List ((SlotKey × DataTy) × DataVal),
          ⌜collectHelperOutTable regVals v τ = some outTable ∧
           outTable.map Prod.fst = v.activeBorrowsMutData.map (fun (ℓ, dty) => (.loan ℓ, dty)) ∧
           (activeBorrowMutTys v).length = outTable.length⌝ ∗
          absMutBorrowOutputs γt L (activeBorrowMutTys v) (outTable.map Prod.snd) := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | borrowShr _ _ =>
    intro τ u_llbc hu regVals _ _ _ _ _ _ _ _ _
    iintro _
    iexists []
    isplit
    · ipureintro; refine ⟨?_, rfl, rfl⟩
      cases τ <;> simp [collectHelperOutTable]
    · simp only [activeBorrowMutTys, List.map_nil, absMutBorrowOutputs]; ipureintro; trivial
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ _ hm; simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ =>
    intro τ u_llbc hu regVals _ _ _ _ _ _ _ _ _
    iintro _
    iexists []
    isplit
    · ipureintro; refine ⟨?_, rfl, rfl⟩
      cases τ <;> simp [collectHelperOutTable]
    · simp only [activeBorrowMutTys, List.map_nil, absMutBorrowOutputs]; ipureintro; trivial
  | left w τ₁_w ih =>
    intro τ u_llbc hu regVals hm hmp heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @sum _ _ τ₀_t τ₁_t heq₀ _ =>
    cases hmatch with
    | @left _ _ u₀ τ₁_llbc _ hm₀ _ =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hflat
      simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
      let regVals₀ := regVals.filterMap fun (r, dv) => (splitRegGBsLeft [r] τ₀_t τ₁_t dv).map (r, ·)
      have hnd₀ : (regVals₀.map Prod.fst).Nodup :=
        nodup_fst_filterMap_tsb _ Prod.fst (fun (r, dv) a h => by
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨_, _, rfl⟩ := h; rfl) hnd
      iintro H
      icases projResMut_list_split_left_tsb regVals $$ H with ⟨%hp₀, H₀⟩
      have hsub₀ : ∀ r ∈ τ₀_t.allRegions, (giveBackDataTy? [r] τ₀_t).isSome = Bool.true →
          ∃ dv₀, (r, dv₀) ∈ regVals₀ := by
        intro r hr hg
        have hg_sum : (giveBackDataTy? [r] (.sum τ₀_t τ₁_t)).isSome = Bool.true := by
          cases h0 : giveBackDataTy? [r] τ₀_t <;> simp [h0] at hg
          simp [giveBackDataTy?, h0]
        obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) hg_sum
        exact hp₀ r dv hmem hg
      icases ih hm hmp heq₀ hflat.1 hnr.1 hm₀ hbm hnd₀ hsub₀ $$ H₀ with
        ⟨%out₀, ⟨%hcol₀, %hk₀, %hlen₀⟩, Hout₀⟩
      iexists out₀
      isplit
      · ipureintro; refine ⟨hcol₀, hk₀, hlen₀⟩
      · dsimp only [activeBorrowMutTys]; iexact Hout₀
    | right _ _ => simp [borrowMutLLBCMatch_tsb] at hbm
  | right w τ₀_w ih =>
    intro τ u_llbc hu regVals hm hmp heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @sum _ _ τ₀_t τ₁_t _ heq₁ =>
    cases hmatch with
    | @right _ _ u₁ τ₀_llbc _ hm₁ _ =>
      simp only [Ty.flatMut, Bool.and_eq_true] at hflat
      simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
      let regVals₁ := regVals.filterMap fun (r, dv) => (splitRegGBsRight [r] τ₀_t τ₁_t dv).map (r, ·)
      have hnd₁ : (regVals₁.map Prod.fst).Nodup :=
        nodup_fst_filterMap_tsb _ Prod.fst (fun (r, dv) a h => by
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨_, _, rfl⟩ := h; rfl) hnd
      iintro H
      icases projResMut_list_split_right_tsb regVals $$ H with ⟨%hp₁, H₁⟩
      have hsub₁ : ∀ r ∈ τ₁_t.allRegions, (giveBackDataTy? [r] τ₁_t).isSome = Bool.true →
          ∃ dv₁, (r, dv₁) ∈ regVals₁ := by
        intro r hr hg
        have hg_sum : (giveBackDataTy? [r] (.sum τ₀_t τ₁_t)).isSome = Bool.true := by
          cases h1 : giveBackDataTy? [r] τ₁_t <;> simp [h1] at hg
          cases h0 : giveBackDataTy? [r] τ₀_t <;> simp [giveBackDataTy?, h0, h1]
        obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) hg_sum
        exact hp₁ r dv hmem hg
      icases ih hm hmp heq₁ hflat.2 hnr.2 hm₁ hbm hnd₁ hsub₁ $$ H₁ with
        ⟨%out₁, ⟨%hcol₁, %hk₁, %hlen₁⟩, Hout₁⟩
      iexists out₁
      isplit
      · ipureintro; refine ⟨hcol₁, hk₁, hlen₁⟩
      · dsimp only [activeBorrowMutTys]; iexact Hout₁
    | left _ _ => simp [borrowMutLLBCMatch_tsb] at hbm
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ u_llbc hu regVals hm hmp heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @pair _ _ τ₀_t τ₁_t heq₀ heq₁ =>
    cases hmatch with | @pair _ _ u₀ u₁ _ _ hm₀ hm₁ =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    let regVals₀ := regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀_t τ₁_t dv).1.map (r, ·)
    let regVals₁ := regVals.filterMap fun (r, dv) => (splitRegGBsPair [r] τ₀_t τ₁_t dv).2.map (r, ·)
    have hnd₀ : (regVals₀.map Prod.fst).Nodup :=
      nodup_fst_filterMap_tsb _ Prod.fst (fun (r, dv) a h => by
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h; rfl) hnd
    have hnd₁ : (regVals₁.map Prod.fst).Nodup :=
      nodup_fst_filterMap_tsb _ Prod.fst (fun (r, dv) a h => by
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h; rfl) hnd
    iintro H
    icases projResMut_list_split_pair_tsb regVals $$ H with ⟨⟨%hp₀, %hp₁⟩, H₀, H₁⟩
    have hsub₀ : ∀ r ∈ τ₀_t.allRegions, (giveBackDataTy? [r] τ₀_t).isSome = Bool.true →
        ∃ dv₀, (r, dv₀) ∈ regVals₀ := by
      intro r hr hg
      have hg_pair : (giveBackDataTy? [r] (.pair τ₀_t τ₁_t)).isSome = Bool.true := by
        cases h0 : giveBackDataTy? [r] τ₀_t <;> simp [h0] at hg
        cases h1 : giveBackDataTy? [r] τ₁_t <;> simp [giveBackDataTy?, combinePairBackTy, h0, h1]
      obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) hg_pair
      exact hp₀ r dv hmem hg
    have hsub₁ : ∀ r ∈ τ₁_t.allRegions, (giveBackDataTy? [r] τ₁_t).isSome = Bool.true →
        ∃ dv₁, (r, dv₁) ∈ regVals₁ := by
      intro r hr hg
      have hg_pair : (giveBackDataTy? [r] (.pair τ₀_t τ₁_t)).isSome = Bool.true := by
        cases h1 : giveBackDataTy? [r] τ₁_t <;> simp [h1] at hg
        cases h0 : giveBackDataTy? [r] τ₀_t <;> simp [giveBackDataTy?, combinePairBackTy, h0, h1]
      obtain ⟨dv, hmem⟩ := hsub r (by simp [Ty.allRegions, hr]) hg_pair
      exact hp₁ r dv hmem hg
    icases ih₀ hm.1 hmp.1 heq₀ hflat.1 hnr.1 hm₀ hbm.1 hnd₀ hsub₀ $$ H₀ with
      ⟨%out₀, ⟨%hcol₀, %hk₀, %hlen₀⟩, Hout₀⟩
    icases ih₁ hm.2 hmp.2 heq₁ hflat.2 hnr.2 hm₁ hbm.2 hnd₁ hsub₁ $$ H₁ with
      ⟨%out₁, ⟨%hcol₁, %hk₁, %hlen₁⟩, Hout₁⟩
    iexists (out₀ ++ out₁)
    isplit
    · ipureintro
      refine ⟨by dsimp only [collectHelperOutTable]; rw [hcol₀, hcol₁],
        by simp [Val.activeBorrowsMutData, List.map_append, hk₀, hk₁],
        by simp [activeBorrowMutTys, List.length_append, hlen₀, hlen₁]⟩
    · rw [List.map_append]
      dsimp only [activeBorrowMutTys]
      iapply (absMutBorrowOutputs_append_tsb (by simpa using hlen₀))
      iframe Hout₀ Hout₁
  | borrowMut ℓ w =>
    intro τ u_llbc hu regVals _ _ heq hflat hnr hmatch hbm hnd hsub
    cases heq with | @refMut _ r _ τ_in heq_in =>
    cases hmatch with | @refMut _ _ ℓ_pl v_in _ _ _ _ _ _ _ =>
    have hL : L ℓ = ℓ_pl := hbm
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    simp only [Ty.noRawPtrRegions] at hnr
    have hnb_w : w.ty.hasBorrows = Bool.false :=
      (eqUpToRegions_hasBorrows_tsb heq_in).trans hflat
    have hnr_w : w.ty.noRawPtrRegions = Bool.true :=
      (eqUpToRegions_noRawPtrRegions_tsb heq_in).trans hnr
    have hw_eq : w.ty = τ_in :=
      eq_of_eqUpToRegions_of_hasBorrows_false_tsb hnb_w hnr_w heq_in
    obtain ⟨gb, hmem⟩ := hsub r (by simp [Ty.allRegions]) (by simp [giveBackDataTy?])
    have hproj_r : projSymBRegVal? regVals r = some gb :=
      projSymBRegVal?_eq_some_of_mem_tsb hnd hmem
    have hnd_pairs : regVals.Nodup := by
      clear hsub hmem hproj_r; induction regVals with
      | nil => exact .nil
      | cons p ps ihp =>
        rw [List.map_cons, List.nodup_cons] at hnd
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_map_of_mem hm), ihp hnd.2⟩
    iintro H
    icases bigSepL_extract_mem_tsb hnd_pairs hmem $$ H with ⟨Hhd, _⟩
    icases (ProjResMut.expandSymRefMut (r := r) (R := [r]) (by simp) hflat).mp $$ Hhd with
      ⟨%v_out_llbc, %⟨_, hplain⟩, Hpt⟩
    rw [← hw_eq] at hplain
    iexists [((.loan ℓ, eraseTyData w.ty), gb)]
    isplit
    · ipureintro
      refine ⟨by simp [collectHelperOutTable, hproj_r], rfl, rfl⟩
    · simp only [activeBorrowMutTys, List.map_cons, List.map_nil,
        absMutBorrowOutputs]
      isplitl [Hpt]
      · rw [hL]; iexists v_out_llbc; iframe Hpt; ipureintro; exact hplain
      · ipureintro; trivial

/-! ### Lookup, Counting, and `State.update` Helpers -/

private theorem state_update_nonAbs_spec_tsb {Ω Ω_mid : State} {h : Hole} {v w : Val}
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω_mid) :
    ∃ id_r v_r v_r', h.root = .id id_r ∧ Ω id_r = some v_r ∧
      v_r.lookup (holeToValHole h) = some v ∧ v_r.update (holeToValHole h) w = some v_r' ∧
      Ω_mid = Ω.set id_r v_r' := by
  have hroot_id : ∀ h' : Hole, h'.insideAbs = Bool.false → ∃ id_r, h'.root = .id id_r := by
    intro h' hn
    induction h' with
    | id id_r => exact ⟨id_r, rfl⟩
    | abs _ _ => simp [Hole.insideAbs] at hn
    | step h'' _ ih => exact ih hn
  obtain ⟨id_r, hr_eq⟩ := hroot_id h hnotInAbs
  rcases State.update_eq_root_cases hupd with ⟨id, hid, hv_eq, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · subst hid; cases hr_eq
    refine ⟨id_r, v, w, rfl, hlook, by simp [holeToValHole, Val.lookup], by simp [holeToValHole, Val.update], rfl⟩
  · simp only [Hole.ofRoot, hr_eq, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
    have hvl : v_r.lookup (holeToValHole h) = some v := by
      have hl := hlook
      rw [← ofRoot_append_holeToValHole h,
        State.lookup_append (by simpa [Hole.ofRoot, hr_eq, State.lookup] using hlook_r)] at hl
      exact hl
    exact ⟨id_r, v_r, v_r', hr_eq, hlook_r, hvl, hv_upd, hrupd.symm⟩

private theorem val_containsBorrowShrRes_of_lookup_tsb :
    ∀ {v_r v : Val} {vh : ValHole} {ℓ : Loan},
      v_r.lookup vh = some v → v.containsBorrowShrRes ℓ = Bool.true →
      v_r.containsBorrowShrRes ℓ = Bool.true := by
  intro v_r
  induction v_r with
  | pair a b iha ihb =>
    intro v vh ℓ hl hc
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · simp [Val.containsBorrowShrRes, iha hl hc]
      · simp [Val.containsBorrowShrRes, ihb hl hc]
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    intro v vh ℓ hl hc
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact ih hl hc
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v vh ℓ hl hc
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact hc
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem countBorrowMut_le_of_lookup_tsb :
    ∀ {v_r v : Val} {vh : ValHole} {ℓ : Loan},
      v_r.lookup vh = some v → v.countBorrowMut ℓ ≤ v_r.countBorrowMut ℓ := by
  intro v_r
  induction v_r with
  | pair a b iha ihb =>
    intro v vh ℓ hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      · exact Nat.le_trans (iha hl) (by simp only [Val.countBorrowMut]; omega)
      · exact Nat.le_trans (ihb hl) (by simp only [Val.countBorrowMut]; omega)
  | left a _ ih | right a _ ih | loanShr _ a ih =>
    intro v vh ℓ hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact ih hl
  | borrowMut ℓ' a ih =>
    intro v vh ℓ hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      exact Nat.le_trans (ih hl) (by simp only [Val.countBorrowMut]; omega)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v vh ℓ hl
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl; exact Nat.le_refl _
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem countBorrowMut_pos_of_mem_activeBorrowsMutData_tsb :
    ∀ {v : Val} {ℓ : Loan},
      ℓ ∈ v.activeBorrowsMutData.map Prod.fst → 0 < v.countBorrowMut ℓ := by
  intro v
  induction v with
  | pair a b iha ihb =>
    intro ℓ hm
    simp only [Val.activeBorrowsMutData, List.map_append, List.mem_append, Val.countBorrowMut] at hm ⊢
    rcases hm with h | h
    · have := iha h; omega
    · have := ihb h; omega
  | left a _ ih | right a _ ih | loanShr _ a ih =>
    intro ℓ hm; exact ih hm
  | borrowMut ℓ' _ =>
    intro ℓ hm
    simp only [Val.activeBorrowsMutData, List.map_cons, List.map_nil, List.mem_singleton] at hm
    subst hm; simp only [Val.countBorrowMut, beq_self_eq_true, ↓reduceIte]; omega
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro ℓ hm; simp [Val.activeBorrowsMutData] at hm

private theorem activeBorrowsMutData_nodup_of_countBorrowMut_le_one_tsb :
    ∀ {v : Val}, (∀ ℓ, v.countBorrowMut ℓ ≤ 1) → (v.activeBorrowsMutData.map Prod.fst).Nodup := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro _; exact List.nodup_nil
  | left a _ ih | right a _ ih | loanShr _ a ih =>
    intro hc; exact ih hc
  | borrowMut ℓ _ =>
    intro _; simp [Val.activeBorrowsMutData]
  | pair a b iha ihb =>
    intro hc
    simp only [Val.activeBorrowsMutData, List.map_append, List.nodup_append]
    refine ⟨iha (fun ℓ => by have := hc ℓ; simp only [Val.countBorrowMut] at this; omega),
      ihb (fun ℓ => by have := hc ℓ; simp only [Val.countBorrowMut] at this; omega),
      fun ℓ₁ ha ℓ₂ hb heq => ?_⟩
    subst heq
    have ha' := countBorrowMut_pos_of_mem_activeBorrowsMutData_tsb ha
    have hb' := countBorrowMut_pos_of_mem_activeBorrowsMutData_tsb hb
    have hle := hc ℓ₁; simp only [Val.countBorrowMut] at hle; omega

private theorem valAllSymBs_eq_nil_of_hasNoSymB_tsb :
    ∀ {v : Val}, v.hasNoSymB = Bool.true → valAllSymBs v = [] := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ => intro _; rfl
  | symB _ _ => intro h; simp [Val.hasNoSymB] at h
  | left a _ ih | right a _ ih | borrowMut _ a ih | loanShr _ a ih =>
    intro h; exact ih h
  | pair a b iha ihb =>
    intro h
    simp only [Val.hasNoSymB, Bool.and_eq_true] at h
    simp [valAllSymBs, iha h.1, ihb h.2]

private theorem valAllSymBs_update_symB_tsb :
    ∀ {v_r v v_r' : Val} {vh : ValHole} {σ : SymId} {τ : Ty},
      v_r.lookup vh = some v → v.hasNoSymB = Bool.true →
      v_r.update vh (.symB σ τ) = some v_r' →
      (valAllSymBs v_r').Perm (σ :: valAllSymBs v_r) := by
  intro v_r
  induction v_r with
  | pair a b iha ihb =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB_tsb hn]; rfl
    · rw [Val.lookup_prepend] at hl
      rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;>
        try (cases hl; done)
      · obtain ⟨a', ha', rfl⟩ := hu
        exact (iha hl hn ha').append_right (valAllSymBs b)
      · obtain ⟨b', hb', rfl⟩ := hu
        exact ((ihb hl hn hb').append_left (valAllSymBs a)).trans List.perm_middle
  | left a τ₁ ih =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB_tsb hn]; rfl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      simpa [valAllSymBs] using ih hl hn ha'
  | right a τ₀ ih =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB_tsb hn]; rfl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      simpa [valAllSymBs] using ih hl hn ha'
  | borrowMut ℓ₀ a ih =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB_tsb hn]; rfl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      simpa [valAllSymBs] using ih hl hn ha'
  | loanShr ℓ₀ a ih =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB_tsb hn]; rfl
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      simpa [valAllSymBs] using ih hl hn ha'
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v v_r' vh σ τ hl hn hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      rw [valAllSymBs_eq_nil_of_hasNoSymB_tsb hn]; rfl
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem hasNoLoans_of_canMove_tsb : ∀ {v : Val}, v.canMove = Bool.true →
    (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧ (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧
    (∀ ℓ, v.findSharedLoan? ℓ = none) := by
  intro v
  induction v with
  | lit _ | rawPtr _ _ _ | borrowShr _ _ | sym _ _ | symB _ _ =>
    intro _; exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro h; simp [Val.canMove, Val.canTakeMutBor] at h
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    intro h; exact ih h
  | pair a b iha ihb =>
    intro h
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at h
    obtain ⟨a1, a2, a3⟩ := iha h.1
    obtain ⟨b1, b2, b3⟩ := ihb h.2
    exact ⟨fun ℓ => by simp [Val.containsLoanShr, a1 ℓ, b1 ℓ],
      fun ℓ => by simp [Val.containsLoanMut, a2 ℓ, b2 ℓ],
      fun ℓ => by simp [Val.findSharedLoan?, a3 ℓ, b3 ℓ]⟩

private theorem toAbs_containsLoan_of_canMove_tsb {v : Val} {As : List RegionAbs}
    (hto : ToAbs v As) (hm : v.canMove = Bool.true) (hmp : v.mutBorrowPayloadsPlain = Bool.true) :
    ∀ ℓ, v.containsLoan ℓ = Bool.true →
      (As.flatMap RegionAbs.vals).any (Val.containsLoan ℓ) = Bool.true := by
  have hno_cl : ∀ w : Val, w.hasNoLoansOrBorrows = Bool.true → ∀ ℓ, w.containsLoan ℓ = Bool.false := by
    intro w hw ℓ
    induction w with
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ => rfl
    | left a _ ih | right a _ ih => exact ih hw
    | pair a b iha ihb =>
      simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at hw
      simp [Val.containsLoan, iha hw.1, ihb hw.2]
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
      simp [Val.hasNoLoansOrBorrows] at hw
  have hp_noloan : ∀ w : Val, w.isPlainVal = Bool.true → w.hasNoLoansOrBorrows = Bool.true := by
    intro w hw
    exact Val.hasNoLoansOrBorrows_of_isPlainOrIgnored (by cases w <;> simp_all [Val.isPlainVal, Val.isPlainOrIgnored])
  induction hto with
  | empty hno => intro ℓ hc; rw [hno_cl _ hno ℓ] at hc; cases hc
  | plain _ _ hp =>
    intro ℓ hc
    rw [hno_cl _ (hp_noloan _ hp) ℓ] at hc; cases hc
  | sumLeft _ ih | sumRight _ ih => exact ih hm hmp
  | pair _ _ _ ihl ihr =>
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.mutBorrowPayloadsPlain, Bool.and_eq_true] at hmp
    intro ℓ hc
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    simp only [List.flatMap_append, List.any_append, Bool.or_eq_true]
    rcases hc with hl | hr
    · exact Or.inl (ihl hm.1 hmp.1 ℓ hl)
    · exact Or.inr (ihr hm.2 hmp.2 ℓ hr)
  | sharedBorrow _ _ ℓ' τ =>
    intro ℓ hc; simp [Val.containsLoan] at hc ⊢; exact hc
  | sharedLoan _ _ _ _ | mutLoan _ _ _ _ => simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ _ _ _ _ => intro ℓ hc; simp [Val.containsLoan] at hc
  | @mutBorrow ℓ' w _ _ _ _ _ _ _ _ _ =>
    intro ℓ hc
    simp only [Val.containsLoan, Bool.or_eq_true] at hc
    rcases hc with he | hw
    · simp [List.flatMap, Val.containsLoan, he]
    · have hno_w := hp_noloan _ hmp
      rw [hno_cl _ hno_w ℓ] at hw; cases hw

private theorem valHole_insideSharedValue_prepend_tsb (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideSharedValue = (δ.isShared || vh.insideSharedValue) := by
  induction vh with
  | here => simp [Hole.ValHole.prepend, ValHole.insideSharedValue]
  | step vh' δ' ih =>
    simp [Hole.ValHole.prepend, ValHole.insideSharedValue, ih, Bool.or_left_comm]

private theorem val_update_symB_props_tsb :
    ∀ {v_r v v_r' : Val} {vh : ValHole} {σ : SymId} {τ : Ty},
      vh.insideSharedValue = Bool.false →
      v_r.lookup vh = some v → v.canMove = Bool.true →
      v_r.update vh (.symB σ τ) = some v_r' →
      (∀ ℓ, v_r'.containsLoanShr ℓ = v_r.containsLoanShr ℓ) ∧
      (∀ ℓ, v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ) ∧
      (∀ ℓ, v_r'.findSharedLoan? ℓ = v_r.findSharedLoan? ℓ) ∧
      (∀ ℓ, v_r.containsBorrowShrRes ℓ = Bool.true →
        v_r'.containsBorrowShrRes ℓ = Bool.true ∨ v.containsBorrowShrRes ℓ = Bool.true) ∧
      (∀ ℓ, v_r.containsLoan ℓ = Bool.true →
        v_r'.containsLoan ℓ = Bool.true ∨ v.containsLoan ℓ = Bool.true) := by
  intro v_r
  induction v_r with
  | pair a b iha ihb =>
    intro v v_r' vh σ τ hns hl hm hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl
      simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      obtain ⟨h1, h2, h3⟩ := hasNoLoans_of_canMove_tsb hm
      exact ⟨fun ℓ => by rw [h1 ℓ]; rfl,
        fun ℓ => by rw [h2 ℓ]; rfl,
        fun ℓ => by rw [h3 ℓ]; rfl,
        fun ℓ hb => Or.inr hb, fun ℓ hc => Or.inr hc⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      have hns' : vh'.insideSharedValue = Bool.false := by
        rw [valHole_insideSharedValue_prepend_tsb, Bool.or_eq_false_iff] at hns
        exact hns.2
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;>
        try (cases hl; done)
      · obtain ⟨a', ha', rfl⟩ := hu
        obtain ⟨p1, p2, p3, p4, p5⟩ := iha hns' hl hm ha'
        refine ⟨fun ℓ => by simp [Val.containsLoanShr, p1 ℓ],
          fun ℓ => by simp [Val.containsLoanMut, p2 ℓ],
          fun ℓ => by simp [Val.findSharedLoan?, p3 ℓ],
          fun ℓ hb => ?_, fun ℓ hc => ?_⟩
        · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb ⊢
          rcases hb with ha | hb'
          · exact (p4 ℓ ha).imp_left Or.inl
          · exact Or.inl (Or.inr hb')
        · simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
          rcases hc with ha | hb'
          · exact (p5 ℓ ha).imp_left Or.inl
          · exact Or.inl (Or.inr hb')
      · obtain ⟨b', hb', rfl⟩ := hu
        obtain ⟨p1, p2, p3, p4, p5⟩ := ihb hns' hl hm hb'
        refine ⟨fun ℓ => by simp [Val.containsLoanShr, p1 ℓ],
          fun ℓ => by simp [Val.containsLoanMut, p2 ℓ],
          fun ℓ => by simp [Val.findSharedLoan?, p3 ℓ],
          fun ℓ hb => ?_, fun ℓ hc => ?_⟩
        · simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at hb ⊢
          rcases hb with ha' | hb'
          · exact Or.inl (Or.inl ha')
          · exact (p4 ℓ hb').imp_left Or.inr
        · simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
          rcases hc with ha' | hb'
          · exact Or.inl (Or.inl ha')
          · exact (p5 ℓ hb').imp_left Or.inr
  | left a τ₁ ih =>
    intro v v_r' vh σ τ hns hl hm hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      obtain ⟨h1, h2, h3⟩ := hasNoLoans_of_canMove_tsb hm
      exact ⟨fun ℓ => by rw [h1 ℓ]; rfl, fun ℓ => by rw [h2 ℓ]; rfl, fun ℓ => by rw [h3 ℓ]; rfl,
        fun _ hb => Or.inr hb, fun _ hc => Or.inr hc⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      have hns' : vh'.insideSharedValue = Bool.false := by
        rw [valHole_insideSharedValue_prepend_tsb, Bool.or_eq_false_iff] at hns; exact hns.2
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      obtain ⟨p1, p2, p3, p4, p5⟩ := ih hns' hl hm ha'
      exact ⟨p1, p2, p3, p4, p5⟩
  | right a τ₀ ih =>
    intro v v_r' vh σ τ hns hl hm hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      obtain ⟨h1, h2, h3⟩ := hasNoLoans_of_canMove_tsb hm
      exact ⟨fun ℓ => by rw [h1 ℓ]; rfl, fun ℓ => by rw [h2 ℓ]; rfl, fun ℓ => by rw [h3 ℓ]; rfl,
        fun _ hb => Or.inr hb, fun _ hc => Or.inr hc⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      have hns' : vh'.insideSharedValue = Bool.false := by
        rw [valHole_insideSharedValue_prepend_tsb, Bool.or_eq_false_iff] at hns; exact hns.2
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      obtain ⟨p1, p2, p3, p4, p5⟩ := ih hns' hl hm ha'
      exact ⟨p1, p2, p3, p4, p5⟩
  | borrowMut ℓ₀ a ih =>
    intro v v_r' vh σ τ hns hl hm hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      obtain ⟨h1, h2, h3⟩ := hasNoLoans_of_canMove_tsb hm
      exact ⟨fun ℓ => by rw [h1 ℓ]; rfl, fun ℓ => by rw [h2 ℓ]; rfl, fun ℓ => by rw [h3 ℓ]; rfl,
        fun _ hb => Or.inr hb, fun _ hc => Or.inr hc⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      have hns' : vh'.insideSharedValue = Bool.false := by
        rw [valHole_insideSharedValue_prepend_tsb, Bool.or_eq_false_iff] at hns; exact hns.2
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hl hu <;> try (cases hl; done)
      obtain ⟨a', ha', rfl⟩ := hu
      obtain ⟨p1, p2, p3, p4, p5⟩ := ih hns' hl hm ha'
      exact ⟨p1, p2, p3, p4, fun ℓ hc => by
        simp only [Val.containsLoan, Bool.or_eq_true] at hc ⊢
        rcases hc with he | ha
        · exact Or.inl (Or.inl he)
        · exact (p5 ℓ ha).imp_left Or.inr⟩
  | loanShr ℓ₀ a =>
    intro v v_r' vh σ τ hns hl hm _
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl
      simp [Val.canMove, Val.canTakeMutBor] at hm
    · rw [Val.lookup_prepend] at hl
      cases δ₀ <;> simp only [Val.lookup] at hl <;> try contradiction
      rw [valHole_insideSharedValue_prepend_tsb] at hns
      simp [ValStep.isShared] at hns
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    intro v v_r' vh σ τ _ hl hm hu
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; simp only [Val.update, Option.some.injEq] at hu
      subst hl hu
      obtain ⟨h1, h2, h3⟩ := hasNoLoans_of_canMove_tsb hm
      exact ⟨fun ℓ => by rw [h1 ℓ]; rfl, fun ℓ => by rw [h2 ℓ]; rfl, fun ℓ => by rw [h3 ℓ]; rfl,
        fun _ hb => Or.inr hb, fun _ hc => Or.inr hc⟩
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> cases hl

private theorem holeHasLLBCAddr_spec_proj_tsb {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {h : Hole} {id : Ident} {v_r u : Val}
    (ha : h.hasLLBCAddr = Bool.true) (hroot : h.root = .id id)
    (hvl : v_r.lookup (holeToValHole h) = some u)
    (hvar : match id with | .var _ => (idRtLoc? uMap bMap id).isSome = Bool.true | .unnamed _ => True)
    (hno : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v_r = Bool.true) :
    ∃ loc, idRtLoc? uMap bMap id = some loc := by
  have hna := Hole.insideAbs_false_of_hasLLBCAddr ha
  suffices hh : ∀ h' : Hole, h'.hasLLBCAddr = Bool.true → h'.insideAbs = Bool.false →
      h'.root = .id id → ∀ w, v_r.lookup (holeToValHole h') = some w →
      ∃ loc, idRtLoc? uMap bMap id = some loc from
    hh h ha hna hroot u hvl
  intro h' ha' hna' hr' w hlw
  induction h' generalizing w with
  | id id' =>
    dsimp only [Hole.root] at hr'; cases hr'
    cases id with
    | var x =>
      cases hl : idRtLoc? uMap bMap (.var x) with
      | none => simp [hl] at hvar
      | some loc => exact ⟨loc, rfl⟩
    | unnamed _ => simp [Hole.hasLLBCAddr] at ha'
  | abs _ _ => cases ha'
  | step h'' δ ih =>
    cases hm : v_r.lookup (holeToValHole h'') with
    | none => cases δ <;> simp [holeToValHole, Val.lookup, hm] at hlw
    | some p =>
      cases δ with
      | borrowMut =>
        cases hl : idRtLoc? uMap bMap id with
        | some loc => exact ⟨loc, rfl⟩
        | none =>
          have hno_p := valHasNoBorrowMutAndLoans_of_lookup (hno hl) hm
          simp only [holeToValHole, Val.lookup, hm] at hlw
          cases p <;> simp [valHasNoBorrowMutAndLoans] at hlw hno_p
      | _ => exact ih ha' hna' hr' p hm

private theorem holeToITreeState_ne_none_of_canMove_tsb {E : LeanDev.ITree.Effect}
    {Ω : State} {h : Hole} {v : Val}
    (hna : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v)
    (hmove : v.canMove = Bool.true) (hnoSymB : v.hasNoSymB = Bool.true) :
    ∃ f_h, holeToITreeState (E := E) Ω h = some f_h := by
  have hstrip : v.stripLoans = v := by
    have hno := (canMove_hasNoSymB_props_tsb hmove hnoSymB).1
    cases v <;> simp [Val.hasOuterLoan] at hno <;> rfl
  obtain ⟨f, hf⟩ := evalHoleITree_ne_none hna
  dsimp only [holeToITreeState]
  rw [hlook, Option.map_some, hstrip]
  cases v with
  | bot _ | loanMut _ _ => simp [Val.canMove, Val.canTakeMutBor] at hmove
  | sym _ _ | symB _ _ => exact ⟨_, rfl⟩
  | borrowMut _ w =>
    cases w <;> exact ⟨_, by first | rfl | exact hf⟩
  | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _
  | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact ⟨f, hf⟩

private theorem ownValLoanFrac_bor_isSome_eq_containsBorrowShrRes_tsb {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ : DataEnv} {S_sym : SymCtx} :
    ∀ {v : Val} {fb fl : FracMap} {v_llbc : LLBC.Val} {hv : DataVal},
      v.canMove = Bool.true → v.hasNoSymB = Bool.true →
      OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
        ⌜∀ ℓ, (fb ℓ).isSome = v.containsBorrowShrRes ℓ⌝ := by
  intro v
  induction v with
  | lit _ =>
    intro fb fl v_llbc hv _ _
    dsimp only [OwnValLoanFrac]
    iintro %⟨_, _, rfl, _⟩; ipureintro; intro ℓ; rfl
  | rawPtr _ _ _ =>
    intro fb fl v_llbc hv _ _
    dsimp only [OwnValLoanFrac]
    iintro %⟨_, _, rfl, _⟩; ipureintro; intro ℓ; rfl
  | sym _ _ =>
    intro fb fl v_llbc hv _ _
    dsimp only [OwnValLoanFrac]
    iintro %⟨_, _, _, rfl, _⟩; ipureintro; intro ℓ; rfl
  | borrowShr ℓ' _ =>
    intro fb fl v_llbc hv _ _
    dsimp only [OwnValLoanFrac]
    iintro ⟨%q, %a, %u, %hs, %hp, _, _⟩
    rcases hp with ⟨_, _, _, rfl, _⟩
    ipureintro; intro ℓ
    by_cases he : ℓ = ℓ'
    · subst he; simp [FracMap.single, Val.containsBorrowShrRes]
    · simp [FracMap.single, beq_false_of_ne he, Val.containsBorrowShrRes]
  | borrowMut _ w ih =>
    intro fb fl v_llbc hv hm hn
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v_in, _, Hw⟩
    ihave %ih' := ih hm hn $$ Hw
    ipureintro; exact ih'
  | left w _ ih =>
    intro fb fl v_llbc hv hm hn
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v₀, %τ₁, %hv₀, _, Hw⟩
    ihave %ih' := ih hm hn $$ Hw
    ipureintro; exact ih'
  | right w _ ih =>
    intro fb fl v_llbc hv hm hn
    dsimp only [OwnValLoanFrac]
    iintro ⟨%v₁, %τ₀, %hv₁, _, Hw⟩
    ihave %ih' := ih hm hn $$ Hw
    ipureintro; exact ih'
  | pair v₀ v₁ ih₀ ih₁ =>
    intro fb fl v_llbc hv hm hn
    simp only [Val.canMove, Val.canTakeMutBor, Bool.and_eq_true] at hm
    simp only [Val.hasNoSymB, Bool.and_eq_true] at hn
    dsimp only [OwnValLoanFrac]
    iintro ⟨%u₀, %u₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    rcases hp with ⟨_, _, rfl, _⟩
    ihave %ih0 := ih₀ hm.1 hn.1 $$ H₀
    ihave %ih1 := ih₁ hm.2 hn.2 $$ H₁
    ipureintro; intro ℓ
    simp only [FracMap.add, Val.containsBorrowShrRes, ← ih0 ℓ, ← ih1 ℓ]
    cases fb₀ ℓ <;> cases fb₁ ℓ <;> rfl
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    intro _ _ _ _ hm _; simp [Val.canMove, Val.canTakeMutBor] at hm
  | symB _ _ =>
    intro _ _ _ _ _ hn; simp [Val.hasNoSymB] at hn

private theorem valMatchesLLBCShr_congr_sym_tsb {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ₀ ρ₁ : DataEnv} {S_sym₀ S_sym₁ : SymCtx} :
    ∀ {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      (∀ σ, v.containsSym σ = Bool.true → ρ₁.lookup? (.sym σ) = ρ₀.lookup? (.sym σ) ∧ S_sym₁ σ = S_sym₀ σ) →
      ValMatchesLLBCShr L S ρ₀ v u_pl hv S_sym₀ → ValMatchesLLBCShr L S ρ₁ v u_pl hv S_sym₁
  | .lit _, _, _, _, h => h
  | .rawPtr _ _ _, _, _, _, h => h
  | .bot _, _, _, _, h => h
  | .loanMut _ _, _, _, _, h => h
  | .borrowShr _ _, _, _, _, h => h
  | .borrowRes _ _, _, _, _, h => h
  | .ignored _, _, _, _, h => h
  | .sym σ τ, u_pl, hv, hcongr, h => by
    obtain ⟨hρ, hsp, hsz⟩ := h
    exact ⟨(hcongr σ (by simp [Val.containsSym])).1.trans hρ, hsp, hsz⟩
  | .symB σ τ, u_pl, hv, hcongr, ⟨shr, hρ, hS, hm, ht, hsz⟩ => by
    have hc := hcongr σ (by simp [Val.containsSym])
    exact ⟨shr, hc.1.trans hρ, hc.2.trans hS, hm, ht, hsz⟩
  | .left w _, u_pl, hv, hcongr, h => by
    obtain ⟨v₀, τ₁, hv₀, rfl, hsz, rfl, hw⟩ := h
    exact ⟨v₀, τ₁, hv₀, rfl, hsz, rfl, valMatchesLLBCShr_congr_sym_tsb hcongr hw⟩
  | .right w _, u_pl, hv, hcongr, h => by
    obtain ⟨v₀, τ₀, hv₀, rfl, hsz, rfl, hw⟩ := h
    exact ⟨v₀, τ₀, hv₀, rfl, hsz, rfl, valMatchesLLBCShr_congr_sym_tsb hcongr hw⟩
  | .borrowMut ℓ w, u_pl, hv, hcongr, h => by
    obtain ⟨v_in, rfl, hw⟩ := h
    exact ⟨v_in, rfl, valMatchesLLBCShr_congr_sym_tsb hcongr hw⟩
  | .loanShr ℓ w, u_pl, hv, hcongr, ⟨hS, hw⟩ =>
    ⟨hS, valMatchesLLBCShr_congr_sym_tsb hcongr hw⟩
  | .pair v₀ v₁, u_pl, hv, hcongr, h => by
    obtain ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, h0, h1⟩ := h
    exact ⟨u₀, u₁, hv₀, hv₁, rfl, rfl,
      valMatchesLLBCShr_congr_sym_tsb (fun s hs => hcongr s (by simp [Val.containsSym, hs])) h0,
      valMatchesLLBCShr_congr_sym_tsb (fun s hs => hcongr s (by simp [Val.containsSym, hs])) h1⟩

private theorem lookupSlotDataVal_cons_ne_tsb {k₁ k₂ : SlotKey × DataTy} {dv : DataVal}
    {rest : List ((SlotKey × DataTy) × DataVal)} (hne : k₁ ≠ k₂) :
    lookupSlotDataVal ((k₁, dv) :: rest) k₂ = lookupSlotDataVal rest k₂ := by
  dsimp only [lookupSlotDataVal, List.findSome?]
  simp [beq_false_of_ne hne]

private theorem map_lookupSlotDataVal_of_nodup_tsb :
    ∀ {t : List ((SlotKey × DataTy) × DataVal)},
      (t.map Prod.fst).Nodup → (t.map Prod.fst).map (lookupSlotDataVal t) = t.map Prod.snd
  | [], _ => rfl
  | (k, dv) :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hhd : lookupSlotDataVal ((k, dv) :: rest) k = dv := by
      simp [lookupSlotDataVal]
    have htl : (rest.map Prod.fst).map (lookupSlotDataVal ((k, dv) :: rest)) =
        (rest.map Prod.fst).map (lookupSlotDataVal rest) :=
      List.map_congr_left fun k' hk' =>
        lookupSlotDataVal_cons_ne_tsb (fun heq => hnd.1 (heq ▸ hk'))
    simp only [List.map_cons, hhd, htl, map_lookupSlotDataVal_of_nodup_tsb hnd.2]

private theorem absProjShrInputs_projLoans_regions_tsb {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ : Ty} {u_llbc : LLBC.Val} {shr : ShrList}
    (hS : S_sym σ = some (.owned u_llbc shr)) :
    ∀ rs : List RegionVar,
      absProjShrInputs (GF := GF) γt S_sym (rs.map fun r => .projLoans σ τ [r]) ⊢
        [∗list] r ∈ rs, ProjResShr γt [r] shr τ u_llbc
  | [] => .rfl
  | r :: rest => by
    simp only [List.map_cons, absProjShrInputs, projShrAtom, hS, SymReal.shrOrig, SymReal.lv]
    iintro ⟨Hhd, Htl⟩
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hhd]; · iexact Hhd
    · iapply (absProjShrInputs_projLoans_regions_tsb hS rest); iexact Htl

private theorem absProjMutInputs_projLoans_regions_tsb {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ : Ty} {u_llbc : LLBC.Val} {shr : ShrList}
    (hS : S_sym σ = some (.owned u_llbc shr)) :
    ∀ {rs : List RegionVar} {inVals : List DataVal},
      rs.Nodup →
      let inTable := ((rs.map fun r => .projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip inVals
      let regVals := rs.filterMap fun r =>
        match giveBackDataTy? [r] τ with
        | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
        | none => none
      absProjMutInputs (GF := GF) γt S_sym (rs.map fun r => .projLoans σ τ [r]) inVals ⊢
        ⌜(regVals.map Prod.fst).Nodup ∧
         (∀ r ∈ rs, (giveBackDataTy? [r] τ).isSome = Bool.true → ∃ dv, (r, dv) ∈ regVals)⌝ ∗
        ([∗list] p ∈ regVals, ProjResMut γt [p.1] τ u_llbc p.2)
  | [], [], _ => by
    simp only [List.map_nil, List.filterMap_nil]
    iintro _
    isplit; · ipureintro; exact ⟨List.nodup_nil, fun _ h => (nomatch h)⟩
    · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
  | [], _ :: _, _ => by
    simp only [List.map_nil, absProjMutInputs]; iintro %hf; cases hf
  | r :: rest, inVals, hnd => by
    rw [List.nodup_cons] at hnd
    have filterMap_congr : ∀ {α β : Type} {xs : List α} {f g : α → Option β},
        (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g := by
      intro α β xs f g hfg
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filterMap_cons, hfg x List.mem_cons_self,
          ih (fun y hy => hfg y (List.mem_cons_of_mem _ hy))]
    cases hg : giveBackDataTy? [r] τ with
    | none =>
      have happ_none : ∀ (xs : List AbsProj) (vs : List DataVal),
          absProjMutInputs (GF := GF) γt S_sym (.projLoans σ τ [r] :: xs) vs =
            absProjMutInputs (GF := GF) γt S_sym xs vs := by
        intro xs vs; cases vs <;> simp [absProjMutInputs, hg]
      dsimp only
      rw [List.map_cons, happ_none]
      simp only [List.filterMap_cons, AbsProj.projLoansSlotData?, hg, Option.map_none]
      have ih := absProjMutInputs_projLoans_regions_tsb (γt := γt) (τ := τ) hS (rs := rest) (inVals := inVals) hnd.2
      iintro H
      icases ih $$ H with ⟨⟨%hnd_r, %hsub_r⟩, Hreg⟩
      isplit
      · ipureintro
        refine ⟨hnd_r, fun r' hm hg' => ?_⟩
        rcases List.mem_cons.mp hm with rfl | htl
        · simp [hg] at hg'
        · exact hsub_r r' htl hg'
      · iexact Hreg
    | some dty =>
      cases inVals with
      | nil =>
        dsimp only
        rw [List.map_cons]
        simp only [absProjMutInputs, hg]
        iintro %hf; cases hf
      | cons hv tl =>
        have happ_some : ∀ (xs : List AbsProj) (vs : List DataVal),
            absProjMutInputs (GF := GF) γt S_sym (.projLoans σ τ [r] :: xs) (hv :: vs) =
              iprop(projMutAtom γt S_sym σ τ [r] hv ∗ absProjMutInputs γt S_sym xs vs) := by
          intro xs vs; simp [absProjMutInputs, hg]
        dsimp only
        rw [List.map_cons, happ_some]
        simp only [AbsProj.projLoansSlotData?, hg, List.filterMap_cons,
          Option.map_some, List.zip_cons_cons]
        have ih := absProjMutInputs_projLoans_regions_tsb (γt := γt) (τ := τ) hS (rs := rest) (inVals := tl) hnd.2
        have hhd_val : lookupSlotDataVal (((SlotKey.symProj σ [r], dty), hv) ::
            ((rest.map fun r => AbsProj.projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip tl)
            (SlotKey.symProj σ [r], dty) = hv := by
          simp [lookupSlotDataVal]
        have hreg_congr :
            (rest.filterMap fun r' => match giveBackDataTy? [r'] τ with
              | some dty' => some (r', lookupSlotDataVal
                  (((SlotKey.symProj σ [r], dty), hv) ::
                    ((rest.map fun r => AbsProj.projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip tl)
                  (SlotKey.symProj σ [r'], dty'))
              | none => none) =
            (rest.filterMap fun r' => match giveBackDataTy? [r'] τ with
              | some dty' => some (r', lookupSlotDataVal
                  (((rest.map fun r => AbsProj.projLoans σ τ [r]).filterMap AbsProj.projLoansSlotData?).zip tl)
                  (SlotKey.symProj σ [r'], dty'))
              | none => none) := by
          refine filterMap_congr fun r' hr' => ?_
          cases giveBackDataTy? [r'] τ with
          | none => rfl
          | some dty' =>
            have hne : (SlotKey.symProj σ [r], dty) ≠ (SlotKey.symProj σ [r'], dty') := fun heq => by
              cases heq; exact hnd.1 hr'
            dsimp only
            rw [lookupSlotDataVal_cons_ne_tsb hne]
        have hproj_hd : projMutAtom (GF := GF) γt S_sym σ τ [r] hv = ProjResMut γt [r] τ u_llbc hv := by
          simp [projMutAtom, hS]
        rw [hproj_hd]
        iintro ⟨Hhd, Htl⟩
        icases ih $$ Htl with ⟨⟨%hnd_r, %hsub_r⟩, Hreg⟩
        rw [hhd_val, hreg_congr]
        isplit
        · ipureintro
          refine ⟨?_, ?_⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => hnd.1 ?_, hnd_r⟩
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
            obtain ⟨r', hr', hfr'⟩ := List.mem_filterMap.mp hp
            cases hgt : giveBackDataTy? [r'] τ <;> rw [hgt] at hfr' <;> cases hfr'
            exact hr'
          · intro r' hm hg'
            rcases List.mem_cons.mp hm with rfl | htl
            · exact ⟨hv, List.mem_cons_self⟩
            · exact (hsub_r r' htl hg').imp fun _ h => List.mem_cons_of_mem _ h
        · iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hhd]; · iexact Hhd
          · iexact Hreg

private theorem absProjMutOutputs_emp_of_noProjBorrows_proj_tsb {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {ps : List AbsProj},
      (∀ σ τ R, AbsProj.projBorrows σ τ R ∈ ps → False) →
      absProjMutOutputs (GF := GF) γt S_sym ps [] = iprop(emp)
  | [], _ => rfl
  | .projLoans _ _ _ :: ps, h =>
    absProjMutOutputs_emp_of_noProjBorrows_proj_tsb (ps := ps) fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)
  | .pendingProjLoans _ _ _ :: ps, h =>
    absProjMutOutputs_emp_of_noProjBorrows_proj_tsb (ps := ps) fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)
  | .pendingProjBorrows _ _ _ :: ps, h =>
    absProjMutOutputs_emp_of_noProjBorrows_proj_tsb (ps := ps) fun s t r hm => h s t r (List.mem_cons_of_mem _ hm)
  | .projBorrows σ τ R :: _, h => False.elim (h σ τ R List.mem_cons_self)

private theorem val_containsSym_of_valHole_lookup_tsb {σ : SymId} :
    ∀ {vh : ValHole} {x y : Val}, x.lookup vh = some y →
      y.containsSym σ = Bool.true → x.containsSym σ = Bool.true
  | .here, _, _, hl, hcy => by cases hl; exact hcy
  | .step vh δ, x, y, hl, hcy => by
    cases hsub : x.lookup vh with
    | none => cases δ <;> simp [Val.lookup, hsub] at hl
    | some z =>
      refine val_containsSym_of_valHole_lookup_tsb hsub ?_
      cases δ <;> cases z <;> simp_all [Val.lookup, Val.containsSym]

/-! ### Main Lifted `toSymbolicWithBorrows` Soundness Theorem -/

theorem stateRel_toSymbolicWithBorrows_nested_sound {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF} {S_sym_ext : SymCtx}
    {Ω_l Ω_mid : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    {absId : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hmove : v.canMove = Bool.true)
    (hmutPlain : v.mutBorrowPayloadsPlain = Bool.true)
    (hflat : τ.flatMut = Bool.true) (hhb : τ.hasBorrows = Bool.true)
    (hnotInBor : h.insideBorrowedValue = Bool.false)
    (hnotInAbs : h.insideAbs = Bool.false)
    (hfreshSym : Ω_l.FreshSym σ) (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h (.symB σ τ) = some Ω_mid)
    (hto : ToAbs v As)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v)
    (hsize : v.sizeof = τ.sizeof)
    (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (huniq : h.UniqueAbsIn Ω_l)
    (hnoRefInRef : τ.noRefInRef = Bool.true)
    (hnoSymB : v.hasNoSymB = Bool.true)
    (haddr : h.hasLLBCAddr = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hnoStaticReg : regions.contains staticRegion = Bool.false)
    (hnoStaticTy : τ.containsRegion staticRegion = Bool.false)
    (hctx_absId : ctx.consumers absId = [] ∧ ∀ cid, ctx.edgeChildTys absId cid = []) :
    let A_helper : RegionAbs :=
      { absId := absId
        regions := regions
        vals := As.flatMap RegionAbs.vals
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) };
    ⊢ OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail
        (synthesizeToAbsWithBorrowsITree σ τ absId v As f_v k_r regions ρ) Φ -∗
      ∃ ρ', ⌜NestedReorgBaseWF (Ω_mid.pushAbs A_helper) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx (Ω_mid.pushAbs A_helper) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ := by
  intro A_helper
  let backHelper : BackClosure Eff := fun inVals =>
    let inTable := A_helper.inSlotData.zip inVals
    let regVals := τ.distinctRegions.filterMap fun r =>
      match giveBackDataTy? [r] τ with
      | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
      | none => none
    match collectHelperOutTable regVals v τ with
    | some outTable => LeanDev.ITree.ITree.ret (A_helper.outSlotData.map (lookupSlotDataVal outTable))
    | none => LeanDev.ITree.ITree.ub
  have heq_vty : EqUpToRegions v.ty τ := eqUpToRegions_eraseRegions_left_iff.mp hty
  obtain ⟨id_r, v_r, v_r', hr_eq, hget_r, hvl_r, hup_r, heq_mid⟩ :=
    state_update_nonAbs_spec_tsb hnotInAbs hlook hupd
  have hvl_r : v_r.lookup (holeToValHole h) = some v := by
    have hl := hlook
    have hlook_root : Ω_l.lookup (Hole.ofRoot h.root) = some v_r := by
      simpa [Hole.ofRoot, hr_eq, State.lookup] using hget_r
    rw [← ofRoot_append_holeToValHole h, State.lookup_append hlook_root] at hl
    exact hl
  have hto_props := toAbs_of_canMove_hasNoSymB_props_tsb hto hmove hnoSymB hmutPlain
  have hprojs_helper : A_helper.projs = τ.distinctRegions.map (fun r => .projLoans σ τ [r]) := by
    dsimp only [A_helper]; rw [hto_props.1, List.nil_append]
  have hnoPB : ∀ σ' τ' R', AbsProj.projBorrows σ' τ' R' ∈ A_helper.projs → False := by
    intro σ' τ' R' hm
    rw [hprojs_helper, List.mem_map] at hm
    obtain ⟨_, _, hne⟩ := hm; cases hne
  have hno_loans_v := hasNoLoans_of_canMove_tsb hmove
  have hnotShr_vh : (holeToValHole h).insideSharedValue = Bool.false := by
    have hnb : ∀ h' : Hole, h'.insideBorrowedValue = Bool.false →
        (holeToValHole h').insideSharedValue = Bool.false := by
      intro h' hb'
      induction h' with
      | id _ | abs _ _ => rfl
      | step h'' δ'' ih' =>
        simp only [Hole.insideBorrowedValue, Bool.or_eq_false_iff] at hb'
        cases δ'' <;> simp [holeToValHole, ValHole.insideSharedValue, ValStep.isBorrowed,
          ValStep.isShared, ih' hb'.2] at hb' ⊢
    exact hnb h hnotInBor
  have hupd_props := val_update_symB_props_tsb hnotShr_vh hvl_r hmove hup_r
  have hto_cl := toAbs_containsLoan_of_canMove_tsb hto hmove hmutPlain
  have hperm_vr' : (valAllSymBs v_r').Perm (σ :: valAllSymBs v_r) :=
    valAllSymBs_update_symB_tsb hvl_r hnoSymB hup_r
  have hno_abs_symBs : A_helper.vals.flatMap valAllSymBs = [] := by
    have hns : ∀ w ∈ A_helper.vals, valAllSymBs w = [] := by
      intro w hw
      obtain ⟨B, hB, hwB⟩ := List.mem_flatMap.mp hw
      exact List.eq_nil_iff_forall_not_mem.mpr fun s hs => by
        have hmem := toAbs_valAllSymBs_imp_tsb hto B hB w hwB s hs
        rw [valAllSymBs_eq_nil_of_hasNoSymB_tsb hnoSymB] at hmem
        cases hmem
    suffices hsuff : ∀ xs : List Val, (∀ w ∈ xs, valAllSymBs w = []) → xs.flatMap valAllSymBs = [] from
      hsuff A_helper.vals hns
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.flatMap_cons, hxs w List.mem_cons_self, List.nil_append]
      exact ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)
  have hno_loansMutI_helper : A_helper.loansMutI = [] := by
    have hmt := hto_props.2.2.2.2.1
    have : ∀ x : Val, x.activeLoansMutI.length = (activeLoanMutTys x).length := by
      intro x; induction x <;> simp [Val.activeLoansMutI, activeLoanMutTys, *]
    apply List.eq_nil_of_length_eq_zero
    simp only [RegionAbs.loansMutI, List.length_flatMap]
    have hlen_mt : (A_helper.vals.flatMap activeLoanMutTys).length = 0 := by rw [hmt]; rfl
    rw [List.length_flatMap] at hlen_mt
    simpa [this] using hlen_mt
  have hno_loansMut_helper : A_helper.loansMutData = [] := by
    have hlen : A_helper.loansMutData.length = A_helper.loansMutI.length := by
      simp only [RegionAbs.loansMutData, RegionAbs.loansMutI, List.length_flatMap]
      congr 1; exact List.map_congr_left fun w _ => Val.activeLoansMutData_length w
    exact List.eq_nil_of_length_eq_zero (by rw [hlen, hno_loansMutI_helper]; rfl)
  have hno_abs_loansShr : ∀ ℓ, A_helper.containsLoanShr ℓ = Bool.false :=
    fun ℓ => hto_props.2.2.1 ℓ
  have hno_abs_loansMut : ∀ ℓ, A_helper.containsLoanMut ℓ = Bool.false :=
    fun ℓ => hto_props.2.2.2.1 ℓ
  have h_helper_br : ∀ ℓ, A_helper.containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ :=
    fun ℓ => hto_props.2.1 ℓ
  have hnoNested_helper : ∀ z ∈ A_helper.vals, valNoNestedLoanShr z = Bool.true := by
    intro z hz
    have hno_cls : ∀ ℓ, z.containsLoanShr ℓ = Bool.false := fun ℓ => by
      have h := hno_abs_loansShr ℓ
      dsimp only [RegionAbs.containsLoanShr] at h
      cases hc : z.containsLoanShr ℓ <;> try rfl
      rw [List.any_eq_true.mpr ⟨z, hz, hc⟩] at h; cases h
    apply valNoNestedLoanShr_of_valHasNoLoanShr
    suffices hs : ∀ w : Val, (∀ ℓ, w.containsLoanShr ℓ = Bool.false) → valHasNoLoanShr w = Bool.true from
      hs z hno_cls
    intro w hw
    induction w with
    | loanShr ℓ' _ =>
      have h := hw ℓ'
      simp [Val.containsLoanShr] at h
    | left a _ ih | right a _ ih | borrowMut _ a ih =>
      exact ih fun ℓ => by simpa [Val.containsLoanShr] using hw ℓ
    | pair a b iha ihb =>
      simp only [valHasNoLoanShr, Bool.and_eq_true]
      refine ⟨iha fun ℓ => ?_, ihb fun ℓ => ?_⟩
      · have h := hw ℓ; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.1
      · have h := hw ℓ; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at h; exact h.2
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
    | sym _ _ | symB _ _ | ignored _ => rfl
  have hbm_nodup : (v.activeBorrowsMutData.map Prod.fst).Nodup :=
    activeBorrowsMutData_nodup_of_countBorrowMut_le_one_tsb fun ℓ =>
      Nat.le_trans (countBorrowMut_le_of_lookup_tsb hvl_r) ((hwf.wf.uniqueBorrowMut ℓ).1 id_r v_r hget_r)
  have hbor_mut_helper : regionAbsBorrowMutTys A_helper = activeBorrowMutTys v :=
    hto_props.2.2.2.2.2.1
  have hbor_data_helper : A_helper.borrowsMutData = v.activeBorrowsMutData :=
    hto_props.2.2.2.2.2.2
  have hole_append_absId? : ∀ (h₀ : Hole) (vh : ValHole), (h₀.append vh).absId? = h₀.absId? := by
    intro h₀ vh
    induction vh with
    | here => rfl
    | step vh' δ ih => simp [Hole.append, Hole.absId?, ih]
  unfold OwnStateNestedBaseFrameAt OwnStateNested
  iintro ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut,
    %f_pool, %ls_pool, %hpin, %edges, ⟨⟨%hnd_abs, %hsb_nd, %hsb_some, %hproj_some,
      %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree,
      %hL_ext, %hS_ext, %hdag⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩ Hwp
  icases (BI.BigSepM.bigSepM_delete (M := LLBCSharp.StateF) hget_r).1 $$ Henv with ⟨Hid_r, Henv_rest⟩
  icases OwnIdEntry.lookup_acc_sym hvl_r hnotShr_vh $$ Hid_r with
    ⟨%v_llbc, %hv, %u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, %loc?,
      ⟨%hloc_eq, %hvar_r, %hρ_r, %hvl_llbc, %hhl_dv, %hfb_split, %hfl_split, %hno_loc⟩,
      Hpt, Hu, Hclose_id⟩
  have hρ_id : ρ.vars.lookup? (identKey id_r) = some hv :=
    hρ_r (by cases hvr_bot : v_r <;> try rfl
             exfalso
             rw [hvr_bot] at hvl_r
             rcases Hole.ValHole.cases_head (holeToValHole h) with he | ⟨δ, vh', hdv⟩
             · rw [he] at hvl_r; simp [Val.lookup] at hvl_r; subst hvl_r; simp [Val.canMove, Val.canTakeMutBor] at hmove
             · rw [hdv, Val.lookup_prepend] at hvl_r; cases δ <;> cases hvl_r)
  have hloc_ex : ∃ loc, idRtLoc? uMap bMap id_r = some loc :=
    holeHasLLBCAddr_spec_proj_tsb haddr hr_eq hvl_r
      (by cases id_r with
          | var _ => simpa [← hloc_eq] using hvar_r
          | unnamed _ => trivial)
      (by intro hn; exact hno_loc (hloc_eq.trans hn))
  obtain ⟨loc, hloc_some⟩ := hloc_ex
  have hloc_not_none : loc? = none → False := fun hn => by
    rw [hloc_eq, hloc_some] at hn; cases hn
  ihave %hread_hu := readHoleStateData?_of_ownValLoanFrac_tsb hnotInAbs hr_eq hlook hmove hnoSymB hρ_id hhl_dv $$ Hu
  ihave %hfb_bor := ownValLoanFrac_bor_isSome_eq_containsBorrowShrRes_tsb hmove hnoSymB $$ Hu
  have hshr_prem : ∀ ℓ, v.containsBorrowShrRes ℓ = Bool.true →
      ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
        EqUpToRegions w_shr.ty τ_ref ∧
        v.badBorrowShrResTy ℓ τ_ref = 0 ∧ S ℓ = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ.vars w_shr u_pl hv_s S_sym := by
    intro ℓ hc
    have hc_vr : v_r.containsBorrowShrRes ℓ = Bool.true := val_containsBorrowShrRes_of_lookup_tsb hvl_r hc
    have hcl_shr : Ω_l.containsLoanShr ℓ := hwf.envBorrowsHaveLoan id_r v_r ℓ hget_r hc_vr
    obtain ⟨w_shr, hfind_w⟩ := State.exists_findSharedLoanVal?_of_containsLoanShr (hwf.uniqueLoanShr ℓ) hcl_shr
    obtain ⟨u_pl, hv_s, hS_l, hno_pl, hmatch_w⟩ := hval ℓ w_shr hfind_w
    obtain ⟨τ_ref, hz_loan, hz_bor⟩ := hwf.wf.sharedLoansTyped ℓ
    have hfind_spec := (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)).mp hfind_w
    have hfs_lookup : ∀ {z w : Val}, z.findSharedLoan? ℓ = some w →
        ∃ vh, z.lookup vh = some (.loanShr ℓ w) := by
      intro z
      induction z with
      | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
      | sym _ _ | symB _ _ | ignored _ => intro w h; cases h
      | left a _ ih =>
        intro w h; obtain ⟨vh, hlk⟩ := ih h
        exact ⟨Hole.ValHole.prepend .left vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | right a _ ih =>
        intro w h; obtain ⟨vh, hlk⟩ := ih h
        exact ⟨Hole.ValHole.prepend .right vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | borrowMut _ a ih =>
        intro w h; obtain ⟨vh, hlk⟩ := ih h
        exact ⟨Hole.ValHole.prepend .borrowMut vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | pair a b iha ihb =>
        intro w h; simp only [Val.findSharedLoan?] at h
        cases ha : a.findSharedLoan? ℓ with
        | some wa =>
          rw [ha] at h; cases h
          obtain ⟨vh, hlk⟩ := iha ha
          exact ⟨Hole.ValHole.prepend .fst vh, by rw [Val.lookup_prepend]; exact hlk⟩
        | none =>
          rw [ha] at h
          obtain ⟨vh, hlk⟩ := ihb h
          exact ⟨Hole.ValHole.prepend .snd vh, by rw [Val.lookup_prepend]; exact hlk⟩
      | loanShr ℓ' a ih =>
        intro w h; dsimp only [Val.findSharedLoan?] at h
        by_cases he : ℓ' = ℓ
        · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
          exact ⟨.here, rfl⟩
        · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨vh, hlk⟩ := ih h
          exact ⟨Hole.ValHole.prepend .loanShr vh, by rw [Val.lookup_prepend]; exact hlk⟩
    have hloan_hole : ∃ h_s, h_s.UniqueAbsIn Ω_l ∧ Ω_l.lookup h_s = some (.loanShr ℓ w_shr) := by
      rcases hfind_spec with ⟨id_s, z_s, hid_s, hz_s⟩ | ⟨B, hB, z_s, hz_mem, hz_s⟩
      · obtain ⟨vh_s, hlk_s⟩ := hfs_lookup hz_s
        refine ⟨(Hole.ofRoot (.id id_s)).append vh_s, ?_, ?_⟩
        · simp [Hole.UniqueAbsIn, hole_append_absId?, Hole.ofRoot, Hole.absId?]
        · rw [State.lookup_append (by simpa [Hole.ofRoot, State.lookup] using hid_s)]; exact hlk_s
      · obtain ⟨idx_B, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hz_mem
        obtain ⟨vh_s, hlk_s⟩ := hfs_lookup hz_s
        have hfindB : Ω_l.findAbs? B.absId = some B := by
          have hall := hwf.wf.allUniqueAbs
          dsimp only [State.AllUniqueAbs] at hall
          dsimp only [State.findAbs?]
          generalize Ω_l.abs = Bs at hall hB ⊢
          induction Bs with
          | nil => cases hB
          | cons C Cs ihB =>
            rw [List.map_cons, List.nodup_cons] at hall
            dsimp only [List.find?]
            rcases List.mem_cons.mp hB with rfl | htl
            · simp
            · have hne : (C.absId == B.absId) = Bool.false :=
                beq_false_of_ne (fun he => hall.1 (he ▸ List.mem_map_of_mem htl))
              rw [hne]; exact ihB hall.2 htl
        refine ⟨(Hole.abs B.absId idx_B).append vh_s, ?_, ?_⟩
        · have huniq_B := hwf.wf.allUniqueAbs.uniqueAbsAt B.absId
          simpa [Hole.UniqueAbsIn, hole_append_absId?, Hole.absId?] using huniq_B
        · rw [State.lookup_append]; · exact hlk_s
          · simp [State.lookup, hfindB, hidx_lt]
    obtain ⟨h_s, huniq_s, hlk_s⟩ := hloan_hole
    have heq_w : EqUpToRegions w_shr.ty τ_ref :=
      eqUpToRegions_of_isZeroOf_badLoanShrTy hz_loan huniq_s hlk_s
    have hclean := lookup_badLoanShrClean_zero hwf.loanShrClean hlk_s huniq_s
    simp only [Val.badLoanShrClean] at hclean
    have hcan_w : w_shr.canTakeImmBor = Bool.true :=
      Val.badInShared_eq_zero_iff_canTakeImmBor.mp (Nat.eq_zero_of_add_eq_zero_right hclean)
    have hbad_zero : v.badBorrowShrResTy ℓ τ_ref = 0 :=
      Classical.byContradiction fun hnz =>
        IsZeroOf.not_of_lookup_pos (valHoleAdditive_badBorrowShrResTy ℓ τ_ref)
          hlook huniq (Nat.pos_of_ne_zero hnz) hz_bor
    exact ⟨w_shr, τ_ref, u_pl, hv_s, hcan_w, heq_w, hbad_zero, hS_l, hno_pl, hmatch_w⟩
  icases toSymbolicWithBorrows_prep_tsb hmove hnoSymB hmutPlain hflat hnr hnoRefInRef heq_vty hshr_prem $$ Hu with
    ⟨%xs, ⟨%hm_u, %htok_u, %hsz_u, %hfb_u, %hfl_u, %hbm_u, %hxs⟩, Hbag⟩
  let ρ' := (ρ.setVar (.sym σ) hu).setBack absId backHelper
  let S_sym' := S_sym.put σ (.owned u_llbc (shrOfEntries_tsb xs))
  let fracsEnv' : Ident → FracMap := fun id' => if id' == id_r then fb_ctx else fracsEnv id'
  let loanFracsEnv' : Ident → FracMap := fun id' => if id' == id_r then fl_ctx else loanFracsEnv id'
  let fracsReq' : AbsId → FracMap := fun a => if a == absId then FracMap.empty else fracsReq a
  let fracsOut' : AbsId → FracMap := fun a => if a == absId then fb_u else fracsOut a
  have hS_sym'_σ : S_sym' σ = some (.owned u_llbc (shrOfEntries_tsb xs)) := SymCtx.put_self ..
  have hρ'_σ : ρ'.vars.lookup? (.sym σ) = some hu := by
    simp [ρ', SemEnv.setVar, SemEnv.setBack, DataEnv.lookup?_set]
  have hρ'_id_eq : ∀ id', ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') := by
    intro id'; cases id' <;> simp [ρ', SemEnv.setVar, SemEnv.setBack, DataEnv.lookup?_set]
  have hρ'_sym_ne : ∀ σ', σ' ≠ σ → ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := by
    intro σ' hne; simp [ρ', SemEnv.setVar, SemEnv.setBack, DataEnv.lookup?_set, hne]
  have hS_sym'_ne : ∀ σ', σ' ≠ σ → S_sym' σ' = S_sym σ' := fun σ' hne =>
    SymCtx.put_ne S_sym hne _
  have hnot_fresh_neq : ∀ σ', ¬ Ω_l.FreshSym σ' → σ' ≠ σ := fun σ' hnf he => hnf (he ▸ hfreshSym)
  have hρ'_back : ∀ B ∈ Ω_l.abs, ρ'.getBack B.absId = ρ.getBack B.absId := fun B hB => by
    have hne : B.absId ≠ absId := fun he => hfreshAbs ⟨B, hB, he⟩
    simp [ρ', SemEnv.setVar, SemEnv.setBack, SemEnv.getBack, hne]
  have hσ_not_sb : σ ∉ stateValSymBs Ω_l := fun hm =>
    hfreshSym (mem_stateValSymBs_imp_containsSym hm)
  have hσ_not_vr : σ ∉ valAllSymBs v_r := fun hm => by
    have hperm := stateEnvSymBs_delete hget_r
    have hm1 : σ ∈ stateEnvSymBs Ω_l.env := hperm.symm.subset (List.mem_append_left _ hm)
    exact hσ_not_sb (List.mem_append_left _ hm1)
  have hσ_not_rem : σ ∉ stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) ++
      Ω_l.abs.flatMap (fun A => A.vals.flatMap valAllSymBs) := by
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact hσ_not_sb (List.mem_append_left _ ((stateEnvSymBs_delete hget_r).symm.subset (List.mem_append_right _ h1)))
    · exact hσ_not_sb (List.mem_append_right _ h2)
  ihave hsymB_id_entry : OwnValLoanFrac (GF := GF) γt L S ρ'.vars FracMap.empty FracMap.empty (.symB σ τ) u_llbc hu S_sym' $$ []
  · dsimp only [OwnValLoanFrac]
    iexists (shrOfEntries_tsb xs)
    ipureintro
    exact ⟨hρ'_σ, hS_sym'_σ, hm_u, htok_u, hsz_u, rfl, rfl⟩
  have hupd_id : ∀ {id' u'}, id' ≠ id_r → Ω_l id' = some u' →
      ∀ σ', u'.containsSym σ' = Bool.true → S_sym' σ' = S_sym σ' ∧ ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') := by
    intro id' u' _ hget' σ' hc
    have hne : σ' ≠ σ := hnot_fresh_neq σ' fun hf => hf (.inl ⟨id', u', hget', hc⟩)
    exact ⟨hS_sym'_ne σ' hne, hρ'_sym_ne σ' hne⟩
  have hvr_syms : ∀ σ', v_r.containsSym σ' = Bool.true →
      ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ') ∧ S_sym' σ' = S_sym σ' := by
    intro σ' hc
    have hne : σ' ≠ σ := hnot_fresh_neq σ' fun hf => hf (.inl ⟨id_r, v_r, hget_r, hc⟩)
    exact ⟨hρ'_sym_ne σ' hne, hS_sym'_ne σ' hne⟩
  icases Hclose_id $$ %L %S %ρ'.vars %S_sym' %(.symB σ τ) %u_llbc %hu %FracMap.empty %FracMap.empty %v_r'
    %⟨hup_r, fun _ _ => rfl, fun _ _ => rfl, fun s hs => (hvr_syms s hs).1, fun s hs => (hvr_syms s hs).2,
      fun hn => False.elim (hloc_not_none hn)⟩
    hsymB_id_entry with ⟨%v_llbc', %hv', ⟨%hup_llbc', %hup_dv'⟩, Hmk_id⟩
  have hv_llbc_eq : v_llbc' = v_llbc := by
    have hself := LLBC.Val.update_self_of_lookup hvl_llbc
    rw [hself] at hup_llbc'; cases hup_llbc'; rfl
  have hhv_eq : hv' = hv := by
    have hself := dataValUpdate?_self hv (holeToValHole h) hhl_dv
    rw [hself] at hup_dv'; cases hup_dv'; rfl
  subst hv_llbc_eq hhv_eq
  ihave Hid_r'' : OwnIdEntry (GF := GF) γt L S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv' id_r v_r' $$ [Hpt Hmk_id]
  · have hcongr_id :
        OwnIdEntry (GF := GF) γt L S S_sym' ρ'.vars uMap bMap
          (fun id' => if id' == id_r then FracMap.add FracMap.empty fb_ctx else fracsEnv id')
          (fun id' => if id' == id_r then FracMap.add FracMap.empty fl_ctx else loanFracsEnv id')
          id_r v_r' ⊢
        OwnIdEntry γt L S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv' id_r v_r' :=
      OwnIdEntry.congr_frac
        (by simp [fracsEnv', FracMap.empty_add])
        (by simp [loanFracsEnv', FracMap.empty_add])
    iapply hcongr_id
    ihave Hres := Hmk_id $$ Hpt
    iapply Hres
    ipureintro; intro _; exact (hρ'_id_eq id_r).trans hρ_id
  have hfl_ctx_eq : fl_ctx = loanFracsEnv id_r := by
    rw [hfl_split, hfl_u, FracMap.empty_add]
  ihave Henv_new : ([∗map] id ↦ w ∈ Ω_mid.env,
      OwnIdEntry (GF := GF) γt L S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv' id w) $$ [Hid_r'' Henv_rest]
  · rw [heq_mid]; dsimp only [LLBCSharp.State.set]
    iapply (BI.BigSepM.bigSepM_insert_delete (M := LLBCSharp.StateF)).2
    isplitl [Hid_r'']; · iexact Hid_r''
    · have hmono : ∀ {id' u'},
          Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
            (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) id' = some u' →
          OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
            OwnIdEntry γt L S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv' id' u' := by
        intro id' u' hdel
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)] at hdel
        split at hdel
        · cases hdel
        · rename_i hne
          have hget' : Ω_l id' = some u' := hdel
          have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' u' :=
            OwnIdEntry.congr_env (fun _ => hρ'_id_eq id') (fun s hs => ((hupd_id (Ne.symm hne) hget' s hs).2).symm)
          have h2 : OwnIdEntry (GF := GF) γt L S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym' ρ'.vars uMap bMap fracsEnv loanFracsEnv id' u' :=
            OwnIdEntry.congr_symCtx fun s hs => ((hupd_id (Ne.symm hne) hget' s hs).1).symm
          have h3 : OwnIdEntry (GF := GF) γt L S S_sym' ρ'.vars uMap bMap fracsEnv loanFracsEnv id' u' ⊢
              OwnIdEntry γt L S S_sym' ρ'.vars uMap bMap fracsEnv' loanFracsEnv' id' u' :=
            OwnIdEntry.congr_frac
              (by simp [fracsEnv', Ne.symm hne])
              (by simp [loanFracsEnv', Ne.symm hne])
          exact (h1.trans h2).trans h3
      iapply (BI.BigSepM.bigSepM_mono hmono); iexact Henv_rest
  ihave Habs_old : OwnAbsListNested (GF := GF) γt M L S S_sym' ρ' ctx fracsReq' fracsOut' Ω_l.abs
      (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs]
  · have ha1 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut Ω_l.abs
          (edgesExtraOuts edges) (edgesExtraIns edges)
          (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ⊢
        OwnAbsListNested γt M L S S_sym ρ' ctx fracsReq fracsOut Ω_l.abs
          (edgesExtraOuts edges) (edgesExtraIns edges)
          (edgesExtraShrOuts edges) (edgesExtraShrIns edges) :=
      OwnAbsListNested.congr_env hρ'_back
    have ha2 : OwnAbsListNested (GF := GF) γt M L S S_sym ρ' ctx fracsReq fracsOut Ω_l.abs
          (edgesExtraOuts edges) (edgesExtraIns edges)
          (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ⊢
        OwnAbsListNested γt M L S S_sym' ρ' ctx fracsReq fracsOut Ω_l.abs
          (edgesExtraOuts edges) (edgesExtraIns edges)
          (edgesExtraShrOuts edges) (edgesExtraShrIns edges) :=
      OwnAbsListNested.congr_symCtx fun B hB s hs =>
        hS_sym'_ne s (hnot_fresh_neq s fun hf => hf (.inr ⟨B, hB, (Bool.or_eq_true _ _).mpr (Or.inr hs)⟩))
    have ha3 : OwnAbsListNested (GF := GF) γt M L S S_sym' ρ' ctx fracsReq fracsOut Ω_l.abs
          (edgesExtraOuts edges) (edgesExtraIns edges)
          (edgesExtraShrOuts edges) (edgesExtraShrIns edges) ⊢
        OwnAbsListNested γt M L S S_sym' ρ' ctx fracsReq' fracsOut' Ω_l.abs
          (edgesExtraOuts edges) (edgesExtraIns edges)
          (edgesExtraShrOuts edges) (edgesExtraShrIns edges) :=
      OwnAbsListNested.congr_fracs
        (fun B hB => by
          have hne : B.absId ≠ absId := fun he => hfreshAbs ⟨B, hB, he⟩
          simp [fracsReq', hne])
        (fun B hB => by
          have hne : B.absId ≠ absId := fun he => hfreshAbs ⟨B, hB, he⟩
          simp [fracsOut', hne])
    iapply ((ha1.trans ha2).trans ha3); iexact Habs
  -- Build Stage 1a OwnAbsEntry for A_helper and lift into OwnAbsEntryNested
  ihave Hhelper_abs_1a : OwnAbsEntry (GF := GF) γt M L S S_sym' ρ' FracMap.empty fb_u A_helper $$ []
  · dsimp only [OwnAbsEntry, InterpAbs]
    isplitl []
    · iapply (TriplesAddrAgree.of_noNested hnoNested_helper)
    iexists backHelper, [], iprop(emp), iprop(emp)
    isplitl []
    · ipureintro; refine ⟨?_, fun ℓ hs => by simp [FracMap.empty] at hs⟩
      dsimp only [A_helper, ρ', SemEnv.getBack, SemEnv.setBack, SemEnv.setVar]
      simp
    isplitl []; · dsimp only [rawShrTokBag]; ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []
    · ipureintro; intro ℓ
      rw [RegionAbs.containsTopBorrowShrRes_eq_containsBorrowShrRes_of_no_loanShr hno_abs_loansShr,
        hfb_bor ℓ, h_helper_br ℓ]
    isplit
    · iintro _ %ls_in _ _ _ _ Hpsi
      ihave Hpsi' : absProjShrInputs (GF := GF) γt S_sym' (τ.distinctRegions.map fun r => .projLoans σ τ [r]) $$ [Hpsi]
      · rw [← hprojs_helper]; iexact Hpsi
      ihave Hprs := absProjShrInputs_projLoans_regions_tsb hS_sym'_σ τ.distinctRegions $$ Hpsi'
      ihave Hbag_out := projResShr_distinctRegions_to_symRawShrTokBag_tsb
        (Ty.distinctRegions_nodup τ) (fun ρ hρ => (Ty.mem_distinctRegions τ ρ).mpr hρ) hm_u htok_u $$ Hprs
      icases symRawShrTokBag_to_shrTokBag_tsb (L := L) (S := S) hxs $$ Hbag_out with ⟨%ls_out, %hls_out, Htok_out⟩
      imodintro
      iexists ls_out
      isplitl []
      · ipureintro; rw [← hfb_u] at hls_out; exact hls_out
      · isplitl [Htok_out]
        · rw [← hfb_u]; iexact Htok_out
        · iapply (absProjShrOutputs_emp_of_noProjBorrows hnoPB); ipureintro; trivial
    · iintro %loanHVs %Φ_panic %Ψ %ls_in ⟨%hlen, _, _⟩ Hwp_back Hmut Hpmut _ _ _ _ Hpsi
      have hnl : A_helper.numLoansMut = 0 := by
        simp [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, hno_loansMutI_helper]
      have hnb : A_helper.numBorrowsMut = (activeBorrowMutTys v).length := by
        have := regionAbsBorrowMutTys_length A_helper
        rw [hbor_mut_helper] at this; exact this.symm
      have hdrop : loanHVs.drop A_helper.numLoansMut = loanHVs := by rw [hnl]; simp
      have h_inSlot_eq : A_helper.inSlotData =
          (A_helper.projs.filterMap AbsProj.projLoansSlotData?) := by
        simp [RegionAbs.inSlotData, hno_loansMut_helper, RegionAbs.projLoansData]
      ihave Hpmut' : absProjMutInputs (GF := GF) γt S_sym'
          (τ.distinctRegions.map fun r => .projLoans σ τ [r]) loanHVs $$ [Hpmut]
      · rw [hprojs_helper, hdrop]; iexact Hpmut
      ihave Hpsi' : absProjShrInputs (GF := GF) γt S_sym'
          (τ.distinctRegions.map fun r => .projLoans σ τ [r]) $$ [Hpsi]
      · rw [← hprojs_helper]; iexact Hpsi
      ihave Hregs := absProjMutInputs_projLoans_regions_tsb hS_sym'_σ (rs := τ.distinctRegions)
        (inVals := loanHVs) (Ty.distinctRegions_nodup τ) $$ Hpmut'
      icases Hregs with ⟨⟨%hnd_reg, %hsub_reg⟩, Hproj_mut⟩
      have hsub_all : ∀ r ∈ τ.allRegions, (giveBackDataTy? [r] τ).isSome = Bool.true →
          ∃ dv, (r, dv) ∈ (τ.distinctRegions.filterMap fun r =>
            match giveBackDataTy? [r] τ with
            | some dty => some (r, lookupSlotDataVal ((A_helper.inSlotData.zip loanHVs)) (.symProj σ [r], dty))
            | none => none) := by
        intro r hr hg
        simpa [h_inSlot_eq, hprojs_helper] using
          hsub_reg r ((Ty.mem_distinctRegions τ r).mpr hr) hg
      have hnd_reg' : ((τ.distinctRegions.filterMap fun r =>
          match giveBackDataTy? [r] τ with
          | some dty => some (r, lookupSlotDataVal (A_helper.inSlotData.zip loanHVs) (.symProj σ [r], dty))
          | none => none).map Prod.fst).Nodup := by
        simpa [h_inSlot_eq, hprojs_helper] using hnd_reg
      ihave Hproj_mut' : ([∗list] p ∈ (τ.distinctRegions.filterMap fun r =>
          match giveBackDataTy? [r] τ with
          | some dty => some (r, lookupSlotDataVal (A_helper.inSlotData.zip loanHVs) (.symProj σ [r], dty))
          | none => none), ProjResMut (GF := GF) γt [p.1] τ u_llbc p.2) $$ [Hproj_mut]
      · rw [h_inSlot_eq, hprojs_helper]; iexact Hproj_mut
      icases projResMut_collectHelperOutTable_tsb hmove hmutPlain heq_vty hflat hnr hm_u hbm_u
        hnd_reg' hsub_all $$ Hproj_mut' with ⟨%outTable, ⟨%hcol, %hk_out, %hlen_out⟩, Hout_mut⟩
      have hout_eq : A_helper.outSlotData = outTable.map Prod.fst := by
        have hpb_nil : A_helper.projBorrowsData = [] := by
          suffices hs : ∀ ps : List AbsProj,
              (∀ σ' τ' R', AbsProj.projBorrows σ' τ' R' ∈ ps → False) →
              ps.filterMap AbsProj.projBorrowsSlotData? = [] from
            hs A_helper.projs hnoPB
          intro ps hps
          induction ps with
          | nil => rfl
          | cons p ps ih =>
            cases p with
            | projBorrows s t r => exact False.elim (hps s t r List.mem_cons_self)
            | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              exact ih fun s t r hm => hps s t r (List.mem_cons_of_mem _ hm)
        rw [RegionAbs.outSlotData, hbor_data_helper, hpb_nil, List.append_nil, ← hk_out]
      have hout_nodup : (outTable.map Prod.fst).Nodup := by
        rw [hk_out]
        have hnd_pair : v.activeBorrowsMutData.Nodup := by
          suffices hs : ∀ xs : List (Loan × DataTy), (xs.map Prod.fst).Nodup → xs.Nodup from
            hs v.activeBorrowsMutData hbm_nodup
          intro xs
          induction xs with
          | nil => intro _; exact List.nodup_nil
          | cons x xs ih =>
            rw [List.map_cons, List.nodup_cons]
            rintro ⟨h1, h2⟩
            exact List.nodup_cons.mpr ⟨fun hm => h1 (List.mem_map_of_mem hm), ih h2⟩
        have hinj : Function.Injective (fun x : Loan × DataTy => (SlotKey.loan x.1, x.2)) := by
          intro a b h; cases a; cases b; cases h; rfl
        exact List.Pairwise.map (S := (· ≠ ·)) (fun x => (SlotKey.loan x.1, x.2))
          (fun _ _ hne heq => hne (hinj heq)) hnd_pair
      let retHVs := outTable.map Prod.snd
      have hback_eq : backHelper loanHVs = LeanDev.ITree.ITree.ret retHVs := by
        dsimp only [backHelper]
        rw [hcol]
        dsimp only
        rw [hout_eq, map_lookupSlotDataVal_of_nodup_tsb hout_nodup]
      ihave Hwp_ret : LeanDev.ITree.Iris.wpMWithFail (E := Eff) M Φ_panic (LeanDev.ITree.ITree.ret retHVs) Ψ $$ [Hwp_back]
      · rw [← hback_eq]; iexact Hwp_back
      have hret_fupd : LeanDev.ITree.Iris.wpMWithFail (E := Eff) M Φ_panic (LeanDev.ITree.ITree.ret retHVs) Ψ ⊢ |={M}=> Ψ retHVs := by
        dsimp only [LeanDev.ITree.Iris.wpMWithFail]; rw [LeanDev.ITree.Iris.wpWithFail_ret]
      ihave HΨ' := hret_fupd $$ Hwp_ret
      imod HΨ' with HΨ_ret
      ihave Hprs := absProjShrInputs_projLoans_regions_tsb hS_sym'_σ τ.distinctRegions $$ Hpsi'
      ihave Hbag_out := projResShr_distinctRegions_to_symRawShrTokBag_tsb
        (Ty.distinctRegions_nodup τ) (fun ρ hρ => (Ty.mem_distinctRegions τ ρ).mpr hρ) hm_u htok_u $$ Hprs
      icases symRawShrTokBag_to_shrTokBag_tsb (L := L) (S := S) hxs $$ Hbag_out with ⟨%ls_out, %hls_out, Htok_out⟩
      imodintro
      iexists retHVs, ls_out
      have hret_len : retHVs.length = A_helper.numOutSlots := by
        dsimp only [retHVs, RegionAbs.numOutSlots]
        rw [hout_eq, List.length_map, List.length_map]
      have hret_take : retHVs.take A_helper.numBorrowsMut = retHVs := by
        apply List.take_of_length_le
        dsimp only [retHVs]
        rw [List.length_map, ← hlen_out, hnb]; exact Nat.le_refl _
      have hret_drop : retHVs.drop A_helper.numBorrowsMut = [] := by
        apply List.drop_eq_nil_of_le
        dsimp only [retHVs]
        rw [List.length_map, ← hlen_out, hnb]; exact Nat.le_refl _
      isplitl []
      · ipureintro; refine ⟨hret_len, ?_⟩
        rw [← hfb_u] at hls_out; exact hls_out
      isplitl [HΨ_ret]; · iexact HΨ_ret
      isplitl [Hout_mut]
      · rw [hbor_mut_helper, hret_take]
        iexact Hout_mut
      isplitl []
      · rw [hret_drop, absProjMutOutputs_emp_of_noProjBorrows_proj_tsb hnoPB]; ipureintro; trivial
      isplitl [Htok_out]
      · rw [← hfb_u]; iexact Htok_out
      · iapply (absProjShrOutputs_emp_of_noProjBorrows hnoPB); ipureintro; trivial
  have hwaits_helper : A_helper.waitsOn = [] := rfl
  have hnop_helper : ∀ p ∈ A_helper.projs, p.isPending = Bool.false := fun p hp => by
    rw [hprojs_helper, List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl
  have hnolm_helper : ∀ p ∈ regionAbsLoanMutTys A_helper, isNestedMutSlot p.2 = Bool.false := fun p hp => by
    dsimp only [regionAbsLoanMutTys, A_helper] at hp
    rw [hto_props.2.2.2.2.1] at hp; cases hp
  have hnobm_helper : ∀ p ∈ regionAbsBorrowMutTys A_helper, isNestedMutSlot p.2 = Bool.false := fun p hp => by
    rw [hbor_mut_helper] at hp
    exact isNestedMutSlot_false_of_flatMut_tsb heq_vty hflat p hp
  have hexOut_nil : edgesExtraOuts edges A_helper.absId = [] := by
    dsimp only [edgesExtraOuts]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hbeq
    obtain ⟨⟨P, hP, hPid⟩, _⟩ := hedges e he
    exact hfreshAbs ⟨P, hP, hPid.trans (beq_iff_eq.mp hbeq)⟩
  have hexIn_nil : edgesExtraIns edges A_helper.absId = [] := by
    dsimp only [edgesExtraIns]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hbeq
    obtain ⟨_, ⟨C, hC, hCid, _⟩⟩ := hedges e he
    exact hfreshAbs ⟨C, hC, hCid.trans (beq_iff_eq.mp hbeq)⟩
  have hexShrOut_nil : edgesExtraShrOuts edges A_helper.absId = [] := by
    dsimp only [edgesExtraShrOuts]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hbeq
    obtain ⟨⟨P, hP, hPid⟩, _⟩ := hedges e he
    exact hfreshAbs ⟨P, hP, hPid.trans (beq_iff_eq.mp hbeq)⟩
  have hexShrIn_nil : edgesExtraShrIns edges A_helper.absId = [] := by
    dsimp only [edgesExtraShrIns]
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he hbeq
    obtain ⟨_, ⟨C, hC, hCid, _⟩⟩ := hedges e he
    exact hfreshAbs ⟨C, hC, hCid.trans (beq_iff_eq.mp hbeq)⟩
  ihave Hhelper_abs : OwnAbsEntryNested (GF := GF) γt M L S S_sym' ρ' ctx
      FracMap.empty fb_u A_helper
      (edgesExtraOuts edges A_helper.absId) (edgesExtraIns edges A_helper.absId)
      (edgesExtraShrOuts edges A_helper.absId) (edgesExtraShrIns edges A_helper.absId) $$
      [Hhelper_abs_1a]
  · rw [hexOut_nil, hexIn_nil, hexShrOut_nil, hexShrIn_nil]
    iapply (OwnAbsEntryNested.of_ownAbsEntry hwaits_helper hnop_helper hnolm_helper hnobm_helper
      hctx_absId.1 (by
        cases hs : A_helper.isStatic
        · rfl
        · rw [RegionAbs.contains_staticRegion_of_isStatic hs] at hnoStaticReg; cases hnoStaticReg))
    iexact Hhelper_abs_1a
  -- Reconstruct OwnAbsListNested (Ω_l.abs ++ [A_helper])
  ihave Habs_new : OwnAbsListNested (GF := GF) γt M L S S_sym' ρ' ctx fracsReq' fracsOut'
      (Ω_l.abs ++ [A_helper]) (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges) $$ [Habs_old Hhelper_abs]
  · iapply (OwnAbsListNested.pushAbs Ω_l.abs A_helper (edgesExtraOuts edges) (edgesExtraIns edges)
      (edgesExtraShrOuts edges) (edgesExtraShrIns edges)).2
    isplitl [Habs_old]; · iexact Habs_old
    · dsimp only [A_helper, fracsReq', fracsOut']; simp only [beq_self_eq_true, ↓reduceIte]
      iexact Hhelper_abs
  -- Reconstruct symRawShrBagOf
  have hperm_all : (stateValSymBs (Ω_mid.pushAbs A_helper)).Perm
      (σ :: (valAllSymBs v_r ++ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) ++
        Ω_l.abs.flatMap (fun A => A.vals.flatMap valAllSymBs)))) := by
    have hsb_push : stateValSymBs (Ω_mid.pushAbs A_helper) = stateValSymBs Ω_mid ++ A_helper.vals.flatMap valAllSymBs := by
      simp only [State.pushAbs, stateValSymBs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
    rw [hsb_push, hno_abs_symBs, List.append_nil, heq_mid]
    dsimp only [State.set, stateValSymBs]
    have hp1 := (stateEnvSymBs_insert_delete (env := Ω_l.env) (id := id_r) (w := v_r')).append_right
      (Ω_l.abs.flatMap (fun A => A.vals.flatMap valAllSymBs))
    rw [List.append_assoc] at hp1
    exact hp1.trans (hperm_vr'.append_right _)
  have hperm_old : (stateValSymBs Ω_l).Perm
      (valAllSymBs v_r ++ (stateEnvSymBs (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) ++
        Ω_l.abs.flatMap (fun A => A.vals.flatMap valAllSymBs))) := by
    dsimp only [stateValSymBs]
    rw [← List.append_assoc]
    exact (stateEnvSymBs_delete hget_r).append_right _
  icases (symRawShrBagOf_perm hperm_old |>.trans (symRawShrBagOf_append _ _)).mp $$ Hsb with ⟨Hsb_vr, Hsb_rem⟩
  ihave Hsb_vr' := (symRawShrBagOf_put_ne hσ_not_vr).mp $$ Hsb_vr
  ihave Hsb_rem' := (symRawShrBagOf_put_ne hσ_not_rem).mp $$ Hsb_rem
  ihave Hsb_new : symRawShrBagOf (GF := GF) γt S_sym' (stateValSymBs (Ω_mid.pushAbs A_helper)) $$ [Hbag Hsb_vr' Hsb_rem']
  · iapply (symRawShrBagOf_perm hperm_all).mpr
    dsimp only [symRawShrBagOf]
    rw [hS_sym'_σ]
    simp only [SymReal.shrOrig]
    isplitl [Hbag]; · iexact Hbag
    · iapply (symRawShrBagOf_append (valAllSymBs v_r) _).mpr; iframe Hsb_vr' Hsb_rem'
  let Ω_new := Ω_mid.pushAbs A_helper
  have habs_new : Ω_new.abs = Ω_l.abs ++ [A_helper] := by
    dsimp only [Ω_new, State.pushAbs]; rw [heq_mid]; rfl
  have hedges' : HandoffEdgesWF Ω_new edges := fun e he => by
    obtain ⟨⟨P, hP, h1⟩, ⟨C, hC, h2, h3⟩⟩ := hedges e he
    exact ⟨⟨P, by rw [habs_new]; exact List.mem_append_left _ hP, h1⟩,
      ⟨C, by rw [habs_new]; exact List.mem_append_left _ hC, h2, h3⟩⟩
  have hget_new_eq : Ω_new id_r = some v_r' := by
    change Ω_mid id_r = some v_r'
    rw [heq_mid, State.set_apply]; simp
  have hget_new_ne : ∀ {id'}, id' ≠ id_r → Ω_new id' = Ω_l id' := fun {id'} hne => by
    change Ω_mid id' = Ω_l id'
    rw [heq_mid, State.set_apply, beq_false_of_ne hne]; rfl
  have hwf_new : NestedReorgBaseWF Ω_new ρ' :=
    hwf.preserves_toSymbolicWithBorrows (_R := Unit) hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs
      hfreshSym hfreshAbs hupd hto he hsize hty huniq hnoRefInRef hnoSymB haddr hnr
      hnoStaticReg hnoStaticTy hm_u.valHasType backHelper
  have h_env_same_ls : ∀ ℓ id' w, Ω_new id' = some w → w.containsLoanShr ℓ = Bool.true →
      ∃ u, Ω_l id' = some u ∧ u.containsLoanShr ℓ = Bool.true := by
    intro ℓ id' w hg hcs
    have hg_mid : Ω_mid id' = some w := hg
    rw [heq_mid, State.set_apply] at hg_mid
    by_cases heq : id' = id_r
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg_mid
      subst hg_mid; exact ⟨v_r, hget_r, by rwa [← hupd_props.1 ℓ]⟩
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hg_mid
      exact ⟨w, hg_mid, hcs⟩
  have h_ls_iff : ∀ ℓ, Ω_new.containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := by
    intro ℓ; constructor
    · rintro (⟨id', w, hg, hcs⟩ | ⟨B, hB, hcs⟩)
      · obtain ⟨u, hgu, hcu⟩ := h_env_same_ls ℓ id' w hg hcs
        exact Or.inl ⟨id', u, hgu, hcu⟩
      · rw [habs_new] at hB
        rcases List.mem_append.mp hB with hB' | hB'
        · exact Or.inr ⟨B, hB', hcs⟩
        · rcases List.mem_singleton.mp hB' with rfl
          rw [hno_abs_loansShr ℓ] at hcs; cases hcs
    · rintro (⟨id', u, hgu, hcu⟩ | ⟨B, hB, hcu⟩)
      · by_cases he : id' = id_r
        · subst id'; rw [hget_r] at hgu; cases hgu
          exact Or.inl ⟨id_r, v_r', hget_new_eq, by rw [hupd_props.1 ℓ]; exact hcu⟩
        · exact Or.inl ⟨id', u, (hget_new_ne he).trans hgu, hcu⟩
      · exact Or.inr ⟨B, by rw [habs_new]; exact List.mem_append_left _ hB, hcu⟩
  have h_br_fwd : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → Ω_new.containsBorrowShrRes ℓ := by
    intro ℓ hbr
    rcases hbr with ⟨id', u, hgu, hcu⟩ | ⟨B, hB, hcu⟩
    · by_cases he : id' = id_r
      · subst id'; rw [hget_r] at hgu; cases hgu
        rcases hupd_props.2.2.2.1 ℓ hcu with hvr' | hv'
        · exact Or.inl ⟨id_r, v_r', hget_new_eq, hvr'⟩
        · exact Or.inr ⟨A_helper, by rw [habs_new]; exact List.mem_append_right _ List.mem_cons_self,
            (h_helper_br ℓ).trans hv'⟩
      · exact Or.inl ⟨id', u, (hget_new_ne he).trans hgu, hcu⟩
    · exact Or.inr ⟨B, by rw [habs_new]; exact List.mem_append_left _ hB, hcu⟩
  have hfold_eq : FracMap.add (foldEnvFrac Ω_new.env fracsEnv') (foldAbsFrac Ω_new.abs fracsOut') =
      FracMap.add (foldEnvFrac Ω_l.env fracsEnv) (foldAbsFrac Ω_l.abs fracsOut) := by
    have he_l : foldEnvFrac Ω_l.env fracsEnv = FracMap.add (FracMap.add fb_u fb_ctx)
        (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) fracsEnv) := by
      rw [foldEnvFrac_delete fracsEnv hget_r, hfb_split]
    have he_r : foldEnvFrac Ω_new.env fracsEnv' = FracMap.add fb_ctx
        (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) fracsEnv) := by
      dsimp only [Ω_new, State.pushAbs]; rw [heq_mid]; dsimp only [State.set]
      exact foldEnvFrac_set_of_some fracsEnv fb_ctx hget_r
    have ha_r : foldAbsFrac Ω_new.abs fracsOut' = FracMap.add (foldAbsFrac Ω_l.abs fracsOut) fb_u := by
      rw [habs_new, foldAbsFrac_append, foldAbsFrac_congr (f₂ := fracsOut) fun B hB => by
          have hne : B.absId ≠ absId := fun he => hfreshAbs ⟨B, hB, he⟩
          simp [fracsOut', hne]]
      dsimp only [A_helper]; simp [fracsOut', FracMap.add_empty]
    have alc : ∀ x y z : FracMap, x.add (y.add z) = y.add (x.add z) := fun x y z => by
      rw [← FracMap.add_assoc, FracMap.add_comm x y, FracMap.add_assoc]
    rw [he_l, he_r, ha_r]
    simp only [FracMap.add_assoc]
    rw [FracMap.add_comm (foldAbsFrac Ω_l.abs fracsOut) fb_u,
      alc (foldEnvFrac (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) Ω_l.env id_r) fracsEnv) fb_u _,
      alc fb_ctx fb_u _]
  have hfold_loan_eq : foldEnvFrac Ω_new.env loanFracsEnv' = foldEnvFrac Ω_l.env loanFracsEnv := by
    dsimp only [Ω_new, State.pushAbs]; rw [heq_mid]; dsimp only [State.set]
    rw [foldEnvFrac_set_of_some loanFracsEnv fl_ctx hget_r, hfl_ctx_eq,
      ← foldEnvFrac_delete loanFracsEnv hget_r]
  have hfind_eq : ∀ ℓ, Ω_new.findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := by
    intro ℓ; apply Option.ext; intro w
    rw [State.findSharedLoanVal?_eq_some_iff (hwf_new.uniqueLoanShr ℓ),
        State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)]
    constructor
    · rintro (⟨id', z, hg, hz⟩ | ⟨B, hB, z, hz_mem, hz⟩)
      · have hg_mid : Ω_mid id' = some z := hg
        rw [heq_mid, State.set_apply] at hg_mid
        by_cases heq : id' = id_r
        · subst id'; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg_mid
          subst hg_mid; exact .inl ⟨id_r, v_r, hget_r, by rwa [← hupd_props.2.2.1 ℓ]⟩
        · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hg_mid
          exact .inl ⟨id', z, hg_mid, hz⟩
      · rw [habs_new] at hB
        rcases List.mem_append.mp hB with hB' | hB'
        · exact .inr ⟨B, hB', z, hz_mem, hz⟩
        · rcases List.mem_singleton.mp hB' with rfl
          exfalso
          have hcz : z.containsLoanShr ℓ = Bool.true :=
            Val.containsLoanShr_iff_countLoanShr_pos.mpr (Val.countLoanShr_pos_of_findSharedLoan? hz)
          have hca : A_helper.containsLoanShr ℓ = Bool.true :=
            List.any_eq_true.mpr ⟨z, hz_mem, hcz⟩
          rw [hno_abs_loansShr ℓ] at hca; cases hca
    · rintro (⟨id', z, hg, hz⟩ | ⟨B, hB, z, hz_mem, hz⟩)
      · by_cases he : id' = id_r
        · subst id'; rw [hget_r] at hg; cases hg
          exact .inl ⟨id_r, v_r', hget_new_eq, by rw [hupd_props.2.2.1 ℓ]; exact hz⟩
        · exact .inl ⟨id', z, (hget_new_ne he).trans hg, hz⟩
      · exact .inr ⟨B, by rw [habs_new]; exact List.mem_append_left _ hB, z, hz_mem, hz⟩
  have hnd_new : (Ω_new.abs.map RegionAbs.absId).Nodup := by
    rw [habs_new, List.map_append, List.nodup_append]
    refine ⟨hnd_abs, by simp, fun a ha b hb => ?_⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    rw [hb]; exact fun he => hfreshAbs ⟨B, hB, he⟩
  have hsb_nd_new : (stateValSymBs Ω_new).Nodup := by
    rw [hperm_all.nodup_iff, List.nodup_cons]
    refine ⟨fun hm => ?_, ?_⟩
    · rcases List.mem_append.mp hm with h1 | h2
      · exact hσ_not_vr h1
      · exact hσ_not_rem h2
    · exact hperm_old.nodup_iff.mp hsb_nd
  obtain ⟨f_h, hstate_ne⟩ := holeToITreeState_ne_none_of_canMove_tsb hnotInAbs hlook hmove hnoSymB
  have h_read_match : (match holeToITreeState (E := Eff) Ω_l h with
      | some _ => readHoleStateData? Ω_l ρ.vars h = some hu
      | none => EvalValDefaultData Ω_l ρ.vars v (some hu)) := by
    rw [hstate_ne]; exact hread_hu
  irevert Hwp
  dsimp only [LeanDev.ITree.Iris.wpMWithFail]
  rw [wpWithFail_synthesizeToAbsWithBorrowsITree_of_holeOrVal _ M Φ_fail σ τ absId v As
    Φ he h_read_match regions]
  have hwp_k_eq :
      LeanDev.ITree.Iris.wpWithFail (LeanDev.ITree.Iris.HasMagicSpecs.mspecs (GF := GF) (E := Eff)) M Φ_fail
        (k_r ((ρ.setVar (.sym σ) hu).setBack absId fun inVals =>
          let inTable := A_helper.inSlotData.zip inVals
          let regVals := τ.distinctRegions.filterMap fun r =>
            match giveBackDataTy? [r] τ with
            | some dty => some (r, lookupSlotDataVal inTable (.symProj σ [r], dty))
            | none => none
          match collectHelperOutTable regVals v τ with
          | some outTable => .ret (A_helper.outSlotData.map (lookupSlotDataVal outTable))
          | none => LeanDev.ITree.ITree.ub))
        Φ =
      LeanDev.ITree.Iris.wpMWithFail (E := Eff) M Φ_fail (k_r ρ') Φ := rfl
  erw [hwp_k_eq]
  iintro Hwp
  have hpin_new : ExtSymCtxPin S_sym_ext S_sym' Ω_new := by
    intro σ_ext sr hs
    obtain ⟨⟨A, hA, τ_A, R_A, hp⟩, hnl, hnv, hss⟩ := hpin σ_ext sr hs
    have hne_ext : σ_ext ≠ σ := fun he => by
      subst he
      exact hfreshSym (.inr ⟨A, hA, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨.projBorrows σ_ext τ_A R_A, hp, by simp [AbsProj.containsSym]⟩⟩)
    refine ⟨⟨A, by rw [habs_new]; exact List.mem_append_left _ hA, τ_A, R_A, hp⟩, ?_, ?_, ?_⟩
    · intro B hB p hpB hpl heq
      rw [habs_new] at hB
      rcases List.mem_append.mp hB with hB' | hB'
      · exact hnl B hB' p hpB hpl heq
      · rcases List.mem_singleton.mp hB' with rfl
        rw [hprojs_helper, List.mem_map] at hpB
        obtain ⟨r, _, rfl⟩ := hpB
        exact hne_ext heq.symm
    · rintro (⟨id', w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · have hc_mid : Ω_mid.containsValsSym σ_ext := .inl ⟨id', w, hg, hc⟩
        rcases EnvStateITree.containsValsSym_of_update hupd hc_mid with hwc | hΩc
        · simp [Val.containsSym, beq_false_of_ne hne_ext] at hwc
        · exact hnv hΩc
      · rw [habs_new] at hB
        rcases List.mem_append.mp hB with hB' | hB'
        · exact hnv (.inr ⟨B, hB', hc⟩)
        · rcases List.mem_singleton.mp hB' with rfl
          simp only [A_helper, RegionAbs.containsValsSym, List.any_eq_true, List.mem_flatMap] at hc
          rcases hc with ⟨w, ⟨C, hC, hwC⟩, hcw⟩
          have hcv := toAbs_containsSym_imp_tsb hto C hC w hwC σ_ext hcw
          exact hnv (.inl ⟨id_r, v_r, hget_r, val_containsSym_of_valHole_lookup_tsb hvl_r hcv⟩)
    · rw [hS_sym'_ne σ_ext hne_ext]; exact hss
  iexists ρ'
  isplitl []; · ipureintro; exact hwf_new
  isplitl [Henv_new Habs_new Hpool Hsb_new]
  · iexists L, S, S_sym', uMap, fracsEnv', loanFracsEnv', fracsReq', fracsOut', f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin_new
    iexists edges
    isplitl []
    · ipureintro
      refine ⟨⟨hnd_new, hsb_nd_new, ?_, ?_, hls, hcov, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS_ext, ?_⟩, hedges'⟩
      · intro s hs
        rcases List.mem_cons.mp (hperm_all.subset hs) with rfl | hrest
        · simp [hS_sym'_σ]
        · have hs_old : s ∈ stateValSymBs Ω_l := hperm_old.symm.subset hrest
          have hne : s ≠ σ := fun he => hσ_not_sb (he ▸ hs_old)
          rw [hS_sym'_ne s hne]; exact hsb_some s hs_old
      · intro B hB p hp hnp
        rw [habs_new] at hB
        rcases List.mem_append.mp hB with hB' | hB'
        · have hne : p.symId ≠ σ := fun he => hfreshSym (.inr ⟨B, hB', by
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
            refine .inr ⟨p, hp, ?_⟩
            cases p with
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp
            | projLoans _ _ _ | projBorrows _ _ _ =>
              dsimp only [AbsProj.symId] at he; subst he; simp [AbsProj.containsSym]⟩)
          rw [hS_sym'_ne p.symId hne]; exact hproj_some B hB' p hp hnp
        · rcases List.mem_singleton.mp hB' with rfl
          rw [hprojs_helper, List.mem_map] at hp
          obtain ⟨r, _, rfl⟩ := hp
          exact ⟨_, hS_sym'_σ, fun hno => ShrSpineOK_of_SymTyMatchesOwn hm_u hno⟩
      · intro ℓ hc; exact hpool_res ℓ ((h_ls_iff ℓ).mp hc)
      · intro ℓ ⟨id', w, hg, hcs⟩
        obtain ⟨u, hgu, hcu⟩ := h_env_same_ls ℓ id' w hg hcs
        change FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_new.env fracsEnv') (foldAbsFrac Ω_new.abs fracsOut')) ℓ =
          foldEnvFrac Ω_new.env loanFracsEnv' ℓ
        rw [hfold_eq, hfold_loan_eq]
        exact hshr_e ℓ ⟨id', u, hgu, hcu⟩
      · intro ℓ B hB hcs
        rw [habs_new] at hB
        rcases List.mem_append.mp hB with hB' | hB'
        · have hne : B.absId ≠ absId := fun he => hfreshAbs ⟨B, hB', he⟩
          change optQpLe (fracsReq' B.absId ℓ) (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_new.env fracsEnv') (foldAbsFrac Ω_new.abs fracsOut')) ℓ)
          rw [hfold_eq]; simp only [fracsReq', beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          exact hshr_a ℓ B hB' hcs
        · rcases List.mem_singleton.mp hB' with rfl
          rw [hno_abs_loansShr ℓ] at hcs; cases hcs
      · intro ℓ q hqf
        obtain ⟨hbr, hnoc, hft⟩ := hqt ℓ q hqf
        change Ω_new.containsBorrowShrRes ℓ ∧ ¬ Ω_new.containsLoanShr ℓ ∧
          FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_new.env fracsEnv') (foldAbsFrac Ω_new.abs fracsOut')) ℓ = some q
        rw [hfold_eq]
        exact ⟨h_br_fwd ℓ hbr, fun hc => hnoc ((h_ls_iff ℓ).mp hc), hft⟩
      · intro ℓ hs
        change (FracMap.add f_pool (FracMap.add (foldEnvFrac Ω_new.env fracsEnv') (foldAbsFrac Ω_new.abs fracsOut')) ℓ).isSome = Bool.true at hs
        rw [hfold_eq] at hs; exact hS ℓ hs
      · intro ℓ v_shr hf
        rw [hfind_eq ℓ] at hf
        obtain ⟨u_pl, hv_s, hS_l, hno_pl, hvm⟩ := hval ℓ v_shr hf
        refine ⟨u_pl, hv_s, hS_l, hno_pl, valMatchesLLBCShr_congr_sym_tsb (fun s hs => ?_) hvm⟩
        have hnot_f : ¬ Ω_l.FreshSym s := by
          have hspec := (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ)).mp hf
          have hcs_find : ∀ {z w : Val}, z.findSharedLoan? ℓ = some w →
              w.containsSym s = Bool.true → z.containsSym s = Bool.true := by
            intro z
            induction z with
            | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
            | sym _ _ | symB _ _ | ignored _ => intro _ h; cases h
            | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
            | pair a b iha ihb =>
              intro w h hw; simp only [Val.findSharedLoan?] at h
              cases ha : a.findSharedLoan? ℓ with
              | some wa => rw [ha] at h; cases h; simp [Val.containsSym, iha ha hw]
              | none => rw [ha] at h; simp [Val.containsSym, ihb h hw]
            | loanShr ℓ' a ih =>
              intro w h hw; dsimp only [Val.findSharedLoan?] at h
              by_cases he : ℓ' = ℓ
              · subst he; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; exact hw
              · simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte] at h; exact ih h hw
          intro hf_s
          rcases hspec with ⟨id', z, hget', hz⟩ | ⟨B, hB, z, hz_mem, hz⟩
          · exact hf_s (.inl ⟨id', z, hget', hcs_find hz hs⟩)
          · exact hf_s (.inr ⟨B, hB, (Bool.or_eq_true _ _).mpr
              (.inl (List.any_eq_true.mpr ⟨z, hz_mem, hcs_find hz hs⟩))⟩)
        have hne : s ≠ σ := hnot_fresh_neq s hnot_f
        exact ⟨hρ'_sym_ne s hne, hS_sym'_ne s hne⟩
      · refine ShrCtxLocalEvalAgree.congr_state
          (ShrCtxLocalEvalAgree.congr_env hagree fun s hs =>
            (hρ'_sym_ne s (hnot_fresh_neq s hs)).symm)
          (fun ℓ _ _ => hfind_eq ℓ) (fun ℓ _ => hfind_eq ℓ)
      · intro ℓ ℓ_pl hLe
        obtain ⟨hcl, hnls, hnlm, heqL⟩ := hL_ext ℓ ℓ_pl hLe
        have hnls' : ¬ Ω_new.containsLoanShr ℓ := fun hc => hnls ((h_ls_iff ℓ).mp hc)
        have hnlm' : ¬ Ω_new.containsLoanMut ℓ := by
          rintro (⟨id', w, hg, hcm⟩ | ⟨B, hB, hcm⟩)
          · have hg_mid : Ω_mid id' = some w := hg
            rw [heq_mid, State.set_apply] at hg_mid
            by_cases heq : id' = id_r
            · subst id'; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hg_mid
              subst hg_mid; rw [hupd_props.2.1 ℓ] at hcm
              exact hnlm (.inl ⟨id_r, v_r, hget_r, hcm⟩)
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hg_mid
              exact hnlm (.inl ⟨id', w, hg_mid, hcm⟩)
          · rw [habs_new] at hB
            rcases List.mem_append.mp hB with hB' | hB'
            · exact hnlm (.inr ⟨B, hB', hcm⟩)
            · rcases List.mem_singleton.mp hB' with rfl
              rw [hno_abs_loansMut ℓ] at hcm; cases hcm
        have hcl' : Ω_new.containsLoan ℓ := by
          rcases hcl with ⟨id', u, hgu, hcu⟩ | ⟨B, hB, hcu⟩
          · by_cases he : id' = id_r
            · subst id'; rw [hget_r] at hgu; cases hgu
              rcases hupd_props.2.2.2.2 ℓ hcu with hvr' | hv'
              · exact .inl ⟨id_r, v_r', hget_new_eq, hvr'⟩
              · exact .inr ⟨A_helper, by rw [habs_new]; exact List.mem_append_right _ List.mem_cons_self,
                  by simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true]
                     exact Or.inl (hto_cl ℓ hv')⟩
            · exact .inl ⟨id', u, (hget_new_ne he).trans hgu, hcu⟩
          · exact .inr ⟨B, by rw [habs_new]; exact List.mem_append_left _ hB, hcu⟩
        exact ⟨hcl', hnls', hnlm', heqL⟩
      · intro P hP
        rw [habs_new] at hP
        rcases List.mem_append.mp hP with hP' | hP'
        · obtain ⟨hc_nd, hc_iff, he_eq, hc_eq⟩ := hdag P hP'
          refine ⟨hc_nd, ?_, he_eq, hc_eq⟩
          intro cid
          rw [hc_iff]
          constructor
          · rintro ⟨C, hC, hCid, hCw⟩
            exact ⟨C, by rw [habs_new]; exact List.mem_append_left _ hC, hCid, hCw⟩
          · rintro ⟨C, hC, hCid, hCw⟩
            rw [habs_new] at hC
            rcases List.mem_append.mp hC with hC' | hC'
            · exact ⟨C, hC', hCid, hCw⟩
            · rcases List.mem_singleton.mp hC' with rfl
              simp [A_helper] at hCw
        · rcases List.mem_singleton.mp hP' with rfl
          refine ⟨by rw [hctx_absId.1]; exact List.nodup_nil, ?_, ?_, ?_⟩
          · intro cid
            rw [hctx_absId.1]
            simp only [List.not_mem_nil, false_iff]
            rintro ⟨C, hC, _, hCw⟩
            rw [habs_new] at hC
            rcases List.mem_append.mp hC with hC' | hC'
            · obtain ⟨T, hT, hTid⟩ := hwf.waitsOnWF.targets_exist C hC' A_helper.absId hCw
              exact hfreshAbs ⟨T, hT, hTid⟩
            · rcases List.mem_singleton.mp hC' with rfl
              simp [A_helper] at hCw
          · intro cid
            rw [hctx_absId.2 cid]
            simp [RegionAbs.edgeOutTysFor, A_helper]
          · rw [hctx_absId.1]
            simp [RegionAbs.consumers, A_helper]
    · have habs_mid : Ω_mid.abs = Ω_l.abs := by rw [heq_mid]; rfl
      dsimp only [Ω_new, State.pushAbs]
      rw [habs_mid]
      iframe Henv_new Habs_new Hpool Hsb_new
  · iexact Hwp

end NestedToSymbolicWithBorrows

end LeanDev.LLBCSharp.IrisWP
