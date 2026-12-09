import LeanDev.LLBCSharp.IrisWP.ReorgSoundNested

/-!
# Stage 1b Nested `splitPendingMutBorrow` Soundness (`ReorgSoundSplitPending`)

Companion module to `ReorgSoundNested` proving soundness of
`ReorgITreeM.splitPendingMutBorrow` over `OwnStateNested` / `OwnStateNestedFrameAt`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

section SplitPendingSoundness

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ## Section 4: `splitPendingMutBorrow` Infrastructure & Soundness -/

theorem SplitPendingArgOK.of_hasNoLoansOrBorrows {R : List RegionVar} {v : Val} {τ : Ty}
    (h : SplitPendingArgOK R v τ = Bool.true) :
    v.containsLoanShr = fun _ => Bool.false := by
  funext ℓ
  induction v generalizing τ with
  | lit l => cases l <;> simp [Val.containsLoanShr]
  | rawPtr _ _ _ | sym _ _ | symB _ _ | loanMut _ _ | borrowShr _ _ => simp [Val.containsLoanShr]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      exact ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      exact ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      exact ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simp [Val.containsLoanShr, ih₀ h.1, ih₁ h.2]
    | _ => simp [SplitPendingArgOK] at h
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOK] at h

private theorem ty_hasRef_eq_false_of_hasTopRef_false_flatMut :
    ∀ {τ : Ty}, τ.hasTopRef = Bool.false → τ.flatMut = Bool.true → τ.hasRef = Bool.false
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .unsafeCell _, _, _ | .adt _, _, _ => rfl
  | .ref _ _, htop, _ => by simp [Ty.hasTopRef] at htop
  | .refMut _ τ₀, _, hflat => by
    simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
    simp only [Ty.hasRef]
    exact Ty.hasRef_eq_false_of_hasBorrows_false hflat
  | .pair _ _, htop, hflat | .sum _ _, htop, hflat => by
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp [Ty.hasRef, ty_hasRef_eq_false_of_hasTopRef_false_flatMut htop.1 hflat.1,
      ty_hasRef_eq_false_of_hasTopRef_false_flatMut htop.2 hflat.2]

private theorem llbc_eqUpToRegions_hasBorrows_sp :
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

private theorem eqUpToRegions_hasBorrows_sp :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp [Ty.hasBorrows, eqUpToRegions_hasBorrows_sp h₀, eqUpToRegions_hasBorrows_sp h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [Ty.hasBorrows, eqUpToRegions_hasBorrows_sp h₀, eqUpToRegions_hasBorrows_sp h₁]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by
    simp [Ty.hasBorrows, eqUpToRegions_hasBorrows_sp h]
  | .adt _, .adt _, .adt h =>
    llbc_eqUpToRegions_hasBorrows_sp (.adt _) (.adt _) (.adt h)

private theorem llbc_eq_of_eqUpToRegions_of_hasNoRegions_sp :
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
    (fun _ _ h => by cases h; rfl) (fun _ _ h => by cases h; rfl) (fun _ _ h => by cases h; rfl)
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

private theorem eq_of_eqUpToRegions_of_hasNoRegions_sp :
    ∀ {τ₁ τ₂ : Ty}, τ₁.hasNoRegions = Bool.true → EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _ | .int, .int, _, _ | .unit, .unit, _, _ => rfl
  | .pair _ _, .pair _ _, hem, .pair h₀ h₁ => by
    simp only [Ty.hasNoRegions, Bool.and_eq_true] at hem
    rw [eq_of_eqUpToRegions_of_hasNoRegions_sp hem.1 h₀,
      eq_of_eqUpToRegions_of_hasNoRegions_sp hem.2 h₁]
  | .sum _ _, .sum _ _, hem, .sum h₀ h₁ => by
    simp only [Ty.hasNoRegions, Bool.and_eq_true] at hem
    rw [eq_of_eqUpToRegions_of_hasNoRegions_sp hem.1 h₀,
      eq_of_eqUpToRegions_of_hasNoRegions_sp hem.2 h₁]
  | .ref _ _, _, hem, _ | .refMut _ _, _, hem, _ => by simp [Ty.hasNoRegions] at hem
  | .rawPtr _, .rawPtr _, hem, .rawPtr h₀ => by
    simp only [Ty.hasNoRegions] at hem; rw [eq_of_eqUpToRegions_of_hasNoRegions_sp hem h₀]
  | .unsafeCell _, .unsafeCell _, hem, .unsafeCell h₀ => by
    simp only [Ty.hasNoRegions] at hem; rw [eq_of_eqUpToRegions_of_hasNoRegions_sp hem h₀]
  | .adt _, .adt _, hem, .adt ha => by
    simp only [Ty.hasNoRegions] at hem
    have := llbc_eq_of_eqUpToRegions_of_hasNoRegions_sp (.adt _) hem (.adt _) (.adt ha)
    cases this; rfl

private theorem llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false_sp :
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
        rw [llbc_eq_of_eqUpToRegions_of_hasNoRegions_sp _ hnr _ h₀])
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

private theorem eq_of_eqUpToRegions_of_hasBorrows_false_sp :
    ∀ {τ₁ τ₂ : Ty}, τ₁.hasBorrows = Bool.false → τ₁.noRawPtrRegions = Bool.true →
      EqUpToRegions τ₁ τ₂ → τ₁ = τ₂
  | .bool, .bool, _, _, _ | .int, .int, _, _, _ | .unit, .unit, _, _, _ => rfl
  | .pair _ _, .pair _ _, hnb, hnr, .pair h₀ h₁ => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rw [eq_of_eqUpToRegions_of_hasBorrows_false_sp hnb.1 hnr.1 h₀,
      eq_of_eqUpToRegions_of_hasBorrows_false_sp hnb.2 hnr.2 h₁]
  | .sum _ _, .sum _ _, hnb, hnr, .sum h₀ h₁ => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rw [eq_of_eqUpToRegions_of_hasBorrows_false_sp hnb.1 hnr.1 h₀,
      eq_of_eqUpToRegions_of_hasBorrows_false_sp hnb.2 hnr.2 h₁]
  | .ref _ _, _, hnb, _, _ | .refMut _ _, _, hnb, _, _ => by simp [Ty.hasBorrows] at hnb
  | .rawPtr _, .rawPtr _, _, hnr, .rawPtr h₀ => by
    simp only [Ty.noRawPtrRegions] at hnr
    rw [eq_of_eqUpToRegions_of_hasNoRegions_sp hnr h₀]
  | .unsafeCell _, .unsafeCell _, hnb, hnr, .unsafeCell h₀ => by
    simp only [Ty.hasBorrows] at hnb
    simp only [Ty.noRawPtrRegions] at hnr
    rw [eq_of_eqUpToRegions_of_hasBorrows_false_sp hnb hnr h₀]
  | .adt _, .adt _, hnb, hnr, .adt ha => by
    simp only [Ty.hasBorrows] at hnb
    simp only [Ty.noRawPtrRegions] at hnr
    rw [llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false_sp _ hnb hnr _ ha]

private theorem llbc_eqUpToRegions_hasNoRegions_sp :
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

private theorem llbc_eqUpToRegions_tyNoRawPtrRegions_sp :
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
    (fun _ _ _ hh => by cases hh with | rawPtr h₀ => simpa [llbcTyNoRawPtrRegions] using llbc_eqUpToRegions_hasNoRegions_sp _ _ h₀)
    (fun _ ih _ hh => by cases hh with | unsafeCell h₀ => simpa [llbcTyNoRawPtrRegions] using ih _ h₀)
    (fun _ ih _ hh => by cases hh with | adt hs => exact ih _ hs)

private theorem eqUpToRegions_hasNoRegions_sp :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.hasNoRegions = τ₂.hasNoRegions
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions_sp h₀, eqUpToRegions_hasNoRegions_sp h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions_sp h₀, eqUpToRegions_hasNoRegions_sp h₁]
  | .rawPtr _, .rawPtr _, .rawPtr h => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions_sp h]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by
    simp [Ty.hasNoRegions, eqUpToRegions_hasNoRegions_sp h]
  | .adt _, .adt _, .adt hs => llbc_eqUpToRegions_hasNoRegions_sp (.adt _) (.adt _) (.adt hs)

private theorem eqUpToRegions_noRawPtrRegions_sp :
    ∀ {τ₁ τ₂ : Ty}, EqUpToRegions τ₁ τ₂ → τ₁.noRawPtrRegions = τ₂.noRawPtrRegions
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁ => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions_sp h₀, eqUpToRegions_noRawPtrRegions_sp h₁]
  | .sum _ _, .sum _ _, .sum h₀ h₁ => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions_sp h₀, eqUpToRegions_noRawPtrRegions_sp h₁]
  | .ref _ _, .ref _ _, .ref _ _ h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions_sp h]
  | .refMut _ _, .refMut _ _, .refMut _ _ h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions_sp h]
  | .unsafeCell _, .unsafeCell _, .unsafeCell h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_noRawPtrRegions_sp h]
  | .rawPtr _, .rawPtr _, .rawPtr h => by
    simp [Ty.noRawPtrRegions, eqUpToRegions_hasNoRegions_sp h]
  | .adt _, .adt _, .adt hs => llbc_eqUpToRegions_tyNoRawPtrRegions_sp (.adt _) (.adt _) (.adt hs)

private theorem symTyMatchesShr_of_eqUpToRegions_sp {τ₁ τ₂ : Ty} {v : LLBC.Val} {hv : DataVal}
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
    exact .unsafeCell (hsz.trans (sizeof_eq_of_eqUpToRegions heq₀))
      (fun hnb₂ => by
        have hnb₁ : _ := eqUpToRegions_hasBorrows_sp heq₀ ▸ hnb₂
        have heq' := eq_of_eqUpToRegions_of_hasBorrows_false_sp hnb₁ hnr heq₀
        subst heq'; exact hnb hnb₁)
  | @adt s s_llbc mv shrAux hadt hmv hnb =>
    cases heq with | @adt _ s' hadt₂ =>
    simp only [Ty.noRawPtrRegions] at hnr
    have hname : s.name = s'.name := by cases hadt₂; rfl
    rw [hname]
    exact .adt (hadt.trans hadt₂) hmv (fun hnb₂ => by
      have hnb₁ : s.hasBorrows = Bool.false :=
        (eqUpToRegions_hasBorrows_sp (.adt hadt₂)).trans hnb₂
      have hs := hnb hnb₁; subst hs
      exact llbc_adt_eq_of_eqUpToRegions_of_hasBorrows_false_sp _ hnb₁ hnr _ hadt₂)
  | ref ht =>
    cases heq with | ref _ _ heq₀ =>
    exact .ref (eraseTyData_eq_of_eqUpToRegions heq₀ ▸ ht)
  | refMut his houter hnoshr hsz ht hplain _ hshr_ih =>
    cases heq with | refMut _ _ heq₀ =>
    simp only [Ty.noRawPtrRegions] at hnr
    exact .refMut his houter hnoshr (hsz.trans (sizeof_eq_of_eqUpToRegions heq₀))
      (eraseTyData_eq_of_eqUpToRegions heq₀ ▸ ht)
      (fun hnb₂ => by
        have hnb₁ : _ := eqUpToRegions_hasBorrows_sp heq₀ ▸ hnb₂
        have heq' := eq_of_eqUpToRegions_of_hasBorrows_false_sp hnb₁ hnr heq₀
        subst heq'; exact hplain hnb₁)
      (fun hhref₂ => hshr_ih ((eqUpToRegions_hasBorrows_sp heq₀).trans hhref₂) heq₀ hnr)
  | pair _ _ ih₀ ih₁ =>
    cases heq with | pair heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .pair (ih₀ heq₀ hnr.1) (ih₁ heq₁ hnr.2)
  | left _ hsz₁ ih =>
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .left (ih heq₀ hnr.1) (hsz₁.trans (sizeof_eq_of_eqUpToRegions heq₁))
  | right _ hsz₀ ih =>
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    exact .right (ih heq₁ hnr.2) (hsz₀.trans (sizeof_eq_of_eqUpToRegions heq₀))

private theorem shrPlainValTy_llbc_props_sp {τ : Ty} {u : LLBC.Val} {hv : DataVal}
    (h : ShrPlainValTy τ u hv) :
    u.isLLBC = Bool.true ∧ u.hasOuterLoan = Bool.false := by
  induction h with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ =>
    exact ⟨rfl, rfl⟩
  | pair _ _ ih₀ ih₁ => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih₀, ih₁]
  | left _ _ ih => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih]
  | right _ _ ih => simp [LLBC.Val.isLLBC, LLBC.Val.hasOuterLoan, ih]

private theorem symTyMatchesShr_of_valMatchesLLBCShr_sp {L : Loan → LLBC.Loan} {S : ShrCtx}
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
    have hnr_w : τ_w.noRawPtrRegions = Bool.true := (eqUpToRegions_noRawPtrRegions_sp heq).trans hnr
    exact ⟨symTyMatchesShr_of_eqUpToRegions_sp heq hnr_w (SymTyMatchesShr.of_shrPlainValTy hsp),
      hsz.trans (sizeof_eq_of_eqUpToRegions heq)⟩
  | symB _ τ_w =>
    intro τ u_pl hv _ _ _ hnr heq _ hm
    rcases hm with ⟨_, _, _, hsym, _, hsz⟩
    have hnr_w : τ_w.noRawPtrRegions = Bool.true := (eqUpToRegions_noRawPtrRegions_sp heq).trans hnr
    exact ⟨symTyMatchesShr_of_eqUpToRegions_sp heq hnr_w hsym,
      hsz.trans (sizeof_eq_of_eqUpToRegions heq)⟩
  | left w₀ τ₁_w ih =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rcases hm with ⟨u₀, τ₁_llbc, hv₀, rfl, hsz₁, rfl, hm₀⟩
    obtain ⟨hs₀, hsz₀⟩ := ih (u_pl := u₀) hc htop.1 hflat.1 hnr.1 heq₀ hns hm₀
    have hsz₁' := hsz₁.trans (sizeof_eq_of_eqUpToRegions heq₁)
    exact ⟨.left hs₀ hsz₁', by simp [LLBC.Val.sizeof, Ty.sizeof, hsz₀, hsz₁']⟩
  | right w₁ τ₀_w ih =>
    intro τ u_pl hv hc htop hflat hnr heq hns hm
    cases heq with | sum heq₀ heq₁ =>
    simp only [Ty.hasTopRef, Bool.or_eq_false_iff] at htop
    simp only [Ty.flatMut, Bool.and_eq_true] at hflat
    simp only [Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    rcases hm with ⟨u₁, τ₀_llbc, hv₁, rfl, hsz₀, rfl, hm₁⟩
    obtain ⟨hs₁, hsz₁⟩ := ih (u_pl := u₁) hc htop.2 hflat.2 hnr.2 heq₁ hns hm₁
    have hsz₀' := hsz₀.trans (sizeof_eq_of_eqUpToRegions heq₀)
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
    obtain ⟨his, houter⟩ := shrPlainValTy_llbc_props_sp hsp
    exact ⟨.refMut his houter hns_in hsz_in hs_in.valHasType (fun _ => hsp)
      (fun hhref => by rw [hflat] at hhref; cases hhref), rfl⟩

theorem shrTokBag_merge_splitPending {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {f₁ f₂ : FracMap} {ls₁ ls₂ : List Loan}
    (hn₁ : ls₁.Nodup) (hn₂ : ls₂.Nodup)
    (hc₁ : ∀ ℓ', (f₁ ℓ').isSome = Bool.true → ℓ' ∈ ls₁)
    (hc₂ : ∀ ℓ', (f₂ ℓ').isSome = Bool.true → ℓ' ∈ ls₂) :
    shrTokBag (GF := GF) γt L S f₁ ls₁ -∗
    shrTokBag γt L S f₂ ls₂ -∗
    ∃ ls, ⌜ls.Nodup ∧ ∀ ℓ', (FracMap.add f₁ f₂ ℓ').isSome = Bool.true → ℓ' ∈ ls⌝ ∗
      shrTokBag γt L S (FracMap.add f₁ f₂) ls := by
  let ls := ls₁ ++ ls₂.filter (fun ℓ => !ls₁.contains ℓ)
  have hnd : ls.Nodup := List.nodup_append.mpr ⟨hn₁, hn₂.filter _, fun a ha b hb he => by
    subst he; rw [List.mem_filter] at hb; simp at hb; exact hb.2 ha⟩
  have hcov₁ : ∀ ℓ', (f₁ ℓ').isSome = Bool.true → ℓ' ∈ ls := fun ℓ' h =>
    List.mem_append_left _ (hc₁ ℓ' h)
  have hcov₂ : ∀ ℓ', (f₂ ℓ').isSome = Bool.true → ℓ' ∈ ls := fun ℓ' h => by
    by_cases h1 : ℓ' ∈ ls₁
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hc₂ ℓ' h, by simp [h1]⟩)
  have hcov_add : ∀ ℓ', (FracMap.add f₁ f₂ ℓ').isSome = Bool.true → ℓ' ∈ ls := fun ℓ' h => by
    rw [FracMap.add_apply] at h
    cases hf₁ : f₁ ℓ' with
    | some _ => exact hcov₁ ℓ' (by simp [hf₁])
    | none =>
      cases hf₂ : f₂ ℓ' with
      | some _ => exact hcov₂ ℓ' (by simp [hf₂])
      | none => simp [hf₁, hf₂, optQpAdd] at h
  iintro H1 H2
  iexists ls
  isplitl []
  · ipureintro; exact ⟨hnd, hcov_add⟩
  · iapply (shrTokBag_add γt L S f₁ f₂ ls).mpr
    isplitl [H1]
    · iapply (shrTokBag_relist hn₁ hnd hc₁ hcov₁).mp; iexact H1
    · iapply (shrTokBag_relist hn₂ hnd hc₂ hcov₂).mp; iexact H2

def LoanSplitTyOK (R : List RegionVar) (τ : Ty) : Prop :=
  τ.hasBorrows = Bool.false ∨
  ∃ ρ' τ', τ = .refMut ρ' τ' ∧ R.contains ρ' = Bool.true ∧
    τ.hasBorrows = Bool.true ∧ τ.flatMut = Bool.true ∧ τ.noRefInRef = Bool.true

private theorem loanSplitTyOK_of_bool {R : List RegionVar} {τ : Ty}
    (hb : (τ.hasBorrows == Bool.false ||
      match τ with
      | .refMut ρ' _ => R.contains ρ' && τ.hasBorrows && τ.flatMut && τ.noRefInRef
      | _ => Bool.false) = Bool.true) : LoanSplitTyOK R τ := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with h0 | h1
  · exact .inl h0
  · cases τ with
    | refMut ρ' τ' =>
      simp only [Bool.and_eq_true] at h1
      exact .inr ⟨ρ', τ', rfl, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
    | _ => cases h1

private theorem splitPendingByTy_loanMut_fst {R : List RegionVar} {ℓ_r : Loan} {τ_r : Ty} :
    (splitPendingByTy R (.loanMut ℓ_r τ_r) τ_r).1 = .loanMut ℓ_r τ_r ∧
    (splitPendingByTy R (.loanMut ℓ_r τ_r) τ_r).2.1 = [] := by
  cases τ_r <;> simp [splitPendingByTy] <;> split <;> simp

theorem ty_containsAnyRegion_false_of_hasBorrows_false {R : List RegionVar} {τ : Ty}
    (h : τ.hasBorrows = Bool.false) : τ.containsAnyRegion R = Bool.false := by
  simp only [Ty.containsAnyRegion, List.any_eq_false]
  intro ρ _
  exact Bool.ne_true_of_eq_false (Ty.containsRegion_false_of_hasBorrows_false ρ h)

theorem splitPendingByTy_snd_eq_nil_of_hasBorrows_false {R : List RegionVar} :
    ∀ {w : Val} {τ : Ty},
      SplitPendingArgOK R w τ = Bool.true → τ.hasBorrows = Bool.false →
      (splitPendingByTy R w τ).2.1 = [] ∧ (splitPendingByTy R w τ).2.2 = []
  | .lit l, τ, hsplit, _ => by
    cases l <;> cases τ <;> simp [SplitPendingArgOK] at hsplit <;> simp [splitPendingByTy]
  | .rawPtr _ _ _, τ, hsplit, _ => by
    cases τ <;> simp [SplitPendingArgOK] at hsplit; simp [splitPendingByTy]
  | .sym _ _, _, _, _ => ⟨rfl, rfl⟩
  | .loanMut _ τ_r, τ, hsplit, hb => by
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    cases τ_r <;> simp [Ty.hasBorrows] at hb <;> simp [splitPendingByTy]
  | .borrowMut _ _, τ, hsplit, hb => by
    cases τ <;> simp [SplitPendingArgOK] at hsplit
    simp [Ty.hasBorrows] at hb
  | .symB _ τ_s, τ, hsplit, hb => by
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    simp [splitPendingByTy, ty_containsAnyRegion_false_of_hasBorrows_false hb]
  | .left w _, τ, hsplit, hb => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simpa [splitPendingByTy] using splitPendingByTy_snd_eq_nil_of_hasBorrows_false hsplit.2 hb.1
    | _ => simp [SplitPendingArgOK] at hsplit
  | .right w _, τ, hsplit, hb => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simpa [splitPendingByTy] using splitPendingByTy_snd_eq_nil_of_hasBorrows_false hsplit.2 hb.2
    | _ => simp [SplitPendingArgOK] at hsplit
  | .pair v₀ v₁, τ, hsplit, hb => by
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      obtain ⟨a0, b0⟩ := splitPendingByTy_snd_eq_nil_of_hasBorrows_false hsplit.1 hb.1
      obtain ⟨a1, b1⟩ := splitPendingByTy_snd_eq_nil_of_hasBorrows_false hsplit.2 hb.2
      simp [splitPendingByTy, a0, b0, a1, b1]
    | _ => simp [SplitPendingArgOK] at hsplit
  | .borrowShr _ _, τ, hsplit, hb => by
    cases τ <;> simp [SplitPendingArgOK] at hsplit
    simp [Ty.hasBorrows] at hb
  | .bot _, τ, hsplit, _ | .borrowRes _ _, τ, hsplit, _
  | .loanShr _ _, τ, hsplit, _ | .ignored _, τ, hsplit, _ => by
    cases τ <;> simp [SplitPendingArgOK] at hsplit

theorem splitPendingByTy_outer_props {R : List RegionVar} {v : Val} {τ : Ty}
    (h : SplitPendingArgOK R v τ = Bool.true) :
    activeBorrowMutTys (splitPendingByTy R v τ).1 = [] ∧
    (∀ ℓ, (splitPendingByTy R v τ).1.containsLoanShr ℓ = Bool.false) ∧
    (∀ ℓ, (splitPendingByTy R v τ).1.containsBorrowShrRes ℓ = Bool.false) := by
  induction v generalizing τ with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOK] at h <;> simp [splitPendingByTy, activeBorrowMutTys, Val.containsLoanShr, Val.containsBorrowShrRes]
  | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOK] at h; simp [splitPendingByTy, activeBorrowMutTys, Val.containsLoanShr, Val.containsBorrowShrRes]
  | sym _ _ => simp [splitPendingByTy, activeBorrowMutTys, Val.containsLoanShr, Val.containsBorrowShrRes]
  | symB _ _ => dsimp only [splitPendingByTy]; split <;> simp [activeBorrowMutTys, Val.containsLoanShr, Val.containsBorrowShrRes]
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩
    simp [splitPendingByTy_loanMut_fst.1, activeBorrowMutTys, Val.containsLoanShr, Val.containsBorrowShrRes]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simp only [splitPendingByTy, h.1.1, ↓reduceIte]
      exact ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simpa [splitPendingByTy, activeBorrowMutTys, Val.containsLoanShr, Val.containsBorrowShrRes] using ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      obtain ⟨b0, l0, r0⟩ := ih₀ h.1
      obtain ⟨b1, l1, r1⟩ := ih₁ h.2
      simp [splitPendingByTy, activeBorrowMutTys, Val.containsLoanShr, Val.containsBorrowShrRes, b0, b1, l0, l1, r0, r1]
    | _ => simp [SplitPendingArgOK] at h
  | borrowShr _ _ =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simp only [splitPendingByTy, h.1.1.1.1, ↓reduceIte, activeBorrowMutTys, Val.containsLoanShr, Val.containsBorrowShrRes]
      exact ⟨trivial, fun _ => trivial, fun _ => trivial⟩
    | _ => simp [SplitPendingArgOK] at h
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOK] at h

theorem splitPendingByTy_containsBorrowShrRes_iff {R : List RegionVar} {v : Val} {τ : Ty}
    (h : SplitPendingArgOK R v τ = Bool.true) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = (splitPendingByTy R v τ).2.1.any (Val.containsTopBorrowShrRes ℓ) := by
  induction v generalizing τ with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOK] at h <;> simp [splitPendingByTy, Val.containsBorrowShrRes]
  | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOK] at h; simp [splitPendingByTy, Val.containsBorrowShrRes]
  | sym _ _ => simp [splitPendingByTy, Val.containsBorrowShrRes]
  | symB _ _ => dsimp only [splitPendingByTy]; split <;> simp [Val.containsBorrowShrRes]
  | loanMut _ _ =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩
    simp [splitPendingByTy_loanMut_fst.2, Val.containsBorrowShrRes]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at h
      have hnil := (splitPendingByTy_snd_eq_nil_of_hasBorrows_false h.2 h.1.2).1
      have hw := ih h.2
      rw [hnil] at hw
      simp only [splitPendingByTy, h.1.1, ↓reduceIte, Val.containsBorrowShrRes, hw,
        List.any_cons, List.any_nil, Val.containsTopBorrowShrRes, Bool.or_false]
    | _ => simp [SplitPendingArgOK] at h
  | borrowShr ℓ_s τ_v =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simp only [splitPendingByTy, h.1.1.1.1, ↓reduceIte, Val.containsBorrowShrRes,
        List.any_cons, List.any_nil, Val.containsTopBorrowShrRes, Bool.or_false]
      by_cases he : ℓ_s = ℓ
      · subst he; simp
      · simp [beq_false_of_ne he, beq_false_of_ne (Ne.symm he)]
    | _ => simp [SplitPendingArgOK] at h
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simpa [splitPendingByTy, Val.containsBorrowShrRes] using ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simp [splitPendingByTy, Val.containsBorrowShrRes, List.any_append, ih₀ h.1, ih₁ h.2]
    | _ => simp [SplitPendingArgOK] at h
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOK] at h

/-- Collect `shrOrig` tokens from `.symB` leaves of `v` whose type intersects `R`. -/
def valSymShrLeaves (R : List RegionVar) (S_sym : SymCtx) : Val → Ty → ShrList
  | .symB σ τ_s, _ =>
      if τ_s.containsAnyRegion R then
        match S_sym σ with
        | some r => r.shrOrig
        | none => []
      else []
  | .left w _, .sum τ₀ _ => valSymShrLeaves R S_sym w τ₀
  | .right w _, .sum _ τ₁ => valSymShrLeaves R S_sym w τ₁
  | .pair v₀ v₁, .pair τ₀ τ₁ => valSymShrLeaves R S_sym v₀ τ₀ ++ valSymShrLeaves R S_sym v₁ τ₁
  | _, _ => []

theorem valSymShrLeaves_eq_nil_of_hasBorrows_false {R : List RegionVar} {S_sym : SymCtx} :
    ∀ {w : Val} {τ : Ty},
      SplitPendingArgOK R w τ = Bool.true → τ.hasBorrows = Bool.false →
      valSymShrLeaves R S_sym w τ = []
  | .symB _ τ_s, τ, hsplit, hb => by
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    simp [valSymShrLeaves, ty_containsAnyRegion_false_of_hasBorrows_false hb]
  | .left w _, τ, hsplit, hb => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simpa [valSymShrLeaves] using valSymShrLeaves_eq_nil_of_hasBorrows_false hsplit.2 hb.1
    | _ => simp [SplitPendingArgOK] at hsplit
  | .right w _, τ, hsplit, hb => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simpa [valSymShrLeaves] using valSymShrLeaves_eq_nil_of_hasBorrows_false hsplit.2 hb.2
    | _ => simp [SplitPendingArgOK] at hsplit
  | .pair v₀ v₁, τ, hsplit, hb => by
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [valSymShrLeaves,
        valSymShrLeaves_eq_nil_of_hasBorrows_false hsplit.1 hb.1,
        valSymShrLeaves_eq_nil_of_hasBorrows_false hsplit.2 hb.2]
    | _ => simp [SplitPendingArgOK] at hsplit
  | .lit _, τ, _, _ | .rawPtr _ _ _, τ, _, _ | .bot _, τ, _, _ | .sym _ _, τ, _, _
  | .loanMut _ _, τ, _, _ | .borrowMut _ _, τ, _, _ | .loanShr _ _, τ, _, _
  | .borrowShr _ _, τ, _, _ | .borrowRes _ _, τ, _, _ | .ignored _, τ, _, _ => by
    cases τ <;> simp [valSymShrLeaves]

/-- Relation tying `v_tpl` (inside `h_borrow`) to `v_full` (obtained by plugging outer `.loanMut`
    leaves of `v_outer` with concrete plain LLBC values matching `τ`) and its exact `shr_full`
    token list (collecting both `.symB` `shrOrig` leaves and concrete `.borrowShr` leaves). -/
inductive OuterLoansMatch (R : List RegionVar) (L : Loan → LLBC.Loan) (S_sym : SymCtx) :
    Val → Ty → LLBC.Val → LLBC.Val → ShrList → Prop where
  | bool (b : Bool) : OuterLoansMatch R L S_sym (.lit (.bool b)) .bool (.lit (.bool b)) (.lit (.bool b)) []
  | int (n : Int) : OuterLoansMatch R L S_sym (.lit (.int n)) .int (.lit (.int n)) (.lit (.int n)) []
  | unit : OuterLoansMatch R L S_sym (.lit .unit) .unit (.lit .unit) (.lit .unit) []
  | rawPtr (bi : PL.BlockId) (off : Nat) (τ_v τ : Ty) :
      OuterLoansMatch R L S_sym (.rawPtr bi off τ_v) (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off) []
  | sym (σ : SymId) (τ_s : Ty) (v_llbc : LLBC.Val) (hv : DataVal) :
      τ_s.hasBorrows = Bool.false → OwnPlainValTy τ_s v_llbc hv →
      OuterLoansMatch R L S_sym (.sym σ τ_s) τ_s v_llbc v_llbc []
  | loanMut (ℓ_r : Loan) (τ_r : Ty) (τ_llbc : LLBC.Ty) (v_full : LLBC.Val) (dv_r : DataVal) :
      LoanSplitTyOK R τ_r →
      τ_llbc.sizeof = τ_r.sizeof → SymTyMatchesOwn τ_r v_full dv_r →
      OuterLoansMatch R L S_sym (.loanMut ℓ_r τ_r) τ_r (.loanMut (L ℓ_r) τ_llbc) v_full []
  | borrowMut (ℓ_b : Loan) (ρ' : RegionVar) (w : Val) (τ' : Ty) (w_tpl w_full : LLBC.Val) :
      R.contains ρ' = Bool.true → τ'.hasBorrows = Bool.false →
      OuterLoansMatch R L S_sym w τ' w_tpl w_full [] →
      OuterLoansMatch R L S_sym (.borrowMut ℓ_b w) (.refMut ρ' τ')
        (.borrowMut (L ℓ_b) w_tpl) (.borrowMut (L ℓ_b) w_full) []
  | borrowShr (ℓ_s : Loan) (τ_v : Ty) (ρ' : RegionVar) (τ' : Ty)
      (q : PosFrac) (u_pl : LLBC.Val) (hv_s : DataVal) :
      R.contains ρ' = Bool.true → τ'.hasRef = Bool.false →
      SymTyMatchesShr τ' u_pl hv_s → u_pl.sizeof = τ'.sizeof →
      OuterLoansMatch R L S_sym (.borrowShr ℓ_s τ_v) (.ref ρ' τ')
        (.borrowShr (L ℓ_s)) (.borrowShr (L ℓ_s)) [(L ℓ_s, q, u_pl)]
  | symB (σ : SymId) (τ_s : Ty) (r : SymReal) :
      S_sym σ = some r → (τ_s.containsAnyRegion R = Bool.true ∨ τ_s.hasShrBorrows = Bool.false) →
      OuterLoansMatch R L S_sym (.symB σ τ_s) τ_s r.lv r.lv
        (if τ_s.containsAnyRegion R then r.shrOrig else [])
  | left (w : Val) (τ₁_v τ₀ τ₁ : Ty) (w_tpl w_full : LLBC.Val) (τ₁_llbc : LLBC.Ty) (shr : ShrList) :
      τ₁_llbc.sizeof = τ₁.sizeof → OuterLoansMatch R L S_sym w τ₀ w_tpl w_full shr →
      OuterLoansMatch R L S_sym (.left w τ₁_v) (.sum τ₀ τ₁) (.left w_tpl τ₁_llbc) (.left w_full τ₁_llbc) shr
  | right (w : Val) (τ₀_v τ₀ τ₁ : Ty) (w_tpl w_full : LLBC.Val) (τ₀_llbc : LLBC.Ty) (shr : ShrList) :
      τ₀_llbc.sizeof = τ₀.sizeof → OuterLoansMatch R L S_sym w τ₁ w_tpl w_full shr →
      OuterLoansMatch R L S_sym (.right w τ₀_v) (.sum τ₀ τ₁) (.right w_tpl τ₀_llbc) (.right w_full τ₀_llbc) shr
  | pair (v₀ v₁ : Val) (τ₀ τ₁ : Ty) (v₀_tpl v₁_tpl v₀_full v₁_full : LLBC.Val) (shr₀ shr₁ : ShrList) :
      OuterLoansMatch R L S_sym v₀ τ₀ v₀_tpl v₀_full shr₀ →
      OuterLoansMatch R L S_sym v₁ τ₁ v₁_tpl v₁_full shr₁ →
      OuterLoansMatch R L S_sym (.pair v₀ v₁) (.pair τ₀ τ₁)
        (.pair v₀_tpl v₁_tpl) (.pair v₀_full v₁_full) (shr₀ ++ shr₁)

theorem symRawShrBagOf_split_pending {S_sym : SymCtx} {R : List RegionVar}
    {v : Val} {τ : Ty} (h : SplitPendingArgOK R v τ = Bool.true) :
    symRawShrBagOf (GF := GF) γt S_sym (valAllSymBs v) ⊢
      symRawShrBagOf γt S_sym (valAllSymBs (splitPendingByTy R v τ).1) ∗
      symRawShrTokBag γt (valSymShrLeaves R S_sym v τ) := by
  induction v generalizing τ with
  | lit l =>
    cases l <;> cases τ <;> simp [SplitPendingArgOK] at h <;>
      simp [valAllSymBs, splitPendingByTy, valSymShrLeaves, symRawShrBagOf, symRawShrTokBag]
    · exact BI.sep_emp.mpr
    · exact BI.sep_emp.mpr
    · exact BI.sep_emp.mpr
  | rawPtr _ _ _ =>
    cases τ <;> simp [SplitPendingArgOK] at h
    simp [valAllSymBs, splitPendingByTy, valSymShrLeaves, symRawShrBagOf, symRawShrTokBag]
    exact BI.sep_emp.mpr
  | sym _ _ =>
    simp [valAllSymBs, splitPendingByTy, valSymShrLeaves, symRawShrBagOf, symRawShrTokBag]
    exact BI.sep_emp.mpr
  | symB σ τ_s =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩
    dsimp only [splitPendingByTy, valSymShrLeaves, valAllSymBs]
    by_cases hc : τ_s.containsAnyRegion R = Bool.true
    · simp only [hc, ↓reduceIte, valAllSymBs, symRawShrBagOf]
      cases hS : S_sym σ with
      | none => iintro ⟨Hfalse, _⟩; iexfalso; iexact Hfalse
      | some r => iintro ⟨Htok, _⟩; iapply BI.emp_sep.mpr; iexact Htok
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, valAllSymBs, symRawShrTokBag]
      exact BI.sep_emp.mpr
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩
    simp [valAllSymBs, splitPendingByTy_loanMut_fst.1, valSymShrLeaves, symRawShrBagOf, symRawShrTokBag]
    exact BI.sep_emp.mpr
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at h
      have hleaves := valSymShrLeaves_eq_nil_of_hasBorrows_false (S_sym := S_sym) h.2 h.1.2
      simp only [valAllSymBs, splitPendingByTy, h.1.1, ↓reduceIte, valSymShrLeaves]
      have h_ih := ih h.2
      rw [hleaves] at h_ih
      exact h_ih
    | _ => simp [SplitPendingArgOK] at h
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simpa [valAllSymBs, splitPendingByTy, valSymShrLeaves] using ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simpa [valAllSymBs, splitPendingByTy, valSymShrLeaves] using ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simp only [valAllSymBs, splitPendingByTy, valSymShrLeaves]
      iintro H
      icases (symRawShrBagOf_append (valAllSymBs v₀) (valAllSymBs v₁)).mp $$ H with ⟨H₀, H₁⟩
      icases (ih₀ h.1) $$ H₀ with ⟨Ho₀, Hl₀⟩
      icases (ih₁ h.2) $$ H₁ with ⟨Ho₁, Hl₁⟩
      isplitl [Ho₀ Ho₁]
      · iapply (symRawShrBagOf_append (valAllSymBs (splitPendingByTy R v₀ τ₀).1)
          (valAllSymBs (splitPendingByTy R v₁ τ₁).1)).mpr
        iframe Ho₀ Ho₁
      · iapply (symRawShrTokBag_append γt (valSymShrLeaves R S_sym v₀ τ₀)
          (valSymShrLeaves R S_sym v₁ τ₁)).mpr
        iframe Hl₀ Hl₁
    | _ => simp [SplitPendingArgOK] at h
  | borrowShr _ _ =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simp only [valAllSymBs, splitPendingByTy, h.1.1.1.1, ↓reduceIte, valSymShrLeaves, symRawShrBagOf, symRawShrTokBag]
      exact BI.sep_emp.mpr
    | _ => simp [SplitPendingArgOK] at h
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOK] at h

theorem outerMergeLoansVal_eq_of_splitOK {R : List RegionVar}
    {remTable : List ((SlotKey × DataTy) × DataVal)}
    {v : Val} {τ : Ty} {dv_v : DataVal} (h : SplitPendingArgOK R v τ = Bool.true) :
    outerMergeLoansVal remTable (splitPendingByTy R v τ).1 dv_v =
      outerMergeLoansVal remTable v dv_v := by
  induction v generalizing τ dv_v with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOK] at h <;> simp [splitPendingByTy]
  | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOK] at h; simp [splitPendingByTy]
  | sym _ _ => simp [splitPendingByTy]
  | symB _ _ =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩
    dsimp only [splitPendingByTy]
    split <;> simp [outerMergeLoansVal]
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, _⟩
    rw [splitPendingByTy_loanMut_fst.1]
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simp only [splitPendingByTy, h.1.1, ↓reduceIte, outerMergeLoansVal]
      exact ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      cases dv_v <;> simp [splitPendingByTy, outerMergeLoansVal]
      exact ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      cases dv_v <;> simp [splitPendingByTy, outerMergeLoansVal]
      exact ih h.2
    | _ => simp [SplitPendingArgOK] at h
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      cases dv_v <;> simp [splitPendingByTy, outerMergeLoansVal]
      exact ⟨ih₀ h.1, ih₁ h.2⟩
    | _ => simp [SplitPendingArgOK] at h
  | borrowShr _ _ =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at h
      simp only [splitPendingByTy, h.1.1.1.1, ↓reduceIte, outerMergeLoansVal]
    | _ => simp [SplitPendingArgOK] at h
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOK] at h

private theorem symShrLeaves_eq_nil_of_not_hasShrBorrows :
    ∀ {τ : Ty} {v : LLBC.Val} {dv : DataVal},
      τ.hasShrBorrows = Bool.false → symShrLeaves τ v dv = [] := by
  intro τ v dv hb
  induction τ generalizing v dv with
  | bool | int | unit | rawPtr _ | unsafeCell _ => simp [symShrLeaves]
  | refMut _ _ _ =>
    simp only [Ty.hasShrBorrows] at hb
    cases v <;> cases dv <;> simp [symShrLeaves, LLBCSharp.Ty.hasRef_eq_false_of_hasShrBorrows_false hb]
  | ref _ _ => simp [Ty.hasShrBorrows] at hb
  | adt s => simp [symShrLeaves]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at hb
    cases v <;> cases dv <;> simp [symShrLeaves]
    · simp [ih₀ hb.1, ih₁ hb.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.hasShrBorrows, Bool.or_eq_false_iff] at hb
    cases v <;> cases dv <;> simp [symShrLeaves]
    · exact ih₀ hb.1
    · exact ih₁ hb.2

private theorem fracMap_add_eq_empty_iff {f g : FracMap} :
    FracMap.add f g = FracMap.empty ↔ f = FracMap.empty ∧ g = FracMap.empty := by
  constructor
  · intro h
    constructor <;> funext ℓ <;> have hℓ := congrFun h ℓ
    · cases hf : f ℓ <;> cases hg : g ℓ <;> simp [FracMap.add_apply, FracMap.empty, hf, hg, optQpAdd] at hℓ <;> rfl
    · cases hf : f ℓ <;> cases hg : g ℓ <;> simp [FracMap.add_apply, FracMap.empty, hf, hg, optQpAdd] at hℓ <;> rfl
  · rintro ⟨rfl, rfl⟩; exact FracMap.empty_add _

private theorem symShrLeaves_nil_of_hasBorrows_false :
    ∀ {τ : Ty} {v : LLBC.Val} {dv : DataVal},
      τ.hasBorrows = Bool.false → symShrLeaves τ v dv = [] := by
  intro τ v dv hb
  induction τ generalizing v dv with
  | bool | int | unit | rawPtr _ | adt _ => simp [symShrLeaves]
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at hb
  | unsafeCell _ => simp [symShrLeaves]
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    cases v <;> cases dv <;> simp [symShrLeaves]
    · simp [ih₀ hb.1, ih₁ hb.2]
  | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    cases v <;> cases dv <;> simp [symShrLeaves]
    · exact ih₀ hb.1
    · exact ih₁ hb.2

theorem outerLoansMatch_sizeof {R : List RegionVar} {L : Loan → LLBC.Loan} {S_sym : SymCtx}
    {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList}
    (hm : OuterLoansMatch R L S_sym v τ v_tpl v_full shr_full) : v_full.sizeof = v_tpl.sizeof := by
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | symB _ _ _ _ _
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ => rfl
  | loanMut _ _ τ_llbc _ dv_r _ hsz hp =>
    rw [hp.sizeof_eq, ← hsz]; rfl
  | borrowMut _ _ _ _ _ _ _ _ _ _ => simp [LLBC.Val.sizeof]
  | left _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ ih => simp [LLBC.Val.sizeof, ih]
  | pair _ _ _ _ _ _ _ _ _ _ _ _ ih₀ ih₁ => simp [LLBC.Val.sizeof, ih₀, ih₁]

inductive SplitPendingValMatch (R : List RegionVar) (L : Loan → LLBC.Loan)
    (S : ShrCtx) (S_sym : SymCtx) : Val → Ty → LLBC.Val → DataVal → ShrList → FracMap → Prop where
  | bool (b : Bool) :
      SplitPendingValMatch R L S S_sym (.lit (.bool b)) .bool (.lit (.bool b)) (.lit (.bool b)) [] FracMap.empty
  | int (n : Int) :
      SplitPendingValMatch R L S S_sym (.lit (.int n)) .int (.lit (.int n)) (.lit (.int n)) [] FracMap.empty
  | unit :
      SplitPendingValMatch R L S S_sym (.lit .unit) .unit (.lit .unit) (.lit .unit) [] FracMap.empty
  | rawPtr (bi off : Nat) (τ_v τ : Ty) :
      SplitPendingValMatch R L S S_sym (.rawPtr bi off τ_v) (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off) [] FracMap.empty
  | sym (σ : SymId) (τ_s : Ty) (v_llbc : LLBC.Val) (dv : DataVal) :
      τ_s.hasBorrows = Bool.false → OwnPlainValTy τ_s v_llbc dv →
      SplitPendingValMatch R L S S_sym (.sym σ τ_s) τ_s v_llbc dv [] FracMap.empty
  | loanMut (ℓ_r : Loan) (τ_r : Ty) (τ_llbc : LLBC.Ty) (dv : DataVal) :
      LoanSplitTyOK R τ_r → τ_llbc.sizeof = τ_r.sizeof →
      SplitPendingValMatch R L S S_sym (.loanMut ℓ_r τ_r) τ_r (.loanMut (L ℓ_r) τ_llbc) dv [] FracMap.empty
  | borrowMut (ℓ_b : Loan) (ρ' : RegionVar) (w : Val) (τ' : Ty) (w_tpl : LLBC.Val) (dv : DataVal) :
      R.contains ρ' = Bool.true → τ'.hasBorrows = Bool.false →
      SplitPendingValMatch R L S S_sym w τ' w_tpl dv [] FracMap.empty →
      SplitPendingValMatch R L S S_sym (.borrowMut ℓ_b w) (.refMut ρ' τ') (.borrowMut (L ℓ_b) w_tpl) dv [] FracMap.empty
  | borrowShr (ℓ_s : Loan) (τ_v : Ty) (ρ' : RegionVar) (τ' : Ty)
      (q : PosFrac) (u_pl : LLBC.Val) (hv_s : DataVal) :
      R.contains ρ' = Bool.true → τ'.hasRef = Bool.false →
      S ℓ_s = some (u_pl, hv_s) → SymTyMatchesShr τ' u_pl hv_s → u_pl.sizeof = τ'.sizeof →
      SplitPendingValMatch R L S S_sym (.borrowShr ℓ_s τ_v) (.ref ρ' τ')
        (.borrowShr (L ℓ_s)) hv_s [(L ℓ_s, q, u_pl)] (FracMap.single ℓ_s q.toShrFrac)
  | symB (σ : SymId) (τ_s : Ty) (r : SymReal) (dv : DataVal) :
      S_sym σ = some r → (τ_s.containsAnyRegion R = Bool.true ∨ τ_s.hasShrBorrows = Bool.false) →
      SymTyMatchesOwn τ_s r.lv dv → SymShrTokMatch r.shrOrig (symShrLeaves τ_s r.lv dv) →
      SplitPendingValMatch R L S S_sym (.symB σ τ_s) τ_s r.lv dv
        (if τ_s.containsAnyRegion R then r.shrOrig else []) FracMap.empty
  | left (w : Val) (τ₁_v τ₀ τ₁ : Ty) (w_tpl : LLBC.Val) (τ₁_llbc : LLBC.Ty) (dv₀ : DataVal)
      (shr : ShrList) (fb : FracMap) :
      τ₁_llbc.sizeof = τ₁.sizeof → SplitPendingValMatch R L S S_sym w τ₀ w_tpl dv₀ shr fb →
      SplitPendingValMatch R L S S_sym (.left w τ₁_v) (.sum τ₀ τ₁) (.left w_tpl τ₁_llbc) (.inl dv₀) shr fb
  | right (w : Val) (τ₀_v τ₀ τ₁ : Ty) (w_tpl : LLBC.Val) (τ₀_llbc : LLBC.Ty) (dv₁ : DataVal)
      (shr : ShrList) (fb : FracMap) :
      τ₀_llbc.sizeof = τ₀.sizeof → SplitPendingValMatch R L S S_sym w τ₁ w_tpl dv₁ shr fb →
      SplitPendingValMatch R L S S_sym (.right w τ₀_v) (.sum τ₀ τ₁) (.right w_tpl τ₀_llbc) (.inr dv₁) shr fb
  | pair (v₀ v₁ : Val) (τ₀ τ₁ : Ty) (v₀_tpl v₁_tpl : LLBC.Val) (dv₀ dv₁ : DataVal)
      (shr₀ shr₁ : ShrList) (fb₀ fb₁ : FracMap) :
      SplitPendingValMatch R L S S_sym v₀ τ₀ v₀_tpl dv₀ shr₀ fb₀ →
      SplitPendingValMatch R L S S_sym v₁ τ₁ v₁_tpl dv₁ shr₁ fb₁ →
      SplitPendingValMatch R L S S_sym (.pair v₀ v₁) (.pair τ₀ τ₁)
        (.pair v₀_tpl v₁_tpl) (.pair dv₀ dv₁) (shr₀ ++ shr₁) (FracMap.add fb₀ fb₁)

theorem splitPendingValMatch_hasBorrows_false {R : List RegionVar} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {w : Val} {τ : Ty} {w_tpl : LLBC.Val} {dv : DataVal}
    {shr : ShrList} {fb : FracMap}
    (hm : SplitPendingValMatch R L S S_sym w τ w_tpl dv shr fb)
    (hb : τ.hasBorrows = Bool.false) :
    shr = [] ∧ fb = FracMap.empty := by
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | loanMut _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | borrowMut _ _ _ _ _ _ _ _ _ _ | borrowShr _ _ _ _ _ _ _ _ _ _ _ _ => simp [Ty.hasBorrows] at hb
  | symB _ τ_s _ _ _ _ _ _ =>
    simp [ty_containsAnyRegion_false_of_hasBorrows_false hb]
  | left _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    exact ih hb.1
  | right _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    exact ih hb.2
  | pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    obtain ⟨hs0, hf0⟩ := ih₀ hb.1
    obtain ⟨hs1, hf1⟩ := ih₁ hb.2
    subst hs0 hf0 hs1 hf1
    exact ⟨rfl, FracMap.empty_add _⟩

theorem splitPendingValMatch_fb_eq_empty_of_noShrPipeSymB {R : List RegionVar} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv : DataVal}
    {shr : ShrList} {fb : FracMap}
    (hm : SplitPendingValMatch R L S S_sym v τ v_tpl dv shr fb)
    (hno : noShrPipeSymB R v = Bool.true) :
    fb = FracMap.empty := by
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | loanMut _ _ _ _ _ _
  | borrowMut _ _ _ _ _ _ _ _ _ _ | symB _ _ _ _ _ _ _ _ => rfl
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ _ => simp [noShrPipeSymB] at hno
  | left _ _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hno
  | pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₀ ih₁ =>
    simp only [noShrPipeSymB, Bool.and_eq_true] at hno
    rw [ih₀ hno.1, ih₁ hno.2, FracMap.empty_add]

theorem splitPendingValMatch_fb_isSome {R : List RegionVar} {L : Loan → LLBC.Loan}
    {S : ShrCtx} {S_sym : SymCtx} {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv : DataVal}
    {shr : ShrList} {fb : FracMap}
    (hm : SplitPendingValMatch R L S S_sym v τ v_tpl dv shr fb) :
    ∀ ℓ', (fb ℓ').isSome = (splitPendingByTy R v τ).2.1.any (Val.containsTopBorrowShrRes ℓ') := by
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ =>
    intro ℓ'; simp [splitPendingByTy, FracMap.empty]
  | loanMut _ _ _ _ _ _ =>
    intro ℓ'; rw [splitPendingByTy_loanMut_fst.2]; simp [FracMap.empty]
  | borrowMut _ _ _ _ _ _ hmem _ _ _ =>
    intro ℓ'; simp only [splitPendingByTy, hmem, ↓reduceIte, FracMap.empty, Option.isSome_none,
      List.any_cons, List.any_nil, Val.containsTopBorrowShrRes, Bool.or_false]
  | borrowShr ℓ_s τ_v ρ' τ' q _ _ hmem _ _ _ _ =>
    intro ℓ'; simp only [splitPendingByTy, hmem, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false,
      Val.containsTopBorrowShrRes, FracMap.single_apply]
    by_cases h : ℓ' = ℓ_s
    · subst h; simp
    · have h1 : (ℓ' == ℓ_s) = Bool.false := beq_false_of_ne h
      have h2 : (ℓ_s == ℓ') = Bool.false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2]
  | symB _ _ _ _ _ _ _ _ =>
    intro ℓ'; dsimp only [splitPendingByTy]; split <;> simp [FracMap.empty]
  | left _ _ _ _ _ _ _ _ _ _ _ ih | right _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro ℓ'; simpa [splitPendingByTy] using ih ℓ'
  | pair _ _ _ _ _ _ _ _ _ _ fb₀ fb₁ _ _ ih₀ ih₁ =>
    intro ℓ'
    simp only [splitPendingByTy, List.any_append, ← ih₀ ℓ', ← ih₁ ℓ', FracMap.add_apply]
    cases fb₀ ℓ' <;> cases fb₁ ℓ' <;> simp [optQpAdd]

theorem ownValLoanFrac_splitPending_match {S : ShrCtx} {S_sym : SymCtx} {ρ_e : DataEnv}
    {R : List RegionVar} {fb fl : FracMap} {v : Val} {τ : Ty} {v_llbc : LLBC.Val} {dv : DataVal}
    (hsplit : SplitPendingArgOK R v τ = Bool.true)
    (hshr : ∀ ℓ_s, v.containsBorrowShrRes ℓ_s = Bool.true →
      ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
        EqUpToRegions w_shr.ty τ_ref ∧
        v.badBorrowShrResTy ℓ_s τ_ref = 0 ∧
        S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
        ValMatchesLLBCShr L S ρ_e w_shr u_pl hv_s S_sym) :
    OwnValLoanFrac (GF := GF) γt L S ρ_e fb fl v v_llbc dv S_sym -∗
      symRawShrBagOf γt S_sym (valAllSymBs v) -∗
      ∃ shr_full,
        ⌜fl = FracMap.empty ∧
         SplitPendingValMatch R L S S_sym v τ v_llbc dv shr_full fb⌝ ∗
        symRawShrBagOf γt S_sym (valAllSymBs (splitPendingByTy R v τ).1) ∗
        symRawShrTokBag γt shr_full := by
  induction v generalizing fb fl τ v_llbc dv with
  | lit l =>
    cases l <;> cases τ <;> simp [SplitPendingArgOK] at hsplit
    all_goals
      dsimp only [OwnValLoanFrac]
      iintro ⟨%h1, %h2, %hfb, %hfl⟩ Hsb
      subst h1 h2 hfb
      iexists []
      isplitl []
      · ipureintro; exact ⟨hfl, by constructor⟩
      · simp only [splitPendingByTy, valAllSymBs, symRawShrTokBag]
        isplitl [Hsb]; · iexact Hsb
        · ipureintro; trivial
  | rawPtr bi off τ_v =>
    cases τ <;> simp [SplitPendingArgOK] at hsplit
    dsimp only [OwnValLoanFrac]; iintro ⟨%h1, %h2, %hfb, %hfl⟩ Hsb; subst h1 h2 hfb
    iexists []
    isplitl []; · ipureintro; exact ⟨hfl, .rawPtr bi off _ _⟩
    simp only [splitPendingByTy, valAllSymBs, symRawShrTokBag]
    isplitl [Hsb]; · iexact Hsb
    · ipureintro; trivial
  | sym σ τ_s =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, hb⟩
    dsimp only [OwnValLoanFrac]; iintro ⟨_, %hp, _, %hfb, %hfl⟩ Hsb; subst hfb
    iexists []
    isplitl []; · ipureintro; exact ⟨hfl, .sym σ τ_s v_llbc dv hb hp⟩
    simp only [splitPendingByTy, valAllSymBs, symRawShrTokBag]
    isplitl [Hsb]; · iexact Hsb
    · ipureintro; trivial
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, hb⟩
    dsimp only [OwnValLoanFrac]; iintro ⟨%τ_llbc, %h1, %hsz, %hfb, %hfl⟩ Hsb; subst h1 hfb
    iexists []
    isplitl []; · ipureintro; exact ⟨hfl, .loanMut ℓ_r τ_r τ_llbc dv (loanSplitTyOK_of_bool hb) hsz⟩
    rw [splitPendingByTy_loanMut_fst.1]
    simp only [valAllSymBs, symRawShrTokBag]
    isplitl [Hsb]; · iexact Hsb
    · ipureintro; trivial
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
      rcases hsplit with ⟨⟨hmem, hbt⟩, hsub⟩
      dsimp only [OwnValLoanFrac, valAllSymBs]
      iintro ⟨%w_llbc, %h1, Hw⟩ Hsb; subst h1
      have hshr_w : ∀ ℓ_s, w.containsBorrowShrRes ℓ_s = Bool.true →
          ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
            EqUpToRegions w_shr.ty τ_ref ∧
            w.badBorrowShrResTy ℓ_s τ_ref = 0 ∧
            S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ_e w_shr u_pl hv_s S_sym := fun ℓ_s hc => hshr ℓ_s hc
      icases (ih hsub hshr_w) $$ Hw Hsb with ⟨%shr_w, ⟨%hfl, %hm⟩, Hsb_out, Htok⟩
      obtain ⟨hshr_nil, hfb_emp⟩ := splitPendingValMatch_hasBorrows_false hm hbt
      subst hshr_nil hfb_emp
      iexists []
      isplitl []; · ipureintro; exact ⟨hfl, .borrowMut ℓ_b ρ' w τ' w_llbc dv hmem hbt hm⟩
      simp only [splitPendingByTy, hmem, ↓reduceIte]
      iframe Hsb_out Htok
    | _ => simp [SplitPendingArgOK] at hsplit
  | borrowShr ℓ_s τ_v =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true, Bool.not_eq_true'] at hsplit
      rcases hsplit with ⟨⟨⟨⟨hmem, hdec⟩, htop⟩, hflat⟩, hnr⟩
      have heq_v : EqUpToRegions τ_v τ' := of_decide_eq_true hdec
      dsimp only [OwnValLoanFrac, valAllSymBs]
      iintro ⟨%q, %a_pl, %u_pl, %hv_s, ⟨%hv_eq, %hS_eq, %hdv_eq, %hfb_eq, %hfl_eq⟩, Hshr, #Haddr⟩ Hsb
      subst hv_eq hdv_eq hfb_eq
      obtain ⟨w_shr, τ_ref, u_pl', hv_s', hcan, heq_w, hbad, hS', hnoshr, hval⟩ :=
        hshr ℓ_s (by simp [Val.containsBorrowShrRes])
      rw [hS_eq] at hS'; cases hS'
      have heq_vref : EqUpToRegions τ_v τ_ref := by
        simp only [Val.badBorrowShrResTy, beq_self_eq_true, Bool.true_and] at hbad
        cases hd : decide (EqUpToRegions τ_v τ_ref) with
        | true => exact of_decide_eq_true hd
        | false => simp [hd] at hbad
      have heq_w' : EqUpToRegions w_shr.ty τ' :=
        heq_w.trans (heq_vref.symm.trans heq_v)
      obtain ⟨hsym_shr, hsz_shr⟩ :=
        symTyMatchesShr_of_valMatchesLLBCShr_sp hcan htop hflat hnr heq_w' hnoshr hval
      have hhref : τ'.hasRef = Bool.false := ty_hasRef_eq_false_of_hasTopRef_false_flatMut htop hflat
      iexists [(L ℓ_s, q, u_pl)]
      isplitl []
      · ipureintro
        exact ⟨hfl_eq, .borrowShr ℓ_s τ_v ρ' τ' q u_pl dv hmem hhref hS_eq hsym_shr hsz_shr⟩
      simp only [splitPendingByTy, hmem, ↓reduceIte, valAllSymBs, symRawShrTokBag, symRawShrTok]
      isplitl [Hsb]
      · iexact Hsb
      · isplitr []; · iexists a_pl; iframe Hshr Haddr
        · ipureintro; trivial
    | _ => simp [SplitPendingArgOK] at hsplit
  | symB σ τ_s =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hsplit
    rcases hsplit with ⟨rfl, hc⟩
    dsimp only [OwnValLoanFrac, valAllSymBs]
    iintro ⟨%shrOrig, _, %hS, %hm, %htok, _, %hfb, %hfl⟩ Hsb
    subst hfb
    dsimp only [splitPendingByTy]
    by_cases hcon : τ_s.containsAnyRegion R = Bool.true
    · irevert Hsb
      simp only [hcon, ↓reduceIte, valAllSymBs, symRawShrBagOf, hS, SymReal.shrOrig]
      iintro ⟨Htok, _⟩
      iexists shrOrig
      isplitl []
      · ipureintro
        have hm' := SplitPendingValMatch.symB (R := R) (L := L) (S := S) σ τ_s (.owned v_llbc shrOrig) dv hS hc hm htok
        exact ⟨hfl, by simpa [hcon] using hm'⟩
      · isplitl []; · ipureintro; trivial
        · iexact Htok
    · simp only [hcon, Bool.false_eq_true, ↓reduceIte, valAllSymBs]
      iexists []
      isplitl []
      · ipureintro
        have hm' := SplitPendingValMatch.symB (R := R) (L := L) (S := S) σ τ_s (.owned v_llbc shrOrig) dv hS hc hm htok
        exact ⟨hfl, by simpa [hcon] using hm'⟩
      · dsimp only [symRawShrTokBag]
        isplitl [Hsb]; · iexact Hsb
        · ipureintro; trivial
  | left w τ₁_v ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
      dsimp only [OwnValLoanFrac, valAllSymBs, splitPendingByTy]
      iintro ⟨%w_llbc, %τ₁_llbc, %dv₀, %hp, Hw⟩ Hsb
      rcases hp with ⟨rfl, hsz, rfl⟩
      have hshr_w : ∀ ℓ_s, w.containsBorrowShrRes ℓ_s = Bool.true →
          ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
            EqUpToRegions w_shr.ty τ_ref ∧
            w.badBorrowShrResTy ℓ_s τ_ref = 0 ∧
            S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ_e w_shr u_pl hv_s S_sym := fun ℓ_s hc => hshr ℓ_s hc
      icases (ih hsplit.2 hshr_w) $$ Hw Hsb with ⟨%shr_w, ⟨%hfl, %hm⟩, Hsb_out, Htok⟩
      iexists shr_w
      isplitl []; · ipureintro; exact ⟨hfl, .left w τ₁_v τ₀ τ₁ w_llbc τ₁_llbc dv₀ shr_w fb (hsz.trans hsplit.1) hm⟩
      iframe Hsb_out Htok
    | _ => simp [SplitPendingArgOK] at hsplit
  | right w τ₀_v ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
      dsimp only [OwnValLoanFrac, valAllSymBs, splitPendingByTy]
      iintro ⟨%w_llbc, %τ₀_llbc, %dv₁, %hp, Hw⟩ Hsb
      rcases hp with ⟨rfl, hsz, rfl⟩
      have hshr_w : ∀ ℓ_s, w.containsBorrowShrRes ℓ_s = Bool.true →
          ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
            EqUpToRegions w_shr.ty τ_ref ∧
            w.badBorrowShrResTy ℓ_s τ_ref = 0 ∧
            S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ_e w_shr u_pl hv_s S_sym := fun ℓ_s hc => hshr ℓ_s hc
      icases (ih hsplit.2 hshr_w) $$ Hw Hsb with ⟨%shr_w, ⟨%hfl, %hm⟩, Hsb_out, Htok⟩
      iexists shr_w
      isplitl []; · ipureintro; exact ⟨hfl, .right w τ₀_v τ₀ τ₁ w_llbc τ₀_llbc dv₁ shr_w fb (hsz.trans hsplit.1) hm⟩
      iframe Hsb_out Htok
    | _ => simp [SplitPendingArgOK] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      dsimp only [OwnValLoanFrac, valAllSymBs, splitPendingByTy]
      iintro ⟨%v₀_llbc, %v₁_llbc, %dv₀, %dv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, Hv₀, Hv₁⟩ Hsb
      rcases hp with ⟨rfl, rfl, rfl, rfl⟩
      icases (symRawShrBagOf_append (valAllSymBs v₀) (valAllSymBs v₁)).mp $$ Hsb with ⟨Hsb₀, Hsb₁⟩
      have hshr₀ : ∀ ℓ_s, v₀.containsBorrowShrRes ℓ_s = Bool.true →
          ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
            EqUpToRegions w_shr.ty τ_ref ∧
            v₀.badBorrowShrResTy ℓ_s τ_ref = 0 ∧
            S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ_e w_shr u_pl hv_s S_sym := fun ℓ_s hc => by
        obtain ⟨ws, τr, up, hs, hc1, hc2, hbad, hc4, hc5, hc6⟩ := hshr ℓ_s (by simp [Val.containsBorrowShrRes, hc])
        simp only [Val.badBorrowShrResTy] at hbad
        exact ⟨ws, τr, up, hs, hc1, hc2, by omega, hc4, hc5, hc6⟩
      have hshr₁ : ∀ ℓ_s, v₁.containsBorrowShrRes ℓ_s = Bool.true →
          ∃ w_shr τ_ref u_pl hv_s, w_shr.canTakeImmBor = Bool.true ∧
            EqUpToRegions w_shr.ty τ_ref ∧
            v₁.badBorrowShrResTy ℓ_s τ_ref = 0 ∧
            S ℓ_s = some (u_pl, hv_s) ∧ u_pl.hasNoLoanShr = Bool.true ∧
            ValMatchesLLBCShr L S ρ_e w_shr u_pl hv_s S_sym := fun ℓ_s hc => by
        obtain ⟨ws, τr, up, hs, hc1, hc2, hbad, hc4, hc5, hc6⟩ := hshr ℓ_s (by simp [Val.containsBorrowShrRes, hc])
        simp only [Val.badBorrowShrResTy] at hbad
        exact ⟨ws, τr, up, hs, hc1, hc2, by omega, hc4, hc5, hc6⟩
      icases (ih₀ hsplit.1 hshr₀) $$ Hv₀ Hsb₀ with ⟨%shr₀, ⟨%hfl0, %hm0⟩, Hsb_out0, Htok0⟩
      icases (ih₁ hsplit.2 hshr₁) $$ Hv₁ Hsb₁ with ⟨%shr₁, ⟨%hfl1, %hm1⟩, Hsb_out1, Htok1⟩
      subst hfl0 hfl1
      iexists (shr₀ ++ shr₁)
      isplitl []
      · ipureintro
        exact ⟨FracMap.empty_add _, .pair v₀ v₁ τ₀ τ₁ v₀_llbc v₁_llbc dv₀ dv₁ shr₀ shr₁ fb₀ fb₁ hm0 hm1⟩
      isplitl [Hsb_out0 Hsb_out1]
      · iapply (symRawShrBagOf_append _ _).mpr; iframe Hsb_out0 Hsb_out1
      · iapply (symRawShrTokBag_append γt shr₀ shr₁).mpr; iframe Htok0 Htok1
    | _ => simp [SplitPendingArgOK] at hsplit
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOK] at hsplit

def LoanSlotLookupMatch (remTable : List ((SlotKey × DataTy) × DataVal)) :
    List (Loan × Ty) → List DataVal → Prop
  | [], [] => True
  | (ℓ, τ) :: ls, dv :: dvs =>
      lookupSlotDataVal remTable (.loan ℓ, eraseTyData τ) = dv ∧ LoanSlotLookupMatch remTable ls dvs
  | _, _ => False

private theorem absMutLoanInputsNested_split_outer {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} :
    ∀ {L₁ L₂ : List (Loan × Ty)} {hvs₁ hvs₂ : List DataVal} {nestedIns : List (LLBC.Val × ShrList)},
      L₁.length = hvs₁.length →
      absMutLoanInputsNested (GF := GF) γt L (L₁ ++ L₂) (hvs₁ ++ hvs₂) nestedIns ⊢
        ∃ nested₁ nested₂, ⌜nestedIns = nested₁ ++ nested₂ ∧
            nested₁.length = (L₁.filter (fun p => isNestedMutSlot p.2)).length⌝ ∗
          absMutLoanInputsNested γt L L₁ hvs₁ nested₁ ∗
          absMutLoanInputsNested γt L L₂ hvs₂ nested₂
  | [], _, [], _, nestedIns, _ => by
    dsimp only [List.nil_append, absMutLoanInputsNested]
    iintro H; iexists [], nestedIns
    isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
    isplitl []; · dsimp only [absMutLoanInputsNested]; exact .rfl
    · iexact H
  | [], _, _ :: _, _, _, h => by simp at h
  | _ :: _, _, [], _, _, h => by simp at h
  | (ℓ₁, τ₁) :: L₁, L₂, hv₁ :: hvs₁, hvs₂, nestedIns, hlen => by
    have hlen' : L₁.length = hvs₁.length := Nat.succ.inj hlen
    dsimp only [List.cons_append, absMutLoanInputsNested]
    by_cases hnest : isNestedMutSlot τ₁ = Bool.true
    · simp only [hnest, ↓reduceIte]
      cases nestedIns with
      | nil => iintro Hfalse; iexfalso; iexact Hfalse
      | cons hd rest =>
        rcases hd with ⟨v_gb, shr_gb⟩
        iintro ⟨Hhead, Hrest⟩
        icases absMutLoanInputsNested_split_outer (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hlen' $$ Hrest with
          ⟨%n₁, %n₂, ⟨%hn_eq, %hn_len⟩, H₁, H₂⟩
        iexists ((v_gb, shr_gb) :: n₁), n₂
        isplitl []; · ipureintro; exact ⟨congrArg ((v_gb, shr_gb) :: ·) hn_eq, by simp [hnest, hn_len]⟩
        isplitl [Hhead H₁]
        · isplitl [Hhead]; · iexact Hhead
          · iexact H₁
        · iexact H₂
    · have hnf : isNestedMutSlot τ₁ = Bool.false := Bool.eq_false_iff.mpr hnest
      simp only [hnf, Bool.false_eq_true, ↓reduceIte]
      iintro ⟨Hhead, Hrest⟩
      icases absMutLoanInputsNested_split_outer (L₁ := L₁) (L₂ := L₂) (hvs₁ := hvs₁) (hvs₂ := hvs₂) hlen' $$ Hrest with
        ⟨%n₁, %n₂, ⟨%hn_eq, %hn_len⟩, H₁, H₂⟩
      iexists n₁, n₂
      isplitl []; · ipureintro; exact ⟨hn_eq, by simp [hnest, hn_len]⟩
      isplitl [Hhead H₁]
      · isplitl [Hhead]; · iexact Hhead
        · iexact H₁
      · iexact H₂

/-- Collect `(ℓ_r, τ_r, v_full)` triples for Case-B `.loanMut` leaves in `v` matched with `v_full`. -/
def outerNestedLoanVals (R : List RegionVar) : Val → Ty → LLBC.Val → List (Loan × Ty × LLBC.Val)
  | .loanMut ℓ_r τ_r, .refMut ρ' _, v_full =>
      if R.contains ρ' && τ_r.containsAnyRegion R then [(ℓ_r, τ_r, v_full)] else []
  | .left w _, .sum τ₀ _, .left w_full _ => outerNestedLoanVals R w τ₀ w_full
  | .right w _, .sum _ τ₁, .right w_full _ => outerNestedLoanVals R w τ₁ w_full
  | .pair v₀ v₁, .pair τ₀ τ₁, .pair v₀_f v₁_f =>
      outerNestedLoanVals R v₀ τ₀ v₀_f ++ outerNestedLoanVals R v₁ τ₁ v₁_f
  | _, _, _ => []

theorem outerNestedLoanVals_eq_nil_of_hasBorrows_false {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_full : LLBC.Val},
      τ.hasBorrows = Bool.false → outerNestedLoanVals R v τ v_full = []
  | .loanMut _ _, τ, _, hb => by
    cases τ <;> simp [Ty.hasBorrows] at hb <;> simp [outerNestedLoanVals]
  | .left w _, τ, v_full, hb => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      cases v_full <;> simp [outerNestedLoanVals]
      · exact outerNestedLoanVals_eq_nil_of_hasBorrows_false hb.1
    | _ => simp [outerNestedLoanVals]
  | .right w _, τ, v_full, hb => by
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      cases v_full <;> simp [outerNestedLoanVals]
      · exact outerNestedLoanVals_eq_nil_of_hasBorrows_false hb.2
    | _ => simp [outerNestedLoanVals]
  | .pair v₀ v₁, τ, v_full, hb => by
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      cases v_full <;> simp [outerNestedLoanVals]
      · exact ⟨outerNestedLoanVals_eq_nil_of_hasBorrows_false hb.1,
          outerNestedLoanVals_eq_nil_of_hasBorrows_false hb.2⟩
    | _ => simp [outerNestedLoanVals]
  | .lit _, τ, _, _ | .rawPtr _ _ _, τ, _, _ | .bot _, τ, _, _ | .sym _ _, τ, _, _
  | .borrowMut _ _, τ, _, _ | .loanShr _ _, τ, _, _ | .borrowShr _ _, τ, _, _
  | .borrowRes _ _, τ, _, _ | .symB _ _, τ, _, _ | .ignored _, τ, _, _ => by
    cases τ <;> simp [outerNestedLoanVals]

private theorem absMutLoanInputsNested_nil_iff_nested_nil {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan}
    {nestedIns : List (LLBC.Val × ShrList)} :
    absMutLoanInputsNested (GF := GF) γt L [] [] nestedIns ⊢ ⌜nestedIns = []⌝ := by
  cases nestedIns with
  | nil => iintro _; ipureintro; rfl
  | cons _ _ => dsimp only [absMutLoanInputsNested]; iintro Hfalse; iexfalso; iexact Hfalse

theorem loanSlotLookupMatch_append {remTable : List ((SlotKey × DataTy) × DataVal)}
    {ls₀ ls₁ : List (Loan × Ty)} {ins : List DataVal}
    (h : LoanSlotLookupMatch remTable (ls₀ ++ ls₁) ins) :
    (ins.take ls₀.length).length = ls₀.length ∧
    LoanSlotLookupMatch remTable ls₀ (ins.take ls₀.length) ∧
    LoanSlotLookupMatch remTable ls₁ (ins.drop ls₀.length) := by
  induction ls₀ generalizing ins with
  | nil => exact ⟨rfl, trivial, h⟩
  | cons p ps ih =>
    cases ins with
    | nil => cases h
    | cons dv dvs =>
      obtain ⟨hl, ht0, ht1⟩ := ih h.2
      exact ⟨by simp [hl], ⟨h.1, ht0⟩, ht1⟩

private theorem plug_outerLoans_aux {R : List RegionVar} {S : ShrCtx} {S_sym : SymCtx}
    {remTable : List ((SlotKey × DataTy) × DataVal)}
    {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv_v : DataVal} {shr_full : ShrList} {fb : FracMap}
    {a? : Option PL.Addr}
    {ins : List DataVal} {nestedIns : List (LLBC.Val × ShrList)}
    (hsplit : SplitPendingArgOK R v τ = Bool.true)
    (hm : SplitPendingValMatch R L S S_sym v τ v_tpl dv_v shr_full fb)
    (hlook : LoanSlotLookupMatch remTable (activeLoanMutTys (splitPendingByTy R v τ).1) ins) :
    LLBC.Iris.ownValCellsOpt (GF := GF) γt a? v_tpl -∗
      symRawShrTokBag γt shr_full -∗
      absMutLoanInputsNested γt L (activeLoanMutTys (splitPendingByTy R v τ).1) ins nestedIns -∗
      ∃ v_full,
        ⌜v_full.sizeof = v_tpl.sizeof ∧
         OuterLoansMatch R L S_sym v τ v_tpl v_full shr_full ∧
         SymTyMatchesOwn τ v_full (outerMergeLoansVal remTable (splitPendingByTy R v τ).1 dv_v) ∧
         SymShrTokMatch shr_full
           (symShrLeaves τ v_full (outerMergeLoansVal remTable (splitPendingByTy R v τ).1 dv_v)) ∧
         nestedIns = (outerNestedLoanVals R v τ v_full).map (fun q => (q.2.2, []))⌝ ∗
        LLBC.Iris.ownValCellsOpt (GF := GF) γt a? v_full ∗
        symRawShrTokBag γt shr_full := by
  induction hm generalizing a? ins nestedIns with
  | bool b =>
    dsimp only [splitPendingByTy, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists (.lit (.bool b))
      isplitl []; · ipureintro; exact ⟨rfl, .bool b, .bool b, by simp [symShrLeaves], rfl⟩
      iframe Hc Hshr
  | int n =>
    dsimp only [splitPendingByTy, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists (.lit (.int n))
      isplitl []; · ipureintro; exact ⟨rfl, .int n, .int n, by simp [symShrLeaves], rfl⟩
      iframe Hc Hshr
  | unit =>
    dsimp only [splitPendingByTy, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists (.lit .unit)
      isplitl []; · ipureintro; exact ⟨rfl, .unit, .unit, by simp [symShrLeaves], rfl⟩
      iframe Hc Hshr
  | rawPtr bi off τ_v τ =>
    dsimp only [splitPendingByTy, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists (.rawPtr bi off)
      isplitl []; · ipureintro; exact ⟨rfl, .rawPtr bi off τ_v τ, .rawPtr bi off τ, by simp [symShrLeaves], rfl⟩
      iframe Hc Hshr
  | sym σ τ_s v_llbc dv hb hp =>
    dsimp only [splitPendingByTy, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists v_llbc
      isplitl []
      · ipureintro
        exact ⟨rfl, .sym σ τ_s v_llbc dv hb hp, .of_ownPlainValTy hp,
          by simp [symShrLeaves_nil_of_hasBorrows_false hb], rfl⟩
      iframe Hc Hshr
  | loanMut ℓ_r τ_r τ_llbc dv hok hsz =>
    rw [splitPendingByTy_loanMut_fst.1] at hlook ⊢
    cases ins with
    | nil => cases hlook
    | cons dv_r ins' =>
      cases ins' with
      | cons _ _ => cases hlook.2
      | nil =>
        rcases hok with hb | ⟨ρ', τ', rfl, hmem, hb_true, hflat, hnoref⟩
        · have hne_nest : isNestedMutSlot τ_r = Bool.false := by simp [isNestedMutSlot, hb]
          simp only [activeLoanMutTys, absMutLoanInputsNested, hne_nest, Bool.false_eq_true, ↓reduceIte,
            outerMergeLoansVal]
          iintro Hc Hshr ⟨⟨%v_r, Hmut, %hp⟩, Hin_rest⟩
          icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin_rest with %hn_nil
          subst hn_nil
          ihave Hc' : LLBC.Iris.ownValCellsOpt (GF := GF) γt a? v_r $$ [Hc Hmut]
          · iapply LLBC.Iris.ownValCellsOpt_loanMut_to_val; iframe Hc Hmut
          iexists v_r
          isplitl []
          · ipureintro
            have heq_dv : lookupSlotDataVal remTable (.loan ℓ_r, eraseTyData τ_r) = dv_r := hlook.1
            rw [heq_dv]
            have hnv : outerNestedLoanVals R (.loanMut ℓ_r τ_r) τ_r v_r = [] := by
              cases τ_r <;> simp [Ty.hasBorrows] at hb <;> simp [outerNestedLoanVals]
            refine ⟨?_, .loanMut ℓ_r τ_r τ_llbc v_r dv_r (.inl hb) hsz (.of_ownPlainValTy hp),
              .of_ownPlainValTy hp,
              by simp [symShrLeaves_nil_of_hasBorrows_false hb], by simp [hnv]⟩
            rw [(SymTyMatchesOwn.of_ownPlainValTy hp).sizeof_eq, ← hsz]; rfl
          iframe Hc' Hshr
        · have hnest : isNestedMutSlot (.refMut ρ' τ') = Bool.true := by
            simp only [isNestedMutSlot]; rw [hb_true, Ty.flatMut_imp_nestedMutShapeOk hflat]
          simp only [activeLoanMutTys, absMutLoanInputsNested, hnest, ↓reduceIte,
            outerMergeLoansVal]
          cases nestedIns with
          | nil => iintro _ _ Hfalse; iexfalso; iexact Hfalse
          | cons hd nested_tl =>
            rcases hd with ⟨v_gb, shr_gb⟩
            iintro Hc Hshr ⟨⟨Hmut, Hshr_gb, %hm_ty, %hm_tok⟩, Hin_rest⟩
            icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin_rest with %hn_nil
            subst hn_nil
            have hτ'_nb : τ'.hasBorrows = Bool.false := by
              simp only [Ty.flatMut, Bool.not_eq_true'] at hflat; exact hflat
            have hshr_nil : symShrLeaves (.refMut ρ' τ') v_gb dv_r = [] := by
              cases v_gb <;> simp [symShrLeaves, symShrLeaves_nil_of_hasBorrows_false hτ'_nb]
            rw [hshr_nil, SymShrTokMatch.nil_iff] at hm_tok
            subst hm_tok
            ihave Hc' : LLBC.Iris.ownValCellsOpt (GF := GF) γt a? v_gb $$ [Hc Hmut]
            · iapply LLBC.Iris.ownValCellsOpt_loanMut_to_val; iframe Hc Hmut
            iexists v_gb
            isplitl []
            · ipureintro
              have heq_dv : lookupSlotDataVal remTable (.loan ℓ_r, eraseTyData (.refMut ρ' τ')) = dv_r := hlook.1
              rw [heq_dv]
              have hmem' : ρ' ∈ R := List.contains_iff_mem.mp hmem
              have hreg : (Ty.refMut ρ' τ').containsAnyRegion R = Bool.true := by
                simp only [Ty.containsAnyRegion, List.any_eq_true]
                exact ⟨ρ', hmem', by simp [Ty.containsRegion]⟩
              have hnv : outerNestedLoanVals R (.loanMut ℓ_r (.refMut ρ' τ')) (.refMut ρ' τ') v_gb =
                  [(ℓ_r, .refMut ρ' τ', v_gb)] := by
                simp [outerNestedLoanVals, hreg, hmem']
              refine ⟨?_, .loanMut ℓ_r (.refMut ρ' τ') τ_llbc v_gb dv_r
                (.inr ⟨ρ', τ', rfl, hmem, hb_true, hflat, hnoref⟩) hsz hm_ty, hm_ty,
                by simp [hshr_nil], by simp [hnv]⟩
              rw [hm_ty.sizeof_eq, ← hsz]; rfl
            iframe Hc' Hshr
  | borrowMut ℓ_b ρ' w τ' w_tpl dv hmem hbt hm_w ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    simp only [splitPendingByTy, hmem, ↓reduceIte] at hlook ⊢
    cases a? with
    | none =>
      simp only [LLBC.Iris.ownValCellsOpt_none, LLBC.Iris.ownValCellsNoAddr]
      iintro ⟨%a', Ha', Hw⟩ Hshr Hin
      ihave Hw_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some a') w_tpl $$ [Hw]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hw
      icases (ih (a? := some a') (nestedIns := nestedIns) hsplit.2 hlook) $$ Hw_opt Hshr Hin with
        ⟨%w_full, ⟨%_, %hm_o, %hm_ty, %_, %hn_eq⟩, Hw', Hshr'⟩
      have hnv : outerNestedLoanVals R w τ' w_full = [] :=
        outerNestedLoanVals_eq_nil_of_hasBorrows_false hbt
      rw [hnv, List.map_nil] at hn_eq
      iexists (.borrowMut (L ℓ_b) w_full)
      isplitl []
      · ipureintro
        exact ⟨rfl, .borrowMut ℓ_b ρ' w τ' w_tpl w_full hmem hbt hm_o,
          .refMut hm_ty.isLLBC hm_ty.hasOuterLoan_false hm_ty.hasNoLoanShr
            hm_ty.sizeof_eq hm_ty.valHasType (fun _ => hm_ty.to_ownPlainValTy hbt) (fun _ => hm_ty),
          by simp [symShrLeaves, symShrLeaves_nil_of_hasBorrows_false hbt],
          by simp [outerNestedLoanVals, hn_eq]⟩
      isplitr [Hshr']
      · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCellsNoAddr]
        iexists a'; iframe Ha'
        simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hw'
      · iexact Hshr'
    | some a =>
      simp only [LLBC.Iris.ownValCellsOpt_some, LLBC.Iris.ownValCells]
      iintro ⟨%a', Ha', Hcell, Hw⟩ Hshr Hin
      ihave Hw_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some a') w_tpl $$ [Hw]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hw
      icases (ih (a? := some a') (nestedIns := nestedIns) hsplit.2 hlook) $$ Hw_opt Hshr Hin with
        ⟨%w_full, ⟨%_, %hm_o, %hm_ty, %_, %hn_eq⟩, Hw', Hshr'⟩
      have hnv : outerNestedLoanVals R w τ' w_full = [] :=
        outerNestedLoanVals_eq_nil_of_hasBorrows_false hbt
      rw [hnv, List.map_nil] at hn_eq
      iexists (.borrowMut (L ℓ_b) w_full)
      isplitl []
      · ipureintro
        exact ⟨rfl, .borrowMut ℓ_b ρ' w τ' w_tpl w_full hmem hbt hm_o,
          .refMut hm_ty.isLLBC hm_ty.hasOuterLoan_false hm_ty.hasNoLoanShr
            hm_ty.sizeof_eq hm_ty.valHasType (fun _ => hm_ty.to_ownPlainValTy hbt) (fun _ => hm_ty),
          by simp [symShrLeaves, symShrLeaves_nil_of_hasBorrows_false hbt],
          by simp [outerNestedLoanVals, hn_eq]⟩
      isplitr [Hshr']
      · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCells]
        iexists a'; iframe Ha' Hcell
        simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hw'
      · iexact Hshr'
  | borrowShr ℓ_s τ_v ρ' τ' q u_pl hv_s hmem hhref _ hsym hsz =>
    simp only [splitPendingByTy, hmem, ↓reduceIte, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    cases ins with
    | cons _ _ => cases hlook
    | nil =>
      iintro Hc Hshr Hin
      icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
      subst hn_nil
      iexists (.borrowShr (L ℓ_s))
      isplitl []
      · ipureintro
        refine ⟨rfl, .borrowShr ℓ_s τ_v ρ' τ' q u_pl hv_s hmem hhref hsym hsz,
          .ref hsym.valHasType, ?_, by simp [outerNestedLoanVals]⟩
        simp only [symShrLeaves, SymShrTokMatch_cons_cons, hhref, Bool.false_eq_true, ↓reduceIte,
          SymShrTokMatch_nil_nil]
        exact ⟨trivial, hsym, hsz, trivial⟩
      iframe Hc Hshr
  | symB σ τ_s r dv hS hc hm_s htok =>
    dsimp only [splitPendingByTy, outerMergeLoansVal] at hlook ⊢
    by_cases hcon : τ_s.containsAnyRegion R = Bool.true
    · simp only [hcon, ↓reduceIte, activeLoanMutTys] at hlook ⊢
      cases ins with
      | cons _ _ => cases hlook
      | nil =>
        iintro Hc Hshr Hin
        icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
        subst hn_nil
        iexists r.lv
        isplitl []
        · ipureintro
          have ho' := OuterLoansMatch.symB (R := R) (L := L) σ τ_s r hS hc
          simp only [hcon, ↓reduceIte] at ho'
          exact ⟨rfl, ho', hm_s, htok, by simp [outerNestedLoanVals]⟩
        iframe Hc Hshr
    · have hnot_shr : τ_s.hasShrBorrows = Bool.false := hc.resolve_left hcon
      simp only [hcon, Bool.false_eq_true, ↓reduceIte, activeLoanMutTys] at hlook ⊢
      cases ins with
      | cons _ _ => cases hlook
      | nil =>
        iintro Hc Hshr Hin
        icases absMutLoanInputsNested_nil_iff_nested_nil $$ Hin with %hn_nil
        subst hn_nil
        iexists r.lv
        isplitl []
        · ipureintro
          have ho' := OuterLoansMatch.symB (R := R) (L := L) σ τ_s r hS hc
          simp only [hcon, Bool.false_eq_true, ↓reduceIte] at ho'
          refine ⟨rfl, ho', hm_s, ?_, by simp [outerNestedLoanVals]⟩
          simp [symShrLeaves_eq_nil_of_not_hasShrBorrows hnot_shr]
        iframe Hc Hshr
  | left w τ₁_v τ₀ τ₁ w_tpl τ₁_llbc dv₀ shr_w fb_w hsz hm_w ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simp only [splitPendingByTy, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    cases a? with
    | none =>
      simp only [LLBC.Iris.ownValCellsOpt_none, LLBC.Iris.ownValCellsNoAddr]
      iintro Hc Hshr Hin
      ihave Hw₀ : LLBC.Iris.ownValCellsOpt (GF := GF) γt none w_tpl $$ [Hc]
      · simp only [LLBC.Iris.ownValCellsOpt_none]; iexact Hc
      icases (ih (a? := none) hsplit.2 hlook) $$ Hw₀ Hshr Hin with
        ⟨%w_full, ⟨%hsz_w, %hm_o, %hm_ty, %hm_tok, %hn_eq⟩, Hc', Hshr'⟩
      iexists (.left w_full τ₁_llbc)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz_w], .left w τ₁_v τ₀ τ₁ w_tpl w_full τ₁_llbc shr_w hsz hm_o,
          .left hm_ty hsz, hm_tok, by simpa [outerNestedLoanVals] using hn_eq⟩
      isplitr [Hshr']
      · ihave Hwc : LLBC.Iris.ownValCellsNoAddr γt w_full $$ [Hc']
        · simp only [← LLBC.Iris.ownValCellsOpt_none]; iexact Hc'
        dsimp only [LLBC.Iris.ownValCellsNoAddr]; iexact Hwc
      · iexact Hshr'
    | some a =>
      simp only [LLBC.Iris.ownValCellsOpt_some, LLBC.Iris.ownValCells]
      iintro ⟨Htag, Hw, Hpad⟩ Hshr Hin
      ihave Hw₀ : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some (a.shift 1)) w_tpl $$ [Hw]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hw
      icases (ih (a? := some (a.shift 1)) hsplit.2 hlook) $$ Hw₀ Hshr Hin with
        ⟨%w_full, ⟨%hsz_w, %hm_o, %hm_ty, %hm_tok, %hn_eq⟩, Hw', Hshr'⟩
      iexists (.left w_full τ₁_llbc)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz_w], .left w τ₁_v τ₀ τ₁ w_tpl w_full τ₁_llbc shr_w hsz hm_o,
          .left hm_ty hsz, hm_tok, by simpa [outerNestedLoanVals] using hn_eq⟩
      isplitr [Hshr']
      · dsimp only [LLBC.Iris.ownValCells]; rw [hsz_w]
        ihave Hwc : LLBC.Iris.ownValCells γt (a.shift 1) w_full $$ [Hw']
        · simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hw'
        iframe Htag Hwc Hpad
      · iexact Hshr'
  | right w τ₀_v τ₀ τ₁ w_tpl τ₀_llbc dv₁ shr_w fb_w hsz hm_w ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simp only [splitPendingByTy, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    cases a? with
    | none =>
      simp only [LLBC.Iris.ownValCellsOpt_none, LLBC.Iris.ownValCellsNoAddr]
      iintro Hc Hshr Hin
      ihave Hw₀ : LLBC.Iris.ownValCellsOpt (GF := GF) γt none w_tpl $$ [Hc]
      · simp only [LLBC.Iris.ownValCellsOpt_none]; iexact Hc
      icases (ih (a? := none) hsplit.2 hlook) $$ Hw₀ Hshr Hin with
        ⟨%w_full, ⟨%hsz_w, %hm_o, %hm_ty, %hm_tok, %hn_eq⟩, Hc', Hshr'⟩
      iexists (.right w_full τ₀_llbc)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz_w], .right w τ₀_v τ₀ τ₁ w_tpl w_full τ₀_llbc shr_w hsz hm_o,
          .right hm_ty hsz, hm_tok, by simpa [outerNestedLoanVals] using hn_eq⟩
      isplitr [Hshr']
      · ihave Hwc : LLBC.Iris.ownValCellsNoAddr γt w_full $$ [Hc']
        · simp only [← LLBC.Iris.ownValCellsOpt_none]; iexact Hc'
        dsimp only [LLBC.Iris.ownValCellsNoAddr]; iexact Hwc
      · iexact Hshr'
    | some a =>
      simp only [LLBC.Iris.ownValCellsOpt_some, LLBC.Iris.ownValCells]
      iintro ⟨Htag, Hw, Hpad⟩ Hshr Hin
      ihave Hw₀ : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some (a.shift 1)) w_tpl $$ [Hw]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hw
      icases (ih (a? := some (a.shift 1)) hsplit.2 hlook) $$ Hw₀ Hshr Hin with
        ⟨%w_full, ⟨%hsz_w, %hm_o, %hm_ty, %hm_tok, %hn_eq⟩, Hw', Hshr'⟩
      iexists (.right w_full τ₀_llbc)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz_w], .right w τ₀_v τ₀ τ₁ w_tpl w_full τ₀_llbc shr_w hsz hm_o,
          .right hm_ty hsz, hm_tok, by simpa [outerNestedLoanVals] using hn_eq⟩
      isplitr [Hshr']
      · dsimp only [LLBC.Iris.ownValCells]; rw [hsz_w]
        ihave Hwc : LLBC.Iris.ownValCells γt (a.shift 1) w_full $$ [Hw']
        · simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hw'
        iframe Htag Hwc Hpad
      · iexact Hshr'
  | pair v₀ v₁ τ₀ τ₁ v₀_tpl v₁_tpl dv₀ dv₁ shr₀ shr₁ fb₀ fb₁ hm₀ hm₁ ih₀ ih₁ =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simp only [splitPendingByTy, activeLoanMutTys, outerMergeLoansVal] at hlook ⊢
    obtain ⟨hlen₀, hl0, hl1⟩ := loanSlotLookupMatch_append hlook
    rw [← List.take_append_drop (activeLoanMutTys (splitPendingByTy R v₀ τ₀).1).length ins]
    cases a? with
    | none =>
      simp only [LLBC.Iris.ownValCellsOpt_none, LLBC.Iris.ownValCellsNoAddr]
      iintro ⟨Hc₀, Hc₁⟩ Hshr Hin
      icases (symRawShrTokBag_append γt shr₀ shr₁).mp $$ Hshr with ⟨Hshr₀, Hshr₁⟩
      icases absMutLoanInputsNested_split_outer hlen₀.symm $$ Hin with ⟨%n₀, %n₁, ⟨%hn_split, _⟩, Hin₀, Hin₁⟩
      ihave Hc₀_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt none v₀_tpl $$ [Hc₀]
      · simp only [LLBC.Iris.ownValCellsOpt_none]; iexact Hc₀
      ihave Hc₁_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt none v₁_tpl $$ [Hc₁]
      · simp only [LLBC.Iris.ownValCellsOpt_none]; iexact Hc₁
      icases (ih₀ (a? := none) hsplit.1 hl0) $$ Hc₀_opt Hshr₀ Hin₀ with
        ⟨%v₀_full, ⟨%hsz0, %hmo0, %hmty0, %hmtok0, %hn0⟩, Hc₀', Hshr₀'⟩
      icases (ih₁ (a? := none) hsplit.2 hl1) $$ Hc₁_opt Hshr₁ Hin₁ with
        ⟨%v₁_full, ⟨%hsz1, %hmo1, %hmty1, %hmtok1, %hn1⟩, Hc₁', Hshr₁'⟩
      iexists (.pair v₀_full v₁_full)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz0, hsz1],
          .pair v₀ v₁ τ₀ τ₁ v₀_tpl v₁_tpl v₀_full v₁_full shr₀ shr₁ hmo0 hmo1,
          .pair hmty0 hmty1, by simp only [symShrLeaves]; exact hmtok0.append hmtok1,
          by simp [outerNestedLoanVals, hn_split, hn0, hn1]⟩
      isplitl [Hc₀' Hc₁']
      · ihave H0c : LLBC.Iris.ownValCellsNoAddr γt v₀_full $$ [Hc₀']
        · simp only [← LLBC.Iris.ownValCellsOpt_none]; iexact Hc₀'
        ihave H1c : LLBC.Iris.ownValCellsNoAddr γt v₁_full $$ [Hc₁']
        · simp only [← LLBC.Iris.ownValCellsOpt_none]; iexact Hc₁'
        dsimp only [LLBC.Iris.ownValCellsNoAddr]; iframe H0c H1c
      · iapply (symRawShrTokBag_append γt shr₀ shr₁).mpr; iframe Hshr₀' Hshr₁'
    | some a =>
      simp only [LLBC.Iris.ownValCellsOpt_some, LLBC.Iris.ownValCells]
      iintro ⟨Hc₀, Hc₁⟩ Hshr Hin
      icases (symRawShrTokBag_append γt shr₀ shr₁).mp $$ Hshr with ⟨Hshr₀, Hshr₁⟩
      icases absMutLoanInputsNested_split_outer hlen₀.symm $$ Hin with ⟨%n₀, %n₁, ⟨%hn_split, _⟩, Hin₀, Hin₁⟩
      ihave Hc₀_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some a) v₀_tpl $$ [Hc₀]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hc₀
      ihave Hc₁_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some (a.shift v₀_tpl.sizeof)) v₁_tpl $$ [Hc₁]
      · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hc₁
      icases (ih₀ (a? := some a) hsplit.1 hl0) $$ Hc₀_opt Hshr₀ Hin₀ with
        ⟨%v₀_full, ⟨%hsz0, %hmo0, %hmty0, %hmtok0, %hn0⟩, Hc₀', Hshr₀'⟩
      icases (ih₁ (a? := some (a.shift v₀_tpl.sizeof)) hsplit.2 hl1) $$ Hc₁_opt Hshr₁ Hin₁ with
        ⟨%v₁_full, ⟨%hsz1, %hmo1, %hmty1, %hmtok1, %hn1⟩, Hc₁', Hshr₁'⟩
      iexists (.pair v₀_full v₁_full)
      isplitl []
      · ipureintro
        exact ⟨by simp [LLBC.Val.sizeof, hsz0, hsz1],
          .pair v₀ v₁ τ₀ τ₁ v₀_tpl v₁_tpl v₀_full v₁_full shr₀ shr₁ hmo0 hmo1,
          .pair hmty0 hmty1, by simp only [symShrLeaves]; exact hmtok0.append hmtok1,
          by simp [outerNestedLoanVals, hn_split, hn0, hn1]⟩
      isplitl [Hc₀' Hc₁']
      · dsimp only [LLBC.Iris.ownValCells]; rw [hsz0]
        ihave H0c : LLBC.Iris.ownValCells γt a v₀_full $$ [Hc₀']
        · simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hc₀'
        ihave H1c : LLBC.Iris.ownValCells γt (a.shift v₀_tpl.sizeof) v₁_full $$ [Hc₁']
        · simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hc₁'
        iframe H0c H1c
      · iapply (symRawShrTokBag_append γt shr₀ shr₁).mpr; iframe Hshr₀' Hshr₁'

theorem mutLoanTok_plug_outerLoans {R : List RegionVar} {S : ShrCtx} {S_sym : SymCtx}
    {remTable : List ((SlotKey × DataTy) × DataVal)}
    {ℓ : Loan} {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv_v : DataVal}
    {shr_full : ShrList} {fb : FracMap}
    {ins : List DataVal} {nestedIns : List (LLBC.Val × ShrList)}
    (hsplit : SplitPendingArgOK R v τ = Bool.true)
    (hm : SplitPendingValMatch R L S S_sym v τ v_tpl dv_v shr_full fb)
    (hlook : LoanSlotLookupMatch remTable (activeLoanMutTys (splitPendingByTy R v τ).1) ins) :
    ((L ℓ ↦mut[γt] v_tpl) : IProp GF) -∗
      symRawShrTokBag γt shr_full -∗
      absMutLoanInputsNested γt L (activeLoanMutTys (splitPendingByTy R v τ).1) ins nestedIns -∗
      ∃ v_full,
        ⌜v_full.sizeof = v_tpl.sizeof ∧
         OuterLoansMatch R L S_sym v τ v_tpl v_full shr_full ∧
         SymTyMatchesOwn τ v_full (outerMergeLoansVal remTable (splitPendingByTy R v τ).1 dv_v) ∧
         SymShrTokMatch shr_full
           (symShrLeaves τ v_full (outerMergeLoansVal remTable (splitPendingByTy R v τ).1 dv_v)) ∧
         nestedIns = (outerNestedLoanVals R v τ v_full).map (fun q => (q.2.2, []))⌝ ∗
        (L ℓ ↦mut[γt] v_full) ∗
        symRawShrTokBag γt shr_full := by
  dsimp only [LLBC.Iris.mutLoanTok]
  iintro ⟨%a, #Ha, Hc⟩ Hshr Hin
  ihave Hc_opt : LLBC.Iris.ownValCellsOpt (GF := GF) γt (some a) v_tpl $$ [Hc]
  · simp only [LLBC.Iris.ownValCellsOpt_some]; iexact Hc
  icases (plug_outerLoans_aux (a? := some a) hsplit hm hlook) $$ Hc_opt Hshr Hin with
    ⟨%v_full, %hp, Hc', Hshr'⟩
  iexists v_full
  isplitl []; · ipureintro; exact hp
  isplitr [Hshr']
  · iexists a
    ihave Hc_cells : LLBC.Iris.ownValCells γt a v_full $$ [Hc']
    · simp only [← LLBC.Iris.ownValCellsOpt_some]; iexact Hc'
    iframe Ha Hc_cells
  · iexact Hshr'

/-! ## Section 4b: `projRes_to_pipeOutputs`, `splitPendingOuter`, `splitPendingPipe`, `NestedReorgWF`, & Soundness -/

private theorem projResShr_emp_of_noShrProjIn {R : List RegionVar} {shr : ShrList}
    {τ : Ty} {v_llbc : LLBC.Val} (_hno : noShrProjIn R τ = Bool.true) :
    ProjResShr (GF := GF) γt R shr τ v_llbc ⊢ iprop(emp) := by
  iintro _; ipureintro; trivial

private theorem emp_to_projResShrCore_false_of_noShrRefIn_shr {R : List RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {dv : DataVal} {shr : ShrList},
      noShrRefIn R τ = Bool.true → SymTyMatchesShr τ v_llbc dv →
      SymShrTokMatch shr (symShrLeaves τ v_llbc dv) →
      (emp : IProp GF) ⊢ ProjResShrCore Bool.false γt R shr τ v_llbc := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ =>
    intro v_llbc dv shr _ hm _; cases hm <;> simp
  | adt s =>
    intro v_llbc dv shr _ hm _
    cases hm <;> simp
  | ref ρ τ' ih =>
    intro v_llbc dv shr hno hm htok
    cases hm with
    | ref _ =>
      simp only [noShrRefIn, Bool.and_eq_true, Bool.not_eq_true'] at hno
      rcases hno with ⟨hnot_mem, hno'⟩
      cases hhs : τ'.hasRef
      · simp only [ProjResShrCore_ref, hhs, Bool.false_eq_true, ↓reduceIte, hnot_mem]; exact .rfl
      · cases shr with
        | nil => simp [symShrLeaves] at htok
        | cons x shr_rest =>
          rcases x with ⟨ℓ_pl, q, u_pl⟩
          simp only [symShrLeaves, SymShrTokMatch_cons_cons, hhs, ↓reduceIte] at htok
          rcases htok with ⟨_, hmatch_u, _, hsp_tok⟩
          cases hsp : splitShrFor τ' u_pl shr_rest with
          | none => rw [hsp] at hsp_tok; exact False.elim hsp_tok
          | some p =>
            rcases p with ⟨shr_sub, shr_after⟩
            rw [hsp] at hsp_tok; dsimp only at hsp_tok
            rcases hsp_tok with ⟨htok_sub, htok_after⟩
            rw [SymShrTokMatch.nil_iff] at htok_after; subst htok_after
            have heq_sub := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at heq_sub; subst heq_sub
            simp only [ProjResShrCore_ref, hhs, ↓reduceIte, hnot_mem, Bool.false_eq_true]
            iintro Hemp; isplitl []; · ipureintro; trivial
            · exact ih hno' hmatch_u htok_sub
  | refMut ρ τ_in ih =>
    intro v_llbc dv shr hno hm htok
    cases hm with
    | refMut _ _ _ _ _ _ hshr =>
      simp only [noShrRefIn] at hno
      cases hhs : τ_in.hasRef
      · simp only [ProjResShrCore_refMut, hhs, Bool.false_eq_true, ↓reduceIte]; exact .rfl
      · simp only [symShrLeaves, hhs, ↓reduceIte] at htok
        simp only [ProjResShrCore_refMut, hhs, ↓reduceIte]
        exact ih hno (hshr (Ty.hasBorrows_of_hasRef hhs)) htok
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc dv shr hno hm htok
    cases hm with
    | pair hm₀ hm₁ =>
      simp only [noShrRefIn, Bool.and_eq_true] at hno
      simp only [symShrLeaves] at htok
      obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := symShrTokMatch_append_iff.mp htok
      have hsp : splitShrFor τ₀ _ (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
        splitShrListFor_append_right _ (SymShrTokMatch_splitShrFor_eq_some_of_shr hm₀ htok₀)
      rw [ProjResShrCore_pair, hsp]
      iintro Hemp; isplitl [Hemp]
      · iapply (ih₀ hno.1 hm₀ htok₀); iexact Hemp
      · iapply (ih₁ hno.2 hm₁ htok₁); ipureintro; trivial
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc dv shr hno hm htok
    simp only [noShrRefIn, Bool.and_eq_true] at hno
    cases hm with
    | left hm₀ _ =>
      simp only [symShrLeaves] at htok
      rw [ProjResShrCore_sum_left]; exact ih₀ hno.1 hm₀ htok
    | right hm₁ _ =>
      simp only [symShrLeaves] at htok
      rw [ProjResShrCore_sum_right]; exact ih₁ hno.2 hm₁ htok

private theorem emp_to_projResShrCore_false_of_noShrRefIn_own {R : List RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {dv : DataVal} {shr : ShrList},
      noShrRefIn R τ = Bool.true → SymTyMatchesOwn τ v_llbc dv →
      SymShrTokMatch shr (symShrLeaves τ v_llbc dv) →
      (emp : IProp GF) ⊢ ProjResShrCore Bool.false γt R shr τ v_llbc := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ =>
    intro v_llbc dv shr _ hm _; cases hm <;> simp
  | adt s =>
    intro v_llbc dv shr _ hm _
    cases hm <;> simp
  | ref ρ τ' =>
    intro v_llbc dv shr hno hm htok
    cases hm with
    | ref _ =>
      simp only [noShrRefIn, Bool.and_eq_true, Bool.not_eq_true'] at hno
      rcases hno with ⟨hnot_mem, hno'⟩
      cases hhs : τ'.hasRef
      · simp only [ProjResShrCore_ref, hhs, Bool.false_eq_true, ↓reduceIte, hnot_mem]; exact .rfl
      · cases shr with
        | nil => simp [symShrLeaves] at htok
        | cons x shr_rest =>
          rcases x with ⟨ℓ_pl, q, u_pl⟩
          simp only [symShrLeaves, SymShrTokMatch_cons_cons, hhs, ↓reduceIte] at htok
          rcases htok with ⟨_, hmatch_u, _, hsp_tok⟩
          cases hsp : splitShrFor τ' u_pl shr_rest with
          | none => rw [hsp] at hsp_tok; exact False.elim hsp_tok
          | some p =>
            rcases p with ⟨shr_sub, shr_after⟩
            rw [hsp] at hsp_tok; dsimp only at hsp_tok
            rcases hsp_tok with ⟨htok_sub, htok_after⟩
            rw [SymShrTokMatch.nil_iff] at htok_after; subst htok_after
            have heq_sub := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at heq_sub; subst heq_sub
            simp only [ProjResShrCore_ref, hhs, ↓reduceIte, hnot_mem, Bool.false_eq_true]
            iintro Hemp; isplitl []; · ipureintro; trivial
            · exact emp_to_projResShrCore_false_of_noShrRefIn_shr hno' hmatch_u htok_sub
  | refMut ρ τ_in ih =>
    intro v_llbc dv shr hno hm htok
    cases hm with
    | refMut _ _ _ _ _ _ hshr =>
      simp only [noShrRefIn] at hno
      cases hhs : τ_in.hasRef
      · simp only [ProjResShrCore_refMut, hhs, Bool.false_eq_true, ↓reduceIte]; exact .rfl
      · simp only [symShrLeaves, hhs, ↓reduceIte] at htok
        simp only [ProjResShrCore_refMut, hhs, ↓reduceIte]
        exact ih hno (hshr (Ty.hasBorrows_of_hasRef hhs)) htok
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc dv shr hno hm htok
    cases hm with
    | pair hm₀ hm₁ =>
      simp only [noShrRefIn, Bool.and_eq_true] at hno
      simp only [symShrLeaves] at htok
      obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := symShrTokMatch_append_iff.mp htok
      have hsp : splitShrFor τ₀ _ (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
        splitShrListFor_append_right _ (SymShrTokMatch_splitShrFor_eq_some hm₀ htok₀)
      rw [ProjResShrCore_pair, hsp]
      iintro Hemp; isplitl [Hemp]
      · iapply (ih₀ hno.1 hm₀ htok₀); iexact Hemp
      · iapply (ih₁ hno.2 hm₁ htok₁); ipureintro; trivial
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc dv shr hno hm htok
    simp only [noShrRefIn, Bool.and_eq_true] at hno
    cases hm with
    | left hm₀ _ =>
      simp only [symShrLeaves] at htok
      rw [ProjResShrCore_sum_left]; exact ih₀ hno.1 hm₀ htok
    | right hm₁ _ =>
      simp only [symShrLeaves] at htok
      rw [ProjResShrCore_sum_right]; exact ih₁ hno.2 hm₁ htok

private theorem emp_to_projResShr_of_noShrProjIn {R : List RegionVar} :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {dv : DataVal} {shr : ShrList},
      noShrProjIn R τ = Bool.true → SymTyMatchesOwn τ v_llbc dv →
      SymShrTokMatch shr (symShrLeaves τ v_llbc dv) →
      (emp : IProp GF) ⊢ ProjResShr γt R shr τ v_llbc := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ =>
    intro v_llbc dv shr _ hm _; cases hm <;> simp
  | adt s =>
    intro v_llbc dv shr hno hm _
    cases hm with
    | adt =>
      dsimp only [noShrProjIn] at hno
      have hadt : (adtShrBackIdxs R s).isEmpty = Bool.true := by
        rw [adtShrBackIdxs, List.isEmpty_iff, List.filter_eq_nil_iff]
        intro idx hidx
        have hall := List.all_eq_true.mp hno idx hidx
        cases h1 : s.regionArgs[idx]? with
        | none => simp_all
        | some _ =>
          cases h2 : s.regionBackModels[idx]? with
          | none => simp_all
          | some o => cases o <;> simp_all
      simp only [ProjResShrCore_adt, Bool.not_true, Bool.false_or, hadt, ↓reduceIte]; exact .rfl
  | ref ρ τ' =>
    intro v_llbc dv shr hno hm htok
    cases hm with
    | ref _ =>
      simp only [noShrProjIn, Bool.and_eq_true, Bool.not_eq_true'] at hno
      rcases hno with ⟨hnot_mem, hno'⟩
      cases hhs : τ'.hasRef
      · simp only [ProjResShrCore_ref, hhs, Bool.false_eq_true, ↓reduceIte, hnot_mem]; exact .rfl
      · cases shr with
        | nil => simp [symShrLeaves] at htok
        | cons x shr_rest =>
          rcases x with ⟨ℓ_pl, q, u_pl⟩
          simp only [symShrLeaves, SymShrTokMatch_cons_cons, hhs, ↓reduceIte] at htok
          rcases htok with ⟨_, hmatch_u, _, hsp_tok⟩
          cases hsp : splitShrFor τ' u_pl shr_rest with
          | none => rw [hsp] at hsp_tok; exact False.elim hsp_tok
          | some p =>
            rcases p with ⟨shr_sub, shr_after⟩
            rw [hsp] at hsp_tok; dsimp only at hsp_tok
            rcases hsp_tok with ⟨htok_sub, htok_after⟩
            rw [SymShrTokMatch.nil_iff] at htok_after; subst htok_after
            have heq_sub := (splitShrListFor_eq_some_append _ hsp).1
            rw [List.append_nil] at heq_sub; subst heq_sub
            simp only [ProjResShrCore_ref, hhs, ↓reduceIte, hnot_mem, Bool.false_eq_true]
            iintro Hemp; isplitl []; · ipureintro; trivial
            · exact emp_to_projResShrCore_false_of_noShrRefIn_shr hno' hmatch_u htok_sub
  | refMut ρ τ_in =>
    intro v_llbc dv shr hno hm htok
    cases hm with
    | refMut _ _ _ _ _ _ hshr =>
      simp only [noShrProjIn] at hno
      cases hhs : τ_in.hasRef
      · simp only [ProjResShrCore_refMut, hhs, Bool.false_eq_true, ↓reduceIte]; exact .rfl
      · simp only [symShrLeaves, hhs, ↓reduceIte] at htok
        simp only [ProjResShrCore_refMut, hhs, ↓reduceIte]
        exact emp_to_projResShrCore_false_of_noShrRefIn_own hno (hshr (Ty.hasBorrows_of_hasRef hhs)) htok
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc dv shr hno hm htok
    cases hm with
    | pair hm₀ hm₁ =>
      simp only [noShrProjIn, Bool.and_eq_true] at hno
      simp only [symShrLeaves] at htok
      obtain ⟨shr₀, shr₁, rfl, htok₀, htok₁⟩ := symShrTokMatch_append_iff.mp htok
      have hsp : splitShrFor τ₀ _ (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
        splitShrListFor_append_right _ (SymShrTokMatch_splitShrFor_eq_some hm₀ htok₀)
      dsimp only [ProjResShr]
      rw [ProjResShrCore_pair, hsp]
      iintro Hemp; isplitl [Hemp]
      · iapply (ih₀ hno.1 hm₀ htok₀); iexact Hemp
      · iapply (ih₁ hno.2 hm₁ htok₁); ipureintro; trivial
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro v_llbc dv shr hno hm htok
    simp only [noShrProjIn, Bool.and_eq_true] at hno
    cases hm with
    | left hm₀ _ =>
      simp only [symShrLeaves] at htok
      dsimp only [ProjResShr]; rw [ProjResShrCore_sum_left]; exact ih₀ hno.1 hm₀ htok
    | right hm₁ _ =>
      simp only [symShrLeaves] at htok
      dsimp only [ProjResShr]; rw [ProjResShrCore_sum_right]; exact ih₁ hno.2 hm₁ htok

private theorem absProjShrOutputs_append' {S_sym : SymCtx} (ps₀ ps₁ : List AbsProj) :
    absProjShrOutputs (GF := GF) γt S_sym (ps₀ ++ ps₁) ⊣⊢
      absProjShrOutputs γt S_sym ps₀ ∗ absProjShrOutputs γt S_sym ps₁ := by
  induction ps₀ with
  | nil => exact BI.emp_sep.symm
  | cons p _ ih =>
    cases p <;> simp only [List.cons_append, absProjShrOutputs]
    · exact ih
    · exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm
    · exact ih
    · exact ih

theorem absProjShrOutputs_pipeProjs_emp_of_noShrPipeSymB
    {R : List RegionVar} {S : ShrCtx} {S_sym : SymCtx} {v : Val} {τ : Ty} {v_tpl : LLBC.Val} {dv_v : DataVal}
    {shr_full : ShrList} {fb : FracMap}
    (hsplit : SplitPendingArgOK R v τ = Bool.true)
    (hno : noShrPipeSymB R v = Bool.true)
    (hm : SplitPendingValMatch R L S S_sym v τ v_tpl dv_v shr_full fb) :
    (emp : IProp GF) ⊢ absProjShrOutputs γt S_sym (splitPendingByTy R v τ).2.2 := by
  induction hm with
  | bool _ | int _ | unit | rawPtr _ _ _ | sym _ _ _ _ _ _ =>
    simp [splitPendingByTy, absProjShrOutputs]
  | loanMut ℓ_r τ_r _ _ _ _ =>
    cases τ_r <;> simp [splitPendingByTy, absProjShrOutputs] <;> split <;> simp [absProjShrOutputs]
  | borrowMut _ _ _ _ _ _ hmem _ _ =>
    simp only [splitPendingByTy, hmem, ↓reduceIte, absProjShrOutputs]; exact .rfl
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp [noShrPipeSymB] at hno
  | symB σ τ_s r dv hS _ hm_s htok =>
    simp only [noShrPipeSymB, Bool.or_eq_true, Bool.not_eq_true'] at hno
    dsimp only [splitPendingByTy]
    by_cases hcon : τ_s.containsAnyRegion R = Bool.true
    · simp only [hcon, ↓reduceIte, absProjShrOutputs, projShrAtom, hS]
      have hno_τ : noShrProjIn R τ_s = Bool.true := by simp_all
      iintro Hemp
      isplitl [Hemp]
      · iapply (emp_to_projResShr_of_noShrProjIn hno_τ hm_s htok); iexact Hemp
      · ipureintro; trivial
    · simp [hcon, absProjShrOutputs]
  | left _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simpa [splitPendingByTy] using ih hsplit.2 hno
  | right _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simpa [splitPendingByTy] using ih hsplit.2 hno
  | pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih₀ ih₁ =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simp only [noShrPipeSymB, Bool.and_eq_true] at hno
    dsimp only [splitPendingByTy]
    iintro Hemp
    iapply (absProjShrOutputs_append' _ _).mpr
    isplitl [Hemp]
    · iapply (ih₀ hsplit.1 hno.1); iexact Hemp
    · iapply (ih₁ hsplit.2 hno.2); ipureintro; trivial

private theorem splitPendingByTy_counts {R : List RegionVar} {v : Val} {τ : Ty}
    (hsplit : SplitPendingArgOK R v τ = Bool.true) :
    (∀ σ, nestedCountSym σ (splitPendingByTy R v τ).1 ≤ nestedCountSym σ v) ∧
    (∀ ℓ', nestedCountLoanMut ℓ' (splitPendingByTy R v τ).1 ≤ nestedCountLoanMut ℓ' v) ∧
    (∀ ℓ', (splitPendingByTy R v τ).1.countBorrowMut ℓ' +
      ((splitPendingByTy R v τ).2.1.map (Val.countBorrowMut ℓ')).sum ≤ v.countBorrowMut ℓ') ∧
    (∀ σ τ_s, nestedValContainsSymWithTy (splitPendingByTy R v τ).1 σ τ_s = Bool.true →
      nestedValContainsSymWithTy v σ τ_s = Bool.true) := by
  induction v generalizing τ with
  | lit l =>
    cases l <;> cases τ <;> simp [SplitPendingArgOK] at hsplit <;>
      exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ h => h⟩
  | rawPtr _ _ _ =>
    cases τ <;> simp [SplitPendingArgOK] at hsplit
    exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ h => h⟩
  | sym _ _ =>
    exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ h => h⟩
  | loanMut _ τ_r =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    simp [splitPendingByTy_loanMut_fst.1, splitPendingByTy_loanMut_fst.2]
  | symB σ τ_s =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    dsimp only [splitPendingByTy]
    split
    · exact ⟨fun _ => by simp [nestedCountSym], fun _ => by simp [nestedCountLoanMut],
        fun _ => by simp [Val.countBorrowMut], fun _ _ h => by simp [nestedValContainsSymWithTy] at h⟩
    · exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ h => h⟩
  | borrowMut ℓ_b w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
      have hmem := hsplit.1.1
      have hpw_nil : (splitPendingByTy R w τ').2.1 = [] :=
        (splitPendingByTy_snd_eq_nil_of_hasBorrows_false hsplit.2 hsplit.1.2).1
      obtain ⟨ih_s, ih_l, ih_b, ih_c⟩ := ih hsplit.2
      simp only [splitPendingByTy, hmem, ↓reduceIte]
      refine ⟨fun σ => ih_s σ, fun ℓ' => ih_l ℓ', fun ℓ' => ?_, fun σ τ_s h => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Val.countBorrowMut]
        have hb0 := ih_b ℓ'; rw [hpw_nil, List.map_nil, List.sum_nil, Nat.add_zero] at hb0
        split <;> omega
      · simpa [nestedValContainsSymWithTy] using ih_c σ τ_s h
    | _ => simp [SplitPendingArgOK] at hsplit
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      obtain ⟨ih_s, ih_l, ih_b, ih_c⟩ := ih hsplit.2
      refine ⟨fun σ => by simpa [splitPendingByTy, nestedCountSym] using ih_s σ,
        fun ℓ' => by simpa [splitPendingByTy, nestedCountLoanMut] using ih_l ℓ',
        fun ℓ' => by simpa [splitPendingByTy, Val.countBorrowMut] using ih_b ℓ',
        fun σ τ_s h => by simpa [splitPendingByTy, nestedValContainsSymWithTy] using ih_c σ τ_s h⟩
    | _ => simp [SplitPendingArgOK] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      obtain ⟨s0, l0, b0, c0⟩ := ih₀ hsplit.1
      obtain ⟨s1, l1, b1, c1⟩ := ih₁ hsplit.2
      refine ⟨fun σ => ?_, fun ℓ' => ?_, fun ℓ' => ?_, fun σ τ_s h => ?_⟩
      · simp only [splitPendingByTy, nestedCountSym]; exact Nat.add_le_add (s0 σ) (s1 σ)
      · simp only [splitPendingByTy, nestedCountLoanMut]; exact Nat.add_le_add (l0 ℓ') (l1 ℓ')
      · simp only [splitPendingByTy, Val.countBorrowMut, List.map_append, List.sum_append]
        exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.add_le_add (b0 ℓ') (b1 ℓ'))
      · simp only [splitPendingByTy, nestedValContainsSymWithTy, Bool.or_eq_true] at h ⊢
        rcases h with h | h; exact .inl (c0 σ τ_s h); exact .inr (c1 σ τ_s h)
    | _ => simp [SplitPendingArgOK] at hsplit
  | borrowShr _ _ =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTy, hsplit.1.1.1.1, ↓reduceIte, nestedCountSym, nestedCountLoanMut,
        Val.countBorrowMut, nestedValContainsSymWithTy, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      exact ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ h => h⟩
    | _ => simp [SplitPendingArgOK] at hsplit
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOK] at hsplit

theorem splitPendingByTy_pipeVals_props {R : List RegionVar} {v : Val} {τ : Ty}
    (hsplit : SplitPendingArgOK R v τ = Bool.true) :
    ∀ w ∈ (splitPendingByTy R v τ).2.1,
      ((∃ ℓ_b τ', w = .borrowMut ℓ_b (.ignored τ') ∧ τ'.hasBorrows = Bool.false) ∨
       (∃ ℓ_s τ_v, w = .borrowShr ℓ_s τ_v)) ∧
      w.hasNoLoans = Bool.true ∧ activeLoanMutTys w = [] ∧ valAllSymBs w = [] ∧
      nestedAbsValNoNestedRef w = Bool.true ∧
      (∀ ℓ', w.containsLoanShr ℓ' = Bool.false) ∧
      (∀ σ, nestedCountSym σ w = 0) ∧
      (∀ ℓ', nestedCountLoanMut ℓ' w = 0) ∧
      (activeBorrowMutTys w).length = w.activeBorrowsMutData.length := by
  induction v generalizing τ with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOK] at hsplit <;> simp [splitPendingByTy]
  | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOK] at hsplit; simp [splitPendingByTy]
  | sym _ _ => simp [splitPendingByTy]
  | loanMut _ _ =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    rw [splitPendingByTy_loanMut_fst.2]; intro _ hw; cases hw
  | symB _ _ =>
    intro w hw; dsimp only [splitPendingByTy] at hw; split at hw <;> simp at hw
  | borrowMut ℓ_b u _ =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      intro w hw; simp only [splitPendingByTy, hsplit.1.1, ↓reduceIte, List.mem_singleton] at hw
      subst hw
      exact ⟨.inl ⟨ℓ_b, τ', rfl, beq_iff_eq.mp hsplit.1.2⟩, rfl, rfl, rfl,
        by simp [nestedAbsValNoNestedRef, nestedAbsBorrowMutPayloadOK],
        fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
    | _ => simp [SplitPendingArgOK] at hsplit
  | borrowShr ℓ_s τ_v =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      intro w hw; simp only [splitPendingByTy, hsplit.1.1.1.1, ↓reduceIte, List.mem_singleton] at hw
      subst hw
      exact ⟨.inr ⟨ℓ_s, τ_v, rfl⟩, rfl, rfl, rfl, rfl,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
    | _ => simp [SplitPendingArgOK] at hsplit
  | left u _ ih | right u _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simpa [splitPendingByTy] using ih hsplit.2
    | _ => simp [SplitPendingArgOK] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      intro w hw; simp only [splitPendingByTy, List.mem_append] at hw
      rcases hw with hw | hw
      · exact ih₀ hsplit.1 w hw
      · exact ih₁ hsplit.2 w hw
    | _ => simp [SplitPendingArgOK] at hsplit
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOK] at hsplit

theorem splitPendingByTy_pipeProjs_props {R : List RegionVar} {v : Val} {τ : Ty} :
    ∀ p ∈ (splitPendingByTy R v τ).2.2,
      (∃ σ τ_s, p = .projBorrows σ τ_s R ∧
        (SplitPendingArgOK R v τ = Bool.true → nestedValContainsSymWithTy v σ τ_s = Bool.true)) ∨
      (∃ ℓ_r τ_r, p = .pendingProjBorrows ℓ_r τ_r R ∧
        (SplitPendingArgOK R v τ = Bool.true →
          ∃ ρ' τ', τ_r = .refMut ρ' τ' ∧ R.contains ρ' = Bool.true ∧
            v.containsLoanMut ℓ_r = Bool.true ∧ τ'.hasBorrows = Bool.false)) := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _
  | borrowRes _ _ | loanShr _ _ | ignored _ =>
    intro p hp; cases τ <;> simp [splitPendingByTy] at hp
  | borrowShr _ _ =>
    intro p hp; cases τ <;> simp [splitPendingByTy] at hp; split at hp <;> simp at hp
  | loanMut ℓ_r τ_r =>
    intro p hp
    cases τ with
    | refMut ρ' τ'' =>
      dsimp only [splitPendingByTy] at hp
      split at hp
      · simp only [List.mem_singleton] at hp; subst hp
        right; refine ⟨ℓ_r, τ_r, rfl, fun hsp => ?_⟩
        simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsp
        rcases hsp with ⟨rfl, hb⟩
        rcases loanSplitTyOK_of_bool hb with h0 | ⟨ρ₀, τ₀, hEq, hmem, _, hflat, _⟩
        · simp [Ty.hasBorrows] at h0
        · cases hEq; simp only [Ty.flatMut, Bool.not_eq_true'] at hflat
          exact ⟨ρ', τ'', rfl, hmem, by simp [Val.containsLoanMut], hflat⟩
      · simp at hp
    | _ => simp [splitPendingByTy] at hp
  | symB σ τ_s =>
    intro p hp; dsimp only [splitPendingByTy] at hp; split at hp
    · simp only [List.mem_singleton] at hp; subst hp
      left; refine ⟨σ, τ, rfl, fun hsp => ?_⟩
      simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsp
      rw [hsp.1]; simp [nestedValContainsSymWithTy]
    · simp at hp
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTy]; split
      · intro p hp; cases hp
      · intro p hp
        rcases ih p hp with ⟨σ, τ_s, rfl, hw⟩ | ⟨ℓ_r, τ_r, rfl, hw⟩
        · left; refine ⟨σ, τ_s, rfl, fun hsp => ?_⟩
          simp only [SplitPendingArgOK, Bool.and_eq_true] at hsp
          simpa [nestedValContainsSymWithTy] using hw hsp.2
        · right; refine ⟨ℓ_r, τ_r, rfl, fun hsp => ?_⟩
          simp only [SplitPendingArgOK, Bool.and_eq_true] at hsp
          obtain ⟨ρ'', τ'', hEq, hmem, hc, hf⟩ := hw hsp.2
          exact ⟨ρ'', τ'', hEq, hmem, by simp [Val.containsLoanMut, hc], hf⟩
    | _ => intro p hp; simp [splitPendingByTy] at hp
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ =>
      intro p hp
      rcases ih p (by simpa [splitPendingByTy] using hp) with ⟨σ, τ_s, rfl, hw⟩ | ⟨ℓ_r, τ_r, rfl, hw⟩
      · left; refine ⟨σ, τ_s, rfl, fun hsp => ?_⟩
        simp only [SplitPendingArgOK, Bool.and_eq_true] at hsp
        simpa [nestedValContainsSymWithTy] using hw hsp.2
      · right; refine ⟨ℓ_r, τ_r, rfl, fun hsp => ?_⟩
        simp only [SplitPendingArgOK, Bool.and_eq_true] at hsp
        obtain ⟨ρ'', τ'', hEq, hmem, hc, hf⟩ := hw hsp.2
        exact ⟨ρ'', τ'', hEq, hmem, by simp [Val.containsLoanMut, hc], hf⟩
    | _ => intro p hp; simp [splitPendingByTy] at hp
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      intro p hp; simp only [splitPendingByTy, List.mem_append] at hp
      rcases hp with hp | hp
      · rcases ih₀ p hp with ⟨σ, τ_s, rfl, hw⟩ | ⟨ℓ_r, τ_r, rfl, hw⟩
        · left; refine ⟨σ, τ_s, rfl, fun hsp => ?_⟩
          simp only [SplitPendingArgOK, Bool.and_eq_true] at hsp
          simp [nestedValContainsSymWithTy, hw hsp.1]
        · right; refine ⟨ℓ_r, τ_r, rfl, fun hsp => ?_⟩
          simp only [SplitPendingArgOK, Bool.and_eq_true] at hsp
          obtain ⟨ρ'', τ'', hEq, hmem, hc, hf⟩ := hw hsp.1
          exact ⟨ρ'', τ'', hEq, hmem, by simp [Val.containsLoanMut, hc], hf⟩
      · rcases ih₁ p hp with ⟨σ, τ_s, rfl, hw⟩ | ⟨ℓ_r, τ_r, rfl, hw⟩
        · left; refine ⟨σ, τ_s, rfl, fun hsp => ?_⟩
          simp only [SplitPendingArgOK, Bool.and_eq_true] at hsp
          simp [nestedValContainsSymWithTy, hw hsp.2]
        · right; refine ⟨ℓ_r, τ_r, rfl, fun hsp => ?_⟩
          simp only [SplitPendingArgOK, Bool.and_eq_true] at hsp
          obtain ⟨ρ'', τ'', hEq, hmem, hc, hf⟩ := hw hsp.2
          exact ⟨ρ'', τ'', hEq, hmem, by simp [Val.containsLoanMut, hc], hf⟩
    | _ => intro p hp; simp [splitPendingByTy] at hp

private theorem nestedAbsBorrowMutPayloadOK_no_loanMut :
    ∀ {v : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty},
      nestedAbsBorrowMutPayloadOK v = Bool.true → v.lookup vh ≠ some (.loanMut ℓ τ) := by
  intro v; induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro vh ℓ τ hok h
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · cases hok <;> simp [Val.lookup] at h
    · cases hok
      all_goals (cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at h <;> cases h)
  | left w _ ih | right w _ ih | loanShr _ w ih =>
    intro vh ℓ τ hok h
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at h
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at h <;> try contradiction
      exact ih hok h
  | pair v₀ v₁ ih₀ ih₁ =>
    intro vh ℓ τ hok h
    simp only [nestedAbsBorrowMutPayloadOK, Bool.and_eq_true] at hok
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at h
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at h <;> try contradiction
      · exact ih₀ hok.1 h
      · exact ih₁ hok.2 h

theorem nestedAbsValNoNestedRef_splitPending_outer {R : List RegionVar} {v : Val} {τ : Ty}
    (hsplit : SplitPendingArgOK R v τ = Bool.true) :
    nestedAbsValNoNestedRef (splitPendingByTy R v τ).1 = Bool.true := by
  induction v generalizing τ with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOK] at hsplit <;> simp [splitPendingByTy, nestedAbsValNoNestedRef]
  | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOK] at hsplit; simp [splitPendingByTy, nestedAbsValNoNestedRef]
  | sym _ _ | bot _ | ignored _ => cases τ <;> simp [splitPendingByTy, nestedAbsValNoNestedRef]
  | symB _ _ => dsimp only [splitPendingByTy]; split <;> simp [nestedAbsValNoNestedRef]
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    rw [splitPendingByTy_loanMut_fst.1]; rfl
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTy, hsplit.1.1, ↓reduceIte]
      exact ih hsplit.2
    | _ => simp [SplitPendingArgOK] at hsplit
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simpa [splitPendingByTy, nestedAbsValNoNestedRef] using ih hsplit.2
    | _ => simp [SplitPendingArgOK] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp [splitPendingByTy, nestedAbsValNoNestedRef, ih₀ hsplit.1, ih₁ hsplit.2]
    | _ => simp [SplitPendingArgOK] at hsplit
  | borrowShr _ _ =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTy, hsplit.1.1.1.1, ↓reduceIte, nestedAbsValNoNestedRef]
    | _ => simp [SplitPendingArgOK] at hsplit
  | borrowRes _ _ | loanShr _ _ => cases τ <;> simp [SplitPendingArgOK] at hsplit

theorem nestedAbsValNoNestedRef_update_loanMut {v_rl v_rl' w : Val} {vh : ValHole}
    {ℓ : Loan} {τ : Ty} (hok : nestedAbsValNoNestedRef v_rl = Bool.true)
    (hvl : v_rl.lookup vh = some (.loanMut ℓ τ)) (hvu : v_rl.update vh w = some v_rl')
    (hw : nestedAbsValNoNestedRef w = Bool.true) :
    nestedAbsValNoNestedRef v_rl' = Bool.true := by
  induction v_rl generalizing vh v_rl' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact hw
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | borrowMut _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      exact absurd hvl (nestedAbsBorrowMutPayloadOK_no_loanMut hok)
  | left w₀ _ ih | right w₀ _ ih | loanShr _ w₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; dsimp only [nestedAbsValNoNestedRef]; exact ih hok hvl ha
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · simp only [nestedAbsValNoNestedRef, Bool.and_eq_true] at hok
      cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : v₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; simp only [nestedAbsValNoNestedRef, Bool.and_eq_true]; exact ⟨ih₀ hok.1 hvl ha, hok.2⟩
      · cases hb : v₁.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; simp only [nestedAbsValNoNestedRef, Bool.and_eq_true]; exact ⟨hok.1, ih₁ hok.2 hvl hb⟩

theorem id_lookup_update_of_insideAbs_false_local {Ω Ω' : State} {h : Hole} {u w : Val}
    (hia : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') :
    ∃ id v_r v_r', h.root = .id id ∧ Ω id = some v_r ∧
      v_r.lookup (holeToValHole h) = some u ∧ v_r.update (holeToValHole h) w = some v_r' ∧
      Ω' = Ω.set id v_r' := by
  have hrl := State.lookup_eq_root_valLookup Ω h
  rw [hlook] at hrl
  rcases hrc : h.root with id | ⟨aid, idx⟩
  · rw [hrc] at hrl
    simp only [Hole.ofRoot, State.lookup] at hrl
    cases hg : Ω id with
    | none => simp [hg] at hrl
    | some v_r =>
      simp only [hg, Option.bind_some] at hrl
      have hroot_lk : Ω.lookup (.ofRoot h.root) = some v_r := by simp [hrc, Hole.ofRoot, State.lookup, hg]
      obtain ⟨v_r', hv_upd, hΩ_upd⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_lk).mp hupd
      simp only [hrc, Hole.ofRoot, State.update] at hΩ_upd
      cases hΩ_upd
      exact ⟨id, v_r, v_r', rfl, hg, hrl.symm, hv_upd, rfl⟩
  · have hia' : h.insideAbs = Bool.true := by
      rw [← ofRoot_append_holeToValHole h, hrc, Hole.insideAbs_append]; rfl
    rw [hia'] at hia; cases hia

theorem abs_lookup_update_of_insideAbs_true_local {Ω Ω' : State} {h : Hole} {u w : Val}
    (hia : h.insideAbs = Bool.true) (hlook : Ω.lookup h = some u) (hupd : Ω.update h w = some Ω') :
    ∃ absId idx A v_r v_r', h.root = .abs absId idx ∧ Ω.findAbs? absId = some A ∧
      A.vals[idx]? = some v_r ∧ v_r.lookup (holeToValHole h) = some u ∧
      v_r.update (holeToValHole h) w = some v_r' ∧
      Ω' = Ω.updateAbsVals absId (A.vals.set idx v_r') := by
  have hrl := State.lookup_eq_root_valLookup Ω h
  rw [hlook] at hrl
  rcases hrc : h.root with id | ⟨aid, idx⟩
  · have hia' : h.insideAbs = Bool.false := by
      rw [← ofRoot_append_holeToValHole h, hrc, Hole.insideAbs_append]; rfl
    rw [hia'] at hia; cases hia
  · rw [hrc] at hrl
    simp only [Hole.ofRoot, State.lookup] at hrl
    cases hf : Ω.findAbs? aid with
    | none => simp [hf] at hrl
    | some A =>
      simp only [hf] at hrl
      cases hidx : A.vals[idx]? with
      | none => simp [hidx] at hrl
      | some v_r =>
        simp only [hidx, Option.bind_some] at hrl
        have hlt : idx < A.vals.length := (List.getElem?_eq_some_iff.mp hidx).1
        have hroot_lk : Ω.lookup (.ofRoot h.root) = some v_r := by
          simp [hrc, Hole.ofRoot, State.lookup, hf, hidx]
        obtain ⟨v_r', hv_upd, hΩ_upd⟩ := (State.update_eq_root_valUpdate_of_lookup hroot_lk).mp hupd
        simp only [hrc, Hole.ofRoot, State.update, hf, hlt] at hΩ_upd
        cases hΩ_upd
        exact ⟨aid, idx, A, v_r, v_r', rfl, hf, hidx, hrl.symm, hv_upd, rfl⟩

private theorem listSumCnt_set {cnt : Val → Nat} :
    ∀ {vs : List Val} {idx : Nat} {v_rl v_rl' : Val},
      vs[idx]? = some v_rl →
      listSumCnt cnt (vs.set idx v_rl') + cnt v_rl = listSumCnt cnt vs + cnt v_rl'
  | [], _, _, _, h => by cases h
  | v :: vs, 0, _, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [listSumCnt, List.set_cons_zero]; omega
  | v :: vs, idx + 1, v_rl, v_rl', h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := listSumCnt_set (cnt := cnt) (v_rl' := v_rl') h
    simp only [listSumCnt, List.set_cons_succ, List.map_cons, List.sum_cons] at ih ⊢; omega

private theorem absSumCnt_updateAbsVals {cnt : Val → Nat} {xs : List RegionAbs}
    {A : RegionAbs} {absId : AbsId} {vals' : List Val}
    (hnd : (xs.map RegionAbs.absId).Nodup) (hmem : A ∈ xs) (hAid : A.absId = absId) :
    absSumCnt cnt (xs.map fun B => if (B.absId == absId) = Bool.true then { B with vals := vals' } else B) +
      listSumCnt cnt A.vals = absSumCnt cnt xs + listSumCnt cnt vals' := by
  induction xs with
  | nil => cases hmem
  | cons B Bs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hne : ∀ C ∈ Bs, (C.absId == absId) = Bool.false := fun C hC =>
        beq_false_of_ne fun he => hnd.1 (hAid ▸ he ▸ List.mem_map_of_mem hC)
      have hmap_Bs : (Bs.map fun C => if (C.absId == absId) = Bool.true then { C with vals := vals' } else C) = Bs :=
        (List.map_congr_left fun C hC => by simp [hne C hC]).trans (List.map_id' Bs)
      simp only [absSumCnt, List.map_cons, List.sum_cons, hAid, beq_self_eq_true, ↓reduceIte, hmap_Bs]
      omega
    · have hB_ne : (B.absId == absId) = Bool.false :=
        beq_false_of_ne fun he => hnd.1 (by rw [he, ← hAid]; exact List.mem_map_of_mem hmem')
      have ih' := ih hnd.2 hmem'
      simp only [absSumCnt, List.map_cons, List.sum_cons, hB_ne, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
      omega

private theorem absSumCnt_updateAbs {cnt : Val → Nat} {xs : List RegionAbs}
    {A : RegionAbs} {pipeId : AbsId} {vals' : List Val} {projs' : List AbsProj}
    (hnd : (xs.map RegionAbs.absId).Nodup) (hmem : A ∈ xs) (hAid : A.absId = pipeId) :
    absSumCnt cnt (xs.map fun B => if (B.absId == pipeId) = Bool.true then { B with vals := vals', projs := projs' } else B) +
      listSumCnt cnt A.vals = absSumCnt cnt xs + listSumCnt cnt vals' := by
  induction xs with
  | nil => cases hmem
  | cons B Bs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hne : ∀ C ∈ Bs, (C.absId == pipeId) = Bool.false := fun C hC =>
        beq_false_of_ne fun he => hnd.1 (hAid ▸ he ▸ List.mem_map_of_mem hC)
      have hmap_Bs : (Bs.map fun C => if (C.absId == pipeId) = Bool.true then { C with vals := vals', projs := projs' } else C) = Bs :=
        (List.map_congr_left fun C hC => by simp [hne C hC]).trans (List.map_id' Bs)
      simp only [absSumCnt, List.map_cons, List.sum_cons, hAid, beq_self_eq_true, ↓reduceIte, hmap_Bs]
      omega
    · have hB_ne : (B.absId == pipeId) = Bool.false :=
        beq_false_of_ne fun he => hnd.1 (by rw [he, ← hAid]; exact List.mem_map_of_mem hmem')
      have ih' := ih hnd.2 hmem'
      simp only [absSumCnt, List.map_cons, List.sum_cons, hB_ne, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
      omega

private theorem val_lookup_cnt_le {cnt : Val → Nat}
    (hpair : ∀ a b, cnt (.pair a b) = cnt a + cnt b)
    (hleft : ∀ a τ, cnt (.left a τ) = cnt a)
    (hright : ∀ b τ, cnt (.right b τ) = cnt b)
    (hbm_le : ∀ ℓ a, cnt a ≤ cnt (.borrowMut ℓ a))
    (hls : ∀ ℓ a, cnt (.loanShr ℓ a) = cnt a) :
    ∀ {v u : Val} {vh : ValHole}, v.lookup vh = some u → cnt u ≤ cnt v := by
  intro v u vh hvl
  induction vh generalizing v u with
  | here => simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact Nat.le_refl _
  | step vh s ih =>
    cases hmid : v.lookup vh with
    | none => cases s <;> simp [Val.lookup, hmid] at hvl
    | some mid =>
      have ih_mid := ih hmid
      cases s <;> cases mid <;> simp only [Val.lookup, hmid, Option.some.injEq] at hvl <;> try contradiction
      · rename_i a b; rcases hvl with rfl; have := hpair a b; omega
      · rename_i a b; rcases hvl with rfl; have := hpair a b; omega
      · rename_i a τ_m; rcases hvl with rfl; have := hleft a τ_m; omega
      · rename_i b τ_m; rcases hvl with rfl; have := hright b τ_m; omega
      · rename_i ℓ_m a; rcases hvl with rfl; exact Nat.le_trans (hbm_le ℓ_m a) ih_mid
      · rename_i ℓ_m a; rcases hvl with rfl; have := hls ℓ_m a; omega

private theorem valHole_additive_gen {cnt : Val → Nat}
    (hpair : ∀ a b, cnt (.pair a b) = cnt a + cnt b)
    (hleft : ∀ a τ, cnt (.left a τ) = cnt a)
    (hright : ∀ b τ, cnt (.right b τ) = cnt b)
    (hbm : ∀ ℓ a b, cnt (.borrowMut ℓ a) + cnt b = cnt (.borrowMut ℓ b) + cnt a)
    (hls : ∀ ℓ a, cnt (.loanShr ℓ a) = cnt a) :
    ∀ {vh : ValHole} {v u w v' : Val},
      v.lookup vh = some u → v.update vh w = some v' → cnt v' + cnt u = cnt v + cnt w := by
  intro vh; induction vh with
  | here =>
    intro v u w v' hvl hvu
    simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
    simp only [Val.update, Option.some.injEq] at hvu; subst hvu; omega
  | step vh s ih =>
    intro v u w v' hvl hvu
    cases hmid : v.lookup vh with
    | none => cases s <;> simp [Val.lookup, hmid] at hvl
    | some mid =>
      cases s <;> cases mid <;> simp only [Val.lookup, Val.update, hmid, Option.some.injEq] at hvl hvu <;> try contradiction
      · rename_i a b; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hpair a b; have h2 := hpair w b; omega
      · rename_i a b; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hpair a b; have h2 := hpair a w; omega
      · rename_i a τ_m; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hleft a τ_m; have h2 := hleft w τ_m; omega
      · rename_i b τ_m; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hright b τ_m; have h2 := hright w τ_m; omega
      · rename_i ℓ_m a; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hbm ℓ_m a w; omega
      · rename_i ℓ_m a; rcases hvl with rfl; have h0 := ih hmid hvu; have h1 := hls ℓ_m a; have h2 := hls ℓ_m w; omega

private theorem listSumCnt_mem_le {cnt : Val → Nat} {vs : List Val} {v : Val} (hv : v ∈ vs) :
    cnt v ≤ listSumCnt cnt vs := by
  induction vs with
  | nil => cases hv
  | cons x xs ih =>
    dsimp only [listSumCnt] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hv with rfl | htl
    · omega
    · have := ih htl; omega

private theorem absSumCnt_mem_le {cnt : Val → Nat} {xs : List RegionAbs} {A : RegionAbs} (hA : A ∈ xs) :
    listSumCnt cnt A.vals ≤ absSumCnt cnt xs := by
  induction xs with
  | nil => cases hA
  | cons B Bs ih =>
    dsimp only [absSumCnt] at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hA with rfl | htl
    · omega
    · have := ih htl; omega

private theorem atMostOneOf_splitPending_gen {cnt : Val → Nat}
    (hpair : ∀ a b, cnt (.pair a b) = cnt a + cnt b)
    (hleft : ∀ a τ, cnt (.left a τ) = cnt a)
    (hright : ∀ b τ, cnt (.right b τ) = cnt b)
    (hbm : ∀ ℓ a b, cnt (.borrowMut ℓ a) + cnt b = cnt (.borrowMut ℓ b) + cnt a)
    (hls : ∀ ℓ a, cnt (.loanShr ℓ a) = cnt a)
    (hbot : ∀ τ, cnt (.bot τ) = 0)
    (hbm_split : ∀ ℓ_b w, cnt (.borrowMut ℓ_b w) = cnt (.borrowMut ℓ_b (.lit .unit)) + cnt w)
    {Ω Ω₁ Ω₂ : State} {h_loan h_borrow : Hole} {pipeId absId : AbsId} {idx : Nat}
    {A_outer A_pipe : RegionAbs} {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar}
    {pre_p suf_p : List AbsProj}
    (hall : Ω.AllUniqueAbs)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hia_loan : h_loan.insideAbs = Bool.true)
    (hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in))
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hroot : h_loan.root = .abs absId idx) (hfindO : Ω.findAbs? absId = some A_outer)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (hle : cnt (splitPendingByTy R_reg v_gb τ_in).1 +
      ((splitPendingByTy R_reg v_gb τ_in).2.1.map cnt).sum ≤ cnt v_gb)
    (hamo : AtMostOneOf cnt Ω) :
    AtMostOneOf cnt (Ω₂.updateAbs pipeId
      (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)) := by
  obtain ⟨id_b, v_rb, v_rb₁, _, hget_b, hvl_b, hvu_b, hΩ₁⟩ :=
    id_lookup_update_of_insideAbs_false_local hnotInAbs hbor hupd₁
  obtain ⟨absId₀, idx₀, A₀, v_rl, v_rl', hr_l, hfind_A₁, hidx, hvl_l, hvu_l, hΩ₂⟩ :=
    abs_lookup_update_of_insideAbs_true_local hia_loan hlook₁ hupd₂
  have hfind_A₀ : Ω.findAbs? absId₀ = some A₀ := by
    rw [hΩ₁] at hfind_A₁; simpa [State.set, State.findAbs?] using hfind_A₁
  rw [hroot] at hr_l; cases hr_l; rw [hfindO] at hfind_A₀; cases hfind_A₀
  have hA₀_mem : A_outer ∈ Ω.abs := List.mem_of_find?_eq_some hfindO
  have hA₀_id : A_outer.absId = absId := by simpa [State.findAbs?] using List.find?_some hfindO
  have hall₂ : Ω₂.AllUniqueAbs := by
    rw [hΩ₂, hΩ₁]; unfold State.AllUniqueAbs
    simp only [State.updateAbsVals, State.set, List.map_map, Function.comp_def]
    rw [show (Ω.abs.map fun B => (if (B.absId == absId) = Bool.true then { B with vals := A_outer.vals.set idx v_rl' } else B).absId) =
      Ω.abs.map RegionAbs.absId from List.map_congr_left fun B _ => by split <;> rfl]
    exact hall
  have hAp_mem : A_pipe ∈ Ω₂.abs := List.mem_of_find?_eq_some hpipe
  have hAp_id : A_pipe.absId = pipeId := by simpa [State.findAbs?] using List.find?_some hpipe
  have hvb : cnt v_rb₁ + cnt (.borrowMut ℓ v_gb) = cnt v_rb := by
    have := valHole_additive_gen hpair hleft hright hbm hls hvl_b hvu_b; rw [hbot] at this; omega
  have hvl_eq : cnt v_rl' + cnt (.loanMut ℓ τ_in) = cnt v_rl + cnt (splitPendingByTy R_reg v_gb τ_in).1 :=
    valHole_additive_gen hpair hleft hright hbm hls hvl_l hvu_l
  have hS₂ : absSumCnt cnt Ω₂.abs + cnt (.loanMut ℓ τ_in) =
      absSumCnt cnt Ω.abs + cnt (splitPendingByTy R_reg v_gb τ_in).1 := by
    have h1 := absSumCnt_updateAbsVals (cnt := cnt) (vals' := A_outer.vals.set idx v_rl') hall hA₀_mem hA₀_id
    have h2 := listSumCnt_set (cnt := cnt) (v_rl' := v_rl') hidx
    rw [hΩ₂, hΩ₁]; dsimp only [State.updateAbsVals, State.set] at h1 ⊢; omega
  have hSout : absSumCnt cnt (Ω₂.updateAbs pipeId
      (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).abs =
      absSumCnt cnt Ω₂.abs + ((splitPendingByTy R_reg v_gb τ_in).2.1.map cnt).sum := by
    have h1 := absSumCnt_updateAbs (cnt := cnt) (vals' := A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (projs' := pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2) hall₂ hAp_mem hAp_id
    have h2 : listSumCnt cnt (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1) =
        listSumCnt cnt A_pipe.vals + ((splitPendingByTy R_reg v_gb τ_in).2.1.map cnt).sum := by
      simp [listSumCnt, List.map_append, List.sum_append]
    dsimp only [State.updateAbs]; omega
  have hloan_le_S : cnt (.loanMut ℓ τ_in) ≤ absSumCnt cnt Ω.abs :=
    Nat.le_trans (val_lookup_cnt_le hpair hleft hright (fun ℓ_b a => by have := hbm_split ℓ_b a; omega) hls hvl_l)
      (Nat.le_trans (listSumCnt_mem_le (let ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hidx; heq ▸ List.getElem_mem hlt))
        (absSumCnt_mem_le hA₀_mem))
  have henv_eq : ∀ id', (Ω₂.updateAbs pipeId
      (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)) id' =
      if id' == id_b then some v_rb₁ else Ω id' := fun id' => by
    rw [hΩ₂, hΩ₁]; dsimp only [State.updateAbs, State.updateAbsVals]
    by_cases hid : id' = id_b
    · subst hid; simp only [beq_self_eq_true, ↓reduceIte]; exact State.set_self Ω id' v_rb₁
    · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte]; exact State.set_ne Ω v_rb₁ hid
  rcases hamo with ⟨h1, h2, h3, h4⟩
  by_cases hpos : 1 ≤ cnt (.borrowMut ℓ v_gb)
  · have hrb_pos : 1 ≤ cnt v_rb := by omega
    have hrb_le := h1 id_b v_rb hget_b
    have hS0 : absSumCnt cnt Ω.abs = 0 := by
      cases hs : absSumCnt cnt Ω.abs
      · rfl
      · exact False.elim (h4 ⟨⟨id_b, v_rb, hget_b, hrb_pos⟩, by omega⟩)
    have hl0 : cnt (.loanMut ℓ τ_in) = 0 := by omega
    have hbm_pos := hbm_split ℓ v_gb
    have hrb₁_0 : cnt v_rb₁ = 0 := by omega
    have hSout_le : absSumCnt cnt (Ω₂.updateAbs pipeId
        (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
        (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).abs ≤ 1 := by omega
    refine ⟨fun id' w hg => ?_, fun id₁ id₂ v₁ v₂ hne hg₁ hg₂ hp₁ => ?_, hSout_le, fun ⟨⟨id', w, hg, hwp⟩, _⟩ => ?_⟩
    · rw [henv_eq] at hg; split at hg
      · cases hg; omega
      · exact h1 id' w hg
    · rw [henv_eq] at hg₁ hg₂
      split at hg₁ <;> split at hg₂
      · cases hg₁; omega
      · cases hg₁; omega
      · cases hg₂; exact hrb₁_0
      · rename_i hn1 hn2
        have h1ne : id₁ ≠ id_b := fun he => hn1 (beq_iff_eq.mpr he)
        exact absurd (h2 id_b id₁ v_rb v₁ h1ne.symm hget_b hg₁ hrb_pos) (by omega)
    · rw [henv_eq] at hg; split at hg
      · cases hg; omega
      · rename_i hn; have hne : id' ≠ id_b := fun he => hn (beq_iff_eq.mpr he)
        have := h2 id_b id' v_rb w hne.symm hget_b hg hrb_pos; omega
  · have hbm0 : cnt (.borrowMut ℓ v_gb) = 0 := by omega
    have hvgb0 : cnt v_gb = 0 := by have := hbm_split ℓ v_gb; omega
    have hrb_eq : cnt v_rb₁ = cnt v_rb := by omega
    have hSout_le : absSumCnt cnt (Ω₂.updateAbs pipeId
        (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
        (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).abs ≤ absSumCnt cnt Ω.abs := by omega
    refine ⟨fun id' w hg => ?_, fun id₁ id₂ v₁ v₂ hne hg₁ hg₂ hp₁ => ?_, Nat.le_trans hSout_le h3,
        fun ⟨⟨id', w, hg, hwp⟩, hsa⟩ => ?_⟩
    · rw [henv_eq] at hg; split at hg
      · cases hg; rw [hrb_eq]; exact h1 id_b v_rb hget_b
      · exact h1 id' w hg
    · rw [henv_eq] at hg₁ hg₂
      split at hg₁ <;> split at hg₂
      · rename_i h_a h_b; exact absurd ((beq_iff_eq.mp h_a).trans (beq_iff_eq.mp h_b).symm) hne
      · cases hg₁; rename_i h_a _
        exact h2 id_b id₂ v_rb v₂ (fun h => hne ((beq_iff_eq.mp h_a).trans h)) hget_b hg₂ (by omega)
      · cases hg₂; rename_i _ h_b
        have := h2 id₁ id_b v₁ v_rb (fun h => hne (h.trans (beq_iff_eq.mp h_b).symm)) hg₁ hget_b hp₁; omega
      · exact h2 id₁ id₂ v₁ v₂ hne hg₁ hg₂ hp₁
    · rw [henv_eq] at hg; split at hg
      · cases hg; exact h4 ⟨⟨id_b, v_rb, hget_b, by omega⟩, by omega⟩
      · exact h4 ⟨⟨id', w, hg, hwp⟩, by omega⟩

private theorem nestedValContainsSymWithTy_lookup_imp {v u : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hvl : v.lookup vh = some u) (hc : nestedValContainsSymWithTy u σ τ = Bool.true) :
    nestedValContainsSymWithTy v σ τ = Bool.true := by
  induction vh generalizing v u with
  | here => simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl; exact hc
  | step vh s ih =>
    cases hmid : v.lookup vh with
    | none => cases s <;> simp [Val.lookup, hmid] at hvl
    | some mid =>
      apply ih hmid
      cases s <;> cases mid <;> simp only [Val.lookup, hmid, Option.some.injEq] at hvl <;> try contradiction
      all_goals subst hvl; simp [nestedValContainsSymWithTy, hc]

private theorem nestedValContainsSymWithTy_update_imp {v u w v' : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hvl : v.lookup vh = some u) (hvu : v.update vh w = some v')
    (hw : nestedValContainsSymWithTy w σ τ = Bool.true → nestedValContainsSymWithTy u σ τ = Bool.true)
    (hc : nestedValContainsSymWithTy v' σ τ = Bool.true) :
    nestedValContainsSymWithTy v σ τ = Bool.true := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact hw hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | borrowMut _ w₀ ih | left w₀ _ ih | right w₀ _ ih | loanShr _ w₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact hw hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; exact ih hvl ha hc
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; subst hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu; exact hw hc
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : v₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; simp only [nestedValContainsSymWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h | h; exact .inl (ih₀ hvl ha h); exact .inr h
      · cases hb : v₁.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; simp only [nestedValContainsSymWithTy, Bool.or_eq_true] at hc ⊢
        rcases hc with h | h; exact .inl h; exact .inr (ih₁ hvl hb h)

private theorem valContainsSym_update_imp {σ : SymId} :
    ∀ {v : Val} {vh : ValHole} {u v_new v' : Val},
      v.lookup vh = some u → v.update vh v_new = some v' →
      v_new.containsSym σ = Bool.false → v'.containsSym σ = Bool.true → v.containsSym σ = Bool.true := by
  intro v vh u v_new v' h1 h2 hn hc'
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at h2; subst h2; rw [hn] at hc'; cases hc'
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at h1 <;> cases h1
  | borrowMut _ w₀ ihv | left w₀ _ ihv | right w₀ _ ihv | loanShr _ w₀ ihv =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at h2; subst h2; rw [hn] at hc'; cases hc'
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at h1 <;> try contradiction
      cases ha : w₀.update vh' v_new <;> simp [Val.update_prepend, ha] at h2
      subst h2; exact ihv h1 ha hc'
  | pair v₀ v₁ ih0 ih1 =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.update, Option.some.injEq] at h2; subst h2; rw [hn] at hc'; cases hc'
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at h1 <;> try contradiction
      · cases ha : v₀.update vh' v_new <;> simp [Val.update_prepend, ha] at h2
        subst h2; simp only [Val.containsSym, Bool.or_eq_true] at hc' ⊢
        rcases hc' with h | h; exact .inl (ih0 h1 ha h); exact .inr h
      · cases hb : v₁.update vh' v_new <;> simp [Val.update_prepend, hb] at h2
        subst h2; simp only [Val.containsSym, Bool.or_eq_true] at hc' ⊢
        rcases hc' with h | h; exact .inl h; exact .inr (ih1 h1 hb h)

private theorem nodup_of_count_le_one {α : Type} [DecidableEq α] :
    ∀ (l : List α), (∀ x, l.count x ≤ 1) → l.Nodup
  | [], _ => .nil
  | x :: xs, hc => by
    rw [List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_of_count_le_one xs fun y => ?_⟩
    · have := hc x; have hp := List.count_pos_iff.mpr hm; simp at this; omega
    · have := hc y; simp only [List.count_cons] at this; split at this <;> omega

private theorem pipeProjs_symId_count_le (R : List RegionVar) (v : Val) (τ : Ty) (σ : SymId) :
    (((splitPendingByTy R v τ).2.2.filter (fun p => !p.isPending)).map AbsProj.symId).count σ ≤
      nestedCountSym σ v := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _
  | borrowRes _ _ | ignored _ | loanShr _ _ =>
    cases τ <;> simp [splitPendingByTy]
  | borrowShr _ _ =>
    cases τ <;> simp [splitPendingByTy]; split <;> simp
  | loanMut _ _ =>
    cases τ <;> simp [splitPendingByTy]
    split <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows]
  | symB s _ =>
    dsimp only [splitPendingByTy]; split
    · simp only [List.filter_cons, AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows,
        Bool.or_self, Bool.not_false, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
        List.count_cons, List.count_nil, AbsProj.symId, nestedCountSym]
      by_cases hs : σ = s <;> simp [hs, Ne.symm]
    · simp
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTy]; split
      · simp
      · exact ih τ'
    | _ => simp [splitPendingByTy]
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ => simpa [splitPendingByTy, nestedCountSym] using ih τ₀
    | _ => simp [splitPendingByTy]
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ => simpa [splitPendingByTy, nestedCountSym] using ih τ₁
    | _ => simp [splitPendingByTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTy, List.filter_append, List.map_append, List.count_append, nestedCountSym]
      exact Nat.add_le_add (ih₀ τ₀) (ih₁ τ₁)
    | _ => simp [splitPendingByTy]

private theorem pipeProjs_symId_nodup_of_uniqueSym {R : List RegionVar} {v : Val} {τ : Ty}
    (_hsplit : SplitPendingArgOK R v τ = Bool.true)
    (huniq : ∀ σ, nestedCountSym σ v ≤ 1) :
    (((splitPendingByTy R v τ).2.2.filter (fun p => !p.isPending)).map AbsProj.symId).Nodup :=
  nodup_of_count_le_one _ fun σ => Nat.le_trans (pipeProjs_symId_count_le R v τ σ) (huniq σ)

private theorem pipeProjs_pending_count_le (R : List RegionVar) (v : Val) (τ : Ty) (ℓ_r : Loan) :
    (((splitPendingByTy R v τ).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?).map
      (fun (p : SlotKey × DataTy) => match p.1 with | .pending ℓ' _ => ℓ' | _ => 0)).count ℓ_r ≤
      v.countLoanMut ℓ_r := by
  induction v generalizing τ with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _
  | borrowRes _ _ | ignored _ | loanShr _ _ =>
    cases τ <;> simp [splitPendingByTy]
  | borrowShr _ _ =>
    cases τ <;> simp [splitPendingByTy]; split <;> simp
  | symB _ _ =>
    dsimp only [splitPendingByTy]; split <;>
      simp [List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?, List.filterMap_nil]
  | loanMut ℓ₀ τ₀ =>
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTy]; split
      · simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.pendingProjBorrowsSlotData?]
        cases giveBackDataTy? R τ₀ <;> simp only [Option.map_none, Option.map_some,
          List.map_nil, List.map_cons, List.count_nil, List.count_cons,
          Val.countLoanMut, beq_iff_eq]
        · omega
        · by_cases he : ℓ₀ = ℓ_r <;> simp [he, Ne.symm]
      · simp
    | _ => simp [splitPendingByTy]
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      dsimp only [splitPendingByTy]; split
      · simp
      · exact Nat.le_trans (ih τ') (by simp [Val.countLoanMut])
    | _ => simp [splitPendingByTy]
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ => simpa [splitPendingByTy, Val.countLoanMut] using ih _
    | _ => simp [splitPendingByTy]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [splitPendingByTy, List.filterMap_append, List.map_append, List.count_append, Val.countLoanMut]
      exact Nat.add_le_add (ih₀ τ₀) (ih₁ τ₁)
    | _ => simp [splitPendingByTy]

private theorem pipeProjs_pending_nodup_of_uniqueLoanMut {R : List RegionVar} {v : Val} {τ : Ty}
    (huniq : ∀ ℓ_r, v.countLoanMut ℓ_r ≤ 1) :
    ((splitPendingByTy R v τ).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup := by
  let f : SlotKey × DataTy → Loan := fun p => match p.1 with | .pending ℓ' _ => ℓ' | _ => 0
  have hnd : (((splitPendingByTy R v τ).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?).map f).Nodup :=
    nodup_of_count_le_one _ fun ℓ_r => Nat.le_trans (pipeProjs_pending_count_le R v τ ℓ_r) (huniq ℓ_r)
  exact hnd.of_map f fun _ _ hne he => hne (congrArg f he)

theorem mem_list_set_imp {α : Type} :
    ∀ {xs : List α} {idx : Nat} {w x : α}, x ∈ xs.set idx w → x = w ∨ x ∈ xs
  | [], _, _, _, h => by cases h
  | y :: ys, 0, w, x, h => by
    simp only [List.set_cons_zero, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (.tail _ h)
  | y :: ys, n + 1, w, x, h => by
    simp only [List.set_cons_succ, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inr (.head _)
    · rcases mem_list_set_imp h with rfl | h'
      · exact .inl rfl
      · exact .inr (.tail _ h')

private theorem nodup_of_map_fst_local {α β : Type} :
    ∀ {xs : List (α × β)}, (xs.map Prod.fst).Nodup → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map.mpr ⟨x, hm, rfl⟩), nodup_of_map_fst_local h.2⟩

theorem nodup_map_inj_local {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by obtain ⟨y, hy, he⟩ := List.mem_map.mp hm; exact h.1 ((hinj y x he) ▸ hy), nodup_map_inj_local hinj h.2⟩

private theorem valContainsSym_of_nestedValContainsSymWithTy {σ : SymId} {τ : Ty} :
    ∀ {w : Val}, nestedValContainsSymWithTy w σ τ = Bool.true → w.containsSym σ = Bool.true
  | .sym σ' τ', hw => by
    simp only [nestedValContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
    simp [Val.containsSym, hw.1]
  | .symB σ' τ', hw => by
    simp only [nestedValContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hw
    simp [Val.containsSym, hw.1]
  | .pair v₀ v₁, hw => by
    simp only [nestedValContainsSymWithTy, Bool.or_eq_true] at hw
    simp only [Val.containsSym, Bool.or_eq_true]
    rcases hw with h | h
    · exact .inl (valContainsSym_of_nestedValContainsSymWithTy h)
    · exact .inr (valContainsSym_of_nestedValContainsSymWithTy h)
  | .left v _, hw | .right v _, hw | .borrowMut _ v, hw | .loanShr _ v, hw =>
    valContainsSym_of_nestedValContainsSymWithTy (w := v) hw

private theorem valContainsSym_lookup_imp {σ : SymId} :
    ∀ {v u : Val} {vh : ValHole}, v.lookup vh = some u → u.containsSym σ = Bool.true → v.containsSym σ = Bool.true
  | v, u, .here, h1, h2 => by simp only [Val.lookup, Option.some.injEq] at h1; subst h1; exact h2
  | v, u, .step vh s, h1, h2 => by
    cases hm : v.lookup vh with
    | none => cases s <;> simp [Val.lookup, hm] at h1
    | some mid =>
      apply valContainsSym_lookup_imp (vh := vh) hm
      cases s <;> cases mid <;> simp only [Val.lookup, hm, Option.some.injEq] at h1 <;> try contradiction
      all_goals subst h1; simp [Val.containsSym, h2]

private theorem valContainsSym_iff_nestedCountSym_pos {σ : SymId} :
    ∀ (w : Val), w.containsSym σ = Bool.true ↔ 1 ≤ nestedCountSym σ w
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => by
    simp [Val.containsSym, nestedCountSym]
  | .sym σ' _ | .symB σ' _ => by
    simp only [Val.containsSym, nestedCountSym, beq_iff_eq]
    by_cases h : σ = σ' <;> simp [h, Ne.symm]
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v =>
    valContainsSym_iff_nestedCountSym_pos v
  | .pair v₀ v₁ => by
    simp only [Val.containsSym, Bool.or_eq_true, nestedCountSym,
      valContainsSym_iff_nestedCountSym_pos v₀, valContainsSym_iff_nestedCountSym_pos v₁]
    omega

private theorem filterMap_projBorrows_filter_nonPending :
    ∀ (ps : List AbsProj),
      ps.filterMap AbsProj.projBorrowsSlotData? =
      (ps.filter (fun p => !p.isPending)).filterMap AbsProj.projBorrowsSlotData?
  | [] => rfl
  | q :: qs => by
    have ih := filterMap_projBorrows_filter_nonPending qs
    cases q with
    | projBorrows σ τ R =>
      have hnp : (!AbsProj.isPending (.projBorrows σ τ R)) = Bool.true := rfl
      simp only [List.filter_cons, hnp, ↓reduceIte, List.filterMap_cons, AbsProj.projBorrowsSlotData?]
      cases giveBackDataTy? R τ <;> simp [ih]
    | projLoans _ _ _ =>
      simp only [List.filter_cons, AbsProj.isPending, AbsProj.isPendingProjLoans,
        AbsProj.isPendingProjBorrows, Bool.or_self, Bool.not_false, ↓reduceIte,
        List.filterMap_cons, AbsProj.projBorrowsSlotData?]
      exact ih
    | pendingProjLoans _ _ _ =>
      simp only [List.filter_cons, AbsProj.isPending, AbsProj.isPendingProjLoans,
        AbsProj.isPendingProjBorrows, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.filterMap_cons, AbsProj.projBorrowsSlotData?]
      exact ih
    | pendingProjBorrows _ _ _ =>
      simp only [List.filter_cons, AbsProj.isPending, AbsProj.isPendingProjLoans,
        AbsProj.isPendingProjBorrows, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.filterMap_cons, AbsProj.projBorrowsSlotData?]
      exact ih

private theorem projBorrowsSlotData_nodup_of_symId_nodup :
    ∀ ps : List AbsProj, (∀ p ∈ ps, ∃ σ τ_s R', p = .projBorrows σ τ_s R') →
      (ps.map AbsProj.symId).Nodup → (ps.filterMap AbsProj.projBorrowsSlotData?).Nodup
  | [], _, _ => .nil
  | q :: qs, hps, hnds => by
    rw [List.map_cons, List.nodup_cons] at hnds
    obtain ⟨σ, τ_s, R', rfl⟩ := hps q (.head _)
    dsimp only [List.filterMap_cons, AbsProj.projBorrowsSlotData?]
    cases giveBackDataTy? R' τ_s with
    | none => exact projBorrowsSlotData_nodup_of_symId_nodup qs (fun r hr => hps r (.tail _ hr)) hnds.2
    | some dty =>
      rw [Option.map_some, List.nodup_cons]
      refine ⟨fun hm => ?_, projBorrowsSlotData_nodup_of_symId_nodup qs (fun r hr => hps r (.tail _ hr)) hnds.2⟩
      rw [List.mem_filterMap] at hm; obtain ⟨r, hr, hrq⟩ := hm
      obtain ⟨σ', τ', R'', rfl⟩ := hps r (.tail _ hr)
      simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hrq
      obtain ⟨_, _, heq⟩ := hrq
      have hSlot := (Prod.mk.inj heq).1
      have heqs : σ' = σ := by cases hSlot; rfl
      exact hnds.1 (heqs ▸ List.mem_map.mpr ⟨.projBorrows σ' τ' R'', hr, rfl⟩)

private theorem countLoanMut_le_nestedCountLoanMut (ℓ' : Loan) :
    ∀ v : Val, v.countLoanMut ℓ' ≤ nestedCountLoanMut ℓ' v
  | .loanMut l _ => by by_cases h : l = ℓ' <;> simp [Val.countLoanMut, nestedCountLoanMut, h]
  | .pair a b => by
    simp only [Val.countLoanMut, nestedCountLoanMut]
    exact Nat.add_le_add (countLoanMut_le_nestedCountLoanMut ℓ' a) (countLoanMut_le_nestedCountLoanMut ℓ' b)
  | .left w _ | .right w _ | .borrowMut _ w | .loanShr _ w =>
    countLoanMut_le_nestedCountLoanMut ℓ' w
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .symB _ _ | .ignored _ => by simp [Val.countLoanMut, nestedCountLoanMut]

private theorem regionAbsLoanMutTys_count_le_listSumCnt (B : RegionAbs) (ℓ' : Loan) :
    ((regionAbsLoanMutTys B).map Prod.fst).count ℓ' ≤ listSumCnt (nestedCountLoanMut ℓ') B.vals := by
  have hval_eq : ∀ v : Val, v.countLoanMut ℓ' = ((activeLoanMutTys v).map Prod.fst).count ℓ' := fun v => by
    induction v with
    | loanMut l _ => by_cases h : l = ℓ' <;> simp [Val.countLoanMut, activeLoanMutTys, h, Ne.symm]
    | pair _ _ i0 i1 => simp [Val.countLoanMut, activeLoanMutTys, i0, i1, List.map_append, List.count_append]
    | left _ _ i | right _ _ i | borrowMut _ _ i | loanShr _ _ i => simpa [Val.countLoanMut, activeLoanMutTys] using i
    | _ => simp [Val.countLoanMut, activeLoanMutTys]
  have hce : B.countLoanMut ℓ' = ((regionAbsLoanMutTys B).map Prod.fst).count ℓ' := by
    dsimp only [RegionAbs.countLoanMut, regionAbsLoanMutTys]
    induction B.vals with
    | nil => simp
    | cons x xs ih => simp [hval_eq, List.map_append, List.count_append, ih]
  have hvc : ∀ v : Val, v.countLoanMut ℓ' ≤ nestedCountLoanMut ℓ' v := fun v => by
    induction v with
    | loanMut l _ => by_cases h : l = ℓ' <;> simp [Val.countLoanMut, nestedCountLoanMut, h]
    | pair _ _ i0 i1 => simp only [Val.countLoanMut, nestedCountLoanMut]; omega
    | left _ _ i | right _ _ i | borrowMut _ _ i | loanShr _ _ i =>
      simpa [Val.countLoanMut, nestedCountLoanMut] using i
    | _ => simp [Val.countLoanMut, nestedCountLoanMut]
  have hcn_le : B.countLoanMut ℓ' ≤ listSumCnt (nestedCountLoanMut ℓ') B.vals := by
    dsimp only [RegionAbs.countLoanMut, listSumCnt]
    induction B.vals with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; have := hvc x; omega
  exact hce ▸ hcn_le

private theorem loansMutData_map_fst_eq (B : RegionAbs) :
    B.loansMutData.map Prod.fst = (regionAbsLoanMutTys B).map Prod.fst := by
  have hval : ∀ v : Val, v.activeLoansMutData.map Prod.fst = (activeLoanMutTys v).map Prod.fst := fun v => by
    induction v with
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ => rfl
    | loanMut _ _ => rfl
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | pair _ _ ih0 ih1 => simp [Val.activeLoansMutData, activeLoanMutTys, List.map_append, ih0, ih1]
  dsimp only [RegionAbs.loansMutData, regionAbsLoanMutTys]
  induction B.vals with
  | nil => rfl
  | cons v vs ih => simp only [List.flatMap_cons, List.map_append, ih, hval v]

private theorem regionAbsBorrowMutTys_count_le_listSumCnt (B : RegionAbs) (ℓ' : Loan) :
    ((regionAbsBorrowMutTys B).map Prod.fst).count ℓ' ≤ listSumCnt (Val.countBorrowMut ℓ') B.vals := by
  have hval_le : ∀ v : Val, ((activeBorrowMutTys v).map Prod.fst).count ℓ' ≤ v.countBorrowMut ℓ' := fun v => by
    induction v with
    | borrowMut l u =>
      by_cases h : l = ℓ'
      · subst h; simp [Val.countBorrowMut, activeBorrowMutTys]
      · simp [Val.countBorrowMut, activeBorrowMutTys, h, Ne.symm h]
    | pair _ _ i0 i1 => simp only [Val.countBorrowMut, activeBorrowMutTys, List.map_append, List.count_append]; omega
    | left _ _ i | right _ _ i | loanShr _ _ i => simpa [Val.countBorrowMut, activeBorrowMutTys] using i
    | _ => simp [Val.countBorrowMut, activeBorrowMutTys]
  dsimp only [regionAbsBorrowMutTys, listSumCnt]
  induction B.vals with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons]
    have := hval_le x; omega

private theorem borrowsMutData_map_fst_eq (B : RegionAbs) :
    B.borrowsMutData.map Prod.fst = (regionAbsBorrowMutTys B).map Prod.fst := by
  have hval : ∀ v : Val, v.activeBorrowsMutData.map Prod.fst = (activeBorrowMutTys v).map Prod.fst := fun v => by
    induction v with
    | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
    | symB _ _ | ignored _ | loanMut _ _ => rfl
    | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
    | pair _ _ ih0 ih1 => simp [Val.activeBorrowsMutData, activeBorrowMutTys, List.map_append, ih0, ih1]
  dsimp only [RegionAbs.borrowsMutData, regionAbsBorrowMutTys]
  induction B.vals with
  | nil => rfl
  | cons v vs ih => simp only [List.flatMap_cons, List.map_append, ih, hval v]

theorem nestedReorgWF_preserves_splitPendingMutBorrow
    {Ω Ω₁ Ω₂ : State} {ρ : SemEnv Eff} {h_loan h_borrow : Hole}
    {pipeId absId : AbsId} {idx : Nat} {A_outer A_pipe : RegionAbs}
    {ℓ : Loan} {τ_in : Ty} {v_gb : Val} {R_reg : List RegionVar} {pre_p suf_p : List AbsProj}
    (hwf : NestedReorgWF Ω ρ)
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ_in))
    (hia_loan : h_loan.insideAbs = Bool.true)
    (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
    (hnotInAbs : h_borrow.insideAbs = Bool.false)
    (hborTy : τ_in.hasBorrows = Bool.true ∧ τ_in.flatMut = Bool.true)
    (hvalid : v_gb.canSplitPendingMut = Bool.true)
    (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.update h_loan (splitPendingByTy R_reg v_gb τ_in).1 = some Ω₂)
    (hroot : h_loan.root = .abs absId idx) (hfindO : Ω.findAbs? absId = some A_outer)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (habs_ne_pipe : absId ≠ pipeId)
    (hpending : A_pipe.projs = pre_p ++ [.pendingProjBorrows ℓ τ_in R_reg] ++ suf_p)
    (huniqLoan : h_loan.UniqueAbsIn Ω) (huniqPipe : Ω₂.UniqueAbsAt pipeId)
    (hnoOtherPend : ∀ B ∈ Ω₂.abs, ∀ p ∈ (if B.absId == pipeId then pre_p ++ suf_p else B.projs),
      ¬ (p.isPendingProjBorrows = Bool.true ∧
        (p.containsLoan ℓ = Bool.true ∨
          ∃ ℓ' τ' R', AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧
            p.containsLoan ℓ' = Bool.true)))
    (hsplitOK : SplitPendingArgOK R_reg v_gb τ_in = Bool.true)
    (hwaitsPipe : (match h_loan.root with | .abs absId _ => A_pipe.waitsOn.contains absId | _ => Bool.true) = Bool.true)
    (hnoDupPipeProj : ∀ σ τ R, AbsProj.projBorrows σ τ R ∈ (splitPendingByTy R_reg v_gb τ_in).2.2 →
      (SlotKey.symProj σ R) ∉ A_pipe.projBorrowsData.map Prod.fst)
    {ρ_out : SemEnv Eff} (hvars : ∀ x, ρ_out.vars.lookup? x = ρ.vars.lookup? x) :
    NestedReorgWF ((Ω₂.updateAbs pipeId
      (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
      (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)).updateAbsNoPureShr
        pipeId (A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb)) ρ_out := by
  have hdisj : h_loan.Disjoint h_borrow := by
    rcases Hole.trichotomy_of_lookup_isAtomic hloan (Val.isAtomic_loanMut ℓ) hbor with ⟨vh, rfl⟩ | hd
    · rw [Hole.insideAbs_append, hnotInAbs] at hia_loan; cases hia_loan
    · exact hd
  have hlook₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ_in) := by
    rw [State.lookup_of_update_disjoint hdisj.symm hupd₁, hloan]
  obtain ⟨id_b, v_rb, v_rb₁, _, hget_b, hvl_b, hvu_b, hΩ₁⟩ :=
    id_lookup_update_of_insideAbs_false_local hnotInAbs hbor hupd₁
  obtain ⟨absId₀, idx₀, A₀, v_rl, v_rl', hr_l, hfind_A₁, hidx, hvl_l, hvu_l, hΩ₂⟩ :=
    abs_lookup_update_of_insideAbs_true_local hia_loan hlook₁ hupd₂
  have hfind_A₀ : Ω.findAbs? absId₀ = some A₀ := by
    rw [hΩ₁] at hfind_A₁; simpa [State.set, State.findAbs?] using hfind_A₁
  rw [hroot] at hr_l; cases hr_l; rw [hfindO] at hfind_A₀; cases hfind_A₀
  have hA₀_mem : A_outer ∈ Ω.abs := List.mem_of_find?_eq_some hfindO
  have hA₀_id : A_outer.absId = absId := by simpa [State.findAbs?] using List.find?_some hfindO
  have hall₁ : Ω₁.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₁]; exact hwf.allUniqueAbs
  have hall₂ : Ω₂.AllUniqueAbs := by
    unfold State.AllUniqueAbs; rw [State.abs_map_absId_update hupd₂]; exact hall₁
  have hAp_mem : A_pipe ∈ Ω₂.abs := List.mem_of_find?_eq_some hpipe
  have hAp_id : A_pipe.absId = pipeId := by simpa [State.findAbs?] using List.find?_some hpipe
  let Ω_mid := Ω₂.updateAbs pipeId
    (A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1)
    (pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2)
  let Ω_out := Ω_mid.updateAbsNoPureShr pipeId (A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb)
  have hcounts := splitPendingByTy_counts hsplitOK
  have hpipeV := splitPendingByTy_pipeVals_props hsplitOK
  have hpipeP := splitPendingByTy_pipeProjs_props (R := R_reg) (v := v_gb) (τ := τ_in)
  have hall_out : (Ω_out.abs.map RegionAbs.absId).Nodup := by
    dsimp only [Ω_out]; rw [State.abs_map_absId_updateAbsNoPureShr]
    dsimp only [Ω_mid, State.updateAbs]; rw [List.map_map]
    rw [show (Ω₂.abs.map (RegionAbs.absId ∘ fun B => if (B.absId == pipeId) = Bool.true then _ else B)) =
      Ω₂.abs.map RegionAbs.absId from List.map_congr_left fun B _ => by simp only [Function.comp_def]; split <;> rfl]
    exact hall₂
  have list_nat_sum_zero : ∀ {xs : List Nat}, (∀ x ∈ xs, x = 0) → xs.sum = 0 := by
    intro xs hxs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [hxs x (.head _), ih fun y hy => hxs y (.tail _ hy)]
  have hamo_nps : ∀ {cnt : Val → Nat}, AtMostOneOf cnt Ω_mid → AtMostOneOf cnt Ω_out := by
    intro cnt ⟨h1, h2, h3, h4⟩
    have hsum : absSumCnt cnt Ω_out.abs = absSumCnt cnt Ω_mid.abs := by
      simp only [Ω_out, State.updateAbsNoPureShr, absSumCnt, List.map_map, Function.comp_def]
      congr 1; refine List.map_congr_left fun B _ => by split <;> rfl
    exact ⟨h1, h2, by simpa [hsum] using h3, fun ⟨a, b⟩ => h4 ⟨a, by simpa [hsum] using b⟩⟩
  have huniqSym' : ∀ σ, AtMostOneOf (nestedCountSym σ) Ω_out := fun σ => by
    have hle_s : nestedCountSym σ (splitPendingByTy R_reg v_gb τ_in).1 +
        ((splitPendingByTy R_reg v_gb τ_in).2.1.map (nestedCountSym σ)).sum ≤ nestedCountSym σ v_gb := by
      have h0 : ((splitPendingByTy R_reg v_gb τ_in).2.1.map (nestedCountSym σ)).sum = 0 :=
        list_nat_sum_zero fun n hn => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
          exact (hpipeV w hw).2.2.2.2.2.2.1 σ
      rw [h0, Nat.add_zero]; exact hcounts.1 σ
    exact hamo_nps (atMostOneOf_splitPending_gen (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => Nat.add_comm _ _) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => (Nat.zero_add _).symm)
      hwf.allUniqueAbs hnotInAbs hbor hupd₁ hia_loan hlook₁ hupd₂ hroot hfindO hpipe hle_s (hwf.uniqueSym σ))
  have huniqLoan' : ∀ ℓ', AtMostOneOf (nestedCountLoanMut ℓ') Ω_out := fun ℓ' => by
    have hle_l : nestedCountLoanMut ℓ' (splitPendingByTy R_reg v_gb τ_in).1 +
        ((splitPendingByTy R_reg v_gb τ_in).2.1.map (nestedCountLoanMut ℓ')).sum ≤ nestedCountLoanMut ℓ' v_gb := by
      have h0 : ((splitPendingByTy R_reg v_gb τ_in).2.1.map (nestedCountLoanMut ℓ')).sum = 0 :=
        list_nat_sum_zero fun n hn => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hn
          exact (hpipeV w hw).2.2.2.2.2.2.2.1 ℓ'
      rw [h0, Nat.add_zero]; exact hcounts.2.1 ℓ'
    exact hamo_nps (atMostOneOf_splitPending_gen (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ => Nat.add_comm _ _) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => (Nat.zero_add _).symm)
      hwf.allUniqueAbs hnotInAbs hbor hupd₁ hia_loan hlook₁ hupd₂ hroot hfindO hpipe hle_l (hwf.uniqueLoanMut ℓ'))
  have huniqBor' : ∀ ℓ', AtMostOneOf (Val.countBorrowMut ℓ') Ω_out := fun ℓ' => by
    exact hamo_nps (atMostOneOf_splitPending_gen (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun ℓ₀ a b => by simp only [Val.countBorrowMut]; split <;> omega)
      (fun _ _ => rfl) (fun _ => rfl)
      (fun ℓ₀ w => by simp only [Val.countBorrowMut]; split <;> omega)
      hwf.allUniqueAbs hnotInAbs hbor hupd₁ hia_loan hlook₁ hupd₂ hroot hfindO hpipe (hcounts.2.2.1 ℓ')
      (hwf.uniqueBorrowMut ℓ'))
  have hAp_pending_mem : AbsProj.pendingProjBorrows ℓ τ_in R_reg ∈ A_pipe.projs := by
    rw [hpending]; simp
  have hreorg_core : ReorgITreeM (E := Eff) (R := PUnit) .llbcSharp Ω Ω_out (fun _ => .panic)
      (applyReorgSplitPendingMutITree Ω h_loan h_borrow pipeId ℓ τ_in R_reg pre_p suf_p (fun _ => .panic)) :=
    .splitPendingMutBorrow hloan hia_loan hbor hnotInBor hnotInAbs hborTy
      hvalid hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hwaitsPipe
  obtain ⟨_, hls_out, hclean_out⟩ := ReorgITreeM.preserves_loanShr hreorg_core hwf.allUniqueAbs hwf.uniqueLoanShr hwf.loanShrClean
  have hebl_out := hreorg_core.preserves_envBorrowsHaveLoan hwf.envBorrowsHaveLoan
  have hpp_out := ReorgITreeM.splitPendingMutBorrow_preserves_pendingProjWF (E := Eff) (R := PUnit) (_k := fun _ => .panic)
    hloan hia_loan hbor hnotInAbs hvalid hupd₁ hupd₂ hpipe hpending huniqLoan huniqPipe hsplitOK hnoOtherPend hwf.pendingProjWF
  have hwo_out := ReorgITreeM.preserves_waitsOnWF hreorg_core
    ⟨hwf.waitsTargetsExist, hwf.waitsIrrefl, hwf.waitsNodup, hwf.waitsAcyclic⟩
  have hAp_in_Ω : A_pipe ∈ Ω.abs := by
    have hmem2 := hAp_mem; rw [hΩ₂, hΩ₁] at hmem2
    obtain ⟨B, hB, hBeq⟩ := List.mem_map.mp hmem2
    have hB_id : B.absId = pipeId := by
      have : (if (B.absId == absId) = Bool.true then { B with vals := A_outer.vals.set idx v_rl' } else B).absId = B.absId := by split <;> rfl
      rw [← hAp_id, ← hBeq]; exact this.symm
    have hB_ne : (B.absId == absId) = Bool.false := beq_false_of_ne (hB_id ▸ habs_ne_pipe.symm)
    simp only [hB_ne, Bool.false_eq_true, ↓reduceIte] at hBeq
    subst hBeq; exact hB
  have hAbs_cases : ∀ B' ∈ Ω_out.abs, ∃ B₀ ∈ Ω.abs, B'.absId = B₀.absId ∧
      (B'.vals = B₀.vals ∨
        (B₀ = A_outer ∧ B'.vals = A_outer.vals.set idx v_rl' ∧ B'.absId ≠ pipeId) ∨
        (B₀ = A_pipe ∧ B'.vals = A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1 ∧ B'.absId = pipeId)) ∧
      (B'.projs = B₀.projs ∨
        (B₀ = A_pipe ∧ B'.projs = pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧ B'.absId = pipeId)) := by
    intro B' hB'
    obtain ⟨B_mid, hB_mid, rfl⟩ := List.mem_map.mp hB'
    have hnps_id : ∀ C : RegionAbs,
        (if (C.absId == pipeId) = Bool.true then
          { C with noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb } else C).absId = C.absId :=
      fun C => by split <;> rfl
    have hnps_vals : ∀ C : RegionAbs,
        (if (C.absId == pipeId) = Bool.true then
          { C with noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb } else C).vals = C.vals :=
      fun C => by split <;> rfl
    have hnps_projs : ∀ C : RegionAbs,
        (if (C.absId == pipeId) = Bool.true then
          { C with noPureShr := A_pipe.noPureShr || !noShrPipeSymB R_reg v_gb } else C).projs = C.projs :=
      fun C => by split <;> rfl
    obtain ⟨B₂, hB₂, rfl⟩ := List.mem_map.mp hB_mid
    have hB₂' := hB₂; rw [hΩ₂, hΩ₁] at hB₂'
    obtain ⟨B₀, hB₀, hB₂_eq⟩ := List.mem_map.mp hB₂'
    have hB₂_id : B₂.absId = B₀.absId := by rw [← hB₂_eq]; split <;> rfl
    have hB'_id : (if (B₂.absId == pipeId) = Bool.true then
        { B₂ with
          vals := A_pipe.vals ++ (splitPendingByTy R_reg v_gb τ_in).2.1,
          projs := pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2 } else B₂).absId = B₂.absId := by split <;> rfl
    rw [hnps_id, hnps_vals, hnps_projs]
    by_cases hp : (B₂.absId == pipeId) = Bool.true
    · have hB₂_Ap : B₂ = A_pipe := abs_eq_of_nodup hall₂ hB₂ hAp_mem ((beq_iff_eq.mp hp).trans hAp_id.symm)
      have hB₀_id : B₀.absId = pipeId := hB₂_id.symm.trans (beq_iff_eq.mp hp)
      have hB₀_ne : (B₀.absId == absId) = Bool.false := beq_false_of_ne (hB₀_id ▸ habs_ne_pipe.symm)
      simp only [hB₀_ne, Bool.false_eq_true, ↓reduceIte] at hB₂_eq
      have hB₀_Ap : B₀ = A_pipe := hB₂_eq.trans hB₂_Ap
      refine ⟨B₀, hB₀, (by rw [hB'_id, hB₂_id]), .inr (.inr ⟨hB₀_Ap, by simp [hp], (by rw [hB'_id, hB₂_id, hB₀_id])⟩),
        .inr ⟨hB₀_Ap, by simp [hp], (by rw [hB'_id, hB₂_id, hB₀_id])⟩⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have hB₀_ne_pipe : B₀.absId ≠ pipeId := fun he => hp (beq_iff_eq.mpr (hB₂_id.trans he))
      by_cases ha : (B₀.absId == absId) = Bool.true
      · have hBA : B₀ = A_outer := abs_eq_of_nodup hwf.allUniqueAbs hB₀ hA₀_mem ((beq_iff_eq.mp ha).trans hA₀_id.symm)
        rw [← hB₂_eq]; simp only [ha, ↓reduceIte]
        exact ⟨B₀, hB₀, rfl, .inr (.inl ⟨hBA, by simp, hB₀_ne_pipe⟩), .inl rfl⟩
      · rw [← hB₂_eq]; simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact ⟨B₀, hB₀, rfl, .inl rfl, .inl rfl⟩
  have hcontains_vals_sym : ∀ σ, Ω_out.containsValsSym σ → Ω.containsValsSym σ := by
    intro σ hc
    rcases hc with ⟨id', v', hg', hvc⟩ | ⟨B', hB', hBc⟩
    · dsimp only [Ω_out, Ω_mid] at hg'; rw [hΩ₂, hΩ₁] at hg'
      change (Ω.set id_b v_rb₁) id' = some v' at hg'
      by_cases hid : id' = id_b
      · subst hid; rw [State.set_self] at hg'; cases hg'
        exact .inl ⟨id', v_rb, hget_b,
          valContainsSym_update_imp hvl_b hvu_b rfl hvc⟩
      · rw [State.set_ne Ω v_rb₁ hid] at hg'; exact .inl ⟨id', v', hg', hvc⟩
    · rw [RegionAbs.containsValsSym, List.any_eq_true] at hBc
      obtain ⟨v', hv', hvc⟩ := hBc
      obtain ⟨B₀, hB₀, _, hvals, _⟩ := hAbs_cases B' hB'
      rcases hvals with hv_eq | ⟨hBA, hv_eq, _⟩ | ⟨hBA, hv_eq, _⟩
      · exact .inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨v', hv_eq ▸ hv', hvc⟩⟩
      · rw [hv_eq] at hv'
        rcases mem_list_set_imp hv' with hv_eq' | hv₀
        · have hsym_v : nestedCountSym σ (splitPendingByTy R_reg v_gb τ_in).1 ≤ nestedCountSym σ v_gb := hcounts.1 σ
          have hpos : 1 ≤ nestedCountSym σ v_rl' := (valContainsSym_iff_nestedCountSym_pos v_rl').mp (hv_eq' ▸ hvc)
          have hadd := valHole_additive_gen (cnt := nestedCountSym σ)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => Nat.add_comm _ _) (fun _ _ => rfl) hvl_l hvu_l
          have h0_l : nestedCountSym σ (.loanMut ℓ τ_in) = 0 := rfl
          by_cases hrl_pos : 1 ≤ nestedCountSym σ v_rl
          · refine .inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨v_rl, ?_, (valContainsSym_iff_nestedCountSym_pos v_rl).mpr hrl_pos⟩⟩
            rw [hBA]; exact let ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hidx; heq ▸ List.getElem_mem hlt
          · have hvgb_pos : 1 ≤ nestedCountSym σ v_gb := by omega
            refine .inl ⟨id_b, v_rb, hget_b, ?_⟩
            have hadd_b := valHole_additive_gen (cnt := nestedCountSym σ)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => Nat.add_comm _ _) (fun _ _ => rfl) hvl_b hvu_b
            have h0_b : nestedCountSym σ (.borrowMut ℓ v_gb) = nestedCountSym σ v_gb := rfl
            have h0_bot : nestedCountSym σ (.bot (.refMut 0 v_gb.ty)) = 0 := rfl
            exact (valContainsSym_iff_nestedCountSym_pos v_rb).mpr (by omega)
        · exact .inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨v', hBA ▸ hv₀, hvc⟩⟩
      · rw [hv_eq, List.mem_append] at hv'
        rcases hv' with hv₀ | hv_p
        · exact .inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨v', hBA ▸ hv₀, hvc⟩⟩
        · rcases (hpipeV v' hv_p).1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> simp [Val.containsSym] at hvc
  have hprojLoans_eq : ∀ B' ∈ Ω_out.abs, ∀ B₀,
      (B'.projs = B₀.projs ∨
        (B₀ = A_pipe ∧ B'.projs = pre_p ++ suf_p ++ (splitPendingByTy R_reg v_gb τ_in).2.2 ∧ B'.absId = pipeId)) →
      B'.projLoansData = B₀.projLoansData ∧ B'.pendingProjLoansData = B₀.pendingProjLoansData := by
    intro B' _ B₀ hpr
    rcases hpr with heq | ⟨rfl, hpreq, _⟩
    · simp [RegionAbs.projLoansData, RegionAbs.pendingProjLoansData, heq]
    · have hp_pl : ((splitPendingByTy R_reg v_gb τ_in).2.2.filterMap AbsProj.projLoansSlotData?) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro p hp
        rcases hpipeP p hp with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
      have hp_ppl : ((splitPendingByTy R_reg v_gb τ_in).2.2.filterMap AbsProj.pendingProjLoansSlotData?) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro p hp
        rcases hpipeP p hp with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
      dsimp only [RegionAbs.projLoansData, RegionAbs.pendingProjLoansData]
      rw [hpreq, hpending]
      simp only [List.filterMap_append, List.filterMap_cons, AbsProj.projLoansSlotData?,
        AbsProj.pendingProjLoansSlotData?, List.filterMap_nil, List.append_nil, hp_pl, hp_ppl]
      exact ⟨trivial, trivial⟩
  refine {
    allUniqueAbs := hall_out
    uniqueSym := huniqSym'
    uniqueLoanMut := huniqLoan'
    uniqueBorrowMut := huniqBor'
    uniqueLoanShr := hls_out
    loanShrClean := hclean_out
    envBorrowsHaveLoan := hebl_out
    symWT := fun σ τ hst => by
      rw [hvars (.sym σ)]
      refine hwf.symWT σ τ ?_
      rcases hst with ⟨id', v', hg', hvc⟩ | ⟨B', hB', v', hv', hvc⟩
      · rw [hΩ₂, hΩ₁] at hg'
        change (Ω.set id_b v_rb₁) id' = some v' at hg'
        by_cases hid : id' = id_b
        · subst hid; rw [State.set_self] at hg'; cases hg'
          exact .inl ⟨id', v_rb, hget_b, nestedValContainsSymWithTy_update_imp hvl_b hvu_b (fun h => by simp [nestedValContainsSymWithTy] at h) hvc⟩
        · rw [State.set_ne Ω v_rb₁ hid] at hg'; exact .inl ⟨id', v', hg', hvc⟩
      · obtain ⟨B₀, hB₀, _, hvals, _⟩ := hAbs_cases B' hB'
        rcases hvals with hv_eq | ⟨hBA, hv_eq, _⟩ | ⟨hBA, hv_eq, _⟩
        · exact .inr ⟨B₀, hB₀, v', hv_eq ▸ hv', hvc⟩
        · rw [hv_eq] at hv'
          rcases mem_list_set_imp hv' with rfl | hv₀
          · by_cases hin : nestedValContainsSymWithTy (splitPendingByTy R_reg v_gb τ_in).1 σ τ = Bool.true
            · exact .inl ⟨id_b, v_rb, hget_b, nestedValContainsSymWithTy_lookup_imp hvl_b (hcounts.2.2.2 σ τ hin)⟩
            · exact .inr ⟨B₀, hB₀, v_rl, (hBA ▸ (let ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hidx; heq ▸ List.getElem_mem hlt)),
                nestedValContainsSymWithTy_update_imp hvl_l hvu_l (fun h => absurd h hin) hvc⟩
          · exact .inr ⟨B₀, hB₀, v', hBA ▸ hv₀, hvc⟩
        · rw [hv_eq, List.mem_append] at hv'
          rcases hv' with hv₀ | hv_p
          · exact .inr ⟨B₀, hB₀, v', hBA ▸ hv₀, hvc⟩
          · rcases (hpipeV v' hv_p).1 with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> simp [nestedValContainsSymWithTy] at hvc
    absNoNestedRef := fun B' hB' w hw => by
      obtain ⟨B₀, hB₀, _, hvals, _⟩ := hAbs_cases B' hB'
      rcases hvals with hv_eq | ⟨hBA, hv_eq, _⟩ | ⟨hBA, hv_eq, _⟩
      · exact hwf.absNoNestedRef B₀ hB₀ w (hv_eq ▸ hw)
      · rw [hv_eq] at hw
        rcases mem_list_set_imp hw with rfl | hw₀
        · exact nestedAbsValNoNestedRef_update_loanMut
            (hwf.absNoNestedRef B₀ hB₀ v_rl (hBA ▸ (let ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hidx; heq ▸ List.getElem_mem hlt)))
            hvl_l hvu_l (nestedAbsValNoNestedRef_splitPending_outer hsplitOK)
        · exact hwf.absNoNestedRef B₀ hB₀ w (hBA ▸ hw₀)
      · rw [hv_eq, List.mem_append] at hw
        rcases hw with hw₀ | hw_p
        · exact hwf.absNoNestedRef B₀ hB₀ w (hBA ▸ hw₀)
        · exact (hpipeV w hw_p).2.2.2.2.1
    inSlotNodup := fun B' hB' => by
      have hlm_nd : ((regionAbsLoanMutTys B').map Prod.fst).Nodup := by
        refine nodup_of_count_le_one _ fun ℓ' => ?_
        have hs := (huniqLoan' ℓ').2.2.1
        have hle_b : ((regionAbsLoanMutTys B').map Prod.fst).count ℓ' ≤ absSumCnt (nestedCountLoanMut ℓ') Ω_out.abs :=
          Nat.le_trans (regionAbsLoanMutTys_count_le_listSumCnt B' ℓ') (absSumCnt_mem_le hB')
        omega
      have hlm_nd' : B'.loansMutData.Nodup :=
        nodup_of_map_fst_local ((loansMutData_map_fst_eq B') ▸ hlm_nd)
      obtain ⟨B₀, hB₀, _, _, hpr⟩ := hAbs_cases B' hB'
      obtain ⟨hpl_eq, _⟩ := hprojLoans_eq B' hB' B₀ hpr
      have hnd₀ := hwf.inSlotNodup B₀ hB₀
      dsimp only [RegionAbs.inSlotData] at hnd₀ ⊢
      rw [List.nodup_append] at hnd₀ ⊢
      rw [hpl_eq]
      refine ⟨nodup_map_inj_local (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl) hlm_nd', hnd₀.2.1, fun a ha b hb heq => ?_⟩
      subst heq
      obtain ⟨_, _, h1⟩ := List.mem_map.mp ha
      change a ∈ B₀.projLoansData at hb
      dsimp only [RegionAbs.projLoansData] at hb; rw [List.mem_filterMap] at hb
      obtain ⟨p, _, hp⟩ := hb
      cases p <;> simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hp <;> try contradiction
      obtain ⟨_, _, hp⟩ := hp; rw [← hp] at h1; cases (Prod.mk.inj h1).1
    outSlotNodup := fun B' hB' => by
      have hbm_nd : ((regionAbsBorrowMutTys B').map Prod.fst).Nodup := by
        refine nodup_of_count_le_one _ fun ℓ' => ?_
        have hs := (huniqBor' ℓ').2.2.1
        have hle_b : ((regionAbsBorrowMutTys B').map Prod.fst).count ℓ' ≤ absSumCnt (Val.countBorrowMut ℓ') Ω_out.abs :=
          Nat.le_trans (regionAbsBorrowMutTys_count_le_listSumCnt B' ℓ') (absSumCnt_mem_le hB')
        omega
      have hbm_nd' : B'.borrowsMutData.Nodup :=
        nodup_of_map_fst_local ((borrowsMutData_map_fst_eq B') ▸ hbm_nd)
      obtain ⟨B₀, hB₀, _, _, hpr⟩ := hAbs_cases B' hB'
      have hnd₀ := hwf.outSlotNodup B₀ hB₀
      have hpb_nd' : B'.projBorrowsData.Nodup := by
        rcases hpr with heq | ⟨hBA, hpreq, _⟩
        · dsimp only [RegionAbs.projBorrowsData]; rw [heq]; exact (List.nodup_append.mp hnd₀).2.1
        · dsimp only [RegionAbs.projBorrowsData]; rw [hpreq, List.filterMap_append, List.nodup_append]
          have hpre_sub : ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).Sublist A_pipe.projBorrowsData := by
            dsimp only [RegionAbs.projBorrowsData]; rw [hpending]
            simp only [List.filterMap_append, List.filterMap_cons, AbsProj.projBorrowsSlotData?, List.filterMap_nil, List.append_nil]
            exact List.Sublist.refl _
          have hpre_nd : ((pre_p ++ suf_p).filterMap AbsProj.projBorrowsSlotData?).Nodup :=
            hpre_sub.nodup (hBA ▸ (List.nodup_append.mp hnd₀).2.1)
          have hpp_sym : ∀ σ, nestedCountSym σ v_gb ≤ 1 := fun σ => by
            have := (hwf.uniqueSym σ).1 id_b v_rb hget_b
            have hle_b := val_lookup_cnt_le (cnt := nestedCountSym σ)
              (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl) hvl_b
            exact Nat.le_trans hle_b this
          have hpp_nd : ((splitPendingByTy R_reg v_gb τ_in).2.2.filterMap AbsProj.projBorrowsSlotData?).Nodup := by
            have hnd_sym := pipeProjs_symId_nodup_of_uniqueSym hsplitOK hpp_sym
            rw [filterMap_projBorrows_filter_nonPending]
            refine projBorrowsSlotData_nodup_of_symId_nodup _ (fun p hp => ?_) hnd_sym
            rw [List.mem_filter] at hp
            rcases hpipeP p hp.1 with ⟨σ, τ_s, rfl, _⟩ | ⟨ℓ_r, τ_r, rfl, _⟩
            · exact ⟨σ, τ_s, R_reg, rfl⟩
            · simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hp
          refine ⟨hpre_nd, hpp_nd, fun a ha b hb heq => ?_⟩
          subst heq
          rw [List.mem_filterMap] at hb; obtain ⟨p, hp, hpq⟩ := hb
          rcases hpipeP p hp with ⟨σ, τ_s, rfl, _⟩ | ⟨_, _, rfl, _⟩
          · simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hpq
            obtain ⟨_, _, hEq⟩ := hpq
            have ha' := hpre_sub.subset ha
            have hmem_fst : SlotKey.symProj σ R_reg ∈ A_pipe.projBorrowsData.map Prod.fst :=
              List.mem_map.mpr ⟨_, ha', by rw [← hEq]⟩
            exact hnoDupPipeProj σ τ_s R_reg hp hmem_fst
          · simp [AbsProj.projBorrowsSlotData?] at hpq
      dsimp only [RegionAbs.outSlotData]; rw [List.nodup_append]
      refine ⟨nodup_map_inj_local (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl) hbm_nd', hpb_nd', fun a ha b hb heq => ?_⟩
      subst heq
      obtain ⟨_, _, h1⟩ := List.mem_map.mp ha
      dsimp only [RegionAbs.projBorrowsData] at hb; rw [List.mem_filterMap] at hb
      obtain ⟨p, _, hp⟩ := hb
      cases p <;> simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hp <;> try contradiction
      obtain ⟨_, _, hp⟩ := hp; rw [← hp] at h1; cases (Prod.mk.inj h1).1
    waitsIrrefl := hwo_out.irrefl
    waitsNodup := hwo_out.nodup
    waitsTargetsExist := hwo_out.targets_exist
    waitsAcyclic := hwo_out.acyclic
    pendingLoanTy := hpp_out.loan_ty
    pendingBorrowTy := hpp_out.borrow_ty
    pendingInSlotNodup := fun B' hB' => by
      obtain ⟨B₀, hB₀, _, _, hpr⟩ := hAbs_cases B' hB'
      rw [(hprojLoans_eq B' hB' B₀ hpr).2]
      exact hwf.pendingInSlotNodup B₀ hB₀
    pendingOutSlotNodup := fun B' hB' => by
      obtain ⟨B₀, hB₀, _, _, hpr⟩ := hAbs_cases B' hB'
      have hnd₀ := hwf.pendingOutSlotNodup B₀ hB₀
      rcases hpr with heq | ⟨hBA, hpreq, _⟩
      · dsimp only [RegionAbs.pendingProjBorrowsData]; rw [heq]; exact hnd₀
      · dsimp only [RegionAbs.pendingProjBorrowsData] at hnd₀ ⊢
        rw [hpreq, List.filterMap_append, List.nodup_append]
        have hpre_sub : ((pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?).Sublist
            B₀.pendingProjBorrowsData := by
          dsimp only [RegionAbs.pendingProjBorrowsData]; rw [hBA, hpending]
          simp only [List.filterMap_append, List.filterMap_cons, List.append_assoc,
            AbsProj.pendingProjBorrowsSlotData?]
          exact (List.Sublist.refl _).append (by cases giveBackDataTy? R_reg τ_in <;> simp)
        have hpre_nd : ((pre_p ++ suf_p).filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup :=
          hpre_sub.nodup hnd₀
        have hpp_lm : ∀ ℓ_r, v_gb.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by
          have h1 := (hwf.uniqueLoanMut ℓ_r).1 id_b v_rb hget_b
          have hle_b := val_lookup_cnt_le (cnt := nestedCountLoanMut ℓ_r)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => Nat.le_refl _)
            (fun _ _ => rfl) hvl_b
          dsimp only [nestedCountLoanMut] at hle_b
          have hvc := countLoanMut_le_nestedCountLoanMut ℓ_r v_gb
          omega
        have hpp_nd : ((splitPendingByTy R_reg v_gb τ_in).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup :=
          pipeProjs_pending_nodup_of_uniqueLoanMut hpp_lm
        refine ⟨hpre_nd, hpp_nd, fun a ha b hb heq => ?_⟩
        subst heq
        rw [List.mem_filterMap] at ha hb
        obtain ⟨p_old, hp_old, hq_old⟩ := ha
        obtain ⟨p_new, hp_new, hq_new⟩ := hb
        rcases hpipeP p_new hp_new with ⟨_, _, rfl, _⟩ | ⟨ℓ', τ', rfl, _⟩
        · simp [AbsProj.pendingProjBorrowsSlotData?] at hq_new
        · cases p_old with
          | pendingProjBorrows ℓ_o τ_o R_o =>
            simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hq_old hq_new
            obtain ⟨_, _, hEq₁⟩ := hq_old
            obtain ⟨_, _, hEq₂⟩ := hq_new
            have hℓ_eq : ℓ_o = ℓ' := by
              have := hEq₁.trans hEq₂.symm; cases this; rfl
            have hnp := hnoOtherPend B₀ (hBA ▸ hAp_mem) (.pendingProjBorrows ℓ_o τ_o R_o)
            simp only [hBA, hAp_id, beq_self_eq_true, ↓reduceIte] at hnp
            exact hnp hp_old ⟨rfl, .inr ⟨ℓ', τ', R_reg, hp_new, by simp [AbsProj.containsLoan, hℓ_eq]⟩⟩
          | _ => simp [AbsProj.pendingProjBorrowsSlotData?] at hq_old
    pendingProjWF := hpp_out
  }

/-! ### Part 2A: Pure Slot, Table, & Output Helpers for `splitPendingOuter` / `splitPendingPipe` -/

theorem splitPendingByTy_fst_activeLoanMutTys_ok {R : List RegionVar} {v : Val} {τ : Ty}
    (hsplit : SplitPendingArgOK R v τ = Bool.true) :
    ∀ p ∈ activeLoanMutTys (splitPendingByTy R v τ).1, LoanSplitTyOK R p.2 := by
  induction v generalizing τ with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOK] at hsplit <;> simp [splitPendingByTy, activeLoanMutTys]
  | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOK] at hsplit; simp [splitPendingByTy, activeLoanMutTys]
  | borrowShr _ _ =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTy, hsplit.1.1.1.1, ↓reduceIte, activeLoanMutTys]
      intro _ hp; cases hp
    | _ => simp [SplitPendingArgOK] at hsplit
  | borrowRes _ _ | loanShr _ _ | bot _ =>
    cases τ <;> simp [SplitPendingArgOK] at hsplit
  | sym _ _ | ignored _ => cases τ <;> simp [splitPendingByTy, activeLoanMutTys]
  | symB _ _ => dsimp only [splitPendingByTy]; split <;> simp [activeLoanMutTys]
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, hb⟩
    intro p hp; rw [splitPendingByTy_loanMut_fst.1] at hp
    simp [activeLoanMutTys] at hp; rcases hp with rfl
    exact loanSplitTyOK_of_bool hb
  | borrowMut _ w ih =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTy, hsplit.1.1, ↓reduceIte]
      exact ih hsplit.2
    | _ => simp [SplitPendingArgOK] at hsplit
  | left w _ ih | right w _ ih =>
    cases τ with
    | sum _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simpa [splitPendingByTy, activeLoanMutTys] using ih hsplit.2
    | _ => simp [SplitPendingArgOK] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair _ _ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      intro p hp; simp only [splitPendingByTy, activeLoanMutTys, List.mem_append] at hp
      rcases hp with hp | hp; exact ih₀ hsplit.1 p hp; exact ih₁ hsplit.2 p hp
    | _ => simp [SplitPendingArgOK] at hsplit

theorem val_update_loanMut_preserves_props {v v' w : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hok : nestedAbsValNoNestedRef v = Bool.true)
    (hvl : v.lookup vh = some (.loanMut ℓ τ)) (hvu : v.update vh w = some v')
    (hbm : activeBorrowMutTys w = [])
    (hls : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false)
    (hbr : ∀ ℓ', w.containsBorrowShrRes ℓ' = Bool.false) :
    v'.activeBorrowsMutData = v.activeBorrowsMutData ∧
    (∀ ℓ', v'.containsLoanShr ℓ' = v.containsLoanShr ℓ') ∧
    (∀ ℓ', v'.containsBorrowShrRes ℓ' = v.containsBorrowShrRes ℓ') ∧
    (NestedShrTriple [v'] = NestedShrTriple [v] ∨ True) ∧
    (∃ xs₀ xs₁, activeLoanMutTys v = xs₀ ++ [(ℓ, τ)] ++ xs₁ ∧
      activeLoanMutTys v' = xs₀ ++ activeLoanMutTys w ++ xs₁) := by
  have hbm_d : w.activeBorrowsMutData = [] := by
    have : ∀ u : Val, activeBorrowMutTys u = [] → u.activeBorrowsMutData = [] := by
      intro u hu; induction u <;> simp_all [activeBorrowMutTys, Val.activeBorrowsMutData]
    exact this w hbm
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | loanMut ℓ' τ' =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hvl; cases hvl
      simp only [Val.update, Option.some.injEq] at hvu; subst hvu
      exact ⟨by simp [hbm_d, Val.activeBorrowsMutData],
        fun ℓ' => by simp [Val.containsLoanShr, hls ℓ'],
        fun ℓ' => by simp [Val.containsBorrowShrRes, hbr ℓ'],
        .inr trivial,
        ⟨[], [], rfl, by simp⟩⟩
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | borrowMut _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      exact absurd hvl (nestedAbsBorrowMutPayloadOK_no_loanMut hok)
  | left w₀ τ₁ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; obtain ⟨hb1, hl1, hr1, _, ⟨xs₀, xs₁, hlo, hlo'⟩⟩ := ih hok hvl ha
      exact ⟨by simpa [Val.activeBorrowsMutData] using hb1, hl1, hr1, .inr trivial, ⟨xs₀, xs₁, hlo, hlo'⟩⟩
  | right w₀ τ₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; obtain ⟨hb1, hl1, hr1, _, ⟨xs₀, xs₁, hlo, hlo'⟩⟩ := ih hok hvl ha
      exact ⟨by simpa [Val.activeBorrowsMutData] using hb1, hl1, hr1, .inr trivial, ⟨xs₀, xs₁, hlo, hlo'⟩⟩
  | loanShr ℓs w₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; obtain ⟨hb1, hl1, hr1, _, ⟨xs₀, xs₁, hlo, hlo'⟩⟩ := ih hok hvl ha
      exact ⟨by simpa [Val.activeBorrowsMutData] using hb1,
        fun ℓ' => by simp [Val.containsLoanShr, hl1 ℓ'],
        fun ℓ' => by simp [Val.containsBorrowShrRes, hr1 ℓ'], .inr trivial, ⟨xs₀, xs₁, hlo, hlo'⟩⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · simp only [nestedAbsValNoNestedRef, Bool.and_eq_true] at hok
      cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : v₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; obtain ⟨hb1, hl1, hr1, _, ⟨xs₀, xs₁, hlo, hlo'⟩⟩ := ih₀ hok.1 hvl ha
        exact ⟨by simp [Val.activeBorrowsMutData, hb1],
          fun ℓ' => by simp [Val.containsLoanShr, hl1 ℓ'],
          fun ℓ' => by simp [Val.containsBorrowShrRes, hr1 ℓ'],
          .inr trivial,
          ⟨xs₀, xs₁ ++ activeLoanMutTys v₁,
            by simp [activeLoanMutTys, hlo, List.append_assoc],
            by simp [activeLoanMutTys, hlo', List.append_assoc]⟩⟩
      · cases hb : v₁.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; obtain ⟨hb1, hl1, hr1, _, ⟨xs₀, xs₁, hlo, hlo'⟩⟩ := ih₁ hok.2 hvl hb
        exact ⟨by simp [Val.activeBorrowsMutData, hb1],
          fun ℓ' => by simp [Val.containsLoanShr, hl1 ℓ'],
          fun ℓ' => by simp [Val.containsBorrowShrRes, hr1 ℓ'],
          .inr trivial,
          ⟨activeLoanMutTys v₀ ++ xs₀, xs₁,
            by simp [activeLoanMutTys, hlo, List.append_assoc],
            by simp [activeLoanMutTys, hlo', List.append_assoc]⟩⟩

private theorem valShrNodes_not_of_noLoanShr :
    ∀ {u : Val}, (∀ ℓ', u.containsLoanShr ℓ' = Bool.false) → ∀ {ℓ' p}, ¬ valShrNodes u ℓ' p := by
  intro u
  induction u with
  | loanShr ℓ' _ _ => intro hu _ _ _; have := hu ℓ'; simp [Val.containsLoanShr] at this
  | pair a b iha ihb =>
    intro hu ℓ' p h; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hu
    rcases h with ⟨q, _, hq⟩ | ⟨q, _, hq⟩
    · exact iha (fun ℓ₀ => (hu ℓ₀).1) hq
    · exact ihb (fun ℓ₀ => (hu ℓ₀).2) hq
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    intro hu _ _ ⟨_, _, hq⟩; exact ih hu hq
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro _ _ _ h; exact h

private theorem valShrTriples_not_of_noLoanShr :
    ∀ {u : Val}, (∀ ℓ', u.containsLoanShr ℓ' = Bool.false) → ∀ {ℓ_s p ℓ'}, ¬ valShrTriples u ℓ_s p ℓ' := by
  intro u
  induction u with
  | loanShr ℓ' _ _ => intro hu _ _ _ _; have := hu ℓ'; simp [Val.containsLoanShr] at this
  | pair a b iha ihb =>
    intro hu ℓ_s p ℓ' h; simp only [Val.containsLoanShr, Bool.or_eq_false_iff] at hu
    rcases h with h | h
    · exact iha (fun ℓ₀ => (hu ℓ₀).1) h
    · exact ihb (fun ℓ₀ => (hu ℓ₀).2) h
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    intro hu _ _ _ h; exact ih hu h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => intro _ _ _ _ h; exact h

theorem valShrNodes_update_loanMut {v v' w : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hok : nestedAbsValNoNestedRef v = Bool.true)
    (hvl : v.lookup vh = some (.loanMut ℓ τ)) (hvu : v.update vh w = some v')
    (hls : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ {ℓ' p}, valShrNodes v' ℓ' p → valShrNodes v ℓ' p := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | loanMut ℓ₀ τ₀ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu
      intro ℓ' p h; exact False.elim (valShrNodes_not_of_noLoanShr hls h)
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | borrowMut _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      exact absurd hvl (nestedAbsBorrowMutPayloadOK_no_loanMut hok)
  | left w₀ _ ih | right w₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ' p ⟨q, hq, hqn⟩; exact ⟨q, hq, ih hok hvl ha hqn⟩
  | loanShr ℓs w₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ' p h
      rcases h with h | h; exact .inl h; exact .inr (ih hok hvl ha h)
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · simp only [nestedAbsValNoNestedRef, Bool.and_eq_true] at hok
      cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : v₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; intro ℓ' p h; rcases h with ⟨q, hq, hqn⟩ | h
        · exact .inl ⟨q, hq, ih₀ hok.1 hvl ha hqn⟩
        · exact .inr h
      · cases hb : v₁.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; intro ℓ' p h; rcases h with h | ⟨q, hq, hqn⟩
        · exact .inl h
        · exact .inr ⟨q, hq, ih₁ hok.2 hvl hb hqn⟩

theorem valShrTriples_update_loanMut {v v' w : Val} {vh : ValHole} {ℓ : Loan} {τ : Ty}
    (hok : nestedAbsValNoNestedRef v = Bool.true)
    (hvl : v.lookup vh = some (.loanMut ℓ τ)) (hvu : v.update vh w = some v')
    (hls : ∀ ℓ', w.containsLoanShr ℓ' = Bool.false) :
    ∀ {ℓ_s p ℓ'}, valShrTriples v' ℓ_s p ℓ' → valShrTriples v ℓ_s p ℓ' := by
  induction v generalizing vh v' with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | loanMut ℓ₀ τ₀ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp only [Val.update, Option.some.injEq] at hvu; subst hvu
      intro ℓ_s p ℓ' h; exact False.elim (valShrTriples_not_of_noLoanShr hls h)
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none] at hvl <;> cases hvl
  | borrowMut _ _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, _, rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      exact absurd hvl (nestedAbsBorrowMutPayloadOK_no_loanMut hok)
  | left w₀ _ ih | right w₀ _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ_s p ℓ' h; exact ih hok hvl ha h
  | loanShr ℓs w₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      cases ha : w₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
      subst hvu; intro ℓ_s p ℓ' h
      rcases h with ⟨h1, h2⟩ | h
      · exact .inl ⟨h1, valShrNodes_update_loanMut (by simpa [nestedAbsValNoNestedRef] using hok) hvl ha hls h2⟩
      · exact .inr (ih hok hvl ha h)
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ, vh', rfl⟩
    · simp [Val.lookup] at hvl
    · simp only [nestedAbsValNoNestedRef, Bool.and_eq_true] at hok
      cases δ <;> simp only [Val.lookup_prepend, Val.lookup, Option.bind_none, Option.bind_some] at hvl <;> try contradiction
      · cases ha : v₀.update vh' w <;> simp [Val.update_prepend, ha] at hvu
        subst hvu; intro ℓ_s p ℓ' h; rcases h with h | h; exact .inl (ih₀ hok.1 hvl ha h); exact .inr h
      · cases hb : v₁.update vh' w <;> simp [Val.update_prepend, hb] at hvu
        subst hvu; intro ℓ_s p ℓ' h; rcases h with h | h; exact .inl h; exact .inr (ih₁ hok.2 hvl hb h)

private theorem mem_outSlotData_slotKey {A : RegionAbs} {sk : SlotKey} {dty : DataTy}
    (h : (sk, dty) ∈ A.outSlotData) : (∃ ℓ, sk = .loan ℓ) ∨ (∃ σ R, sk = .symProj σ R) := by
  dsimp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData] at h
  rcases List.mem_append.mp h with hm | hm
  · obtain ⟨p, _, hp⟩ := List.mem_map.mp hm; cases hp; exact .inl ⟨p.1, rfl⟩
  · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hm
    cases p with
    | projBorrows σ τ R =>
      simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hp
      rcases hp with ⟨_, _, hEq⟩; cases (Prod.mk.inj hEq).1; exact .inr ⟨σ, R, rfl⟩
    | _ => simp [AbsProj.projBorrowsSlotData?] at hp

private theorem mem_pendingProjBorrowsData_slotKey {A : RegionAbs} {sk : SlotKey} {dty : DataTy}
    (h : (sk, dty) ∈ A.pendingProjBorrowsData) : ∃ ℓ R, sk = .pending ℓ R := by
  dsimp only [RegionAbs.pendingProjBorrowsData] at h
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp h
  cases p with
  | pendingProjBorrows ℓ τ R =>
    simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hp
    rcases hp with ⟨_, _, hEq⟩; cases (Prod.mk.inj hEq).1; exact ⟨ℓ, R, rfl⟩
  | _ => simp [AbsProj.pendingProjBorrowsSlotData?] at hp

theorem allOutSlotData_nodup {A : RegionAbs}
    (h1 : A.outSlotData.Nodup) (h2 : A.pendingProjBorrowsData.Nodup) :
    A.allOutSlotData.Nodup := by
  dsimp only [RegionAbs.allOutSlotData]
  rw [List.nodup_append]
  refine ⟨h1, h2, fun ⟨sk, dty⟩ ha b hb he => ?_⟩
  subst he
  obtain ⟨ℓ', R', hEq⟩ := mem_pendingProjBorrowsData_slotKey hb
  rcases mem_outSlotData_slotKey ha with ⟨ℓ, rfl⟩ | ⟨σ, R, rfl⟩ <;> cases hEq

private theorem symShrLeafCount_eq_zero_of_hasBorrows_false :
    ∀ {τ : Ty} {v : LLBC.Val}, τ.hasBorrows = Bool.false → symShrLeafCount τ v = 0 := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ =>
    intro v _; cases v <;> simp [symShrLeafCount]
  | ref _ _ | refMut _ _ => intro _ h; simp [Ty.hasBorrows] at h
  | unsafeCell τ ih =>
    intro v h; simp only [Ty.hasBorrows] at h
    cases v <;> simp [symShrLeafCount]
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v h; simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases v <;> simp [symShrLeafCount]; exact ⟨ih₀ h.1, ih₁ h.2⟩
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro v h; simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    cases v <;> simp [symShrLeafCount]; exact ih₀ h.1; exact ih₁ h.2

private theorem symTyMatchesOwn_splitShrFor_of_hasRef_false :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal} (xs : ShrList),
      SymTyMatchesOwn τ v hv → τ.hasRef = Bool.false →
      splitShrFor τ v xs = some ([], xs) := by
  intro τ v hv xs hm hno
  induction hm generalizing xs with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ | adt _ _ _ _ => simp
  | ref _ => simp [LLBCSharp.Ty.hasRef] at hno
  | refMut =>
    simp only [LLBCSharp.Ty.hasRef] at hno
    exact splitShrListFor_refMut_of_false _ _ hno _ xs
  | pair _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
    have h0 := ih₀ xs hno.1
    have h1 := ih₁ xs hno.2
    dsimp only [splitShrFor] at h0 h1 ⊢
    rw [splitShrListFor_pair, h0]; dsimp only; rw [h1]; rfl
  | left _ _ ih =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
    dsimp only [splitShrFor]; rw [splitShrListFor_sum_left]; exact ih xs hno.1
  | right _ _ ih =>
    simp only [LLBCSharp.Ty.hasRef, Bool.or_eq_false_iff] at hno
    dsimp only [splitShrFor]; rw [splitShrListFor_sum_right]; exact ih xs hno.2

/-! ### Part 2B: `projRes_to_pipeOutputs` -/

def projResOpt (γt : LLBC.ThreadId) (R : List RegionVar) (v_full : LLBC.Val)
    (τ : Ty) (dv : DataVal) : IProp GF :=
  match giveBackDataTy? R τ with
  | some _ => ProjResMut γt R τ v_full dv
  | none => iprop(emp)

private theorem outerLoansMatch_splitPendingValMatch_shr_length_eq
    {R : List RegionVar} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {dv_v : DataVal}
    {shr_o shr_m : ShrList} {fb : FracMap}
    (ho : OuterLoansMatch R L S_sym v τ v_tpl v_full shr_o)
    (hm : SplitPendingValMatch R L S S_sym v τ v_tpl dv_v shr_m fb) :
    shr_o.length = shr_m.length := by
  induction ho generalizing dv_v shr_m fb with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | loanMut _ _ _ _ _ _ _ _
  | borrowMut _ _ _ _ _ _ _ _ _ _ | borrowShr _ _ _ _ _ _ _ _ _ _ _ =>
    cases hm; rfl
  | symB σ τ_s r hS _ =>
    generalize r.lv = u at hm
    cases hm with
    | symB _ _ r' _ hS' _ _ _ => rw [hS] at hS'; cases hS'; rfl
  | left _ _ _ _ _ _ _ _ _ _ ih =>
    cases hm with
    | left _ _ _ _ _ _ _ _ _ _ hm0 => exact ih hm0
  | right _ _ _ _ _ _ _ _ _ _ ih =>
    cases hm with
    | right _ _ _ _ _ _ _ _ _ _ hm1 => exact ih hm1
  | pair _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 =>
    cases hm with
    | pair _ _ _ _ _ _ _ _ _ _ _ _ hm0 hm1 =>
      simp only [List.length_append, ih0 hm0, ih1 hm1]

private theorem outerLoansMatch_shr_splitShrFor {R : List RegionVar} {S : ShrCtx} {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {dv_v : DataVal} {shr_full : ShrList} {fb : FracMap},
      SplitPendingArgOK R v τ = Bool.true →
      SplitPendingValMatch R L S S_sym v τ v_tpl dv_v shr_full fb →
      OuterLoansMatch R L S_sym v τ v_tpl v_full shr_full →
      ∀ (shr₁ : ShrList),
        splitShrFor τ v_full (shr_full ++ shr₁) = some (shr_full, shr₁) := by
  intro v τ v_tpl v_full dv_v shr_full fb hsplit hm ho shr₁
  induction ho generalizing dv_v fb shr₁ with
  | bool _ | int _ | unit | rawPtr _ _ _ => simp [splitShrFor]
  | sym _ τ_s v_llbc _ hb hp =>
    simp only [List.nil_append]
    exact symTyMatchesOwn_splitShrFor_of_hasRef_false shr₁ (.of_ownPlainValTy hp)
      (LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hb)
  | loanMut _ τ_r _ v_f dv_r hb _ hmatch =>
    simp only [List.nil_append]
    rcases hb with hb0 | ⟨ρ', τ', rfl, _, _, hflat, _⟩
    · exact symTyMatchesOwn_splitShrFor_of_hasRef_false shr₁ hmatch
        (LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hb0)
    · have hτ'_nb : τ'.hasBorrows = Bool.false := by
        simp only [Ty.flatMut, Bool.not_eq_true'] at hflat; exact hflat
      exact symTyMatchesOwn_splitShrFor_of_hasRef_false shr₁ hmatch
        (by simp [LLBCSharp.Ty.hasRef, LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hτ'_nb])
  | borrowMut ℓ_b ρ' w τ' w_tpl w_full _ hbt _ _ =>
    simp only [List.nil_append]
    exact splitShrListFor_refMut_of_false _ ρ'
      (LLBCSharp.Ty.hasRef_eq_false_of_hasBorrows_false hbt) _ shr₁
  | borrowShr ℓ_s τ_v ρ' τ' q u_pl hv_s _ hhref _ _ =>
    dsimp only [splitShrFor]
    rw [List.cons_append, List.nil_append, splitShrListFor_ref_borrowShr_cons]
    simp [hhref]
  | symB σ τ_s r hS _ =>
    have ⟨r', hS', hm', htok⟩ : ∃ r', S_sym σ = some r' ∧
        SymTyMatchesOwn τ_s r'.lv dv_v ∧ SymShrTokMatch r'.shrOrig (symShrLeaves τ_s r'.lv dv_v) := by
      generalize r.lv = u at hm
      generalize (if τ_s.containsAnyRegion R = Bool.true then r.shrOrig else []) = shr' at hm
      cases hm with
      | symB _ _ r' _ hS' _ hm' htok => exact ⟨r', hS', hm', htok⟩
    rw [hS] at hS'; cases hS'
    by_cases hcon : τ_s.containsAnyRegion R = Bool.true
    · simp only [hcon, ↓reduceIte]
      exact splitShrListFor_append_right _ (SymShrTokMatch_splitShrFor_eq_some hm' htok)
    · simp only [SplitPendingArgOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hcon] at hsplit
      rcases hsplit.2 with hcf | hnb
      · simp at hcf
      · simp only [hcon, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        exact symTyMatchesOwn_splitShrFor_of_hasRef_false shr₁ hm'
          (LLBCSharp.Ty.hasRef_eq_false_of_hasShrBorrows_false hnb)
  | left w τ₁_v τ₀ τ₁ w_tpl w_full _ shr_w _ ho0 ih =>
    cases hm with
    | left _ _ _ _ _ _ _ _ _ _ hm0 =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      dsimp only [splitShrFor]
      rw [splitShrListFor_sum_left]
      exact ih hsplit.2 hm0 shr₁
  | right w τ₀_v τ₀ τ₁ w_tpl w_full _ shr_w _ ho1 ih =>
    cases hm with
    | right _ _ _ _ _ _ _ _ _ _ hm1 =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      dsimp only [splitShrFor]
      rw [splitShrListFor_sum_right]
      exact ih hsplit.2 hm1 shr₁
  | pair v₀ v₁ τ₀ τ₁ v₀_tpl v₁_tpl v₀_full v₁_full shr₀ shr₁' ho0 ho1 ih0 ih1 =>
    generalize hshr_eq : shr₀ ++ shr₁' = shr_all at hm
    cases hm with
    | pair _ _ _ _ _ _ _ _ shr₀' shr₁'' fb₀ fb₁ hm0 hm1 =>
      have hlen := outerLoansMatch_splitPendingValMatch_shr_length_eq ho0 hm0
      obtain ⟨rfl, rfl⟩ := List.append_inj hshr_eq hlen
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      have h0 := ih0 hsplit.1 hm0 (shr₁' ++ shr₁)
      have h1 := ih1 hsplit.2 hm1 shr₁
      dsimp only [splitShrFor] at h0 h1 ⊢
      rw [splitShrListFor_pair, List.append_assoc, h0]
      dsimp only
      rw [h1]

private theorem splitPending_none_outputs_emp {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty},
      SplitPendingArgOK R v τ = Bool.true →
      giveBackDataTy? R τ = none →
      (splitPendingByTy R v τ).2.1.flatMap activeBorrowMutTys = [] ∧
      (splitPendingByTy R v τ).2.1.flatMap Val.activeBorrowsMutData = [] ∧
      ((splitPendingByTy R v τ).2.2.filterMap AbsProj.projBorrowsSlotData?) = [] := by
  intro v τ hsplit hnone
  induction v generalizing τ with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOK] at hsplit <;> simp [splitPendingByTy]
  | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOK] at hsplit; simp [splitPendingByTy]
  | sym _ _ => simp [splitPendingByTy]
  | loanMut _ τ_r =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, hb⟩
    rcases loanSplitTyOK_of_bool hb with hb0 | ⟨ρ', τ', rfl, hmem, _, _, _⟩
    · cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [splitPendingByTy]
    · dsimp only [giveBackDataTy?] at hnone; rw [hmem] at hnone; cases hnone
  | borrowMut _ _ =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      dsimp only [giveBackDataTy?] at hnone
      rw [hsplit.1.1] at hnone; cases hnone
    | _ => simp [SplitPendingArgOK] at hsplit
  | borrowShr _ _ =>
    cases τ with
    | ref ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      simp only [splitPendingByTy, hsplit.1.1.1.1, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, activeBorrowMutTys, Val.activeBorrowsMutData, List.filterMap_nil]
      exact ⟨trivial, trivial, trivial⟩
    | _ => simp [SplitPendingArgOK] at hsplit
  | symB σ τ_s =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, _⟩
    dsimp only [splitPendingByTy]; split <;> simp [AbsProj.projBorrowsSlotData?, hnone]
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      dsimp only [giveBackDataTy?] at hnone
      cases hg0 : giveBackDataTy? R τ₀ <;> cases hg1 : giveBackDataTy? R τ₁ <;> simp [hg0, hg1] at hnone
      simpa [splitPendingByTy] using ih hsplit.2 hg0
    | _ => simp [SplitPendingArgOK] at hsplit
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      dsimp only [giveBackDataTy?] at hnone
      cases hg0 : giveBackDataTy? R τ₀ <;> cases hg1 : giveBackDataTy? R τ₁ <;> simp [hg0, hg1] at hnone
      simpa [splitPendingByTy] using ih hsplit.2 hg1
    | _ => simp [SplitPendingArgOK] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      dsimp only [giveBackDataTy?, combinePairBackTy] at hnone
      cases hg0 : giveBackDataTy? R τ₀ <;> cases hg1 : giveBackDataTy? R τ₁ <;> simp [hg0, hg1] at hnone
      have ⟨a0, b0, c0⟩ := ih₀ hsplit.1 hg0; have ⟨a1, b1, c1⟩ := ih₁ hsplit.2 hg1
      simp [splitPendingByTy, a0, b0, c0, a1, b1, c1]
    | _ => simp [SplitPendingArgOK] at hsplit
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOK] at hsplit

theorem absMutBorrowOutputsNested_append {γt : LLBC.ThreadId}
    {L : LLBCSharp.Loan → LLBC.Loan} {ctx : NestedResCtx GF} :
    ∀ {s₀ s₁ : List (LLBCSharp.Loan × LLBCSharp.Ty)} {h₀ h₁ : List DataVal},
      s₀.length = h₀.length →
      absMutBorrowOutputsNested (GF := GF) γt L ctx (s₀ ++ s₁) (h₀ ++ h₁) ⊣⊢
        absMutBorrowOutputsNested γt L ctx s₀ h₀ ∗
        absMutBorrowOutputsNested γt L ctx s₁ h₁
  | [], _, [], _, _ => BI.emp_sep.symm
  | [], _, _ :: _, _, h | _ :: _, _, [], _, h => by simp at h
  | (ℓ, τ) :: rest, s₁, hv :: h₀, h₁, hlen => by
    dsimp only [List.cons_append, absMutBorrowOutputsNested]
    have ih := absMutBorrowOutputsNested_append (γt := γt) (L := L)
      (ctx := ctx) (s₀ := rest) (s₁ := s₁) (h₀ := h₀) (h₁ := h₁) (Nat.succ.inj hlen)
    by_cases hn : isNestedMutSlot τ = Bool.true <;> simp only [hn, ↓reduceIte, Bool.false_eq_true] <;>
      exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm

private theorem outerNestedLoanVals_none_eq_nil {R : List RegionVar} {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList},
      SplitPendingArgOK R v τ = Bool.true →
      OuterLoansMatch R L S_sym v τ v_tpl v_full shr_full →
      giveBackDataTy? R τ = none →
      outerNestedLoanVals R v τ v_full = [] := by
  intro v τ v_tpl v_full shr_full hsplit ho hnone
  induction ho with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | borrowMut _ _ _ _ _ _ _ _ _ _
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ | symB _ _ _ _ _ => simp [outerNestedLoanVals]
  | loanMut ℓ_r τ_r _ _ _ hok _ _ =>
    rcases hok with hb0 | ⟨ρ', τ', rfl, hmem, _, _, _⟩
    · cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanVals]
    · dsimp only [giveBackDataTy?] at hnone; rw [hmem] at hnone; cases hnone
  | left _ _ τ₀ τ₁ _ _ _ _ _ ho0 ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    dsimp only [giveBackDataTy?] at hnone
    cases hg0 : giveBackDataTy? R τ₀ <;> cases hg1 : giveBackDataTy? R τ₁ <;> simp [hg0, hg1] at hnone
    exact ih hsplit.2 hg0
  | right _ _ τ₀ τ₁ _ _ _ _ _ ho1 ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    dsimp only [giveBackDataTy?] at hnone
    cases hg0 : giveBackDataTy? R τ₀ <;> cases hg1 : giveBackDataTy? R τ₁ <;> simp [hg0, hg1] at hnone
    exact ih hsplit.2 hg1
  | pair _ _ τ₀ τ₁ _ _ _ _ _ _ _ _ ih0 ih1 =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    dsimp only [giveBackDataTy?, combinePairBackTy] at hnone
    cases hg0 : giveBackDataTy? R τ₀ <;> cases hg1 : giveBackDataTy? R τ₁ <;> simp [hg0, hg1] at hnone
    simp [outerNestedLoanVals, ih0 hsplit.1 hg0, ih1 hsplit.2 hg1]

private theorem refMut_containsAnyRegion_of_mem {R : List RegionVar} {ρ' : RegionVar} {τ' : Ty}
    (hmem : R.contains ρ' = Bool.true) : (Ty.refMut ρ' τ').containsAnyRegion R = Bool.true := by
  simp only [Ty.containsAnyRegion, List.any_eq_true]
  exact ⟨ρ', List.contains_iff_mem.mp hmem, by simp [Ty.containsRegion]⟩

theorem pipeResolvedOutTable_keys_props {R : List RegionVar} {dv : DataVal}
    {v : Val} {τ : Ty} (hsplit : SplitPendingArgOK R v τ = Bool.true) :
    ∀ p ∈ pipeResolvedOutTable R dv v τ,
      ((∃ ℓ_b τ', p.1 = (.loan ℓ_b, eraseTyData τ') ∧ 1 ≤ v.countBorrowMut ℓ_b) ∨
       (∃ σ τ_s dty, p.1 = (.symProj σ R, dty) ∧ AbsProj.projBorrows σ τ_s R ∈ (splitPendingByTy R v τ).2.2) ∨
       (∃ ℓ_r ρ' τ', p.1 = (.pending ℓ_r R, eraseTyData τ') ∧ 1 ≤ v.countLoanMut ℓ_r ∧
         AbsProj.pendingProjBorrows ℓ_r (.refMut ρ' τ') R ∈ (splitPendingByTy R v τ).2.2)) := by
  induction v generalizing τ dv with
  | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOK] at hsplit <;> simp [pipeResolvedOutTable]
  | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOK] at hsplit; simp [pipeResolvedOutTable]
  | sym _ _ => simp [pipeResolvedOutTable]
  | loanMut ℓ_r τ_r =>
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hsplit with ⟨rfl, hb⟩
    rcases loanSplitTyOK_of_bool hb with hb0 | ⟨ρ', τ', rfl, hmem, _, _, _⟩
    · intro p hp; cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [pipeResolvedOutTable] at hp
    · intro p hp
      have hreg := refMut_containsAnyRegion_of_mem (τ' := τ') hmem
      simp only [pipeResolvedOutTable, hmem, ↓reduceIte, giveBackDataTy?, List.mem_singleton] at hp
      subst hp
      refine .inr (.inr ⟨ℓ_r, ρ', τ', rfl, by simp [Val.countLoanMut], ?_⟩)
      simp only [splitPendingByTy, hmem, hreg, Bool.and_self, ↓reduceIte, List.mem_singleton]
  | borrowMut ℓ_b w _ =>
    cases τ with
    | refMut ρ' τ' =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      intro p hp; simp only [pipeResolvedOutTable, hsplit.1.1, ↓reduceIte, List.mem_singleton] at hp
      subst hp; exact .inl ⟨ℓ_b, τ', rfl, by simp [Val.countBorrowMut]⟩
    | _ => simp [SplitPendingArgOK] at hsplit
  | symB σ _ =>
    intro p hp; dsimp only [pipeResolvedOutTable, splitPendingByTy] at hp ⊢
    by_cases hc : τ.containsAnyRegion R = Bool.true
    · simp only [hc, ↓reduceIte] at hp ⊢
      cases hg : giveBackDataTy? R τ with
      | none => simp [hg] at hp
      | some dty => simp only [hg, List.mem_singleton] at hp; subst hp; exact .inr (.inl ⟨σ, τ, dty, rfl, .head _⟩)
    · simp [hc] at hp
  | left w _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      intro p hp; dsimp only [pipeResolvedOutTable] at hp
      cases hs : splitRegGBsLeft R τ₀ τ₁ dv with
      | none => simp [hs] at hp
      | some dv₀ =>
        simp only [hs] at hp
        rcases ih hsplit.2 p hp with ⟨ℓ_b, τ', h1, h2⟩ | ⟨σ, τ_s, dty, h1, h2⟩ | ⟨ℓ_r, ρ', τ', h1, h2, h3⟩
        · exact .inl ⟨ℓ_b, τ', h1, by simpa [Val.countBorrowMut] using h2⟩
        · exact .inr (.inl ⟨σ, τ_s, dty, h1, by simpa [splitPendingByTy] using h2⟩)
        · exact .inr (.inr ⟨ℓ_r, ρ', τ', h1, by simpa [Val.countLoanMut] using h2, by simpa [splitPendingByTy] using h3⟩)
    | _ => simp [SplitPendingArgOK] at hsplit
  | right w _ ih =>
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      intro p hp; dsimp only [pipeResolvedOutTable] at hp
      cases hs : splitRegGBsRight R τ₀ τ₁ dv with
      | none => simp [hs] at hp
      | some dv₁ =>
        simp only [hs] at hp
        rcases ih hsplit.2 p hp with ⟨ℓ_b, τ', h1, h2⟩ | ⟨σ, τ_s, dty, h1, h2⟩ | ⟨ℓ_r, ρ', τ', h1, h2, h3⟩
        · exact .inl ⟨ℓ_b, τ', h1, by simpa [Val.countBorrowMut] using h2⟩
        · exact .inr (.inl ⟨σ, τ_s, dty, h1, by simpa [splitPendingByTy] using h2⟩)
        · exact .inr (.inr ⟨ℓ_r, ρ', τ', h1, by simpa [Val.countLoanMut] using h2, by simpa [splitPendingByTy] using h3⟩)
    | _ => simp [SplitPendingArgOK] at hsplit
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      intro p hp; dsimp only [pipeResolvedOutTable] at hp
      rcases hsp : splitRegGBsPair R τ₀ τ₁ dv with ⟨o0, o1⟩
      rw [hsp] at hp
      cases o0 <;> cases o1 <;> simp only at hp
      · cases hp
      · rcases ih₁ hsplit.2 p hp with ⟨ℓ_b, τ', h1, h2⟩ | ⟨σ, τ_s, dty, h1, h2⟩ | ⟨ℓ_r, ρ', τ', h1, h2, h3⟩
        · exact .inl ⟨ℓ_b, τ', h1, by simp [Val.countBorrowMut]; omega⟩
        · exact .inr (.inl ⟨σ, τ_s, dty, h1, by simp [splitPendingByTy, h2]⟩)
        · exact .inr (.inr ⟨ℓ_r, ρ', τ', h1, by simp [Val.countLoanMut]; omega, by simp [splitPendingByTy, h3]⟩)
      · rcases ih₀ hsplit.1 p hp with ⟨ℓ_b, τ', h1, h2⟩ | ⟨σ, τ_s, dty, h1, h2⟩ | ⟨ℓ_r, ρ', τ', h1, h2, h3⟩
        · exact .inl ⟨ℓ_b, τ', h1, by simp [Val.countBorrowMut]; omega⟩
        · exact .inr (.inl ⟨σ, τ_s, dty, h1, by simp [splitPendingByTy, h2]⟩)
        · exact .inr (.inr ⟨ℓ_r, ρ', τ', h1, by simp [Val.countLoanMut]; omega, by simp [splitPendingByTy, h3]⟩)
      · rcases List.mem_append.mp hp with hp0 | hp1
        · rcases ih₀ hsplit.1 p hp0 with ⟨ℓ_b, τ', h1, h2⟩ | ⟨σ, τ_s, dty, h1, h2⟩ | ⟨ℓ_r, ρ', τ', h1, h2, h3⟩
          · exact .inl ⟨ℓ_b, τ', h1, by simp [Val.countBorrowMut]; omega⟩
          · exact .inr (.inl ⟨σ, τ_s, dty, h1, by simp [splitPendingByTy, h2]⟩)
          · exact .inr (.inr ⟨ℓ_r, ρ', τ', h1, by simp [Val.countLoanMut]; omega, by simp [splitPendingByTy, h3]⟩)
        · rcases ih₁ hsplit.2 p hp1 with ⟨ℓ_b, τ', h1, h2⟩ | ⟨σ, τ_s, dty, h1, h2⟩ | ⟨ℓ_r, ρ', τ', h1, h2, h3⟩
          · exact .inl ⟨ℓ_b, τ', h1, by simp [Val.countBorrowMut]; omega⟩
          · exact .inr (.inl ⟨σ, τ_s, dty, h1, by simp [splitPendingByTy, h2]⟩)
          · exact .inr (.inr ⟨ℓ_r, ρ', τ', h1, by simp [Val.countLoanMut]; omega, by simp [splitPendingByTy, h3]⟩)
    | _ => simp [SplitPendingArgOK] at hsplit
  | borrowShr _ _ => cases τ <;> simp [pipeResolvedOutTable]
  | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    cases τ <;> simp [SplitPendingArgOK] at hsplit

private theorem lookupSlotDataVal_append_left_of_not_mem
    {t₀ t₁ : List ((SlotKey × DataTy) × DataVal)} {sk : SlotKey × DataTy}
    (h : ∀ p ∈ t₀, p.1.1 ≠ sk.1) :
    lookupSlotDataVal (t₀ ++ t₁) sk = lookupSlotDataVal t₁ sk := by
  induction t₀ with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
    have hne : x.1 ≠ sk := fun he => h x (.head _) (congrArg Prod.fst he)
    simp only [beq_false_of_ne hne]
    exact ih fun y hy => h y (.tail _ hy)

private theorem lookupSlotDataVal_append_eq_left_of_not_mem_right
    {t₀ t₁ : List ((SlotKey × DataTy) × DataVal)} {sk : SlotKey × DataTy}
    (h : ∀ p ∈ t₁, p.1.1 ≠ sk.1) :
    lookupSlotDataVal (t₀ ++ t₁) sk = lookupSlotDataVal t₀ sk := by
  induction t₀ with
  | nil =>
    dsimp only [List.nil_append]
    induction t₁ with
    | nil => rfl
    | cons y ys ih =>
      dsimp only [lookupSlotDataVal, List.findSome?_cons]
      have hne : y.1 ≠ sk := fun he => h y (.head _) (congrArg Prod.fst he)
      simp only [beq_false_of_ne hne]
      exact ih fun z hz => h z (.tail _ hz)
  | cons x xs ih =>
    dsimp only [List.cons_append, lookupSlotDataVal, List.findSome?_cons]
    by_cases hx : x.1 == sk
    · simp [hx]
    · simp only [hx]; exact ih

private theorem pipeVals_borrows_count_pos {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {w : Val},
      SplitPendingArgOK R v τ = Bool.true →
      w ∈ (splitPendingByTy R v τ).2.1 →
      ∀ ℓ_b dty, (ℓ_b, dty) ∈ w.activeBorrowsMutData → 1 ≤ v.countBorrowMut ℓ_b := by
  intro v τ w hsplit hw ℓ_b dty hm
  rcases (splitPendingByTy_pipeVals_props hsplit w hw).1 with ⟨ℓ₀, τ₀, rfl, _⟩ | ⟨ℓ₀, τ₀, rfl⟩
  · simp only [Val.activeBorrowsMutData, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, _⟩ := hm
    induction v generalizing τ with
    | lit l => cases l <;> cases τ <;> simp [SplitPendingArgOK] at hsplit <;> simp [splitPendingByTy] at hw
    | rawPtr _ _ _ => cases τ <;> simp [SplitPendingArgOK] at hsplit; simp [splitPendingByTy] at hw
    | symB _ _ => dsimp only [splitPendingByTy] at hw; split at hw <;> simp at hw
    | borrowShr _ _ =>
      cases τ with
      | ref ρ' τ' =>
        simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
        simp only [splitPendingByTy, hsplit.1.1.1.1, ↓reduceIte, List.mem_singleton] at hw
        cases hw
      | _ => simp [SplitPendingArgOK] at hsplit
    | bot _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
      cases τ <;> simp [SplitPendingArgOK] at hsplit
    | sym _ _ => simp [splitPendingByTy] at hw
    | loanMut _ τ_r =>
      simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
      rcases hsplit with ⟨rfl, _⟩
      rw [splitPendingByTy_loanMut_fst.2] at hw; cases hw
    | borrowMut ℓ_m u _ =>
      cases τ with
      | refMut ρ' τ' =>
        simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
        simp only [splitPendingByTy, hsplit.1.1, ↓reduceIte, List.mem_singleton] at hw
        cases hw; simp [Val.countBorrowMut]
      | _ => simp [SplitPendingArgOK] at hsplit
    | left u _ ih | right u _ ih =>
      cases τ with
      | sum _ _ =>
        simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
        have := ih hsplit.2 (by simpa [splitPendingByTy] using hw); simp [Val.countBorrowMut]; exact this
      | _ => simp [SplitPendingArgOK] at hsplit
    | pair v₀ v₁ ih₀ ih₁ =>
      cases τ with
      | pair _ _ =>
        simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
        simp only [splitPendingByTy, List.mem_append] at hw
        simp only [Val.countBorrowMut]
        rcases hw with hw | hw
        · have := ih₀ hsplit.1 hw; omega
        · have := ih₁ hsplit.2 hw; omega
      | _ => simp [SplitPendingArgOK] at hsplit
  · simp [Val.activeBorrowsMutData] at hm

private theorem pipeProjs_sym_count_pos {R : List RegionVar} {v : Val} {τ : Ty} {σ : SymId} {τ_s : Ty}
    (hsplit : SplitPendingArgOK R v τ = Bool.true)
    (hp : AbsProj.projBorrows σ τ_s R ∈ (splitPendingByTy R v τ).2.2) :
    1 ≤ nestedCountSym σ v := by
  rcases splitPendingByTy_pipeProjs_props (.projBorrows σ τ_s R) hp with ⟨σ', τ', hEq, hm⟩ | ⟨_, _, hEq, _⟩
  · cases hEq
    exact (valContainsSym_iff_nestedCountSym_pos v).mp (valContainsSym_of_nestedValContainsSymWithTy (hm hsplit))
  · cases hEq

theorem outerNestedLoanVals_loanMut_count_pos {R : List RegionVar} :
    ∀ {v : Val} {τ : Ty} {v_full : LLBC.Val} {ℓ_r : Loan} {τ_r : Ty} {v_r : LLBC.Val},
      (ℓ_r, τ_r, v_r) ∈ outerNestedLoanVals R v τ v_full →
      1 ≤ v.countLoanMut ℓ_r := by
  intro v τ v_full ℓ_r τ_r v_r hv
  induction v generalizing τ v_full with
  | loanMut ℓ₀ τ₀ =>
    cases τ with
    | refMut ρ' _ =>
      simp only [outerNestedLoanVals] at hv
      split at hv
      · simp only [List.mem_singleton, Prod.mk.injEq] at hv
        obtain ⟨rfl, _, _⟩ := hv; simp [Val.countLoanMut]
      · cases hv
    | _ => simp [outerNestedLoanVals] at hv
  | left w _ ih =>
    cases τ with
    | sum τ₀ _ =>
      cases v_full with
      | left wf _ => simp only [outerNestedLoanVals] at hv; simp only [Val.countLoanMut]; exact ih hv
      | _ => simp [outerNestedLoanVals] at hv
    | _ => simp [outerNestedLoanVals] at hv
  | right w _ ih =>
    cases τ with
    | sum _ τ₁ =>
      cases v_full with
      | right wf _ => simp only [outerNestedLoanVals] at hv; simp only [Val.countLoanMut]; exact ih hv
      | _ => simp [outerNestedLoanVals] at hv
    | _ => simp [outerNestedLoanVals] at hv
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ with
    | pair τ₀ τ₁ =>
      cases v_full with
      | pair vf0 vf1 =>
        simp only [outerNestedLoanVals, List.mem_append] at hv
        simp only [Val.countLoanMut]
        rcases hv with h0 | h1
        · have := ih₀ h0; omega
        · have := ih₁ h1; omega
      | _ => simp [outerNestedLoanVals] at hv
    | _ => simp [outerNestedLoanVals] at hv
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | symB _ _ | ignored _ =>
    cases τ <;> simp [outerNestedLoanVals] at hv

theorem outerNestedLoanVals_props {R : List RegionVar} {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList} {ℓ_r : Loan} {τ_r : Ty} {v_r : LLBC.Val},
      SplitPendingArgOK R v τ = Bool.true →
      OuterLoansMatch R L S_sym v τ v_tpl v_full shr_full →
      (ℓ_r, τ_r, v_r) ∈ outerNestedLoanVals R v τ v_full →
      ∃ ρ' τ', τ_r = .refMut ρ' τ' ∧ R.contains ρ' = Bool.true ∧
        (Ty.refMut ρ' τ').hasBorrows = Bool.true ∧
        (Ty.refMut ρ' τ').flatMut = Bool.true ∧
        (Ty.refMut ρ' τ').noRefInRef = Bool.true ∧
        1 ≤ v.countLoanMut ℓ_r ∧
        AbsProj.pendingProjBorrows ℓ_r τ_r R ∈ (splitPendingByTy R v τ).2.2 := by
  intro v τ v_tpl v_full shr_full ℓ_r τ_r v_r hsplit ho hmem
  induction ho with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ | borrowMut _ _ _ _ _ _ _ _ _ _
  | borrowShr _ _ _ _ _ _ _ _ _ _ _ | symB _ _ _ _ _ => simp [outerNestedLoanVals] at hmem
  | loanMut ℓ₀ τ₀ _ v_f _ hok _ _ =>
    rcases hok with hb0 | ⟨ρ', τ', rfl, hmemR, hb_true, hflat, hnoref⟩
    · have : outerNestedLoanVals R (.loanMut ℓ₀ τ₀) τ₀ v_f = [] := by
        cases τ₀ <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanVals]
      rw [this] at hmem; cases hmem
    · have hreg := refMut_containsAnyRegion_of_mem (τ' := τ') hmemR
      simp only [outerNestedLoanVals, hmemR, hreg, Bool.and_self, ↓reduceIte,
        List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl, _⟩ := hmem
      exact ⟨ρ', τ', rfl, hmemR, hb_true, hflat, hnoref, by simp [Val.countLoanMut],
        by simp only [splitPendingByTy, hmemR, hreg, Bool.and_self, ↓reduceIte, List.mem_singleton]⟩
  | left _ _ _ _ _ _ _ _ _ ho0 ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    obtain ⟨ρ', τ', h1, h2, h3, h4, h5, h6, h7⟩ := ih hsplit.2 hmem
    exact ⟨ρ', τ', h1, h2, h3, h4, h5, by simpa [Val.countLoanMut] using h6, by simpa [splitPendingByTy] using h7⟩
  | right _ _ _ _ _ _ _ _ _ ho1 ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    obtain ⟨ρ', τ', h1, h2, h3, h4, h5, h6, h7⟩ := ih hsplit.2 hmem
    exact ⟨ρ', τ', h1, h2, h3, h4, h5, by simpa [Val.countLoanMut] using h6, by simpa [splitPendingByTy] using h7⟩
  | pair _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simp only [outerNestedLoanVals, List.mem_append] at hmem
    rcases hmem with h0 | h1
    · obtain ⟨ρ', τ', h1, h2, h3, h4, h5, h6, h7⟩ := ih0 hsplit.1 h0
      exact ⟨ρ', τ', h1, h2, h3, h4, h5, by simp [Val.countLoanMut]; omega, by simp [splitPendingByTy, h7]⟩
    · obtain ⟨ρ', τ', h1, h2, h3, h4, h5, h6, h7⟩ := ih1 hsplit.2 h1
      exact ⟨ρ', τ', h1, h2, h3, h4, h5, by simp [Val.countLoanMut]; omega, by simp [splitPendingByTy, h7]⟩

theorem splitPendingByTy_pipeProjs_pending_eq {R : List RegionVar} {S_sym : SymCtx} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {shr_full : ShrList},
      SplitPendingArgOK R v τ = Bool.true →
      OuterLoansMatch R L S_sym v τ v_tpl v_full shr_full →
      ((splitPendingByTy R v τ).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?) =
        (outerNestedLoanVals R v τ v_full).filterMap (fun q => AbsProj.pendingProjBorrowsSlotData? (.pendingProjBorrows q.1 q.2.1 R)) := by
  intro v τ v_tpl v_full shr_full hsplit ho
  induction ho with
  | bool _ | int _ | unit | rawPtr _ _ _ _ | sym _ _ _ _ _ _ =>
    simp [splitPendingByTy, outerNestedLoanVals]
  | loanMut ℓ_r τ_r _ v_f _ hok _ _ =>
    rcases hok with hb0 | ⟨ρ', τ', rfl, hmem, _, _, _⟩
    · cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [splitPendingByTy, outerNestedLoanVals]
    · have hreg := refMut_containsAnyRegion_of_mem (τ' := τ') hmem
      simp only [splitPendingByTy, outerNestedLoanVals, hmem, hreg, Bool.and_self, ↓reduceIte,
        List.filterMap_cons, List.filterMap_nil]
  | borrowMut ℓ_b ρ' w τ' w_tpl w_full hmem _ _ _ =>
    simp only [splitPendingByTy, outerNestedLoanVals, hmem, ↓reduceIte, List.filterMap_nil]
  | borrowShr _ _ _ _ _ _ _ hmem _ _ _ =>
    simp only [splitPendingByTy, outerNestedLoanVals, hmem, ↓reduceIte, List.filterMap_nil]
  | symB σ τ_s _ _ _ =>
    dsimp only [splitPendingByTy, outerNestedLoanVals]
    split <;> simp [AbsProj.pendingProjBorrowsSlotData?]
  | left _ _ _ _ _ _ _ _ _ ho0 ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simpa [splitPendingByTy, outerNestedLoanVals] using ih hsplit.2
  | right _ _ _ _ _ _ _ _ _ ho1 ih =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simpa [splitPendingByTy, outerNestedLoanVals] using ih hsplit.2
  | pair _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 =>
    simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
    simp [splitPendingByTy, outerNestedLoanVals, List.filterMap_append, ih0 hsplit.1, ih1 hsplit.2]

private theorem countLoanMut_pos_of_containsLoanMut :
    ∀ {v : Val} {ℓ_r : Loan}, v.containsLoanMut ℓ_r = Bool.true → 1 ≤ v.countLoanMut ℓ_r
  | .loanMut ℓ₀ _, ℓ_r, h => by
    simp only [Val.containsLoanMut, beq_iff_eq] at h; subst h; simp [Val.countLoanMut]
  | .left w _, ℓ_r, h | .right w _, ℓ_r, h | .borrowMut _ w, ℓ_r, h | .loanShr _ w, ℓ_r, h => by
    simp only [Val.countLoanMut]; exact countLoanMut_pos_of_containsLoanMut h
  | .pair v₀ v₁, ℓ_r, h => by
    simp only [Val.containsLoanMut, Bool.or_eq_true] at h
    simp only [Val.countLoanMut]
    rcases h with h0 | h1
    · have := countLoanMut_pos_of_containsLoanMut h0; omega
    · have := countLoanMut_pos_of_containsLoanMut h1; omega

private theorem pair_pipeResolved_disjoint {R : List RegionVar} {v₀ v₁ : Val} {τ₀ τ₁ : Ty}
    {o : DataVal} (hsplit₀ : SplitPendingArgOK R v₀ τ₀ = Bool.true)
    (hsplit₁ : SplitPendingArgOK R v₁ τ₁ = Bool.true)
    (hub : ∀ ℓ_b, v₀.countBorrowMut ℓ_b + v₁.countBorrowMut ℓ_b ≤ 1)
    (hus : ∀ σ, nestedCountSym σ v₀ + nestedCountSym σ v₁ ≤ 1)
    (hul : ∀ ℓ_r, v₀.countLoanMut ℓ_r + v₁.countLoanMut ℓ_r ≤ 1) :
    ∀ (q : (SlotKey × DataTy) × DataVal) (a : SlotKey × DataTy),
      q ∈ pipeResolvedOutTable R o v₀ τ₀ →
      (a ∈ (((splitPendingByTy R v₁ τ₁).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))) ∨
       a ∈ ((splitPendingByTy R v₁ τ₁).2.2.filterMap AbsProj.projBorrowsSlotData?) ∨
       a ∈ ((splitPendingByTy R v₁ τ₁).2.2.filterMap AbsProj.pendingProjBorrowsSlotData?)) →
      q.1.1 ≠ a.1 := by
  intro q a hq ha he
  rcases ha with ha | ha | ha
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp ha
    rw [List.mem_flatMap] at hp; obtain ⟨w, hw, hwm⟩ := hp
    have hc1 := pipeVals_borrows_count_pos hsplit₁ hw p.1 p.2 hwm
    rcases pipeResolvedOutTable_keys_props hsplit₀ q hq with
      ⟨ℓ', _, hq1, hc0⟩ | ⟨_, _, _, hq1, _⟩ | ⟨_, _, _, hq1, _, _⟩
    · have hSlot : SlotKey.loan ℓ' = SlotKey.loan p.1 :=
        (congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst hpe).symm)
      cases hSlot
      have := hub p.1; omega
    · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst hpe).symm))
    · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst hpe).symm))
  · rw [List.mem_filterMap] at ha; obtain ⟨r, hr, hrq⟩ := ha
    rcases splitPendingByTy_pipeProjs_props r hr with ⟨σ, τ_s, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hrq
      obtain ⟨_, _, ha1⟩ := hrq
      have hc1 := pipeProjs_sym_count_pos hsplit₁ hr
      rcases pipeResolvedOutTable_keys_props hsplit₀ q hq with
        ⟨_, _, hq1, _⟩ | ⟨σ', _, _, hq1, hr0⟩ | ⟨_, _, _, hq1, _, _⟩
      · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm))
      · have hSlot : SlotKey.symProj σ' R = SlotKey.symProj σ R :=
          (congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm)
        cases hSlot
        have hc0 := pipeProjs_sym_count_pos hsplit₀ hr0
        have := hus σ; omega
      · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm))
    · simp [AbsProj.projBorrowsSlotData?] at hrq
  · rw [List.mem_filterMap] at ha; obtain ⟨r, hr, hrq⟩ := ha
    rcases splitPendingByTy_pipeProjs_props r hr with ⟨_, _, rfl, _⟩ | ⟨ℓ_r, τ_r, rfl, hc_v⟩
    · simp [AbsProj.pendingProjBorrowsSlotData?] at hrq
    · simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hrq
      obtain ⟨_, _, ha1⟩ := hrq
      obtain ⟨_, _, _, _, hc_lm, _⟩ := hc_v hsplit₁
      have hc1 : 1 ≤ v₁.countLoanMut ℓ_r := countLoanMut_pos_of_containsLoanMut hc_lm
      rcases pipeResolvedOutTable_keys_props hsplit₀ q hq with
        ⟨_, _, hq1, _⟩ | ⟨_, _, _, hq1, _⟩ | ⟨ℓ', _, _, hq1, hc0, _⟩
      · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm))
      · cases ((congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm))
      · have hSlot : SlotKey.pending ℓ' R = SlotKey.pending ℓ_r R :=
          (congrArg Prod.fst hq1).symm.trans (he.trans (congrArg Prod.fst ha1).symm)
        cases hSlot
        have := hul ℓ_r; omega

theorem wand2_to_sep {P Q R : IProp GF} (h : ⊢ P -∗ Q -∗ R) : P ∗ Q ⊢ R := by
  iintro H; icases H with ⟨Hp, Hq⟩
  ihave HqR : iprop(Q -∗ R) $$ [Hp]
  · iapply h; iexact Hp
  iapply HqR; iexact Hq

private theorem projResMut_pair_eq (γt : LLBC.ThreadId) (R : List RegionVar)
    (τ₀ τ₁ : Ty) (v₀ v₁ : LLBC.Val) (gb : DataVal) :
    ProjResMut (GF := GF) γt R (.pair τ₀ τ₁) (.pair v₀ v₁) gb =
      match giveBackDataTy? R τ₀, giveBackDataTy? R τ₁ with
      | none, none => iprop(⌜gb = .lit .unit⌝)
      | some _, none => ProjResMut γt R τ₀ v₀ gb
      | none, some _ => ProjResMut γt R τ₁ v₁ gb
      | some _, some _ =>
        match gb with
        | .pair gb₀ gb₁ => iprop(ProjResMut γt R τ₀ v₀ gb₀ ∗ ProjResMut γt R τ₁ v₁ gb₁)
        | _ => iprop(False) := by
  conv => lhs; unfold ProjResMut
  dsimp only
  cases giveBackDataTy? R τ₀ <;> cases giveBackDataTy? R τ₁ <;> try rfl
  cases gb <;> rfl

def outerNestedLoanPipeOutputs (γt : LLBC.ThreadId) (R : List RegionVar)
    (table : List ((SlotKey × DataTy) × DataVal)) :
    List (Loan × Ty × LLBC.Val) → IProp GF
  | [] => iprop(emp)
  | (ℓ_r, τ_r, v_r) :: rest =>
    match τ_r with
    | .refMut _ τ' =>
      iprop(ProjResMut γt R τ_r v_r (lookupSlotDataVal table (.pending ℓ_r R, eraseTyData τ')) ∗
        outerNestedLoanPipeOutputs γt R table rest)
    | _ => iprop(False)

theorem outerNestedLoanPipeOutputs_append {γt : LLBC.ThreadId} {R : List RegionVar}
    {table : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {xs ys : List (Loan × Ty × LLBC.Val)},
      outerNestedLoanPipeOutputs (GF := GF) γt R table (xs ++ ys) ⊣⊢
        outerNestedLoanPipeOutputs γt R table xs ∗
        outerNestedLoanPipeOutputs γt R table ys
  | [], _ => BI.emp_sep.symm
  | (_, τ_r, _) :: _, _ => by
    dsimp only [List.cons_append, outerNestedLoanPipeOutputs]
    cases τ_r with
    | refMut _ _ => exact (BI.sep_congr_right outerNestedLoanPipeOutputs_append).trans BI.sep_assoc.symm
    | _ =>
      constructor
      · iintro H; iexfalso; iexact H
      · iintro ⟨H, _⟩; iexact H

theorem outerNestedLoanPipeOutputs_congr_table {γt : LLBC.ThreadId} {R : List RegionVar}
    {t₁ t₂ : List ((SlotKey × DataTy) × DataVal)} :
    ∀ {xs : List (Loan × Ty × LLBC.Val)},
      (∀ ℓ_r ρ' τ' v_r, (ℓ_r, .refMut ρ' τ', v_r) ∈ xs →
        lookupSlotDataVal t₁ (.pending ℓ_r R, eraseTyData τ') =
        lookupSlotDataVal t₂ (.pending ℓ_r R, eraseTyData τ')) →
      outerNestedLoanPipeOutputs (GF := GF) γt R t₁ xs =
        outerNestedLoanPipeOutputs γt R t₂ xs
  | [], _ => rfl
  | (ℓ_r, τ_r, v_r) :: rest, h => by
    dsimp only [outerNestedLoanPipeOutputs]
    cases τ_r with
    | refMut ρ' τ' =>
      dsimp only
      rw [h ℓ_r ρ' τ' v_r (.head _),
        outerNestedLoanPipeOutputs_congr_table (xs := rest) fun a b c d hm => h a b c d (.tail _ hm)]
    | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ | adt _ | pair _ _ | sum _ _ => rfl

theorem projRes_to_pipeOutputs {S : ShrCtx} {S_sym : SymCtx} {R : List RegionVar} {ctx : NestedResCtx GF} :
    ∀ {v : Val} {τ : Ty} {v_tpl v_full : LLBC.Val} {dv_v dv_pending : DataVal}
      {shr_full : ShrList} {fb : FracMap},
      SplitPendingArgOK R v τ = Bool.true →
      SplitPendingValMatch R L S S_sym v τ v_tpl dv_v shr_full fb →
      OuterLoansMatch R L S_sym v τ v_tpl v_full shr_full →
      (∀ ℓ_b, v.countBorrowMut ℓ_b ≤ 1) →
      (∀ σ, nestedCountSym σ v ≤ 1) →
      (∀ ℓ_r, v.countLoanMut ℓ_r ≤ 1) →
      ProjResShr (GF := GF) γt R shr_full τ v_full -∗
      projResOpt γt R v_full τ dv_pending -∗
        absMutBorrowOutputsNested γt L ctx
          ((splitPendingByTy R v τ).2.1.flatMap activeBorrowMutTys)
          ((((splitPendingByTy R v τ).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
            (lookupSlotDataVal (pipeResolvedOutTable R dv_pending v τ))) ∗
        absProjMutOutputs γt S_sym (splitPendingByTy R v τ).2.2
          (((splitPendingByTy R v τ).2.2.filterMap AbsProj.projBorrowsSlotData?).map
            (lookupSlotDataVal (pipeResolvedOutTable R dv_pending v τ))) ∗
        absProjShrOutputs γt S_sym (splitPendingByTy R v τ).2.2 ∗
        outerNestedLoanPipeOutputs γt R (pipeResolvedOutTable R dv_pending v τ)
          (outerNestedLoanVals R v τ v_full) ∗
        (∃ ls_bor, ⌜ls_bor.Nodup ∧ ∀ ℓ', (fb ℓ').isSome = Bool.true → ℓ' ∈ ls_bor⌝ ∗
          shrTokBag γt L S fb ls_bor) := by
  intro v τ v_tpl v_full dv_v dv_pending shr_full fb hsplit hm ho huniq_b huniq_s huniq_l
  have hbag_empty : (emp : IProp GF) ⊢
      ∃ ls_bor, ⌜ls_bor.Nodup ∧ ∀ ℓ', (FracMap.empty ℓ').isSome = Bool.true → ℓ' ∈ ls_bor⌝ ∗
        shrTokBag γt L S FracMap.empty ls_bor := by
    iintro _
    iexists []
    isplitl []
    · ipureintro; exact ⟨.nil, fun _ h => by simp [FracMap.empty] at h⟩
    · dsimp only [shrTokBag]; ipureintro; trivial
  induction ho generalizing dv_v dv_pending fb with
  | bool _ | int _ | unit | rawPtr _ _ _ =>
    cases hm
    simp only [splitPendingByTy, List.flatMap_nil, List.map_nil, List.filterMap_nil,
      absMutBorrowOutputsNested, absProjMutOutputs, absProjShrOutputs,
      outerNestedLoanVals, outerNestedLoanPipeOutputs]
    iintro _ _
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    · iapply hbag_empty; ipureintro; trivial
  | sym _ τ_s _ _ _ _ =>
    cases hm
    simp only [splitPendingByTy, List.flatMap_nil, List.map_nil, List.filterMap_nil,
      absMutBorrowOutputsNested, absProjMutOutputs, absProjShrOutputs,
      outerNestedLoanVals, outerNestedLoanPipeOutputs]
    iintro _ _
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    isplitl []; · ipureintro; trivial
    · iapply hbag_empty; ipureintro; trivial
  | loanMut ℓ_r τ_r _ v_f _ hok _ _ =>
    cases hm
    simp only [SplitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsplit
    rcases hok with hb0 | ⟨ρ', τ', rfl, hmem, hb_true, hflat, hnoref⟩
    · have hsp : (splitPendingByTy R (.loanMut ℓ_r τ_r) τ_r) = (.loanMut ℓ_r τ_r, [], []) := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [splitPendingByTy]
      have hnv : outerNestedLoanVals R (.loanMut ℓ_r τ_r) τ_r v_f = [] := by
        cases τ_r <;> simp [Ty.hasBorrows] at hb0 <;> simp [outerNestedLoanVals]
      rw [hsp, hnv]
      simp only [List.flatMap_nil, List.map_nil, List.filterMap_nil,
        absMutBorrowOutputsNested, absProjMutOutputs, absProjShrOutputs, outerNestedLoanPipeOutputs]
      iintro _ _
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      · iapply hbag_empty; ipureintro; trivial
    · have hreg := refMut_containsAnyRegion_of_mem (τ' := τ') hmem
      have hgb : giveBackDataTy? R (.refMut ρ' τ') = some (eraseTyData τ') := by
        dsimp only [giveBackDataTy?]; rw [hmem]; rfl
      simp only [splitPendingByTy, hmem, hreg, Bool.and_self, ↓reduceIte,
        pipeResolvedOutTable, hgb, projResOpt, outerNestedLoanVals,
        absMutBorrowOutputsNested, absProjMutOutputs, absProjShrOutputs,
        outerNestedLoanPipeOutputs, List.flatMap_nil, List.map_nil, List.filterMap_cons,
        List.filterMap_nil, AbsProj.projBorrowsSlotData?,
        lookupSlotDataVal, List.findSome?_cons, beq_self_eq_true, ↓reduceIte]
      iintro _ Hmut
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl [Hmut]
      · isplitl [Hmut]; · iexact Hmut
        · ipureintro; trivial
      · iapply hbag_empty; ipureintro; trivial
  | borrowMut ℓ_b ρ' w τ' _ _ hmem hbt _ =>
    cases hm
    have hgb : giveBackDataTy? R (.refMut ρ' τ') = some (eraseTyData τ') := by
      dsimp only [giveBackDataTy?]; rw [hmem]; rfl
    simp only [splitPendingByTy, hmem, ↓reduceIte, pipeResolvedOutTable, projResOpt, hgb,
      outerNestedLoanVals, outerNestedLoanPipeOutputs]
    unfold ProjResMut
    have hn : isNestedMutSlot τ' = Bool.false := by simp [isNestedMutSlot, hbt]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filterMap_nil, activeBorrowMutTys,
      Val.activeBorrowsMutData, List.map_cons, List.map_nil, lookupSlotDataVal, List.findSome?_cons,
      beq_self_eq_true, ↓reduceIte, absMutBorrowOutputsNested, absProjMutOutputs, absProjShrOutputs,
      hmem, Val.ty, hn, hbt, Bool.false_eq_true, ↓reduceIte]
    iintro _ ⟨%v_in_llbc, ⟨_, %hp⟩, Hmut⟩
    isplitl [Hmut]
    · isplitl [Hmut]
      · iexists v_in_llbc; iframe Hmut; ipureintro; exact hp
      · ipureintro; trivial
    · isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      · iapply hbag_empty; ipureintro; trivial
  | borrowShr ℓ_s τ_v ρ' τ' q u_pl hv_s hmem hhref _ _ =>
    cases hm with
    | borrowShr _ _ _ _ _ _ _ _ _ hS _ _ =>
      have hnd_s : [ℓ_s].Nodup := List.nodup_cons.mpr ⟨by simp, .nil⟩
      dsimp only [ProjResShr]
      simp only [ProjResShrCore_ref, hhref, Bool.false_eq_true, ↓reduceIte, hmem,
        splitPendingByTy, activeBorrowMutTys, Val.activeBorrowsMutData, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.map_nil, List.filterMap_nil,
        absMutBorrowOutputsNested, absProjMutOutputs, absProjShrOutputs,
        outerNestedLoanVals, outerNestedLoanPipeOutputs]
      iintro ⟨_, Htok⟩ _
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      · iexists [ℓ_s]
        isplitl []
        · ipureintro
          refine ⟨hnd_s, fun ℓ' h => ?_⟩
          simp only [FracMap.single_apply] at h
          by_cases he : ℓ' = ℓ_s
          · subst he; exact List.mem_cons_self
          · simp [beq_false_of_ne he] at h
        · iapply (shrTokBag_single List.mem_cons_self hnd_s).mpr
          iapply (symRawShrTok_to_optShrTok γt L S ℓ_s (L ℓ_s) q u_pl dv_v rfl hS)
          iexact Htok
  | symB σ τ_s r hS _ =>
    have hfb_emp : fb = FracMap.empty := by
      generalize r.lv = u at hm
      generalize (if τ_s.containsAnyRegion R = Bool.true then r.shrOrig else []) = shr' at hm
      cases hm; rfl
    subst hfb_emp
    dsimp only [splitPendingByTy, pipeResolvedOutTable, outerNestedLoanVals,
      outerNestedLoanPipeOutputs] at *
    by_cases hcon : τ_s.containsAnyRegion R = Bool.true
    · simp only [hcon, ↓reduceIte, List.flatMap_nil, List.map_nil, absMutBorrowOutputsNested,
        List.filterMap_cons, AbsProj.projBorrowsSlotData?, absProjShrOutputs, projShrAtom, hS]
      iintro Hshr Hopt
      isplitl []
      · ipureintro; trivial
      · cases hg : giveBackDataTy? R τ_s with
        | none =>
          simp only [hg, Option.map_none, List.filterMap_nil, List.map_nil, absProjMutOutputs]
          isplitl []
          · ipureintro; trivial
          · isplitl [Hshr]
            · isplitl [Hshr]; iexact Hshr; ipureintro; trivial
            · isplitl []; · ipureintro; trivial
              · iapply hbag_empty; ipureintro; trivial
        | some dty =>
          simp only [hg, Option.map_some, List.filterMap_nil, List.map_cons, List.map_nil,
            lookupSlotDataVal, List.findSome?_cons, beq_self_eq_true, ↓reduceIte,
            absProjMutOutputs, projMutAtom, hS, projResOpt]
          isplitl [Hopt]
          · isplitl [Hopt]; iexact Hopt; ipureintro; trivial
          · isplitl [Hshr]
            · isplitl [Hshr]; iexact Hshr; ipureintro; trivial
            · isplitl []; · ipureintro; trivial
              · iapply hbag_empty; ipureintro; trivial
    · simp only [hcon, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.map_nil, List.filterMap_nil,
        absMutBorrowOutputsNested, absProjMutOutputs, absProjShrOutputs]
      iintro _ _
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      isplitl []; · ipureintro; trivial
      · iapply hbag_empty; ipureintro; trivial
  | left w τ₁_v τ₀ τ₁ w_tpl w_full τ₁_llbc shr_w _ ho0 ih =>
    cases hm with
    | left _ _ _ _ _ _ _ _ _ _ hm0 =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      dsimp only [splitPendingByTy, pipeResolvedOutTable, outerNestedLoanVals]
      have hub0 : ∀ ℓ_b, w.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b => by simpa [Val.countBorrowMut] using huniq_b ℓ_b
      have hus0 : ∀ σ, nestedCountSym σ w ≤ 1 := fun σ => by simpa [nestedCountSym] using huniq_s σ
      have hul0 : ∀ ℓ_r, w.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by simpa [Val.countLoanMut] using huniq_l ℓ_r
      dsimp only [ProjResShr]; rw [ProjResShrCore_sum_left]
      cases hg0 : giveBackDataTy? R τ₀ with
      | none =>
        have hzero := splitPending_none_outputs_emp hsplit.2 hg0
        have hnv0 := outerNestedLoanVals_none_eq_nil hsplit.2 ho0 hg0
        simp only [splitRegGBsLeft, hg0]
        iintro Hshr _
        ihave Hout :
          (absMutBorrowOutputsNested γt L ctx
            ((splitPendingByTy R w τ₀).2.1.flatMap activeBorrowMutTys)
            ((((splitPendingByTy R w τ₀).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal (pipeResolvedOutTable R (.lit .unit) w τ₀))) ∗
           absProjMutOutputs γt S_sym (splitPendingByTy R w τ₀).2.2
            (((splitPendingByTy R w τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?).map
              (lookupSlotDataVal (pipeResolvedOutTable R (.lit .unit) w τ₀))) ∗
           absProjShrOutputs γt S_sym (splitPendingByTy R w τ₀).2.2 ∗
           outerNestedLoanPipeOutputs γt R (pipeResolvedOutTable R (.lit .unit) w τ₀)
             (outerNestedLoanVals R w τ₀ w_full) ∗
           (∃ ls_bor, ⌜ls_bor.Nodup ∧ ∀ ℓ', (fb ℓ').isSome = Bool.true → ℓ' ∈ ls_bor⌝ ∗
             shrTokBag γt L S fb ls_bor)) $$ [Hshr]
        · iapply (wand2_to_sep (ih hsplit.2 hm0 hub0 hus0 hul0 (dv_pending := .lit .unit)))
          isplitl [Hshr]
          · iexact Hshr
          · dsimp only [projResOpt]; rw [hg0]; ipureintro; trivial
        icases Hout with ⟨_, Hpm_out, Hshr_out, _, Hbag_out⟩
        ihave Hpm_out' : absProjMutOutputs (GF := GF) γt S_sym (splitPendingByTy R w τ₀).2.2 [] $$ [Hpm_out]
        · rw [hzero.2.2, List.map_nil]; iexact Hpm_out
        simp only [hzero.1, hzero.2.1, hzero.2.2, hnv0, List.map_nil,
          absMutBorrowOutputsNested, outerNestedLoanPipeOutputs]
        isplitl []; · ipureintro; trivial
        isplitl [Hpm_out']; · iexact Hpm_out'
        isplitl [Hshr_out]; · iexact Hshr_out
        isplitl []; · ipureintro; trivial
        · iexact Hbag_out
      | some dty0 =>
        have hgb_sum : giveBackDataTy? R (.sum τ₀ τ₁) ≠ none := by
          dsimp only [giveBackDataTy?]; rw [hg0]; cases giveBackDataTy? R τ₁ <;> simp
        obtain ⟨d_s, hd_s⟩ := Option.ne_none_iff_exists'.mp hgb_sum
        dsimp only [projResOpt]; rw [hd_s]; unfold ProjResMut
        dsimp only; rw [hd_s]; dsimp only
        cases dv_pending with
        | inl dv₀ =>
          dsimp only [splitRegGBsLeft]; rw [hg0]; dsimp only
          iintro Hshr Hopt
          iapply (wand2_to_sep (ih hsplit.2 hm0 hub0 hus0 hul0 (dv_pending := dv₀)))
          isplitl [Hshr]
          · iexact Hshr
          · dsimp only [projResOpt]; rw [hg0]; iexact Hopt
        | lit _ | rawPtr _ _ | cellId _ | pair _ _ | inr _ | adt _ _ =>
          iintro _ Hfalse; iexfalso; iexact Hfalse
  | right w τ₀_v τ₀ τ₁ w_tpl w_full τ₀_llbc shr_w _ ho1 ih =>
    cases hm with
    | right _ _ _ _ _ _ _ _ _ _ hm1 =>
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      dsimp only [splitPendingByTy, pipeResolvedOutTable, outerNestedLoanVals]
      have hub1 : ∀ ℓ_b, w.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b => by simpa [Val.countBorrowMut] using huniq_b ℓ_b
      have hus1 : ∀ σ, nestedCountSym σ w ≤ 1 := fun σ => by simpa [nestedCountSym] using huniq_s σ
      have hul1 : ∀ ℓ_r, w.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by simpa [Val.countLoanMut] using huniq_l ℓ_r
      dsimp only [ProjResShr]; rw [ProjResShrCore_sum_right]
      cases hg1 : giveBackDataTy? R τ₁ with
      | none =>
        have hzero := splitPending_none_outputs_emp hsplit.2 hg1
        have hnv1 := outerNestedLoanVals_none_eq_nil hsplit.2 ho1 hg1
        simp only [splitRegGBsRight, hg1]
        iintro Hshr _
        ihave Hout :
          (absMutBorrowOutputsNested γt L ctx
            ((splitPendingByTy R w τ₁).2.1.flatMap activeBorrowMutTys)
            ((((splitPendingByTy R w τ₁).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal (pipeResolvedOutTable R (.lit .unit) w τ₁))) ∗
           absProjMutOutputs γt S_sym (splitPendingByTy R w τ₁).2.2
            (((splitPendingByTy R w τ₁).2.2.filterMap AbsProj.projBorrowsSlotData?).map
              (lookupSlotDataVal (pipeResolvedOutTable R (.lit .unit) w τ₁))) ∗
           absProjShrOutputs γt S_sym (splitPendingByTy R w τ₁).2.2 ∗
           outerNestedLoanPipeOutputs γt R (pipeResolvedOutTable R (.lit .unit) w τ₁)
             (outerNestedLoanVals R w τ₁ w_full) ∗
           (∃ ls_bor, ⌜ls_bor.Nodup ∧ ∀ ℓ', (fb ℓ').isSome = Bool.true → ℓ' ∈ ls_bor⌝ ∗
             shrTokBag γt L S fb ls_bor)) $$ [Hshr]
        · iapply (wand2_to_sep (ih hsplit.2 hm1 hub1 hus1 hul1 (dv_pending := .lit .unit)))
          isplitl [Hshr]
          · iexact Hshr
          · dsimp only [projResOpt]; rw [hg1]; ipureintro; trivial
        icases Hout with ⟨_, Hpm_out, Hshr_out, _, Hbag_out⟩
        ihave Hpm_out' : absProjMutOutputs (GF := GF) γt S_sym (splitPendingByTy R w τ₁).2.2 [] $$ [Hpm_out]
        · rw [hzero.2.2, List.map_nil]; iexact Hpm_out
        simp only [hzero.1, hzero.2.1, hzero.2.2, hnv1, List.map_nil,
          absMutBorrowOutputsNested, outerNestedLoanPipeOutputs]
        isplitl []; · ipureintro; trivial
        isplitl [Hpm_out']; · iexact Hpm_out'
        isplitl [Hshr_out]; · iexact Hshr_out
        isplitl []; · ipureintro; trivial
        · iexact Hbag_out
      | some dty1 =>
        have hgb_sum : giveBackDataTy? R (.sum τ₀ τ₁) ≠ none := by
          dsimp only [giveBackDataTy?]; rw [hg1]; cases giveBackDataTy? R τ₀ <;> simp
        obtain ⟨d_s, hd_s⟩ := Option.ne_none_iff_exists'.mp hgb_sum
        dsimp only [projResOpt]; rw [hd_s]; unfold ProjResMut
        dsimp only; rw [hd_s]; dsimp only
        cases dv_pending with
        | inr dv₁ =>
          dsimp only [splitRegGBsRight]; rw [hg1]; dsimp only
          iintro Hshr Hopt
          iapply (wand2_to_sep (ih hsplit.2 hm1 hub1 hus1 hul1 (dv_pending := dv₁)))
          isplitl [Hshr]
          · iexact Hshr
          · dsimp only [projResOpt]; rw [hg1]; iexact Hopt
        | lit _ | rawPtr _ _ | cellId _ | pair _ _ | inl _ | adt _ _ =>
          iintro _ Hfalse; iexfalso; iexact Hfalse
  | pair v₀ v₁ τ₀ τ₁ v₀_tpl v₁_tpl v₀_full v₁_full shr₀ shr₁ ho0 ho1 ih0 ih1 =>
    generalize hshr_eq : shr₀ ++ shr₁ = shr_all at hm
    cases hm with
    | pair _ _ _ _ _ _ _ _ shr₀' shr₁' fb₀ fb₁ hm0 hm1 =>
      have hlen := outerLoansMatch_splitPendingValMatch_shr_length_eq ho0 hm0
      obtain ⟨rfl, rfl⟩ := List.append_inj hshr_eq hlen
      simp only [SplitPendingArgOK, Bool.and_eq_true] at hsplit
      have hsp : splitShrFor τ₀ v₀_full (shr₀ ++ shr₁) = some (shr₀, shr₁) :=
        outerLoansMatch_shr_splitShrFor hsplit.1 hm0 ho0 shr₁
      have hub01 : ∀ ℓ_b, v₀.countBorrowMut ℓ_b + v₁.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b => by
        simpa [Val.countBorrowMut] using huniq_b ℓ_b
      have hus01 : ∀ σ, nestedCountSym σ v₀ + nestedCountSym σ v₁ ≤ 1 := fun σ => by
        simpa [nestedCountSym] using huniq_s σ
      have hub0 : ∀ ℓ_b, v₀.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b => by have := hub01 ℓ_b; omega
      have hub1 : ∀ ℓ_b, v₁.countBorrowMut ℓ_b ≤ 1 := fun ℓ_b => by have := hub01 ℓ_b; omega
      have hus0 : ∀ σ, nestedCountSym σ v₀ ≤ 1 := fun σ => by have := hus01 σ; omega
      have hus1 : ∀ σ, nestedCountSym σ v₁ ≤ 1 := fun σ => by have := hus01 σ; omega
      have hul01 : ∀ ℓ_r, v₀.countLoanMut ℓ_r + v₁.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by
        simpa [Val.countLoanMut] using huniq_l ℓ_r
      have hul0 : ∀ ℓ_r, v₀.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by have := hul01 ℓ_r; omega
      have hul1 : ∀ ℓ_r, v₁.countLoanMut ℓ_r ≤ 1 := fun ℓ_r => by have := hul01 ℓ_r; omega
      dsimp only [ProjResShr]; rw [ProjResShrCore_pair, hsp]
      have hcombine : ∀ (d0 d1 : Option DataVal) (o0 o1 : DataVal),
          let t_all := match (d0, d1) with
            | (some x0, some x1) => pipeResolvedOutTable R x0 v₀ τ₀ ++ pipeResolvedOutTable R x1 v₁ τ₁
            | (some x0, none) => pipeResolvedOutTable R x0 v₀ τ₀
            | (none, some x1) => pipeResolvedOutTable R x1 v₁ τ₁
            | (none, none) => []
          ((d0 = some o0 ∨ (splitPendingByTy R v₀ τ₀).2.1.flatMap Val.activeBorrowsMutData = [] ∧ ((splitPendingByTy R v₀ τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?) = [] ∧ outerNestedLoanVals R v₀ τ₀ v₀_full = []) →
           (d1 = some o1 ∨ (splitPendingByTy R v₁ τ₁).2.1.flatMap Val.activeBorrowsMutData = [] ∧ ((splitPendingByTy R v₁ τ₁).2.2.filterMap AbsProj.projBorrowsSlotData?) = [] ∧ outerNestedLoanVals R v₁ τ₁ v₁_full = []) →
           (ProjResShr (GF := GF) γt R shr₀ τ₀ v₀_full ∗
            projResOpt γt R v₀_full τ₀ o0) ∗
           (ProjResShr (GF := GF) γt R shr₁ τ₁ v₁_full ∗
            projResOpt γt R v₁_full τ₁ o1) ⊢
             absMutBorrowOutputsNested γt L ctx
               ((splitPendingByTy R (.pair v₀ v₁) (.pair τ₀ τ₁)).2.1.flatMap activeBorrowMutTys)
               ((((splitPendingByTy R (.pair v₀ v₁) (.pair τ₀ τ₁)).2.1.flatMap Val.activeBorrowsMutData).map
                 (fun p => (.loan p.1, p.2))).map (lookupSlotDataVal t_all)) ∗
             absProjMutOutputs γt S_sym (splitPendingByTy R (.pair v₀ v₁) (.pair τ₀ τ₁)).2.2
               (((splitPendingByTy R (.pair v₀ v₁) (.pair τ₀ τ₁)).2.2.filterMap AbsProj.projBorrowsSlotData?).map
                 (lookupSlotDataVal t_all)) ∗
             absProjShrOutputs γt S_sym (splitPendingByTy R (.pair v₀ v₁) (.pair τ₀ τ₁)).2.2 ∗
             outerNestedLoanPipeOutputs γt R t_all
               (outerNestedLoanVals R (.pair v₀ v₁) (.pair τ₀ τ₁) (.pair v₀_full v₁_full)) ∗
             (∃ ls_bor, ⌜ls_bor.Nodup ∧ ∀ ℓ', (FracMap.add fb₀ fb₁ ℓ').isSome = Bool.true → ℓ' ∈ ls_bor⌝ ∗
               shrTokBag γt L S (FracMap.add fb₀ fb₁) ls_bor)) := by
        intro d0 d1 o0 o1 t_all hd0 hd1
        iintro ⟨H0, H1⟩
        ihave Hres0 : (absMutBorrowOutputsNested γt L ctx
            ((splitPendingByTy R v₀ τ₀).2.1.flatMap activeBorrowMutTys)
            ((((splitPendingByTy R v₀ τ₀).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal (pipeResolvedOutTable R o0 v₀ τ₀))) ∗
          absProjMutOutputs γt S_sym (splitPendingByTy R v₀ τ₀).2.2
            (((splitPendingByTy R v₀ τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?).map
              (lookupSlotDataVal (pipeResolvedOutTable R o0 v₀ τ₀))) ∗
          absProjShrOutputs γt S_sym (splitPendingByTy R v₀ τ₀).2.2 ∗
          outerNestedLoanPipeOutputs γt R (pipeResolvedOutTable R o0 v₀ τ₀)
            (outerNestedLoanVals R v₀ τ₀ v₀_full) ∗
          (∃ ls_bor, ⌜ls_bor.Nodup ∧ ∀ ℓ', (fb₀ ℓ').isSome = Bool.true → ℓ' ∈ ls_bor⌝ ∗
            shrTokBag γt L S fb₀ ls_bor)) $$ [H0]
        · iapply (wand2_to_sep (ih0 hsplit.1 hm0 hub0 hus0 hul0 (dv_pending := o0))); iexact H0
        ihave Hres1 : (absMutBorrowOutputsNested γt L ctx
            ((splitPendingByTy R v₁ τ₁).2.1.flatMap activeBorrowMutTys)
            ((((splitPendingByTy R v₁ τ₁).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal (pipeResolvedOutTable R o1 v₁ τ₁))) ∗
          absProjMutOutputs γt S_sym (splitPendingByTy R v₁ τ₁).2.2
            (((splitPendingByTy R v₁ τ₁).2.2.filterMap AbsProj.projBorrowsSlotData?).map
              (lookupSlotDataVal (pipeResolvedOutTable R o1 v₁ τ₁))) ∗
          absProjShrOutputs γt S_sym (splitPendingByTy R v₁ τ₁).2.2 ∗
          outerNestedLoanPipeOutputs γt R (pipeResolvedOutTable R o1 v₁ τ₁)
            (outerNestedLoanVals R v₁ τ₁ v₁_full) ∗
          (∃ ls_bor, ⌜ls_bor.Nodup ∧ ∀ ℓ', (fb₁ ℓ').isSome = Bool.true → ℓ' ∈ ls_bor⌝ ∗
            shrTokBag γt L S fb₁ ls_bor)) $$ [H1]
        · iapply (wand2_to_sep (ih1 hsplit.2 hm1 hub1 hus1 hul1 (dv_pending := o1))); iexact H1
        icases Hres0 with ⟨Hbm0, Hpm0, Hps0, Hnl0, ⟨%ls₀, ⟨%hnd₀, %hcov₀⟩, Hbag0⟩⟩
        icases Hres1 with ⟨Hbm1, Hpm1, Hps1, Hnl1, ⟨%ls₁, ⟨%hnd₁, %hcov₁⟩, Hbag1⟩⟩
        have hdisj01 := pair_pipeResolved_disjoint (o := o1) hsplit.2 hsplit.1
          (fun ℓ_b => by have := hub01 ℓ_b; omega) (fun σ => by have := hus01 σ; omega)
          (fun ℓ_r => by have := hul01 ℓ_r; omega)
        have hdisj10 := pair_pipeResolved_disjoint (o := o0) hsplit.1 hsplit.2 hub01 hus01 hul01
        have hbm0_eq :
            ((((splitPendingByTy R v₀ τ₀).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal t_all)) =
            ((((splitPendingByTy R v₀ τ₀).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal (pipeResolvedOutTable R o0 v₀ τ₀))) := by
          rcases hd0 with rfl | ⟨h0a, _, _⟩
          · apply List.map_congr_left; intro a ha
            cases d1 with
            | none => rfl
            | some x1 =>
              exact lookupSlotDataVal_append_eq_left_of_not_mem_right fun q hq =>
                pair_pipeResolved_disjoint (o := x1) hsplit.2 hsplit.1
                  (fun ℓ_b => by have := hub01 ℓ_b; omega) (fun σ => by have := hus01 σ; omega)
                  (fun ℓ_r => by have := hul01 ℓ_r; omega) q a hq (.inl ha)
          · simp [h0a]
        have hpm0_eq :
            (((splitPendingByTy R v₀ τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal t_all)) =
            (((splitPendingByTy R v₀ τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?).map
              (lookupSlotDataVal (pipeResolvedOutTable R o0 v₀ τ₀))) := by
          rcases hd0 with rfl | ⟨_, h0b, _⟩
          · apply List.map_congr_left; intro a ha
            cases d1 with
            | none => rfl
            | some x1 =>
              exact lookupSlotDataVal_append_eq_left_of_not_mem_right fun q hq =>
                pair_pipeResolved_disjoint (o := x1) hsplit.2 hsplit.1
                  (fun ℓ_b => by have := hub01 ℓ_b; omega) (fun σ => by have := hus01 σ; omega)
                  (fun ℓ_r => by have := hul01 ℓ_r; omega) q a hq (.inr (.inl ha))
          · simp [h0b]
        have hnl0_eq :
            outerNestedLoanPipeOutputs (GF := GF) γt R t_all (outerNestedLoanVals R v₀ τ₀ v₀_full) =
            outerNestedLoanPipeOutputs γt R (pipeResolvedOutTable R o0 v₀ τ₀) (outerNestedLoanVals R v₀ τ₀ v₀_full) := by
          rcases hd0 with rfl | ⟨_, _, h0c⟩
          · apply outerNestedLoanPipeOutputs_congr_table
            intro ℓ_r ρ' τ' v_r hm_nl
            cases d1 with
            | none => rfl
            | some x1 =>
              exact lookupSlotDataVal_append_eq_left_of_not_mem_right fun q hq => by
                rcases pipeResolvedOutTable_keys_props hsplit.2 q hq with ⟨_, _, hq1, _⟩ | ⟨_, _, _, hq1, _⟩ | ⟨ℓ', _, _, hq1, hc1, _⟩
                · intro he; cases ((congrArg Prod.fst hq1).symm.trans he)
                · intro he; cases ((congrArg Prod.fst hq1).symm.trans he)
                · intro he
                  have hSlot : SlotKey.pending ℓ' R = SlotKey.pending ℓ_r R := (congrArg Prod.fst hq1).symm.trans he
                  cases hSlot
                  have hc0 := outerNestedLoanVals_loanMut_count_pos hm_nl
                  have := hul01 ℓ_r; omega
          · rw [h0c]; rfl
        have hbm1_eq :
            ((((splitPendingByTy R v₁ τ₁).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal t_all)) =
            ((((splitPendingByTy R v₁ τ₁).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal (pipeResolvedOutTable R o1 v₁ τ₁))) := by
          rcases hd1 with rfl | ⟨h1a, _, _⟩
          · apply List.map_congr_left; intro a ha
            cases d0 with
            | none => rfl
            | some x0 =>
              exact lookupSlotDataVal_append_left_of_not_mem fun q hq =>
                pair_pipeResolved_disjoint (o := x0) hsplit.1 hsplit.2 hub01 hus01 hul01 q a hq (.inl ha)
          · simp [h1a]
        have hpm1_eq :
            (((splitPendingByTy R v₁ τ₁).2.2.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal t_all)) =
            (((splitPendingByTy R v₁ τ₁).2.2.filterMap AbsProj.projBorrowsSlotData?).map
              (lookupSlotDataVal (pipeResolvedOutTable R o1 v₁ τ₁))) := by
          rcases hd1 with rfl | ⟨_, h1b, _⟩
          · apply List.map_congr_left; intro a ha
            cases d0 with
            | none => rfl
            | some x0 =>
              exact lookupSlotDataVal_append_left_of_not_mem fun q hq =>
                pair_pipeResolved_disjoint (o := x0) hsplit.1 hsplit.2 hub01 hus01 hul01 q a hq (.inr (.inl ha))
          · simp [h1b]
        have hnl1_eq :
            outerNestedLoanPipeOutputs (GF := GF) γt R t_all (outerNestedLoanVals R v₁ τ₁ v₁_full) =
            outerNestedLoanPipeOutputs γt R (pipeResolvedOutTable R o1 v₁ τ₁) (outerNestedLoanVals R v₁ τ₁ v₁_full) := by
          rcases hd1 with rfl | ⟨_, _, h1c⟩
          · apply outerNestedLoanPipeOutputs_congr_table
            intro ℓ_r ρ' τ' v_r hm_nl
            cases d0 with
            | none => rfl
            | some x0 =>
              exact lookupSlotDataVal_append_left_of_not_mem fun q hq => by
                rcases pipeResolvedOutTable_keys_props hsplit.1 q hq with ⟨_, _, hq1, _⟩ | ⟨_, _, _, hq1, _⟩ | ⟨ℓ', _, _, hq1, hc0, _⟩
                · intro he; cases ((congrArg Prod.fst hq1).symm.trans he)
                · intro he; cases ((congrArg Prod.fst hq1).symm.trans he)
                · intro he
                  have hSlot : SlotKey.pending ℓ' R = SlotKey.pending ℓ_r R := (congrArg Prod.fst hq1).symm.trans he
                  cases hSlot
                  have hc1 := outerNestedLoanVals_loanMut_count_pos hm_nl
                  have := hul01 ℓ_r; omega
          · rw [h1c]; rfl
        clear hdisj01 hdisj10
        have hlen_bm0 : ((splitPendingByTy R v₀ τ₀).2.1.flatMap activeBorrowMutTys).length =
            ((((splitPendingByTy R v₀ τ₀).2.1.flatMap Val.activeBorrowsMutData).map (fun p => (.loan p.1, p.2))).map
              (lookupSlotDataVal t_all)).length := by
          simp only [List.length_map, List.length_flatMap]
          congr 1; apply List.map_congr_left; intro w hw
          exact (splitPendingByTy_pipeVals_props hsplit.1 w hw).2.2.2.2.2.2.2.2
        have hlen_pm0 :
            (((splitPendingByTy R v₀ τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?).map (lookupSlotDataVal t_all)).length =
            ((splitPendingByTy R v₀ τ₀).2.2.filterMap AbsProj.projBorrowsSlotData?).length := by
          simp
        dsimp only [splitPendingByTy, outerNestedLoanVals]
        simp only [List.flatMap_append, List.map_append, List.filterMap_append]
        isplitl [Hbm0 Hbm1]
        · iapply (absMutBorrowOutputsNested_append hlen_bm0).2
          rw [hbm0_eq, hbm1_eq]
          isplitl [Hbm0]; iexact Hbm0; iexact Hbm1
        · isplitl [Hpm0 Hpm1]
          · iapply (absProjMutOutputs_append hlen_pm0).2
            rw [hpm0_eq, hpm1_eq]
            isplitl [Hpm0]; iexact Hpm0; iexact Hpm1
          · isplitl [Hps0 Hps1]
            · iapply (absProjShrOutputs_append _ _).2
              isplitl [Hps0]; iexact Hps0; iexact Hps1
            · isplitl [Hnl0 Hnl1]
              · iapply (outerNestedLoanPipeOutputs_append).2
                rw [hnl0_eq, hnl1_eq]
                isplitl [Hnl0]; iexact Hnl0; iexact Hnl1
              · iapply (shrTokBag_merge_splitPending hnd₀ hnd₁ hcov₀ hcov₁) $$ Hbag0 Hbag1
      dsimp only [pipeResolvedOutTable, projResOpt]
      cases hg0 : giveBackDataTy? R τ₀ <;> cases hg1 : giveBackDataTy? R τ₁
      · have hg_pair : giveBackDataTy? R (.pair τ₀ τ₁) = none := by
          simp [giveBackDataTy?, combinePairBackTy, hg0, hg1]
        have hz0 := splitPending_none_outputs_emp hsplit.1 hg0
        have hz1 := splitPending_none_outputs_emp hsplit.2 hg1
        have hnv0 := outerNestedLoanVals_none_eq_nil hsplit.1 ho0 hg0
        have hnv1 := outerNestedLoanVals_none_eq_nil hsplit.2 ho1 hg1
        have hsp : splitRegGBsPair R τ₀ τ₁ dv_pending = (none, none) := by simp [splitRegGBsPair, hg0, hg1]
        rw [hg_pair, hsp]; dsimp only
        iintro ⟨Hs0, Hs1⟩ _
        iapply (hcombine none none (.lit .unit) (.lit .unit) (.inr ⟨hz0.2.1, hz0.2.2, hnv0⟩) (.inr ⟨hz1.2.1, hz1.2.2, hnv1⟩))
        isplitl [Hs0]
        · isplitl [Hs0]; iexact Hs0; dsimp only [projResOpt]; rw [hg0]; ipureintro; trivial
        · isplitl [Hs1]; iexact Hs1; dsimp only [projResOpt]; rw [hg1]; ipureintro; trivial
      · next dty1 =>
        have hg_pair : giveBackDataTy? R (.pair τ₀ τ₁) = some dty1 := by
          simp [giveBackDataTy?, combinePairBackTy, hg0, hg1]
        have hz0 := splitPending_none_outputs_emp hsplit.1 hg0
        have hnv0 := outerNestedLoanVals_none_eq_nil hsplit.1 ho0 hg0
        have hsp : splitRegGBsPair R τ₀ τ₁ dv_pending = (none, some dv_pending) := by simp [splitRegGBsPair, hg0, hg1]
        rw [hg_pair, hsp, projResMut_pair_eq, hg0, hg1]; dsimp only
        iintro ⟨Hs0, Hs1⟩ Hopt
        iapply (hcombine none (some dv_pending) (.lit .unit) dv_pending (.inr ⟨hz0.2.1, hz0.2.2, hnv0⟩) (.inl rfl))
        isplitl [Hs0]
        · isplitl [Hs0]; iexact Hs0; dsimp only [projResOpt]; rw [hg0]; ipureintro; trivial
        · isplitl [Hs1]; iexact Hs1; dsimp only [projResOpt]; rw [hg1]; dsimp only; iexact Hopt
      · next dty0 =>
        have hg_pair : giveBackDataTy? R (.pair τ₀ τ₁) = some dty0 := by
          simp [giveBackDataTy?, combinePairBackTy, hg0, hg1]
        have hz1 := splitPending_none_outputs_emp hsplit.2 hg1
        have hnv1 := outerNestedLoanVals_none_eq_nil hsplit.2 ho1 hg1
        have hsp : splitRegGBsPair R τ₀ τ₁ dv_pending = (some dv_pending, none) := by simp [splitRegGBsPair, hg0, hg1]
        rw [hg_pair, hsp, projResMut_pair_eq, hg0, hg1]; dsimp only
        iintro ⟨Hs0, Hs1⟩ Hopt
        iapply (hcombine (some dv_pending) none dv_pending (.lit .unit) (.inl rfl) (.inr ⟨hz1.2.1, hz1.2.2, hnv1⟩))
        isplitl [Hs0 Hopt]
        · isplitl [Hs0]; iexact Hs0; dsimp only [projResOpt]; rw [hg0]; dsimp only; iexact Hopt
        · isplitl [Hs1]; iexact Hs1; dsimp only [projResOpt]; rw [hg1]; ipureintro; trivial
      · next dty0 dty1 =>
        have hg_pair : giveBackDataTy? R (.pair τ₀ τ₁) = some (.pair dty0 dty1) := by
          simp [giveBackDataTy?, combinePairBackTy, hg0, hg1]
        rw [hg_pair, projResMut_pair_eq, hg0, hg1]; dsimp only
        cases dv_pending with
        | pair dv₀ dv₁ =>
          have hsp : splitRegGBsPair R τ₀ τ₁ (.pair dv₀ dv₁) = (some dv₀, some dv₁) := by
            simp [splitRegGBsPair, hg0, hg1]
          rw [hsp]; dsimp only
          iintro ⟨Hs0, Hs1⟩ ⟨Hopt0, Hopt1⟩
          iapply (hcombine (some dv₀) (some dv₁) dv₀ dv₁ (.inl rfl) (.inl rfl))
          isplitl [Hs0 Hopt0]
          · isplitl [Hs0]; iexact Hs0; dsimp only [projResOpt]; rw [hg0]; dsimp only; iexact Hopt0
          · isplitl [Hs1]; iexact Hs1; dsimp only [projResOpt]; rw [hg1]; dsimp only; iexact Hopt1
        | lit _ | rawPtr _ _ | cellId _ | inl _ | inr _ | adt _ _ =>
          iintro _ Hfalse; iexfalso; iexact Hfalse

end SplitPendingSoundness

end LeanDev.LLBCSharp.IrisWP
