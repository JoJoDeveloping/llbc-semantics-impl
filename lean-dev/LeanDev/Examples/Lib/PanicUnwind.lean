import LeanDev.Examples.Lib.PanicUnwindFlatRet
import LeanDev.LLBCSharp.Generic.Syntax

/-!
# `abort` & Higher-Order `std::panic::catch_unwind` External Functions (`Examples/Lib/PanicUnwind.lean`)

Main external library module implementing `PLAN_PANIC_UNWIND.md` §5.3 and re-exporting
`LeanDev.Examples.Lib.PanicUnwindFlatRet`:
1. **`abortExtern` / `abortExternFlat` (`std::process::abort`)**:
   - `abortSig`, `abortPLDecl`, `abortSem`, `abortExternFlat`, `abortExtern`,
   - `abortExternFlat_wf`, `abortExtern_wf` (`WellFormed`), `abortExtern_wfDag` (`WellFormedDag`),
   - `abortExternFlat_sound` (`ExternFnBodySound`), `abortExtern_sound` (`ExternFnBodySoundNested`),
   - `ITree.Iris` WP helpers (`wpWithFail_abortSem_eq`, `wpWithFail_abortSem`).
2. **Regime A (`catchUnwindExtern` / `catchUnwindExternFlat`)**:
   - `CatchUnwindRetOk` (`!hasMutBorrows && !containsRegion staticRegion && noRefInRef && flatMut && noRawPtrRegions`),
   - `catchUnwindSem`, `catchUnwindExternFlat`, `catchUnwindExtern`,
   - `catchUnwindExternFlat_wf`, `catchUnwindExtern_wf` (`WellFormed`), `catchUnwindExtern_wfDag` (`WellFormedDag`),
   - `catchUnwindExtern_sound` (`ExternFnBodySoundNested` across Stage 1a flat, Stage 1b depth-2 nested,
     Stage 2b general DAG / `outlives`, and `'static` environments `τ_Env`, including the
     `!cbStub.hasProjSig && cuStub.hasProjSig` Stage 1a projector bridge), plus `catchUnwindExternFlat_sound`.
3. **Regime B (`catchUnwindFlatRetExtern`)** (re-exported from `PanicUnwindFlatRet.lean`):
   - Stage 1a flat mutable-borrow-bearing return types `τ_R` (e.g. `Result<&'0 mut Int, ()>`).
4. **Polymorphic `GFunSig` Companions & `ITree.Iris` WP Helpers**:
   - `gAbortSig`, `gAbortUnitSig`, `gCatchUnwindSig`, `gCatchUnwind2Sig`, `gCatchUnwindMutSig`
     (all with `noUnwind := Bool.true`) and `substGFunSig` lowering equalities,
   - `wpWithFail_catchUnwindSem_eq`, `wpWithFail_catchUnwindSem`, `wpWith_catchUnwindSem`,
     `wp_catchUnwindSem`, and `wrapFnToSem*` evaluation helpers.
-/

namespace LeanDev.LLBC.PanicUnwindLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-! ## Section 1: Regime A — `catchUnwindExtern` (`std::panic::catch_unwind` for Arbitrary `τ_Env` & Non-Mut `τ_R`) -/

/-- Decidable return-type guard for Regime A `catchUnwindExtern` (`PLAN_PANIC_UNWIND.md` §5.3):
    `τ_R` carries no mutable borrows (`!hasMutBorrows`), no `'static` region (`!containsRegion staticRegion`),
    and satisfies `noRefInRef && flatMut && noRawPtrRegions` (covering borrow-free scalars/ADTs/sums
    as well as flat finite shared borrows like `&'a Int`), while `τ_Env` is completely unrestricted
    across Stage 1a flat, Stage 1b depth-2 nested, Stage 2b general DAG / `outlives`, and `'static`! -/
def CatchUnwindRetOk (τ_R : LLBCSharp.Ty) : Bool :=
  !τ_R.hasMutBorrows &&
  !τ_R.containsRegion staticRegion &&
  τ_R.noRefInRef &&
  τ_R.flatMut &&
  τ_R.noRawPtrRegions

/-- `ITree` semantics for Regime A `catchUnwindExtern`:
    binds `cb_sem argVals`, wrapping normal returns `.inl (dv_ret, okBacks)` into `Ok` (`.inl dv_ret`)
    and panic unwinds `.inr panicBacks` into `Err(())` (`.inr (.lit .unit)`) with zero backward-closure
    adaptation! -/
def catchUnwindSem {Eff : LeanDev.ITree.Effect}
    (cb_sem : LLBCSharp.FnSem Eff) : LLBCSharp.FnSem Eff :=
  fun argVals =>
    ITree.bind (cb_sem argVals) fun
      | .inl (dv_ret, okBacks) => .ret (.inl (.inl dv_ret, okBacks))
      | .inr panicBacks        => .ret (.inl (.inr (.lit .unit), panicBacks))

/-- Stage 1a flat `ExternFun Eff` for Regime A `std::panic::catch_unwind`. -/
def catchUnwindExternFlat {Eff : LeanDev.ITree.Effect}
    (cbSig : LLBC.FunSig) (cb_sem : LLBCSharp.FnSem Eff)
    (name : String := "catch_unwind") : ExternFun Eff :=
  { sig := catchUnwindSig cbSig name
    plDecl := catchUnwindPLDecl (callbackEnvTy cbSig) cbSig.retTy cbSig.name name
    fSem := catchUnwindSem cb_sem }

/-- Stage 1b/2b `ExternFunNested Eff` for Regime A `std::panic::catch_unwind`. -/
def catchUnwindExtern {Eff : LeanDev.ITree.Effect}
    (cbSig : LLBC.FunSig) (cb_sem : LLBCSharp.FnSem Eff)
    (name : String := "catch_unwind") : ExternFunNested Eff :=
  { sig := catchUnwindSig cbSig name
    plDecl := catchUnwindPLDecl (callbackEnvTy cbSig) cbSig.retTy cbSig.name name
    fSem := catchUnwindSem cb_sem }

@[simp] theorem catchUnwindExtern_sig {Eff : LeanDev.ITree.Effect}
    (cbSig : LLBC.FunSig) (cb_sem : LLBCSharp.FnSem Eff) (name : String) :
    (catchUnwindExtern cbSig cb_sem name).sig = catchUnwindSig cbSig name := rfl
@[simp] theorem catchUnwindExtern_plDecl {Eff : LeanDev.ITree.Effect}
    (cbSig : LLBC.FunSig) (cb_sem : LLBCSharp.FnSem Eff) (name : String) :
    (catchUnwindExtern cbSig cb_sem name).plDecl =
      catchUnwindPLDecl (callbackEnvTy cbSig) cbSig.retTy cbSig.name name := rfl
@[simp] theorem catchUnwindExtern_fSem {Eff : LeanDev.ITree.Effect}
    (cbSig : LLBC.FunSig) (cb_sem : LLBCSharp.FnSem Eff) (name : String) :
    (catchUnwindExtern cbSig cb_sem name).fSem = catchUnwindSem cb_sem := rfl

/-! ### Pure Return-Type & Region-DAG Invariance Lemmas under `hasMutBorrows = Bool.false` -/

section NonMutRetInvariance

theorem collectNestedOuterRegions_nil_of_hasMutBorrows_false (ρ : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.collectNestedOuterRegions ρ = [] := by
  intro τ; induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | ref _ _ ih | unsafeCell _ ih => intro h; exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions, ih₀ h.1, ih₁ h.2]

theorem collectNestedOuterRegionsDag_nil_of_hasMutBorrows_false (ρ : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.collectNestedOuterRegionsDag ρ = [] := by
  intro τ; induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | ref _ _ ih | unsafeCell _ ih => intro h; exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, ih₀ h.1, ih₁ h.2]

theorem hasSelfNestedMut_false_of_hasMutBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.hasSelfNestedMut = Bool.false := by
  intro τ; induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | ref _ _ ih | unsafeCell _ ih => intro h; exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, ih₀ h.1, ih₁ h.2]

theorem hasNestedMut_false_of_hasMutBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.hasNestedMut = Bool.false := by
  intro τ; induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | ref _ _ ih | unsafeCell _ ih => intro h; exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasNestedMut, ih₀ h.1, ih₁ h.2]

theorem hasNestedMutDag_false_of_hasMutBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.hasNestedMutDag = Bool.false := by
  intro τ; induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | ref _ _ ih | unsafeCell _ ih => intro h; exact ih h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasNestedMutDag, ih₀ h.1, ih₁ h.2]

theorem noNestedMutInSum_true_of_hasMutBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.noNestedMutInSum = Bool.true := by
  intro τ; induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | ref _ τ_in _ | unsafeCell τ_in _ =>
    intro h; have h_in : τ_in.hasMutBorrows = Bool.false := h
    simp [LLBCSharp.Ty.noNestedMutInSum, hasNestedMut_false_of_hasMutBorrows_false h_in]
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noNestedMutInSum, ih₀ h.1, ih₁ h.2]
  | sum _ _ _ _ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noNestedMutInSum, hasNestedMut_false_of_hasMutBorrows_false h.1,
      hasNestedMut_false_of_hasMutBorrows_false h.2, h.1, h.2]

theorem noNestedMutInSumDag_true_of_hasMutBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.noNestedMutInSumDag = Bool.true := by
  intro τ; induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | ref _ τ_in _ | unsafeCell τ_in _ =>
    intro h; have h_in : τ_in.hasMutBorrows = Bool.false := h
    simp [LLBCSharp.Ty.noNestedMutInSumDag, hasNestedMutDag_false_of_hasMutBorrows_false h_in]
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noNestedMutInSumDag, ih₀ h.1, ih₁ h.2]
  | sum _ _ _ _ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noNestedMutInSumDag, hasNestedMutDag_false_of_hasMutBorrows_false h.1,
      hasNestedMutDag_false_of_hasMutBorrows_false h.2, h.1, h.2]

theorem nestedMutInnerDataTysAt_nil_of_hasMutBorrows_false (ρ : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.nestedMutInnerDataTysAt ρ = [] := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.nestedMutInnerDataTysAt, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro _; rfl

theorem nestedMutInnerDataTysForOuter_nil_of_hasMutBorrows_false (ρ_out ρ_in : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.nestedMutInnerDataTysForOuter ρ_out ρ_in = [] := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuter, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro _; rfl

theorem nestedMutInnerDataTysAtDag_nil_of_hasMutBorrows_false (ρ : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.nestedMutInnerDataTysAtDag ρ = [] := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.nestedMutInnerDataTysAtDag, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro _; rfl

theorem nestedMutInnerDataTysForOuterDag_nil_of_hasMutBorrows_false (ρ_out ρ_in : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.nestedMutInnerDataTysForOuterDag ρ_out ρ_in = [] := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro _; rfl

theorem flatDirectMutDataTysAt_nil_of_hasMutBorrows_false (ρ : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.flatDirectMutDataTysAt ρ = [] := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatDirectMutDataTysAt, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro _; rfl

theorem mayEmitDirectMutProj_false_of_hasMutBorrows_false (ρ : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.mayEmitDirectMutProj ρ = Bool.false := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.mayEmitDirectMutProj, ih₀ h.1, ih₁ h.2]
  | sum _ _ _ _ =>
    intro h; simp [LLBCSharp.Ty.mayEmitDirectMutProj, giveBackDataTy?_eq_none_of_hasMutBorrows_false [ρ] h]
  | adt s =>
    intro h; simp [LLBCSharp.Ty.mayEmitDirectMutProj, giveBackDataTy?_eq_none_of_hasMutBorrows_false [ρ] (τ := .adt s) h]
  | _ => intro _; rfl

theorem mayEmitDirectMutProjDag_false_of_hasMutBorrows_false (ρ : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.mayEmitDirectMutProjDag ρ = Bool.false := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.mayEmitDirectMutProjDag, ih₀ h.1, ih₁ h.2]
  | sum _ _ _ _ =>
    intro h; simp [LLBCSharp.Ty.mayEmitDirectMutProjDag, LLBCSharp.giveBackDataTyDag?,
      giveBackDataTy?_eq_none_of_hasMutBorrows_false [ρ] h]
  | adt s =>
    intro h; simp [LLBCSharp.Ty.mayEmitDirectMutProjDag, LLBCSharp.giveBackDataTyDag?,
      giveBackDataTy?_eq_none_of_hasMutBorrows_false [ρ] (τ := .adt s) h]
  | _ => intro _; rfl

theorem nestedChildEraseOk_true_of_hasMutBorrows_false (r : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.nestedChildEraseOk r = Bool.true := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.nestedChildEraseOk, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro _; rfl

theorem noNestedMutUnderRegion_true_of_hasMutBorrows_false (r : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.noNestedMutUnderRegion r = Bool.true := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noNestedMutUnderRegion, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro _; rfl

theorem nestedRetChildPairs_nil_of_hasMutBorrows_false (r : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.nestedRetChildPairs r = [] := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.nestedRetChildPairs, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro _; rfl

theorem nestedChildGiveBackSomeDag_true_of_hasMutBorrows_false (r : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.nestedChildGiveBackSomeDag r = Bool.true := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.nestedChildGiveBackSomeDag, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro _; rfl

theorem nestedRetChildPairsDag_nil_of_hasMutBorrows_false (r : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = Bool.false → τ.nestedRetChildPairsDag r = [] := by
  intro τ; induction τ with
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.nestedRetChildPairsDag, ih₀ h.1, ih₁ h.2]
  | refMut _ _ _ => intro h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro _; rfl

theorem sum_unit_hasMutBorrows_false {τ : LLBCSharp.Ty} (h : τ.hasMutBorrows = Bool.false) :
    (LLBCSharp.Ty.sum τ .unit).hasMutBorrows = Bool.false := by
  simp [LLBCSharp.Ty.hasMutBorrows, h]

theorem outerRegionsOfInnerTys_eq_of_hasMutBorrows_false (paramTys : List LLBCSharp.Ty)
    {τ₁ τ₂ : LLBCSharp.Ty}
    (h₁ : τ₁.hasMutBorrows = Bool.false) (h₂ : τ₂.hasMutBorrows = Bool.false) :
    LLBCSharp.outerRegionsOfInnerTys paramTys τ₁ =
      LLBCSharp.outerRegionsOfInnerTys paramTys τ₂ := by
  funext ρ
  dsimp only [LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner]
  rw [collectNestedOuterRegions_nil_of_hasMutBorrows_false ρ h₁,
    collectNestedOuterRegions_nil_of_hasMutBorrows_false ρ h₂]

theorem nestedInnerRegionsOf_eq_of_hasMutBorrows_false (regions : List LLBCSharp.RegionVar)
    (paramTys : List LLBCSharp.Ty) {τ₁ τ₂ : LLBCSharp.Ty}
    (h₁ : τ₁.hasMutBorrows = Bool.false) (h₂ : τ₂.hasMutBorrows = Bool.false) :
    LLBCSharp.nestedInnerRegionsOf regions paramTys τ₁ =
      LLBCSharp.nestedInnerRegionsOf regions paramTys τ₂ := by
  dsimp only [LLBCSharp.nestedInnerRegionsOf, LLBCSharp.isNestedInnerRegion]
  congr 1; funext ρ
  change (!(LLBCSharp.outerRegionsOfInnerTys paramTys τ₁ ρ).isEmpty) =
    (!(LLBCSharp.outerRegionsOfInnerTys paramTys τ₂ ρ).isEmpty)
  rw [outerRegionsOfInnerTys_eq_of_hasMutBorrows_false paramTys h₁ h₂]

theorem outerRegionsOfInnerDagTys_eq_of_hasMutBorrows_false (paramTys : List LLBCSharp.Ty)
    {τ₁ τ₂ : LLBCSharp.Ty}
    (h₁ : τ₁.hasMutBorrows = Bool.false) (h₂ : τ₂.hasMutBorrows = Bool.false) :
    LLBCSharp.outerRegionsOfInnerDagTys paramTys τ₁ =
      LLBCSharp.outerRegionsOfInnerDagTys paramTys τ₂ := by
  funext ρ
  dsimp only [LLBCSharp.outerRegionsOfInnerDagTys, LLBCSharp.outerRegionsOfInnerDag]
  rw [collectNestedOuterRegionsDag_nil_of_hasMutBorrows_false ρ h₁,
    collectNestedOuterRegionsDag_nil_of_hasMutBorrows_false ρ h₂]

theorem nestedInnerRegionsDagOf_eq_of_hasMutBorrows_false (regions : List LLBCSharp.RegionVar)
    (paramTys : List LLBCSharp.Ty) {τ₁ τ₂ : LLBCSharp.Ty}
    (h₁ : τ₁.hasMutBorrows = Bool.false) (h₂ : τ₂.hasMutBorrows = Bool.false) :
    LLBCSharp.nestedInnerRegionsDagOf regions paramTys τ₁ =
      LLBCSharp.nestedInnerRegionsDagOf regions paramTys τ₂ := by
  dsimp only [LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag]
  congr 1; funext ρ
  change (!(LLBCSharp.outerRegionsOfInnerDagTys paramTys τ₁ ρ).isEmpty) =
    (!(LLBCSharp.outerRegionsOfInnerDagTys paramTys τ₂ ρ).isEmpty)
  rw [outerRegionsOfInnerDagTys_eq_of_hasMutBorrows_false paramTys h₁ h₂]

theorem wellShapedNested2Sig_eq_of_hasMutBorrows_false (regions : List LLBCSharp.RegionVar)
    (paramTys : List LLBCSharp.Ty) {τ₁ τ₂ : LLBCSharp.Ty}
    (h₁ : τ₁.hasMutBorrows = Bool.false) (h₂ : τ₂.hasMutBorrows = Bool.false) :
    LLBCSharp.wellShapedNested2Sig regions paramTys τ₁ =
      LLBCSharp.wellShapedNested2Sig regions paramTys τ₂ := by
  have hni := nestedInnerRegionsOf_eq_of_hasMutBorrows_false regions paramTys h₁ h₂
  have hout := outerRegionsOfInnerTys_eq_of_hasMutBorrows_false paramTys h₁ h₂
  have hself : LLBCSharp.hasSelfNestedMutTys paramTys τ₁ =
      LLBCSharp.hasSelfNestedMutTys paramTys τ₂ := by
    dsimp only [LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut]
    rw [hasSelfNestedMut_false_of_hasMutBorrows_false h₁,
      hasSelfNestedMut_false_of_hasMutBorrows_false h₂]
  have hchild : ∀ ρ_out,
      LLBCSharp.outerChildDataTysSig regions paramTys τ₁ ρ_out = [] ∧
      LLBCSharp.outerChildDataTysSig regions paramTys τ₂ ρ_out = [] := fun ρ_out => by
    constructor <;>
    · dsimp only [LLBCSharp.outerChildDataTysSig]
      exact List.flatMap_eq_nil_iff.mpr fun ρ_in _ =>
        by first
           | exact nestedMutInnerDataTysForOuter_nil_of_hasMutBorrows_false ρ_out ρ_in h₁
           | exact nestedMutInnerDataTysForOuter_nil_of_hasMutBorrows_false ρ_out ρ_in h₂
  have hret_match : LLBCSharp.retNestedChildMatchesErase regions paramTys τ₁ =
      LLBCSharp.retNestedChildMatchesErase regions paramTys τ₂ := by
    dsimp only [LLBCSharp.retNestedChildMatchesErase]
    rw [hni, hout]
    congr 1; funext r
    simp [nestedMutInnerDataTysForOuter_nil_of_hasMutBorrows_false _ r h₁,
      nestedMutInnerDataTysForOuter_nil_of_hasMutBorrows_false _ r h₂,
      nestedChildEraseOk_true_of_hasMutBorrows_false r h₁,
      nestedChildEraseOk_true_of_hasMutBorrows_false r h₂,
      noNestedMutUnderRegion_true_of_hasMutBorrows_false r h₁,
      noNestedMutUnderRegion_true_of_hasMutBorrows_false r h₂,
      nestedRetChildPairs_nil_of_hasMutBorrows_false r h₁,
      nestedRetChildPairs_nil_of_hasMutBorrows_false r h₂]
  dsimp only [LLBCSharp.wellShapedNested2Sig]
  rw [hni, hout, hself, hret_match,
    noNestedMutInSum_true_of_hasMutBorrows_false h₁,
    noNestedMutInSum_true_of_hasMutBorrows_false h₂]
  congr 1; congr 1
  congr 1; congr 1; funext ρ
  have hc_eq : LLBCSharp.outerChildDataTysSig regions paramTys τ₁ =
      LLBCSharp.outerChildDataTysSig regions paramTys τ₂ :=
    funext fun ρ' => (hchild ρ').1.trans (hchild ρ').2.symm
  rw [hc_eq]
  simp [nestedMutInnerDataTysAt_nil_of_hasMutBorrows_false ρ h₁,
    nestedMutInnerDataTysAt_nil_of_hasMutBorrows_false ρ h₂,
    mayEmitDirectMutProj_false_of_hasMutBorrows_false ρ h₁,
    mayEmitDirectMutProj_false_of_hasMutBorrows_false ρ h₂]

theorem wellShapedDagSig_eq_of_hasMutBorrows_false (regions : List LLBCSharp.RegionVar)
    (paramTys : List LLBCSharp.Ty) {τ₁ τ₂ : LLBCSharp.Ty}
    (outlives : List (LLBCSharp.RegionVar × LLBCSharp.RegionVar))
    (h₁ : τ₁.hasMutBorrows = Bool.false) (h₂ : τ₂.hasMutBorrows = Bool.false) :
    LLBCSharp.wellShapedDagSig regions paramTys τ₁ outlives =
      LLBCSharp.wellShapedDagSig regions paramTys τ₂ outlives := by
  have hni := nestedInnerRegionsDagOf_eq_of_hasMutBorrows_false regions paramTys h₁ h₂
  have hout := outerRegionsOfInnerDagTys_eq_of_hasMutBorrows_false paramTys h₁ h₂
  have hself : LLBCSharp.hasSelfNestedMutDagTys paramTys τ₁ =
      LLBCSharp.hasSelfNestedMutDagTys paramTys τ₂ := by
    dsimp only [LLBCSharp.hasSelfNestedMutDagTys]
    rw [hasSelfNestedMut_false_of_hasMutBorrows_false h₁,
      hasSelfNestedMut_false_of_hasMutBorrows_false h₂]
  have hret_match : LLBCSharp.retNestedChildMatchesEraseDag regions paramTys τ₁ =
      LLBCSharp.retNestedChildMatchesEraseDag regions paramTys τ₂ := by
    dsimp only [LLBCSharp.retNestedChildMatchesEraseDag]
    rw [hni, hout]
    congr 1; funext r
    simp [nestedChildGiveBackSomeDag_true_of_hasMutBorrows_false r h₁,
      nestedChildGiveBackSomeDag_true_of_hasMutBorrows_false r h₂,
      nestedRetChildPairsDag_nil_of_hasMutBorrows_false r h₁,
      nestedRetChildPairsDag_nil_of_hasMutBorrows_false r h₂,
      nestedMutInnerDataTysForOuterDag_nil_of_hasMutBorrows_false _ r h₁,
      nestedMutInnerDataTysForOuterDag_nil_of_hasMutBorrows_false _ r h₂]
  dsimp only [LLBCSharp.wellShapedDagSig]
  rw [hni, hout, hself, hret_match,
    noNestedMutInSumDag_true_of_hasMutBorrows_false h₁,
    noNestedMutInSumDag_true_of_hasMutBorrows_false h₂]
  congr 1; congr 1; congr 1
  congr 1; congr 1; funext ρ
  simp [nestedMutInnerDataTysForOuterDag_nil_of_hasMutBorrows_false _ ρ h₁,
    nestedMutInnerDataTysForOuterDag_nil_of_hasMutBorrows_false _ ρ h₂,
    nestedMutInnerDataTysAtDag_nil_of_hasMutBorrows_false ρ h₁,
    nestedMutInnerDataTysAtDag_nil_of_hasMutBorrows_false ρ h₂,
    mayEmitDirectMutProjDag_false_of_hasMutBorrows_false ρ h₁,
    mayEmitDirectMutProjDag_false_of_hasMutBorrows_false ρ h₂]

private theorem peelOutlOne_eq_of_hasMutBorrows_false
    (outlChildren : LLBCSharp.RegionVar → List LLBCSharp.RegionVar)
    (reaches : LLBCSharp.RegionVar → Bool)
    (paramTys : List LLBCSharp.Ty) {τ₁ τ₂ : LLBCSharp.Ty}
    (regs : List LLBCSharp.RegionVar) (fuel : Nat)
    (h₁ : τ₁.hasMutBorrows = Bool.false) (h₂ : τ₂.hasMutBorrows = Bool.false) :
    LLBCSharp.peelOutlOne outlChildren reaches paramTys τ₁ regs fuel =
      LLBCSharp.peelOutlOne outlChildren reaches paramTys τ₂ regs fuel := by
  funext acc r_long
  dsimp only [LLBCSharp.peelOutlOne]
  rw [flatDirectMutDataTysAt_nil_of_hasMutBorrows_false r_long h₁,
    flatDirectMutDataTysAt_nil_of_hasMutBorrows_false r_long h₂]

private theorem peelOutlEdges_eq_of_hasMutBorrows_false
    (outlChildren : LLBCSharp.RegionVar → List LLBCSharp.RegionVar)
    (reaches : LLBCSharp.RegionVar → Bool)
    (paramTys : List LLBCSharp.Ty) {τ₁ τ₂ : LLBCSharp.Ty}
    (regs : List LLBCSharp.RegionVar) (reachFuel : Nat)
    (h₁ : τ₁.hasMutBorrows = Bool.false) (h₂ : τ₂.hasMutBorrows = Bool.false) :
    ∀ (n : Nat) (rem : List LLBCSharp.RegionVar)
      (acc : List ((LLBCSharp.RegionVar × LLBCSharp.RegionVar) × List DataTy)),
      LLBCSharp.peelOutlEdges outlChildren reaches paramTys τ₁ regs reachFuel n rem acc =
        LLBCSharp.peelOutlEdges outlChildren reaches paramTys τ₂ regs reachFuel n rem acc
  | 0, _, _ => rfl
  | n + 1, rem, acc => by
    dsimp only [LLBCSharp.peelOutlEdges]
    rw [peelOutlOne_eq_of_hasMutBorrows_false outlChildren reaches paramTys regs reachFuel h₁ h₂]
    split
    · rfl
    · split
      · rfl
      · exact peelOutlEdges_eq_of_hasMutBorrows_false outlChildren reaches paramTys regs reachFuel
          h₁ h₂ n _ _

theorem inferRemSlotTysSig_eq_of_hasMutBorrows_false (regions : List LLBCSharp.RegionVar)
    (paramTys : List LLBCSharp.Ty) {τ₁ τ₂ : LLBCSharp.Ty}
    (h₁ : τ₁.hasMutBorrows = Bool.false) (h₂ : τ₂.hasMutBorrows = Bool.false) :
    LLBCSharp.inferRemSlotTysSig regions paramTys τ₁ =
      LLBCSharp.inferRemSlotTysSig regions paramTys τ₂ := by
  dsimp only [LLBCSharp.inferRemSlotTysSig]
  rw [nestedInnerRegionsDagOf_eq_of_hasMutBorrows_false regions paramTys h₁ h₂]
  congr 1; funext ρ
  rw [nestedMutInnerDataTysAtDag_nil_of_hasMutBorrows_false ρ h₁,
    nestedMutInnerDataTysAtDag_nil_of_hasMutBorrows_false ρ h₂]

theorem inferRemEdgeSlotTysSig_eq_of_hasMutBorrows_false (regions : List LLBCSharp.RegionVar)
    (paramTys : List LLBCSharp.Ty) {τ₁ τ₂ : LLBCSharp.Ty}
    (outlives : List (LLBCSharp.RegionVar × LLBCSharp.RegionVar))
    (h₁ : τ₁.hasMutBorrows = Bool.false) (h₂ : τ₂.hasMutBorrows = Bool.false) :
    LLBCSharp.inferRemEdgeSlotTysSig regions paramTys τ₁ outlives =
      LLBCSharp.inferRemEdgeSlotTysSig regions paramTys τ₂ outlives := by
  dsimp only [LLBCSharp.inferRemEdgeSlotTysSig]
  split
  · rfl
  · have hni := nestedInnerRegionsDagOf_eq_of_hasMutBorrows_false regions paramTys h₁ h₂
    have hout := outerRegionsOfInnerDagTys_eq_of_hasMutBorrows_false paramTys h₁ h₂
    have hrem := inferRemSlotTysSig_eq_of_hasMutBorrows_false regions paramTys h₁ h₂
    rw [hni, hout, hrem]
    simp only [flatDirectMutDataTysAt_nil_of_hasMutBorrows_false _ h₁,
      flatDirectMutDataTysAt_nil_of_hasMutBorrows_false _ h₂]
    congr 1; funext r_long
    congr 1; funext r_short
    rw [peelOutlEdges_eq_of_hasMutBorrows_false _ _ paramTys _ _ h₁ h₂]

theorem catchUnwindSig_inferRemSlotTys_eq {cbSig : LLBC.FunSig} (name : String)
    (hnomut : (LLBCSharp.toSymbolicTy cbSig.retTy).hasMutBorrows = Bool.false) :
    LLBCSharp.inferRemSlotTysFunSig (catchUnwindSig cbSig name) =
      LLBCSharp.inferRemSlotTysFunSig cbSig :=
  inferRemSlotTysSig_eq_of_hasMutBorrows_false cbSig.regions
    (cbSig.params.map (LLBCSharp.toSymbolicTy ∘ Prod.snd))
    (sum_unit_hasMutBorrows_false hnomut) hnomut

theorem catchUnwindSig_inferRemEdgeSlotTys_eq {cbSig : LLBC.FunSig} (name : String)
    (hnomut : (LLBCSharp.toSymbolicTy cbSig.retTy).hasMutBorrows = Bool.false) :
    LLBCSharp.inferRemEdgeSlotTysFunSig (catchUnwindSig cbSig name) =
      LLBCSharp.inferRemEdgeSlotTysFunSig cbSig :=
  inferRemEdgeSlotTysSig_eq_of_hasMutBorrows_false cbSig.regions
    (cbSig.params.map (LLBCSharp.toSymbolicTy ∘ Prod.snd)) cbSig.outlives
    (sum_unit_hasMutBorrows_false hnomut) hnomut

/-! ### Panic-to-Return Residual Slot Equalities under `hasMutBorrows = Bool.false` -/

private theorem nodup_map_inj {α β : Type _} {xs : List α} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) (hxs : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x rest ih =>
    rw [List.nodup_cons] at hxs
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hxs.2⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    exact hxs.1 (hinj y x hfy ▸ hy)

private theorem nodup_flatMap_of_disjoint {α β : Type _} {xs : List α} {f : α → List β}
    (hxs : xs.Nodup) (hf : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ xs, ∀ a₂ ∈ xs, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x rest ih =>
    rw [List.nodup_cons] at hxs
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x List.mem_cons_self,
      ih hxs.2 (fun a ha => hf a (List.mem_cons_of_mem _ ha))
        (fun a₁ h₁ a₂ h₂ => hdisj a₁ (List.mem_cons_of_mem _ h₁) a₂ (List.mem_cons_of_mem _ h₂)),
      fun b₁ hb₁ b₂ hb₂ heq => ?_⟩
    subst heq
    obtain ⟨a₂, ha₂, hba₂⟩ := List.mem_flatMap.mp hb₂
    have hne : x ≠ a₂ := fun h => hxs.1 (h ▸ ha₂)
    exact hdisj x List.mem_cons_self a₂ (List.mem_cons_of_mem _ ha₂) hne b₁ hb₁ hba₂

private theorem find?_filterMap_unique_key {α β γ : Type _} [BEq β] [LawfulBEq β]
    {xs : List α} (hnd : xs.Nodup) (key : α → β)
    (hkey_inj : ∀ a₁ ∈ xs, ∀ a₂ ∈ xs, key a₁ = key a₂ → a₁ = a₂)
    (val? : α → Option γ) {a : α} (ha : a ∈ xs) :
    ((xs.filterMap fun x => (val? x).map fun v => (key x, v)).find?
      (fun p => p.1 == key a)).map Prod.snd = val? a := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filterMap_cons]
    rcases List.mem_cons.mp ha with rfl | htl
    · cases hv : val? a with
      | none =>
        dsimp only [Option.map]
        have hnone : ((rest.filterMap fun x => (val? x).map fun v => (key x, v)).find?
            (fun p => p.1 == key a)) = none := by
          rw [List.find?_eq_none]
          intro p hp
          obtain ⟨x', hx', hpx⟩ := List.mem_filterMap.mp hp
          obtain ⟨v', _, rfl⟩ := Option.map_eq_some_iff.mp hpx
          simp only [beq_iff_eq]
          intro heq
          exact hnd.1 (hkey_inj x' (List.mem_cons_of_mem _ hx') a List.mem_cons_self heq ▸ hx')
        erw [hnone]
      | some v =>
        simp
    · have hne_key : key x ≠ key a := fun heq =>
        hnd.1 (hkey_inj x List.mem_cons_self a (List.mem_cons_of_mem _ htl) heq ▸ htl)
      cases hv : val? x with
      | none =>
        exact ih hnd.2 (fun a₁ h₁ a₂ h₂ =>
          hkey_inj a₁ (List.mem_cons_of_mem _ h₁) a₂ (List.mem_cons_of_mem _ h₂)) htl
      | some v =>
        dsimp only [Option.map, List.find?_cons]
        rw [beq_false_of_ne hne_key]
        exact ih hnd.2 (fun a₁ h₁ a₂ h₂ =>
          hkey_inj a₁ (List.mem_cons_of_mem _ h₁) a₂ (List.mem_cons_of_mem _ h₂)) htl

theorem remSlotTysPanicFor_eq_remSlotTysFor_of_stub {cbSig : LLBC.FunSig} {cbFd : LLBCSharp.FunDecl}
    (hcb_stub : eraseFunDeclBody cbFd = ExternFunNested.stubOfSig cbSig)
    (hnd_reg : cbSig.regions.Nodup)
    (hnomut : (LLBCSharp.toSymbolicTy cbSig.retTy).hasMutBorrows = Bool.false)
    (r : LLBCSharp.RegionVar) :
    cbFd.remSlotTysPanicFor r = cbFd.remSlotTysFor r := by
  obtain ⟨hregs, hparams, hret, _, _, hrem, _⟩ := funDecl_sig_fields_of_erase hcb_stub
  let paramTys := cbSig.params.map (LLBCSharp.toSymbolicTy ∘ Prod.snd)
  let τ_R := LLBCSharp.toSymbolicTy cbSig.retTy
  have hpt_eq : cbFd.params.map Prod.snd = paramTys := by
    rw [hparams]; simp [LLBC.FunSig.toSymbolicStub, paramTys, List.map_map, Function.comp_def]
  have hni_eq : cbFd.nestedInnerRegionsDag =
      LLBCSharp.nestedInnerRegionsDagOf cbSig.regions paramTys τ_R := by
    dsimp only [LLBCSharp.FunDecl.nestedInnerRegionsDag]
    rw [hregs, hpt_eq, hret]; rfl
  have hnd_ni : (LLBCSharp.nestedInnerRegionsDagOf cbSig.regions paramTys τ_R).Nodup :=
    hnd_reg.sublist List.filter_sublist
  dsimp only [LLBCSharp.FunDecl.remSlotTysPanicFor, LLBCSharp.FunDecl.remSlotTysFor,
    LLBCSharp.lookupErasedSlotTys]
  rw [hni_eq, hpt_eq, hrem]
  dsimp only [ExternFunNested.stubOfSig, LLBCSharp.inferRemSlotTysFunSig,
    LLBCSharp.inferRemSlotTysSig]
  let val? : LLBCSharp.RegionVar → Option (List LLBCSharp.Ty) := fun ρ =>
    let rem := paramTys.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag ρ)
    if rem.isEmpty then none
    else some ((rem.map LLBCSharp.dataTyToDummyLLBCTy).map LLBCSharp.toSymbolicTy)
  have htbl_eq :
      ((LLBCSharp.nestedInnerRegionsDagOf cbSig.regions paramTys τ_R).filterMap fun ρ =>
        let paramNest := paramTys.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag ρ)
        let retNest := τ_R.nestedMutInnerDataTysAtDag ρ
        let rem := LLBCSharp.subtractSlotDataTys paramNest retNest
        if rem.isEmpty then none else some (ρ, rem.map LLBCSharp.dataTyToDummyLLBCTy)).map
        (fun x => (x.1, x.2.map LLBCSharp.toSymbolicTy)) =
      (LLBCSharp.nestedInnerRegionsDagOf cbSig.regions paramTys τ_R).filterMap
        (fun ρ => (val? ρ).map fun v => (ρ, v)) := by
    rw [List.map_filterMap]
    congr 1; funext ρ
    dsimp only [val?]
    rw [nestedMutInnerDataTysAtDag_nil_of_hasMutBorrows_false ρ hnomut,
      LLBCSharp.subtractSlotDataTys_nil_right]
    split <;> rfl
  rw [htbl_eq]
  by_cases hr : (LLBCSharp.nestedInnerRegionsDagOf cbSig.regions paramTys τ_R).contains r = Bool.true
  · simp only [hr, ↓reduceIte]
    have hrmem := List.contains_iff_mem.mp hr
    have hf := find?_filterMap_unique_key hnd_ni id (fun _ _ _ _ h => h) val? hrmem
    dsimp only [val?, id_eq] at hf
    cases hfind : ((LLBCSharp.nestedInnerRegionsDagOf cbSig.regions paramTys τ_R).filterMap
        fun ρ => (val? ρ).map fun v => (ρ, v)).find? (fun x => x.1 == r) with
    | none =>
      rw [hfind] at hf
      dsimp only [Option.map] at hf
      split at hf
      · rename_i hemp
        exact List.isEmpty_iff.mp hemp
      · cases hf
    | some p =>
      rcases p with ⟨pr, ptys⟩
      rw [hfind] at hf
      dsimp only [Option.map] at hf ⊢
      split at hf
      · cases hf
      · injection hf with hval
        rw [hval]
        simp [List.map_map, Function.comp_def]
  · have hrf : (LLBCSharp.nestedInnerRegionsDagOf cbSig.regions paramTys τ_R).contains r = Bool.false :=
      Bool.eq_false_iff.mpr hr
    simp only [hrf, Bool.false_eq_true, ↓reduceIte]
    have hnone : ((LLBCSharp.nestedInnerRegionsDagOf cbSig.regions paramTys τ_R).filterMap
        fun ρ => (val? ρ).map fun v => (ρ, v)).find? (fun x => x.1 == r) = none := by
      rw [List.find?_eq_none]
      intro p hp
      obtain ⟨ρ, hρ, hp'⟩ := List.mem_filterMap.mp hp
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hp'
      simp only [beq_iff_eq]
      intro heq; subst heq
      exact hr (List.contains_iff_mem.mpr hρ)
    rw [hnone]

theorem remEdgeSlotTysPanicFor_eq_remEdgeSlotTysFor_of_stub
    {cbSig : LLBC.FunSig} {cbFd : LLBCSharp.FunDecl}
    (hcb_stub : eraseFunDeclBody cbFd = ExternFunNested.stubOfSig cbSig)
    (hnomut : (LLBCSharp.toSymbolicTy cbSig.retTy).hasMutBorrows = Bool.false)
    {r_short r_long : LLBCSharp.RegionVar}
    (hrl : r_long ∈ cbFd.regions)
    (hrs : r_short ∈ LLBCSharp.outlivesChildrenFor cbFd.regions cbFd.nestedInnerRegionsDag
      cbFd.outerRegionsOfInnerDag cbFd.outlives r_long) :
    cbFd.remEdgeSlotTysPanicFor r_short r_long = cbFd.remEdgeSlotTysFor r_short r_long := by
  obtain ⟨hregs, hparams, hret, _, houtl, hrem, hremE⟩ := funDecl_sig_fields_of_erase hcb_stub
  let paramTys := cbSig.params.map (LLBCSharp.toSymbolicTy ∘ Prod.snd)
  let τ_R := LLBCSharp.toSymbolicTy cbSig.retTy
  have hpt_eq : cbFd.params.map Prod.snd = paramTys := by
    rw [hparams]; simp [LLBC.FunSig.toSymbolicStub, paramTys, List.map_map, Function.comp_def]
  have hni_eq : cbFd.nestedInnerRegionsDag =
      LLBCSharp.nestedInnerRegionsDagOf cbSig.regions paramTys τ_R := by
    dsimp only [LLBCSharp.FunDecl.nestedInnerRegionsDag]
    rw [hregs, hpt_eq, hret]; rfl
  have hout_eq : cbFd.outerRegionsOfInnerDag =
      LLBCSharp.outerRegionsOfInnerDagTys paramTys τ_R := by
    funext ρ
    dsimp only [LLBCSharp.FunDecl.outerRegionsOfInnerDag, LLBCSharp.outerRegionsOfInnerDagTys,
      LLBCSharp.outerRegionsOfInnerDag]
    rw [hparams, hret]
    congr 1; congr 1
    simp [LLBC.FunSig.toSymbolicStub, paramTys, List.flatMap_map, Function.comp_def]
  rw [hregs, hni_eq, hout_eq, houtl] at hrs
  rw [hregs] at hrl
  dsimp only [ExternFunNested.stubOfSig, LLBC.FunSig.toSymbolicStub] at hrs hrl
  cases houtl_empty : cbSig.outlives.isEmpty with
  | true =>
    have ho_nil : cbSig.outlives = [] := List.isEmpty_iff.mp houtl_empty
    rw [ho_nil] at hrs
    simp [LLBCSharp.outlivesChildrenFor] at hrs
  | false =>
    dsimp only [LLBCSharp.FunDecl.remEdgeSlotTysPanicFor,
      LLBCSharp.inferRemEdgeSlotDataTysPanicSig]
    rw [hregs, hpt_eq, hret, houtl]
    change (if cbSig.outlives.isEmpty then [] else _) = _
    simp only [houtl_empty, Bool.false_eq_true, ↓reduceIte]
    let regs := cbSig.regions.eraseDups
    let fuel := regs.length
    let nestedInner := LLBCSharp.nestedInnerRegionsDagOf cbSig.regions paramTys τ_R
    let outerOf := LLBCSharp.outerRegionsOfInnerDagTys paramTys τ_R
    let outlChildren := LLBCSharp.outlivesChildrenFor cbSig.regions nestedInner outerOf cbSig.outlives
    let hasLocalMutSinkPanic (r : LLBCSharp.RegionVar) : Bool :=
      !(paramTys.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag r)).isEmpty
    let reachesPanic (r : LLBCSharp.RegionVar) : Bool :=
      regs.any fun r' => hasLocalMutSinkPanic r' && LLBCSharp.outlReachableAux outlChildren r' fuel r
    let edgeAccPanic :=
      LLBCSharp.peelOutlEdges outlChildren reachesPanic paramTys .unit regs fuel fuel regs []
    have hreaches_eq :
        (fun r => regs.any fun r' =>
          (!(τ_R.flatDirectMutDataTysAt r').isEmpty ||
            !(paramTys.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag r')).isEmpty) &&
          LLBCSharp.outlReachableAux outlChildren r' fuel r) = reachesPanic := by
      funext r
      dsimp only [reachesPanic, hasLocalMutSinkPanic]
      congr 1; funext r'
      rw [flatDirectMutDataTysAt_nil_of_hasMutBorrows_false r' hnomut]
      rfl
    have hedgeAcc_eq :
        LLBCSharp.peelOutlEdges outlChildren reachesPanic paramTys τ_R regs fuel fuel regs [] =
          edgeAccPanic :=
      peelOutlEdges_eq_of_hasMutBorrows_false outlChildren reachesPanic paramTys regs fuel
        hnomut rfl fuel regs []
    let remSlotsOf := LLBCSharp.inferRemSlotTysSig cbSig.regions paramTys τ_R
    let allEdges : List (LLBCSharp.RegionVar × LLBCSharp.RegionVar) :=
      regs.flatMap fun rl => (outlChildren rl).map fun rs => (rs, rl)
    have hnd_regs : regs.Nodup := LLBCSharp.Generic.nodup_eraseDups cbSig.regions
    have hnd_edges : allEdges.Nodup := by
      refine nodup_flatMap_of_disjoint hnd_regs
        (fun rl _ => nodup_map_inj (fun _ _ h => (Prod.mk.inj h).1)
          (LLBCSharp.outlivesChildrenFor_nodup _ _ _ _ rl))
        (fun r₁ _ r₂ _ hne e h₁ h₂ => ?_)
      obtain ⟨_, _, he₁⟩ := List.mem_map.mp h₁
      obtain ⟨_, _, he₂⟩ := List.mem_map.mp h₂
      exact hne ((congrArg Prod.snd he₁).trans (congrArg Prod.snd he₂).symm)
    have hmem_edge : (r_short, r_long) ∈ allEdges :=
      List.mem_flatMap.mpr ⟨r_long, List.mem_eraseDups.mpr hrl,
        List.mem_map.mpr ⟨r_short, hrs, rfl⟩⟩
    let edgeVal? : LLBCSharp.RegionVar × LLBCSharp.RegionVar → Option (List LLBCSharp.Ty) :=
      fun (rs, rl) =>
        let slots := LLBCSharp.lookupEdgeSlots edgeAccPanic rs rl
        if !slots.isEmpty || remSlotsOf.any (fun p => p.1 == rs) then
          some ((slots.map LLBCSharp.dataTyToDummyLLBCTy).map LLBCSharp.toSymbolicTy)
        else
          none
    have hremE_tbl :
        cbFd.remEdgeSlotTys =
          allEdges.filterMap (fun e => (edgeVal? e).map fun v => (e, v)) := by
      rw [hremE]
      dsimp only [ExternFunNested.stubOfSig, LLBCSharp.inferRemEdgeSlotTysFunSig,
        LLBCSharp.inferRemEdgeSlotTysSig]
      simp only [houtl_empty, Bool.false_eq_true, ↓reduceIte]
      change (regs.flatMap fun rl =>
          (outlChildren rl).filterMap fun rs =>
            let slots := LLBCSharp.lookupEdgeSlots
              (LLBCSharp.peelOutlEdges outlChildren _ paramTys τ_R regs fuel fuel regs []) rs rl
            if !slots.isEmpty || remSlotsOf.any (fun p => p.1 == rs) then
              some ((rs, rl), slots.map LLBCSharp.dataTyToDummyLLBCTy)
            else none).map (fun x => (x.1, x.2.map LLBCSharp.toSymbolicTy)) = _
      rw [hreaches_eq, hedgeAcc_eq]
      dsimp only [allEdges]
      rw [List.filterMap_flatMap, List.map_flatMap]
      congr 1; funext rl
      rw [List.map_filterMap, List.filterMap_map]
      congr 1; funext rs
      dsimp only [Function.comp_def, edgeVal?]
      split <;> rfl
    dsimp only [LLBCSharp.FunDecl.remEdgeSlotTysFor]
    rw [hremE_tbl]
    have hf := find?_filterMap_unique_key hnd_edges id (fun _ _ _ _ h => h) edgeVal? hmem_edge
    dsimp only [edgeVal?, id_eq] at hf
    let slots := LLBCSharp.lookupEdgeSlots edgeAccPanic r_short r_long
    change slots = _
    cases hfind : (allEdges.filterMap fun e => (edgeVal? e).map fun v => (e, v)).find?
        (fun x => x.1 == (r_short, r_long)) with
    | some p =>
      rcases p with ⟨pe, ptys⟩
      rw [hfind] at hf
      dsimp only [Option.map] at hf ⊢
      split at hf
      · injection hf with hp2
        rw [hp2]
        simp [List.map_map, Function.comp_def, slots]
      · cases hf
    | none =>
      rw [hfind] at hf
      dsimp only [Option.map] at hf ⊢
      split at hf
      · cases hf
      · rename_i hcond_not
        have hcond_f : (!slots.isEmpty || remSlotsOf.any (fun p => p.1 == r_short)) = Bool.false :=
          Bool.eq_false_iff.mpr hcond_not
        rw [Bool.or_eq_false_iff] at hcond_f
        have hslots_nil : slots = [] := by
          cases hse : slots.isEmpty with
          | true => exact List.isEmpty_iff.mp hse
          | false => simp [hse] at hcond_f
        have hrem_short_nil : cbFd.remSlotTysFor r_short = [] := by
          dsimp only [LLBCSharp.FunDecl.remSlotTysFor, LLBCSharp.lookupErasedSlotTys]
          rw [hrem]
          dsimp only [ExternFunNested.stubOfSig, LLBCSharp.inferRemSlotTysFunSig]
          have hno_rs : (remSlotsOf.map (fun x => (x.1, x.2.map LLBCSharp.toSymbolicTy))).find?
              (fun x => x.1 == r_short) = none := by
            rw [List.find?_eq_none]
            intro q hq
            obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
            dsimp only
            intro heq
            have hany : (remSlotsOf.any fun p => p.1 == r_short) = Bool.true :=
              List.any_eq_true.mpr ⟨q₀, hq₀, heq⟩
            exact Bool.noConfusion (hany.symm.trans hcond_f.2)
          erw [hno_rs]
        rw [hslots_nil, hrem_short_nil]
        split <;> rfl

end NonMutRetInvariance

/-! ### Regime A Well-Formedness (`WellFormed` & `WellFormedDag`) -/

theorem catchUnwindExternFlat_wf {Eff : LeanDev.ITree.Effect}
    {cbSig : LLBC.FunSig} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hnodup : cbSig.regions.Nodup := by decide) :
    (catchUnwindExternFlat cbSig cb_sem name).WellFormed := by
  refine ⟨?_, hnodup⟩
  dsimp only [catchUnwindExternFlat]
  rw [callbackEnvTy_of_params hparams]
  exact catchUnwindPLDecl_matchesLLBCSig name hparams

private theorem stubOfSig_regionsStaticWF_eq (sig : LLBC.FunSig) :
    (ExternFunNested.stubOfSig sig).regionsStaticWF = sig.toSymbolicStub.regionsStaticWF := rfl

theorem catchUnwindSig_funDeclNestedSigWF_of_cb {cbSig : LLBC.FunSig} (name : String)
    (hcb_wf : funDeclNestedSigWF (ExternFunNested.stubOfSig cbSig) = Bool.true)
    (hret_ok : CatchUnwindRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true) :
    funDeclNestedSigWF (ExternFunNested.stubOfSig (catchUnwindSig cbSig name)) = Bool.true := by
  simp only [CatchUnwindRetOk, Bool.and_eq_true, Bool.not_eq_true'] at hret_ok
  obtain ⟨⟨⟨⟨hnomut, hnc_raw⟩, _⟩, _⟩, _⟩ := hret_ok
  have hnc : (!(LLBCSharp.toSymbolicTy cbSig.retTy).containsRegion staticRegion) = Bool.true := by
    simp [hnc_raw]
  have hsum_nomut := sum_unit_hasMutBorrows_false hnomut
  let paramTys := (ExternFunNested.stubOfSig cbSig).params.map Prod.snd
  have hpt_cu : (ExternFunNested.stubOfSig (catchUnwindSig cbSig name)).params.map Prod.snd =
      paramTys := rfl
  have hstat_cb : cbSig.toSymbolicStub.regionsStaticWF = Bool.true := by
    dsimp only [funDeclNestedSigWF] at hcb_wf
    simp only [Bool.and_eq_true] at hcb_wf
    exact hcb_wf.1.1.1.1
  have hstat_cu : (ExternFunNested.stubOfSig (catchUnwindSig cbSig name)).regionsStaticWF =
      Bool.true := by
    rw [stubOfSig_regionsStaticWF_eq]
    exact catchUnwindSig_regionsStaticWF_of_cb hstat_cb hnc
  have hws_eq :
      LLBCSharp.wellShapedNested2Sig cbSig.regions paramTys
        (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit) =
      LLBCSharp.wellShapedNested2Sig cbSig.regions paramTys
        (LLBCSharp.toSymbolicTy cbSig.retTy) :=
    wellShapedNested2Sig_eq_of_hasMutBorrows_false cbSig.regions paramTys hsum_nomut hnomut
  have hni_eq :
      LLBCSharp.nestedInnerRegionsOf cbSig.regions paramTys
        (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit) =
      LLBCSharp.nestedInnerRegionsOf cbSig.regions paramTys
        (LLBCSharp.toSymbolicTy cbSig.retTy) :=
    nestedInnerRegionsOf_eq_of_hasMutBorrows_false cbSig.regions paramTys hsum_nomut hnomut
  have hself_eq :
      LLBCSharp.hasSelfNestedMut (ExternFunNested.stubOfSig (catchUnwindSig cbSig name)).params
        (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit) =
      LLBCSharp.hasSelfNestedMut (ExternFunNested.stubOfSig cbSig).params
        (LLBCSharp.toSymbolicTy cbSig.retTy) := by
    dsimp only [LLBCSharp.hasSelfNestedMut]
    rw [hasSelfNestedMut_false_of_hasMutBorrows_false hsum_nomut,
      hasSelfNestedMut_false_of_hasMutBorrows_false hnomut]
    rfl
  have hrem_eq := catchUnwindSig_inferRemSlotTys_eq (cbSig := cbSig) name hnomut
  have hremE_eq := catchUnwindSig_inferRemEdgeSlotTys_eq (cbSig := cbSig) name hnomut
  dsimp only [funDeclNestedSigWF] at hcb_wf ⊢
  rw [hstat_cu, hpt_cu]
  change (Bool.true &&
      LLBCSharp.wellShapedNested2Sig cbSig.regions paramTys
        (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit) &&
      !LLBCSharp.hasSelfNestedMut (ExternFunNested.stubOfSig (catchUnwindSig cbSig name)).params
        (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit) &&
      ((LLBCSharp.nestedInnerRegionsOf cbSig.regions paramTys
          (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit)).isEmpty ||
        paramTys.all LLBCSharp.Ty.noRefInRef) &&
      (!(LLBCSharp.nestedInnerRegionsOf cbSig.regions paramTys
          (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit)).isEmpty ||
        (((LLBCSharp.inferRemSlotTysFunSig (catchUnwindSig cbSig name)).map _).isEmpty &&
         ((LLBCSharp.inferRemEdgeSlotTysFunSig (catchUnwindSig cbSig name)).map _).isEmpty))) =
    Bool.true
  rw [hws_eq, hself_eq, hni_eq, hrem_eq, hremE_eq]
  simp only [Bool.and_eq_true] at hcb_wf ⊢
  exact ⟨⟨⟨⟨trivial, hcb_wf.1.1.1.2⟩, hcb_wf.1.1.2⟩, hcb_wf.1.2⟩, hcb_wf.2⟩

theorem catchUnwindSig_funDeclDagSigWF_of_cb {cbSig : LLBC.FunSig} (name : String)
    (hcb_wf : funDeclDagSigWF (ExternFunNested.stubOfSig cbSig) = Bool.true)
    (hret_ok : CatchUnwindRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true) :
    funDeclDagSigWF (ExternFunNested.stubOfSig (catchUnwindSig cbSig name)) = Bool.true := by
  simp only [CatchUnwindRetOk, Bool.and_eq_true, Bool.not_eq_true'] at hret_ok
  obtain ⟨⟨⟨⟨hnomut, hnc_raw⟩, _⟩, _⟩, _⟩ := hret_ok
  have hnc : (!(LLBCSharp.toSymbolicTy cbSig.retTy).containsRegion staticRegion) = Bool.true := by
    simp [hnc_raw]
  have hsum_nomut := sum_unit_hasMutBorrows_false hnomut
  let paramTys := (ExternFunNested.stubOfSig cbSig).params.map Prod.snd
  have hstat_cb : cbSig.toSymbolicStub.regionsStaticWF = Bool.true := by
    dsimp only [funDeclDagSigWF] at hcb_wf
    simp only [Bool.and_eq_true] at hcb_wf
    exact hcb_wf.1.1.1.1
  have hstat_cu : (ExternFunNested.stubOfSig (catchUnwindSig cbSig name)).regionsStaticWF =
      Bool.true := by
    rw [stubOfSig_regionsStaticWF_eq]
    exact catchUnwindSig_regionsStaticWF_of_cb hstat_cb hnc
  have hni_eq :
      LLBCSharp.nestedInnerRegionsOf cbSig.regions paramTys
        (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit) =
      LLBCSharp.nestedInnerRegionsOf cbSig.regions paramTys
        (LLBCSharp.toSymbolicTy cbSig.retTy) :=
    nestedInnerRegionsOf_eq_of_hasMutBorrows_false cbSig.regions paramTys hsum_nomut hnomut
  have hni_dag_eq :
      (ExternFunNested.stubOfSig (catchUnwindSig cbSig name)).nestedInnerRegionsDag =
      (ExternFunNested.stubOfSig cbSig).nestedInnerRegionsDag :=
    nestedInnerRegionsDagOf_eq_of_hasMutBorrows_false cbSig.regions paramTys hsum_nomut hnomut
  have hself_eq :
      LLBCSharp.hasSelfNestedMut (ExternFunNested.stubOfSig (catchUnwindSig cbSig name)).params
        (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit) =
      LLBCSharp.hasSelfNestedMut (ExternFunNested.stubOfSig cbSig).params
        (LLBCSharp.toSymbolicTy cbSig.retTy) := by
    dsimp only [LLBCSharp.hasSelfNestedMut]
    rw [hasSelfNestedMut_false_of_hasMutBorrows_false hsum_nomut,
      hasSelfNestedMut_false_of_hasMutBorrows_false hnomut]
    rfl
  have hrem_eq := catchUnwindSig_inferRemSlotTys_eq (cbSig := cbSig) name hnomut
  have hremE_eq := catchUnwindSig_inferRemEdgeSlotTys_eq (cbSig := cbSig) name hnomut
  dsimp only [funDeclDagSigWF] at hcb_wf ⊢
  rw [hstat_cu, hni_dag_eq]
  change (Bool.true &&
      !LLBCSharp.hasSelfNestedMut (ExternFunNested.stubOfSig (catchUnwindSig cbSig name)).params
        (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit) &&
      ((LLBCSharp.nestedInnerRegionsOf cbSig.regions paramTys
          (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit)).isEmpty ||
        paramTys.all LLBCSharp.Ty.noRefInRef) &&
      ((ExternFunNested.stubOfSig cbSig).nestedInnerRegionsDag.isEmpty ||
        paramTys.all LLBCSharp.Ty.noRefInRef) &&
      (!((LLBCSharp.nestedInnerRegionsOf cbSig.regions paramTys
            (.sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit)).isEmpty &&
          cbSig.outlives.isEmpty) ||
        (((LLBCSharp.inferRemSlotTysFunSig (catchUnwindSig cbSig name)).map _).isEmpty &&
         ((LLBCSharp.inferRemEdgeSlotTysFunSig (catchUnwindSig cbSig name)).map _).isEmpty))) =
    Bool.true
  rw [hself_eq, hni_eq, hrem_eq, hremE_eq]
  simp only [Bool.and_eq_true] at hcb_wf ⊢
  exact ⟨⟨⟨⟨trivial, hcb_wf.1.1.1.2⟩, hcb_wf.1.1.2⟩, hcb_wf.1.2⟩, hcb_wf.2⟩

/-- Stage 1b `ExternFunNested.WellFormed` for Regime A `catchUnwindExtern`. -/
theorem catchUnwindExtern_wf {Eff : LeanDev.ITree.Effect}
    {cbSig : LLBC.FunSig} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hnodup : cbSig.regions.Nodup := by decide)
    (hcb_wf : funDeclNestedSigWF (ExternFunNested.stubOfSig cbSig) = Bool.true := by decide)
    (hret_ok : CatchUnwindRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    (catchUnwindExtern cbSig cb_sem name).WellFormed := by
  refine ⟨?_, hnodup, catchUnwindSig_funDeclNestedSigWF_of_cb name hcb_wf hret_ok⟩
  dsimp only [catchUnwindExtern]
  rw [callbackEnvTy_of_params hparams]
  exact catchUnwindPLDecl_matchesLLBCSig name hparams

/-- Stage 2b DAG `ExternFunNested.WellFormedDag` for Regime A `catchUnwindExtern`
    (does not require `wellShapedNested2Sig`, supporting arbitrary general-DAG / `outlives`
    callback signatures `cbSig`). -/
theorem catchUnwindExtern_wfDag {Eff : LeanDev.ITree.Effect}
    {cbSig : LLBC.FunSig} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hnodup : cbSig.regions.Nodup := by decide)
    (hcb_wf : funDeclDagSigWF (ExternFunNested.stubOfSig cbSig) = Bool.true := by decide)
    (hret_ok : CatchUnwindRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    (catchUnwindExtern cbSig cb_sem name).WellFormedDag := by
  refine ⟨?_, hnodup, catchUnwindSig_funDeclDagSigWF_of_cb name hcb_wf hret_ok⟩
  dsimp only [catchUnwindExtern]
  rw [callbackEnvTy_of_params hparams]
  exact catchUnwindPLDecl_matchesLLBCSig name hparams

/-! ### Regime A Call-Boundary Extractor Nil Lemmas & Postcondition Transfers -/

section RegimeAPostTransfers

private theorem llbcLoansAt_nil_of_hasMutBorrows_false (r : LLBCSharp.RegionVar)
    {τ : LLBCSharp.Ty} (v : LLBC.Val) (h : τ.hasMutBorrows = Bool.false) :
    llbcLoansAt r τ v = [] :=
  llbcLoansAt_eq_nil_of_giveBack_none r v (giveBackDataTy?_eq_none_of_hasMutBorrows_false [r] h)

private theorem llbcMutProjSlotsAt_nil_of_hasMutBorrows_false (r : LLBCSharp.RegionVar)
    {τ : LLBCSharp.Ty} (v : LLBC.Val) (h : τ.hasMutBorrows = Bool.false) :
    llbcMutProjSlotsAt r τ v = [] :=
  llbcMutProjSlotsAt_eq_nil_of_giveBack_none r v
    (giveBackDataTy?_eq_none_of_hasMutBorrows_false [r] h)

private theorem llbcNestedParamMutSlotsAt_nil_of_hasMutBorrows_false (r : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty} (v : LLBC.Val),
      τ.hasMutBorrows = Bool.false → llbcNestedParamMutSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v h
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v with
    | pair v₀ v₁ => simp [llbcNestedParamMutSlotsAt, ih₀ v₀ h.1, ih₁ v₁ h.2]
    | _ => rfl
  | refMut _ _ _ => intro _ h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro v _; cases v <;> rfl

private theorem llbcNestedAdtShrSlotsAt_nil_of_hasMutBorrows_false (r : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty} (v : LLBC.Val),
      τ.hasMutBorrows = Bool.false → llbcNestedAdtShrSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v h
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v with
    | pair v₀ v₁ => simp [llbcNestedAdtShrSlotsAt, ih₀ v₀ h.1, ih₁ v₁ h.2]
    | _ => rfl
  | refMut _ _ _ => intro _ h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro v _; cases v <;> rfl

private theorem llbcNestedPendingLoansAt_nil_of_hasMutBorrows_false (r : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty} (v : LLBC.Val),
      τ.hasMutBorrows = Bool.false → llbcNestedPendingLoansAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v h
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v with
    | pair v₀ v₁ => simp [llbcNestedPendingLoansAt, ih₀ v₀ h.1, ih₁ v₁ h.2]
    | _ => rfl
  | refMut _ _ _ => intro _ h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro v _; cases v <;> rfl

private theorem llbcDagParamMutSlotsAt_nil_of_hasMutBorrows_false (r : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty} (v : LLBC.Val),
      τ.hasMutBorrows = Bool.false → llbcDagParamMutSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v h
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v with
    | pair v₀ v₁ => simp [llbcDagParamMutSlotsAt, ih₀ v₀ h.1, ih₁ v₁ h.2]
    | _ => rfl
  | refMut _ _ _ => intro _ h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro v _; cases v <;> rfl

private theorem llbcDagAdtShrSlotsAt_nil_of_hasMutBorrows_false (r : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty} (v : LLBC.Val),
      τ.hasMutBorrows = Bool.false → llbcDagAdtShrSlotsAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v h
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v with
    | pair v₀ v₁ => simp [llbcDagAdtShrSlotsAt, ih₀ v₀ h.1, ih₁ v₁ h.2]
    | _ => rfl
  | refMut _ _ _ => intro _ h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro v _; cases v <;> rfl

private theorem llbcDagPendingLoansAt_nil_of_hasMutBorrows_false (r : LLBCSharp.RegionVar) :
    ∀ {τ : LLBCSharp.Ty} (v : LLBC.Val),
      τ.hasMutBorrows = Bool.false → llbcDagPendingLoansAt r τ v = [] := by
  intro τ
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro v h
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    cases v with
    | pair v₀ v₁ => simp [llbcDagPendingLoansAt, ih₀ v₀ h.1, ih₁ v₁ h.2]
    | _ => rfl
  | refMut _ _ _ => intro _ h; simp [LLBCSharp.Ty.hasMutBorrows] at h
  | _ => intro v _; cases v <;> rfl

private theorem outerChildDataTysAt_nil_of_hasMutBorrows_false (fd : LLBCSharp.FunDecl)
    (r : LLBCSharp.RegionVar) (h : fd.retTy.hasMutBorrows = Bool.false) :
    fd.outerChildDataTysAt r = [] := by
  dsimp only [LLBCSharp.FunDecl.outerChildDataTysAt]
  exact List.flatMap_eq_nil_iff.mpr fun ρ_in _ =>
    nestedMutInnerDataTysForOuter_nil_of_hasMutBorrows_false r ρ_in h

private theorem dagOuterEdgeDataTysAt_nil_of_hasMutBorrows_false (fd : LLBCSharp.FunDecl)
    (r₁ r₂ : LLBCSharp.RegionVar) (h : fd.retTy.hasMutBorrows = Bool.false) :
    fd.dagOuterEdgeDataTysAt r₁ r₂ = [] :=
  nestedMutInnerDataTysForOuterDag_nil_of_hasMutBorrows_false r₁ r₂ h

private theorem bigSepL_mono_mem {GF : BundledGFunctors} {α : Type _}
    {P Q : α → IProp GF} {xs : List α} (h : ∀ x ∈ xs, P x ⊢ Q x) :
    ([∗list] x ∈ xs, P x) ⊢ [∗list] x ∈ xs, Q x := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    iintro H
    icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hx, Hxs⟩
    iapply BI.BigSepL.bigSepL_cons.mpr
    isplitl [Hx]
    · iapply (h x List.mem_cons_self) $$ Hx
    · iapply (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) $$ Hxs

private theorem pairRegionsWithDagBacks_mem_regions {Eff : LeanDev.ITree.Effect}
    (nestedInnerDag : List LLBCSharp.RegionVar) :
    ∀ (rs : List LLBCSharp.RegionVar) (bs : List (LLBCSharp.BackClosure Eff))
      {entry : LLBCSharp.RegionVar × Bool × List (LLBCSharp.BackClosure Eff)},
      entry ∈ pairRegionsWithDagBacks rs nestedInnerDag bs → entry.1 ∈ rs
  | [], _, _, h => by cases h
  | r :: rs, bs, entry, h => by
    dsimp only [pairRegionsWithDagBacks] at h
    split at h
    · rcases bs with _ | ⟨_, _ | ⟨_, rest⟩⟩
      · cases h
      · cases h
      · rcases List.mem_cons.mp h with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (pairRegionsWithDagBacks_mem_regions nestedInnerDag rs rest htl)
    · rcases bs with _ | ⟨_, rest⟩
      · cases h
      · rcases List.mem_cons.mp h with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (pairRegionsWithDagBacks_mem_regions nestedInnerDag rs rest htl)

private theorem regimeA_stage1a_ok_transfer {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {cbFd cuFd : LLBCSharp.FunDecl} {τ_R_llbc : LLBC.Ty}
    {arg_llbcs : List LLBC.Val}
    {shrArgs : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {Ψ_cu : LLBCSharp.FnOutcome Eff → IProp GF}
    (vs_ret : PL.PLVal)
    (hregs : cuFd.regions = cbFd.regions)
    (hparams_eq : cuFd.params = cbFd.params)
    (hret_cb : cbFd.retTy = LLBCSharp.toSymbolicTy τ_R_llbc)
    (hret_cu : cuFd.retTy = .sum (LLBCSharp.toSymbolicTy τ_R_llbc) .unit)
    (hemit : cuFd.emitBack = cbFd.emitBack)
    (hnomut_r : (LLBCSharp.toSymbolicTy τ_R_llbc).hasMutBorrows = Bool.false) :
    let Ψ_cb : LLBCSharp.FnOutcome Eff → IProp GF := fun
      | .inl (dv_ret, okBacks) => iprop(|={E}=> Ψ_cu (.inl (.inl dv_ret, okBacks)))
      | .inr panicBacks        => iprop(|={E}=> Ψ_cu (.inl (.inr (.lit .unit), panicBacks)))
    let hasMut_cb := cbFd.hasNonStaticMutSignature
    let hasMut_cu := cuFd.hasNonStaticMutSignature
    (∃ (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
        (backHVs : List (LLBCSharp.BackClosure Eff))
        (shrRets : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
      ⌜vs_ret.length = cbFd.retTy.sizeof ∧ v_ret_llbc.isLLBC = Bool.true ∧
        v_ret_llbc.hasOuterLoan = Bool.false ∧
        v_ret_llbc.sizeof = cbFd.retTy.sizeof ∧ TyMatchesLLBC cbFd.retTy v_ret_llbc hv_ret ∧
        backHVs.length = (if hasMut_cb then cbFd.regions.length else 0) ∧
        ShrTokMatch shrRets (llbcShrLeaves cbFd.retTy v_ret_llbc hv_ret)⌝ ∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret ∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
      (|={E}=> Ψ_cb (.inl (hv_ret, if hasMut_cb then backHVs else []))) ∗
      ([∗list] p ∈ cbFd.regions.zip (if hasMut_cb then backHVs else cbFd.regions.map fun _ => unitBackITreeNested),
        if cbFd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1 (llbcLoansAt p.1 cbFd.retTy v_ret_llbc)
            (llbcMutProjSlotsAt p.1 cbFd.retTy v_ret_llbc) (adtShrSlotsAt p.1 cbFd.retTy v_ret_llbc)
            (llbcBorrowsOutListAt p.1 cbFd.params arg_llbcs)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack)
        else
          ConcreteAbsInterpG γt E (llbcLoansAt p.1 cbFd.retTy v_ret_llbc)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack))) ⊢
    ⌜vs_ret.length = τ_R_llbc.sizeof⌝ ∗
    (∃ (v_cu_llbc : LLBC.Val) (hv_cu : DataVal)
        (cuBacks : List (LLBCSharp.BackClosure Eff))
        (shrRets : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
      ⌜(.false :: vs_ret).length = cuFd.retTy.sizeof ∧ v_cu_llbc.isLLBC = Bool.true ∧
        v_cu_llbc.hasOuterLoan = Bool.false ∧
        v_cu_llbc.sizeof = cuFd.retTy.sizeof ∧ TyMatchesLLBC cuFd.retTy v_cu_llbc hv_cu ∧
        cuBacks.length = (if hasMut_cu then cuFd.regions.length else 0) ∧
        ShrTokMatch shrRets (llbcShrLeaves cuFd.retTy v_cu_llbc hv_cu)⌝ ∗
      LLBC.Iris.ownVal γt v_cu_llbc (.false :: vs_ret) ∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
      (|={E}=> Ψ_cu (.inl (hv_cu, if hasMut_cu then cuBacks else []))) ∗
      ([∗list] p ∈ cuFd.regions.zip (if hasMut_cu then cuBacks else cuFd.regions.map fun _ => unitBackITreeNested),
        if cuFd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1 (llbcLoansAt p.1 cuFd.retTy v_cu_llbc)
            (llbcMutProjSlotsAt p.1 cuFd.retTy v_cu_llbc) (adtShrSlotsAt p.1 cuFd.retTy v_cu_llbc)
            (llbcBorrowsOutListAt p.1 cuFd.params arg_llbcs)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cuFd.emitBack)
        else
          ConcreteAbsInterpG γt E (llbcLoansAt p.1 cuFd.retTy v_cu_llbc)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cuFd.emitBack))) := by
  intro Ψ_cb hasMut_cb hasMut_cu
  have hmut_eq : hasMut_cu = hasMut_cb := by
    dsimp only [hasMut_cu, hasMut_cb, LLBCSharp.FunDecl.hasNonStaticMutSignature]
    rw [hemit, hparams_eq, hret_cu, hret_cb, sum_unit_hasNonStaticMutBorrows_eq]
  have hsum_nomut := sum_unit_hasMutBorrows_false hnomut_r
  iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets,
    ⟨%hlen_vs, %his_v, %houter_v, %hsz_v, %htm_v, %hlen_backs, %hshr_v⟩,
    Hown_v, Hshr_bag, HΨ_cb, Habs_cb⟩
  have hvs_sz : vs_ret.length = τ_R_llbc.sizeof := by
    rw [hlen_vs, hret_cb, sizeof_toSymbolicTy]
  have hcu_sz : cuFd.retTy.sizeof = 1 + τ_R_llbc.sizeof := by
    rw [hret_cu]
    change (LLBCSharp.toSymbolicTy (LLBC.Ty.sum τ_R_llbc .unit)).sizeof = _
    rw [sizeof_toSymbolicTy, sum_unit_sizeof_eq]
  isplitl []
  · ipureintro; exact hvs_sz
  iexists (.left v_ret_llbc .unit), (.inl hv_ret), backHVs, shrRets
  isplitl []
  · ipureintro
    have h1 : (PL.Cell.false :: vs_ret).length = cuFd.retTy.sizeof := by
      rw [List.length_cons, hvs_sz, hcu_sz]; omega
    have h4 : (LLBC.Val.left v_ret_llbc .unit).sizeof = cuFd.retTy.sizeof := by
      dsimp only [LLBC.Val.sizeof, LLBC.Ty.sizeof]
      rw [hsz_v, hret_cb, sizeof_toSymbolicTy, hcu_sz]
      have := τ_R_llbc.sizeof_pos; omega
    have h5 : TyMatchesLLBC cuFd.retTy (.left v_ret_llbc .unit) (.inl hv_ret) := by
      rw [hret_cu]; rw [hret_cb] at htm_v; exact .left htm_v rfl
    have h6 : backHVs.length = (if hasMut_cu then cuFd.regions.length else 0) := by
      rw [hmut_eq, hregs]; exact hlen_backs
    have h7 : ShrTokMatch shrRets (llbcShrLeaves cuFd.retTy (.left v_ret_llbc .unit) (.inl hv_ret)) := by
      rw [hret_cu]; rw [hret_cb] at hshr_v; exact hshr_v
    exact ⟨h1, his_v, houter_v, h4, h5, h6, h7⟩
  isplitl [Hown_v]
  · iapply ownVal_left_unit_of_ownVal $$ Hown_v
  iframe Hshr_bag
  isplitl [HΨ_cb]
  · rw [hmut_eq]
    irevert HΨ_cb; dsimp only [Ψ_cb]; iintro HΨ_cb
    imod HΨ_cb with HΨ; iexact HΨ
  · rw [hregs, hmut_eq]
    iapply (bigSepL_mono_mem fun p _ => ?_) $$ Habs_cb
    iintro H
    iapply (stage1a_absInterp_iff_projG γt E cuFd arg_llbcs (.left v_ret_llbc .unit) shrRets shrArgs p.1 p.2).2
    ihave H' := (stage1a_absInterp_iff_projG γt E cbFd arg_llbcs v_ret_llbc shrRets shrArgs p.1 p.2).1 $$ H
    irevert H'
    rw [hparams_eq, hemit, hret_cb, hret_cu,
      llbcLoansAt_nil_of_hasMutBorrows_false p.1 _ hnomut_r,
      llbcMutProjSlotsAt_nil_of_hasMutBorrows_false p.1 _ hnomut_r,
      llbcLoansAt_nil_of_hasMutBorrows_false p.1 _ hsum_nomut,
      llbcMutProjSlotsAt_nil_of_hasMutBorrows_false p.1 _ hsum_nomut]
    dsimp only [adtShrSlotsAt]
    iintro H'; iexact H'

private theorem regimeA_stage1a_panic_transfer {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {E : CoPset}
    {cbFd cuFd : LLBCSharp.FunDecl} {τ_R_llbc : LLBC.Ty}
    {arg_llbcs : List LLBC.Val}
    {shrArgs : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {Ψ_cu : LLBCSharp.FnOutcome Eff → IProp GF}
    (hregs : cuFd.regions = cbFd.regions)
    (hparams_eq : cuFd.params = cbFd.params)
    (hret_cb : cbFd.retTy = LLBCSharp.toSymbolicTy τ_R_llbc)
    (hret_cu : cuFd.retTy = .sum (LLBCSharp.toSymbolicTy τ_R_llbc) .unit)
    (hemit : cuFd.emitBack = cbFd.emitBack)
    (hnomut_r : (LLBCSharp.toSymbolicTy τ_R_llbc).hasMutBorrows = Bool.false) :
    let Ψ_cb : LLBCSharp.FnOutcome Eff → IProp GF := fun
      | .inl (dv_ret, okBacks) => iprop(|={E}=> Ψ_cu (.inl (.inl dv_ret, okBacks)))
      | .inr panicBacks        => iprop(|={E}=> Ψ_cu (.inl (.inr (.lit .unit), panicBacks)))
    let hasMut_cb := cbFd.hasNonStaticMutSignature
    let hasMut_cu := cuFd.hasNonStaticMutSignature
    (∃ (panicBacks : List (LLBCSharp.BackClosure Eff)),
      ⌜panicBacks.length = (if hasMut_cb then cbFd.regions.length else 0)⌝ ∗
      (|={E}=> Ψ_cb (.inr (if hasMut_cb then panicBacks else []))) ∗
      ([∗list] p ∈ cbFd.regions.zip (if hasMut_cb then panicBacks else cbFd.regions.map fun _ => unitBackITreeNested),
        if cbFd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1 [] [] [] (llbcBorrowsOutListAt p.1 cbFd.params arg_llbcs)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cbFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            [] (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack)
        else
          ConcreteAbsInterpG γt E [] ((cbFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            [] (shrTokAt p.1 shrArgs) p.2 (!cbFd.emitBack))) ⊢
    (∃ (v_cu_llbc : LLBC.Val) (hv_cu : DataVal)
        (cuBacks : List (LLBCSharp.BackClosure Eff))
        (shrRets : List (LLBCSharp.RegionVar × LLBC.Loan × PosFrac × LLBC.Val)),
      ⌜(catchUnwindErrPLVal τ_R_llbc).length = cuFd.retTy.sizeof ∧ v_cu_llbc.isLLBC = Bool.true ∧
        v_cu_llbc.hasOuterLoan = Bool.false ∧
        v_cu_llbc.sizeof = cuFd.retTy.sizeof ∧ TyMatchesLLBC cuFd.retTy v_cu_llbc hv_cu ∧
        cuBacks.length = (if hasMut_cu then cuFd.regions.length else 0) ∧
        ShrTokMatch shrRets (llbcShrLeaves cuFd.retTy v_cu_llbc hv_cu)⌝ ∗
      LLBC.Iris.ownVal γt v_cu_llbc (catchUnwindErrPLVal τ_R_llbc) ∗
      rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
      (|={E}=> Ψ_cu (.inl (hv_cu, if hasMut_cu then cuBacks else []))) ∗
      ([∗list] p ∈ cuFd.regions.zip (if hasMut_cu then cuBacks else cuFd.regions.map fun _ => unitBackITreeNested),
        if cuFd.hasProjSig then
          ConcreteAbsInterpProjG γt E p.1 (llbcLoansAt p.1 cuFd.retTy v_cu_llbc)
            (llbcMutProjSlotsAt p.1 cuFd.retTy v_cu_llbc) (adtShrSlotsAt p.1 cuFd.retTy v_cu_llbc)
            (llbcBorrowsOutListAt p.1 cuFd.params arg_llbcs)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cuFd.emitBack)
        else
          ConcreteAbsInterpG γt E (llbcLoansAt p.1 cuFd.retTy v_cu_llbc)
            ((cuFd.params.zip arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
            (shrTokAt p.1 shrRets) (shrTokAt p.1 shrArgs) p.2 (!cuFd.emitBack))) := by
  intro Ψ_cb hasMut_cb hasMut_cu
  have hmut_eq : hasMut_cu = hasMut_cb := by
    dsimp only [hasMut_cu, hasMut_cb, LLBCSharp.FunDecl.hasNonStaticMutSignature]
    rw [hemit, hparams_eq, hret_cu, hret_cb, sum_unit_hasNonStaticMutBorrows_eq]
  have hsum_nomut := sum_unit_hasMutBorrows_false hnomut_r
  iintro ⟨%panicBacks, %hlen_backs, HΨ_cb, Habs_cb⟩
  have hcu_sz : cuFd.retTy.sizeof = (LLBC.Ty.sum τ_R_llbc .unit).sizeof := by
    rw [hret_cu]
    change (LLBCSharp.toSymbolicTy (LLBC.Ty.sum τ_R_llbc .unit)).sizeof = _
    rw [sizeof_toSymbolicTy]
  iexists (.right (.lit .unit) τ_R_llbc), (.inr (.lit .unit)), panicBacks, []
  isplitl []
  · ipureintro
    have h1 : (catchUnwindErrPLVal τ_R_llbc).length = cuFd.retTy.sizeof := by
      rw [catchUnwindErrPLVal_length, hcu_sz]
    have h4 : (LLBC.Val.right (.lit .unit) τ_R_llbc).sizeof = cuFd.retTy.sizeof := by
      rw [hcu_sz]; rfl
    have h5 : TyMatchesLLBC cuFd.retTy (.right (.lit .unit) τ_R_llbc) (.inr (.lit .unit)) := by
      rw [hret_cu]; exact .right (.plain rfl .unit) (sizeof_toSymbolicTy τ_R_llbc).symm
    have h6 : panicBacks.length = (if hasMut_cu then cuFd.regions.length else 0) := by
      rw [hmut_eq, hregs]; exact hlen_backs
    have h7 : ShrTokMatch [] (llbcShrLeaves cuFd.retTy (.right (.lit .unit) τ_R_llbc) (.inr (.lit .unit))) := by
      rw [hret_cu]; dsimp only [llbcShrLeaves]; exact ShrTokMatch.nil
    exact ⟨h1, rfl, rfl, h4, h5, h6, h7⟩
  isplitl []
  · iapply (ownVal_right_unit γt τ_R_llbc)
  isplitl []
  · dsimp only [List.map, rawShrTokBag]; itrivial
  isplitl [HΨ_cb]
  · rw [hmut_eq]
    irevert HΨ_cb; dsimp only [Ψ_cb]; iintro HΨ_cb
    imod HΨ_cb with HΨ; iexact HΨ
  · rw [hregs, hmut_eq]
    iapply (bigSepL_mono_mem fun p _ => ?_) $$ Habs_cb
    iintro H
    iapply (stage1a_absInterp_iff_projG γt E cuFd arg_llbcs (.right (.lit .unit) τ_R_llbc) [] shrArgs p.1 p.2).2
    ihave H' := (stage1a_absInterp_panic_iff_projG γt E cbFd arg_llbcs shrArgs p.1 p.2).1 $$ H
    irevert H'
    rw [hparams_eq, hemit, hret_cu,
      llbcLoansAt_nil_of_hasMutBorrows_false p.1 _ hsum_nomut,
      llbcMutProjSlotsAt_nil_of_hasMutBorrows_false p.1 _ hsum_nomut]
    dsimp only [adtShrSlotsAt, shrTokAt, List.filter, List.map]
    iintro H'; iexact H'

end RegimeAPostTransfers

/-- Stage 1a flat `ExternFnBodySound` for Regime A `catchUnwindExternFlat`. -/
theorem catchUnwindExternFlat_sound {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProg Eff)
    {cbSig : LLBC.FunSig} {cbFd : LLBCSharp.FunDecl} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hcb_fd : lp.toSymbolicProg.findFun? cbSig.name = some cbFd)
    (hcb_stub : eraseFunDeclBody cbFd = cbSig.toSymbolicStub := by rfl)
    (hcb_sem : lp.fnEnv cbSig.name = some cb_sem)
    (hcu_sem : lp.fnEnv name = some (catchUnwindExternFlat cbSig cb_sem name).fSem)
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hret_ok : CatchUnwindRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    ExternFnBodySound st MSpecs lp (catchUnwindExternFlat cbSig cb_sem name) := by
  apply externFnBodySound_of_fSem hcu_sem
  intro _ γt E hsub i _ hfd_eq hlen_llbcs hlen_hvs htm_args hshr_args
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  obtain ⟨hcb_regs, hcb_params, hcb_ret, hcb_emit, _, _, _⟩ := funDecl_sig_fields_of_erase hcb_stub
  simp only [CatchUnwindRetOk, Bool.and_eq_true, Bool.not_eq_true'] at hret_ok
  obtain ⟨⟨⟨⟨hnomut_r, _⟩, _⟩, _⟩, _⟩ := hret_ok
  have hparams_sym : (catchUnwindExternFlat cbSig cb_sem name).sig.toSymbolicStub.params =
      [(envVar, LLBCSharp.toSymbolicTy τ_Env)] := by
    simp [catchUnwindExternFlat, catchUnwindSig, LLBC.FunSig.toSymbolicStub, hparams]
  have hcb_params_eq : cbFd.params = [(envVar, LLBCSharp.toSymbolicTy τ_Env)] := by
    simpa [LLBC.FunSig.toSymbolicStub, hparams] using hcb_params
  have hcu_params_eq : i.fd.params = cbFd.params := by
    rw [hfd_eq, hparams_sym, hcb_params_eq]
  have hcu_regs_eq : i.fd.regions = cbFd.regions := by
    rw [hfd_eq, hcb_regs]; rfl
  have hcu_emit_eq : i.fd.emitBack = cbFd.emitBack := by
    rw [hfd_eq, hcb_emit]; rfl
  have hcb_ret_eq : cbFd.retTy = LLBCSharp.toSymbolicTy cbSig.retTy := hcb_ret
  have hcu_ret_eq : i.fd.retTy = .sum (LLBCSharp.toSymbolicTy cbSig.retTy) .unit := by
    rw [hfd_eq]; rfl
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hfd_eq, hparams_sym] at h; simpa using h
  have hlen_llbcs' : i.arg_llbcs.length = 1 := by
    simpa [catchUnwindExternFlat, hparams] using hlen_llbcs
  have hlen_hvs' : i.arg_hvs.length = 1 := by
    simpa [catchUnwindExternFlat, hparams] using hlen_hvs
  rcases hpls : i.arg_pls with _ | ⟨vs_env, _ | _⟩ <;> rw [hpls] at hlen_pls <;> try cases hlen_pls
  rcases hllbcs : i.arg_llbcs with _ | ⟨v_env, _ | _⟩ <;> rw [hllbcs] at hlen_llbcs' <;> try cases hlen_llbcs'
  rcases hhvs : i.arg_hvs with _ | ⟨hv_env, _ | _⟩ <;> rw [hhvs] at hlen_hvs' <;> try cases hlen_hvs'
  rw [hparams_sym, hllbcs, hhvs] at htm_args hshr_args
  cases htm_args with
  | cons htm_env _ =>
    let idx_cb : LLBCSharp.IrisWP.FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg :=
      { fnName := cbSig.name
        fd := cbFd
        hfd := hcb_fd
        arg_pls := [vs_env]
        arg_llbcs := [v_env]
        arg_hvs := [hv_env]
        shrArgs := i.shrArgs
        hlen_pls := by rw [hcb_params_eq]; rfl
        Φ_fail := i.Φ_fail
        Ψ_itree := fun
          | .inl (dv_ret, okBacks) => iprop(|={E}=> i.Ψ_itree (.inl (.inl dv_ret, okBacks)))
          | .inr panicBacks        => iprop(|={E}=> i.Ψ_itree (.inl (.inr (.lit .unit), panicBacks))) }
    iintro #Hprog #HAll Hargs_own Hshr_bag Hwp
      %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
    dsimp only [catchUnwindExternFlat, catchUnwindPLDecl, List.length] at hlb
    rcases paramBlocks with _ | ⟨b_env, _ | _⟩ <;> try cases hpb
    rcases localBlocks' with _ | ⟨b_tmp, _ | _⟩ <;> try cases hlb
    have henv_ty : callbackEnvTy cbSig = τ_Env := callbackEnvTy_of_params hparams
    dsimp only [catchUnwindExternFlat] at hlu ⊢
    rw [henv_ty] at hlu ⊢
    iintro Hret_sz Hret_sl Hblocks
    irevert Hblocks
    dsimp only [catchUnwindPLDecl, List.zip, List.zipWith, List.map, List.cons_append, List.nil_append]
    iintro Hblocks
    have henv_lu : calleeEnv "env" = some b_env := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "env"
    have htmp_lu : calleeEnv "_tmp" = some b_tmp := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "_tmp"
    have hret_lu : calleeEnv "_ret" = some retBlock := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "_ret"
    icases Hargs_own with ⟨⟨%his_env, Hown_env⟩, -⟩
    icases ownVal_extract_length $$ Hown_env with ⟨%hlen_vs_v, Hown_env⟩
    have hlen_vs_env : vs_env.length = τ_Env.sizeof :=
      hlen_vs_v.trans (htm_env.sizeof_eq.trans (sizeof_toSymbolicTy τ_Env))
    ihave HProg := HAll $$ %γt %E %hsub
    iunfold LLBCSharp.IrisWP.ProgFnSpecs at HProg
    iunfold LLBC.Iris.LAllFnSpecs at HProg
    iunfold LLBC.Iris.LWP at HProg
    ihave Hcb_call :
      (LLBC.Iris.LLBCThread γt -∗
        WP (PL.Iris.Expr.call cbSig.name [PL.Iris.Expr.val (.val vs_env)]) @ st; E
          {{ w_call, LLBC.Iris.LLBCThread γt ∗
              LLBCSharp.IrisWP.funSpecPost γt E idx_cb w_call }}) $$
      [Hown_env Hshr_bag Hwp]
    · iintro Hth
      ihave Hc := HProg $$ %idx_cb [Hown_env Hshr_bag Hwp] Hth
      · unfold LLBCSharp.IrisWP.funSpecPre
        iexists cb_sem
        isplitl []
        · ipureintro
          dsimp only [idx_cb]
          refine ⟨hcb_sem, by rw [hcb_params_eq]; rfl, by rw [hcb_params_eq]; rfl, ?_, ?_⟩
          · rw [hcb_params_eq]; exact .cons htm_env .nil
          · rw [hcb_params_eq]; exact hshr_args
        isplitl [Hown_env]
        · dsimp only [idx_cb, List.zip, List.zipWith]
          iapply BI.BigSepL.bigSepL_cons.mpr
          isplitl [Hown_env]
          · isplitl []; · ipureintro; exact his_env
            · iexact Hown_env
          · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
        iframe Hshr_bag
        iintro !>
        irevert Hwp
        dsimp only [LeanDev.ITree.Iris.wpMWithFail, catchUnwindExternFlat, catchUnwindSem, idx_cb]
        erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
        have hcont_eq :
            (fun out : LLBCSharp.FnOutcome Eff =>
              LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail
                (match out with
                | .inl (dv_ret, okBacks) => .ret (.inl (.inl dv_ret, okBacks))
                | .inr panicBacks        => .ret (.inl (.inr (.lit .unit), panicBacks)))
                i.Ψ_itree) = idx_cb.Ψ_itree := by
          funext out
          cases out with
          | inl p => rcases p with ⟨_, _⟩; exact LeanDev.ITree.Iris.wpWithFail_ret _ _
          | inr _ => exact LeanDev.ITree.Iris.wpWithFail_ret _ _
        rw [hcont_eq]
        iintro Hwp; iexact Hwp
      irevert Hc
      dsimp only [LLBCSharp.IrisWP.funSpecFn, LLBCSharp.IrisWP.funSpecArgs, idx_cb,
        PL.Iris.EctxItem.valExprs, List.map]
      iintro Hc; iexact Hc
    iapply (wp_catch_unwind_pl_body (LLBCSharp.IrisWP.funSpecPost γt E idx_cb)
      hlen_vs_env henv_lu htmp_lu hret_lu)
      $$ Hret_sz Hret_sl Hblocks Hcb_call [] [] [] []
    · iintro %vs_ret Hcb_ok
      irevert Hcb_ok
      dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
      rw [hllbcs, show (LLBCSharp.IrisWP.unitBackITree (Eff := Eff)) =
        LLBCSharp.IrisWP.unitBackITreeNested from rfl]
      iintro Hcb_ok
      iapply (regimeA_stage1a_ok_transfer vs_ret hcu_regs_eq hcu_params_eq hcb_ret_eq hcu_ret_eq
        hcu_emit_eq hnomut_r) $$ Hcb_ok
    · iintro Hcb_panic
      irevert Hcb_panic
      dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]
      rw [hllbcs, show (LLBCSharp.IrisWP.unitBackITree (Eff := Eff)) =
        LLBCSharp.IrisWP.unitBackITreeNested from rfl]
      iintro Hcb_panic
      iapply (regimeA_stage1a_panic_transfer hcu_regs_eq hcu_params_eq hcb_ret_eq hcu_ret_eq
        hcu_emit_eq hnomut_r) $$ Hcb_panic
    · iintro Hcb_ab
      irevert Hcb_ab; dsimp only [LLBCSharp.IrisWP.funSpecPost, idx_cb]; iintro H; iexact H
    · iintro %eff ⟨%hp, %ha⟩
      cases eff <;> first | contradiction | (dsimp only [LLBCSharp.IrisWP.funSpecPost]; iintro H; iexact H)

/-- Convenience `_of_mem` wrapper for `catchUnwindExternFlat_sound`. -/
theorem catchUnwindExternFlat_sound_of_mem {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProg Eff)
    {cbSig : LLBC.FunSig} {cbFd : LLBCSharp.FunDecl} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hnd_ext : (lp.externFuns.map (·.sig.name)).Nodup)
    (hmem : catchUnwindExternFlat cbSig cb_sem name ∈ lp.externFuns)
    (hcb_fd : lp.toSymbolicProg.findFun? cbSig.name = some cbFd)
    (hcb_stub : eraseFunDeclBody cbFd = cbSig.toSymbolicStub := by rfl)
    (hcb_sem : lp.fnEnv cbSig.name = some cb_sem)
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hret_ok : CatchUnwindRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    ExternFnBodySound st MSpecs lp (catchUnwindExternFlat cbSig cb_sem name) :=
  catchUnwindExternFlat_sound st MSpecs lp cb_sem name hcb_fd hcb_stub hcb_sem
    (lp.fnEnv_extern hnd_ext hmem) hparams hret_ok

/-- General Stage 1a / Stage 1b / Stage 2b DAG `ExternFnBodySoundNested` for Regime A
    `catchUnwindExtern`: supports arbitrary flat, depth-2 nested, multi-region `outlives` DAG,
    and `'static` environments `τ_Env` alongside any non-mutable return type `τ_R` satisfying
    `CatchUnwindRetOk`. -/
theorem catchUnwindExtern_sound {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProgNested Eff)
    {cbSig : LLBC.FunSig} {cbFd : LLBCSharp.FunDecl} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hcb_fd : lp.toSymbolicProg.findFun? cbSig.name = some cbFd)
    (hcb_stub : eraseFunDeclBody cbFd = ExternFunNested.stubOfSig cbSig := by rfl)
    (hcb_sem : lp.fnEnv cbSig.name = some cb_sem)
    (hcu_sem : lp.fnEnv name = some (catchUnwindExtern cbSig cb_sem name).fSem)
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hnd_reg : cbSig.regions.Nodup := by decide)
    (hret_ok : CatchUnwindRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    ExternFnBodySoundNested st MSpecs lp (catchUnwindExtern cbSig cb_sem name) := by
  let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  intro γt E hsub i hfn_eq hfd_eq
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  obtain ⟨hcb_regs, hcb_params, hcb_ret, hcb_emit, hcb_outl, hcb_rem, hcb_remE⟩ :=
    funDecl_sig_fields_of_erase hcb_stub
  simp only [CatchUnwindRetOk, Bool.and_eq_true, Bool.not_eq_true'] at hret_ok
  obtain ⟨⟨⟨⟨hnomut_r, _⟩, _⟩, _⟩, _⟩ := hret_ok
  have hsum_nomut := sum_unit_hasMutBorrows_false hnomut_r
  let τ_R := LLBCSharp.toSymbolicTy cbSig.retTy
  have hparams_sym : i.fd.params = [(envVar, LLBCSharp.toSymbolicTy τ_Env)] := by
    rw [hfd_eq]
    simp [catchUnwindExtern, ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig,
      catchUnwindSig, LLBC.FunSig.toSymbolicStub, hparams]
  have hcb_params_eq : cbFd.params = [(envVar, LLBCSharp.toSymbolicTy τ_Env)] := by
    simpa [ExternFunNested.stubOfSig, LLBC.FunSig.toSymbolicStub, hparams] using hcb_params
  have hcu_params_eq : i.fd.params = cbFd.params := hparams_sym.trans hcb_params_eq.symm
  have hcu_regs_eq : i.fd.regions = cbFd.regions := by
    rw [hfd_eq, hcb_regs]; rfl
  have hcu_emit_eq : i.fd.emitBack = cbFd.emitBack := by
    rw [hfd_eq, hcb_emit]; rfl
  have hcu_outl_eq : i.fd.outlives = cbFd.outlives := by
    rw [hfd_eq, hcb_outl]; rfl
  have hcb_ret_eq : cbFd.retTy = τ_R := hcb_ret
  have hcu_ret_eq : i.fd.retTy = .sum τ_R .unit := by
    rw [hfd_eq]; rfl
  have hcb_nomut : cbFd.retTy.hasMutBorrows = Bool.false := hcb_ret_eq ▸ hnomut_r
  have hcu_nomut : i.fd.retTy.hasMutBorrows = Bool.false := hcu_ret_eq ▸ hsum_nomut
  have hmut_eq : i.fd.hasNonStaticMutSignature = cbFd.hasNonStaticMutSignature := by
    dsimp only [LLBCSharp.FunDecl.hasNonStaticMutSignature]
    rw [hcu_emit_eq, hcu_params_eq, hcu_ret_eq, hcb_ret_eq, sum_unit_hasNonStaticMutBorrows_eq]
  let paramTys := cbFd.params.map Prod.snd
  have hpt_cu : i.fd.params.map Prod.snd = paramTys := congrArg (List.map Prod.snd) hcu_params_eq
  have hni_eq :
      LLBCSharp.nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy =
      LLBCSharp.nestedInnerRegionsOf cbFd.regions paramTys cbFd.retTy := by
    rw [hcu_regs_eq, hpt_cu]
    exact nestedInnerRegionsOf_eq_of_hasMutBorrows_false cbFd.regions paramTys hcu_nomut hcb_nomut
  have hout_eq :
      LLBCSharp.outerRegionsOfInnerTys (i.fd.params.map Prod.snd) i.fd.retTy =
      LLBCSharp.outerRegionsOfInnerTys paramTys cbFd.retTy := by
    rw [hpt_cu]
    exact outerRegionsOfInnerTys_eq_of_hasMutBorrows_false paramTys hcu_nomut hcb_nomut
  have hni_dag_eq :
      LLBCSharp.nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy =
      LLBCSharp.nestedInnerRegionsDagOf cbFd.regions paramTys cbFd.retTy := by
    rw [hcu_regs_eq, hpt_cu]
    exact nestedInnerRegionsDagOf_eq_of_hasMutBorrows_false cbFd.regions paramTys hcu_nomut hcb_nomut
  have hout_dag_eq :
      LLBCSharp.outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy =
      LLBCSharp.outerRegionsOfInnerDagTys paramTys cbFd.retTy := by
    rw [hpt_cu]
    exact outerRegionsOfInnerDagTys_eq_of_hasMutBorrows_false paramTys hcu_nomut hcb_nomut
  have hws2_eq :
      LLBCSharp.wellShapedNested2Sig i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy =
      LLBCSharp.wellShapedNested2Sig cbFd.regions paramTys cbFd.retTy := by
    rw [hcu_regs_eq, hpt_cu]
    exact wellShapedNested2Sig_eq_of_hasMutBorrows_false cbFd.regions paramTys hcu_nomut hcb_nomut
  have hwsDag_eq :
      LLBCSharp.wellShapedDagSig i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy i.fd.outlives =
      LLBCSharp.wellShapedDagSig cbFd.regions paramTys cbFd.retTy cbFd.outlives := by
    rw [hcu_regs_eq, hpt_cu, hcu_outl_eq]
    exact wellShapedDagSig_eq_of_hasMutBorrows_false cbFd.regions paramTys cbFd.outlives
      hcu_nomut hcb_nomut
  have h1a_eq : i.fd.isStage1aFlatSig = cbFd.isStage1aFlatSig := by
    dsimp only [LLBCSharp.FunDecl.isStage1aFlatSig]
    rw [hni_dag_eq, hcu_outl_eq]
  have h1b_eq : i.fd.isStage1bNested2Sig = cbFd.isStage1bNested2Sig := by
    dsimp only [LLBCSharp.FunDecl.isStage1bNested2Sig]
    rw [hni_eq, hcu_outl_eq, hws2_eq, hni_dag_eq]
  have hrem_fd_eq : i.fd.remSlotTys = cbFd.remSlotTys := by
    rw [hfd_eq, hcb_rem]
    dsimp only [catchUnwindExtern, ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig]
    rw [catchUnwindSig_inferRemSlotTys_eq name hnomut_r]
  have hremE_fd_eq : i.fd.remEdgeSlotTys = cbFd.remEdgeSlotTys := by
    rw [hfd_eq, hcb_remE]
    dsimp only [catchUnwindExtern, ExternFunNested.toSymbolicStub, ExternFunNested.stubOfSig]
    rw [catchUnwindSig_inferRemEdgeSlotTys_eq name hnomut_r]
  have hremFor_eq : ∀ r, i.fd.remSlotTysFor r = cbFd.remSlotTysFor r := fun r => by
    dsimp only [LLBCSharp.FunDecl.remSlotTysFor]; rw [hrem_fd_eq]
  have hremEdgeFor_eq : ∀ r₁ r₂, i.fd.remEdgeSlotTysFor r₁ r₂ = cbFd.remEdgeSlotTysFor r₁ r₂ :=
    fun r₁ r₂ => by
      dsimp only [LLBCSharp.FunDecl.remEdgeSlotTysFor]
      rw [hremE_fd_eq, hremFor_eq r₁]
      have hout_r₁ : i.fd.outerRegionsOfInner r₁ = cbFd.outerRegionsOfInner r₁ := by
        dsimp only [LLBCSharp.FunDecl.outerRegionsOfInner, LLBCSharp.outerRegionsOfInner]
        rw [hcu_params_eq,
          collectNestedOuterRegions_nil_of_hasMutBorrows_false r₁ hcu_nomut,
          collectNestedOuterRegions_nil_of_hasMutBorrows_false r₁ hcb_nomut]
      rw [hout_r₁]
  iintro #Hprog #HAll Hpre
  iunfold LLBCSharp.IrisWP.funSpecPreBodyNested at Hpre
  icases Hpre with ⟨%f_sem, ⟨%hf_sem, %hlen_llbcs, %hlen_hvs, %hwf_cond, %htm_args, %hshr_args⟩,
    Hargs_own, Hshr_bag, Hwp⟩
  rw [hfn_eq] at hf_sem
  dsimp only [catchUnwindExtern, catchUnwindSig] at hf_sem
  rw [hcu_sem] at hf_sem; injection hf_sem with hf_eq; subst hf_eq
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hparams_sym] at h; simpa using h
  have hlen_llbcs' : i.arg_llbcs.length = 1 := by rw [hparams_sym] at hlen_llbcs; simpa using hlen_llbcs
  have hlen_hvs' : i.arg_hvs.length = 1 := by rw [hparams_sym] at hlen_hvs; simpa using hlen_hvs
  rcases hpls : i.arg_pls with _ | ⟨vs_env, _ | _⟩ <;> rw [hpls] at hlen_pls <;> try cases hlen_pls
  rcases hllbcs : i.arg_llbcs with _ | ⟨v_env, _ | _⟩ <;> rw [hllbcs] at hlen_llbcs' <;> try cases hlen_llbcs'
  rcases hhvs : i.arg_hvs with _ | ⟨hv_env, _ | _⟩ <;> rw [hhvs] at hlen_hvs' <;> try cases hlen_hvs'
  let idx_cb : LLBCSharp.IrisWP.FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg :=
    { fnName := cbSig.name
      fd := cbFd
      hfd := hcb_fd
      arg_pls := [vs_env]
      arg_llbcs := [v_env]
      arg_hvs := [hv_env]
      shrArgs := i.shrArgs
      hlen_pls := by rw [hcb_params_eq]; rfl
      Φ_fail := i.Φ_fail
      Ψ_itree := fun
        | .inl (dv_ret, okBacks) => iprop(|={E}=> i.Ψ_itree (.inl (.inl dv_ret, okBacks)))
        | .inr panicBacks        => iprop(|={E}=> i.Ψ_itree (.inl (.inr (.lit .unit), panicBacks))) }
  iintro %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
  dsimp only [catchUnwindExtern, catchUnwindPLDecl, List.length] at hlb
  rcases paramBlocks with _ | ⟨b_env, _ | _⟩ <;> try cases hpb
  rcases localBlocks' with _ | ⟨b_tmp, _ | _⟩ <;> try cases hlb
  have henv_ty : callbackEnvTy cbSig = τ_Env := callbackEnvTy_of_params hparams
  dsimp only [catchUnwindExtern] at hlu ⊢
  rw [henv_ty] at hlu ⊢
  iintro Hret_sz Hret_sl Hblocks
  irevert Hblocks
  dsimp only [catchUnwindPLDecl, List.zip, List.zipWith, List.map, List.cons_append, List.nil_append]
  iintro Hblocks
  have henv_lu : calleeEnv "env" = some b_env := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "env"
  have htmp_lu : calleeEnv "_tmp" = some b_tmp := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "_tmp"
  have hret_lu : calleeEnv "_ret" = some retBlock := by simpa [catchUnwindPLDecl, PL.lookupVarBlock] using hlu "_ret"
  icases Hargs_own with ⟨⟨%his_env, Hown_env⟩, -⟩
  icases ownVal_extract_length $$ Hown_env with ⟨%hlen_vs_v, Hown_env⟩
  have htm_dag_env : TyMatchesLLBCDag (LLBCSharp.toSymbolicTy τ_Env) v_env hv_env := by
    rw [hparams_sym, hllbcs, hhvs] at htm_args
    cases htm_args with
    | cons h0 _ =>
      dsimp only at h0
      split at h0
      · exact h0.to_tyMatchesLLBCDag
      · split at h0
        · exact h0.to_tyMatchesLLBCDag
        · exact h0
  have hlen_vs_env : vs_env.length = τ_Env.sizeof :=
    hlen_vs_v.trans (htm_dag_env.sizeof_eq.trans (sizeof_toSymbolicTy τ_Env))
  ihave HProg := HAll $$ %γt %E %hsub
  iunfold LLBCSharp.IrisWP.ProgFnSpecsNested at HProg
  iunfold LLBC.Iris.LAllFnSpecs at HProg
  iunfold LLBC.Iris.LWP at HProg
  ihave Hcb_call :
    (LLBC.Iris.LLBCThread γt -∗
      WP (PL.Iris.Expr.call cbSig.name [PL.Iris.Expr.val (.val vs_env)]) @ st; E
        {{ w_call, LLBC.Iris.LLBCThread γt ∗
            LLBCSharp.IrisWP.funSpecPostNested γt E idx_cb w_call }}) $$
    [Hown_env Hshr_bag Hwp]
  · iintro Hth
    ihave Hc := HProg $$ %idx_cb [Hown_env Hshr_bag Hwp] Hth
    · unfold LLBCSharp.IrisWP.funSpecPreNested
      iexists cb_sem
      isplitl []
      · ipureintro
        dsimp only [idx_cb]
        rw [← h1a_eq, ← h1b_eq]
        have hwf_cb : (if i.fd.isStage1aFlatSig then True
            else if i.fd.isStage1bNested2Sig then
              LLBCSharp.wellShapedNested2Sig cbFd.regions (cbFd.params.map Prod.snd) cbFd.retTy = Bool.true
            else
              LLBCSharp.wellShapedDagSig cbFd.regions (cbFd.params.map Prod.snd) cbFd.retTy cbFd.outlives = Bool.true) := by
          rw [← hws2_eq, ← hwsDag_eq]; exact hwf_cond
        refine ⟨hcb_sem, by rw [hcb_params_eq]; rfl, by rw [hcb_params_eq]; rfl, hwf_cb, ?_, ?_⟩
        · rw [← hcu_params_eq, ← hllbcs, ← hhvs]; exact htm_args
        · rw [← hcu_params_eq, ← hllbcs, ← hhvs]; exact hshr_args
      isplitl [Hown_env]
      · dsimp only [idx_cb, List.zip, List.zipWith]
        iapply BI.BigSepL.bigSepL_cons.mpr
        isplitl [Hown_env]
        · isplitl []; · ipureintro; exact his_env
          · iexact Hown_env
        · iapply BI.BigSepL.bigSepL_nil.mpr; itrivial
      iframe Hshr_bag
      iintro !>
      irevert Hwp
      dsimp only [LeanDev.ITree.Iris.wpMWithFail, catchUnwindExtern, catchUnwindSem, idx_cb]
      erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
      have hcont_eq :
          (fun out : LLBCSharp.FnOutcome Eff =>
            LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E i.Φ_fail
              (match out with
              | .inl (dv_ret, okBacks) => .ret (.inl (.inl dv_ret, okBacks))
              | .inr panicBacks        => .ret (.inl (.inr (.lit .unit), panicBacks)))
              i.Ψ_itree) = idx_cb.Ψ_itree := by
        funext out
        cases out with
        | inl p => rcases p with ⟨_, _⟩; exact LeanDev.ITree.Iris.wpWithFail_ret _ _
        | inr _ => exact LeanDev.ITree.Iris.wpWithFail_ret _ _
      rw [hcont_eq]
      iintro Hwp; iexact Hwp
    irevert Hc
    dsimp only [LLBCSharp.IrisWP.funSpecFnNested, LLBCSharp.IrisWP.funSpecArgsNested, idx_cb,
      PL.Iris.EctxItem.valExprs, List.map]
    iintro Hc; iexact Hc
  iapply (wp_catch_unwind_pl_body (LLBCSharp.IrisWP.funSpecPostNested γt E idx_cb)
    hlen_vs_env henv_lu htmp_lu hret_lu)
    $$ Hret_sz Hret_sl Hblocks Hcb_call [] [] [] []
  · iintro %vs_ret Hcb_ok
    irevert Hcb_ok
    dsimp only [LLBCSharp.IrisWP.funSpecPostNested, idx_cb]
    rw [h1a_eq, h1b_eq, hllbcs]
    cases h1a : cbFd.isStage1aFlatSig with
    | true =>
      simp only [↓reduceIte]
      iintro Hcb_ok
      iapply (regimeA_stage1a_ok_transfer vs_ret hcu_regs_eq hcu_params_eq hcb_ret_eq hcu_ret_eq
        hcu_emit_eq hnomut_r) $$ Hcb_ok
    | false =>
      cases h1b : cbFd.isStage1bNested2Sig with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets, %resBor, %resLoan, %remAbs,
          %outerChildEdge, %remAbsShr, %outerChildEdgeShr,
          ⟨%hlen_vs, %his_v, %houter_v, %hsz_v, %htm_v, %hlen_backs, %hshr_v, %hrl_ind, %hrb_dup, %hrl_dup⟩,
          Hown_v, Hshr_bag, HΨ_cb, Habs_cb⟩
        have hvs_sz : vs_ret.length = cbSig.retTy.sizeof := by
          rw [hlen_vs, hcb_ret_eq, sizeof_toSymbolicTy]
        have hcu_sz : i.fd.retTy.sizeof = 1 + cbSig.retTy.sizeof := by
          rw [hcu_ret_eq]
          change (LLBCSharp.toSymbolicTy (LLBC.Ty.sum cbSig.retTy .unit)).sizeof = _
          rw [sizeof_toSymbolicTy, sum_unit_sizeof_eq]
        isplitl []; · ipureintro; exact hvs_sz
        iexists (.left v_ret_llbc .unit), (.inl hv_ret), backHVs, shrRets,
          resBor, resLoan, remAbs, outerChildEdge, remAbsShr, outerChildEdgeShr
        isplitl []
        · ipureintro
          have h1 : (PL.Cell.false :: vs_ret).length = i.fd.retTy.sizeof := by
            rw [List.length_cons, hvs_sz, hcu_sz]; omega
          have h4 : (LLBC.Val.left v_ret_llbc .unit).sizeof = i.fd.retTy.sizeof := by
            dsimp only [LLBC.Val.sizeof, LLBC.Ty.sizeof]
            rw [hsz_v, hcb_ret_eq, sizeof_toSymbolicTy, hcu_sz]
            have := cbSig.retTy.sizeof_pos; omega
          have h5 : TyMatchesLLBC i.fd.retTy (.left v_ret_llbc .unit) (.inl hv_ret) := by
            rw [hcu_ret_eq]; rw [hcb_ret_eq] at htm_v; exact .left htm_v rfl
          have h6 : backHVs.length =
              (if i.fd.hasNonStaticMutSignature then
                i.fd.regions.length +
                  (LLBCSharp.nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).length
              else 0) := by
            rw [hmut_eq, hni_eq, hcu_regs_eq]; exact hlen_backs
          have h7 : ShrTokMatch shrRets
              (llbcShrLeavesNested i.fd.retTy (.left v_ret_llbc .unit) (.inl hv_ret)) := by
            rw [hcu_ret_eq]; rw [hcb_ret_eq] at hshr_v; exact hshr_v
          exact ⟨h1, his_v, houter_v, h4, h5, h6, h7, hrl_ind, hrb_dup, hrl_dup⟩
        isplitl [Hown_v]; · iapply ownVal_left_unit_of_ownVal $$ Hown_v
        iframe Hshr_bag
        isplitl [HΨ_cb]
        · rw [hmut_eq]; imod HΨ_cb with HΨ; iexact HΨ
        · rw [hni_eq, hout_eq, hmut_eq, hcu_regs_eq, hcu_params_eq, hcu_emit_eq]
          iapply (bigSepL_mono_mem fun entry _ => ?_) $$ Habs_cb
          have hoc_cu : ∀ r', (i.fd.outerChildDataTysAt r').length = 0 := fun r' => by
            rw [outerChildDataTysAt_nil_of_hasMutBorrows_false i.fd r' hcu_nomut]; rfl
          have hoc_cb : ∀ r', (cbFd.outerChildDataTysAt r').length = 0 := fun r' => by
            rw [outerChildDataTysAt_nil_of_hasMutBorrows_false cbFd r' hcb_nomut]; rfl
          split
          · cases entry.2.2 with
            | nil => exact .rfl
            | cons b_pipe tl =>
              cases tl with
              | nil => exact .rfl
              | cons b_main tl' =>
                cases tl' with
                | cons _ _ => exact .rfl
                | nil =>
                  simp only [hoc_cu, hoc_cb, hremFor_eq,
                    llbcNestedPendingLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcNestedPendingLoansAt_nil_of_hasMutBorrows_false _ _ hcb_nomut,
                    llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcb_nomut,
                    llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcb_nomut,
                    llbcNestedParamMutSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcNestedParamMutSlotsAt_nil_of_hasMutBorrows_false _ _ hcb_nomut,
                    llbcNestedAdtShrSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcNestedAdtShrSlotsAt_nil_of_hasMutBorrows_false _ _ hcb_nomut]
                  rw [hcu_ret_eq, hcb_ret_eq]; dsimp only [adtShrSlotsAt]; exact .rfl
          · cases entry.2.2 with
            | nil => exact .rfl
            | cons b_main tl =>
              cases tl with
              | cons _ _ => exact .rfl
              | nil =>
                simp only [hoc_cu, hoc_cb,
                  llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                  llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcb_nomut,
                  llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                  llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcb_nomut]
                rw [hcu_ret_eq, hcb_ret_eq]; dsimp only [adtShrSlotsAt]; exact .rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets, %resBor, %resLoan, %remAbs,
          %outerChildEdge, %outlEdge, %remAbsShr, %outerChildEdgeShr, %outlEdgeShr,
          ⟨%hlen_vs, %his_v, %houter_v, %hsz_v, %htm_v, %hlen_backs, %hshr_v, %hrl_ind, %hrb_dup, %hrl_dup⟩,
          Hown_v, Hshr_bag, HΨ_cb, Habs_cb⟩
        have hvs_sz : vs_ret.length = cbSig.retTy.sizeof := by
          rw [hlen_vs, hcb_ret_eq, sizeof_toSymbolicTy]
        have hcu_sz : i.fd.retTy.sizeof = 1 + cbSig.retTy.sizeof := by
          rw [hcu_ret_eq]
          change (LLBCSharp.toSymbolicTy (LLBC.Ty.sum cbSig.retTy .unit)).sizeof = _
          rw [sizeof_toSymbolicTy, sum_unit_sizeof_eq]
        isplitl []; · ipureintro; exact hvs_sz
        iexists (.left v_ret_llbc .unit), (.inl hv_ret), backHVs, shrRets,
          resBor, resLoan, remAbs, outerChildEdge, outlEdge, remAbsShr, outerChildEdgeShr, outlEdgeShr
        isplitl []
        · ipureintro
          have h1 : (PL.Cell.false :: vs_ret).length = i.fd.retTy.sizeof := by
            rw [List.length_cons, hvs_sz, hcu_sz]; omega
          have h4 : (LLBC.Val.left v_ret_llbc .unit).sizeof = i.fd.retTy.sizeof := by
            dsimp only [LLBC.Val.sizeof, LLBC.Ty.sizeof]
            rw [hsz_v, hcb_ret_eq, sizeof_toSymbolicTy, hcu_sz]
            have := cbSig.retTy.sizeof_pos; omega
          have h5 : TyMatchesLLBCDag i.fd.retTy (.left v_ret_llbc .unit) (.inl hv_ret) := by
            rw [hcu_ret_eq]; rw [hcb_ret_eq] at htm_v; exact .left htm_v rfl
          have h6 : backHVs.length =
              (if i.fd.hasNonStaticMutSignature then
                i.fd.regions.length +
                  (LLBCSharp.nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).length
              else 0) := by
            rw [hmut_eq, hni_dag_eq, hcu_regs_eq]; exact hlen_backs
          have h7 : ShrTokMatch shrRets
              (llbcShrLeavesDag i.fd.retTy (.left v_ret_llbc .unit) (.inl hv_ret)) := by
            rw [hcu_ret_eq]; rw [hcb_ret_eq] at hshr_v; exact hshr_v
          exact ⟨h1, his_v, houter_v, h4, h5, h6, h7, hrl_ind, hrb_dup, hrl_dup⟩
        isplitl [Hown_v]; · iapply ownVal_left_unit_of_ownVal $$ Hown_v
        iframe Hshr_bag
        isplitl [HΨ_cb]
        · rw [hmut_eq]; imod HΨ_cb with HΨ; iexact HΨ
        · rw [hni_dag_eq, hout_dag_eq, hcu_outl_eq, hmut_eq, hcu_regs_eq, hcu_params_eq, hcu_emit_eq]
          iapply (bigSepL_mono_mem fun entry _ => ?_) $$ Habs_cb
          have hoc_cu : ∀ r₁ r₂, (i.fd.dagOuterEdgeDataTysAt r₁ r₂).length = 0 := fun r₁ r₂ => by
            rw [dagOuterEdgeDataTysAt_nil_of_hasMutBorrows_false i.fd r₁ r₂ hcu_nomut]; rfl
          have hoc_cb : ∀ r₁ r₂, (cbFd.dagOuterEdgeDataTysAt r₁ r₂).length = 0 := fun r₁ r₂ => by
            rw [dagOuterEdgeDataTysAt_nil_of_hasMutBorrows_false cbFd r₁ r₂ hcb_nomut]; rfl
          split
          · cases entry.2.2 with
            | nil => exact .rfl
            | cons b_pipe tl =>
              cases tl with
              | nil => exact .rfl
              | cons b_main tl' =>
                cases tl' with
                | cons _ _ => exact .rfl
                | nil =>
                  simp only [hoc_cu, hoc_cb, hremFor_eq, hremEdgeFor_eq,
                    llbcDagPendingLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcDagPendingLoansAt_nil_of_hasMutBorrows_false _ _ hcb_nomut,
                    llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcb_nomut,
                    llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcb_nomut,
                    llbcDagParamMutSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcDagParamMutSlotsAt_nil_of_hasMutBorrows_false _ _ hcb_nomut,
                    llbcDagAdtShrSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcDagAdtShrSlotsAt_nil_of_hasMutBorrows_false _ _ hcb_nomut]
                  rw [hcu_ret_eq, hcb_ret_eq]; dsimp only [adtShrSlotsAt]; exact .rfl
          · cases entry.2.2 with
            | nil => exact .rfl
            | cons b_main tl =>
              cases tl with
              | cons _ _ => exact .rfl
              | nil =>
                simp only [hoc_cu, hoc_cb, hremEdgeFor_eq,
                  llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                  llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcb_nomut,
                  llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                  llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcb_nomut]
                rw [hcu_ret_eq, hcb_ret_eq]; dsimp only [adtShrSlotsAt]; exact .rfl
  · iintro Hcb_panic
    irevert Hcb_panic
    dsimp only [LLBCSharp.IrisWP.funSpecPostNested, idx_cb]
    rw [h1a_eq, h1b_eq, hllbcs]
    cases h1a : cbFd.isStage1aFlatSig with
    | true =>
      simp only [↓reduceIte]
      iintro Hcb_panic
      iapply (regimeA_stage1a_panic_transfer hcu_regs_eq hcu_params_eq hcb_ret_eq hcu_ret_eq
        hcu_emit_eq hnomut_r) $$ Hcb_panic
    | false =>
      have hremPanic_eq : ∀ r, cbFd.remSlotTysPanicFor r = i.fd.remSlotTysFor r := fun r =>
        (remSlotTysPanicFor_eq_remSlotTysFor_of_stub hcb_stub hnd_reg hnomut_r r).trans
          (hremFor_eq r).symm
      cases h1b : cbFd.isStage1bNested2Sig with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro ⟨%panicBacks, %resBor, %resLoan, %remAbs, %outerChildEdge, %remAbsShr,
          %outerChildEdgeShr, ⟨%hlen_backs, %hrl_ind, %hrb_dup, %hrl_dup⟩, HΨ_cb, Habs_cb⟩
        have hcu_sz : i.fd.retTy.sizeof = (LLBC.Ty.sum cbSig.retTy .unit).sizeof := by
          rw [hcu_ret_eq]
          change (LLBCSharp.toSymbolicTy (LLBC.Ty.sum cbSig.retTy .unit)).sizeof = _
          rw [sizeof_toSymbolicTy]
        iexists (.right (.lit .unit) cbSig.retTy), (.inr (.lit .unit)), panicBacks, [],
          resBor, resLoan, remAbs, outerChildEdge, remAbsShr, outerChildEdgeShr
        isplitl []
        · ipureintro
          have h1 : (catchUnwindErrPLVal cbSig.retTy).length = i.fd.retTy.sizeof := by
            rw [catchUnwindErrPLVal_length, hcu_sz]
          have h4 : (LLBC.Val.right (.lit .unit) cbSig.retTy).sizeof = i.fd.retTy.sizeof := by
            rw [hcu_sz]; rfl
          have h5 : TyMatchesLLBC i.fd.retTy (.right (.lit .unit) cbSig.retTy) (.inr (.lit .unit)) := by
            rw [hcu_ret_eq]; exact .right (.plain rfl .unit) (sizeof_toSymbolicTy cbSig.retTy).symm
          have h6 : panicBacks.length =
              (if i.fd.hasNonStaticMutSignature then
                i.fd.regions.length +
                  (LLBCSharp.nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).length
              else 0) := by
            rw [hmut_eq, hni_eq, hcu_regs_eq]; exact hlen_backs
          have h7 : ShrTokMatch []
              (llbcShrLeavesNested i.fd.retTy (.right (.lit .unit) cbSig.retTy) (.inr (.lit .unit))) := by
            rw [hcu_ret_eq]; dsimp only [llbcShrLeavesNested]; exact ShrTokMatch.nil
          exact ⟨h1, rfl, rfl, h4, h5, h6, h7, hrl_ind, hrb_dup, hrl_dup⟩
        isplitl []; · iapply (ownVal_right_unit γt cbSig.retTy)
        isplitl []; · dsimp only [List.map, rawShrTokBag]; itrivial
        isplitl [HΨ_cb]
        · rw [hmut_eq]; imod HΨ_cb with HΨ; iexact HΨ
        · rw [hni_eq, hout_eq, hmut_eq, hcu_regs_eq, hcu_params_eq, hcu_emit_eq]
          iapply (bigSepL_mono_mem fun entry _ => ?_) $$ Habs_cb
          have hoc_cu : ∀ r', (i.fd.outerChildDataTysAt r').length = 0 := fun r' => by
            rw [outerChildDataTysAt_nil_of_hasMutBorrows_false i.fd r' hcu_nomut]; rfl
          split
          · cases entry.2.2 with
            | nil => exact .rfl
            | cons b_pipe tl =>
              cases tl with
              | nil => exact .rfl
              | cons b_main tl' =>
                cases tl' with
                | cons _ _ => exact .rfl
                | nil =>
                  simp only [hoc_cu, hremPanic_eq,
                    llbcNestedPendingLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcNestedParamMutSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcNestedAdtShrSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut]
                  rw [hcu_ret_eq]; dsimp only [adtShrSlotsAt, shrTokAt, List.filter, List.nil_append]; exact .rfl
          · cases entry.2.2 with
            | nil => exact .rfl
            | cons b_main tl =>
              cases tl with
              | cons _ _ => exact .rfl
              | nil =>
                simp only [hoc_cu,
                  llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                  llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut]
                rw [hcu_ret_eq]; dsimp only [adtShrSlotsAt, shrTokAt, List.filter]; exact .rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        iintro ⟨%panicBacks, %resBor, %resLoan, %remAbs, %outerChildEdge, %outlEdge,
          %remAbsShr, %outerChildEdgeShr, %outlEdgeShr,
          ⟨%hlen_backs, %hrl_ind, %hrb_dup, %hrl_dup⟩, HΨ_cb, Habs_cb⟩
        have hcu_sz : i.fd.retTy.sizeof = (LLBC.Ty.sum cbSig.retTy .unit).sizeof := by
          rw [hcu_ret_eq]
          change (LLBCSharp.toSymbolicTy (LLBC.Ty.sum cbSig.retTy .unit)).sizeof = _
          rw [sizeof_toSymbolicTy]
        iexists (.right (.lit .unit) cbSig.retTy), (.inr (.lit .unit)), panicBacks, [],
          resBor, resLoan, remAbs, outerChildEdge, outlEdge, remAbsShr, outerChildEdgeShr, outlEdgeShr
        isplitl []
        · ipureintro
          have h1 : (catchUnwindErrPLVal cbSig.retTy).length = i.fd.retTy.sizeof := by
            rw [catchUnwindErrPLVal_length, hcu_sz]
          have h4 : (LLBC.Val.right (.lit .unit) cbSig.retTy).sizeof = i.fd.retTy.sizeof := by
            rw [hcu_sz]; rfl
          have h5 : TyMatchesLLBCDag i.fd.retTy (.right (.lit .unit) cbSig.retTy) (.inr (.lit .unit)) := by
            rw [hcu_ret_eq]; exact .right (.plain rfl .unit) (sizeof_toSymbolicTy cbSig.retTy).symm
          have h6 : panicBacks.length =
              (if i.fd.hasNonStaticMutSignature then
                i.fd.regions.length +
                  (LLBCSharp.nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).length
              else 0) := by
            rw [hmut_eq, hni_dag_eq, hcu_regs_eq]; exact hlen_backs
          have h7 : ShrTokMatch []
              (llbcShrLeavesDag i.fd.retTy (.right (.lit .unit) cbSig.retTy) (.inr (.lit .unit))) := by
            rw [hcu_ret_eq]; dsimp only [llbcShrLeavesDag]; exact ShrTokMatch.nil
          exact ⟨h1, rfl, rfl, h4, h5, h6, h7, hrl_ind, hrb_dup, hrl_dup⟩
        isplitl []; · iapply (ownVal_right_unit γt cbSig.retTy)
        isplitl []; · dsimp only [List.map, rawShrTokBag]; itrivial
        isplitl [HΨ_cb]
        · rw [hmut_eq]; imod HΨ_cb with HΨ; iexact HΨ
        · rw [hni_dag_eq, hout_dag_eq, hcu_outl_eq, hmut_eq, hcu_regs_eq, hcu_params_eq, hcu_emit_eq]
          iapply (bigSepL_mono_mem fun entry hentry => ?_) $$ Habs_cb
          have hr_mem : entry.1 ∈ cbFd.regions :=
            pairRegionsWithDagBacks_mem_regions _ cbFd.regions _ hentry
          let outlChildren := LLBCSharp.outlivesChildrenFor cbFd.regions
            (LLBCSharp.nestedInnerRegionsDagOf cbFd.regions paramTys cbFd.retTy)
            (LLBCSharp.outerRegionsOfInnerDagTys paramTys cbFd.retTy) cbFd.outlives
          have hout_cb_eq : cbFd.outerRegionsOfInnerDag =
              LLBCSharp.outerRegionsOfInnerDagTys paramTys cbFd.retTy := by
            funext ρ
            dsimp only [LLBCSharp.FunDecl.outerRegionsOfInnerDag,
              LLBCSharp.outerRegionsOfInnerDagTys, LLBCSharp.outerRegionsOfInnerDag]
            congr 1; congr 1
            simp [paramTys, List.flatMap_map, Function.comp_def]
          have hInEdges_eq :
              (outlChildren entry.1).map (fun rs => (rs, (cbFd.remEdgeSlotTysPanicFor rs entry.1).length)) =
              (outlChildren entry.1).map (fun rs => (rs, (i.fd.remEdgeSlotTysFor rs entry.1).length)) := by
            refine List.map_congr_left fun rs hrs => ?_
            have hrs' : rs ∈ LLBCSharp.outlivesChildrenFor cbFd.regions cbFd.nestedInnerRegionsDag
                cbFd.outerRegionsOfInnerDag cbFd.outlives entry.1 := by
              dsimp only [LLBCSharp.FunDecl.nestedInnerRegionsDag]
              rw [hout_cb_eq]; exact hrs
            rw [remEdgeSlotTysPanicFor_eq_remEdgeSlotTysFor_of_stub hcb_stub hnomut_r hr_mem hrs',
              hremEdgeFor_eq]
          have hOutTargets_eq :
              (cbFd.regions.filter fun rl => (outlChildren rl).contains entry.1).map
                (fun rl => (rl, (cbFd.remEdgeSlotTysPanicFor entry.1 rl).length)) =
              (cbFd.regions.filter fun rl => (outlChildren rl).contains entry.1).map
                (fun rl => (rl, (i.fd.remEdgeSlotTysFor entry.1 rl).length)) := by
            refine List.map_congr_left fun rl hrl => ?_
            obtain ⟨hrl_mem, hcont⟩ := List.mem_filter.mp hrl
            have hrs' : entry.1 ∈ LLBCSharp.outlivesChildrenFor cbFd.regions cbFd.nestedInnerRegionsDag
                cbFd.outerRegionsOfInnerDag cbFd.outlives rl := by
              dsimp only [LLBCSharp.FunDecl.nestedInnerRegionsDag]
              rw [hout_cb_eq]; exact List.contains_iff_mem.mp hcont
            rw [remEdgeSlotTysPanicFor_eq_remEdgeSlotTysFor_of_stub hcb_stub hnomut_r hrl_mem hrs',
              hremEdgeFor_eq]
          have hoc_cu : ∀ r₁ r₂, (i.fd.dagOuterEdgeDataTysAt r₁ r₂).length = 0 := fun r₁ r₂ => by
            rw [dagOuterEdgeDataTysAt_nil_of_hasMutBorrows_false i.fd r₁ r₂ hcu_nomut]; rfl
          split
          · cases entry.2.2 with
            | nil => exact .rfl
            | cons b_pipe tl =>
              cases tl with
              | nil => exact .rfl
              | cons b_main tl' =>
                cases tl' with
                | cons _ _ => exact .rfl
                | nil =>
                  rw [hInEdges_eq, hOutTargets_eq]
                  simp only [hoc_cu, hremPanic_eq,
                    llbcDagPendingLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcDagParamMutSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                    llbcDagAdtShrSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut]
                  rw [hcu_ret_eq]; dsimp only [adtShrSlotsAt, shrTokAt, List.filter, List.nil_append]; exact .rfl
          · cases entry.2.2 with
            | nil => exact .rfl
            | cons b_main tl =>
              cases tl with
              | cons _ _ => exact .rfl
              | nil =>
                rw [hInEdges_eq, hOutTargets_eq]
                simp only [hoc_cu,
                  llbcLoansAt_nil_of_hasMutBorrows_false _ _ hcu_nomut,
                  llbcMutProjSlotsAt_nil_of_hasMutBorrows_false _ _ hcu_nomut]
                rw [hcu_ret_eq]; dsimp only [adtShrSlotsAt, shrTokAt, List.filter]; exact .rfl
  · iintro Hcb_ab
    irevert Hcb_ab; dsimp only [LLBCSharp.IrisWP.funSpecPostNested, idx_cb]; iintro H; iexact H
  · iintro %eff ⟨%hp, %ha⟩
    cases eff <;> first | contradiction | (dsimp only [LLBCSharp.IrisWP.funSpecPostNested]; iintro H; iexact H)

/-- Convenience `_of_mem` wrapper for `catchUnwindExtern_sound`. -/
theorem catchUnwindExtern_sound_of_mem {hlc : HasLC} (st : Stuckness := .NotStuck)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProgNested Eff)
    {cbSig : LLBC.FunSig} {cbFd : LLBCSharp.FunDecl} {envVar : LLBC.Var} {τ_Env : LLBC.Ty}
    (cb_sem : LLBCSharp.FnSem Eff) (name : String := "catch_unwind")
    (hnd_ext : (lp.externFuns.map (·.sig.name)).Nodup)
    (hmem : catchUnwindExtern cbSig cb_sem name ∈ lp.externFuns)
    (hcb_fd : lp.toSymbolicProg.findFun? cbSig.name = some cbFd)
    (hcb_stub : eraseFunDeclBody cbFd = ExternFunNested.stubOfSig cbSig := by rfl)
    (hcb_sem : lp.fnEnv cbSig.name = some cb_sem)
    (hparams : cbSig.params = [(envVar, τ_Env)] := by rfl)
    (hnd_reg : cbSig.regions.Nodup := by decide)
    (hret_ok : CatchUnwindRetOk (LLBCSharp.toSymbolicTy cbSig.retTy) = Bool.true := by decide) :
    ExternFnBodySoundNested st MSpecs lp (catchUnwindExtern cbSig cb_sem name) :=
  catchUnwindExtern_sound st MSpecs lp cb_sem name hcb_fd hcb_stub hcb_sem
    (lp.fnEnv_extern hnd_ext hmem) hparams hnd_reg hret_ok

/-! ## Section 3: Polymorphic `GFunSig` Companions (`noUnwind := Bool.true`) & Lowering Equalities -/

section GenericSigs

open LeanDev.LLBCSharp.Generic

/-- Polymorphic `GFunSig` for `fn abort<R: NoBorrows>() -> R` (`noUnwind := Bool.true`). -/
def gAbortSig (name : String := "abort") : GFunSig :=
  { name := name, tyParams := [{ id := 0, noBorrows := true }], regions := [],
    params := [], retTy := .tvar 0, emitBack := false, noUnwind := Bool.true }

/-- Monomorphic `GFunSig` for `fn abort() -> ()` (`noUnwind := Bool.true`). -/
def gAbortUnitSig (name : String := "abort") : GFunSig :=
  { name := name, tyParams := [], regions := [], params := [], retTy := .unit,
    emitBack := false, noUnwind := Bool.true }

/-- Polymorphic `GFunSig` for `fn catch_unwind<Env, R: NoBorrows>(env: Env) -> Result<R, ()>`
    (`regions := []`, `noUnwind := Bool.true`) for open type-variable environments `env: T`. -/
def gCatchUnwindSig (name : String := "catch_unwind") : GFunSig :=
  { name := name, tyParams := [{ id := 0 }, { id := 1, noBorrows := true }], regions := [],
    params := [("env", .tvar 0)], retTy := .sum (.tvar 1) .unit, emitBack := false, noUnwind := Bool.true }

/-- Polymorphic `GFunSig` for `fn catch_unwind2<E1, E2, R: NoBorrows>(env: (E1, E2)) -> Result<R, ()>`
    (`regions := []`, `noUnwind := Bool.true`) for multi-region pair environments `(E1, E2)`. -/
def gCatchUnwind2Sig (name : String := "catch_unwind2") : GFunSig :=
  { name := name, tyParams := [{ id := 0 }, { id := 1 }, { id := 2, noBorrows := true }], regions := [],
    params := [("env", .pair (.tvar 0) (.tvar 1))], retTy := .sum (.tvar 2) .unit,
    emitBack := false, noUnwind := Bool.true }

/-- Polymorphic `GFunSig` for `fn catch_unwind_mut<'0, T, R: NoBorrows>(env: &'0 mut T) -> Result<R, ()>`
    (`regions := [0]`, `noUnwind := Bool.true`, mirroring `gMemSwapSig`) for generic callers passing
    `&'a mut T` with an explicit caller region `'a ∈ gfd.regions`. -/
def gCatchUnwindMutSig (name : String := "catch_unwind_mut") : GFunSig :=
  { name := name, tyParams := [{ id := 0 }, { id := 1, noBorrows := true }], regions := [0],
    params := [("env", .refMut 0 (.tvar 0))], retTy := .sum (.tvar 1) .unit,
    emitBack := false, noUnwind := Bool.true }

@[simp] theorem gAbortSig_noUnwind (name : String) : (gAbortSig name).noUnwind = Bool.true := rfl
@[simp] theorem gAbortUnitSig_noUnwind (name : String) : (gAbortUnitSig name).noUnwind = Bool.true := rfl
@[simp] theorem gCatchUnwindSig_noUnwind (name : String) : (gCatchUnwindSig name).noUnwind = Bool.true := rfl
@[simp] theorem gCatchUnwind2Sig_noUnwind (name : String) : (gCatchUnwind2Sig name).noUnwind = Bool.true := rfl
@[simp] theorem gCatchUnwindMutSig_noUnwind (name : String) : (gCatchUnwindMutSig name).noUnwind = Bool.true := rfl

private theorem nonStaticRegions_toSymbolicTy_nil_of_hasBorrows_false {τ : LLBC.Ty}
    (hnb : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false) :
    (LLBCSharp.toSymbolicTy τ).nonStaticRegions = [] := by
  simp [LLBCSharp.Ty.nonStaticRegions, allRegions_eq_nil_of_hasBorrows_false hnb]

theorem substGFunSig_gAbortUnitSig_eq (θ : TySubst) (name : String := "abort") :
    substGFunSig θ (gAbortUnitSig name) = abortSig .unit name := rfl

theorem substGFunSig_gAbortSig_eq (θ : TySubst) (name : String := "abort")
    (hnb : (LLBCSharp.toSymbolicTy (θ 0)).hasBorrows = Bool.false := by decide) :
    substGFunSig θ (gAbortSig name) = abortSig (θ 0) name := by
  have hns := nonStaticRegions_toSymbolicTy_nil_of_hasBorrows_false hnb
  simp [substGFunSig, gAbortSig, instRegions, instOutlives, dedupRegionsAux, hns, substGTy, abortSig]

theorem substGFunSig_gCatchUnwindSig_eq (θ : TySubst) (cbName : String)
    (name : String := "catch_unwind")
    (hnb_r : (LLBCSharp.toSymbolicTy (θ 1)).hasBorrows = Bool.false := by decide) :
    substGFunSig θ (gCatchUnwindSig name) = catchUnwindSig
      { name := cbName, regions := (LLBCSharp.toSymbolicTy (θ 0)).nonStaticRegions.eraseDups,
        params := [("env", θ 0)], retTy := θ 1, emitBack := false, outlives := [] } name := by
  have hns := nonStaticRegions_toSymbolicTy_nil_of_hasBorrows_false hnb_r
  simp [substGFunSig, gCatchUnwindSig, instRegions, instOutlives, hns,
    dedupRegionsAux_nil_eq_eraseDups, substGTy, catchUnwindSig]

theorem substGFunSig_gCatchUnwind2Sig_eq (θ : TySubst) (cbName : String)
    (name : String := "catch_unwind2")
    (hnb_r : (LLBCSharp.toSymbolicTy (θ 2)).hasBorrows = Bool.false := by decide) :
    substGFunSig θ (gCatchUnwind2Sig name) = catchUnwindSig
      { name := cbName,
        regions := ((LLBCSharp.toSymbolicTy (θ 0)).nonStaticRegions ++
          (LLBCSharp.toSymbolicTy (θ 1)).nonStaticRegions).eraseDups,
        params := [("env", .pair (θ 0) (θ 1))], retTy := θ 2, emitBack := false, outlives := [] } name := by
  have hns := nonStaticRegions_toSymbolicTy_nil_of_hasBorrows_false hnb_r
  simp [substGFunSig, gCatchUnwind2Sig, instRegions, instOutlives, hns,
    dedupRegionsAux_nil_eq_eraseDups, substGTy, catchUnwindSig]

theorem substGFunSig_gCatchUnwindMutSig_eq (θ : TySubst) (cbName : String)
    (name : String := "catch_unwind_mut")
    (hnb_r : (LLBCSharp.toSymbolicTy (θ 1)).hasBorrows = Bool.false := by decide) :
    substGFunSig θ (gCatchUnwindMutSig name) = catchUnwindSig
      { name := cbName,
        regions := 0 :: dedupRegionsAux [0] (LLBCSharp.toSymbolicTy (θ 0)).nonStaticRegions,
        params := [("env", .refMut 0 (θ 0))], retTy := θ 1, emitBack := false, outlives := [] } name := by
  have hns := nonStaticRegions_toSymbolicTy_nil_of_hasBorrows_false hnb_r
  simp [substGFunSig, gCatchUnwindMutSig, instRegions, instOutlives, hns, substGTy, catchUnwindSig]

theorem substGFunSig_gCatchUnwindMutSig_noBorrows_eq (θ : TySubst) (cbName : String)
    (name : String := "catch_unwind_mut")
    (hnb_t : (LLBCSharp.toSymbolicTy (θ 0)).hasBorrows = Bool.false := by decide)
    (hnb_r : (LLBCSharp.toSymbolicTy (θ 1)).hasBorrows = Bool.false := by decide) :
    substGFunSig θ (gCatchUnwindMutSig name) = catchUnwindSig
      { name := cbName, regions := [0], params := [("env", .refMut 0 (θ 0))],
        retTy := θ 1, emitBack := false, outlives := [] } name := by
  rw [substGFunSig_gCatchUnwindMutSig_eq θ cbName name hnb_r,
    nonStaticRegions_toSymbolicTy_nil_of_hasBorrows_false hnb_t]; rfl

end GenericSigs

/-! ## Section 4: High-Level `ITree.Iris` WP Evaluation Helpers for Regime A (`catchUnwindSem`) & `wrapFnToSem*` -/

theorem wpWithFail_catchUnwindSem_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (cb_sem : LLBCSharp.FnSem Eff) (argVals : List DataVal)
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (catchUnwindSem cb_sem argVals) Ψ =
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (cb_sem argVals)
      (fun
        | .inl (dv_ret, okBacks) => iprop(|={M}=> Ψ (.inl (.inl dv_ret, okBacks)))
        | .inr panicBacks        => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), panicBacks)))) := by
  dsimp only [catchUnwindSem]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  congr 1
  funext out
  cases out with
  | inl p => rcases p with ⟨_, _⟩; exact LeanDev.ITree.Iris.wpWithFail_ret _ _
  | inr _ => exact LeanDev.ITree.Iris.wpWithFail_ret _ _

theorem wpWithFail_catchUnwindSem {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (cb_sem : LLBCSharp.FnSem Eff) (argVals : List DataVal)
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (cb_sem argVals)
      (fun
        | .inl (dv_ret, okBacks) => iprop(|={M}=> Ψ (.inl (.inl dv_ret, okBacks)))
        | .inr panicBacks        => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), panicBacks)))) ⊢
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (catchUnwindSem cb_sem argVals) Ψ := by
  rw [wpWithFail_catchUnwindSem_eq]

theorem wpWith_catchUnwindSem {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_panic : IProp GF)
    (cb_sem : LLBCSharp.FnSem Eff) (argVals : List DataVal)
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic (cb_sem argVals)
      (fun
        | .inl (dv_ret, okBacks) => iprop(|={M}=> Ψ (.inl (.inl dv_ret, okBacks)))
        | .inr panicBacks        => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), panicBacks)))) ⊢
    LeanDev.ITree.Iris.wpWith MSpecs M Φ_panic (catchUnwindSem cb_sem argVals) Ψ :=
  wpWithFail_catchUnwindSem MSpecs M (.unwindOnly Φ_panic) cb_sem argVals Ψ

theorem wp_catchUnwindSem {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (cb_sem : LLBCSharp.FnSem Eff) (argVals : List DataVal)
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wp MSpecs M (cb_sem argVals)
      (fun
        | .inl (dv_ret, okBacks) => iprop(|={M}=> Ψ (.inl (.inl dv_ret, okBacks)))
        | .inr panicBacks        => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), panicBacks)))) ⊢
    LeanDev.ITree.Iris.wp MSpecs M (catchUnwindSem cb_sem argVals) Ψ :=
  wpWithFail_catchUnwindSem MSpecs M .none cb_sem argVals Ψ

/-- Direct `wpWithFail` evaluation for `catchUnwindSem (wrapFnToSem fd f_lean)` on Tier-1/2
    non-mutable callbacks (`fd.hasNonStaticMutSignature = Bool.false`): routes `f_lean args`'s
    `.unwind` effect to `|={M}=> Ψ (.inl (.inr (.lit .unit), []))` and normal return `res` to
    `|={M}=> Ψ (.inl (.inl (wrapReturnData fd res).1, (wrapReturnData fd res).2))`. -/
theorem wpWithFail_catchUnwindSem_wrapFnToSem_noMut_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (fd : LLBCSharp.FunDecl) (f_lean : LLBCSharp.FnLean Eff fd)
    (args : LLBCSharp.EraseTuple (fd.params.map Prod.snd))
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF)
    (hnoMut : fd.hasNonStaticMutSignature = Bool.false := by decide) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (catchUnwindSem (LLBCSharp.wrapFnToSem fd f_lean)
        (LLBCSharp.toDataTuple (fd.params.map Prod.snd) args)) Ψ =
    LeanDev.ITree.Iris.wpWithFail MSpecs M
      ⟨iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), []))), Φ_fail.onAbort⟩
      (f_lean args)
      (fun res => iprop(|={M}=> Ψ (.inl (.inl (LLBCSharp.wrapReturnData fd res).1,
        (LLBCSharp.wrapReturnData fd res).2)))) := by
  rw [wpWithFail_catchUnwindSem_eq, LLBCSharp.wrapFnToSem_toDataTuple]
  simp only [hnoMut, Bool.false_eq_true, ↓reduceIte]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  rw [LeanDev.ITree.Iris.wpWithFail_catchUnwind_eq]
  dsimp only
  have hu : LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (.ret (Sum.inr [] : LLBCSharp.FnOutcome Eff))
      (fun
        | .inl (dv_ret, okBacks) => iprop(|={M}=> Ψ (.inl (.inl dv_ret, okBacks)))
        | .inr panicBacks        => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), panicBacks)))) =
      iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), []))) := by
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]
  have hr : (fun r => LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (.ret (Sum.inl (LLBCSharp.wrapReturnData fd r) : LLBCSharp.FnOutcome Eff))
      (fun
        | .inl (dv_ret, okBacks) => iprop(|={M}=> Ψ (.inl (.inl dv_ret, okBacks)))
        | .inr panicBacks        => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), panicBacks))))) =
      (fun res => iprop(|={M}=> Ψ (.inl (.inl (LLBCSharp.wrapReturnData fd res).1,
        (LLBCSharp.wrapReturnData fd res).2)))) := by
    funext r
    rcases hw : LLBCSharp.wrapReturnData fd r with ⟨dv, bs⟩
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]
  erw [hu, hr]

/-- Direct `wpWithFail` evaluation for `catchUnwindSem (wrapFnToSemNested fd f_lean)` on Tier-1/2
    Stage 1b non-mutable callbacks (`fd.hasNonStaticMutSignature = Bool.false`). -/
theorem wpWithFail_catchUnwindSem_wrapFnToSemNested_noMut_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (fd : LLBCSharp.FunDecl) (f_lean : LLBCSharp.FnLeanNested Eff fd)
    (args : LLBCSharp.EraseTuple (fd.params.map Prod.snd))
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF)
    (hnoMut : fd.hasNonStaticMutSignature = Bool.false := by decide) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (catchUnwindSem (LLBCSharp.wrapFnToSemNested fd f_lean)
        (LLBCSharp.toDataTuple (fd.params.map Prod.snd) args)) Ψ =
    LeanDev.ITree.Iris.wpWithFail MSpecs M
      ⟨iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), []))), Φ_fail.onAbort⟩
      (f_lean args)
      (fun res => iprop(|={M}=> Ψ (.inl (.inl (LLBCSharp.wrapReturnDataNested fd res).1,
        (LLBCSharp.wrapReturnDataNested fd res).2)))) := by
  rw [wpWithFail_catchUnwindSem_eq, LLBCSharp.wrapFnToSemNested_toDataTuple]
  simp only [hnoMut, Bool.false_eq_true, ↓reduceIte]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  rw [LeanDev.ITree.Iris.wpWithFail_catchUnwind_eq]
  dsimp only
  have hu : LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (.ret (Sum.inr [] : LLBCSharp.FnOutcome Eff))
      (fun
        | .inl (dv_ret, okBacks) => iprop(|={M}=> Ψ (.inl (.inl dv_ret, okBacks)))
        | .inr panicBacks        => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), panicBacks)))) =
      iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), []))) := by
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]
  have hr : (fun r => LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (.ret (Sum.inl (LLBCSharp.wrapReturnDataNested fd r) : LLBCSharp.FnOutcome Eff))
      (fun
        | .inl (dv_ret, okBacks) => iprop(|={M}=> Ψ (.inl (.inl dv_ret, okBacks)))
        | .inr panicBacks        => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), panicBacks))))) =
      (fun res => iprop(|={M}=> Ψ (.inl (.inl (LLBCSharp.wrapReturnDataNested fd res).1,
        (LLBCSharp.wrapReturnDataNested fd res).2)))) := by
    funext r
    rcases hw : LLBCSharp.wrapReturnDataNested fd r with ⟨dv, bs⟩
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]
  erw [hu, hr]

/-- Direct `wpWithFail` evaluation for `catchUnwindSem (wrapFnToSemDag fd f_lean)` on Tier-1/2
    non-mutable callbacks (`fd.hasNonStaticMutSignature = Bool.false`). -/
theorem wpWithFail_catchUnwindSem_wrapFnToSemDag_noMut_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (fd : LLBCSharp.FunDecl) (f_lean : LLBCSharp.FnLeanDag Eff fd)
    (args : LLBCSharp.EraseTuple (fd.params.map Prod.snd))
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF)
    (hnoMut : fd.hasNonStaticMutSignature = Bool.false := by decide) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (catchUnwindSem (LLBCSharp.wrapFnToSemDag fd f_lean)
        (LLBCSharp.toDataTuple (fd.params.map Prod.snd) args)) Ψ =
    LeanDev.ITree.Iris.wpWithFail MSpecs M
      ⟨iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), []))), Φ_fail.onAbort⟩
      (f_lean args)
      (fun res => iprop(|={M}=> Ψ (.inl (.inl (LLBCSharp.wrapReturnDataDag fd res).1,
        (LLBCSharp.wrapReturnDataDag fd res).2)))) := by
  rw [wpWithFail_catchUnwindSem_eq, LLBCSharp.wrapFnToSemDag_toDataTuple]
  simp only [hnoMut, Bool.false_eq_true, ↓reduceIte]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  rw [LeanDev.ITree.Iris.wpWithFail_catchUnwind_eq]
  dsimp only
  have hu : LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (.ret (Sum.inr [] : LLBCSharp.FnOutcome Eff))
      (fun
        | .inl (dv_ret, okBacks) => iprop(|={M}=> Ψ (.inl (.inl dv_ret, okBacks)))
        | .inr panicBacks        => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), panicBacks)))) =
      iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), []))) := by
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]
  have hr : (fun r => LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (.ret (Sum.inl (LLBCSharp.wrapReturnDataDag fd r) : LLBCSharp.FnOutcome Eff))
      (fun
        | .inl (dv_ret, okBacks) => iprop(|={M}=> Ψ (.inl (.inl dv_ret, okBacks)))
        | .inr panicBacks        => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit), panicBacks))))) =
      (fun res => iprop(|={M}=> Ψ (.inl (.inl (LLBCSharp.wrapReturnDataDag fd res).1,
        (LLBCSharp.wrapReturnDataDag fd res).2)))) := by
    funext r
    rcases hw : LLBCSharp.wrapReturnDataDag fd r with ⟨dv, bs⟩
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]
  erw [hu, hr]

/-- Direct `wpWithFail` evaluation for `catchUnwindSem (wrapFnToSemPanic fd f_lean)` (Tier-3 Stage 1a). -/
theorem wpWithFail_catchUnwindSem_wrapFnToSemPanic_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (fd : LLBCSharp.FunDecl) (f_lean : LLBCSharp.FnLeanPanic Eff fd)
    (args : LLBCSharp.EraseTuple (fd.params.map Prod.snd))
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (catchUnwindSem (LLBCSharp.wrapFnToSemPanic fd f_lean)
        (LLBCSharp.toDataTuple (fd.params.map Prod.snd) args)) Ψ =
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (f_lean args)
      (fun
        | .inl res => iprop(|={M}=> Ψ (.inl (.inl (LLBCSharp.wrapReturnData fd res).1,
            (LLBCSharp.wrapReturnData fd res).2)))
        | .inr pbs => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit),
            LLBCSharp.wrapPanicReturnData fd pbs)))) := by
  rw [wpWithFail_catchUnwindSem_eq, LLBCSharp.wrapFnToSemPanic_toDataTuple]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  congr 1; funext out
  cases out with
  | inl res =>
    rcases hw : LLBCSharp.wrapReturnData fd res with ⟨dv, bs⟩
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]
  | inr pbs =>
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]

/-- Direct `wpWithFail` evaluation for `catchUnwindSem (wrapFnToSemPanicNested fd f_lean)` (Tier-3 Stage 1b). -/
theorem wpWithFail_catchUnwindSem_wrapFnToSemPanicNested_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (fd : LLBCSharp.FunDecl) (f_lean : LLBCSharp.FnLeanPanicNested Eff fd)
    (args : LLBCSharp.EraseTuple (fd.params.map Prod.snd))
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (catchUnwindSem (LLBCSharp.wrapFnToSemPanicNested fd f_lean)
        (LLBCSharp.toDataTuple (fd.params.map Prod.snd) args)) Ψ =
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (f_lean args)
      (fun
        | .inl res => iprop(|={M}=> Ψ (.inl (.inl (LLBCSharp.wrapReturnDataNested fd res).1,
            (LLBCSharp.wrapReturnDataNested fd res).2)))
        | .inr pbs => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit),
            LLBCSharp.wrapPanicReturnDataNested fd pbs)))) := by
  rw [wpWithFail_catchUnwindSem_eq, LLBCSharp.wrapFnToSemPanicNested_toDataTuple]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  congr 1; funext out
  cases out with
  | inl res =>
    rcases hw : LLBCSharp.wrapReturnDataNested fd res with ⟨dv, bs⟩
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]
  | inr pbs =>
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]

/-- Direct `wpWithFail` evaluation for `catchUnwindSem (wrapFnToSemPanicDag fd f_lean)` (Tier-3 Stage 2b DAG). -/
theorem wpWithFail_catchUnwindSem_wrapFnToSemPanicDag_eq {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LeanDev.ITree.Iris.MagicSpecs GF Eff) (M : CoPset)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF)
    (fd : LLBCSharp.FunDecl) (f_lean : LLBCSharp.FnLeanPanicDag Eff fd)
    (args : LLBCSharp.EraseTuple (fd.params.map Prod.snd))
    (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail
      (catchUnwindSem (LLBCSharp.wrapFnToSemPanicDag fd f_lean)
        (LLBCSharp.toDataTuple (fd.params.map Prod.snd) args)) Ψ =
    LeanDev.ITree.Iris.wpWithFail MSpecs M Φ_fail (f_lean args)
      (fun
        | .inl res => iprop(|={M}=> Ψ (.inl (.inl (LLBCSharp.wrapReturnDataDag fd res).1,
            (LLBCSharp.wrapReturnDataDag fd res).2)))
        | .inr pbs => iprop(|={M}=> Ψ (.inl (.inr (.lit .unit),
            LLBCSharp.wrapPanicReturnDataDag fd pbs)))) := by
  rw [wpWithFail_catchUnwindSem_eq, LLBCSharp.wrapFnToSemPanicDag_toDataTuple]
  erw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
  congr 1; funext out
  cases out with
  | inl res =>
    rcases hw : LLBCSharp.wrapReturnDataDag fd res with ⟨dv, bs⟩
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]
  | inr pbs =>
    rw [LeanDev.ITree.Iris.wpWithFail_ret, fupd_idem_eq]

end LeanDev.LLBC.PanicUnwindLib
