import LeanDev.LinkedProg
import LeanDev.LinkedProgNestedLift
import LeanDev.UnsafeAutomation
import LeanDev.UnsafeAutomationProj

/-!
# Type-Parametric Unsafe Dynamic Vector Library `Vec<τ>` (`LeanDev/Examples/Lib/Vec.lean`)

Reusable, genuinely type-parametric low-level `PL` dynamic vector `Vec<τ>` over pure `EmptyE`
(`GF = LLBC.Iris.LLBCS`, zero `SpecE`, zero extra ghost functors):
- **Element model & guard**: `tyModel`, `ValidVecElem` / `validVecElemList`, `elemToModel`,
  `modelToElem`, and `DataVal` / `ModelVal` codecs.
- **Canonical sum normalization & deterministic shared representation**: `OwnCanonValTy`,
  `ShrCanonValTy`, `canonVal`, `ownVal_to_canon`, `mkShrVal`, and `shrValAux`, enabling
  `Fractional` `vecAdtShr` for arbitrary `ValidVecElem τ` (including `.sum` and nested `Vec<Vec<T>>`)
  with zero extra ghost state.
- **Open `SemAdtEntry` & `SemAdtEnv`**: `vecSpec`, `vecSemAdtEntry`, `HasVecAdtEnv`, `vecAdtEnv`,
  `vecAdtEnv_wf`, and `vecAdtEnv_hasVecAdtEnv`.
- **7 Parametric Externs (`name : String`-customizable)**: `vecNewExternOf`, `vecLenExternOf`,
  `vecPushExternOf`, `vecPopExternOf`, `vecIndexExternOf`, `vecIndexMutExternOf`, `vecFreeExternOf`,
  their `WellFormed` proofs, and low-level `PL` body WPs.
-/

namespace LeanDev.LLBC.VecLib

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Element Model (`tyModel`), Guard (`ValidVecElem`), & Bijections -/

section ElementModel

/-- Logical `ModelTy` corresponding to an `LLBC.Ty` element inside `Vec<τ>`. -/
@[reducible] def tyModel : LLBC.Ty → LLBC.ModelTy
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair a b => .prod (tyModel a) (tyModel b)
  | .sum a b => .sum (tyModel a) (tyModel b)
  | .adt s => s.model
  | _ => .unit

@[simp] theorem tyModel_bool : tyModel .bool = .bool := rfl
@[simp] theorem tyModel_int : tyModel .int = .int := rfl
@[simp] theorem tyModel_unit : tyModel .unit = .unit := rfl
@[simp] theorem tyModel_pair (a b : LLBC.Ty) :
    tyModel (.pair a b) = .prod (tyModel a) (tyModel b) := rfl
@[simp] theorem tyModel_sum (a b : LLBC.Ty) :
    tyModel (.sum a b) = .sum (tyModel a) (tyModel b) := rfl
@[simp] theorem tyModel_adt (s : LLBC.AdtSpec) : tyModel (.adt s) = s.model := rfl

mutual
/-- Guard on `LLBC.TyList` requiring all type arguments to satisfy `ValidVecElem`. -/
def validVecElemList : LLBC.TyList → Bool
  | .nil => Bool.true
  | .cons τ τs => ValidVecElem τ && validVecElemList τs

/-- Helper guard on `LLBC.AdtSpec` for `ValidVecElem`: region-free, valid type arguments,
    and `Freeze + Send + Sync`. -/
def validVecElemAdt : LLBC.AdtSpec → Bool
  | .mk _ args _ _ flags rs _ =>
    rs.isEmpty && validVecElemList args && flags.isFreeze && flags.isSend && flags.isSync

/-- Guard characterizing borrow-free, `Freeze + Send + Sync` element types supported by `Vec<τ>`. -/
def ValidVecElem : LLBC.Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => ValidVecElem τ₀ && ValidVecElem τ₁
  | .adt s => validVecElemAdt s
  | .ref _ _ | .refMut _ _ | .rawPtr _ | .unsafeCell _ => Bool.false
end

@[simp] theorem validVecElemList_nil : validVecElemList .nil = Bool.true := rfl
@[simp] theorem validVecElemList_cons (τ : LLBC.Ty) (τs : LLBC.TyList) :
    validVecElemList (.cons τ τs) = (ValidVecElem τ && validVecElemList τs) := rfl

@[simp] theorem ValidVecElem_bool : ValidVecElem .bool = Bool.true := rfl
@[simp] theorem ValidVecElem_int : ValidVecElem .int = Bool.true := rfl
@[simp] theorem ValidVecElem_unit : ValidVecElem .unit = Bool.true := rfl
@[simp] theorem ValidVecElem_pair (τ₀ τ₁ : LLBC.Ty) :
    ValidVecElem (.pair τ₀ τ₁) = (ValidVecElem τ₀ && ValidVecElem τ₁) := rfl
@[simp] theorem ValidVecElem_sum (τ₀ τ₁ : LLBC.Ty) :
    ValidVecElem (.sum τ₀ τ₁) = (ValidVecElem τ₀ && ValidVecElem τ₁) := rfl
@[simp] theorem ValidVecElem_ref (ρ : LLBC.RegionVar) (τ : LLBC.Ty) :
    ValidVecElem (.ref ρ τ) = Bool.false := rfl
@[simp] theorem ValidVecElem_refMut (ρ : LLBC.RegionVar) (τ : LLBC.Ty) :
    ValidVecElem (.refMut ρ τ) = Bool.false := rfl
@[simp] theorem ValidVecElem_rawPtr (τ : LLBC.Ty) :
    ValidVecElem (.rawPtr τ) = Bool.false := rfl
@[simp] theorem ValidVecElem_unsafeCell (τ : LLBC.Ty) :
    ValidVecElem (.unsafeCell τ) = Bool.false := rfl

@[simp] theorem ValidVecElem_adt (s : LLBC.AdtSpec) :
    ValidVecElem (.adt s) =
      (s.regionArgs.isEmpty && validVecElemList s.typeArgs &&
        s.flags.isFreeze && s.flags.isSend && s.flags.isSync) := by
  cases s; rfl

mutual
theorem validVecElemList_hasBorrows_false :
    ∀ {τs : LLBC.TyList}, validVecElemList τs = Bool.true → τs.hasBorrows = Bool.false
  | .nil, _ => rfl
  | .cons τ τs, h => by
    simp only [validVecElemList, Bool.and_eq_true] at h
    simp [LLBC.TyList.hasBorrows, ValidVecElem.hasBorrows_false h.1,
      validVecElemList_hasBorrows_false h.2]

theorem validVecElemAdt_hasBorrows_false :
    ∀ {s : LLBC.AdtSpec}, validVecElemAdt s = Bool.true → s.hasBorrows = Bool.false
  | .mk _ args _ _ flags rs _, h => by
    simp only [validVecElemAdt, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨hrs, hargs⟩, _⟩, _⟩, _⟩
    simp [LLBC.AdtSpec.hasBorrows, hrs, validVecElemList_hasBorrows_false hargs]

theorem ValidVecElem.hasBorrows_false :
    ∀ {τ : LLBC.Ty}, ValidVecElem τ = Bool.true → τ.hasBorrows = Bool.false
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [ValidVecElem, Bool.and_eq_true] at h
    simp [LLBC.Ty.hasBorrows, ValidVecElem.hasBorrows_false h.1, ValidVecElem.hasBorrows_false h.2]
  | .sum τ₀ τ₁, h => by
    simp only [ValidVecElem, Bool.and_eq_true] at h
    simp [LLBC.Ty.hasBorrows, ValidVecElem.hasBorrows_false h.1, ValidVecElem.hasBorrows_false h.2]
  | .adt s, h => validVecElemAdt_hasBorrows_false h
  | .ref _ _, h | .refMut _ _, h | .rawPtr _, h | .unsafeCell _, h => by cases h
end

theorem ValidVecElem.hasBorrows_toSymbolicTy {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true) :
    (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false := by
  rw [UnsafeAutomation.hasBorrows_toSymbolicTy]
  exact ValidVecElem.hasBorrows_false hτ

theorem ValidVecElem.isFreeze {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true) :
    τ.isFreeze = Bool.true := by
  induction τ with
  | bool | int | unit => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValidVecElem_pair, Bool.and_eq_true] at hτ
    simp [LLBC.Ty.isFreeze, ih₀ hτ.1, ih₁ hτ.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValidVecElem_sum, Bool.and_eq_true] at hτ
    simp [LLBC.Ty.isFreeze, ih₀ hτ.1, ih₁ hτ.2]
  | adt s =>
    simp only [ValidVecElem_adt, Bool.and_eq_true] at hτ
    exact hτ.1.1.2
  | ref _ _ | refMut _ _ | rawPtr _ | unsafeCell _ => cases hτ

theorem ValidVecElem.isSend {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true) :
    τ.isSend = Bool.true := by
  induction τ with
  | bool | int | unit => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValidVecElem_pair, Bool.and_eq_true] at hτ
    simp [LLBC.Ty.isSend, ih₀ hτ.1, ih₁ hτ.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValidVecElem_sum, Bool.and_eq_true] at hτ
    simp [LLBC.Ty.isSend, ih₀ hτ.1, ih₁ hτ.2]
  | adt s =>
    simp only [ValidVecElem_adt, Bool.and_eq_true] at hτ
    exact hτ.1.2
  | ref _ _ | refMut _ _ | rawPtr _ | unsafeCell _ => cases hτ

theorem ValidVecElem.isSync {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true) :
    τ.isSync = Bool.true := by
  induction τ with
  | bool | int | unit => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValidVecElem_pair, Bool.and_eq_true] at hτ
    simp [LLBC.Ty.isSync, ih₀ hτ.1, ih₁ hτ.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValidVecElem_sum, Bool.and_eq_true] at hτ
    simp [LLBC.Ty.isSync, ih₀ hτ.1, ih₁ hτ.2]
  | adt s =>
    simp only [ValidVecElem_adt, Bool.and_eq_true] at hτ
    exact hτ.2
  | ref _ _ | refMut _ _ | rawPtr _ | unsafeCell _ => cases hτ

/-- Total structural conversion from `eraseTy (toSymbolicTy τ)` to `(tyModel τ).LeanTy`. -/
def elemToModel : (τ : LLBC.Ty) → LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) → (tyModel τ).LeanTy
  | .bool, b => b
  | .int, n => n
  | .unit, _ => ()
  | .pair τ₀ τ₁, (x₀, x₁) => (elemToModel τ₀ x₀, elemToModel τ₁ x₁)
  | .sum τ₀ _, .inl x₀ => .inl (elemToModel τ₀ x₀)
  | .sum _ τ₁, .inr x₁ => .inr (elemToModel τ₁ x₁)
  | .adt _, x => x
  | .ref _ _, _ | .refMut _ _, _ | .rawPtr _, _ | .unsafeCell _, _ => ()

/-- Total structural conversion from `(tyModel τ).LeanTy` to `eraseTy (toSymbolicTy τ)`. -/
def modelToElem : (τ : LLBC.Ty) → (tyModel τ).LeanTy → LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)
  | .bool, b => b
  | .int, n => n
  | .unit, _ => ()
  | .pair τ₀ τ₁, (x₀, x₁) => (modelToElem τ₀ x₀, modelToElem τ₁ x₁)
  | .sum τ₀ _, .inl x₀ => .inl (modelToElem τ₀ x₀)
  | .sum _ τ₁, .inr x₁ => .inr (modelToElem τ₁ x₁)
  | .adt _, x => x
  | .ref ρ τ, _ => LLBCSharp.defaultEraseVal (LLBCSharp.toSymbolicTy (.ref ρ τ))
  | .refMut ρ τ, _ => LLBCSharp.defaultEraseVal (LLBCSharp.toSymbolicTy (.refMut ρ τ))
  | .rawPtr τ, _ => LLBCSharp.defaultEraseVal (LLBCSharp.toSymbolicTy (.rawPtr τ))
  | .unsafeCell τ, _ => LLBCSharp.defaultEraseVal (LLBCSharp.toSymbolicTy (.unsafeCell τ))

@[simp]
theorem elemToModel_modelToElem (τ : LLBC.Ty) (x : (tyModel τ).LeanTy) :
    elemToModel τ (modelToElem τ x) = x := by
  induction τ with
  | bool | int | adt _ => rfl
  | unit | ref _ _ | refMut _ _ | rawPtr _ | unsafeCell _ => cases x; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp [modelToElem, elemToModel, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp [modelToElem, elemToModel, ih₀ x₀]
    | inr x₁ => simp [modelToElem, elemToModel, ih₁ x₁]

@[simp]
theorem modelToElem_elemToModel {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)) :
    modelToElem τ (elemToModel τ x) = x := by
  induction τ with
  | bool | int | adt _ => rfl
  | unit => cases x; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValidVecElem_pair, Bool.and_eq_true] at hτ
    rcases x with ⟨x₀, x₁⟩
    dsimp only [elemToModel, modelToElem]
    rw [ih₀ hτ.1 x₀, ih₁ hτ.2 x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValidVecElem_sum, Bool.and_eq_true] at hτ
    cases x with
    | inl x₀ => dsimp only [elemToModel, modelToElem]; rw [ih₀ hτ.1 x₀]
    | inr x₁ => dsimp only [elemToModel, modelToElem]; rw [ih₁ hτ.2 x₁]
  | ref _ _ | refMut _ _ | rawPtr _ | unsafeCell _ => cases hτ

/-- Convert a `ModelVal` of shape `tyModel τ` directly into its `LLBCSharp.DataVal`. -/
def modelValToElemDataVal : LLBC.Ty → LLBC.ModelVal → LLBCSharp.DataVal
  | .bool, .bool b => .lit (.bool b)
  | .int, .int n => .lit (.int n)
  | .unit, .unit => .lit .unit
  | .pair τ₀ τ₁, .prod a b => .pair (modelValToElemDataVal τ₀ a) (modelValToElemDataVal τ₁ b)
  | .sum τ₀ _, .inl a => .inl (modelValToElemDataVal τ₀ a)
  | .sum _ τ₁, .inr b => .inr (modelValToElemDataVal τ₁ b)
  | .adt s, mv => .adt s.name mv
  | _, _ => .lit .unit

/-- Convert an `LLBCSharp.DataVal` of type `τ` into its `ModelVal` of shape `tyModel τ`. -/
def elemDataValToModelVal : LLBC.Ty → LLBCSharp.DataVal → LLBC.ModelVal
  | .bool, .lit (.bool b) => .bool b
  | .int, .lit (.int n) => .int n
  | .unit, .lit .unit => .unit
  | .pair τ₀ τ₁, .pair v₀ v₁ => .prod (elemDataValToModelVal τ₀ v₀) (elemDataValToModelVal τ₁ v₁)
  | .sum τ₀ _, .inl v₀ => .inl (elemDataValToModelVal τ₀ v₀)
  | .sum _ τ₁, .inr v₁ => .inr (elemDataValToModelVal τ₁ v₁)
  | .adt _, .adt _ mv => mv
  | _, _ => .unit

@[simp]
theorem modelValToElemDataVal_toModelVal {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (x : (tyModel τ).LeanTy) :
    modelValToElemDataVal τ (LLBC.toModelVal (tyModel τ) x) =
      LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) (modelToElem τ x) := by
  induction τ with
  | bool | int | unit | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValidVecElem_pair, Bool.and_eq_true] at hτ
    rcases x with ⟨x₀, x₁⟩
    simp [LLBC.toModelVal, modelValToElemDataVal, LLBCSharp.toSymbolicTy,
      LLBCSharp.toDataVal, modelToElem, ih₀ hτ.1 x₀, ih₁ hτ.2 x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [ValidVecElem_sum, Bool.and_eq_true] at hτ
    cases x with
    | inl x₀ =>
      simp [LLBC.toModelVal, modelValToElemDataVal, LLBCSharp.toSymbolicTy,
        LLBCSharp.toDataVal, modelToElem, ih₀ hτ.1 x₀]
    | inr x₁ =>
      simp [LLBC.toModelVal, modelValToElemDataVal, LLBCSharp.toSymbolicTy,
        LLBCSharp.toDataVal, modelToElem, ih₁ hτ.2 x₁]
  | ref _ _ | refMut _ _ | rawPtr _ | unsafeCell _ => cases hτ

@[simp]
theorem elemDataValToModelVal_toDataVal (τ : LLBC.Ty)
    (y : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)) :
    elemDataValToModelVal τ (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) y) =
      LLBC.toModelVal (tyModel τ) (elemToModel τ y) := by
  induction τ with
  | bool | int | unit | adt _ | ref _ _ | refMut _ _ | rawPtr _ | unsafeCell _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases y with ⟨y₀, y₁⟩
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal, elemDataValToModelVal,
      LLBC.toModelVal, elemToModel, ih₀ y₀, ih₁ y₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases y with
    | inl y₀ =>
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal, elemDataValToModelVal,
        LLBC.toModelVal, elemToModel, ih₀ y₀]
    | inr y₁ =>
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal, elemDataValToModelVal,
        LLBC.toModelVal, elemToModel, ih₁ y₁]

/-- Canonical `DataVal` encoding of a model element `x : (tyModel τ).LeanTy`. -/
def elemDataVal (τ : LLBC.Ty) (x : (tyModel τ).LeanTy) : LLBCSharp.DataVal :=
  LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) (modelToElem τ x)

theorem elemDataVal_elemToModel {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (y : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)) :
    elemDataVal τ (elemToModel τ y) = LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ) y := by
  simp [elemDataVal, modelToElem_elemToModel hτ]

theorem elemDataVal_eq_modelValToElemDataVal {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (x : (tyModel τ).LeanTy) :
    elemDataVal τ x = modelValToElemDataVal τ (LLBC.toModelVal (tyModel τ) x) :=
  (modelValToElemDataVal_toModelVal hτ x).symm

/-- Structural bijection between `eraseTy σ` and `eraseDataTy (eraseTyData σ)`
    (used for `EraseBackClosure` input/output conversion on parametric `τ`). -/
def eraseTyToData : (σ : LLBCSharp.Ty) → LLBCSharp.eraseTy σ →
    LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData σ)
  | .bool, b => b
  | .int, n => n
  | .unit, _ => ()
  | .pair τ₀ τ₁, (x₀, x₁) => (eraseTyToData τ₀ x₀, eraseTyToData τ₁ x₁)
  | .sum τ₀ _, .inl x₀ => .inl (eraseTyToData τ₀ x₀)
  | .sum _ τ₁, .inr x₁ => .inr (eraseTyToData τ₁ x₁)
  | .ref _ τ, x => eraseTyToData τ x
  | .refMut _ τ, x => eraseTyToData τ x
  | .rawPtr _, a => a
  | .unsafeCell _, a => a
  | .adt _, a => a

def dataToEraseTy : (σ : LLBCSharp.Ty) →
    LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData σ) → LLBCSharp.eraseTy σ
  | .bool, b => b
  | .int, n => n
  | .unit, _ => ()
  | .pair τ₀ τ₁, (x₀, x₁) => (dataToEraseTy τ₀ x₀, dataToEraseTy τ₁ x₁)
  | .sum τ₀ _, .inl x₀ => .inl (dataToEraseTy τ₀ x₀)
  | .sum _ τ₁, .inr x₁ => .inr (dataToEraseTy τ₁ x₁)
  | .ref _ τ, x => dataToEraseTy τ x
  | .refMut _ τ, x => dataToEraseTy τ x
  | .rawPtr _, a => a
  | .unsafeCell _, a => a
  | .adt _, a => a

@[simp]
theorem toDataVal_dataToEraseTy (σ : LLBCSharp.Ty)
    (x : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData σ)) :
    LLBCSharp.toDataVal σ (dataToEraseTy σ x) =
      LLBCSharp.toDataValD (LLBCSharp.eraseTyData σ) x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp [dataToEraseTy, LLBCSharp.toDataValD, LLBCSharp.toDataVal, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp [dataToEraseTy, LLBCSharp.toDataValD, LLBCSharp.toDataVal, ih₀ x₀]
    | inr x₁ => simp [dataToEraseTy, LLBCSharp.toDataValD, LLBCSharp.toDataVal, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

@[simp]
theorem dataToEraseTy_eraseTyToData (σ : LLBCSharp.Ty) (x : LLBCSharp.eraseTy σ) :
    dataToEraseTy σ (eraseTyToData σ x) = x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩; simp [eraseTyToData, dataToEraseTy, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp [eraseTyToData, dataToEraseTy, ih₀ x₀]
    | inr x₁ => simp [eraseTyToData, dataToEraseTy, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

@[simp]
theorem eraseTyToData_dataToEraseTy (σ : LLBCSharp.Ty)
    (x : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData σ)) :
    eraseTyToData σ (dataToEraseTy σ x) = x := by
  induction σ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp [eraseTyToData, dataToEraseTy, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp [eraseTyToData, dataToEraseTy, ih₀ x₀]
    | inr x₁ => simp [eraseTyToData, dataToEraseTy, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x

theorem eraseDataTy_eq_eraseTy :
    ∀ (σ : LLBCSharp.Ty),
      LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData σ) = LLBCSharp.eraseTy σ
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .adt _ => rfl
  | .ref _ τ | .refMut _ τ => eraseDataTy_eq_eraseTy τ
  | .pair τ₀ τ₁ => by
    dsimp only [LLBCSharp.eraseTyData, LLBCSharp.eraseDataTy, LLBCSharp.eraseTy]
    rw [eraseDataTy_eq_eraseTy τ₀, eraseDataTy_eq_eraseTy τ₁]
  | .sum τ₀ τ₁ => by
    dsimp only [LLBCSharp.eraseTyData, LLBCSharp.eraseDataTy, LLBCSharp.eraseTy]
    rw [eraseDataTy_eq_eraseTy τ₀, eraseDataTy_eq_eraseTy τ₁]

private theorem cast_prod_eq {A A' B B' : Type} (hA : A = A') (hB : B = B')
    (hAB : (A × B) = (A' × B')) (a : A) (b : B) :
    cast hAB (a, b) = (cast hA a, cast hB b) := by
  subst hA hB; rfl

private theorem cast_sum_inl_eq {A A' B B' : Type} (hA : A = A') (hB : B = B')
    (hAB : (A ⊕ B) = (A' ⊕ B')) (a : A) :
    cast hAB (Sum.inl a) = Sum.inl (cast hA a) := by
  subst hA hB; rfl

private theorem cast_sum_inr_eq {A A' B B' : Type} (hA : A = A') (hB : B = B')
    (hAB : (A ⊕ B) = (A' ⊕ B')) (b : B) :
    cast hAB (Sum.inr b) = Sum.inr (cast hB b) := by
  subst hA hB; rfl

theorem cast_eraseDataTy_eq_dataToEraseTy :
    ∀ (σ : LLBCSharp.Ty) (z : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData σ)),
      cast (eraseDataTy_eq_eraseTy σ) z = dataToEraseTy σ z
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .adt _, _ => rfl
  | .ref _ τ, z | .refMut _ τ, z => cast_eraseDataTy_eq_dataToEraseTy τ z
  | .pair τ₀ τ₁, ⟨z₀, z₁⟩ => by
    dsimp only [dataToEraseTy]
    rw [← cast_eraseDataTy_eq_dataToEraseTy τ₀ z₀, ← cast_eraseDataTy_eq_dataToEraseTy τ₁ z₁]
    exact cast_prod_eq (eraseDataTy_eq_eraseTy τ₀) (eraseDataTy_eq_eraseTy τ₁)
      (eraseDataTy_eq_eraseTy (.pair τ₀ τ₁)) z₀ z₁
  | .sum τ₀ τ₁, .inl z₀ => by
    dsimp only [dataToEraseTy]
    rw [← cast_eraseDataTy_eq_dataToEraseTy τ₀ z₀]
    exact cast_sum_inl_eq (eraseDataTy_eq_eraseTy τ₀) (eraseDataTy_eq_eraseTy τ₁)
      (eraseDataTy_eq_eraseTy (.sum τ₀ τ₁)) z₀
  | .sum τ₀ τ₁, .inr z₁ => by
    dsimp only [dataToEraseTy]
    rw [← cast_eraseDataTy_eq_dataToEraseTy τ₁ z₁]
    exact cast_sum_inr_eq (eraseDataTy_eq_eraseTy τ₀) (eraseDataTy_eq_eraseTy τ₁)
      (eraseDataTy_eq_eraseTy (.sum τ₀ τ₁)) z₁

end ElementModel

/-! ## Section 2: Canonical Sum Normalization (`OwnCanonValTy`, `mkShrVal`) -/

section CanonicalValues

/-- Canonical owned plain-value correspondence fixing `.left v₀ τ₁` and `.right v₁ τ₀`
    to use the exact sibling types `τ₁` and `τ₀`. -/
inductive OwnCanonValTy : LLBC.Ty → LLBC.Val → LLBCSharp.DataVal → Prop where
  | bool (b : Bool) : OwnCanonValTy .bool (.lit (.bool b)) (.lit (.bool b))
  | int (n : Int) : OwnCanonValTy .int (.lit (.int n)) (.lit (.int n))
  | unit : OwnCanonValTy .unit (.lit .unit) (.lit .unit)
  | rawPtr (bi off : Nat) (τ : LLBC.Ty) :
      OwnCanonValTy (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off)
  | unsafeCell {τ : LLBC.Ty} {cid : LLBC.CellId} {vs : PL.PLVal}
      (hlen : vs.length = τ.sizeof) :
      OwnCanonValTy (.unsafeCell τ) (.unsafeCell τ cid vs) (.cellId cid)
  | adt {s : LLBC.AdtSpec} {mv ownAux : LLBC.ModelVal} {vs : PL.PLVal}
      (hmv : LLBC.ModelValHasTy mv s.model) (hlen : vs.length = s.sizeof) :
      OwnCanonValTy (.adt s) (.adt s mv ownAux vs) (.adt s.name mv)
  | pair {τ₀ τ₁ : LLBC.Ty} {v₀ v₁ : LLBC.Val} {hv₀ hv₁ : LLBCSharp.DataVal}
      (h₀ : OwnCanonValTy τ₀ v₀ hv₀) (h₁ : OwnCanonValTy τ₁ v₁ hv₁) :
      OwnCanonValTy (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair hv₀ hv₁)
  | left {τ₀ τ₁ : LLBC.Ty} {v₀ : LLBC.Val} {hv₀ : LLBCSharp.DataVal}
      (h₀ : OwnCanonValTy τ₀ v₀ hv₀) :
      OwnCanonValTy (.sum τ₀ τ₁) (.left v₀ τ₁) (.inl hv₀)
  | right {τ₀ τ₁ : LLBC.Ty} {v₁ : LLBC.Val} {hv₁ : LLBCSharp.DataVal}
      (h₁ : OwnCanonValTy τ₁ v₁ hv₁) :
      OwnCanonValTy (.sum τ₀ τ₁) (.right v₁ τ₀) (.inr hv₁)

/-- Canonical shared plain-value correspondence fixing `.left u₀ τ₁` and `.right u₁ τ₀`
    to use the exact sibling types `τ₁` and `τ₀`. -/
inductive ShrCanonValTy : LLBC.Ty → LLBC.Val → LLBCSharp.DataVal → Prop where
  | bool (b : Bool) : ShrCanonValTy .bool (.lit (.bool b)) (.lit (.bool b))
  | int (n : Int) : ShrCanonValTy .int (.lit (.int n)) (.lit (.int n))
  | unit : ShrCanonValTy .unit (.lit .unit) (.lit .unit)
  | rawPtr (bi off : Nat) (τ : LLBC.Ty) :
      ShrCanonValTy (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off)
  | unsafeCell (τ : LLBC.Ty) (cid : LLBC.CellId) (γ_sh : Nat) :
      ShrCanonValTy (.unsafeCell τ) (.unsafeCellShr τ cid γ_sh) (.cellId cid)
  | adt {s : LLBC.AdtSpec} {mv shrAux : LLBC.ModelVal}
      (hmv : LLBC.ModelValHasTy mv s.model) :
      ShrCanonValTy (.adt s) (.adtShr s mv shrAux) (.adt s.name mv)
  | pair {τ₀ τ₁ : LLBC.Ty} {u₀ u₁ : LLBC.Val} {hv₀ hv₁ : LLBCSharp.DataVal}
      (h₀ : ShrCanonValTy τ₀ u₀ hv₀) (h₁ : ShrCanonValTy τ₁ u₁ hv₁) :
      ShrCanonValTy (.pair τ₀ τ₁) (.pair u₀ u₁) (.pair hv₀ hv₁)
  | left {τ₀ τ₁ : LLBC.Ty} {u₀ : LLBC.Val} {hv₀ : LLBCSharp.DataVal}
      (h₀ : ShrCanonValTy τ₀ u₀ hv₀) :
      ShrCanonValTy (.sum τ₀ τ₁) (.left u₀ τ₁) (.inl hv₀)
  | right {τ₀ τ₁ : LLBC.Ty} {u₁ : LLBC.Val} {hv₁ : LLBCSharp.DataVal}
      (h₁ : ShrCanonValTy τ₁ u₁ hv₁) :
      ShrCanonValTy (.sum τ₀ τ₁) (.right u₁ τ₀) (.inr hv₁)

theorem OwnCanonValTy.to_ownPlainValTyLLBC {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (h : OwnCanonValTy τ v hv) : LLBC.OwnPlainValTyLLBC τ v hv := by
  induction h with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | unsafeCell hlen => exact .unsafeCell hlen
  | adt hmv hlen => exact .adt hmv hlen
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ ih₀ => exact .left ih₀ rfl
  | right _ ih₁ => exact .right ih₁ rfl

theorem ShrCanonValTy.to_shrPlainValTyLLBC {τ : LLBC.Ty} {u : LLBC.Val} {hv : LLBCSharp.DataVal}
    (h : ShrCanonValTy τ u hv) : LLBC.ShrPlainValTyLLBC τ u hv := by
  induction h with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | unsafeCell τ cid γ_sh => exact .unsafeCell τ cid γ_sh
  | adt hmv => exact .adt hmv
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ ih₀ => exact .left ih₀ rfl
  | right _ ih₁ => exact .right ih₁ rfl

theorem OwnCanonValTy.shrCanon_of_shareRel {τ : LLBC.Ty} {v u : LLBC.Val} {hv : LLBCSharp.DataVal}
    (ho : OwnCanonValTy τ v hv) (hs : LLBC.ShareRel v u) : ShrCanonValTy τ u hv := by
  induction ho generalizing u with
  | bool b => cases hs; exact .bool b
  | int n => cases hs; exact .int n
  | unit => cases hs; exact .unit
  | rawPtr bi off τ => cases hs; exact .rawPtr bi off τ
  | unsafeCell _ => cases hs; exact .unsafeCell _ _ _
  | adt hmv _ => cases hs; exact .adt hmv
  | pair _ _ ih₀ ih₁ => cases hs with | pair hs₀ hs₁ => exact .pair (ih₀ hs₀) (ih₁ hs₁)
  | left _ ih₀ => cases hs with | left hs₀ => exact .left (ih₀ hs₀)
  | right _ ih₁ => cases hs with | right hs₁ => exact .right (ih₁ hs₁)

theorem ShrCanonValTy.ownCanon_of_shareRel {τ : LLBC.Ty} {v u : LLBC.Val} {hv : LLBCSharp.DataVal}
    (hshr : ShrCanonValTy τ u hv) (hs : LLBC.ShareRel v u) : OwnCanonValTy τ v hv := by
  induction hshr generalizing v with
  | bool b => cases hs; exact .bool b
  | int n => cases hs; exact .int n
  | unit => cases hs; exact .unit
  | rawPtr bi off τ => cases hs; exact .rawPtr bi off τ
  | unsafeCell _ _ _ => cases hs with | unsafeCell hlen => exact .unsafeCell hlen
  | adt hmv => cases hs with | adt hlen => exact .adt hmv hlen
  | pair _ _ ih₀ ih₁ => cases hs with | pair hs₀ hs₁ => exact .pair (ih₀ hs₀) (ih₁ hs₁)
  | left _ ih₀ => cases hs with | left hs₀ => exact .left (ih₀ hs₀)
  | right _ ih₁ => cases hs with | right hs₁ => exact .right (ih₁ hs₁)

/-- Normalize an owned `LLBC.Val` at type `τ` so `.left` / `.right` carry canonical `τ₁` / `τ₀`. -/
def canonVal : LLBC.Ty → LLBC.Val → LLBC.Val
  | .pair τ₀ τ₁, .pair v₀ v₁ => .pair (canonVal τ₀ v₀) (canonVal τ₁ v₁)
  | .sum τ₀ τ₁, .left v₀ _ => .left (canonVal τ₀ v₀) τ₁
  | .sum τ₀ τ₁, .right v₁ _ => .right (canonVal τ₁ v₁) τ₀
  | _, v => v

theorem canonVal_ownCanon {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (h : LLBC.OwnPlainValTyLLBC τ v hv) : OwnCanonValTy τ (canonVal τ v) hv := by
  induction h with
  | bool b => exact .bool b
  | int n => exact .int n
  | unit => exact .unit
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | unsafeCell hlen => exact .unsafeCell hlen
  | adt hmv hlen => exact .adt hmv hlen
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih₀ => exact .left ih₀
  | right _ _ ih₁ => exact .right ih₁

theorem canonVal_sizeof_eq {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (h : LLBC.OwnPlainValTyLLBC τ v hv) : (canonVal τ v).sizeof = v.sizeof :=
  (canonVal_ownCanon h).to_ownPlainValTyLLBC.sizeof_eq.trans h.sizeof_eq.symm

theorem ownVal_canonVal {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (h : LLBC.OwnPlainValTyLLBC τ v hv) (γt : LLBC.ThreadId) (vs : PL.PLVal) :
    LLBC.Iris.ownVal (GF := GF) γt v vs ⊣⊢ LLBC.Iris.ownVal γt (canonVal τ v) vs := by
  induction h generalizing vs with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ | adt _ _ => exact .rfl
  | pair h₀ h₁ ih₀ ih₁ =>
    unfold LLBC.Iris.ownVal at ih₀ ih₁ ⊢
    dsimp only [canonVal, LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    refine ⟨?_, ?_⟩
    · iintro ⟨⟨%vs₀, %vs₁, %rfl, Hc₀, Hc₁⟩, ⟨Hn₀, Hn₁⟩⟩
      icases (ih₀ vs₀).mp $$ [Hc₀ Hn₀] with ⟨Hc₀', Hn₀'⟩; · iframe Hc₀ Hn₀
      icases (ih₁ vs₁).mp $$ [Hc₁ Hn₁] with ⟨Hc₁', Hn₁'⟩; · iframe Hc₁ Hn₁
      isplitl [Hc₀' Hc₁']; · iexists vs₀, vs₁; iframe Hc₀' Hc₁'; ipureintro; rfl
      · iframe Hn₀' Hn₁'
    · iintro ⟨⟨%vs₀, %vs₁, %rfl, Hc₀, Hc₁⟩, ⟨Hn₀, Hn₁⟩⟩
      icases (ih₀ vs₀).mpr $$ [Hc₀ Hn₀] with ⟨Hc₀', Hn₀'⟩; · iframe Hc₀ Hn₀
      icases (ih₁ vs₁).mpr $$ [Hc₁ Hn₁] with ⟨Hc₁', Hn₁'⟩; · iframe Hc₁ Hn₁
      isplitl [Hc₀' Hc₁']; · iexists vs₀, vs₁; iframe Hc₀' Hc₁'; ipureintro; rfl
      · iframe Hn₀' Hn₁'
  | @left τ₀ τ₁ v₀ τ₁_l hv₀ h₀ hsz₁ ih =>
    have hsz₀ := canonVal_sizeof_eq h₀
    unfold LLBC.Iris.ownVal at ih ⊢
    dsimp only [canonVal, LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    refine ⟨?_, ?_⟩
    · iintro ⟨⟨%vs₀, %pad, ⟨%rfl, %hpad⟩, Hc₀⟩, Hn₀⟩
      icases (ih vs₀).mp $$ [Hc₀ Hn₀] with ⟨Hc₀', Hn₀'⟩; · iframe Hc₀ Hn₀
      iframe Hn₀'; iexists vs₀, pad; iframe Hc₀'
      ipureintro; exact ⟨rfl, by rw [← hsz₁, hsz₀]; exact hpad⟩
    · iintro ⟨⟨%vs₀, %pad, ⟨%rfl, %hpad⟩, Hc₀⟩, Hn₀⟩
      icases (ih vs₀).mpr $$ [Hc₀ Hn₀] with ⟨Hc₀', Hn₀'⟩; · iframe Hc₀ Hn₀
      iframe Hn₀'; iexists vs₀, pad; iframe Hc₀'
      ipureintro; exact ⟨rfl, by rw [hsz₁, ← hsz₀]; exact hpad⟩
  | @right τ₀ τ₁ v₁ τ₀_l hv₁ h₁ hsz₀ ih =>
    have hsz₁ := canonVal_sizeof_eq h₁
    unfold LLBC.Iris.ownVal at ih ⊢
    dsimp only [canonVal, LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    refine ⟨?_, ?_⟩
    · iintro ⟨⟨%vs₁, %pad, ⟨%rfl, %hpad⟩, Hc₁⟩, Hn₁⟩
      icases (ih vs₁).mp $$ [Hc₁ Hn₁] with ⟨Hc₁', Hn₁'⟩; · iframe Hc₁ Hn₁
      iframe Hn₁'; iexists vs₁, pad; iframe Hc₁'
      ipureintro; exact ⟨rfl, by rw [← hsz₀, hsz₁]; exact hpad⟩
    · iintro ⟨⟨%vs₁, %pad, ⟨%rfl, %hpad⟩, Hc₁⟩, Hn₁⟩
      icases (ih vs₁).mpr $$ [Hc₁ Hn₁] with ⟨Hc₁', Hn₁'⟩; · iframe Hc₁ Hn₁
      iframe Hn₁'; iexists vs₁, pad; iframe Hc₁'
      ipureintro; exact ⟨rfl, by rw [hsz₀, ← hsz₁]; exact hpad⟩

/-- Normalize any `ownVal γt v vs` (`OwnPlainValTyLLBC τ v hv`) into a canonical `v'`
    satisfying `OwnCanonValTy τ v' hv`. -/
theorem ownVal_to_canon {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBCSharp.DataVal}
    (h : LLBC.OwnPlainValTyLLBC τ v hv) {γt : LLBC.ThreadId} {vs : PL.PLVal} :
    LLBC.Iris.ownVal (GF := GF) γt v vs ⊢
      ∃ v', ⌜OwnCanonValTy τ v' hv⌝ ∗ LLBC.Iris.ownVal γt v' vs := by
  iintro H
  iexists (canonVal τ v)
  isplitl []; · ipureintro; exact canonVal_ownCanon h
  iapply (ownVal_canonVal h γt vs).mp $$ H

/-- Deterministically reconstruct a canonical shared `LLBC.Val` from `(τ, hv, aux)`. -/
def mkShrVal : LLBC.Ty → LLBCSharp.DataVal → LLBC.ModelVal → Option LLBC.Val
  | .bool, .lit (.bool b), _ => some (.lit (.bool b))
  | .int, .lit (.int n), _ => some (.lit (.int n))
  | .unit, .lit .unit, _ => some (.lit .unit)
  | .rawPtr _, .rawPtr bi off, _ => some (.rawPtr bi off)
  | .unsafeCell τ, .cellId cid, .nat γ_sh => some (.unsafeCellShr τ cid γ_sh)
  | .adt s, .adt n mv, aux =>
    if n == s.name && (LLBC.ofModelVal s.model mv).isSome then
      some (.adtShr s mv aux)
    else none
  | .pair τ₀ τ₁, .pair hv₀ hv₁, .prod aux₀ aux₁ =>
    match mkShrVal τ₀ hv₀ aux₀, mkShrVal τ₁ hv₁ aux₁ with
    | some u₀, some u₁ => some (.pair u₀ u₁)
    | _, _ => none
  | .sum τ₀ τ₁, .inl hv₀, aux =>
    (mkShrVal τ₀ hv₀ aux).map (fun u₀ => .left u₀ τ₁)
  | .sum τ₀ τ₁, .inr hv₁, aux =>
    (mkShrVal τ₁ hv₁ aux).map (fun u₁ => .right u₁ τ₀)
  | _, _, _ => none

/-- Extract the auxiliary `ModelVal` tree from a shared `LLBC.Val` so `mkShrVal` reconstructs it. -/
def shrValAux : LLBC.Val → LLBC.ModelVal
  | .unsafeCellShr _ _ γ_sh => .nat γ_sh
  | .adtShr _ _ aux => aux
  | .pair u₀ u₁ => .prod (shrValAux u₀) (shrValAux u₁)
  | .left u₀ _ => shrValAux u₀
  | .right u₁ _ => shrValAux u₁
  | _ => .unit

theorem mkShrVal_sound :
    ∀ {τ : LLBC.Ty} {hv : LLBCSharp.DataVal} {aux : LLBC.ModelVal} {u : LLBC.Val},
      mkShrVal τ hv aux = some u → ShrCanonValTy τ u hv
  | .bool, hv, aux, u, h => by
    cases hv with
    | lit l => cases l <;> simp [mkShrVal] at h; subst h; exact .bool _
    | _ => simp [mkShrVal] at h
  | .int, hv, aux, u, h => by
    cases hv with
    | lit l => cases l <;> simp [mkShrVal] at h; subst h; exact .int _
    | _ => simp [mkShrVal] at h
  | .unit, hv, aux, u, h => by
    cases hv with
    | lit l => cases l <;> simp [mkShrVal] at h; subst h; exact .unit
    | _ => simp [mkShrVal] at h
  | .rawPtr τ, hv, aux, u, h => by
    cases hv <;> simp [mkShrVal] at h; subst h; exact .rawPtr _ _ τ
  | .unsafeCell τ, hv, aux, u, h => by
    cases hv <;> cases aux <;> simp [mkShrVal] at h; subst h; exact .unsafeCell τ _ _
  | .adt s, hv, aux, u, h => by
    cases hv with
    | adt n mv =>
      simp only [mkShrVal] at h
      split at h <;> simp at h
      rename_i hcond
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hcond
      rcases hcond with ⟨rfl, y, hy⟩
      rw [← LLBC.ofModelVal_eq_some_iff.mp hy]
      exact .adt (LLBC.toModelVal_hasTy s.model y)
    | _ => simp [mkShrVal] at h
  | .pair τ₀ τ₁, hv, aux, u, h => by
    cases hv <;> cases aux <;> simp [mkShrVal] at h
    rename_i hv₀ hv₁ aux₀ aux₁
    cases h₀ : mkShrVal τ₀ hv₀ aux₀ <;> cases h₁ : mkShrVal τ₁ hv₁ aux₁ <;>
      simp [h₀, h₁] at h
    subst h
    exact .pair (mkShrVal_sound h₀) (mkShrVal_sound h₁)
  | .sum τ₀ τ₁, hv, aux, u, h => by
    cases hv with
    | inl hv₀ =>
      simp only [mkShrVal, Option.map_eq_some_iff] at h
      rcases h with ⟨u₀, h₀, rfl⟩
      exact .left (mkShrVal_sound h₀)
    | inr hv₁ =>
      simp only [mkShrVal, Option.map_eq_some_iff] at h
      rcases h with ⟨u₁, h₁, rfl⟩
      exact .right (mkShrVal_sound h₁)
    | _ => simp [mkShrVal] at h
  | .ref _ _, _, _, _, h | .refMut _ _, _, _, _, h => by simp [mkShrVal] at h

theorem mkShrVal_shrValAux {τ : LLBC.Ty} {u : LLBC.Val} {hv : LLBCSharp.DataVal}
    (h : ShrCanonValTy τ u hv) :
    mkShrVal τ hv (shrValAux u) = some u := by
  induction h with
  | bool _ | int _ | unit | rawPtr _ _ _ | unsafeCell _ _ _ => rfl
  | @adt s mv shrAux hmv =>
    obtain ⟨y, rfl⟩ := LLBC.exists_of_modelValHasTy hmv
    simp [shrValAux, mkShrVal]
  | pair _ _ ih₀ ih₁ =>
    simp [shrValAux, mkShrVal, ih₀, ih₁]
  | left _ ih₀ =>
    simp [shrValAux, mkShrVal, ih₀]
  | right _ ih₁ =>
    simp [shrValAux, mkShrVal, ih₁]

/-- Encode an arbitrary (possibly heterogeneous) `List LLBC.ModelVal` into a `ModelVal`. -/
def encodeModelValList : List LLBC.ModelVal → LLBC.ModelVal
  | [] => .listNil
  | hd :: tl => .listCons hd (encodeModelValList tl)

/-- Decode a `ModelVal` encoded by `encodeModelValList`. -/
def decodeModelValList : LLBC.ModelVal → Option (List LLBC.ModelVal)
  | .listNil => some []
  | .listCons hd tl => (decodeModelValList tl).map (hd :: ·)
  | _ => none

@[simp]
theorem decodeModelValList_encodeModelValList (xs : List LLBC.ModelVal) :
    decodeModelValList (encodeModelValList xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => simp [encodeModelValList, decodeModelValList, ih]

theorem decodeModelValList_eq_some_iff {mv : LLBC.ModelVal} {xs : List LLBC.ModelVal} :
    decodeModelValList mv = some xs ↔ mv = encodeModelValList xs := by
  constructor
  · intro h
    induction mv generalizing xs with
    | listNil =>
      simp only [decodeModelValList, Option.some.injEq] at h
      subst h; rfl
    | listCons hd tl _ ih =>
      simp only [decodeModelValList, Option.map_eq_some_iff] at h
      rcases h with ⟨tl', htl, rfl⟩
      simp [encodeModelValList, ih htl]
    | _ => simp [decodeModelValList] at h
  · rintro rfl; exact decodeModelValList_encodeModelValList xs

/-- Pack `(ptrs, auxs)` into `shrAux : LLBC.ModelVal` for `Vec<τ>`. -/
def encodeVecShrAux (ptrs : List PL.BlockId) (auxs : List LLBC.ModelVal) : LLBC.ModelVal :=
  .prod (LLBC.toModelVal (.list .nat) ptrs) (encodeModelValList auxs)

/-- Unpack `shrAux : LLBC.ModelVal` into `(ptrs, auxs)` for `Vec<τ>`. -/
def decodeVecShrAux : LLBC.ModelVal → Option (List PL.BlockId × List LLBC.ModelVal)
  | .prod mvPtrs mvAuxs =>
    match LLBC.ofModelVal (.list .nat) mvPtrs, decodeModelValList mvAuxs with
    | some ptrs, some auxs => some (ptrs, auxs)
    | _, _ => none
  | _ => none

@[simp]
theorem decodeVecShrAux_encodeVecShrAux (ptrs : List PL.BlockId) (auxs : List LLBC.ModelVal) :
    decodeVecShrAux (encodeVecShrAux ptrs auxs) = some (ptrs, auxs) := by
  simp [encodeVecShrAux, decodeVecShrAux]

theorem decodeVecShrAux_eq_some_iff {mv : LLBC.ModelVal}
    {ptrs : List PL.BlockId} {auxs : List LLBC.ModelVal} :
    decodeVecShrAux mv = some (ptrs, auxs) ↔ mv = encodeVecShrAux ptrs auxs := by
  constructor
  · intro h
    cases mv with
    | prod mvPtrs mvAuxs =>
      simp only [decodeVecShrAux] at h
      cases hp : LLBC.ofModelVal (.list .nat) mvPtrs <;>
        cases ha : decodeModelValList mvAuxs <;> simp [hp, ha] at h
      rcases h with ⟨rfl, rfl⟩
      rw [encodeVecShrAux, LLBC.ofModelVal_eq_some_iff.mp hp,
        decodeModelValList_eq_some_iff.mp ha]
    | _ => simp [decodeVecShrAux] at h
  · rintro rfl; exact decodeVecShrAux_encodeVecShrAux ptrs auxs

end CanonicalValues

/-! ## Section 3: `vecSpec`, Open `SemAdtEntry`, `HasVecAdtEnv`, & `vecAdtEnv` -/

section OpenAdt

/-- Open `LLBC.AdtSpec` for `Vec<τ>`: 3 stack cells `[buf_ptr, cap, len]` (`szMinusOne = 2`),
    logical host model `.list (tyModel τ)`, and `Freeze + Send + Sync`. -/
@[reducible] def vecSpec (τ : LLBC.Ty) : LLBC.AdtSpec :=
  .mk "Vec" (.cons τ .nil) 2 (.list (tyModel τ))
    { isFreeze := Bool.true, isSend := Bool.true, isSync := Bool.true }

@[simp]
theorem ValidVecElem_vecSpec (τ : LLBC.Ty) :
    ValidVecElem (.adt (vecSpec τ)) = ValidVecElem τ := by
  simp [vecSpec, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.flags]

theorem ValidVecElem.hasBorrows_vecSpec {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true) :
    (LLBCSharp.toSymbolicTy (.adt (vecSpec τ))).hasBorrows = Bool.false :=
  ValidVecElem.hasBorrows_toSymbolicTy (by rwa [ValidVecElem_vecSpec])

def vecStackCell0 : List PL.BlockId → PL.Cell
  | [bi, _] => .ptr ⟨bi, 0⟩
  | _ => .lit (.int 0)

def vecStackCell1 : List PL.BlockId → PL.Cell
  | [_, cap] => .lit (.int (cap : Int))
  | _ => .lit (.int 0)

def vecStackProp {α : Type} (xs : List α) : List PL.BlockId → Prop
  | [] => xs = []
  | [_, cap] => 1 ≤ cap ∧ xs.length ≤ cap
  | _ => False

def vecElemOwnAt {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (bi : PL.BlockId) (off : Nat) (x : (tyModel τ).LeanTy) : IProp GF :=
  iprop(∃ (v : LLBC.Val) (vs : PL.PLVal),
    ⌜OwnCanonValTy τ v (elemDataVal τ x) ∧ vs.length = τ.sizeof⌝ ∗
    (⟨bi, off⟩ ↦slice vs) ∗
    I_T.own γt v vs)

def vecElemsOwnAt {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (bi : PL.BlockId) (off : Nat) : List (tyModel τ).LeanTy → IProp GF
  | [] => iprop(True)
  | x :: xs =>
    iprop(vecElemOwnAt τ I_T γt bi off x ∗ vecElemsOwnAt τ I_T γt bi (off + τ.sizeof) xs)

def vecHeapOwn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (xs : List (tyModel τ).LeanTy) (ptrs : List PL.BlockId) : IProp GF :=
  match ptrs with
  | [] => iprop(⌜xs = []⌝)
  | [bi, cap] =>
    iprop(⌜1 ≤ cap ∧ xs.length ≤ cap⌝ ∗
      (bi ↦sz (cap * τ.sizeof)) ∗
      vecElemsOwnAt τ I_T γt bi 0 xs ∗
      (∃ spare, ⌜spare.length = (cap - xs.length) * τ.sizeof⌝ ∗
        (⟨bi, xs.length * τ.sizeof⟩ ↦slice spare)))
  | _ => iprop(False)

def vecElemShrAt {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (q : Qp) (bi : PL.BlockId) (off : Nat)
    (x : (tyModel τ).LeanTy) (aux : LLBC.ModelVal) : IProp GF :=
  match mkShrVal τ (elemDataVal τ x) aux with
  | some u => I_T.shr γt q ⟨bi, off⟩ u
  | none => iprop(False)

def vecElemsShrAt {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (q : Qp) (bi : PL.BlockId) (off : Nat) :
    List (tyModel τ).LeanTy → List LLBC.ModelVal → IProp GF
  | [], [] => iprop(True)
  | x :: xs, aux :: auxs =>
    iprop(vecElemShrAt τ I_T γt q bi off x aux ∗
      vecElemsShrAt τ I_T γt q bi (off + τ.sizeof) xs auxs)
  | _, _ => iprop(False)

def vecHeapShr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (q : Qp) (xs : List (tyModel τ).LeanTy)
    (ptrs : List PL.BlockId) (auxs : List LLBC.ModelVal) : IProp GF :=
  match ptrs with
  | [] => iprop(⌜xs = [] ∧ auxs = []⌝)
  | [bi, cap] =>
    iprop(⌜1 ≤ cap ∧ xs.length ≤ cap⌝ ∗
      (bi ↦sz{.own q} (cap * τ.sizeof)) ∗
      vecElemsShrAt τ I_T γt q bi 0 xs auxs ∗
      (∃ spare, ⌜spare.length = (cap - xs.length) * τ.sizeof⌝ ∗
        (⟨bi, xs.length * τ.sizeof⟩ ↦slice{.own q} spare)))
  | _ => iprop(False)

instance instTimelessVecElemOwnAt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (bi : PL.BlockId) (off : Nat) (x : (tyModel τ).LeanTy) :
    BI.Timeless (PROP := IProp GF) (vecElemOwnAt τ I_T γt bi off x) := by
  letI := I_T.timeless_own
  unfold vecElemOwnAt
  infer_instance

instance instTimelessVecElemsOwnAt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (bi : PL.BlockId) :
    ∀ (xs : List (tyModel τ).LeanTy) (off : Nat),
      BI.Timeless (PROP := IProp GF) (vecElemsOwnAt τ I_T γt bi off xs)
  | [], _ => by dsimp only [vecElemsOwnAt]; infer_instance
  | _ :: xs, off => by
    dsimp only [vecElemsOwnAt]
    haveI := instTimelessVecElemsOwnAt τ I_T γt bi xs (off + τ.sizeof)
    infer_instance

instance instTimelessVecHeapOwn {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (xs : List (tyModel τ).LeanTy) (ptrs : List PL.BlockId) :
    BI.Timeless (PROP := IProp GF) (vecHeapOwn τ I_T γt xs ptrs) := by
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩ <;> dsimp only [vecHeapOwn] <;> infer_instance

instance instFractionalVecElemShrAt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (bi : PL.BlockId) (off : Nat) (x : (tyModel τ).LeanTy) (aux : LLBC.ModelVal) :
    Fractional (PROP := IProp GF) (fun q => vecElemShrAt τ I_T γt q bi off x aux) := by
  unfold vecElemShrAt
  cases mkShrVal τ (elemDataVal τ x) aux with
  | none =>
    exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
  | some u =>
    exact I_T.fractional_shr γt ⟨bi, off⟩ u

instance instFractionalVecElemsShrAt {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (bi : PL.BlockId) :
    ∀ (xs : List (tyModel τ).LeanTy) (auxs : List LLBC.ModelVal) (off : Nat),
      Fractional (PROP := IProp GF) (fun q => vecElemsShrAt τ I_T γt q bi off xs auxs)
  | [], [], _ => by dsimp only [vecElemsShrAt]; infer_instance
  | [], _ :: _, _ | _ :: _, [], _ =>
    ⟨fun _ _ => ⟨by dsimp [vecElemsShrAt]; iintro H; iexfalso; iexact H,
                 by dsimp [vecElemsShrAt]; iintro ⟨H, _⟩; iexact H⟩⟩
  | x :: xs, aux :: auxs, off => by
    have ih := instFractionalVecElemsShrAt τ I_T γt bi xs auxs (off + τ.sizeof)
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · dsimp only [vecElemsShrAt]
      iintro ⟨H0, Htl⟩
      icases (instFractionalVecElemShrAt τ I_T γt bi off x aux).fractional p q |>.mp $$ H0
        with ⟨H0a, H0b⟩
      icases ih.fractional p q |>.mp $$ Htl with ⟨Htla, Htlb⟩
      isplitl [H0a Htla]; · iframe H0a Htla
      · iframe H0b Htlb
    · dsimp only [vecElemsShrAt]
      iintro ⟨⟨H0a, Htla⟩, ⟨H0b, Htlb⟩⟩
      isplitl [H0a H0b]
      · iapply (instFractionalVecElemShrAt τ I_T γt bi off x aux).fractional p q |>.mpr
        iframe H0a H0b
      · iapply ih.fractional p q |>.mpr
        iframe Htla Htlb

instance instFractionalVecHeapShr {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (xs : List (tyModel τ).LeanTy) (ptrs : List PL.BlockId) (auxs : List LLBC.ModelVal) :
    Fractional (PROP := IProp GF) (fun q => vecHeapShr τ I_T γt q xs ptrs auxs) := by
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
  · dsimp only [vecHeapShr]; infer_instance
  · exact ⟨fun _ _ => ⟨by dsimp [vecHeapShr]; iintro H; iexfalso; iexact H,
                       by dsimp [vecHeapShr]; iintro ⟨H, _⟩; iexact H⟩⟩
  · dsimp only [vecHeapShr]
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro ⟨%hp, Hsz, Hel, Hsp⟩
      icases (PL.Iris.instFractionalBlockSize bi (cap * τ.sizeof)).fractional p q |>.mp $$ Hsz
        with ⟨Hsz1, Hsz2⟩
      icases (instFractionalVecElemsShrAt τ I_T γt bi xs auxs 0).fractional p q |>.mp $$ Hel
        with ⟨Hel1, Hel2⟩
      icases (LLBC.Iris.fractional_sized_slice (GF := GF) ⟨bi, xs.length * τ.sizeof⟩
          ((cap - xs.length) * τ.sizeof)).fractional p q |>.mp $$ Hsp with ⟨Hsp1, Hsp2⟩
      isplitl [Hsz1 Hel1 Hsp1]
      · isplit; · ipureintro; exact hp
        iframe Hsz1 Hel1 Hsp1
      · isplit; · ipureintro; exact hp
        iframe Hsz2 Hel2 Hsp2
    · iintro ⟨⟨%hp, Hsz1, Hel1, Hsp1⟩, ⟨_, Hsz2, Hel2, Hsp2⟩⟩
      isplit; · ipureintro; exact hp
      isplitl [Hsz1 Hsz2]
      · iapply (PL.Iris.instFractionalBlockSize bi (cap * τ.sizeof)).fractional p q |>.mpr
        iframe Hsz1 Hsz2
      isplitl [Hel1 Hel2]
      · iapply (instFractionalVecElemsShrAt τ I_T γt bi xs auxs 0).fractional p q |>.mpr
        iframe Hel1 Hel2
      · iapply (LLBC.Iris.fractional_sized_slice (GF := GF) ⟨bi, xs.length * τ.sizeof⟩
            ((cap - xs.length) * τ.sizeof)).fractional p q |>.mpr
        iframe Hsp1 Hsp2
  · exact ⟨fun _ _ => ⟨by dsimp [vecHeapShr]; iintro H; iexfalso; iexact H,
                       by dsimp [vecHeapShr]; iintro ⟨H, _⟩; iexact H⟩⟩

private theorem vecElemsOwnAt_share {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    {E : CoPset} {γt : LLBC.ThreadId} {bi : PL.BlockId} :
    ∀ (xs : List (tyModel τ).LeanTy) (off : Nat),
      ⊢@{IProp GF} vecElemsOwnAt τ I_T γt bi off xs ={E}=∗
        ∃ auxs : List LLBC.ModelVal, vecElemsShrAt τ I_T γt 1 bi off xs auxs := by
  intro xs
  induction xs with
  | nil =>
    intro off; iintro _; imodintro; iexists []; dsimp only [vecElemsShrAt]; ipureintro; trivial
  | cons x xs ih =>
    intro off
    dsimp only [vecElemsOwnAt]
    unfold vecElemOwnAt
    iintro ⟨⟨%v, %vs, ⟨%ho, _⟩, Hsl, Hown⟩, Htl⟩
    imod I_T.share $$ [Hsl Hown] with ⟨%u, %hrel, Hshr⟩
    · iframe Hsl Hown
    imod (ih (off + τ.sizeof)) $$ Htl with ⟨%auxs, Hshr_tl⟩
    imodintro
    iexists (shrValAux u :: auxs)
    dsimp only [vecElemsShrAt]
    isplitl [Hshr]
    · unfold vecElemShrAt
      rw [mkShrVal_shrValAux (ho.shrCanon_of_shareRel hrel)]
      iexact Hshr
    · iexact Hshr_tl

private theorem vecElemsShrAt_unshare {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    {E : CoPset} {γt : LLBC.ThreadId} {bi : PL.BlockId} (hsub : ↑LLBC.Iris.syncN ⊆ E) :
    ∀ (xs : List (tyModel τ).LeanTy) (auxs : List LLBC.ModelVal) (off : Nat),
      ⊢@{IProp GF} vecElemsShrAt τ I_T γt 1 bi off xs auxs ={E}=∗
        vecElemsOwnAt τ I_T γt bi off xs := by
  intro xs
  induction xs with
  | nil =>
    intro auxs off
    cases auxs with
    | nil => iintro _; imodintro; dsimp only [vecElemsOwnAt]; ipureintro; trivial
    | cons _ _ => dsimp only [vecElemsShrAt]; iintro H; iexfalso; iexact H
  | cons x xs ih =>
    intro auxs off
    cases auxs with
    | nil => dsimp only [vecElemsShrAt]; iintro H; iexfalso; iexact H
    | cons aux auxs =>
      dsimp only [vecElemsShrAt]
      unfold vecElemShrAt
      cases hmk : mkShrVal τ (elemDataVal τ x) aux with
      | none => iintro ⟨H, _⟩; iexfalso; iexact H
      | some u =>
        iintro ⟨Hshr, Htl⟩
        imod (I_T.unshare hsub) $$ Hshr with ⟨%v_own, %vs', %hwf, Hsl, Hown⟩
        icases (BI.persistent_entails_left (I_T.own_wf γt v_own vs')) $$ Hown
          with ⟨Hown, %hlen_v, -⟩
        have ho : OwnCanonValTy τ v_own (elemDataVal τ x) :=
          (mkShrVal_sound hmk).ownCanon_of_shareRel hwf.1
        have hlen : vs'.length = τ.sizeof :=
          hlen_v.trans ho.to_ownPlainValTyLLBC.sizeof_eq
        imod (ih auxs (off + τ.sizeof)) $$ Htl with Hown_tl
        imodintro
        dsimp only [vecElemsOwnAt]
        isplitl [Hsl Hown]
        · unfold vecElemOwnAt
          iexists v_own, vs'
          iframe Hsl Hown
          ipureintro; exact ⟨ho, hlen⟩
        · iexact Hown_tl

private theorem vecElemsOwnAt_send {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    (hsend : LLBC.Iris.IsSemSend τ I_T) {γt γt' : LLBC.ThreadId} {bi : PL.BlockId} :
    ∀ (xs : List (tyModel τ).LeanTy) (off : Nat),
      vecElemsOwnAt τ I_T γt bi off xs ⊢ vecElemsOwnAt τ I_T γt' bi off xs := by
  intro xs
  induction xs with
  | nil => intro _; exact .rfl
  | cons x xs ih =>
    intro off
    dsimp only [vecElemsOwnAt]
    unfold vecElemOwnAt
    iintro ⟨⟨%v, %vs, ⟨%ho, %hlen⟩, Hsl, Hown⟩, Htl⟩
    isplitl [Hsl Hown]
    · iexists v, vs
      isplitl []; · ipureintro; exact ⟨ho, hlen⟩
      iframe Hsl
      iapply (hsend _ v vs γt γt' ho.to_ownPlainValTyLLBC) $$ Hown
    · iapply (ih (off + τ.sizeof)) $$ Htl

private theorem vecElemsShrAt_sync {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    {τ : LLBC.Ty} {I_T : LLBC.Iris.SemTyInterp hlc GF}
    (hsync : LLBC.Iris.IsSemSync τ I_T) {γt γt' : LLBC.ThreadId} {q : Qp} {bi : PL.BlockId} :
    ∀ (xs : List (tyModel τ).LeanTy) (auxs : List LLBC.ModelVal) (off : Nat),
      vecElemsShrAt τ I_T γt q bi off xs auxs ⊢ vecElemsShrAt τ I_T γt' q bi off xs auxs := by
  intro xs
  induction xs with
  | nil =>
    intro auxs _
    cases auxs <;> exact .rfl
  | cons x xs ih =>
    intro auxs off
    cases auxs with
    | nil => exact .rfl
    | cons aux auxs =>
      dsimp only [vecElemsShrAt]
      unfold vecElemShrAt
      cases hmk : mkShrVal τ (elemDataVal τ x) aux with
      | none => iintro ⟨H, _⟩; iexfalso; iexact H
      | some u =>
        iintro ⟨Hshr, Htl⟩
        isplitl [Hshr]
        · iapply (hsync _ u q ⟨bi, off⟩ γt γt' (mkShrVal_sound hmk).to_shrPlainValTyLLBC) $$ Hshr
        · iapply (ih auxs (off + τ.sizeof)) $$ Htl

/-- Owned semantic invariant for `Vec<τ>`. -/
def vecAdtOwn {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (mv ownAux : LLBC.ModelVal) (vs : PL.PLVal) : IProp GF :=
  match LLBC.ofModelVal (.list (tyModel τ)) mv, LLBC.ofModelVal (.list .nat) ownAux with
  | some xs, some ptrs =>
    iprop(⌜ValidVecElem τ = Bool.true ∧
        (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T) ∧
        (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T) ∧
        vecStackProp xs ptrs ∧
        vs = [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]⌝ ∗
      vecHeapOwn τ I_T γt xs ptrs)
  | _, _ => iprop(False)

/-- Shared semantic invariant for `&Vec<τ>`. -/
def vecAdtShr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF)
    (γt : LLBC.ThreadId) (q : Qp) (a : PL.Addr) (mv shrAux : LLBC.ModelVal) : IProp GF :=
  match LLBC.ofModelVal (.list (tyModel τ)) mv, decodeVecShrAux shrAux with
  | some xs, some (ptrs, auxs) =>
    iprop(⌜ValidVecElem τ = Bool.true ∧
        (τ.isSend = Bool.true → LLBC.Iris.IsSemSend τ I_T) ∧
        (τ.isSync = Bool.true → LLBC.Iris.IsSemSync τ I_T) ∧
        vecStackProp xs ptrs⌝ ∗
      (a ↦slice{.own q} [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) ∗
      vecHeapShr τ I_T γt q xs ptrs auxs)
  | _, _ => iprop(False)

/-- Reusable `SemAdtEntry` for `Vec<τ>`. -/
def vecSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) :
    LLBC.Iris.SemAdtEntry hlc GF (vecSpec τ) :=
  UnsafeAutomation.mkSimpleAdtEntry (vecSpec τ) rfl
    (vecAdtOwn τ I_T)
    (vecAdtShr τ I_T)
    (by
      intro γt mv aux vs
      unfold vecAdtOwn
      cases LLBC.ofModelVal (.list (tyModel τ)) mv <;>
        cases LLBC.ofModelVal (.list .nat) aux <;> infer_instance)
    (by
      intro γt a mv shrAux
      unfold vecAdtShr
      cases LLBC.ofModelVal (.list (tyModel τ)) mv with
      | none =>
        exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
      | some xs =>
        cases decodeVecShrAux shrAux with
        | none =>
          exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
        | some pa =>
          rcases pa with ⟨ptrs, auxs⟩
          dsimp only
          refine ⟨fun p q => ⟨?_, ?_⟩⟩
          · iintro ⟨%hp, Hsl, Hh⟩
            icases (LLBC.Iris.instFractionalPointsToSlice a
                [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]).fractional p q |>.mp
              $$ Hsl with ⟨Hs1, Hs2⟩
            icases (instFractionalVecHeapShr τ I_T γt xs ptrs auxs).fractional p q |>.mp
              $$ Hh with ⟨Hh1, Hh2⟩
            isplitl [Hs1 Hh1]
            · iframe Hs1 Hh1; ipureintro; exact hp
            · iframe Hs2 Hh2; ipureintro; exact hp
          · iintro ⟨⟨%hp, Hs1, Hh1⟩, ⟨_, Hs2, Hh2⟩⟩
            isplit; · ipureintro; exact hp
            isplitl [Hs1 Hs2]
            · iapply (LLBC.Iris.instFractionalPointsToSlice a
                  [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]).fractional p q |>.mpr
              iframe Hs1 Hs2
            · iapply (instFractionalVecHeapShr τ I_T γt xs ptrs auxs).fractional p q |>.mpr
              iframe Hh1 Hh2)
    (by
      intro E γt a mv ownAux vs _
      unfold vecAdtOwn
      cases h1 : LLBC.ofModelVal (.list (tyModel τ)) mv with
      | none => iintro ⟨_, H⟩; iexfalso; iexact H
      | some xs =>
        cases h2 : LLBC.ofModelVal (.list .nat) ownAux with
        | none => iintro ⟨_, H⟩; iexfalso; iexact H
        | some ptrs =>
          iintro ⟨Hsl, ⟨%hτ, %hsend, %hsync, %hsp, %hvs⟩, Hh⟩
          subst hvs
          rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
          · irevert Hh; dsimp only [vecHeapOwn]; iintro %hxs
            imodintro
            iexists (encodeVecShrAux [] [])
            unfold vecAdtShr
            rw [h1, decodeVecShrAux_encodeVecShrAux]
            dsimp only [vecHeapShr]
            iframe Hsl
            ipureintro; exact ⟨⟨hτ, hsend, hsync, hsp⟩, hxs, rfl⟩
          · cases hsp
          · irevert Hh; dsimp only [vecHeapOwn]
            iintro ⟨%hcap, Hsz, Hel, Hsp⟩
            imod (vecElemsOwnAt_share τ I_T xs 0) $$ Hel with ⟨%auxs, Hshr_el⟩
            imodintro
            iexists (encodeVecShrAux [bi, cap] auxs)
            unfold vecAdtShr
            rw [h1, decodeVecShrAux_encodeVecShrAux]
            dsimp only [vecHeapShr]
            iframe Hsl Hsz Hshr_el Hsp
            ipureintro; exact ⟨⟨hτ, hsend, hsync, hsp⟩, hcap⟩
          · cases hsp)
    (by
      intro E γt a mv shrAux hsub
      unfold vecAdtShr
      cases h1 : LLBC.ofModelVal (.list (tyModel τ)) mv with
      | none => iintro H; iexfalso; iexact H
      | some xs =>
        cases h2 : decodeVecShrAux shrAux with
        | none => iintro H; iexfalso; iexact H
        | some pa =>
          rcases pa with ⟨ptrs, auxs⟩
          iintro ⟨⟨%hτ, %hsend, %hsync, %hsp⟩, Hsl, Hh⟩
          rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
          · irevert Hh; dsimp only [vecHeapShr]; iintro %hxs
            imodintro
            iexists (LLBC.toModelVal (.list .nat) ([] : List PL.BlockId)),
              [vecStackCell0 [], vecStackCell1 [], .lit (.int (xs.length : Int))]
            isplit; · ipureintro; rfl
            iframe Hsl
            unfold vecAdtOwn
            rw [h1, LLBC.ofModelVal_toModelVal]
            dsimp only [vecHeapOwn]
            ipureintro; exact ⟨⟨hτ, hsend, hsync, hsp, rfl⟩, hxs.1⟩
          · cases hsp
          · irevert Hh; dsimp only [vecHeapShr]
            iintro ⟨%hcap, Hsz, Hel, Hsp⟩
            imod (vecElemsShrAt_unshare τ I_T hsub xs auxs 0) $$ Hel with Hown_el
            imodintro
            iexists (LLBC.toModelVal (.list .nat) [bi, cap]),
              [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]
            isplit; · ipureintro; rfl
            iframe Hsl
            unfold vecAdtOwn
            rw [h1, LLBC.ofModelVal_toModelVal]
            dsimp only [vecHeapOwn]
            iframe Hsz Hown_el Hsp
            ipureintro; exact ⟨⟨hτ, hsend, hsync, hsp, rfl⟩, hcap⟩
          · cases hsp)
    (by
      intro _ mv aux vs γt γt' _
      unfold vecAdtOwn
      cases LLBC.ofModelVal (.list (tyModel τ)) mv with
      | none => exact .rfl
      | some xs =>
        cases LLBC.ofModelVal (.list .nat) aux with
        | none => exact .rfl
        | some ptrs =>
          dsimp only
          iintro ⟨⟨%hτ, %hsend_I, %hsync_I, %hsp, %hvs⟩, Hh⟩
          have hsend := hsend_I (ValidVecElem.isSend hτ)
          isplit; · ipureintro; exact ⟨hτ, hsend_I, hsync_I, hsp, hvs⟩
          rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
          · irevert Hh; dsimp only [vecHeapOwn]; iintro %hxs; ipureintro; exact hxs
          · cases hsp
          · irevert Hh; dsimp only [vecHeapOwn]
            iintro ⟨%hcap, Hsz, Hel, Hsp⟩
            isplit; · ipureintro; exact hcap
            iframe Hsz Hsp
            iapply (vecElemsOwnAt_send hsend xs 0) $$ Hel
          · cases hsp)
    (by
      intro _ mv aux q a γt γt' _
      unfold vecAdtShr
      cases LLBC.ofModelVal (.list (tyModel τ)) mv with
      | none => exact .rfl
      | some xs =>
        cases decodeVecShrAux aux with
        | none => exact .rfl
        | some pa =>
          rcases pa with ⟨ptrs, auxs⟩
          dsimp only
          iintro ⟨⟨%hτ, %hsend_I, %hsync_I, %hsp⟩, Hsl, Hh⟩
          have hsync := hsync_I (ValidVecElem.isSync hτ)
          isplit; · ipureintro; exact ⟨hτ, hsend_I, hsync_I, hsp⟩
          iframe Hsl
          rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
          · irevert Hh; dsimp only [vecHeapShr]; iintro %hxs; ipureintro; exact hxs
          · cases hsp
          · irevert Hh; dsimp only [vecHeapShr]
            iintro ⟨%hcap, Hsz, Hel, Hsp⟩
            isplit; · ipureintro; exact hcap
            iframe Hsz Hsp
            iapply (vecElemsShrAt_sync hsync xs auxs 0) $$ Hel
          · cases hsp)

/-- Composable predicate stating `adtEnv` interprets `vecSpec τ` via `vecSemAdtEntry`
    for all `ValidVecElem τ = Bool.true`. -/
def HasVecAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (adtEnv : LLBC.Iris.SemAdtEnv hlc GF) : Prop :=
  ∀ τ, ValidVecElem τ = Bool.true →
    LLBC.Iris.evalAdtSpecSem adtEnv (vecSpec τ) =
      vecSemAdtEntry τ (LLBC.Iris.evalTySem adtEnv τ)

/-- Standalone open `SemAdtEnv` handling `Vec<τ>` for all `ValidVecElem τ = Bool.true`. -/
def vecAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.SemAdtEnv hlc GF := fun s args =>
  match s.typeArgs, args with
  | .cons τ .nil, [(τ', I_T)] =>
    if h : ValidVecElem τ = Bool.true ∧ s = vecSpec τ ∧ τ' = τ then
      h.2.1 ▸ vecSemAdtEntry τ I_T
    else LLBC.Iris.SemAdtEntry.empty s
  | _, _ => LLBC.Iris.SemAdtEntry.empty s

theorem vecAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (vecAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries vecAdtEnv

theorem vecAdtEnv_hasVecAdtEnv {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    HasVecAdtEnv (vecAdtEnv (hlc := hlc) (GF := GF)) := by
  intro τ hτ
  dsimp only [LLBC.Iris.evalAdtSpecSem, LLBC.Iris.evalTyListSem, LLBC.AdtSpec.typeArgs,
    vecSpec, vecAdtEnv]
  exact dite_eq_left_of_eq_true (eq_true ⟨hτ, rfl, rfl⟩)

/-! ### Structural Heap Helpers (`append`, `extract_slice`, `zipper`) -/

theorem vecElemsOwnAt_append {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (bi : PL.BlockId) :
    ∀ (xs ys : List (tyModel τ).LeanTy) (off : Nat),
      vecElemsOwnAt τ I_T γt bi off (xs ++ ys) ⊣⊢@{IProp GF}
        vecElemsOwnAt τ I_T γt bi off xs ∗
        vecElemsOwnAt τ I_T γt bi (off + xs.length * τ.sizeof) ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys off
    simp only [List.nil_append, List.length_nil, Nat.zero_mul, Nat.add_zero, vecElemsOwnAt]
    exact ⟨by iintro H; iframe H, by iintro ⟨_, H⟩; iexact H⟩
  | cons x xs ih =>
    intro ys off
    simp only [List.cons_append, List.length_cons, vecElemsOwnAt]
    have hshift : off + τ.sizeof + xs.length * τ.sizeof = off + (xs.length + 1) * τ.sizeof := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨?_, ?_⟩
    · iintro ⟨H0, Htl⟩
      icases (ih ys (off + τ.sizeof)).mp $$ Htl with ⟨Hxs, Hys⟩
      rw [hshift]
      isplitl [H0 Hxs]; · iframe H0 Hxs
      · iexact Hys
    · iintro ⟨⟨H0, Hxs⟩, Hys⟩
      isplitl [H0]; · iexact H0
      iapply (ih ys (off + τ.sizeof)).mpr
      irevert Hys; rw [← hshift]; iintro Hys
      iframe Hxs Hys

theorem vecElemsOwnAt_extract_slice {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (bi : PL.BlockId) :
    ∀ (xs : List (tyModel τ).LeanTy) (off : Nat),
      vecElemsOwnAt τ I_T γt bi off xs ⊢@{IProp GF}
        ∃ cells : PL.PLVal,
          ⌜cells.length = xs.length * τ.sizeof⌝ ∗
          (⟨bi, off⟩ ↦slice cells) ∗
          (∀ (bi' : PL.BlockId) (off' : Nat),
            (⟨bi', off'⟩ ↦slice cells) -∗ vecElemsOwnAt τ I_T γt bi' off' xs) := by
  intro xs
  induction xs with
  | nil =>
    intro off
    iintro _
    iexists []
    isplitl []; · ipureintro; simp
    isplitl []
    · rw [PL.Iris.pointsToSlice_nil]; ipureintro; trivial
    · iintro %bi' %off' _; dsimp only [vecElemsOwnAt]; ipureintro; trivial
  | cons x xs ih =>
    intro off
    dsimp only [vecElemsOwnAt]
    unfold vecElemOwnAt
    iintro ⟨⟨%v, %vs, ⟨%ho, %hlen⟩, Hsl0, Hown0⟩, Htl⟩
    icases (ih (off + τ.sizeof)) $$ Htl with ⟨%cells_tl, %hlen_tl, Hsl_tl, Hreloc⟩
    iexists (vs ++ cells_tl)
    isplitl []
    · ipureintro
      rw [List.length_append, hlen, hlen_tl, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    isplitl [Hsl0 Hsl_tl]
    · iapply (PL.Iris.pointsToSlice_append ⟨bi, off⟩ (.own 1) vs cells_tl).mpr
      isplitl [Hsl0]; · iexact Hsl0
      · rw [show (⟨bi, off⟩ : PL.Addr).shift vs.length = ⟨bi, off + τ.sizeof⟩ by
            simp [PL.Addr.shift, hlen]]
        iexact Hsl_tl
    · iintro %bi' %off' Hsl_new
      icases (PL.Iris.pointsToSlice_append ⟨bi', off'⟩ (.own 1) vs cells_tl).mp $$ Hsl_new
        with ⟨Hsl0', Hsl_tl'⟩
      irevert Hsl_tl'
      rw [show (⟨bi', off'⟩ : PL.Addr).shift vs.length = ⟨bi', off' + τ.sizeof⟩ by
          simp [PL.Addr.shift, hlen]]
      iintro Hsl_tl'
      isplitl [Hsl0' Hown0]
      · iexists v, vs; iframe Hsl0' Hown0; ipureintro; exact ⟨ho, hlen⟩
      · iapply Hreloc $$ %bi' %(off' + τ.sizeof) Hsl_tl'

theorem vecElemsOwnAt_zipper {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (bi : PL.BlockId) :
    ∀ (xs : List (tyModel τ).LeanTy) (off k : Nat) (hk : k < xs.length),
      vecElemsOwnAt τ I_T γt bi off xs ⊢@{IProp GF}
        vecElemOwnAt τ I_T γt bi (off + k * τ.sizeof) (xs[k]'hk) ∗
        (∀ x' : (tyModel τ).LeanTy,
          vecElemOwnAt τ I_T γt bi (off + k * τ.sizeof) x' -∗
            vecElemsOwnAt τ I_T γt bi off (xs.set k x')) := by
  intro xs
  induction xs with
  | nil => intro _ _ hk; cases hk
  | cons y ys ih =>
    intro off k hk
    cases k with
    | zero =>
      dsimp only [vecElemsOwnAt, List.getElem_cons_zero]
      rw [Nat.zero_mul, Nat.add_zero]
      iintro ⟨H0, Htl⟩
      isplitl [H0]; · iexact H0
      · iintro %x' H0'
        rw [List.set_cons_zero]
        dsimp only [vecElemsOwnAt]
        iframe H0' Htl
    | succ k' =>
      have hk' : k' < ys.length := Nat.lt_of_succ_lt_succ hk
      dsimp only [vecElemsOwnAt, List.getElem_cons_succ]
      iintro ⟨H0, Htl⟩
      icases (ih (off + τ.sizeof) k' hk') $$ Htl with ⟨Hk, Hclose⟩
      have hoff_eq : off + τ.sizeof + k' * τ.sizeof = off + (k' + 1) * τ.sizeof := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      irevert Hk; rw [hoff_eq]; iintro Hk
      isplitl [Hk]; · iexact Hk
      · iintro %x' Hk'
        rw [List.set_cons_succ]
        dsimp only [vecElemsOwnAt]
        isplitl [H0]; · iexact H0
        iapply Hclose $$ %x' [Hk']
        irevert Hk'; rw [← hoff_eq]; iintro Hk'; iexact Hk'

theorem vecElemsShrAt_zipper {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (τ : LLBC.Ty) (I_T : LLBC.Iris.SemTyInterp hlc GF) (γt : LLBC.ThreadId)
    (q : Qp) (bi : PL.BlockId) :
    ∀ (xs : List (tyModel τ).LeanTy) (auxs : List LLBC.ModelVal) (off k : Nat)
      (hk : k < xs.length),
      vecElemsShrAt τ I_T γt q bi off xs auxs ⊢@{IProp GF}
        ∃ (aux_k : LLBC.ModelVal) (u_k : LLBC.Val),
          ⌜mkShrVal τ (elemDataVal τ (xs[k]'hk)) aux_k = some u_k⌝ ∗
          I_T.shr γt q ⟨bi, off + k * τ.sizeof⟩ u_k ∗
          (I_T.shr γt q ⟨bi, off + k * τ.sizeof⟩ u_k -∗
            vecElemsShrAt τ I_T γt q bi off xs auxs) := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hk; cases hk
  | cons y ys ih =>
    intro auxs off k hk
    cases auxs with
    | nil => dsimp only [vecElemsShrAt]; iintro H; iexfalso; iexact H
    | cons aux auxs =>
      cases k with
      | zero =>
        dsimp only [vecElemsShrAt, List.getElem_cons_zero]
        rw [Nat.zero_mul, Nat.add_zero]
        unfold vecElemShrAt
        cases hmk : mkShrVal τ (elemDataVal τ y) aux with
        | none => iintro ⟨H, _⟩; iexfalso; iexact H
        | some u =>
          iintro ⟨H0, Htl⟩
          iexists aux, u
          isplitl []; · ipureintro; exact hmk
          isplitl [H0]; · iexact H0
          · iintro H0'; iframe H0' Htl
      | succ k' =>
        have hk' : k' < ys.length := Nat.lt_of_succ_lt_succ hk
        dsimp only [vecElemsShrAt, List.getElem_cons_succ]
        iintro ⟨H0, Htl⟩
        icases (ih auxs (off + τ.sizeof) k' hk') $$ Htl with ⟨%aux_k, %u_k, %hmk, Hk, Hclose⟩
        have hoff_eq : off + τ.sizeof + k' * τ.sizeof = off + (k' + 1) * τ.sizeof := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        irevert Hk; rw [hoff_eq]; iintro Hk
        iexists aux_k, u_k
        isplitl []; · ipureintro; exact hmk
        isplitl [Hk]; · iexact Hk
        · iintro Hk'
          isplitl [H0]; · iexact H0
          iapply Hclose
          irevert Hk'; rw [← hoff_eq]; iintro Hk'; iexact Hk'

end OpenAdt

/-! ## Section 4: Parametric Signatures, `PL` Implementations, `ITree` Models, & `WellFormed` -/

section SignaturesAndSpecs

def vecNewSigOf (τ : LLBC.Ty) (name : String := "vec_new") : LLBC.FunSig :=
  { name, regions := [], params := [], retTy := .adt (vecSpec τ) }

def vecLenSigOf (τ : LLBC.Ty) (name : String := "vec_len") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .ref 0 (.adt (vecSpec τ)))], retTy := .int }

def vecPushSigOf (τ : LLBC.Ty) (name : String := "vec_push") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .refMut 0 (.adt (vecSpec τ))), ("x", τ)], retTy := .unit }

def vecPopSigOf (τ : LLBC.Ty) (name : String := "vec_pop") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .refMut 0 (.adt (vecSpec τ)))], retTy := .sum .unit τ }

def vecIndexSigOf (τ : LLBC.Ty) (name : String := "vec_index") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .ref 0 (.adt (vecSpec τ))), ("idx", .int)], retTy := .ref 0 τ }

def vecIndexMutSigOf (τ : LLBC.Ty) (name : String := "vec_index_mut") : LLBC.FunSig :=
  { name, regions := [0], params := [("v", .refMut 0 (.adt (vecSpec τ))), ("idx", .int)], retTy := .refMut 0 τ }

def vecFreeSigOf (τ : LLBC.Ty) (name : String := "vec_free") : LLBC.FunSig :=
  { name, regions := [], params := [("v", .adt (vecSpec τ))], retTy := .unit }

def vecNewPLDeclOf (_τ : LLBC.Ty) (name : String := "vec_new") : PL.FunDecl :=
  { name, params := [], locals := [], retVar := "ret", retSz := 3,
    body := .seq (.assign (.var "ret")
      (.op (.pair (.lit (.int 0)) (.pair (.lit (.int 0)) (.lit (.int 0)))))) .ret }

def vecLenPLDeclOf (_τ : LLBC.Ty) (name : String := "vec_len") : PL.FunDecl :=
  { name, params := ["v"], locals := [], retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "ret") (.op (.copy (.proj (.deref (.var "v")) 2) 1))) .ret }

def vecFreePLDeclOf (_τ : LLBC.Ty) (name : String := "vec_free") : PL.FunDecl :=
  { name, params := ["v"], locals := [("cap", 1), ("buf", 1)], retVar := "ret", retSz := 1,
    body := .seq (.assign (.var "cap") (.op (.copy (.proj (.var "v") 1) 1)))
      (.seq (.ite (.copy (.var "cap") 1)
          (.seq (.assign (.var "buf") (.op (.copy (.proj (.var "v") 0) 1)))
            (.free (.copy (.var "buf") 1))) .skip)
        (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret)) }

def vecPushCopyLoopStmt (τ : LLBC.Ty) : PL.Stmt :=
  .loop
    (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "i") 1) (.copy (.var "len") 1)))
      (.ite (.copy (.var "cond") 1)
        (.brk 0)
        (.seq (.assign (.var "off")
            (.binop .mul (.copy (.var "i") 1) (.lit (.int (τ.sizeof : Int)))))
          (.seq (.assign (.var "src_ptr")
              (.binop .add (.copy (.var "buf") 1) (.copy (.var "off") 1)))
            (.seq (.assign (.var "dst_ptr")
                (.binop .add (.copy (.var "new_buf") 1) (.copy (.var "off") 1)))
              (.seq (.assign (.deref (.var "dst_ptr"))
                  (.op (.copy (.deref (.var "src_ptr")) τ.sizeof)))
                (.seq (.assign (.var "i") (.binop .add (.copy (.var "i") 1) (.lit (.int 1))))
                  (.cont 0))))))))

def vecPushGrowBranchPL (τ : LLBC.Ty) : PL.Stmt :=
  .seq (.assign (.var "new_cap") (.binop .mul (.copy (.var "cap") 1) (.lit (.int 2))))
    (.seq (.assign (.var "alloc_sz")
        (.binop .mul (.copy (.var "new_cap") 1) (.lit (.int (τ.sizeof : Int)))))
      (.seq (.allocDyn (.var "new_buf") (.copy (.var "alloc_sz") 1))
        (.seq (.assign (.var "i") (.op (.lit (.int 0))))
          (.seq (vecPushCopyLoopStmt τ)
            (.seq (.free (.copy (.var "buf") 1))
              (.seq (.assign (.proj (.deref (.var "v")) 0) (.op (.copy (.var "new_buf") 1)))
                (.assign (.proj (.deref (.var "v")) 1) (.op (.copy (.var "new_cap") 1)))))))))

def vecPushTailPL (τ : LLBC.Ty) : PL.Stmt :=
  .seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
    (.seq (.assign (.var "off")
        (.binop .mul (.copy (.var "len") 1) (.lit (.int (τ.sizeof : Int)))))
      (.seq (.assign (.var "elem_ptr")
          (.binop .add (.copy (.var "buf") 1) (.copy (.var "off") 1)))
        (.seq (.assign (.deref (.var "elem_ptr")) (.op (.copy (.var "x") τ.sizeof)))
          (.seq (.assign (.var "new_len") (.binop .add (.copy (.var "len") 1) (.lit (.int 1))))
            (.seq (.assign (.proj (.deref (.var "v")) 2) (.op (.copy (.var "new_len") 1)))
              (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret))))))

def vecPushPLDeclOf (τ : LLBC.Ty) (name : String := "vec_push") : PL.FunDecl :=
  { name
    params := ["v", "x"]
    locals := [("buf", 1), ("cap", 1), ("len", 1), ("cond", 1), ("new_cap", 1),
               ("alloc_sz", 1), ("new_buf", 1), ("i", 1), ("off", 1),
               ("src_ptr", 1), ("dst_ptr", 1), ("elem_ptr", 1), ("new_len", 1)]
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
        (.seq (.assign (.var "cap") (.op (.copy (.proj (.deref (.var "v")) 1) 1)))
          (.seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "v")) 2) 1)))
            (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "len") 1) (.copy (.var "cap") 1)))
              (.seq
                (.ite (.copy (.var "cond") 1)
                  (.ite (.copy (.var "cap") 1)
                    (vecPushGrowBranchPL τ)
                    (.seq (.allocDyn (.var "new_buf") (.lit (.int (τ.sizeof : Int))))
                      (.seq (.assign (.proj (.deref (.var "v")) 0) (.op (.copy (.var "new_buf") 1)))
                        (.assign (.proj (.deref (.var "v")) 1) (.op (.lit (.int 1)))))))
                  .skip)
                (vecPushTailPL τ))))) }

def vecPopPLDeclOf (τ : LLBC.Ty) (name : String := "vec_pop") : PL.FunDecl :=
  { name
    params := ["v"]
    locals := [("len", 1), ("new_len", 1), ("off", 1), ("buf", 1), ("elem_ptr", 1)]
    retVar := "ret"
    retSz := (LLBC.Ty.sum .unit τ).sizeof
    body :=
      .seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "v")) 2) 1)))
        (.seq
          (.ite (.copy (.var "len") 1)
            (.seq (.assign (.var "new_len") (.binop .sub (.copy (.var "len") 1) (.lit (.int 1))))
              (.seq (.assign (.var "off")
                  (.binop .mul (.copy (.var "new_len") 1) (.lit (.int (τ.sizeof : Int)))))
                (.seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
                  (.seq (.assign (.var "elem_ptr")
                      (.binop .add (.copy (.var "buf") 1) (.copy (.var "off") 1)))
                    (.seq (.assign (.proj (.deref (.var "v")) 2) (.op (.copy (.var "new_len") 1)))
                      (.assign (.var "ret")
                        (.op (.right (.copy (.deref (.var "elem_ptr")) τ.sizeof) 1))))))))
            (.assign (.var "ret") (.op (.left (.lit .unit) τ.sizeof))))
          .ret) }

def vecIndexBodyPL (τ : LLBC.Ty) : PL.Stmt :=
  .seq (.assign (.var "cond") (.binop .le (.copy (.var "idx") 1) (.lit (.int (-1)))))
    (.seq
      (.ite (.copy (.var "cond") 1) .panic .skip)
      (.seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "v")) 2) 1)))
        (.seq (.assign (.var "cond") (.binop .le (.copy (.var "len") 1) (.copy (.var "idx") 1)))
          (.seq
            (.ite (.copy (.var "cond") 1) .panic .skip)
            (.seq (.assign (.var "off")
                (.binop .mul (.copy (.var "idx") 1) (.lit (.int (τ.sizeof : Int)))))
              (.seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
                (.seq (.assign (.var "ret")
                    (.binop .add (.copy (.var "buf") 1) (.copy (.var "off") 1)))
                  .ret)))))))

def vecIndexPLDeclOf (τ : LLBC.Ty) (name : String := "vec_index") : PL.FunDecl :=
  { name, params := ["v", "idx"], locals := [("cond", 1), ("len", 1), ("off", 1), ("buf", 1)],
    retVar := "ret", retSz := 1, body := vecIndexBodyPL τ }

def vecIndexMutPLDeclOf (τ : LLBC.Ty) (name : String := "vec_index_mut") : PL.FunDecl :=
  { name, params := ["v", "idx"], locals := [("cond", 1), ("len", 1), ("off", 1), ("buf", 1)],
    retVar := "ret", retSz := 1, body := vecIndexBodyPL τ }

/-! ### Signature & `EraseReturn` Lemmas for Parametric `τ` -/

theorem vecSpec_hasMutBorrows_false {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true) :
    (LLBCSharp.Ty.adt (vecSpec τ)).hasMutBorrows = Bool.false :=
  LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (ValidVecElem.hasBorrows_vecSpec hτ)

theorem vecLenSig_noMut {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true) (name : String) :
    (vecLenSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  dsimp only [vecLenSigOf, LLBC.FunSig.toSymbolicStub]
  simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
  exact vecSpec_hasMutBorrows_false hτ

theorem vecIndexSig_noMut {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true) (name : String) :
    (vecIndexSigOf τ name).toSymbolicStub.hasMutSignature = Bool.false := by
  dsimp only [vecIndexSigOf, LLBC.FunSig.toSymbolicStub]
  simp only [LLBCSharp.FunDecl.hasMutSignature, List.map, List.any, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.hasMutBorrows, Bool.false_or, Bool.or_false]
  have h1 : (vecSpec τ).hasMutBorrowsIn (vecSpec τ).allRegions = Bool.false :=
    vecSpec_hasMutBorrows_false hτ
  have h2 : (LLBCSharp.toSymbolicTy τ).hasMutBorrows = Bool.false :=
    LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false (ValidVecElem.hasBorrows_toSymbolicTy hτ)
  rw [h1, h2]

theorem vecPushSig_hasNonStaticMut (τ : LLBC.Ty) (name : String) :
    (vecPushSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.true := by
  dsimp only [vecPushSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.FunDecl.hasNonStaticMutSignature]
  simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.staticRegion]

theorem vecPopSig_hasNonStaticMut (τ : LLBC.Ty) (name : String) :
    (vecPopSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.true := by
  dsimp only [vecPopSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.FunDecl.hasNonStaticMutSignature]
  simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.staticRegion]

theorem vecIndexMutSig_hasNonStaticMut (τ : LLBC.Ty) (name : String) :
    (vecIndexMutSigOf τ name).toSymbolicStub.hasNonStaticMutSignature = Bool.true := by
  dsimp only [vecIndexMutSigOf, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.FunDecl.hasNonStaticMutSignature]
  simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, LLBCSharp.staticRegion]

theorem vecPushSig_backOutDataTysAt {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String) :
    (vecPushSigOf τ name).toSymbolicStub.backOutDataTysAt 0 =
      [.adt "Vec" (.list (tyModel τ))] := by
  have hnb_τ := ValidVecElem.hasBorrows_toSymbolicTy hτ
  simp only [vecPushSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.backOutDataTysAt,
    List.map, List.flatMap, List.flatten, List.append, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.directMutDataTysAt, beq_self_eq_true, ↓reduceIte, LLBCSharp.eraseTyData,
    vecSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model,
    LLBCSharp.IrisWP.Ty.directMutDataTysAt_eq_nil_of_hasBorrows_false 0 hnb_τ,
    LLBCSharp.Ty.projMutDataTysAt,
    LLBCSharp.IrisWP.Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false 0
      (LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb_τ),
    List.append_nil]

theorem vecPopSig_backOutDataTysAt {τ : LLBC.Ty} (_hτ : ValidVecElem τ = Bool.true)
    (name : String) :
    (vecPopSigOf τ name).toSymbolicStub.backOutDataTysAt 0 =
      [.adt "Vec" (.list (tyModel τ))] := by
  simp only [vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.backOutDataTysAt,
    List.map, List.flatMap, List.flatten, List.append, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.directMutDataTysAt, beq_self_eq_true, ↓reduceIte, LLBCSharp.eraseTyData,
    vecSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model, LLBCSharp.Ty.projMutDataTysAt,
    List.append_nil]

theorem vecPopSig_retMutDataTysAt {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true)
    (name : String) :
    (vecPopSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 0 = [] := by
  have hnb_ret : (LLBCSharp.Ty.sum .unit (LLBCSharp.toSymbolicTy τ)).hasBorrows = Bool.false := by
    simp [LLBCSharp.Ty.hasBorrows, ValidVecElem.hasBorrows_toSymbolicTy hτ]
  dsimp only [vecPopSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
  simp only [LLBCSharp.Ty.mutBorrowDataTysAt,
    LLBCSharp.IrisWP.Ty.directMutDataTysAt_eq_nil_of_hasBorrows_false 0 hnb_ret,
    LLBCSharp.IrisWP.Ty.projMutDataTysAt_eq_nil_of_hasMutBorrows_false 0
      (LLBCSharp.IrisWP.hasMutBorrows_false_of_hasBorrows_false hnb_ret),
    List.append_nil]

theorem vecIndexMutSig_backOutDataTysAt {τ : LLBC.Ty} (_hτ : ValidVecElem τ = Bool.true)
    (name : String) :
    (vecIndexMutSigOf τ name).toSymbolicStub.backOutDataTysAt 0 =
      [.adt "Vec" (.list (tyModel τ))] := by
  simp only [vecIndexMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.backOutDataTysAt,
    List.map, List.flatMap, List.flatten, List.append, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.directMutDataTysAt, beq_self_eq_true, ↓reduceIte, LLBCSharp.eraseTyData,
    vecSpec, LLBC.AdtSpec.name, LLBC.AdtSpec.model, LLBCSharp.Ty.projMutDataTysAt,
    List.append_nil]

theorem vecIndexMutSig_retMutDataTysAt (τ : LLBC.Ty) (name : String) :
    (vecIndexMutSigOf τ name).toSymbolicStub.retTy.mutBorrowDataTysAt 0 =
      [LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ)] := by
  simp [vecIndexMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
    LLBCSharp.Ty.projMutDataTysAt]

/-! ### Pure `ITree` `Core` & `FnLean`/`FnLeanPanic` Models -/

def vecNewCore (τ : LLBC.Ty) : Unit → ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy) :=
  fun _ => .ret []

def vecLenCore (τ : LLBC.Ty) :
    List (tyModel τ).LeanTy → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def vecPushCore (τ : LLBC.Ty) :
    List (tyModel τ).LeanTy × LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) →
      ITree (BaseE ⊕ₑ EmptyE)
        (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [elemToModel τ x]))

def vecPopCore (τ : LLBC.Ty) :
    List (tyModel τ).LeanTy →
      ITree (BaseE ⊕ₑ EmptyE)
        ((Unit ⊕ LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)) ×
          (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy))) :=
  fun xs =>
    if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (modelToElem τ (xs.getLast h)), fun _ => .ret xs.dropLast)

def vecIndexCore (τ : LLBC.Ty) :
    List (tyModel τ).LeanTy × Int →
      ITree (BaseE ⊕ₑ EmptyE) (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ)) :=
  fun p =>
    if p.2 < 0 then ITree.unwind
    else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret (modelToElem τ x))

def vecIndexMutCore (τ : LLBC.Ty) :
    List (tyModel τ).LeanTy × Int →
      ITree (BaseE ⊕ₑ EmptyE)
        ((LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) ×
          (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) →
            ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy))) ⊕
         (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy))) :=
  fun p =>
    if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else
      let i := p.2.toNat
      Option.casesOn p.1[i]?
        (.ret (.inr (fun _ => .ret p.1)))
        (fun x => .ret (.inl (modelToElem τ x, fun x' => .ret (p.1.set i (elemToModel τ x')))))

def vecFreeCore (τ : LLBC.Ty) :
    List (tyModel τ).LeanTy → ITree (BaseE ⊕ₑ EmptyE) Unit :=
  fun _ => .ret ()

def vecNewFnOf (τ : LLBC.Ty) (name : String := "vec_new") :
    LLBCSharp.FnLean EmptyE (vecNewSigOf τ name).toSymbolicStub :=
  fun u =>
    cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
        (UnsafeAutomation.eraseReturn_noRegions (E := EmptyE) rfl).symm)
      (vecNewCore τ u)

def vecLenFnOf (τ : LLBC.Ty) (name : String := "vec_len") :
    LLBCSharp.FnLean EmptyE (vecLenSigOf τ name).toSymbolicStub :=
  fun xs =>
    if hτ : ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
          (by rw [LLBCSharp.EraseReturn,
                UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
                  (vecLenSig_noMut hτ name)]
              rfl))
        (vecLenCore τ xs)
    else
      ITree.abort

def vecPushFnOf (τ : LLBC.Ty) (name : String := "vec_push") :
    LLBCSharp.FnLean EmptyE (vecPushSigOf τ name).toSymbolicStub :=
  fun args =>
    if hτ : ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
          (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (vecPushSig_hasNonStaticMut τ name) rfl rfl
            (vecPushSig_backOutDataTysAt hτ name)).symm)
        (vecPushCore τ args)
    else
      ITree.abort

def vecPopFnOf (τ : LLBC.Ty) (name : String := "vec_pop") :
    LLBCSharp.FnLean EmptyE (vecPopSigOf τ name).toSymbolicStub :=
  fun xs =>
    if hτ : ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
          (UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
            (vecPopSig_hasNonStaticMut τ name) rfl
            (vecPopSig_retMutDataTysAt hτ name)
            (vecPopSig_backOutDataTysAt hτ name)).symm)
        (vecPopCore τ xs)
    else
      ITree.abort

def vecIndexFnOf (τ : LLBC.Ty) (name : String := "vec_index") :
    LLBCSharp.FnLean EmptyE (vecIndexSigOf τ name).toSymbolicStub :=
  fun args =>
    if hτ : ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
          (by rw [LLBCSharp.EraseReturn,
                UnsafeAutomation.hasNonStaticMutSignature_false_of_hasMutSignature_false
                  (vecIndexSig_noMut hτ name)]
              rfl))
        (vecIndexCore τ args)
    else
      ITree.unwind

theorem vecIndexMut_retSum_eq {τ : LLBC.Ty} (hτ : ValidVecElem τ = Bool.true) (name : String) :
    ((LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) ×
        (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ) →
          ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy))) ⊕
      (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy))) =
    (LLBCSharp.EraseReturn EmptyE (vecIndexMutSigOf τ name).toSymbolicStub ⊕
      LLBCSharp.ErasePanicReturn EmptyE (vecIndexMutSigOf τ name).toSymbolicStub) := by
  have hret := UnsafeAutomation.eraseReturn_oneRegion (E := EmptyE)
    (vecIndexMutSig_hasNonStaticMut τ name) rfl
    (vecIndexMutSig_retMutDataTysAt τ name)
    (vecIndexMutSig_backOutDataTysAt hτ name)
  have hpanic : LLBCSharp.ErasePanicReturn EmptyE (vecIndexMutSigOf τ name).toSymbolicStub =
      (Unit → ITree (BaseE ⊕ₑ EmptyE) (List (tyModel τ).LeanTy)) := by
    rw [LLBCSharp.ErasePanicReturn, vecIndexMutSig_hasNonStaticMut τ name]
    change (if Bool.true = Bool.true then
        LLBCSharp.EraseBackClosure EmptyE []
          ((vecIndexMutSigOf τ name).toSymbolicStub.backOutDataTysAt 0)
      else Unit) = _
    rw [ite_eq_left rfl, vecIndexMutSig_backOutDataTysAt hτ name]
  rw [hret, hpanic]
  dsimp only [vecIndexMutSigOf, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.eraseTy, LLBCSharp.EraseBackClosure, LLBCSharp.EraseTupleD, LLBCSharp.eraseDataTy,
    LLBC.ModelTy.LeanTy]
  rw [eraseDataTy_eq_eraseTy (LLBCSharp.toSymbolicTy τ)]

def vecIndexMutFnOf (τ : LLBC.Ty) (name : String := "vec_index_mut") :
    LLBCSharp.FnLeanPanic EmptyE (vecIndexMutSigOf τ name).toSymbolicStub :=
  fun args =>
    if hτ : ValidVecElem τ = Bool.true then
      cast (congrArg (ITree (BaseE ⊕ₑ EmptyE)) (vecIndexMut_retSum_eq hτ name))
        (vecIndexMutCore τ args)
    else
      ITree.abort

def vecFreeFnOf (τ : LLBC.Ty) (name : String := "vec_free") :
    LLBCSharp.FnLean EmptyE (vecFreeSigOf τ name).toSymbolicStub :=
  fun xs =>
    cast (congrArg (ITree (BaseE ⊕ₑ EmptyE))
        (UnsafeAutomation.eraseReturn_noRegions (E := EmptyE) rfl).symm)
      (vecFreeCore τ xs)

theorem vecNewCore_noUnwind (τ : LLBC.Ty) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (vecNewCore τ) :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem vecLenCore_noUnwind (τ : LLBC.Ty) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (vecLenCore τ) :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

theorem vecPushCore_noUnwind (τ : LLBC.Ty) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (vecPushCore τ) :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem vecPopCore_noUnwind (τ : LLBC.Ty)
    [LLBCSharp.HasDeepNoUnwind (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))]
    (helem : ∀ x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ),
      LLBCSharp.HasDeepNoUnwind.deepNoUnwind x := by intro; trivial) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (vecPopCore τ) := by
  intro xs
  dsimp only [vecPopCore]
  split
  · exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
  · exact LLBCSharp.noUnwindWith_ret ⟨helem _, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem vecIndexMutCore_noUnwind (τ : LLBC.Ty)
    [LLBCSharp.HasDeepNoUnwind (LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ))]
    (helem : ∀ x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ),
      LLBCSharp.HasDeepNoUnwind.deepNoUnwind x := by intro; trivial) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (vecIndexMutCore τ) := by
  intro ⟨xs, idx⟩
  dsimp only [vecIndexMutCore]
  by_cases hneg : idx < 0
  · simp only [hneg, ↓reduceIte]
    exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
  · simp only [hneg, ↓reduceIte]
    cases xs[idx.toNat]? with
    | none => exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
    | some _ => exact LLBCSharp.noUnwindWith_ret ⟨helem _, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

theorem vecFreeCore_noUnwind (τ : LLBC.Ty) :
    LLBCSharp.HasDeepNoUnwind.deepNoUnwind (vecFreeCore τ) :=
  fun _ => LLBCSharp.noUnwindWith_ret trivial

/-! ### `ExternFun` Packagers (`*ExternOf`) & `WellFormed` Proofs -/

abbrev vecNewExternOf (τ : LLBC.Ty) (name : String := "vec_new") : ExternFun EmptyE :=
  ExternFun.ofFnLean (vecNewSigOf τ name) (vecNewPLDeclOf τ name) (vecNewFnOf τ name)

abbrev vecLenExternOf (τ : LLBC.Ty) (name : String := "vec_len") : ExternFun EmptyE :=
  ExternFun.ofFnLean (vecLenSigOf τ name) (vecLenPLDeclOf τ name) (vecLenFnOf τ name)

abbrev vecPushExternOf (τ : LLBC.Ty) (name : String := "vec_push") : ExternFun EmptyE :=
  ExternFun.ofFnLean (vecPushSigOf τ name) (vecPushPLDeclOf τ name) (vecPushFnOf τ name)

abbrev vecPopExternOf (τ : LLBC.Ty) (name : String := "vec_pop") : ExternFun EmptyE :=
  ExternFun.ofFnLean (vecPopSigOf τ name) (vecPopPLDeclOf τ name) (vecPopFnOf τ name)

abbrev vecIndexExternOf (τ : LLBC.Ty) (name : String := "vec_index") : ExternFun EmptyE :=
  ExternFun.ofFnLean (vecIndexSigOf τ name) (vecIndexPLDeclOf τ name) (vecIndexFnOf τ name)

abbrev vecIndexMutExternOf (τ : LLBC.Ty) (name : String := "vec_index_mut") : ExternFun EmptyE :=
  ExternFun.ofFnLeanPanic (vecIndexMutSigOf τ name) (vecIndexMutPLDeclOf τ name)
    (vecIndexMutFnOf τ name)

abbrev vecFreeExternOf (τ : LLBC.Ty) (name : String := "vec_free") : ExternFun EmptyE :=
  ExternFun.ofFnLean (vecFreeSigOf τ name) (vecFreePLDeclOf τ name) (vecFreeFnOf τ name)

/-- Bundle all 7 `Vec<τ>` externs with optional custom function names. -/
def vecExternFunsOf (τ : LLBC.Ty)
    (newName : String := "vec_new")
    (lenName : String := "vec_len")
    (pushName : String := "vec_push")
    (popName : String := "vec_pop")
    (indexName : String := "vec_index")
    (indexMutName : String := "vec_index_mut")
    (freeName : String := "vec_free") : List (ExternFun EmptyE) :=
  [vecNewExternOf τ newName, vecLenExternOf τ lenName, vecPushExternOf τ pushName,
   vecPopExternOf τ popName, vecIndexExternOf τ indexName,
   vecIndexMutExternOf τ indexMutName, vecFreeExternOf τ freeName]

theorem vecNew_wellFormed (τ : LLBC.Ty) (name : String := "vec_new") :
    (vecNewExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [vecNewExternOf, ExternFun.ofFnLean, vecNewSigOf, vecNewPLDeclOf, List.map]; decide)

theorem vecLen_wellFormed (τ : LLBC.Ty) (name : String := "vec_len") :
    (vecLenExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [vecLenExternOf, ExternFun.ofFnLean, vecLenSigOf, vecLenPLDeclOf, List.map]; decide)

theorem vecPush_wellFormed (τ : LLBC.Ty) (name : String := "vec_push") :
    (vecPushExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [vecPushExternOf, ExternFun.ofFnLean, vecPushSigOf, vecPushPLDeclOf, List.map]; decide)

theorem vecPop_wellFormed (τ : LLBC.Ty) (name : String := "vec_pop") :
    (vecPopExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [vecPopExternOf, ExternFun.ofFnLean, vecPopSigOf, vecPopPLDeclOf, List.map]; decide)

theorem vecIndex_wellFormed (τ : LLBC.Ty) (name : String := "vec_index") :
    (vecIndexExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [vecIndexExternOf, ExternFun.ofFnLean, vecIndexSigOf, vecIndexPLDeclOf, List.map]; decide)

theorem vecIndexMut_wellFormed (τ : LLBC.Ty) (name : String := "vec_index_mut") :
    (vecIndexMutExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [vecIndexMutExternOf, ExternFun.ofFnLeanPanic, vecIndexMutSigOf,
      vecIndexMutPLDeclOf, List.map]; decide)

theorem vecFree_wellFormed (τ : LLBC.Ty) (name : String := "vec_free") :
    (vecFreeExternOf τ name).WellFormed := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ?_⟩ <;>
    (dsimp only [vecFreeExternOf, ExternFun.ofFnLean, vecFreeSigOf, vecFreePLDeclOf, List.map]; decide)

end SignaturesAndSpecs

/-! ## Section 5: Low-Level `PL` Body Weakest Preconditions -/

section PLBodyWPs

theorem pointsToSlice_triple_elim {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a : PL.Addr) (dq : DFrac) (c₀ c₁ c₂ : PL.Cell) :
    (a ↦slice{dq} [c₀, c₁, c₂] : IProp GF) ⊢
      (a ↦cell{dq} c₀) ∗ (a.shift 1 ↦cell{dq} c₁) ∗ (a.shift 2 ↦cell{dq} c₂) := by
  rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_cons,
    (PL.Iris.pointsToSlice_singleton _ _ _).to_eq, PL.Addr.shift_shift,
    show (1 : Nat) + 1 = 2 from rfl]

theorem pointsToSlice_triple_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a : PL.Addr) (dq : DFrac) (c₀ c₁ c₂ : PL.Cell) :
    (a ↦cell{dq} c₀) ∗ (a.shift 1 ↦cell{dq} c₁) ∗ (a.shift 2 ↦cell{dq} c₂) ⊢
      (a ↦slice{dq} [c₀, c₁, c₂] : IProp GF) := by
  rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_cons,
    (PL.Iris.pointsToSlice_singleton _ _ _).to_eq, PL.Addr.shift_shift,
    show (1 : Nat) + 1 = 2 from rfl]

theorem wp_vecNew_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv} {retBlock : PL.BlockId}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 3) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot, .bot, .bot]) -∗
      ▷ Φ (.val [.lit (.int 0), .lit (.int 0), .lit (.int 0)]) -∗
      WP (PL.Iris.Expr.callWrap [] retBlock 3
          (PL.Iris.toRuntimeStmt calleeEnv (vecNewPLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  iintro Hret_sz Hret_sl HΦ
  dsimp only [vecNewPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hret]; dsimp only
  pl_steps
  iexact HΦ

theorem wp_vecLen_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv} {b_v retBlock : PL.BlockId} {a : PL.Addr}
    {q : Qp} {c₀ c₁ : PL.Cell} {len_xs : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks [(b_v, [.ptr a])] -∗
      (a ↦slice{.own q} [c₀, c₁, .lit (.int (len_xs : Int))]) -∗
      ((a ↦slice{.own q} [c₀, c₁, .lit (.int (len_xs : Int))]) -∗
        Φ (.val [.lit (.int (len_xs : Int))])) -∗
      WP (PL.Iris.Expr.callWrap [b_v] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (vecLenPLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, _⟩ Ha_sl HΦ
  dsimp only [vecLenPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hret]; dsimp only
  pl_steps
  iapply HΦ $$ Ha_sl

theorem wp_vecFree_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv} {b_v b_cap b_buf retBlock : PL.BlockId}
    {c₀ c₂ : PL.Cell} {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hcap : calleeEnv "cap" = some b_cap)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [c₀, .lit (.int 0), c₂]), (b_cap, [.bot]), (b_buf, [.bot])] -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (vecFreePLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, Hbcap_sz, Hbcap_sl, Hbbuf_sz, Hbbuf_sl, _⟩ HΦ
  dsimp only [vecFreePLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hcap, hret]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.RtVal.unit]
  pl_steps
  iexact HΦ

theorem wp_vecFree_pl_body_buf {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv} {b_v b_cap b_buf retBlock bi : PL.BlockId}
    {cap bsz : Nat} {c₂ : PL.Cell} {buf_cells : PL.PLVal}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hcap_pos : 1 ≤ cap) (hlen_buf : buf_cells.length = bsz)
    (hv : calleeEnv "v" = some b_v)
    (hcap : calleeEnv "cap" = some b_cap)
    (hbuf : calleeEnv "buf" = some b_buf)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), c₂]),
         (b_cap, [.bot]), (b_buf, [.bot])] -∗
      (bi ↦sz bsz) -∗
      (⟨bi, 0⟩ ↦slice buf_cells) -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (vecFreePLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, Hbcap_sz, Hbcap_sl, Hbbuf_sz, Hbbuf_sl, _⟩
    Hbi_sz Hbi_sl HΦ
  dsimp only [vecFreePLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hcap, hbuf, hret]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.RtVal.unit]
  pl_steps
  iexact HΦ

theorem wp_vecPop_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_newLen b_off b_buf b_elemPtr retBlock : PL.BlockId} {a : PL.Addr}
    {c₀ c₁ : PL.Cell} {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hlen : calleeEnv "len" = some b_len)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_newLen, [.bot]),
         (b_off, [.bot]), (b_buf, [.bot]), (b_elemPtr, [.bot])] -∗
      (a ↦slice [c₀, c₁, .lit (.int 0)]) -∗
      ((a ↦slice [c₀, c₁, .lit (.int 0)]) -∗
        Φ (.val (.false :: .lit .unit :: List.replicate (τ.sizeof - 1) .bot))) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_len, b_newLen, b_off, b_buf, b_elemPtr]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (vecPopPLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  have hpos := τ.sizeof_pos
  have hmax : max 1 τ.sizeof = τ.sizeof := Nat.max_eq_right hpos
  have hret_sz : (LLBC.Ty.sum .unit τ).sizeof = 1 + τ.sizeof := by
    simp [LLBC.Ty.sizeof, hmax]
  have hne_ret : List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot ≠ [] := by
    intro h; rw [List.replicate_eq_nil_iff] at h; omega
  have hlen_val :
      ([PL.Cell.false, .lit .unit] ++ List.replicate (τ.sizeof - 1) PL.Cell.bot).length =
        (List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot).length := by
    simp [hret_sz]; omega
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hblen_sz, Hblen_sl, Hbnl_sz, Hbnl_sl,
     Hboff_sz, Hboff_sl, Hbbuf_sz, Hbbuf_sl, Hbelem_sz, Hbelem_sl, _⟩ Ha_sl HΦ
  dsimp only [vecPopPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, PL.Operand.sumPad, PL.Operand.sizeof]
  rw [hv, hlen, hret, hmax]; dsimp only
  pl_steps
  iapply HΦ $$ Ha_sl

theorem wp_vecPop_pl_body_cons {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_newLen b_off b_buf b_elemPtr retBlock bi : PL.BlockId}
    {a : PL.Addr} {c₁ : PL.Cell} {new_len : Nat} {vs_last : PL.PLVal}
    (hlen_last : vs_last.length = τ.sizeof)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hnl : calleeEnv "new_len" = some b_newLen) (hoff : calleeEnv "off" = some b_off)
    (hbuf : calleeEnv "buf" = some b_buf) (helem : calleeEnv "elem_ptr" = some b_elemPtr)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz (LLBC.Ty.sum .unit τ).sizeof) -∗
      (⟨retBlock, 0⟩ ↦slice List.replicate (LLBC.Ty.sum .unit τ).sizeof .bot) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_newLen, [.bot]),
         (b_off, [.bot]), (b_buf, [.bot]), (b_elemPtr, [.bot])] -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int ((new_len + 1 : Nat) : Int))]) -∗
      (⟨bi, new_len * τ.sizeof⟩ ↦slice vs_last) -∗
      ((a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int (new_len : Int))]) -∗
        (⟨bi, new_len * τ.sizeof⟩ ↦slice vs_last) -∗
        Φ (.val (.true :: vs_last))) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_len, b_newLen, b_off, b_buf, b_elemPtr]
          retBlock (LLBC.Ty.sum .unit τ).sizeof
          (PL.Iris.toRuntimeStmt calleeEnv (vecPopPLDeclOf τ name).body)) @ st ; E {{ Φ }} := by
  have hpos := τ.sizeof_pos
  have hmax1 : max 1 τ.sizeof = τ.sizeof := Nat.max_eq_right hpos
  have hmax2 : max τ.sizeof 1 = τ.sizeof := Nat.max_eq_left hpos
  have hret_sz : (LLBC.Ty.sum .unit τ).sizeof = 1 + τ.sizeof := by
    simp [LLBC.Ty.sizeof, hmax1]
  have hne_last : vs_last ≠ [] := by intro h; subst h; simp at hlen_last; omega
  have hne_ret : List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot ≠ [] := by
    intro h; rw [List.replicate_eq_nil_iff] at h; omega
  have hlen_val :
      (PL.Cell.true :: vs_last).length =
        (List.replicate (LLBC.Ty.sum .unit τ).sizeof PL.Cell.bot).length := by
    simp [hret_sz, hlen_last]; omega
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hblen_sz, Hblen_sl, Hbnl_sz, Hbnl_sl,
     Hboff_sz, Hboff_sl, Hbbuf_sz, Hbbuf_sl, Hbelem_sz, Hbelem_sl, _⟩ Ha_sl Hlast HΦ
  dsimp only [vecPopPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, PL.Operand.sumPad, PL.Operand.sizeof]
  rw [hv, hlen, hnl, hoff, hbuf, helem, hret, hmax2, Nat.sub_self, List.replicate_zero]
  dsimp only
  pl_steps
  rw [show ((new_len + 1 : Nat) : Int) - 1 = (new_len : Int) by omega]
  dsimp only [PL.PLVal.int]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (new_len : Int) * (τ.sizeof : Int) = ((new_len * τ.sizeof : Nat) : Int) by
      exact (Int.natCast_mul new_len τ.sizeof).symm]
  pl_steps
  simp only [Int.toNat_natCast]
  try rw [show (⟨bi, 0⟩ : PL.Addr).shift (new_len * τ.sizeof) =
      ⟨bi, new_len * τ.sizeof⟩ by simp [PL.Addr.shift]]
  pl_steps
  rw [List.append_nil]
  iapply HΦ $$ Ha_sl Hlast

private theorem list_replicate_add {α : Type} (a : α) :
    ∀ m n : Nat, List.replicate (m + n) a = List.replicate m a ++ List.replicate n a
  | 0, _ => by simp
  | m + 1, n => by rw [Nat.succ_add, List.replicate_succ, list_replicate_add a m n,
    List.replicate_succ, List.cons_append]

theorem twp_vecPush_copy_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty}
    {calleeEnv : PL.Iris.VarEnv}
    {b_cond b_i b_len b_off b_buf b_srcPtr b_newBuf b_dstPtr : PL.BlockId}
    {bi_src bi_dst : PL.BlockId}
    (hcond : calleeEnv "cond" = some b_cond) (hi : calleeEnv "i" = some b_i)
    (hlen : calleeEnv "len" = some b_len) (hoff : calleeEnv "off" = some b_off)
    (hbuf : calleeEnv "buf" = some b_buf) (hsrc : calleeEnv "src_ptr" = some b_srcPtr)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (hdst : calleeEnv "dst_ptr" = some b_dstPtr) :
    ∀ (n_todo idx_cur len_total : Nat) (cells_todo : PL.PLVal),
      len_total = idx_cur + n_todo →
      cells_todo.length = n_todo * τ.sizeof →
      ∀ (c_cond c_off c_src c_dst : PL.Cell) {Φ : PL.Iris.RtVal → IProp GF},
    ⊢@{IProp GF}
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗ (⟨b_i, 0⟩ ↦cell .lit (.int (idx_cur : Int))) -∗
      (⟨b_len, 0⟩ ↦cell .lit (.int (len_total : Int))) -∗ (⟨b_off, 0⟩ ↦cell c_off) -∗
      (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi_src, 0⟩) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_src) -∗
      (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_dst, 0⟩) -∗ (⟨b_dstPtr, 0⟩ ↦cell c_dst) -∗
      (⟨bi_src, idx_cur * τ.sizeof⟩ ↦slice cells_todo) -∗
      (⟨bi_dst, idx_cur * τ.sizeof⟩ ↦slice List.replicate (n_todo * τ.sizeof) .bot) -∗
      (∀ c_off' c_src' c_dst',
        (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗ (⟨b_i, 0⟩ ↦cell .lit (.int (len_total : Int))) -∗
        (⟨b_len, 0⟩ ↦cell .lit (.int (len_total : Int))) -∗ (⟨b_off, 0⟩ ↦cell c_off') -∗
        (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi_src, 0⟩) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_src') -∗
        (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_dst, 0⟩) -∗ (⟨b_dstPtr, 0⟩ ↦cell c_dst') -∗
        (⟨bi_src, idx_cur * τ.sizeof⟩ ↦slice cells_todo) -∗
        (⟨bi_dst, idx_cur * τ.sizeof⟩ ↦slice cells_todo) -∗ Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (vecPushCopyLoopStmt τ)) @ st ; E [{ Φ }] := by
  have hpos := τ.sizeof_pos
  intro n_todo
  induction n_todo with
  | zero =>
    intro idx_cur len_total cells_todo hlen_eq hcells c_cond c_off c_src c_dst Φ
    have hidx : idx_cur = len_total := by omega
    subst hidx
    have hnil : cells_todo = [] := List.eq_nil_of_length_eq_zero (by simpa using hcells)
    subst hnil
    iintro Hbcond Hbi Hblen Hboff Hbbuf Hbsrc Hbnbuf Hbdst Hsrc_sl Hdst_sl HΦ
    dsimp only [vecPushCopyLoopStmt]; iapply twp_pl_loop
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hlen]; dsimp only
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    simp only [PL.PLVal.int, ↓reduceIte]
    pl_steps
    irevert Hdst_sl; rw [Nat.zero_mul, List.replicate_zero]; iintro Hdst_sl
    iapply HΦ $$ %c_off %c_src %c_dst Hbcond Hbi Hblen Hboff Hbbuf Hbsrc Hbnbuf Hbdst
      Hsrc_sl Hdst_sl
  | succ m ih =>
    intro idx_cur len_total cells_todo hlen_eq hcells c_cond c_off c_src c_dst Φ
    let chunk := cells_todo.take τ.sizeof
    let rest := cells_todo.drop τ.sizeof
    have hsplit_c : cells_todo = chunk ++ rest := (List.take_append_drop τ.sizeof cells_todo).symm
    have hmul_succ : (m + 1) * τ.sizeof = τ.sizeof + m * τ.sizeof := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hchunk_len : chunk.length = τ.sizeof := by
      simp [chunk, hcells, hmul_succ]
    have hrest_len : rest.length = m * τ.sizeof := by
      simp [rest, hcells, hmul_succ]
    have hne_chunk : chunk ≠ [] := by intro h; rw [h] at hchunk_len; simp at hchunk_len; omega
    have hne_bot : List.replicate τ.sizeof PL.Cell.bot ≠ [] := by
      intro h; rw [List.replicate_eq_nil_iff] at h; omega
    have hnext_off : (idx_cur + 1) * τ.sizeof = idx_cur * τ.sizeof + τ.sizeof := by
      rw [Nat.add_mul, Nat.one_mul]
    iintro Hbcond Hbi Hblen Hboff Hbbuf Hbsrc Hbnbuf Hbdst Hsrc_sl Hdst_sl HΦ
    irevert Hsrc_sl Hdst_sl
    rw [hsplit_c, hmul_succ, list_replicate_add PL.Cell.bot τ.sizeof (m * τ.sizeof)]
    iintro Hsrc_sl Hdst_sl
    icases (PL.Iris.pointsToSlice_append ⟨bi_src, idx_cur * τ.sizeof⟩ (.own 1) chunk rest).mp
      $$ Hsrc_sl with ⟨Hsrc0, Hsrc_rest⟩
    icases (PL.Iris.pointsToSlice_append ⟨bi_dst, idx_cur * τ.sizeof⟩ (.own 1)
      (List.replicate τ.sizeof .bot) (List.replicate (m * τ.sizeof) .bot)).mp
      $$ Hdst_sl with ⟨Hdst0, Hdst_rest⟩
    irevert Hsrc_rest Hdst_rest
    rw [show (⟨bi_src, idx_cur * τ.sizeof⟩ : PL.Addr).shift chunk.length =
          ⟨bi_src, (idx_cur + 1) * τ.sizeof⟩ by simp [PL.Addr.shift, hchunk_len, hnext_off],
        show (⟨bi_dst, idx_cur * τ.sizeof⟩ : PL.Addr).shift (List.replicate τ.sizeof PL.Cell.bot).length =
          ⟨bi_dst, (idx_cur + 1) * τ.sizeof⟩ by simp [PL.Addr.shift, hnext_off]]
    iintro Hsrc_rest Hdst_rest
    dsimp only [vecPushCopyLoopStmt]; iapply twp_pl_loop
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hlen, hoff, hbuf, hsrc, hnbuf, hdst]; dsimp only
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    have hne : (idx_cur : Int) ≠ (len_total : Int) := by omega
    simp only [hne, PL.PLVal.int, ↓reduceIte]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show (idx_cur : Int) * (τ.sizeof : Int) = ((idx_cur * τ.sizeof : Nat) : Int) by
        exact (Int.natCast_mul idx_cur τ.sizeof).symm]
    dsimp only [PL.PLVal.int]
    pl_steps
    simp only [Int.toNat_natCast]
    try rw [show (⟨bi_src, 0⟩ : PL.Addr).shift (idx_cur * τ.sizeof) =
        ⟨bi_src, idx_cur * τ.sizeof⟩ by simp [PL.Addr.shift]]
    try rw [show (⟨bi_dst, 0⟩ : PL.Addr).shift (idx_cur * τ.sizeof) =
        ⟨bi_dst, idx_cur * τ.sizeof⟩ by simp [PL.Addr.shift]]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show (idx_cur : Int) + 1 = ((idx_cur + 1 : Nat) : Int) by omega]
    dsimp only [PL.PLVal.int]
    iapply PL.Iris.twp_store_cell $$ Hbi; iintro Hbi; iapply PL.Iris.twp_val; dsimp only
    ihave Hih : WP (PL.Iris.toRuntimeStmt calleeEnv (vecPushCopyLoopStmt τ)) @ st ; E [{ Φ }]
        $$ [Hbcond Hbi Hblen Hboff Hbbuf Hbsrc Hbnbuf Hbdst Hsrc_rest Hdst_rest Hsrc0 Hdst0 HΦ]
    · iapply (ih (idx_cur + 1) len_total rest (by omega) hrest_len
        (.lit (.int 0)) (.lit (.int ((idx_cur * τ.sizeof : Nat) : Int)))
        (.ptr ⟨bi_src, idx_cur * τ.sizeof⟩) (.ptr ⟨bi_dst, idx_cur * τ.sizeof⟩))
        $$ Hbcond Hbi Hblen Hboff Hbbuf Hbsrc Hbnbuf Hbdst Hsrc_rest Hdst_rest
      iintro %c_off' %c_src' %c_dst' Hbcond Hbi Hblen Hboff Hbbuf Hbsrc Hbnbuf Hbdst
        Hsrc_rest Hdst_rest
      iapply HΦ $$ %c_off' %c_src' %c_dst' Hbcond Hbi Hblen Hboff Hbbuf Hbsrc Hbnbuf Hbdst
        [Hsrc0 Hsrc_rest] [Hdst0 Hdst_rest]
      · iapply (PL.Iris.pointsToSlice_append ⟨bi_src, idx_cur * τ.sizeof⟩ (.own 1) chunk rest).mpr
        isplitl [Hsrc0]; · iexact Hsrc0
        · rw [show (⟨bi_src, idx_cur * τ.sizeof⟩ : PL.Addr).shift chunk.length =
              ⟨bi_src, (idx_cur + 1) * τ.sizeof⟩ by simp [PL.Addr.shift, hchunk_len, hnext_off]]
          iexact Hsrc_rest
      · iapply (PL.Iris.pointsToSlice_append ⟨bi_dst, idx_cur * τ.sizeof⟩ (.own 1) chunk rest).mpr
        isplitl [Hdst0]; · iexact Hdst0
        · rw [show (⟨bi_dst, idx_cur * τ.sizeof⟩ : PL.Addr).shift chunk.length =
              ⟨bi_dst, (idx_cur + 1) * τ.sizeof⟩ by simp [PL.Addr.shift, hchunk_len, hnext_off]]
          iexact Hdst_rest
    irevert Hih
    dsimp only [vecPushCopyLoopStmt, PL.Iris.toRuntimeStmt,
      PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hlen, hoff, hbuf, hsrc, hnbuf, hdst]; dsimp only
    iintro Hih; iexact Hih

theorem twp_vecPush_tail {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_len b_off b_elemPtr b_newLen retBlock bi : PL.BlockId}
    {a : PL.Addr} {vs_x slot_vs : PL.PLVal}
    {c_buf c_off c_elem c_nl c₁ : PL.Cell} {len_xs : Nat}
    (hlen_x : vs_x.length = τ.sizeof) (hlen_slot : slot_vs.length = τ.sizeof)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hlen : calleeEnv "len" = some b_len)
    (hoff : calleeEnv "off" = some b_off) (helem : calleeEnv "elem_ptr" = some b_elemPtr)
    (hnl : calleeEnv "new_len" = some b_newLen) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_x, 0⟩ ↦slice vs_x) -∗
      (⟨b_buf, 0⟩ ↦cell c_buf) -∗ (⟨b_len, 0⟩ ↦cell .lit (.int (len_xs : Int))) -∗
      (⟨b_off, 0⟩ ↦cell c_off) -∗ (⟨b_elemPtr, 0⟩ ↦cell c_elem) -∗
      (⟨b_newLen, 0⟩ ↦cell c_nl) -∗ (⟨retBlock, 0⟩ ↦cell .bot) -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int (len_xs : Int))]) -∗
      (⟨bi, len_xs * τ.sizeof⟩ ↦slice slot_vs) -∗
      ((⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_x, 0⟩ ↦slice vs_x) -∗
       (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_len, 0⟩ ↦cell .lit (.int (len_xs : Int))) -∗
       (⟨b_off, 0⟩ ↦cell .lit (.int ((len_xs * τ.sizeof : Nat) : Int))) -∗
       (⟨b_elemPtr, 0⟩ ↦cell .ptr ⟨bi, len_xs * τ.sizeof⟩) -∗
       (⟨b_newLen, 0⟩ ↦cell .lit (.int ((len_xs + 1 : Nat) : Int))) -∗
       (⟨retBlock, 0⟩ ↦cell .lit .unit) -∗
       (a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int ((len_xs + 1 : Nat) : Int))]) -∗
       (⟨bi, len_xs * τ.sizeof⟩ ↦slice vs_x) -∗
       Φ (.eff .ret)) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (vecPushTailPL τ)) @ st ; E [{ Φ }] := by
  have hpos := τ.sizeof_pos
  have hne_x : vs_x ≠ [] := by intro h; subst h; simp at hlen_x; omega
  have hne_slot : slot_vs ≠ [] := by intro h; subst h; simp at hlen_slot; omega
  iintro Hbv_c Hbx_sl Hbbuf_c Hblen_c Hboff_c Hbelem_c Hbnl_c Hret_c Ha_sl Hslot HΦ
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) c₁
    (.lit (.int (len_xs : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecPushTailPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hx, hbuf, hlen, hoff, helem, hnl, hret]; dsimp only
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (len_xs : Int) * (τ.sizeof : Int) = ((len_xs * τ.sizeof : Nat) : Int) by
      exact (Int.natCast_mul len_xs τ.sizeof).symm]
  dsimp only [PL.PLVal.int]
  pl_steps
  rw [Int.toNat_natCast]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (len_xs : Int) + 1 = ((len_xs + 1 : Nat) : Int) by omega]
  try dsimp only [PL.PLVal.int]
  pl_steps
  ihave Ha_back : a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int ((len_xs + 1 : Nat) : Int))]
      $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply HΦ $$ Hbv_c Hbx_sl Hbbuf_c Hblen_c Hboff_c Hbelem_c Hbnl_c Hret_c Ha_back Hslot

private theorem ownBlocks_vecPush_frame_elim {hlc : HasLC} {GF : BundledGFunctors}
    [PL.Iris.PLGS hlc GF]
    (b_v b_x : PL.BlockId) (c_v : PL.Cell) (vs_x : PL.PLVal)
    (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : PL.BlockId)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : PL.Cell) :
    PL.Iris.ownBlocks
      [(b_v, [c_v]), (b_x, vs_x), (b1, [c1]), (b2, [c2]), (b3, [c3]), (b4, [c4]),
       (b5, [c5]), (b6, [c6]), (b7, [c7]), (b8, [c8]), (b9, [c9]), (b10, [c10]),
       (b11, [c11]), (b12, [c12]), (b13, [c13])] ⊢@{IProp GF}
      (b_v ↦sz 1) ∗ (⟨b_v, 0⟩ ↦cell c_v) ∗
      (b_x ↦sz vs_x.length) ∗ (⟨b_x, 0⟩ ↦slice vs_x) ∗
      (b1 ↦sz 1) ∗ (⟨b1, 0⟩ ↦cell c1) ∗ (b2 ↦sz 1) ∗ (⟨b2, 0⟩ ↦cell c2) ∗
      (b3 ↦sz 1) ∗ (⟨b3, 0⟩ ↦cell c3) ∗ (b4 ↦sz 1) ∗ (⟨b4, 0⟩ ↦cell c4) ∗
      (b5 ↦sz 1) ∗ (⟨b5, 0⟩ ↦cell c5) ∗ (b6 ↦sz 1) ∗ (⟨b6, 0⟩ ↦cell c6) ∗
      (b7 ↦sz 1) ∗ (⟨b7, 0⟩ ↦cell c7) ∗ (b8 ↦sz 1) ∗ (⟨b8, 0⟩ ↦cell c8) ∗
      (b9 ↦sz 1) ∗ (⟨b9, 0⟩ ↦cell c9) ∗ (b10 ↦sz 1) ∗ (⟨b10, 0⟩ ↦cell c10) ∗
      (b11 ↦sz 1) ∗ (⟨b11, 0⟩ ↦cell c11) ∗ (b12 ↦sz 1) ∗ (⟨b12, 0⟩ ↦cell c12) ∗
      (b13 ↦sz 1) ∗ (⟨b13, 0⟩ ↦cell c13) := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length,
    (PL.Iris.pointsToSlice_singleton _ _ _).to_eq]
  iintro ⟨Hs_v, Hc_v, Hs_x, Hsl_x, Hs1, Hc1, Hs2, Hc2, Hs3, Hc3, Hs4, Hc4, Hs5, Hc5,
    Hs6, Hc6, Hs7, Hc7, Hs8, Hc8, Hs9, Hc9, Hs10, Hc10, Hs11, Hc11, Hs12, Hc12, Hs13, Hc13, _⟩
  iframe Hs_v Hc_v Hs_x Hsl_x Hs1 Hc1 Hs2 Hc2 Hs3 Hc3 Hs4 Hc4 Hs5 Hc5
    Hs6 Hc6 Hs7 Hc7 Hs8 Hc8 Hs9 Hc9 Hs10 Hc10 Hs11 Hc11 Hs12 Hc12 Hs13 Hc13

private theorem ownBlocks_vecPush_frame_intro {hlc : HasLC} {GF : BundledGFunctors}
    [PL.Iris.PLGS hlc GF]
    (b_v b_x : PL.BlockId) (c_v : PL.Cell) (vs_x : PL.PLVal)
    (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : PL.BlockId)
    (c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : PL.Cell) :
    ⊢@{IProp GF}
      (b_v ↦sz 1) -∗ (⟨b_v, 0⟩ ↦cell c_v) -∗
      (b_x ↦sz vs_x.length) -∗ (⟨b_x, 0⟩ ↦slice vs_x) -∗
      (b1 ↦sz 1) -∗ (⟨b1, 0⟩ ↦cell c1) -∗ (b2 ↦sz 1) -∗ (⟨b2, 0⟩ ↦cell c2) -∗
      (b3 ↦sz 1) -∗ (⟨b3, 0⟩ ↦cell c3) -∗ (b4 ↦sz 1) -∗ (⟨b4, 0⟩ ↦cell c4) -∗
      (b5 ↦sz 1) -∗ (⟨b5, 0⟩ ↦cell c5) -∗ (b6 ↦sz 1) -∗ (⟨b6, 0⟩ ↦cell c6) -∗
      (b7 ↦sz 1) -∗ (⟨b7, 0⟩ ↦cell c7) -∗ (b8 ↦sz 1) -∗ (⟨b8, 0⟩ ↦cell c8) -∗
      (b9 ↦sz 1) -∗ (⟨b9, 0⟩ ↦cell c9) -∗ (b10 ↦sz 1) -∗ (⟨b10, 0⟩ ↦cell c10) -∗
      (b11 ↦sz 1) -∗ (⟨b11, 0⟩ ↦cell c11) -∗ (b12 ↦sz 1) -∗ (⟨b12, 0⟩ ↦cell c12) -∗
      (b13 ↦sz 1) -∗ (⟨b13, 0⟩ ↦cell c13) -∗
      PL.Iris.ownBlocks
        [(b_v, [c_v]), (b_x, vs_x), (b1, [c1]), (b2, [c2]), (b3, [c3]), (b4, [c4]),
         (b5, [c5]), (b6, [c6]), (b7, [c7]), (b8, [c8]), (b9, [c9]), (b10, [c10]),
         (b11, [c11]), (b12, [c12]), (b13, [c13])] := by
  iintro Hs_v Hc_v Hs_x Hsl_x
    Hs1 Hc1 Hs2 Hc2 Hs3 Hc3 Hs4 Hc4 Hs5 Hc5 Hs6 Hc6 Hs7 Hc7
    Hs8 Hc8 Hs9 Hc9 Hs10 Hc10 Hs11 Hc11 Hs12 Hc12 Hs13 Hc13
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length,
    (PL.Iris.pointsToSlice_singleton _ _ _).to_eq]
  iframe Hs_v Hc_v Hs_x Hsl_x Hs1 Hc1 Hs2 Hc2 Hs3 Hc3 Hs4 Hc4 Hs5 Hc5
    Hs6 Hc6 Hs7 Hc7 Hs8 Hc8 Hs9 Hc9 Hs10 Hc10 Hs11 Hc11 Hs12 Hc12 Hs13 Hc13

theorem wp_vecPush_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_len b_cond b_newCap b_allocSz b_newBuf b_i b_off
     b_srcPtr b_dstPtr b_elemPtr b_newLen retBlock : PL.BlockId}
    {a : PL.Addr} {vs_x : PL.PLVal} (hlen_x : vs_x.length = τ.sizeof)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (hoff : calleeEnv "off" = some b_off)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_x, vs_x), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_allocSz, [.bot]),
         (b_newBuf, [.bot]), (b_i, [.bot]), (b_off, [.bot]), (b_srcPtr, [.bot]),
         (b_dstPtr, [.bot]), (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [.lit (.int 0), .lit (.int 0), .lit (.int 0)]) -∗
      (∀ bi_new, (bi_new ↦sz τ.sizeof) -∗ (⟨bi_new, 0⟩ ↦slice vs_x) -∗
        (a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int 1), .lit (.int 1)]) -∗
        ▷ Φ (.val [.lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_allocSz, b_newBuf,
           b_i, b_off, b_srcPtr, b_dstPtr, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv (vecPushPLDeclOf τ name).body))
          @ st ; E {{ Φ }} := by
  iintro Hret_sz Hret_sl Hblocks Ha_sl HΦ
  icases (ownBlocks_vecPush_frame_elim b_v b_x (.ptr a) vs_x b_buf b_cap b_len b_cond
    b_newCap b_allocSz b_newBuf b_i b_off b_srcPtr b_dstPtr b_elemPtr b_newLen
    .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot) $$ Hblocks with
    ⟨Hbv_sz, Hbv_c, Hbx_sz, Hbx_sl, Hbbuf_sz, Hbbuf_c, Hbcap_sz, Hbcap_c,
     Hblen_sz, Hblen_c, Hbcond_sz, Hbcond_c, HbnC_sz, HbnC_c, Hbasz_sz, Hbasz_c,
     Hbnbuf_sz, Hbnbuf_c, Hbi_sz, Hbi_c, Hboff_sz, Hboff_c, Hbsrc_sz, Hbsrc_c,
     Hbdst_sz, Hbdst_c, Hbelem_sz, Hbelem_c, Hbnl_sz, Hbnl_c⟩
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  icases (pointsToSlice_triple_elim a (.own 1) (.lit (.int 0)) (.lit (.int 0)) (.lit (.int 0)))
    $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecPushPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hlen, hcond, hnbuf]; dsimp only
  pl_bind; iapply _root_.Iris.twp.to_wp
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [PL.PLVal.int, ↓reduceIte]
  pl_steps
  iintro %bi_new Hbi_new_sz Hbi_new_sl
  rw [Int.toNat_natCast]
  try pl_step; try pl_step; try pl_step; try rw [PL.Addr.shift_zero]
  try pl_step; try pl_step; try pl_step; try pl_step
  try pl_step; try pl_step; try pl_step; try pl_step
  try pl_step; try pl_step; try pl_step; try pl_step
  try rw [PL.Addr.shift_zero]
  try dsimp only
  ihave Ha_mid : a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int 1), .lit (.int ((0 : Nat) : Int))]
      $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  ihave Hslot : ⟨bi_new, 0 * τ.sizeof⟩ ↦slice List.replicate τ.sizeof PL.Cell.bot
      $$ [Hbi_new_sl]
  · rw [Nat.zero_mul]; iexact Hbi_new_sl
  iapply (twp_vecPush_tail (len_xs := 0) hlen_x (List.length_replicate)
      hv hx hbuf hlen hoff helem hnl hret)
    $$ Hbv_c Hbx_sl Hbbuf_c Hblen_c Hboff_c Hbelem_c Hbnl_c Hret_c Ha_mid Hslot
  iintro Hbv_c Hbx_sl Hbbuf_c Hblen_c Hboff_c Hbelem_c Hbnl_c Hret_c Ha_back Hslot
  irevert Hboff_c Hbelem_c Hslot; rw [Nat.zero_mul]; iintro Hboff_c Hbelem_c Hslot
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [.ptr a]), (b_x, vs_x), (b_buf, [.ptr ⟨bi_new, 0⟩]), (b_cap, [.lit (.int 0)]),
     (b_len, [.lit (.int 0)]), (b_cond, [.lit (.int 1)]), (b_newCap, [.bot]),
     (b_allocSz, [.bot]), (b_newBuf, [.ptr ⟨bi_new, 0⟩]), (b_i, [.bot]),
     (b_off, [.lit (.int 0)]), (b_srcPtr, [.bot]),
     (b_dstPtr, [.bot]), (b_elemPtr, [.ptr ⟨bi_new, 0⟩]),
     (b_newLen, [.lit (.int 1)])]
    (localBlocks := [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_allocSz, b_newBuf,
                     b_i, b_off, b_srcPtr, b_dstPtr, b_elemPtr, b_newLen])
    (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
    [Hbv_sz Hbv_c Hbx_sz Hbx_sl Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c
     Hbcond_sz Hbcond_c HbnC_sz HbnC_c Hbasz_sz Hbasz_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c
     Hboff_sz Hboff_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c]
    Hret_sz [Hret_c] (HΦ $$ %bi_new Hbi_new_sz Hslot Ha_back)
  · irevert Hblen_c Hboff_c Hbnl_c
    rw [show ((0 : Nat) : Int) = 0 from rfl, show ((0 + 1 : Nat) : Int) = 1 from rfl]
    iintro Hblen_c Hboff_c Hbnl_c
    iapply ownBlocks_vecPush_frame_intro $$
      Hbv_sz Hbv_c Hbx_sz Hbx_sl Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c
      Hbcond_sz Hbcond_c HbnC_sz HbnC_c Hbasz_sz Hbasz_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c
      Hboff_sz Hboff_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) _).mpr $$ Hret_c

theorem wp_vecPush_pl_body_spare {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_len b_cond b_newCap b_allocSz b_newBuf b_i b_off
     b_srcPtr b_dstPtr b_elemPtr b_newLen retBlock bi : PL.BlockId}
    {a : PL.Addr} {vs_x slot_vs : PL.PLVal} {cap len_xs : Nat}
    (hlt : len_xs < cap) (hlen_x : vs_x.length = τ.sizeof) (hlen_slot : slot_vs.length = τ.sizeof)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hoff : calleeEnv "off" = some b_off) (helem : calleeEnv "elem_ptr" = some b_elemPtr)
    (hnl : calleeEnv "new_len" = some b_newLen) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_x, vs_x), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_allocSz, [.bot]),
         (b_newBuf, [.bot]), (b_i, [.bot]), (b_off, [.bot]), (b_srcPtr, [.bot]),
         (b_dstPtr, [.bot]), (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (len_xs : Int))]) -∗
      (⟨bi, len_xs * τ.sizeof⟩ ↦slice slot_vs) -∗
      ((⟨bi, len_xs * τ.sizeof⟩ ↦slice vs_x) -∗
        (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int ((len_xs + 1 : Nat) : Int))]) -∗
        ▷ Φ (.val [.lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_allocSz, b_newBuf,
           b_i, b_off, b_srcPtr, b_dstPtr, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv (vecPushPLDeclOf τ name).body))
          @ st ; E {{ Φ }} := by
  iintro Hret_sz Hret_sl Hblocks Ha_sl Hslot HΦ
  icases (ownBlocks_vecPush_frame_elim b_v b_x (.ptr a) vs_x b_buf b_cap b_len b_cond
    b_newCap b_allocSz b_newBuf b_i b_off b_srcPtr b_dstPtr b_elemPtr b_newLen
    .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot) $$ Hblocks with
    ⟨Hbv_sz, Hbv_c, Hbx_sz, Hbx_sl, Hbbuf_sz, Hbbuf_c, Hbcap_sz, Hbcap_c,
     Hblen_sz, Hblen_c, Hbcond_sz, Hbcond_c, HbnC_sz, HbnC_c, Hbasz_sz, Hbasz_c,
     Hbnbuf_sz, Hbnbuf_c, Hbi_sz, Hbi_c, Hboff_sz, Hboff_c, Hbsrc_sz, Hbsrc_c,
     Hbdst_sz, Hbdst_c, Hbelem_sz, Hbelem_c, Hbnl_sz, Hbnl_c⟩
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (len_xs : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecPushPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hlen, hcond]; dsimp only
  pl_bind; iapply _root_.Iris.twp.to_wp
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (if (len_xs : Int) = (cap : Int) then (1 : Int) else 0) = 0 from ite_eq_right (by omega)]
  dsimp only [PL.PLVal.int]
  try pl_step; try pl_step; try pl_step; try pl_step
  try pl_step; try pl_step; try pl_step; try pl_step
  try dsimp only
  ihave Ha_mid : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (len_xs : Int))]
      $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply (twp_vecPush_tail (len_xs := len_xs) hlen_x hlen_slot
      hv hx hbuf hlen hoff helem hnl hret)
    $$ Hbv_c Hbx_sl Hbbuf_c Hblen_c Hboff_c Hbelem_c Hbnl_c Hret_c Ha_mid Hslot
  iintro Hbv_c Hbx_sl Hbbuf_c Hblen_c Hboff_c Hbelem_c Hbnl_c Hret_c Ha_back Hslot
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [.ptr a]), (b_x, vs_x), (b_buf, [.ptr ⟨bi, 0⟩]), (b_cap, [.lit (.int (cap : Int))]),
     (b_len, [.lit (.int (len_xs : Int))]), (b_cond, [.lit (.int 0)]), (b_newCap, [.bot]),
     (b_allocSz, [.bot]), (b_newBuf, [.bot]), (b_i, [.bot]),
     (b_off, [.lit (.int ((len_xs * τ.sizeof : Nat) : Int))]), (b_srcPtr, [.bot]),
     (b_dstPtr, [.bot]), (b_elemPtr, [.ptr ⟨bi, len_xs * τ.sizeof⟩]),
     (b_newLen, [.lit (.int ((len_xs + 1 : Nat) : Int))])]
    (localBlocks := [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_allocSz, b_newBuf,
                     b_i, b_off, b_srcPtr, b_dstPtr, b_elemPtr, b_newLen])
    (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
    [Hbv_sz Hbv_c Hbx_sz Hbx_sl Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c
     Hbcond_sz Hbcond_c HbnC_sz HbnC_c Hbasz_sz Hbasz_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c
     Hboff_sz Hboff_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c]
    Hret_sz [Hret_c] (HΦ $$ Hslot Ha_back)
  · iapply ownBlocks_vecPush_frame_intro $$
      Hbv_sz Hbv_c Hbx_sz Hbx_sl Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c
      Hbcond_sz Hbcond_c HbnC_sz HbnC_c Hbasz_sz Hbasz_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c
      Hboff_sz Hboff_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) _).mpr $$ Hret_c

private theorem twp_vecPush_grow_branch {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_buf b_cap b_len b_cond b_newCap b_allocSz b_newBuf b_i b_off
     b_srcPtr b_dstPtr bi : PL.BlockId}
    {a : PL.Addr} {cap : Nat} {old_cells : PL.PLVal}
    (hcap_pos : 1 ≤ cap) (hlen_old : old_cells.length = cap * τ.sizeof)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hbuf : calleeEnv "buf" = some b_buf)
    (hcap : calleeEnv "cap" = some b_cap) (hlen : calleeEnv "len" = some b_len)
    (hcond : calleeEnv "cond" = some b_cond) (hnC : calleeEnv "new_cap" = some b_newCap)
    (hasz : calleeEnv "alloc_sz" = some b_allocSz) (hnbuf : calleeEnv "new_buf" = some b_newBuf)
    (hi : calleeEnv "i" = some b_i) (hoff : calleeEnv "off" = some b_off)
    (hsrc : calleeEnv "src_ptr" = some b_srcPtr) (hdst : calleeEnv "dst_ptr" = some b_dstPtr) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗
      (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
      (⟨b_len, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
      (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗ (⟨b_newCap, 0⟩ ↦cell .bot) -∗
      (⟨b_allocSz, 0⟩ ↦cell .bot) -∗ (⟨b_newBuf, 0⟩ ↦cell .bot) -∗
      (⟨b_i, 0⟩ ↦cell .bot) -∗ (⟨b_off, 0⟩ ↦cell .bot) -∗
      (⟨b_srcPtr, 0⟩ ↦cell .bot) -∗ (⟨b_dstPtr, 0⟩ ↦cell .bot) -∗
      (a ↦cell .ptr ⟨bi, 0⟩) -∗ (a.shift 1 ↦cell .lit (.int (cap : Int))) -∗
      (bi ↦sz (cap * τ.sizeof)) -∗ (⟨bi, 0⟩ ↦slice old_cells) -∗
      (∀ bi_new c_off' c_src' c_dst',
        (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗
        (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
        (⟨b_len, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
        (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗
        (⟨b_newCap, 0⟩ ↦cell .lit (.int ((2 * cap : Nat) : Int))) -∗
        (⟨b_allocSz, 0⟩ ↦cell .lit (.int ((2 * cap * τ.sizeof : Nat) : Int))) -∗
        (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (⟨b_i, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
        (⟨b_off, 0⟩ ↦cell c_off') -∗
        (⟨b_srcPtr, 0⟩ ↦cell c_src') -∗ (⟨b_dstPtr, 0⟩ ↦cell c_dst') -∗
        (a ↦cell .ptr ⟨bi_new, 0⟩) -∗ (a.shift 1 ↦cell .lit (.int ((2 * cap : Nat) : Int))) -∗
        (bi_new ↦sz (2 * cap * τ.sizeof)) -∗ (⟨bi_new, 0⟩ ↦slice old_cells) -∗
        (⟨bi_new, cap * τ.sizeof⟩ ↦slice List.replicate τ.sizeof .bot) -∗
        (⟨bi_new, (cap + 1) * τ.sizeof⟩ ↦slice
          List.replicate ((2 * cap - (cap + 1)) * τ.sizeof) .bot) -∗
        Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv (vecPushGrowBranchPL τ)) @ st ; E [{ Φ }] := by
  iintro Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbasz_c Hbnbuf_c Hbi_c Hboff_c
    Hbsrc_c Hbdst_c Ha0 Ha1 Hbi_sz Hbi_sl HΦ
  dsimp only [vecPushGrowBranchPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hnC, hasz, hnbuf, hi]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (cap : Int) * 2 = ((2 * cap : Nat) : Int) by omega]
  dsimp only [PL.PLVal.int]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show ((2 * cap : Nat) : Int) * (τ.sizeof : Int) = ((2 * cap * τ.sizeof : Nat) : Int) by
      exact (Int.natCast_mul (2 * cap) τ.sizeof).symm]
  dsimp only [PL.PLVal.int]
  pl_steps
  iintro %bi_new Hbi_new_sz Hbi_new_sl
  rw [Int.toNat_natCast]
  have hcap_split : 2 * cap * τ.sizeof =
      cap * τ.sizeof + (τ.sizeof + (2 * cap - (cap + 1)) * τ.sizeof) := by
    have h1 : 2 * cap = cap + (1 + (2 * cap - (cap + 1))) := by omega
    calc 2 * cap * τ.sizeof
        = (cap + (1 + (2 * cap - (cap + 1)))) * τ.sizeof := by rw [← h1]
      _ = cap * τ.sizeof + (τ.sizeof + (2 * cap - (cap + 1)) * τ.sizeof) := by
          simp only [Nat.add_mul, Nat.one_mul]
  have hrep_eq : List.replicate (2 * cap * τ.sizeof) PL.Cell.bot =
      List.replicate (cap * τ.sizeof) .bot ++
        (List.replicate τ.sizeof .bot ++
          List.replicate ((2 * cap - (cap + 1)) * τ.sizeof) .bot) := by
    rw [hcap_split, list_replicate_add, list_replicate_add]
  irevert Hbi_new_sl; rw [hrep_eq]; iintro Hbi_new_sl
  icases (PL.Iris.pointsToSlice_append ⟨bi_new, 0⟩ (.own 1)
    (List.replicate (cap * τ.sizeof) .bot)
    (List.replicate τ.sizeof .bot ++
      List.replicate ((2 * cap - (cap + 1)) * τ.sizeof) .bot)).mp $$ Hbi_new_sl
    with ⟨Hnew_pre, Hnew_rest⟩
  irevert Hnew_rest
  rw [List.length_replicate, show (⟨bi_new, 0⟩ : PL.Addr).shift (cap * τ.sizeof) =
      ⟨bi_new, cap * τ.sizeof⟩ by simp [PL.Addr.shift]]
  iintro Hnew_rest
  icases (PL.Iris.pointsToSlice_append ⟨bi_new, cap * τ.sizeof⟩ (.own 1)
    (List.replicate τ.sizeof .bot)
    (List.replicate ((2 * cap - (cap + 1)) * τ.sizeof) .bot)).mp $$ Hnew_rest
    with ⟨Hnew_slot, Hnew_spare⟩
  irevert Hnew_spare
  rw [List.length_replicate, show (⟨bi_new, cap * τ.sizeof⟩ : PL.Addr).shift τ.sizeof =
      ⟨bi_new, (cap + 1) * τ.sizeof⟩ by simp [PL.Addr.shift, Nat.add_mul, Nat.one_mul]]
  iintro Hnew_spare
  try pl_step; try pl_step; try pl_step; try pl_step
  ihave Hbi_c' : ⟨b_i, 0⟩ ↦cell .lit (.int ((0 : Nat) : Int)) $$ [Hbi_c]
  · iexact Hbi_c
  ihave Hbi_sl0 : ⟨bi, 0 * τ.sizeof⟩ ↦slice old_cells $$ [Hbi_sl]
  · rw [Nat.zero_mul]; iexact Hbi_sl
  ihave Hnew_pre0 : ⟨bi_new, 0 * τ.sizeof⟩ ↦slice List.replicate (cap * τ.sizeof) .bot
      $$ [Hnew_pre]
  · rw [Nat.zero_mul]; iexact Hnew_pre
  try iapply PL.Iris.twp_seq
  iapply (twp_vecPush_copy_loop hcond hi hlen hoff hbuf hsrc hnbuf hdst
      cap 0 cap old_cells (by omega) hlen_old (.lit (.int 1)) .bot .bot .bot)
    $$ Hbcond_c Hbi_c' Hblen_c Hboff_c Hbbuf_c Hbsrc_c Hbnbuf_c Hbdst_c Hbi_sl0 Hnew_pre0
  iintro %c_off' %c_src' %c_dst' Hbcond_c Hbi_c Hblen_c Hboff_c Hbbuf_c Hbsrc_c Hbnbuf_c Hbdst_c
    Hbi_sl0 Hnew_pre0
  irevert Hbi_sl0 Hnew_pre0; rw [Nat.zero_mul]; iintro Hbi_sl Hnew_pre
  try dsimp only [PL.Iris.RtVal.unit]
  try dsimp
  pl_steps
  try dsimp only [PL.Iris.RtVal.unit]
  try dsimp
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  rw [show (a.shift 1 : PL.Addr) = { blockId := a.blockId, offset := a.offset + 1 } from rfl]
  pl_steps
  iapply HΦ $$ %bi_new %c_off' %c_src' %c_dst'
    Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbasz_c Hbnbuf_c Hbi_c Hboff_c
    Hbsrc_c Hbdst_c Ha0 Ha1 Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare

theorem wp_vecPush_pl_body_grow {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty} {name : String}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_len b_cond b_newCap b_allocSz b_newBuf b_i b_off
     b_srcPtr b_dstPtr b_elemPtr b_newLen retBlock bi : PL.BlockId}
    {a : PL.Addr} {cap : Nat} {vs_x old_cells : PL.PLVal}
    (hcap_pos : 1 ≤ cap) (hlen_x : vs_x.length = τ.sizeof)
    (hlen_old : old_cells.length = cap * τ.sizeof)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hnC : calleeEnv "new_cap" = some b_newCap) (hasz : calleeEnv "alloc_sz" = some b_allocSz)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (hi : calleeEnv "i" = some b_i)
    (hoff : calleeEnv "off" = some b_off) (hsrc : calleeEnv "src_ptr" = some b_srcPtr)
    (hdst : calleeEnv "dst_ptr" = some b_dstPtr) (helem : calleeEnv "elem_ptr" = some b_elemPtr)
    (hnl : calleeEnv "new_len" = some b_newLen) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_x, vs_x), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_allocSz, [.bot]),
         (b_newBuf, [.bot]), (b_i, [.bot]), (b_off, [.bot]), (b_srcPtr, [.bot]),
         (b_dstPtr, [.bot]), (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (cap : Int))]) -∗
      (bi ↦sz (cap * τ.sizeof)) -∗ (⟨bi, 0⟩ ↦slice old_cells) -∗
      (∀ bi_new, (bi_new ↦sz (2 * cap * τ.sizeof)) -∗ (⟨bi_new, 0⟩ ↦slice old_cells) -∗
        (⟨bi_new, cap * τ.sizeof⟩ ↦slice vs_x) -∗
        (⟨bi_new, (cap + 1) * τ.sizeof⟩ ↦slice
          List.replicate ((2 * cap - (cap + 1)) * τ.sizeof) .bot) -∗
        (a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int ((2 * cap : Nat) : Int)),
          .lit (.int ((cap + 1 : Nat) : Int))]) -∗
        ▷ Φ (.val [.lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_allocSz, b_newBuf,
           b_i, b_off, b_srcPtr, b_dstPtr, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv (vecPushPLDeclOf τ name).body))
          @ st ; E {{ Φ }} := by
  iintro Hret_sz Hret_sl Hblocks Ha_sl Hbi_sz_old Hbi_sl_old HΦ
  icases (ownBlocks_vecPush_frame_elim b_v b_x (.ptr a) vs_x b_buf b_cap b_len b_cond
    b_newCap b_allocSz b_newBuf b_i b_off b_srcPtr b_dstPtr b_elemPtr b_newLen
    .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot .bot) $$ Hblocks with
    ⟨Hbv_sz, Hbv_c, Hbx_sz, Hbx_sl, Hbbuf_sz, Hbbuf_c, Hbcap_sz, Hbcap_c,
     Hblen_sz, Hblen_c, Hbcond_sz, Hbcond_c, HbnC_sz, HbnC_c, Hbasz_sz, Hbasz_c,
     Hbnbuf_sz, Hbnbuf_c, Hbi_sz, Hbi_c, Hboff_sz, Hboff_c, Hbsrc_sz, Hbsrc_c,
     Hbdst_sz, Hbdst_c, Hbelem_sz, Hbelem_c, Hbnl_sz, Hbnl_c⟩
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (cap : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecPushPLDeclOf, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hlen, hcond]; dsimp only
  pl_bind; iapply _root_.Iris.twp.to_wp
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [PL.PLVal.int, ↓reduceIte]
  try pl_step; try pl_step; try pl_step; try pl_step
  try pl_step; try pl_step; try pl_step; try pl_step
  try dsimp only [PL.Iris.EctxItem.fillItem]
  try iapply (PL.Iris.twp_ite_true (by omega))
  iapply (twp_vecPush_grow_branch hcap_pos hlen_old hv hbuf hcap hlen hcond hnC hasz hnbuf
      hi hoff hsrc hdst)
    $$ Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbasz_c Hbnbuf_c Hbi_c Hboff_c
      Hbsrc_c Hbdst_c Ha0 Ha1 Hbi_sz_old Hbi_sl_old
  iintro %bi_new %c_off' %c_src' %c_dst'
    Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbasz_c Hbnbuf_c Hbi_c Hboff_c
    Hbsrc_c Hbdst_c Ha0 Ha1 Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare
  dsimp only
  ihave Ha_mid : a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int ((2 * cap : Nat) : Int)),
      .lit (.int (cap : Int))] $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply (twp_vecPush_tail (len_xs := cap) hlen_x (List.length_replicate)
      hv hx hbuf hlen hoff helem hnl hret)
    $$ Hbv_c Hbx_sl Hbbuf_c Hblen_c Hboff_c Hbelem_c Hbnl_c Hret_c Ha_mid Hnew_slot
  iintro Hbv_c Hbx_sl Hbbuf_c Hblen_c Hboff_c Hbelem_c Hbnl_c Hret_c Ha_back Hnew_slot
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [.ptr a]), (b_x, vs_x), (b_buf, [.ptr ⟨bi_new, 0⟩]), (b_cap, [.lit (.int (cap : Int))]),
     (b_len, [.lit (.int (cap : Int))]), (b_cond, [.lit (.int 1)]),
     (b_newCap, [.lit (.int ((2 * cap : Nat) : Int))]),
     (b_allocSz, [.lit (.int ((2 * cap * τ.sizeof : Nat) : Int))]),
     (b_newBuf, [.ptr ⟨bi_new, 0⟩]), (b_i, [.lit (.int (cap : Int))]),
     (b_off, [.lit (.int ((cap * τ.sizeof : Nat) : Int))]),
     (b_srcPtr, [c_src']), (b_dstPtr, [c_dst']),
     (b_elemPtr, [.ptr ⟨bi_new, cap * τ.sizeof⟩]),
     (b_newLen, [.lit (.int ((cap + 1 : Nat) : Int))])]
    (localBlocks := [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_allocSz, b_newBuf,
                     b_i, b_off, b_srcPtr, b_dstPtr, b_elemPtr, b_newLen])
    (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
    [Hbv_sz Hbv_c Hbx_sz Hbx_sl Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c
     Hbcond_sz Hbcond_c HbnC_sz HbnC_c Hbasz_sz Hbasz_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c
     Hboff_sz Hboff_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c]
    Hret_sz [Hret_c] (HΦ $$ %bi_new Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare Ha_back)
  · iapply ownBlocks_vecPush_frame_intro $$
      Hbv_sz Hbv_c Hbx_sz Hbx_sl Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c
      Hbcond_sz Hbcond_c HbnC_sz HbnC_c Hbasz_sz Hbasz_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c
      Hboff_sz Hboff_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) _).mpr $$ Hret_c

theorem wp_vecIndexBody_neg {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_idx b_cond b_len b_off b_buf retBlock : PL.BlockId}
    {a : PL.Addr} {idx : Int} (hneg : idx < 0)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hidx : calleeEnv "idx" = some b_idx) (hcond : calleeEnv "cond" = some b_cond) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_off, [.bot]), (b_buf, [.bot])] -∗
      ▷ Φ (.eff .panic) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_off, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (vecIndexBodyPL τ))) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro _ _ ⟨_, _, _, Hbidx_sl, _, Hbcond_sl, _, _, _, _, _, _, _⟩ HΦ
  dsimp only [vecIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hidx, hcond]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show idx ≤ (-1 : Int) by omega, ↓reduceIte]
  pl_steps
  iexact HΦ

theorem wp_vecIndexBody_oob {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_idx b_cond b_len b_off b_buf retBlock : PL.BlockId}
    {a : PL.Addr} {q : Qp} {len_xs : Nat} {idx : Int}
    (hnonneg : 0 ≤ idx) (hoob : (len_xs : Int) ≤ idx)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen : calleeEnv "len" = some b_len) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_off, [.bot]), (b_buf, [.bot])] -∗
      (a.shift 2 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗
      ▷ ((a.shift 2 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗ Φ (.eff .panic)) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_off, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (vecIndexBodyPL τ))) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro _ _ ⟨_, Hbv_sl, _, Hbidx_sl, _, Hbcond_sl, _, Hblen_sl, _, _, _, _, _⟩ Ha2 HΦ
  dsimp only [vecIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hidx, hcond, hlen]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬(idx ≤ (-1 : Int)) by omega, ↓reduceIte]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [hoob, ↓reduceIte]
  pl_steps
  iapply HΦ $$ Ha2

theorem wp_vecIndexBody_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {τ : LLBC.Ty}
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_idx b_cond b_len b_off b_buf retBlock bi : PL.BlockId}
    {a : PL.Addr} {q : Qp} {len_xs : Nat} {idx : Int}
    (hnonneg : 0 ≤ idx) (hlt : idx < (len_xs : Int))
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen : calleeEnv "len" = some b_len)
    (hoff : calleeEnv "off" = some b_off) (hbuf : calleeEnv "buf" = some b_buf)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_off, [.bot]), (b_buf, [.bot])] -∗
      (a ↦cell{.own q} .ptr ⟨bi, 0⟩) -∗
      (a.shift 2 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗
      ((a ↦cell{.own q} .ptr ⟨bi, 0⟩) -∗
        (a.shift 2 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗
        Φ (.val [.ptr ⟨bi, idx.toNat * τ.sizeof⟩])) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_off, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv (vecIndexBodyPL τ))) @ st ; E {{ Φ }} := by
  have hidx_cast : ((idx.toNat : Nat) : Int) = idx := Int.toNat_of_nonneg hnonneg
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hbidx_sz, Hbidx_sl, Hbcond_sz, Hbcond_sl,
     Hblen_sz, Hblen_sl, Hboff_sz, Hboff_sl, Hbbuf_sz, Hbbuf_sl, _⟩ Ha0 Ha2 HΦ
  dsimp only [vecIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hidx, hcond, hlen, hoff, hbuf, hret]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬(idx ≤ (-1 : Int)) by omega, ↓reduceIte]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬((len_xs : Int) ≤ idx) by omega, ↓reduceIte]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show idx * (τ.sizeof : Int) = ((idx.toNat * τ.sizeof : Nat) : Int) by
      rw [Int.natCast_mul, hidx_cast]]
  dsimp only [PL.PLVal.int]
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  try rw [Int.toNat_natCast]
  try rw [show (⟨bi, 0⟩ : PL.Addr).shift (idx.toNat * τ.sizeof) =
      ⟨bi, idx.toNat * τ.sizeof⟩ by simp [PL.Addr.shift]]
  pl_steps
  iapply HΦ $$ Ha0 Ha2

end PLBodyWPs

end LeanDev.LLBC.VecLib
