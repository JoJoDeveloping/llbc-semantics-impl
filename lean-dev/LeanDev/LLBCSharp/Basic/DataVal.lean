/-
  First-Order Data Types (`DataTy`), Values (`DataVal`), Native Lean Type
  Interpretation (`eraseTy`, `eraseDataTy`), Retractable Codecs (`toDataVal`,
  `ofDataVal`), and Pure Operator Evaluation for `LLBC#`.
-/
import LeanDev.LLBCSharp.Basic.Syntax
import LeanDev.LLBCSharp.Basic.Holes
import LeanDev.PL.Syntax

namespace LeanDev.LLBCSharp

/-! ## 1. First-Order Data Types and Values (`DataTy`, `DataVal`) -/

/-- First-order region-erased data types for `LLBC#` values. -/
inductive DataTy where
  | bool
  | int
  | unit
  | pair (τ₀ τ₁ : DataTy)
  | sum (τ₀ τ₁ : DataTy)
  | ptr
  | extern (e : LLBC.ExternTy)
  deriving DecidableEq, Repr, Inhabited

/-- First-order concrete data values without closures or borrow/loan tokens. -/
inductive DataVal where
  | lit (l : LLBC.Lit)
  | pair (v₀ v₁ : DataVal)
  | inl (v : DataVal)
  | inr (v : DataVal)
  | rawPtr (bi : Nat) (off : Nat)
  | extern (ev : LLBC.ExternVal)
  deriving DecidableEq, Repr

instance : Inhabited DataVal := ⟨.lit .unit⟩

@[match_pattern] abbrev DataVal.bool (b : Bool) : DataVal := .lit (.bool b)
@[match_pattern] abbrev DataVal.int (n : Int) : DataVal := .lit (.int n)
@[match_pattern] abbrev DataVal.unit : DataVal := .lit .unit
@[match_pattern] abbrev DataVal.addr (a : PL.Addr) : DataVal := .rawPtr a.blockId a.offset

/-- Erase an `LLBC#` type `τ` to its first-order `DataTy`. -/
def eraseTyData : Ty → DataTy
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (eraseTyData τ₀) (eraseTyData τ₁)
  | .sum τ₀ τ₁ => .sum (eraseTyData τ₀) (eraseTyData τ₁)
  | .ref _ τ | .refMut _ τ => eraseTyData τ
  | .rawPtr _ => .ptr
  | .extern e => .extern e

/-- Canonical default `LLBC.ExternVal` for an external type. -/
def defaultExternVal : LLBC.ExternTy → LLBC.ExternVal
  | .intList => .intList []
  | .intVec => .intVec []

@[simp] theorem defaultExternVal_ty (e : LLBC.ExternTy) :
    (defaultExternVal e).ty = e := by
  cases e <;> rfl

/-- Canonical default `DataVal` of a `DataTy`. -/
def defaultValOfDataTy : DataTy → DataVal
  | .bool => .lit (.bool Bool.false)
  | .int => .lit (.int 0)
  | .unit => .lit .unit
  | .pair τ₀ τ₁ => .pair (defaultValOfDataTy τ₀) (defaultValOfDataTy τ₁)
  | .sum τ₀ _ => .inl (defaultValOfDataTy τ₀)
  | .ptr => .rawPtr 0 0
  | .extern e => .extern (defaultExternVal e)

/-- Canonical default `DataVal` of type `eraseTyData τ`. -/
def defaultDataVal (τ : Ty) : DataVal :=
  defaultValOfDataTy (eraseTyData τ)

/-- Well-typedness judgment `DataValHasTy v τ` for first-order data values. -/
inductive DataValHasTy : DataVal → DataTy → Prop where
  | litBool (b : Bool) :
      DataValHasTy (.lit (.bool b)) .bool
  | litInt (n : Int) :
      DataValHasTy (.lit (.int n)) .int
  | litUnit :
      DataValHasTy (.lit .unit) .unit
  | pair {v₀ v₁ : DataVal} {τ₀ τ₁ : DataTy}
      (hv₀ : DataValHasTy v₀ τ₀)
      (hv₁ : DataValHasTy v₁ τ₁) :
      DataValHasTy (.pair v₀ v₁) (.pair τ₀ τ₁)
  | inl {v : DataVal} {τ₀ τ₁ : DataTy}
      (hv : DataValHasTy v τ₀) :
      DataValHasTy (.inl v) (.sum τ₀ τ₁)
  | inr {v : DataVal} {τ₀ τ₁ : DataTy}
      (hv : DataValHasTy v τ₁) :
      DataValHasTy (.inr v) (.sum τ₀ τ₁)
  | rawPtr (bi off : Nat) :
      DataValHasTy (.rawPtr bi off) .ptr
  | extern {ev : LLBC.ExternVal} {e : LLBC.ExternTy}
      (h : ev.ty = e) :
      DataValHasTy (.extern ev) (.extern e)

@[simp] theorem dataValHasTy_extern_iff (ev : LLBC.ExternVal) (e : LLBC.ExternTy) :
    DataValHasTy (.extern ev) (.extern e) ↔ ev.ty = e :=
  ⟨fun | .extern h => h, fun h => .extern h⟩

@[simp] theorem eraseTyData_bool : eraseTyData .bool = .bool := rfl
@[simp] theorem eraseTyData_int : eraseTyData .int = .int := rfl
@[simp] theorem eraseTyData_unit : eraseTyData .unit = .unit := rfl
@[simp] theorem eraseTyData_pair (τ₀ τ₁ : Ty) :
    eraseTyData (.pair τ₀ τ₁) = .pair (eraseTyData τ₀) (eraseTyData τ₁) := rfl
@[simp] theorem eraseTyData_sum (τ₀ τ₁ : Ty) :
    eraseTyData (.sum τ₀ τ₁) = .sum (eraseTyData τ₀) (eraseTyData τ₁) := rfl
@[simp] theorem eraseTyData_ref (ρ : RegionVar) (τ : Ty) :
    eraseTyData (.ref ρ τ) = eraseTyData τ := rfl
@[simp] theorem eraseTyData_refMut (ρ : RegionVar) (τ : Ty) :
    eraseTyData (.refMut ρ τ) = eraseTyData τ := rfl
@[simp] theorem eraseTyData_rawPtr (τ : Ty) :
    eraseTyData (.rawPtr τ) = .ptr := rfl
@[simp] theorem eraseTyData_extern (e : LLBC.ExternTy) :
    eraseTyData (.extern e) = .extern e := rfl

@[simp]
theorem eraseTyData_eraseRegions (τ : Ty) :
    eraseTyData τ.eraseRegions = eraseTyData τ := by
  induction τ <;> simp [Ty.eraseRegions, *]

theorem eraseTyData_eq_of_eqUpToRegions {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) :
    eraseTyData τ₁ = eraseTyData τ₂ := by
  induction h <;> simp [*]

@[simp]
theorem defaultDataVal_eq (τ : Ty) :
    defaultDataVal τ = defaultValOfDataTy (eraseTyData τ) := rfl

theorem defaultValOfDataTy_hasTy (τ : DataTy) :
    DataValHasTy (defaultValOfDataTy τ) τ := by
  induction τ with
  | bool => exact .litBool Bool.false
  | int => exact .litInt 0
  | unit => exact .litUnit
  | pair τ₀ τ₁ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sum τ₀ τ₁ ih₀ _ => exact .inl ih₀
  | ptr => exact .rawPtr 0 0
  | extern e => exact .extern (defaultExternVal_ty e)

theorem defaultDataVal_hasTy (τ : Ty) :
    DataValHasTy (defaultDataVal τ) (eraseTyData τ) :=
  defaultValOfDataTy_hasTy (eraseTyData τ)

/-! ## 2. Native Lean Type Interpretation & Retractable Codec -/

/-- Native Lean type interpretation of a first-order `DataTy`. -/
@[reducible] def eraseDataTy : DataTy → Type
  | .bool => Bool
  | .int => Int
  | .unit => Unit
  | .pair τ₀ τ₁ => eraseDataTy τ₀ × eraseDataTy τ₁
  | .sum τ₀ τ₁ => eraseDataTy τ₀ ⊕ eraseDataTy τ₁
  | .ptr => PL.Addr
  | .extern e => e.LeanTy

/-- Native Lean type interpretation of an `LLBC#` type `τ`. -/
@[reducible] def eraseTy : Ty → Type
  | .bool => Bool
  | .int => Int
  | .unit => Unit
  | .pair τ₀ τ₁ => eraseTy τ₀ × eraseTy τ₁
  | .sum τ₀ τ₁ => eraseTy τ₀ ⊕ eraseTy τ₁
  | .ref _ τ | .refMut _ τ => eraseTy τ
  | .rawPtr _ => PL.Addr
  | .extern e => e.LeanTy

/-- Canonical default value in `eraseDataTy τ`. -/
def defaultEraseDataVal : (τ : DataTy) → eraseDataTy τ
  | .bool => Bool.false
  | .int => 0
  | .unit => ()
  | .pair τ₀ τ₁ => (defaultEraseDataVal τ₀, defaultEraseDataVal τ₁)
  | .sum τ₀ _ => .inl (defaultEraseDataVal τ₀)
  | .ptr => ⟨0, 0⟩
  | .extern .intList => ([] : List Int)
  | .extern .intVec => ([] : List Int)

/-- Canonical default value in `eraseTy τ`. -/
def defaultEraseVal : (τ : Ty) → eraseTy τ
  | .bool => Bool.false
  | .int => 0
  | .unit => ()
  | .pair τ₀ τ₁ => (defaultEraseVal τ₀, defaultEraseVal τ₁)
  | .sum τ₀ _ => .inl (defaultEraseVal τ₀)
  | .ref _ τ | .refMut _ τ => defaultEraseVal τ
  | .rawPtr _ => ⟨0, 0⟩
  | .extern .intList => ([] : List Int)
  | .extern .intVec => ([] : List Int)

/-- Encode a native Lean value `x : eraseDataTy τ` as a `DataVal`. -/
def toDataValD : (τ : DataTy) → eraseDataTy τ → DataVal
  | .bool, b => .lit (.bool b)
  | .int, n => .lit (.int n)
  | .unit, _ => .lit .unit
  | .pair τ₀ τ₁, x => .pair (toDataValD τ₀ x.1) (toDataValD τ₁ x.2)
  | .sum τ₀ _, .inl x => .inl (toDataValD τ₀ x)
  | .sum _ τ₁, .inr x => .inr (toDataValD τ₁ x)
  | .ptr, a => .rawPtr a.blockId a.offset
  | .extern .intList, xs => .extern (.intList xs)
  | .extern .intVec, xs => .extern (.intVec xs)

/-- Decode a `DataVal` into `eraseDataTy τ`, returning `none` on type mismatch. -/
def ofDataValD : (τ : DataTy) → DataVal → Option (eraseDataTy τ)
  | .bool, .lit (.bool b) => some b
  | .int, .lit (.int n) => some n
  | .unit, .lit .unit => some ()
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
    match ofDataValD τ₀ v₀, ofDataValD τ₁ v₁ with
    | some x₀, some x₁ => some (x₀, x₁)
    | _, _ => none
  | .sum τ₀ _, .inl v => (ofDataValD τ₀ v).map Sum.inl
  | .sum _ τ₁, .inr v => (ofDataValD τ₁ v).map Sum.inr
  | .ptr, .rawPtr bi off => some ⟨bi, off⟩
  | .extern .intList, .extern (.intList xs) => some xs
  | .extern .intVec, .extern (.intVec xs) => some xs
  | _, _ => none

/-- Encode a native Lean value `x : eraseTy τ` as a `DataVal`. -/
def toDataVal : (τ : Ty) → eraseTy τ → DataVal
  | .bool, b => .lit (.bool b)
  | .int, n => .lit (.int n)
  | .unit, _ => .lit .unit
  | .pair τ₀ τ₁, x => .pair (toDataVal τ₀ x.1) (toDataVal τ₁ x.2)
  | .sum τ₀ _, .inl x => .inl (toDataVal τ₀ x)
  | .sum _ τ₁, .inr x => .inr (toDataVal τ₁ x)
  | .ref _ τ, x => toDataVal τ x
  | .refMut _ τ, x => toDataVal τ x
  | .rawPtr _, a => .rawPtr a.blockId a.offset
  | .extern .intList, xs => .extern (.intList xs)
  | .extern .intVec, xs => .extern (.intVec xs)

/-- Decode a `DataVal` into `eraseTy τ`, returning `none` on type mismatch. -/
def ofDataVal : (τ : Ty) → DataVal → Option (eraseTy τ)
  | .bool, .lit (.bool b) => some b
  | .int, .lit (.int n) => some n
  | .unit, .lit .unit => some ()
  | .pair τ₀ τ₁, .pair v₀ v₁ =>
    match ofDataVal τ₀ v₀, ofDataVal τ₁ v₁ with
    | some x₀, some x₁ => some (x₀, x₁)
    | _, _ => none
  | .sum τ₀ _, .inl v => (ofDataVal τ₀ v).map Sum.inl
  | .sum _ τ₁, .inr v => (ofDataVal τ₁ v).map Sum.inr
  | .ref _ τ, v => ofDataVal τ v
  | .refMut _ τ, v => ofDataVal τ v
  | .rawPtr _, .rawPtr bi off => some ⟨bi, off⟩
  | .extern .intList, .extern (.intList xs) => some xs
  | .extern .intVec, .extern (.intVec xs) => some xs
  | _, _ => none

/-- Right-nested product interpretation of a list of `DataTy`s. -/
@[reducible] def EraseDataTyList : List DataTy → Type
  | [] => Unit
  | τ :: τs => eraseDataTy τ × EraseDataTyList τs

/-- Right-nested product interpretation of a list of `Ty`s. -/
@[reducible] def EraseTyList : List Ty → Type
  | [] => Unit
  | τ :: τs => eraseTy τ × EraseTyList τs

/-- Encode a right-nested tuple `xs : EraseDataTyList τs` as a list of `DataVal`s. -/
def toDataValListD : (τs : List DataTy) → EraseDataTyList τs → List DataVal
  | [], _ => []
  | τ :: τs, xs => toDataValD τ xs.1 :: toDataValListD τs xs.2

/-- Decode a list of `DataVal`s into `EraseDataTyList τs`. -/
def ofDataValListD : (τs : List DataTy) → List DataVal → Option (EraseDataTyList τs)
  | [], [] => some ()
  | τ :: τs, v :: vs =>
    match ofDataValD τ v, ofDataValListD τs vs with
    | some x, some xs => some (x, xs)
    | _, _ => none
  | _, _ => none

/-- Encode a right-nested tuple `xs : EraseTyList τs` as a list of `DataVal`s. -/
def toDataValList : (τs : List Ty) → EraseTyList τs → List DataVal
  | [], _ => []
  | τ :: τs, xs => toDataVal τ xs.1 :: toDataValList τs xs.2

/-- Decode a list of `DataVal`s into `EraseTyList τs`. -/
def ofDataValList : (τs : List Ty) → List DataVal → Option (EraseTyList τs)
  | [], [] => some ()
  | τ :: τs, v :: vs =>
    match ofDataVal τ v, ofDataValList τs vs with
    | some x, some xs => some (x, xs)
    | _, _ => none
  | _, _ => none

@[simp]
theorem ofDataValD_toDataValD (τ : DataTy) (x : eraseDataTy τ) :
    ofDataValD τ (toDataValD τ x) = some x := by
  induction τ with
  | bool | int => rfl
  | unit => cases x; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp [toDataValD, ofDataValD, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp [toDataValD, ofDataValD, ih₀ x₀]
    | inr x₁ => simp [toDataValD, ofDataValD, ih₁ x₁]
  | ptr => cases x; rfl
  | extern e => cases e <;> rfl

@[simp]
theorem ofDataVal_toDataVal (τ : Ty) (x : eraseTy τ) :
    ofDataVal τ (toDataVal τ x) = some x := by
  induction τ with
  | bool | int => rfl
  | unit => cases x; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    rcases x with ⟨x₀, x₁⟩
    simp [toDataVal, ofDataVal, ih₀ x₀, ih₁ x₁]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => simp [toDataVal, ofDataVal, ih₀ x₀]
    | inr x₁ => simp [toDataVal, ofDataVal, ih₁ x₁]
  | ref _ _ ih | refMut _ _ ih => exact ih x
  | rawPtr _ => cases x; rfl
  | extern e => cases e <;> rfl

theorem toDataValD_inj {τ : DataTy} {x y : eraseDataTy τ} :
    toDataValD τ x = toDataValD τ y ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (ofDataValD τ) h
    simpa using h'
  · rintro rfl; rfl

theorem toDataVal_inj {τ : Ty} {x y : eraseTy τ} :
    toDataVal τ x = toDataVal τ y ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (ofDataVal τ) h
    simpa using h'
  · rintro rfl; rfl

theorem toDataValD_hasTy (τ : DataTy) (x : eraseDataTy τ) :
    DataValHasTy (toDataValD τ x) τ := by
  induction τ with
  | bool => exact .litBool x
  | int => exact .litInt x
  | unit => exact .litUnit
  | pair τ₀ τ₁ ih₀ ih₁ => exact .pair (ih₀ x.1) (ih₁ x.2)
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => exact .inl (ih₀ x₀)
    | inr x₁ => exact .inr (ih₁ x₁)
  | ptr => exact .rawPtr x.blockId x.offset
  | extern e => cases e <;> exact .extern rfl

theorem toDataVal_hasTy (τ : Ty) (x : eraseTy τ) :
    DataValHasTy (toDataVal τ x) (eraseTyData τ) := by
  induction τ with
  | bool => exact .litBool x
  | int => exact .litInt x
  | unit => exact .litUnit
  | pair τ₀ τ₁ ih₀ ih₁ => exact .pair (ih₀ x.1) (ih₁ x.2)
  | sum τ₀ τ₁ ih₀ ih₁ =>
    cases x with
    | inl x₀ => exact .inl (ih₀ x₀)
    | inr x₁ => exact .inr (ih₁ x₁)
  | ref _ _ ih | refMut _ _ ih => exact ih x
  | rawPtr _ => exact .rawPtr x.blockId x.offset
  | extern e => cases e <;> exact .extern rfl

theorem ofDataValD_eq_some_iff {τ : DataTy} {v : DataVal} {x : eraseDataTy τ} :
    ofDataValD τ v = some x ↔ toDataValD τ x = v := by
  constructor
  · intro h
    induction τ generalizing v with
    | bool | int =>
      cases v with
      | lit l => cases l <;> simp [ofDataValD] at h; subst h; rfl
      | _ => simp [ofDataValD] at h
    | unit =>
      cases v with
      | lit l => cases l <;> simp [ofDataValD] at h; cases x; rfl
      | _ => simp [ofDataValD] at h
    | pair τ₀ τ₁ ih₀ ih₁ =>
      cases v with
      | pair v₀ v₁ =>
        simp only [ofDataValD] at h
        cases h₀ : ofDataValD τ₀ v₀ <;> cases h₁ : ofDataValD τ₁ v₁ <;> simp [h₀, h₁] at h
        rcases h with rfl
        simp [toDataValD, ih₀ h₀, ih₁ h₁]
      | _ => simp [ofDataValD] at h
    | sum τ₀ τ₁ ih₀ ih₁ =>
      cases v with
      | inl v₀ =>
        simp only [ofDataValD, Option.map_eq_some_iff] at h
        rcases h with ⟨x₀, h₀, rfl⟩
        simp [toDataValD, ih₀ h₀]
      | inr v₁ =>
        simp only [ofDataValD, Option.map_eq_some_iff] at h
        rcases h with ⟨x₁, h₁, rfl⟩
        simp [toDataValD, ih₁ h₁]
      | _ => simp [ofDataValD] at h
    | ptr =>
      cases v with
      | rawPtr bi off => simp [ofDataValD] at h; subst h; rfl
      | _ => simp [ofDataValD] at h
    | extern e =>
      cases v with
      | extern ev => cases e <;> cases ev <;> simp [ofDataValD] at h <;> subst h <;> rfl
      | _ => cases e <;> simp [ofDataValD] at h
  · rintro rfl; exact ofDataValD_toDataValD τ x

theorem ofDataVal_eq_some_iff {τ : Ty} {v : DataVal} {x : eraseTy τ} :
    ofDataVal τ v = some x ↔ toDataVal τ x = v := by
  constructor
  · intro h
    induction τ generalizing v with
    | bool | int =>
      cases v with
      | lit l => cases l <;> simp [ofDataVal] at h; subst h; rfl
      | _ => simp [ofDataVal] at h
    | unit =>
      cases v with
      | lit l => cases l <;> simp [ofDataVal] at h; cases x; rfl
      | _ => simp [ofDataVal] at h
    | pair τ₀ τ₁ ih₀ ih₁ =>
      cases v with
      | pair v₀ v₁ =>
        simp only [ofDataVal] at h
        cases h₀ : ofDataVal τ₀ v₀ <;> cases h₁ : ofDataVal τ₁ v₁ <;> simp [h₀, h₁] at h
        rcases h with rfl
        simp [toDataVal, ih₀ h₀, ih₁ h₁]
      | _ => simp [ofDataVal] at h
    | sum τ₀ τ₁ ih₀ ih₁ =>
      cases v with
      | inl v₀ =>
        simp only [ofDataVal, Option.map_eq_some_iff] at h
        rcases h with ⟨x₀, h₀, rfl⟩
        simp [toDataVal, ih₀ h₀]
      | inr v₁ =>
        simp only [ofDataVal, Option.map_eq_some_iff] at h
        rcases h with ⟨x₁, h₁, rfl⟩
        simp [toDataVal, ih₁ h₁]
      | _ => simp [ofDataVal] at h
    | ref _ _ ih | refMut _ _ ih => exact ih h
    | rawPtr _ =>
      cases v with
      | rawPtr bi off => simp [ofDataVal] at h; subst h; rfl
      | _ => simp [ofDataVal] at h
    | extern e =>
      cases v with
      | extern ev => cases e <;> cases ev <;> simp [ofDataVal] at h <;> subst h <;> rfl
      | _ => cases e <;> simp [ofDataVal] at h
  · rintro rfl; exact ofDataVal_toDataVal τ x

theorem exists_of_dataValHasTy {v : DataVal} {τ : DataTy} (h : DataValHasTy v τ) :
    ∃ x : eraseDataTy τ, toDataValD τ x = v := by
  induction h with
  | litBool b => exact ⟨b, rfl⟩
  | litInt n => exact ⟨n, rfl⟩
  | litUnit => exact ⟨(), rfl⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨x₀, rfl⟩ := ih₀
    obtain ⟨x₁, rfl⟩ := ih₁
    exact ⟨(x₀, x₁), rfl⟩
  | inl _ ih =>
    obtain ⟨x₀, rfl⟩ := ih
    exact ⟨.inl x₀, rfl⟩
  | inr _ ih =>
    obtain ⟨x₁, rfl⟩ := ih
    exact ⟨.inr x₁, rfl⟩
  | rawPtr bi off => exact ⟨⟨bi, off⟩, rfl⟩
  | @extern ev e h => cases e <;> cases ev <;> simp [LLBC.ExternVal.ty] at h <;> exact ⟨_, rfl⟩

@[simp]
theorem toDataValListD_length (τs : List DataTy) (xs : EraseDataTyList τs) :
    (toDataValListD τs xs).length = τs.length := by
  induction τs with
  | nil => rfl
  | cons _ _ ih => simp [toDataValListD, ih]

@[simp]
theorem toDataValList_length (τs : List Ty) (xs : EraseTyList τs) :
    (toDataValList τs xs).length = τs.length := by
  induction τs with
  | nil => rfl
  | cons _ _ ih => simp [toDataValList, ih]

@[simp]
theorem ofDataValListD_toDataValListD (τs : List DataTy) (xs : EraseDataTyList τs) :
    ofDataValListD τs (toDataValListD τs xs) = some xs := by
  induction τs with
  | nil => cases xs; rfl
  | cons τ τs ih =>
    rcases xs with ⟨x, xs⟩
    simp [toDataValListD, ofDataValListD, ih xs]

@[simp]
theorem ofDataValList_toDataValList (τs : List Ty) (xs : EraseTyList τs) :
    ofDataValList τs (toDataValList τs xs) = some xs := by
  induction τs with
  | nil => cases xs; rfl
  | cons τ τs ih =>
    rcases xs with ⟨x, xs⟩
    simp [toDataValList, ofDataValList, ih xs]

@[simp]
theorem ofDataValListD_eq_some_iff {τs : List DataTy} {vs : List DataVal} {xs : EraseDataTyList τs} :
    ofDataValListD τs vs = some xs ↔ toDataValListD τs xs = vs := by
  constructor
  · intro h
    induction τs generalizing vs with
    | nil =>
      cases vs with
      | nil => cases xs; rfl
      | cons _ _ => simp [ofDataValListD] at h
    | cons τ τs ih =>
      cases vs with
      | nil => simp [ofDataValListD] at h
      | cons v vs =>
        simp only [ofDataValListD] at h
        cases h₀ : ofDataValD τ v <;> cases h₁ : ofDataValListD τs vs <;> simp [h₀, h₁] at h
        rcases h with rfl
        simp [toDataValListD, ofDataValD_eq_some_iff.mp h₀, ih h₁]
  · rintro rfl; exact ofDataValListD_toDataValListD τs xs

@[simp]
theorem ofDataValList_eq_some_iff {τs : List Ty} {vs : List DataVal} {xs : EraseTyList τs} :
    ofDataValList τs vs = some xs ↔ toDataValList τs xs = vs := by
  constructor
  · intro h
    induction τs generalizing vs with
    | nil =>
      cases vs with
      | nil => cases xs; rfl
      | cons _ _ => simp [ofDataValList] at h
    | cons τ τs ih =>
      cases vs with
      | nil => simp [ofDataValList] at h
      | cons v vs =>
        simp only [ofDataValList] at h
        cases h₀ : ofDataVal τ v <;> cases h₁ : ofDataValList τs vs <;> simp [h₀, h₁] at h
        rcases h with rfl
        simp [toDataValList, ofDataVal_eq_some_iff.mp h₀, ih h₁]
  · rintro rfl; exact ofDataValList_toDataValList τs xs

theorem toDataValListD_inj {τs : List DataTy} {xs ys : EraseDataTyList τs} :
    toDataValListD τs xs = toDataValListD τs ys ↔ xs = ys := by
  constructor
  · intro h
    have h' := congrArg (ofDataValListD τs) h
    simpa using h'
  · rintro rfl; rfl

theorem toDataValList_inj {τs : List Ty} {xs ys : EraseTyList τs} :
    toDataValList τs xs = toDataValList τs ys ↔ xs = ys := by
  constructor
  · intro h
    have h' := congrArg (ofDataValList τs) h
    simpa using h'
  · rintro rfl; rfl

theorem toDataValD_defaultEraseDataVal (τ : DataTy) :
    toDataValD τ (defaultEraseDataVal τ) = defaultValOfDataTy τ := by
  induction τ with
  | bool | int | unit | ptr => rfl
  | pair _ _ ih₀ ih₁ => simp [toDataValD, defaultEraseDataVal, defaultValOfDataTy, ih₀, ih₁]
  | sum _ _ ih₀ _ => simp [toDataValD, defaultEraseDataVal, defaultValOfDataTy, ih₀]
  | extern e => cases e <;> rfl

theorem toDataVal_defaultEraseVal (τ : Ty) :
    toDataVal τ (defaultEraseVal τ) = defaultDataVal τ := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ => simp [toDataVal, defaultEraseVal, defaultValOfDataTy, eraseTyData, ih₀, ih₁]
  | sum _ _ ih₀ _ => simp [toDataVal, defaultEraseVal, defaultValOfDataTy, eraseTyData, ih₀]
  | ref _ _ ih | refMut _ _ ih => simp [toDataVal, defaultEraseVal, eraseTyData, ih]
  | extern e => cases e <;> rfl

/-! ## 3. Pure Operator Evaluation on `DataVal` -/

/-- Pure unary operator evaluation on `DataVal`. -/
def evalUnOpData : LLBC.UnOp → DataVal → Option DataVal
  | .neg, .lit (.int n) => some (.lit (.int (-n)))
  | .not, .lit (.bool b) => some (.lit (.bool (!b)))
  | _, _ => none

/-- Pure binary operator evaluation on `DataVal` (matching `HLLC.evalBinOp` 1-for-1). -/
def evalBinOpData : LLBC.BinOp → DataVal → DataVal → Option DataVal
  | .add, .lit (.int n₀), .lit (.int n₁) => some (.lit (.int (n₀ + n₁)))
  | .sub, .lit (.int n₀), .lit (.int n₁) => some (.lit (.int (n₀ - n₁)))
  | .mul, .lit (.int n₀), .lit (.int n₁) => some (.lit (.int (n₀ * n₁)))
  | .le,  .lit (.int n₀), .lit (.int n₁) => some (.lit (.bool (decide (n₀ ≤ n₁))))
  | .eq,  .lit (.int n₀), .lit (.int n₁) => some (.lit (.bool (decide (n₀ = n₁))))
  | _, _, _ => none

@[simp] theorem evalUnOpData_neg (n : Int) :
    evalUnOpData .neg (.lit (.int n)) = some (.lit (.int (-n))) := rfl

@[simp] theorem evalUnOpData_not (b : Bool) :
    evalUnOpData .not (.lit (.bool b)) = some (.lit (.bool (!b))) := rfl

@[simp] theorem evalUnOpData_neg_toDataVal (n : Int) :
    evalUnOpData .neg (toDataVal .int n) = some (toDataVal .int (-n)) := rfl

@[simp] theorem evalUnOpData_not_toDataVal (b : Bool) :
    evalUnOpData .not (toDataVal .bool b) = some (toDataVal .bool (!b)) := rfl

@[simp] theorem evalBinOpData_add (n₀ n₁ : Int) :
    evalBinOpData .add (.lit (.int n₀)) (.lit (.int n₁)) = some (.lit (.int (n₀ + n₁))) := rfl

@[simp] theorem evalBinOpData_sub (n₀ n₁ : Int) :
    evalBinOpData .sub (.lit (.int n₀)) (.lit (.int n₁)) = some (.lit (.int (n₀ - n₁))) := rfl

@[simp] theorem evalBinOpData_mul (n₀ n₁ : Int) :
    evalBinOpData .mul (.lit (.int n₀)) (.lit (.int n₁)) = some (.lit (.int (n₀ * n₁))) := rfl

@[simp] theorem evalBinOpData_le (n₀ n₁ : Int) :
    evalBinOpData .le (.lit (.int n₀)) (.lit (.int n₁)) =
      some (.lit (.bool (decide (n₀ ≤ n₁)))) := rfl

@[simp] theorem evalBinOpData_eq (n₀ n₁ : Int) :
    evalBinOpData .eq (.lit (.int n₀)) (.lit (.int n₁)) =
      some (.lit (.bool (decide (n₀ = n₁)))) := rfl

@[simp] theorem evalBinOpData_add_toDataVal (n₀ n₁ : Int) :
    evalBinOpData .add (toDataVal .int n₀) (toDataVal .int n₁) =
      some (toDataVal .int (n₀ + n₁)) := rfl

@[simp] theorem evalBinOpData_sub_toDataVal (n₀ n₁ : Int) :
    evalBinOpData .sub (toDataVal .int n₀) (toDataVal .int n₁) =
      some (toDataVal .int (n₀ - n₁)) := rfl

@[simp] theorem evalBinOpData_mul_toDataVal (n₀ n₁ : Int) :
    evalBinOpData .mul (toDataVal .int n₀) (toDataVal .int n₁) =
      some (toDataVal .int (n₀ * n₁)) := rfl

@[simp] theorem evalBinOpData_le_toDataVal (n₀ n₁ : Int) :
    evalBinOpData .le (toDataVal .int n₀) (toDataVal .int n₁) =
      some (toDataVal .bool (decide (n₀ ≤ n₁))) := rfl

@[simp] theorem evalBinOpData_eq_toDataVal (n₀ n₁ : Int) :
    evalBinOpData .eq (toDataVal .int n₀) (toDataVal .int n₁) =
      some (toDataVal .bool (decide (n₀ = n₁))) := rfl

end LeanDev.LLBCSharp
