/-
  First-Order Data Types (`DataTy`), Values (`DataVal`), Native Lean Type
  Interpretation (`eraseTy`, `eraseDataTy`), Retractable Codecs (`toDataVal`,
  `ofDataVal`), and Pure Operator Evaluation for `LLBC#`.
-/
import LeanDev.LLBCSharp.Basic.Syntax
import LeanDev.LLBCSharp.Basic.Holes
import LeanDev.LLBC.DataVal
import LeanDev.PL.Syntax

namespace LeanDev.LLBCSharp

/-! ## 1. First-Order Data Types and Values (`DataTy`, `DataVal`) -/

export LeanDev.LLBC (
  DataTy DataVal DataValHasTy defaultValOfDataTy defaultValOfDataTy_hasTy
  eraseDataTy defaultEraseDataVal toDataValD ofDataValD
  EraseDataTyList toDataValListD ofDataValListD
  ofDataValD_toDataValD toDataValD_inj toDataValD_hasTy ofDataValD_eq_some_iff
  exists_of_dataValHasTy toDataValD_defaultEraseDataVal
  toDataValListD_length ofDataValListD_toDataValListD ofDataValListD_eq_some_iff toDataValListD_inj
  dataValHasTy_adt_iff
)

namespace DataTy
export LeanDev.LLBC.DataTy (bool int unit pair sum ptr cellId adt rec)
end DataTy

namespace DataVal
export LeanDev.LLBC.DataVal (lit pair inl inr rawPtr cellId adt bool int unit addr rec)
end DataVal

namespace DataValHasTy
export LeanDev.LLBC.DataValHasTy (litBool litInt litUnit pair inl inr rawPtr cellId adt)
end DataValHasTy

/-- Erase an `LLBC#` type `τ` to its first-order `DataTy`. -/
def eraseTyData : Ty → DataTy
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (eraseTyData τ₀) (eraseTyData τ₁)
  | .sum τ₀ τ₁ => .sum (eraseTyData τ₀) (eraseTyData τ₁)
  | .ref _ τ | .refMut _ τ => eraseTyData τ
  | .rawPtr _ => .ptr
  | .unsafeCell _ => .cellId
  | .adt s => .adt s.name s.model

/-- Canonical default `DataVal` of type `eraseTyData τ`. -/
def defaultDataVal (τ : Ty) : DataVal :=
  defaultValOfDataTy (eraseTyData τ)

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
@[simp] theorem eraseTyData_unsafeCell (τ : Ty) :
    eraseTyData (.unsafeCell τ) = .cellId := rfl
@[simp] theorem eraseTyData_adt (s : LLBC.AdtSpec) :
    eraseTyData (.adt s) = .adt s.name s.model := rfl

@[simp]
theorem eraseTyData_eraseRegions (τ : Ty) :
    eraseTyData τ.eraseRegions = eraseTyData τ := by
  induction τ <;> simp [Ty.eraseRegions, *]

theorem eraseTyData_eq_of_eqUpToRegions {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) :
    eraseTyData τ₁ = eraseTyData τ₂ := by
  induction h with
  | adt h => simp [eraseTyData, h.name_eq, h.model_eq]
  | _ => simp [*]

@[simp]
theorem defaultDataVal_eq (τ : Ty) :
    defaultDataVal τ = defaultValOfDataTy (eraseTyData τ) := rfl

theorem defaultDataVal_hasTy (τ : Ty) :
    DataValHasTy (defaultDataVal τ) (eraseTyData τ) :=
  defaultValOfDataTy_hasTy (eraseTyData τ)

/-! ## 2. Native Lean Type Interpretation & Retractable Codec -/

/-- Native Lean type interpretation of an `LLBC#` type `τ`. -/
@[reducible] def eraseTy : Ty → Type
  | .bool => Bool
  | .int => Int
  | .unit => Unit
  | .pair τ₀ τ₁ => eraseTy τ₀ × eraseTy τ₁
  | .sum τ₀ τ₁ => eraseTy τ₀ ⊕ eraseTy τ₁
  | .ref _ τ | .refMut _ τ => eraseTy τ
  | .rawPtr _ => PL.Addr
  | .unsafeCell _ => LLBC.CellId
  | .adt s => s.model.LeanTy

/-- Canonical default value in `eraseTy τ`. -/
def defaultEraseVal : (τ : Ty) → eraseTy τ
  | .bool => Bool.false
  | .int => 0
  | .unit => ()
  | .pair τ₀ τ₁ => (defaultEraseVal τ₀, defaultEraseVal τ₁)
  | .sum τ₀ _ => .inl (defaultEraseVal τ₀)
  | .ref _ τ | .refMut _ τ => defaultEraseVal τ
  | .rawPtr _ => ⟨0, 0⟩
  | .unsafeCell _ => (0 : LLBC.CellId)
  | .adt s => LLBC.defaultModelLeanVal s.model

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
  | .unsafeCell _, cid => .cellId cid
  | .adt s, x => .adt s.name (LLBC.toModelVal s.model x)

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
  | .unsafeCell _, .cellId cid => some cid
  | .adt s, .adt n' mv => if s.name == n' then LLBC.ofModelVal s.model mv else none
  | _, _ => none

theorem toDataVal_unsafeCell_eq (τ : Ty) (cid : LLBC.CellId) :
    toDataVal (.unsafeCell τ) cid = .cellId cid := rfl

theorem toDataVal_adt_eq (s : LLBC.AdtSpec) (x : s.model.LeanTy) :
    toDataVal (.adt s) x = .adt s.name (LLBC.toModelVal s.model x) := rfl

theorem toDataValD_cellId_eq (cid : LLBC.CellId) :
    toDataValD .cellId cid = .cellId cid := rfl

theorem toDataValD_adt_eq (n : LLBC.AdtName) (m : LLBC.ModelTy) (x : m.LeanTy) :
    toDataValD (.adt n m) x = .adt n (LLBC.toModelVal m x) := rfl

/-- Right-nested product interpretation of a list of `Ty`s. -/
@[reducible] def EraseTyList : List Ty → Type
  | [] => Unit
  | τ :: τs => eraseTy τ × EraseTyList τs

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
  | unsafeCell _ => rfl
  | adt s => simp [toDataVal, ofDataVal]

theorem toDataVal_inj {τ : Ty} {x y : eraseTy τ} :
    toDataVal τ x = toDataVal τ y ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (ofDataVal τ) h
    simpa using h'
  · rintro rfl; rfl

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
  | unsafeCell _ => exact .cellId x
  | adt s => exact .adt rfl (LLBC.toModelVal_hasTy s.model x)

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
    | unsafeCell _ =>
      cases v with
      | cellId cid => simp [ofDataVal] at h; subst h; rfl
      | _ => simp [ofDataVal] at h
    | adt s =>
      cases v with
      | adt n' mv =>
        simp only [ofDataVal] at h
        split at h
        · rename_i hne
          rw [beq_iff_eq] at hne
          subst hne
          simp [toDataVal, LLBC.ofModelVal_eq_some_iff.mp h]
        · contradiction
      | _ => simp [ofDataVal] at h
  · rintro rfl; exact ofDataVal_toDataVal τ x

@[simp]
theorem toDataValList_length (τs : List Ty) (xs : EraseTyList τs) :
    (toDataValList τs xs).length = τs.length := by
  induction τs with
  | nil => rfl
  | cons _ _ ih => simp [toDataValList, ih]

@[simp]
theorem ofDataValList_toDataValList (τs : List Ty) (xs : EraseTyList τs) :
    ofDataValList τs (toDataValList τs xs) = some xs := by
  induction τs with
  | nil => cases xs; rfl
  | cons τ τs ih =>
    rcases xs with ⟨x, xs⟩
    simp [toDataValList, ofDataValList, ih xs]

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

theorem toDataValList_inj {τs : List Ty} {xs ys : EraseTyList τs} :
    toDataValList τs xs = toDataValList τs ys ↔ xs = ys := by
  constructor
  · intro h
    have h' := congrArg (ofDataValList τs) h
    simpa using h'
  · rintro rfl; rfl

theorem toDataVal_defaultEraseVal (τ : Ty) :
    toDataVal τ (defaultEraseVal τ) = defaultDataVal τ := by
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => rfl
  | pair _ _ ih₀ ih₁ => simp [toDataVal, defaultEraseVal, defaultValOfDataTy, eraseTyData, ih₀, ih₁]
  | sum _ _ ih₀ _ => simp [toDataVal, defaultEraseVal, defaultValOfDataTy, eraseTyData, ih₀]
  | ref _ _ ih | refMut _ _ ih => simp [toDataVal, defaultEraseVal, eraseTyData, ih]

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

/-! ## 4. Functional Give-Back Types (`giveBackDataTy?`, `giveBackDataTy`) -/

/-- Convert a `ModelTy` from `AdtSpec.regionBackModels` into a first-order `DataTy`. -/
abbrev modelTyToBackDataTy := LLBC.modelTyToBackDataTy

/-- Combine two optional give-back `DataTy`s for product / multi-field projections. -/
def combinePairBackTy : Option DataTy → Option DataTy → Option DataTy
  | none, none => none
  | some d₀, none => some d₀
  | none, some d₁ => some d₁
  | some d₀, some d₁ => some (.pair d₀ d₁)

mutual
/-- Compute the optional give-back `DataTy` for an `LLBC.TyList` projected onto region set `R`. -/
def giveBackDataTyList? (R : List RegionVar) : LLBC.TyList → Option DataTy
  | .nil => none
  | .cons τ τs => combinePairBackTy (giveBackDataTyLLBC? R τ) (giveBackDataTyList? R τs)

/-- Compute the optional give-back `DataTy` for an `LLBC.AdtSpec` projected onto region set `R`. -/
def combineAdtBackTys (R : List RegionVar) : LLBC.AdtSpec → Option DataTy
  | .mk name args _ _ _ rs bms =>
    let regBack := (rs.zip bms).foldl (fun acc (ρ, bm) =>
      match bm with
      | some m => if R.contains ρ then combinePairBackTy acc (some (modelTyToBackDataTy name m)) else acc
      | none => acc) none
    combinePairBackTy regBack (giveBackDataTyList? R args)

/-- Compute the optional give-back `DataTy` for an `LLBC.Ty` projected onto region set `R`. -/
def giveBackDataTyLLBC? (R : List RegionVar) : LLBC.Ty → Option DataTy
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ => none
  | .ref _ _ => none
  | .refMut ρ τ => if R.contains ρ then some (LLBC.eraseTyDataLLBC τ) else giveBackDataTyLLBC? R τ
  | .pair τ₀ τ₁ => combinePairBackTy (giveBackDataTyLLBC? R τ₀) (giveBackDataTyLLBC? R τ₁)
  | .sum τ₀ τ₁ =>
    match giveBackDataTyLLBC? R τ₀, giveBackDataTyLLBC? R τ₁ with
    | none, none => none
    | o₀, o₁ => some (.sum (o₀.getD .unit) (o₁.getD .unit))
  | .adt s => combineAdtBackTys R s
end

/-- Compute the optional give-back `DataTy` for an `LLBCSharp.Ty` projected onto region set `R`. -/
def giveBackDataTy? (R : List RegionVar) : Ty → Option DataTy
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ => none
  | .ref _ _ => none
  | .refMut ρ τ => if R.contains ρ then some (eraseTyData τ) else giveBackDataTy? R τ
  | .pair τ₀ τ₁ => combinePairBackTy (giveBackDataTy? R τ₀) (giveBackDataTy? R τ₁)
  | .sum τ₀ τ₁ =>
    match giveBackDataTy? R τ₀, giveBackDataTy? R τ₁ with
    | none, none => none
    | o₀, o₁ => some (.sum (o₀.getD .unit) (o₁.getD .unit))
  | .adt s => combineAdtBackTys R s

/-- Total give-back `DataTy` for `τ` projected onto `R` (defaults to `.unit` when borrow-free in `R`). -/
def giveBackDataTy (R : List RegionVar) (τ : Ty) : DataTy :=
  (giveBackDataTy? R τ).getD .unit

/-- Shared lookup helper erasing a key-indexed table of `LLBCSharp.Ty` lists into `DataTy`s. -/
def lookupErasedSlotTys {κ : Type} [BEq κ] (k : κ) (tbl : List (κ × List Ty)) : List DataTy :=
  match tbl.find? (fun (k', _) => k' == k) with
  | some (_, tys) => tys.map eraseTyData
  | none => []

/-- Look up the erased `DataTy` list of Stage 1b residual slots (`Rem_ρ`) for region `ρ` on `fd`. -/
def FunDecl.remSlotTysFor (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
  lookupErasedSlotTys ρ fd.remSlotTys

@[simp]
theorem FunDecl.remSlotTysFor_nil (fd : FunDecl) (h : fd.remSlotTys = []) (ρ : RegionVar) :
    fd.remSlotTysFor ρ = [] := by
  simp [FunDecl.remSlotTysFor, lookupErasedSlotTys, h]

/-- Look up the erased `DataTy` list of residual slots for `(ρ_child, ρ_parent)`,
    falling back to `fd.remSlotTysFor ρ_child` when `ρ_child` has at most one outer parent. -/
def FunDecl.remEdgeSlotTysFor (fd : FunDecl) (ρ_child ρ_parent : RegionVar) : List DataTy :=
  match fd.remEdgeSlotTys.find? (fun (e, _) => e == (ρ_child, ρ_parent)) with
  | some (_, tys) => tys.map eraseTyData
  | none =>
    if (fd.outerRegionsOfInner ρ_child).length ≤ 1 then fd.remSlotTysFor ρ_child
    else []

@[simp]
theorem FunDecl.remEdgeSlotTysFor_nil (fd : FunDecl)
    (h1 : fd.remEdgeSlotTys = []) (h2 : fd.remSlotTys = []) (ρ_child ρ_parent : RegionVar) :
    fd.remEdgeSlotTysFor ρ_child ρ_parent = [] := by
  simp [FunDecl.remEdgeSlotTysFor, h1, h2]

end LeanDev.LLBCSharp
