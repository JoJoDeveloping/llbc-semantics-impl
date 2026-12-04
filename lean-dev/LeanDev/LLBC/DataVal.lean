/-
  Pure First-Order Data Types (`DataTy`), Values (`DataVal`), Codecs (`toDataValD`, `ofDataValD`),
  and Pure Structural Predicates (`OwnPlainValLLBC`, `OwnPlainValTyLLBC`, `ShrPlainValTyLLBC`,
  `PlainValConcretizes`, `ShareRel`) for `LeanDev.LLBC`.

  Kept completely free of Iris and `LLBCSharp` imports.
-/
import LeanDev.LLBC.Syntax
import LeanDev.PL.Compilation

namespace LeanDev.LLBC

/-! ## 1. First-Order Data Types and Values (`DataTy`, `DataVal`) -/

/-- First-order region-erased data types for `LLBC` / `LLBC#` values. -/
inductive DataTy where
  | bool
  | int
  | unit
  | pair (τ₀ τ₁ : DataTy)
  | sum (τ₀ τ₁ : DataTy)
  | ptr
  | cellId
  | adt (name : AdtName) (model : ModelTy)
  deriving DecidableEq, Repr, Inhabited

/-- First-order concrete data values without closures or borrow/loan tokens. -/
inductive DataVal where
  | lit (l : Lit)
  | pair (v₀ v₁ : DataVal)
  | inl (v : DataVal)
  | inr (v : DataVal)
  | rawPtr (bi : Nat) (off : Nat)
  | cellId (cid : CellId)
  | adt (name : AdtName) (mv : ModelVal)
  deriving DecidableEq, Repr

instance : Inhabited DataVal := ⟨.lit .unit⟩

@[match_pattern] abbrev DataVal.bool (b : Bool) : DataVal := .lit (.bool b)
@[match_pattern] abbrev DataVal.int (n : Int) : DataVal := .lit (.int n)
@[match_pattern] abbrev DataVal.unit : DataVal := .lit .unit
@[match_pattern] abbrev DataVal.addr (a : PL.Addr) : DataVal := .rawPtr a.blockId a.offset

/-- Erase an `LLBC.Ty` to its first-order `DataTy`. -/
def eraseTyDataLLBC : Ty → DataTy
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (eraseTyDataLLBC τ₀) (eraseTyDataLLBC τ₁)
  | .sum τ₀ τ₁ => .sum (eraseTyDataLLBC τ₀) (eraseTyDataLLBC τ₁)
  | .ref _ τ | .refMut _ τ => eraseTyDataLLBC τ
  | .rawPtr _ => .ptr
  | .unsafeCell _ => .cellId
  | .adt s => .adt s.name s.model

@[simp] theorem eraseTyDataLLBC_bool : eraseTyDataLLBC .bool = .bool := rfl
@[simp] theorem eraseTyDataLLBC_int : eraseTyDataLLBC .int = .int := rfl
@[simp] theorem eraseTyDataLLBC_unit : eraseTyDataLLBC .unit = .unit := rfl
@[simp] theorem eraseTyDataLLBC_pair (τ₀ τ₁ : Ty) :
    eraseTyDataLLBC (.pair τ₀ τ₁) = .pair (eraseTyDataLLBC τ₀) (eraseTyDataLLBC τ₁) := rfl
@[simp] theorem eraseTyDataLLBC_sum (τ₀ τ₁ : Ty) :
    eraseTyDataLLBC (.sum τ₀ τ₁) = .sum (eraseTyDataLLBC τ₀) (eraseTyDataLLBC τ₁) := rfl
@[simp] theorem eraseTyDataLLBC_ref (ρ : RegionVar) (τ : Ty) :
    eraseTyDataLLBC (.ref ρ τ) = eraseTyDataLLBC τ := rfl
@[simp] theorem eraseTyDataLLBC_refMut (ρ : RegionVar) (τ : Ty) :
    eraseTyDataLLBC (.refMut ρ τ) = eraseTyDataLLBC τ := rfl
@[simp] theorem eraseTyDataLLBC_rawPtr (τ : Ty) :
    eraseTyDataLLBC (.rawPtr τ) = .ptr := rfl
@[simp] theorem eraseTyDataLLBC_unsafeCell (τ : Ty) :
    eraseTyDataLLBC (.unsafeCell τ) = .cellId := rfl
@[simp] theorem eraseTyDataLLBC_adt (s : AdtSpec) :
    eraseTyDataLLBC (.adt s) = .adt s.name s.model := rfl

/-- Canonical default `DataVal` of a `DataTy`. -/
def defaultValOfDataTy : DataTy → DataVal
  | .bool => .lit (.bool Bool.false)
  | .int => .lit (.int 0)
  | .unit => .lit .unit
  | .pair τ₀ τ₁ => .pair (defaultValOfDataTy τ₀) (defaultValOfDataTy τ₁)
  | .sum τ₀ _ => .inl (defaultValOfDataTy τ₀)
  | .ptr => .rawPtr 0 0
  | .cellId => .cellId 0
  | .adt n m => .adt n (toModelVal m (defaultModelLeanVal m))

/-- Convert a `ModelTy` from `AdtSpec.regionBackModels` into a first-order `DataTy`. -/
def modelTyToBackDataTy (name : AdtName) : ModelTy → DataTy
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .prod a b => .pair (modelTyToBackDataTy name a) (modelTyToBackDataTy name b)
  | .sum a b => .sum (modelTyToBackDataTy name a) (modelTyToBackDataTy name b)
  | .nat => .adt name .nat
  | .list a => .adt name (.list a)

/-- Convert a `ModelVal` from an ADT model into its corresponding first-order back `DataVal`
    (matching `modelTyToBackDataTy`). -/
def modelValToBackDataVal (name : AdtName) : ModelVal → DataVal
  | .int i => .lit (.int i)
  | .bool b => .lit (.bool b)
  | .unit => .lit .unit
  | .prod a b => .pair (modelValToBackDataVal name a) (modelValToBackDataVal name b)
  | .inl a => .inl (modelValToBackDataVal name a)
  | .inr b => .inr (modelValToBackDataVal name b)
  | .nat n => .adt name (.nat n)
  | .listNil => .adt name .listNil
  | .listCons hd tl => .adt name (.listCons hd tl)

/-- Convention-based back-value produced when forgetting an ADT symbolic value:
    returns `modelValToBackDataVal s.name mv` when `s.regionBackModels[idx]? = some (some s.model)`,
    falling back to `defaultValOfDataTy` for distinct sub-models or `.lit .unit` for shared/missing entries. -/
def adtForgetBackVal (s : AdtSpec) (idx : Nat) (mv : ModelVal) : DataVal :=
  match s.regionBackModels[idx]? with
  | some (some m) =>
    if m == s.model then modelValToBackDataVal s.name mv
    else defaultValOfDataTy (modelTyToBackDataTy s.name m)
  | _ => .lit .unit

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
  | cellId (cid : CellId) :
      DataValHasTy (.cellId cid) .cellId
  | adt {n' n : AdtName} {mv : ModelVal} {m : ModelTy}
      (hname : n' = n) (hmodel : ModelValHasTy mv m) :
      DataValHasTy (.adt n' mv) (.adt n m)

@[simp] theorem dataValHasTy_adt_iff (n' : AdtName) (mv : ModelVal) (n : AdtName) (m : ModelTy) :
    DataValHasTy (.adt n' mv) (.adt n m) ↔ n' = n ∧ ModelValHasTy mv m :=
  ⟨fun | .adt h1 h2 => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => .adt h1 h2⟩

theorem defaultValOfDataTy_hasTy (τ : DataTy) :
    DataValHasTy (defaultValOfDataTy τ) τ := by
  induction τ with
  | bool => exact .litBool Bool.false
  | int => exact .litInt 0
  | unit => exact .litUnit
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sum _ _ ih₀ _ => exact .inl ih₀
  | ptr => exact .rawPtr 0 0
  | cellId => exact .cellId 0
  | adt n m => exact .adt rfl (toModelVal_hasTy m (defaultModelLeanVal m))

theorem modelValToBackDataVal_hasTy (name : AdtName) {mv : ModelVal} {m : ModelTy}
    (hm : ModelValHasTy mv m) :
    DataValHasTy (modelValToBackDataVal name mv) (modelTyToBackDataTy name m) := by
  induction hm with
  | nat n => exact .adt rfl (.nat n)
  | int i => exact .litInt i
  | bool b => exact .litBool b
  | unit => exact .litUnit
  | prod _ _ iha ihb => exact .pair iha ihb
  | inl _ iha => exact .inl iha
  | inr _ ihb => exact .inr ihb
  | listNil => exact .adt rfl .listNil
  | listCons hhd htl _ _ => exact .adt rfl (.listCons hhd htl)

/-! ## 2. Native Lean Type Interpretation & Retractable Codec -/

/-- Native Lean type interpretation of a first-order `DataTy`. -/
@[reducible] def eraseDataTy : DataTy → Type
  | .bool => Bool
  | .int => Int
  | .unit => Unit
  | .pair τ₀ τ₁ => eraseDataTy τ₀ × eraseDataTy τ₁
  | .sum τ₀ τ₁ => eraseDataTy τ₀ ⊕ eraseDataTy τ₁
  | .ptr => PL.Addr
  | .cellId => CellId
  | .adt _ m => m.LeanTy

/-- Canonical default value in `eraseDataTy τ`. -/
def defaultEraseDataVal : (τ : DataTy) → eraseDataTy τ
  | .bool => Bool.false
  | .int => 0
  | .unit => ()
  | .pair τ₀ τ₁ => (defaultEraseDataVal τ₀, defaultEraseDataVal τ₁)
  | .sum τ₀ _ => .inl (defaultEraseDataVal τ₀)
  | .ptr => ⟨0, 0⟩
  | .cellId => 0
  | .adt _ m => defaultModelLeanVal m

/-- Encode a native Lean value `x : eraseDataTy τ` as a `DataVal`. -/
def toDataValD : (τ : DataTy) → eraseDataTy τ → DataVal
  | .bool, b => .lit (.bool b)
  | .int, n => .lit (.int n)
  | .unit, _ => .lit .unit
  | .pair τ₀ τ₁, x => .pair (toDataValD τ₀ x.1) (toDataValD τ₁ x.2)
  | .sum τ₀ _, .inl x => .inl (toDataValD τ₀ x)
  | .sum _ τ₁, .inr x => .inr (toDataValD τ₁ x)
  | .ptr, a => .rawPtr a.blockId a.offset
  | .cellId, cid => .cellId cid
  | .adt n m, x => .adt n (toModelVal m x)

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
  | .cellId, .cellId cid => some cid
  | .adt n m, .adt n' mv => if n == n' then ofModelVal m mv else none
  | _, _ => none

/-- Right-nested product interpretation of a list of `DataTy`s. -/
@[reducible] def EraseDataTyList : List DataTy → Type
  | [] => Unit
  | τ :: τs => eraseDataTy τ × EraseDataTyList τs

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
  | cellId => rfl
  | adt n m => simp [toDataValD, ofDataValD]

theorem toDataValD_inj {τ : DataTy} {x y : eraseDataTy τ} :
    toDataValD τ x = toDataValD τ y ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (ofDataValD τ) h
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
  | cellId => exact .cellId x
  | adt n m => exact .adt rfl (toModelVal_hasTy m x)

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
    | cellId =>
      cases v with
      | cellId cid => simp [ofDataValD] at h; subst h; rfl
      | _ => simp [ofDataValD] at h
    | adt n m =>
      cases v with
      | adt n' mv =>
        simp only [ofDataValD] at h
        split at h
        · rename_i hne
          rw [beq_iff_eq] at hne
          subst hne
          simp [toDataValD, ofModelVal_eq_some_iff.mp h]
        · contradiction
      | _ => simp [ofDataValD] at h
  · rintro rfl; exact ofDataValD_toDataValD τ x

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
  | cellId cid => exact ⟨cid, rfl⟩
  | @adt n' n mv m hname hmodel =>
    subst hname
    obtain ⟨x, hx⟩ := exists_of_modelValHasTy hmodel
    exact ⟨x, by simp [toDataValD, hx]⟩

theorem toDataValD_defaultEraseDataVal (τ : DataTy) :
    toDataValD τ (defaultEraseDataVal τ) = defaultValOfDataTy τ := by
  induction τ with
  | bool | int | unit | ptr | cellId => rfl
  | pair _ _ ih₀ ih₁ => simp [toDataValD, defaultEraseDataVal, defaultValOfDataTy, ih₀, ih₁]
  | sum _ _ ih₀ _ => simp [toDataValD, defaultEraseDataVal, defaultValOfDataTy, ih₀]
  | adt _ _ => rfl

@[simp]
theorem toDataValListD_length (τs : List DataTy) (xs : EraseDataTyList τs) :
    (toDataValListD τs xs).length = τs.length := by
  induction τs with
  | nil => rfl
  | cons _ _ ih => simp [toDataValListD, ih]

@[simp]
theorem ofDataValListD_toDataValListD (τs : List DataTy) (xs : EraseDataTyList τs) :
    ofDataValListD τs (toDataValListD τs xs) = some xs := by
  induction τs with
  | nil => cases xs; rfl
  | cons τ τs ih =>
    rcases xs with ⟨x, xs⟩
    simp [toDataValListD, ofDataValListD, ih xs]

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

theorem toDataValListD_inj {τs : List DataTy} {xs ys : EraseDataTyList τs} :
    toDataValListD τs xs = toDataValListD τs ys ↔ xs = ys := by
  constructor
  · intro h
    have h' := congrArg (ofDataValListD τs) h
    simpa using h'
  · rintro rfl; rfl

/-! ## 3. Pure Non-Mutual Plain Value Predicates & `ShareRel` -/

/-- Pure structural correspondence between plain owned `LLBC.Val` (`lit`, `rawPtr`, `unsafeCell`,
    `adt`, `pair`, `left`, `right`) and `DataVal`. -/
inductive OwnPlainValLLBC : Val → DataVal → Prop where
  | lit (l : Lit) : OwnPlainValLLBC (.lit l) (.lit l)
  | rawPtr (bi off : Nat) : OwnPlainValLLBC (.rawPtr bi off) (.rawPtr bi off)
  | unsafeCell (τ : Ty) (cid : CellId) (vs : PL.PLVal) :
      OwnPlainValLLBC (.unsafeCell τ cid vs) (.cellId cid)
  | adt (s : AdtSpec) (mv aux : ModelVal) (vs : PL.PLVal) :
      OwnPlainValLLBC (.adt s mv aux vs) (.adt s.name mv)
  | pair {v₀ v₁ : Val} {hv₀ hv₁ : DataVal}
      (h₀ : OwnPlainValLLBC v₀ hv₀) (h₁ : OwnPlainValLLBC v₁ hv₁) :
      OwnPlainValLLBC (.pair v₀ v₁) (.pair hv₀ hv₁)
  | left {v : Val} {τ₁ : Ty} {hv : DataVal}
      (h : OwnPlainValLLBC v hv) :
      OwnPlainValLLBC (.left v τ₁) (.inl hv)
  | right {v : Val} {τ₀ : Ty} {hv : DataVal}
      (h : OwnPlainValLLBC v hv) :
      OwnPlainValLLBC (.right v τ₀) (.inr hv)

namespace OwnPlainValLLBC

theorem isLLBC {v : Val} {hv : DataVal} (h : OwnPlainValLLBC v hv) :
    v.isLLBC = Bool.true := by
  induction h <;> simp [Val.isLLBC, *]

theorem hasNoLoanShr {v : Val} {hv : DataVal} (h : OwnPlainValLLBC v hv) :
    v.hasNoLoanShr = Bool.true := by
  induction h <;> simp [Val.hasNoLoanShr, *]

theorem hasOuterLoan_false {v : Val} {hv : DataVal} (h : OwnPlainValLLBC v hv) :
    v.hasOuterLoan = Bool.false := by
  induction h <;> simp [Val.hasOuterLoan, *]

theorem stripShrLoans {v : Val} {hv : DataVal} (h : OwnPlainValLLBC v hv) :
    v.stripShrLoans = v :=
  Val.stripShrLoans_eq_self h.hasNoLoanShr

end OwnPlainValLLBC

/-- Type-indexed owned plain-value correspondence `OwnPlainValTyLLBC τ v hv` at `LLBC.Ty`. -/
inductive OwnPlainValTyLLBC : Ty → Val → DataVal → Prop where
  | bool (b : Bool) : OwnPlainValTyLLBC .bool (.lit (.bool b)) (.lit (.bool b))
  | int (n : Int) : OwnPlainValTyLLBC .int (.lit (.int n)) (.lit (.int n))
  | unit : OwnPlainValTyLLBC .unit (.lit .unit) (.lit .unit)
  | rawPtr (bi off : Nat) (τ : Ty) :
      OwnPlainValTyLLBC (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off)
  | unsafeCell {τ : Ty} {cid : CellId} {vs : PL.PLVal}
      (hlen : vs.length = τ.sizeof) :
      OwnPlainValTyLLBC (.unsafeCell τ) (.unsafeCell τ cid vs) (.cellId cid)
  | adt {s : AdtSpec} {mv ownAux : ModelVal} {vs : PL.PLVal}
      (hmv : ModelValHasTy mv s.model) (hlen : vs.length = s.sizeof) :
      OwnPlainValTyLLBC (.adt s) (.adt s mv ownAux vs) (.adt s.name mv)
  | pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val} {hv₀ hv₁ : DataVal}
      (h₀ : OwnPlainValTyLLBC τ₀ v₀ hv₀) (h₁ : OwnPlainValTyLLBC τ₁ v₁ hv₁) :
      OwnPlainValTyLLBC (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair hv₀ hv₁)
  | left {τ₀ τ₁ : Ty} {v : Val} {τ₁_llbc : Ty} {hv : DataVal}
      (h : OwnPlainValTyLLBC τ₀ v hv) (hsz₁ : τ₁_llbc.sizeof = τ₁.sizeof) :
      OwnPlainValTyLLBC (.sum τ₀ τ₁) (.left v τ₁_llbc) (.inl hv)
  | right {τ₀ τ₁ : Ty} {v : Val} {τ₀_llbc : Ty} {hv : DataVal}
      (h : OwnPlainValTyLLBC τ₁ v hv) (hsz₀ : τ₀_llbc.sizeof = τ₀.sizeof) :
      OwnPlainValTyLLBC (.sum τ₀ τ₁) (.right v τ₀_llbc) (.inr hv)

namespace OwnPlainValTyLLBC

theorem to_ownPlainValLLBC {τ : Ty} {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC τ v hv) : OwnPlainValLLBC v hv := by
  induction h with
  | bool b => exact .lit (.bool b)
  | int n => exact .lit (.int n)
  | unit => exact .lit .unit
  | rawPtr bi off _ => exact .rawPtr bi off
  | unsafeCell _ => exact .unsafeCell _ _ _
  | adt _ _ => exact .adt _ _ _ _
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih

theorem sizeof_eq {τ : Ty} {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC τ v hv) : v.sizeof = τ.sizeof := by
  induction h <;> simp [Val.sizeof, Ty.sizeof, *]

theorem copy_self {τ : Ty} {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC τ v hv) (hcopy : τ.isCopy = Bool.true) : CopyVal v v := by
  induction h with
  | bool b => exact .scalar (.bool b)
  | int n => exact .scalar (.int n)
  | unit => exact .scalar .unit
  | rawPtr bi off _ => exact .rawPtr bi off
  | unsafeCell _ => simp [Ty.isCopy] at hcopy
  | adt _ _ => simp [Ty.isCopy] at hcopy
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .pair (ih₀ hcopy.1) (ih₁ hcopy.2)
  | left _ _ ih =>
    simp only [Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .sumLeft (ih hcopy.1)
  | right _ _ ih =>
    simp only [Ty.isCopy, Bool.and_eq_true] at hcopy
    exact .sumRight (ih hcopy.2)

theorem valHasType {τ : Ty} {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC τ v hv) : DataValHasTy hv (eraseTyDataLLBC τ) := by
  induction h with
  | bool b => exact .litBool b
  | int n => exact .litInt n
  | unit => exact .litUnit
  | rawPtr bi off _ => exact .rawPtr bi off
  | unsafeCell _ => exact .cellId _
  | adt hmv _ => exact .adt rfl hmv
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

theorem inv_int {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC .int v hv) : ∃ n : Int, v = .lit (.int n) ∧ hv = .lit (.int n) := by
  cases h with | int n => exact ⟨n, rfl, rfl⟩

theorem inv_bool {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC .bool v hv) : ∃ b : Bool, v = .lit (.bool b) ∧ hv = .lit (.bool b) := by
  cases h with | bool b => exact ⟨b, rfl, rfl⟩

theorem inv_unit {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC .unit v hv) : v = .lit .unit ∧ hv = .lit .unit := by
  cases h; exact ⟨rfl, rfl⟩

theorem inv_rawPtr {τ : Ty} {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC (.rawPtr τ) v hv) :
    ∃ bi off : Nat, v = .rawPtr bi off ∧ hv = .rawPtr bi off := by
  cases h with | rawPtr bi off _ => exact ⟨bi, off, rfl, rfl⟩

theorem inv_unsafeCell {τ : Ty} {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC (.unsafeCell τ) v hv) :
    ∃ (cid : CellId) (vs : PL.PLVal),
      v = .unsafeCell τ cid vs ∧ hv = .cellId cid ∧ vs.length = τ.sizeof := by
  cases h with | unsafeCell hlen => exact ⟨_, _, rfl, rfl, hlen⟩

theorem inv_adt {s : AdtSpec} {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC (.adt s) v hv) :
    ∃ (mv ownAux : ModelVal) (vs : PL.PLVal),
      v = .adt s mv ownAux vs ∧ hv = .adt s.name mv ∧
      ModelValHasTy mv s.model ∧ vs.length = s.sizeof := by
  cases h with | adt hmv hlen => exact ⟨_, _, _, rfl, rfl, hmv, hlen⟩

theorem inv_pair {τ₀ τ₁ : Ty} {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC (.pair τ₀ τ₁) v hv) :
    ∃ v₀ v₁ hv₀ hv₁, v = .pair v₀ v₁ ∧ hv = .pair hv₀ hv₁ ∧
      OwnPlainValTyLLBC τ₀ v₀ hv₀ ∧ OwnPlainValTyLLBC τ₁ v₁ hv₁ := by
  cases h with | pair h₀ h₁ => exact ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩

theorem inv_sum {τ₀ τ₁ : Ty} {v : Val} {hv : DataVal}
    (h : OwnPlainValTyLLBC (.sum τ₀ τ₁) v hv) :
    (∃ v₀ τ₁_llbc hv₀, v = .left v₀ τ₁_llbc ∧ hv = .inl hv₀ ∧
      τ₁_llbc.sizeof = τ₁.sizeof ∧ v₀.sizeof = τ₀.sizeof ∧ OwnPlainValTyLLBC τ₀ v₀ hv₀) ∨
    (∃ v₁ τ₀_llbc hv₁, v = .right v₁ τ₀_llbc ∧ hv = .inr hv₁ ∧
      τ₀_llbc.sizeof = τ₀.sizeof ∧ v₁.sizeof = τ₁.sizeof ∧ OwnPlainValTyLLBC τ₁ v₁ hv₁) := by
  cases h with
  | left h₀ hsz => exact Or.inl ⟨_, _, _, rfl, rfl, hsz, h₀.sizeof_eq, h₀⟩
  | right h₁ hsz => exact Or.inr ⟨_, _, _, rfl, rfl, hsz, h₁.sizeof_eq, h₁⟩

theorem inv_sum_left {τ₀ τ₁ : Ty} {v : Val} {hv₀ : DataVal}
    (h : OwnPlainValTyLLBC (.sum τ₀ τ₁) v (.inl hv₀)) :
    ∃ v₀ τ₁_llbc, v = .left v₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧
      OwnPlainValTyLLBC τ₀ v₀ hv₀ := by
  cases h with | left h₀ hsz => exact ⟨_, _, rfl, hsz, h₀⟩

theorem inv_sum_right {τ₀ τ₁ : Ty} {v : Val} {hv₀ : DataVal}
    (h : OwnPlainValTyLLBC (.sum τ₀ τ₁) v (.inr hv₀)) :
    ∃ v₀ τ₀_llbc, v = .right v₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧
      OwnPlainValTyLLBC τ₁ v₀ hv₀ := by
  cases h with | right h₀ hsz => exact ⟨_, _, rfl, hsz, h₀⟩

end OwnPlainValTyLLBC

/-- Type-indexed shared plain-value correspondence `ShrPlainValTyLLBC τ u hv` at `LLBC.Ty`,
    matching `.unsafeCellShr` and `.adtShr` in place of `.unsafeCell` and `.adt`. -/
inductive ShrPlainValTyLLBC : Ty → Val → DataVal → Prop where
  | bool (b : Bool) : ShrPlainValTyLLBC .bool (.lit (.bool b)) (.lit (.bool b))
  | int (n : Int) : ShrPlainValTyLLBC .int (.lit (.int n)) (.lit (.int n))
  | unit : ShrPlainValTyLLBC .unit (.lit .unit) (.lit .unit)
  | rawPtr (bi off : Nat) (τ : Ty) :
      ShrPlainValTyLLBC (.rawPtr τ) (.rawPtr bi off) (.rawPtr bi off)
  | unsafeCell (τ : Ty) (cid : CellId) (γ_sh : Nat) :
      ShrPlainValTyLLBC (.unsafeCell τ) (.unsafeCellShr τ cid γ_sh) (.cellId cid)
  | adt {s : AdtSpec} {mv shrAux : ModelVal}
      (hmv : ModelValHasTy mv s.model) :
      ShrPlainValTyLLBC (.adt s) (.adtShr s mv shrAux) (.adt s.name mv)
  | pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val} {hv₀ hv₁ : DataVal}
      (h₀ : ShrPlainValTyLLBC τ₀ v₀ hv₀) (h₁ : ShrPlainValTyLLBC τ₁ v₁ hv₁) :
      ShrPlainValTyLLBC (.pair τ₀ τ₁) (.pair v₀ v₁) (.pair hv₀ hv₁)
  | left {τ₀ τ₁ : Ty} {v : Val} {τ₁_llbc : Ty} {hv : DataVal}
      (h : ShrPlainValTyLLBC τ₀ v hv) (hsz₁ : τ₁_llbc.sizeof = τ₁.sizeof) :
      ShrPlainValTyLLBC (.sum τ₀ τ₁) (.left v τ₁_llbc) (.inl hv)
  | right {τ₀ τ₁ : Ty} {v : Val} {τ₀_llbc : Ty} {hv : DataVal}
      (h : ShrPlainValTyLLBC τ₁ v hv) (hsz₀ : τ₀_llbc.sizeof = τ₀.sizeof) :
      ShrPlainValTyLLBC (.sum τ₀ τ₁) (.right v τ₀_llbc) (.inr hv)

namespace ShrPlainValTyLLBC

theorem sizeof_eq {τ : Ty} {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC τ v hv) : v.sizeof = τ.sizeof := by
  induction h <;> simp [Val.sizeof, Ty.sizeof, *]

theorem valHasType {τ : Ty} {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC τ v hv) : DataValHasTy hv (eraseTyDataLLBC τ) := by
  induction h with
  | bool b => exact .litBool b
  | int n => exact .litInt n
  | unit => exact .litUnit
  | rawPtr bi off _ => exact .rawPtr bi off
  | unsafeCell _ _ _ => exact .cellId _
  | adt hmv => exact .adt rfl hmv
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left _ _ ih => exact .inl ih
  | right _ _ ih => exact .inr ih

theorem isLLBC {τ : Ty} {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC τ v hv) : v.isLLBC = Bool.true := by
  induction h <;> simp [Val.isLLBC, *]

theorem hasNoLoanShr {τ : Ty} {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC τ v hv) : v.hasNoLoanShr = Bool.true := by
  induction h <;> simp [Val.hasNoLoanShr, *]

theorem hasOuterLoan_false {τ : Ty} {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC τ v hv) : v.hasOuterLoan = Bool.false := by
  induction h <;> simp [Val.hasOuterLoan, *]

theorem inv_int {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC .int v hv) : ∃ n : Int, v = .lit (.int n) ∧ hv = .lit (.int n) := by
  cases h with | int n => exact ⟨n, rfl, rfl⟩

theorem inv_bool {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC .bool v hv) : ∃ b : Bool, v = .lit (.bool b) ∧ hv = .lit (.bool b) := by
  cases h with | bool b => exact ⟨b, rfl, rfl⟩

theorem inv_unit {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC .unit v hv) : v = .lit .unit ∧ hv = .lit .unit := by
  cases h; exact ⟨rfl, rfl⟩

theorem inv_rawPtr {τ : Ty} {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC (.rawPtr τ) v hv) :
    ∃ bi off : Nat, v = .rawPtr bi off ∧ hv = .rawPtr bi off := by
  cases h with | rawPtr bi off _ => exact ⟨bi, off, rfl, rfl⟩

theorem inv_unsafeCell {τ : Ty} {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC (.unsafeCell τ) v hv) :
    ∃ (cid : CellId) (γ_sh : Nat),
      v = .unsafeCellShr τ cid γ_sh ∧ hv = .cellId cid := by
  cases h with | unsafeCell _ cid γ_sh => exact ⟨cid, γ_sh, rfl, rfl⟩

theorem inv_adt {s : AdtSpec} {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC (.adt s) v hv) :
    ∃ (mv shrAux : ModelVal),
      v = .adtShr s mv shrAux ∧ hv = .adt s.name mv ∧ ModelValHasTy mv s.model := by
  cases h with | adt hmv => exact ⟨_, _, rfl, rfl, hmv⟩

theorem inv_pair {τ₀ τ₁ : Ty} {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC (.pair τ₀ τ₁) v hv) :
    ∃ v₀ v₁ hv₀ hv₁, v = .pair v₀ v₁ ∧ hv = .pair hv₀ hv₁ ∧
      ShrPlainValTyLLBC τ₀ v₀ hv₀ ∧ ShrPlainValTyLLBC τ₁ v₁ hv₁ := by
  cases h with | pair h₀ h₁ => exact ⟨_, _, _, _, rfl, rfl, h₀, h₁⟩

theorem inv_sum {τ₀ τ₁ : Ty} {v : Val} {hv : DataVal}
    (h : ShrPlainValTyLLBC (.sum τ₀ τ₁) v hv) :
    (∃ v₀ τ₁_llbc hv₀, v = .left v₀ τ₁_llbc ∧ hv = .inl hv₀ ∧
      τ₁_llbc.sizeof = τ₁.sizeof ∧ v₀.sizeof = τ₀.sizeof ∧ ShrPlainValTyLLBC τ₀ v₀ hv₀) ∨
    (∃ v₁ τ₀_llbc hv₁, v = .right v₁ τ₀_llbc ∧ hv = .inr hv₁ ∧
      τ₀_llbc.sizeof = τ₀.sizeof ∧ v₁.sizeof = τ₁.sizeof ∧ ShrPlainValTyLLBC τ₁ v₁ hv₁) := by
  cases h with
  | left h₀ hsz => exact Or.inl ⟨_, _, _, rfl, rfl, hsz, h₀.sizeof_eq, h₀⟩
  | right h₁ hsz => exact Or.inr ⟨_, _, _, rfl, rfl, hsz, h₁.sizeof_eq, h₁⟩

theorem inv_sum_left {τ₀ τ₁ : Ty} {v : Val} {hv₀ : DataVal}
    (h : ShrPlainValTyLLBC (.sum τ₀ τ₁) v (.inl hv₀)) :
    ∃ v₀ τ₁_llbc, v = .left v₀ τ₁_llbc ∧ τ₁_llbc.sizeof = τ₁.sizeof ∧
      ShrPlainValTyLLBC τ₀ v₀ hv₀ := by
  cases h with | left h₀ hsz => exact ⟨_, _, rfl, hsz, h₀⟩

theorem inv_sum_right {τ₀ τ₁ : Ty} {v : Val} {hv₀ : DataVal}
    (h : ShrPlainValTyLLBC (.sum τ₀ τ₁) v (.inr hv₀)) :
    ∃ v₀ τ₀_llbc, v = .right v₀ τ₀_llbc ∧ τ₀_llbc.sizeof = τ₀.sizeof ∧
      ShrPlainValTyLLBC τ₁ v₀ hv₀ := by
  cases h with | right h₀ hsz => exact ⟨_, _, rfl, hsz, h₀⟩

end ShrPlainValTyLLBC

/-- Pure borrow-free flat cell-list concretization `PlainValConcretizes v vs`
    (independent of `addrof` and `SemAdtEnv`). -/
def PlainValConcretizes : Val → PL.PLVal → Prop
  | .lit l, vs => vs = [.lit (PL.compileLit l)]
  | .bot τ, vs => vs.length = τ.sizeof
  | .pair v₀ v₁, vs =>
    ∃ vs₀ vs₁, vs = vs₀ ++ vs₁ ∧ PlainValConcretizes v₀ vs₀ ∧ PlainValConcretizes v₁ vs₁
  | .left v τ₁, vs =>
    ∃ vs₀ pad, vs = .false :: (vs₀ ++ pad) ∧
      PlainValConcretizes v vs₀ ∧ pad.length = τ₁.sizeof - v.sizeof
  | .right v τ₀, vs =>
    ∃ vs₀ pad, vs = .true :: (vs₀ ++ pad) ∧
      PlainValConcretizes v vs₀ ∧ pad.length = τ₀.sizeof - v.sizeof
  | .rawPtr bi off, vs => vs = [.ptr ⟨bi, off⟩]
  | .unsafeCell τ _ vs', vs => vs = vs' ∧ vs'.length = τ.sizeof
  | .adt s _ _ vs', vs => vs = vs' ∧ vs'.length = s.sizeof
  | .borrowMut _ _, _ | .borrowShr _, _ | .borrowRes _, _
  | .loanMut _ _, _ | .loanShr _ _, _ | .loc _ _, _ | .ptr _, _
  | .unsafeCellShr _ _ _, _ | .adtShr _ _ _, _ => False

theorem PlainValConcretizes.length_eq {v : Val} {vs : PL.PLVal}
    (h : PlainValConcretizes v vs) :
    vs.length = v.sizeof := by
  induction v generalizing vs with
  | lit _ | rawPtr _ _ => subst h; rfl
  | bot _ => exact h
  | unsafeCell τ cid vs' =>
    rcases h with ⟨rfl, hlen⟩
    exact hlen
  | adt s mv aux vs' =>
    rcases h with ⟨rfl, hlen⟩
    exact hlen
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases h with ⟨vs₀, vs₁, rfl, h₀, h₁⟩
    simp [Val.sizeof, ih₀ h₀, ih₁ h₁]
  | left v τ₁ ih =>
    rcases h with ⟨vs₀, pad, rfl, h₀, hpad⟩
    have hlen₀ := ih h₀
    simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]
    omega
  | right v τ₀ ih =>
    rcases h with ⟨vs₀, pad, rfl, h₀, hpad⟩
    have hlen₀ := ih h₀
    simp only [List.length_cons, List.length_append, hlen₀, hpad, Val.sizeof]
    omega
  | borrowMut _ _ | borrowShr _ | borrowRes _
  | loanMut _ _ | loanShr _ _ | loc _ _ | ptr _
  | unsafeCellShr _ _ _ | adtShr _ _ _ => exact False.elim h

theorem PlainValConcretizes.ne_nil {v : Val} {vs : PL.PLVal}
    (h : PlainValConcretizes v vs) :
    vs ≠ [] := by
  intro hnil
  have hlen := h.length_eq
  rw [hnil, List.length_nil] at hlen
  have hpos := v.sizeof_pos
  omega

/-- Pure structural relation pairing an owned `LLBC.Val` with its shared counterpart `u_shr`:
    - structural on `pair`, `left`, `right`, `borrowMut`
    - identity on `lit`, `bot`, `rawPtr`, `borrowShr`, `borrowRes`, `loanMut`, `loanShr`
    - pairs `.unsafeCell τ cid vs` (`vs.length = τ.sizeof`) with `.unsafeCellShr τ cid γ_sh`
    - pairs `.adt s mv ownAux vs` (`vs.length = s.sizeof`) with `.adtShr s mv shrAux` -/
inductive ShareRel : Val → Val → Prop where
  | lit (l : Lit) : ShareRel (.lit l) (.lit l)
  | bot (τ : Ty) : ShareRel (.bot τ) (.bot τ)
  | rawPtr (bi off : Nat) : ShareRel (.rawPtr bi off) (.rawPtr bi off)
  | borrowShr (ℓ : Loan) : ShareRel (.borrowShr ℓ) (.borrowShr ℓ)
  | borrowRes (ℓ : Loan) : ShareRel (.borrowRes ℓ) (.borrowRes ℓ)
  | loanMut (ℓ : Loan) (τ : Ty) : ShareRel (.loanMut ℓ τ) (.loanMut ℓ τ)
  | loanShr (ℓ : Loan) (v : Val) : ShareRel (.loanShr ℓ v) (.loanShr ℓ v)
  | borrowMut {ℓ : Loan} {v u : Val} (h : ShareRel v u) :
      ShareRel (.borrowMut ℓ v) (.borrowMut ℓ u)
  | pair {v₀ v₁ u₀ u₁ : Val} (h₀ : ShareRel v₀ u₀) (h₁ : ShareRel v₁ u₁) :
      ShareRel (.pair v₀ v₁) (.pair u₀ u₁)
  | left {v u : Val} {τ₁ : Ty} (h : ShareRel v u) :
      ShareRel (.left v τ₁) (.left u τ₁)
  | right {v u : Val} {τ₀ : Ty} (h : ShareRel v u) :
      ShareRel (.right v τ₀) (.right u τ₀)
  | unsafeCell {τ : Ty} {cid : CellId} {vs : PL.PLVal} {γ_sh : Nat}
      (hlen : vs.length = τ.sizeof) :
      ShareRel (.unsafeCell τ cid vs) (.unsafeCellShr τ cid γ_sh)
  | adt {s : AdtSpec} {mv ownAux shrAux : ModelVal} {vs : PL.PLVal}
      (hlen : vs.length = s.sizeof) :
      ShareRel (.adt s mv ownAux vs) (.adtShr s mv shrAux)

namespace ShareRel

theorem sizeof_eq {v_own u_shr : Val} (h : ShareRel v_own u_shr) :
    u_shr.sizeof = v_own.sizeof := by
  induction h <;> simp [Val.sizeof, *]

theorem ownPlainValTy_iff_shrPlainValTy {v_own u_shr : Val} (h : ShareRel v_own u_shr) :
    ∀ {τ : Ty} {hv : DataVal}, OwnPlainValTyLLBC τ v_own hv ↔ ShrPlainValTyLLBC τ u_shr hv := by
  induction h with
  | lit l =>
    intro τ hv
    constructor
    · intro ho; cases ho with
      | bool b => exact .bool b
      | int n => exact .int n
      | unit => exact .unit
    · intro hs; cases hs with
      | bool b => exact .bool b
      | int n => exact .int n
      | unit => exact .unit
  | bot _ | borrowShr _ | borrowRes _ | loanMut _ _ | loanShr _ _ | borrowMut _ =>
    intro τ hv
    constructor
    · intro ho; cases ho
    · intro hs; cases hs
  | rawPtr bi off =>
    intro τ hv
    exact ⟨fun | .rawPtr _ _ τ' => .rawPtr bi off τ', fun | .rawPtr _ _ τ' => .rawPtr bi off τ'⟩
  | unsafeCell hlen =>
    intro τ hv
    constructor
    · intro ho; cases ho with | unsafeCell _ => exact .unsafeCell _ _ _
    · intro hs; cases hs with | unsafeCell _ _ _ => exact .unsafeCell hlen
  | adt hlen =>
    intro τ hv
    constructor
    · intro ho; cases ho with | adt hmv _ => exact .adt hmv
    · intro hs; cases hs with | adt hmv => exact .adt hmv hlen
  | pair _ _ ih₀ ih₁ =>
    intro τ hv
    constructor
    · intro ho; cases ho with | pair h₀ h₁ => exact .pair (ih₀.mp h₀) (ih₁.mp h₁)
    · intro hs; cases hs with | pair h₀ h₁ => exact .pair (ih₀.mpr h₀) (ih₁.mpr h₁)
  | left _ ih =>
    intro τ hv
    constructor
    · intro ho; cases ho with | left h₀ hsz => exact .left (ih.mp h₀) hsz
    · intro hs; cases hs with | left h₀ hsz => exact .left (ih.mpr h₀) hsz
  | right _ ih =>
    intro τ hv
    constructor
    · intro ho; cases ho with | right h₀ hsz => exact .right (ih.mp h₀) hsz
    · intro hs; cases hs with | right h₀ hsz => exact .right (ih.mpr h₀) hsz

end ShareRel

end LeanDev.LLBC
