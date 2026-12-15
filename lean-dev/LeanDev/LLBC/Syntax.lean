/-
  Unified Syntax and Value Domains for LLBC, HLPL, and HLPL+
  (Figure 1 of `pdf/rules.pdf` and Figures 13, 21 of arXiv:2404.02680).
-/
import LeanDev.PL.Cell

namespace LeanDev.LLBC

/-- Program variable identifier (`x ∈ Var`). -/
abbrev Var := String

/-- Anonymous (ghost) variable identifier (`_x ∈ Unnamed`). -/
abbrev Unnamed := Nat

/-- Scoped program variable identifier `(frame, name)` where `frame = 0` is the active frame,
    `frame = -1` is the callee staging frame during `PassArgs`, and `frame > 0` are caller frames. -/
structure ScopedVar where
  frame : Int
  name : Var
  deriving DecidableEq, Repr, Inhabited

namespace ScopedVar

instance : Ord ScopedVar where
  compare a b :=
    match compare a.frame b.frame with
    | .lt => .lt
    | .gt => .gt
    | .eq => compare a.name b.name

theorem compare_def (a b : ScopedVar) :
    compare a b = match compare a.frame b.frame with
      | .lt => .lt
      | .gt => .gt
      | .eq => compare a.name b.name := rfl

instance instLawfulEqOrdScopedVar : Std.LawfulEqOrd ScopedVar where
  compare_self {a} := by
    rw [compare_def]
    simp
  eq_of_compare {a b} h := by
    rw [compare_def] at h
    split at h <;> try contradiction
    rename_i hf
    have hf_eq := Int.instLawfulEqOrd.eq_of_compare hf
    have hn_eq := String.instLawfulEqOrd.eq_of_compare h
    cases a; cases b; subst hf_eq; subst hn_eq; rfl

instance instTransOrdScopedVar : Std.TransOrd ScopedVar where
  eq_swap {a b} := by
    rw [compare_def, compare_def]
    have hf := Int.instTransOrd.eq_swap (a := a.frame) (b := b.frame)
    have hn := String.instTransOrd.eq_swap (a := a.name) (b := b.name)
    split <;> split <;> try simp_all
  isLE_trans {a b c} hab hbc := by
    rcases a with ⟨af, an⟩
    rcases b with ⟨bf, bn⟩
    rcases c with ⟨cf, cn⟩
    rw [compare_def] at hab hbc ⊢
    have hf_le := Int.instTransOrd.isLE_trans (a := af) (b := bf) (c := cf)
    cases h₁ : compare af bf <;> simp [h₁] at hab <;>
    cases h₂ : compare bf cf <;> simp [h₂] at hbc
    · -- h₁ : lt, h₂ : lt
      have h_trans : (compare af cf).isLE = true := hf_le (by simp [h₁]) (by simp [h₂])
      cases h₃ : compare af cf <;> simp [h₃] at h_trans ⊢
      have hf₃ := Int.instLawfulEqOrd.eq_of_compare h₃
      have h_swap := Int.instTransOrd.eq_swap (a := cf) (b := bf)
      subst hf₃
      rw [h₁] at h_swap; rw [h₂] at h_swap; contradiction
    · -- h₁ : lt, h₂ : eq
      have hf₂ := Int.instLawfulEqOrd.eq_of_compare h₂
      subst hf₂
      rw [h₁]; simp
    · -- h₁ : eq, h₂ : lt
      have hf₁ := Int.instLawfulEqOrd.eq_of_compare h₁
      subst hf₁
      rw [h₂]; simp
    · -- h₁ : eq, h₂ : eq
      have hf₁ := Int.instLawfulEqOrd.eq_of_compare h₁
      have hf₂ := Int.instLawfulEqOrd.eq_of_compare h₂
      subst hf₁; subst hf₂
      rw [Int.instLawfulEqOrd.compare_self]; simp
      exact String.instTransOrd.isLE_trans hab hbc

end ScopedVar

/-- Environment binding identifier (`id ::= (frame, x) | _x`). -/
inductive Ident where
  | scoped (x : ScopedVar)
  | unnamed (i : Unnamed)
  deriving DecidableEq, Repr, Inhabited, Ord

instance : Std.TransOrd Ident where
  eq_swap {a b} := by
    cases a <;> cases b <;> simp [compare, instOrdIdent.ord]
    · exact ScopedVar.instTransOrdScopedVar.eq_swap
    · exact Nat.instTransOrd.eq_swap
  isLE_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [compare, instOrdIdent.ord] at *
    · exact ScopedVar.instTransOrdScopedVar.isLE_trans hab hbc
    · exact Nat.instTransOrd.isLE_trans hab hbc

instance : Std.LawfulEqOrd Ident where
  compare_self {a} := by
    cases a <;> simp [compare, instOrdIdent.ord]
    · exact ScopedVar.instLawfulEqOrdScopedVar.compare_self
    · exact Nat.instLawfulEqOrd.compare_self
  eq_of_compare {a b} h := by
    cases a <;> cases b <;> simp [compare, instOrdIdent.ord] at *
    · exact ScopedVar.instLawfulEqOrdScopedVar.eq_of_compare h
    · exact Nat.instLawfulEqOrd.eq_of_compare h

namespace Ident

end Ident

/-- Loan / location identifier (`ℓ ∈ Loan`). -/
abbrev Loan := Nat

/-- Per-thread ghost state handle (`locName` for `RtLoc ⇀_fin LLBC.Val` and `naPool` for
    `NonAtomicInvariant` pool). -/
structure ThreadId where
  locName : Nat
  naPool : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Logical `UnsafeCell` identifier (`cid ∈ CellId`). -/
abbrev CellId := Nat

/-- Nominal ADT / wrapper type name (`name ∈ AdtName`). -/
abbrev AdtName := String

/-- Pair and sum projections (`f ::= fst | snd | left | right`). -/
inductive Field where
  | fst
  | snd
  | left
  | right
  deriving DecidableEq, Repr, Inhabited

/-- Region (lifetime) identifier (`ρ ∈ RegionVar`). -/
abbrev RegionVar := Nat

/-! ## Logical Host Model Shapes (`ModelTy`, `ModelVal`) & Open ADTs (`AdtFlags`, `AdtSpec`) -/

/-- Compositional logical host model shapes for open nominal ADTs. -/
inductive ModelTy where
  | nat
  | int
  | bool
  | unit
  | prod (a b : ModelTy)
  | sum (a b : ModelTy)
  | list (a : ModelTy)
  deriving DecidableEq, Repr, Inhabited

/-- Non-nested logical model values corresponding to `ModelTy`. -/
inductive ModelVal where
  | nat (n : Nat)
  | int (i : Int)
  | bool (b : Bool)
  | unit
  | prod (a b : ModelVal)
  | inl (a : ModelVal)
  | inr (b : ModelVal)
  | listNil
  | listCons (hd tl : ModelVal)
  deriving DecidableEq, Repr, Inhabited

/-- Native Lean type interpretation of a `ModelTy`. -/
@[reducible] def ModelTy.LeanTy : ModelTy → Type
  | .nat => Nat
  | .int => Int
  | .bool => Bool
  | .unit => Unit
  | .prod a b => a.LeanTy × b.LeanTy
  | .sum a b => a.LeanTy ⊕ b.LeanTy
  | .list a => List a.LeanTy

/-- Typing judgment `ModelValHasTy mv m` for logical model values. -/
inductive ModelValHasTy : ModelVal → ModelTy → Prop where
  | nat (n : Nat) : ModelValHasTy (.nat n) .nat
  | int (i : Int) : ModelValHasTy (.int i) .int
  | bool (b : Bool) : ModelValHasTy (.bool b) .bool
  | unit : ModelValHasTy .unit .unit
  | prod {a b : ModelVal} {ma mb : ModelTy}
      (ha : ModelValHasTy a ma) (hb : ModelValHasTy b mb) :
      ModelValHasTy (.prod a b) (.prod ma mb)
  | inl {a : ModelVal} {ma mb : ModelTy}
      (ha : ModelValHasTy a ma) :
      ModelValHasTy (.inl a) (.sum ma mb)
  | inr {b : ModelVal} {ma mb : ModelTy}
      (hb : ModelValHasTy b mb) :
      ModelValHasTy (.inr b) (.sum ma mb)
  | listNil {ma : ModelTy} :
      ModelValHasTy .listNil (.list ma)
  | listCons {hd tl : ModelVal} {ma : ModelTy}
      (hhd : ModelValHasTy hd ma) (htl : ModelValHasTy tl (.list ma)) :
      ModelValHasTy (.listCons hd tl) (.list ma)

/-- Canonical default `ModelVal` of a `ModelTy`. -/
def defaultModelVal : ModelTy → ModelVal
  | .nat => .nat 0
  | .int => .int 0
  | .bool => .bool Bool.false
  | .unit => .unit
  | .prod a b => .prod (defaultModelVal a) (defaultModelVal b)
  | .sum a _ => .inl (defaultModelVal a)
  | .list _ => .listNil

/-- Canonical default value in `m.LeanTy`. -/
def defaultModelLeanVal : (m : ModelTy) → m.LeanTy
  | .nat => 0
  | .int => 0
  | .bool => Bool.false
  | .unit => ()
  | .prod a b => (defaultModelLeanVal a, defaultModelLeanVal b)
  | .sum a _ => .inl (defaultModelLeanVal a)
  | .list _ => []

/-- Encode a native `m.LeanTy` value as a `ModelVal`. -/
def toModelVal : (m : ModelTy) → m.LeanTy → ModelVal
  | .nat, n => .nat n
  | .int, i => .int i
  | .bool, b => .bool b
  | .unit, _ => .unit
  | .prod a b, x => .prod (toModelVal a x.1) (toModelVal b x.2)
  | .sum a _, .inl x => .inl (toModelVal a x)
  | .sum _ b, .inr x => .inr (toModelVal b x)
  | .list a, xs => xs.foldr (fun hd acc => .listCons (toModelVal a hd) acc) .listNil

/-- Helper to decode a `ModelVal` list using an element decoder `f`. -/
def ofModelValList {α : Type} (f : ModelVal → Option α) : ModelVal → Option (List α)
  | .listNil => some []
  | .listCons hd tl =>
    match f hd, ofModelValList f tl with
    | some x, some xs => some (x :: xs)
    | _, _ => none
  | _ => none

/-- Decode a `ModelVal` into `m.LeanTy`, returning `none` on shape mismatch. -/
def ofModelVal : (m : ModelTy) → ModelVal → Option m.LeanTy
  | .nat, .nat n => some n
  | .int, .int i => some i
  | .bool, .bool b => some b
  | .unit, .unit => some ()
  | .prod a b, .prod va vb =>
    match ofModelVal a va, ofModelVal b vb with
    | some xa, some xb => some (xa, xb)
    | _, _ => none
  | .sum a _, .inl va => (ofModelVal a va).map Sum.inl
  | .sum _ b, .inr vb => (ofModelVal b vb).map Sum.inr
  | .list a, v => ofModelValList (ofModelVal a) v
  | _, _ => none

@[simp] theorem toModelVal_list_nil (a : ModelTy) :
    toModelVal (.list a) [] = .listNil := rfl

@[simp] theorem toModelVal_list_cons (a : ModelTy) (x : a.LeanTy) (xs : List a.LeanTy) :
    toModelVal (.list a) (x :: xs) = .listCons (toModelVal a x) (toModelVal (.list a) xs) := rfl

theorem defaultModelVal_hasTy (m : ModelTy) :
    ModelValHasTy (defaultModelVal m) m := by
  induction m with
  | nat => exact .nat 0
  | int => exact .int 0
  | bool => exact .bool Bool.false
  | unit => exact .unit
  | prod _ _ iha ihb => exact .prod iha ihb
  | sum _ _ iha _ => exact .inl iha
  | list _ _ => exact .listNil

theorem toModelVal_default (m : ModelTy) :
    toModelVal m (defaultModelLeanVal m) = defaultModelVal m := by
  induction m with
  | nat | int | bool | unit | list _ => rfl
  | prod _ _ iha ihb => simp [toModelVal, defaultModelLeanVal, defaultModelVal, iha, ihb]
  | sum _ _ iha _ => simp [toModelVal, defaultModelLeanVal, defaultModelVal, iha]

private theorem ofModelValList_foldr {α : Type} {f : ModelVal → Option α} {g : α → ModelVal}
    (hfg : ∀ x, f (g x) = some x) (xs : List α) :
    ofModelValList f (xs.foldr (fun hd acc => .listCons (g hd) acc) .listNil) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ofModelValList, hfg x, ih]

@[simp]
theorem ofModelVal_toModelVal (m : ModelTy) (x : m.LeanTy) :
    ofModelVal m (toModelVal m x) = some x := by
  induction m with
  | nat | int | bool => rfl
  | unit => cases x; rfl
  | prod a b iha ihb =>
    rcases x with ⟨xa, xb⟩
    simp [toModelVal, ofModelVal, iha xa, ihb xb]
  | sum a b iha ihb =>
    cases x with
    | inl xa => simp [toModelVal, ofModelVal, iha xa]
    | inr xb => simp [toModelVal, ofModelVal, ihb xb]
  | list a iha =>
    exact ofModelValList_foldr iha x

theorem toModelVal_inj {m : ModelTy} {x y : m.LeanTy} :
    toModelVal m x = toModelVal m y ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (ofModelVal m) h
    simpa using h'
  · rintro rfl; rfl

private theorem foldr_listCons_hasTy {α : Type} {m : ModelTy} {g : α → ModelVal}
    (hg : ∀ x, ModelValHasTy (g x) m) (xs : List α) :
    ModelValHasTy (xs.foldr (fun hd acc => .listCons (g hd) acc) .listNil) (.list m) := by
  induction xs with
  | nil => exact .listNil
  | cons x xs ih => exact .listCons (hg x) ih

theorem toModelVal_hasTy (m : ModelTy) (x : m.LeanTy) :
    ModelValHasTy (toModelVal m x) m := by
  induction m with
  | nat => exact .nat x
  | int => exact .int x
  | bool => exact .bool x
  | unit => exact .unit
  | prod a b iha ihb => exact .prod (iha x.1) (ihb x.2)
  | sum a b iha ihb =>
    cases x with
    | inl xa => exact .inl (iha xa)
    | inr xb => exact .inr (ihb xb)
  | list a iha => exact foldr_listCons_hasTy iha x

private theorem ofModelValList_eq_some_iff {α : Type} {f : ModelVal → Option α} {g : α → ModelVal}
    (hfg : ∀ {v : ModelVal} {x : α}, f v = some x ↔ g x = v)
    {v : ModelVal} {xs : List α} :
    ofModelValList f v = some xs ↔
      xs.foldr (fun hd acc => .listCons (g hd) acc) .listNil = v := by
  induction v generalizing xs with
  | listNil =>
    cases xs <;> simp [ofModelValList]
  | listCons hd tl _ ih_tl =>
    cases xs with
    | nil =>
      simp only [ofModelValList, List.foldr_nil]
      cases h1 : f hd <;> cases h2 : ofModelValList f tl <;> simp
    | cons y ys =>
      simp only [ofModelValList, List.foldr_cons]
      constructor
      · intro h
        cases h1 : f hd <;> cases h2 : ofModelValList f tl <;> simp [h1, h2] at h
        rcases h with ⟨rfl, rfl⟩
        rw [hfg.mp h1, ih_tl.mp h2]
      · intro h
        injection h with hhd htl
        rw [hfg.mpr hhd, ih_tl.mpr htl]
  | nat _ | int _ | bool _ | unit | prod _ _ | inl _ | inr _ =>
    cases xs <;> simp [ofModelValList]

theorem ofModelVal_eq_some_iff {m : ModelTy} {v : ModelVal} {x : m.LeanTy} :
    ofModelVal m v = some x ↔ toModelVal m x = v := by
  constructor
  · intro h
    induction m generalizing v with
    | nat =>
      cases v with
      | nat n => simp [ofModelVal] at h; subst h; rfl
      | _ => simp [ofModelVal] at h
    | int =>
      cases v with
      | int i => simp [ofModelVal] at h; subst h; rfl
      | _ => simp [ofModelVal] at h
    | bool =>
      cases v with
      | bool b => simp [ofModelVal] at h; subst h; rfl
      | _ => simp [ofModelVal] at h
    | unit =>
      cases v with
      | unit => cases x; rfl
      | _ => simp [ofModelVal] at h
    | prod a b iha ihb =>
      cases v with
      | prod va vb =>
        simp only [ofModelVal] at h
        cases ha : ofModelVal a va <;> cases hb : ofModelVal b vb <;> simp [ha, hb] at h
        rcases h with rfl
        simp [toModelVal, iha ha, ihb hb]
      | _ => simp [ofModelVal] at h
    | sum a b iha ihb =>
      cases v with
      | inl va =>
        simp only [ofModelVal, Option.map_eq_some_iff] at h
        rcases h with ⟨xa, ha, rfl⟩
        simp [toModelVal, iha ha]
      | inr vb =>
        simp only [ofModelVal, Option.map_eq_some_iff] at h
        rcases h with ⟨xb, hb, rfl⟩
        simp [toModelVal, ihb hb]
      | _ => simp [ofModelVal] at h
    | list a iha =>
      exact (ofModelValList_eq_some_iff (fun {_ _} =>
        ⟨fun h' => iha h', by rintro rfl; exact ofModelVal_toModelVal a _⟩)).mp h
  · rintro rfl; exact ofModelVal_toModelVal m x

theorem exists_of_modelValHasTy {v : ModelVal} {m : ModelTy} (h : ModelValHasTy v m) :
    ∃ x : m.LeanTy, toModelVal m x = v := by
  induction h with
  | nat n => exact ⟨n, rfl⟩
  | int i => exact ⟨i, rfl⟩
  | bool b => exact ⟨b, rfl⟩
  | unit => exact ⟨(), rfl⟩
  | prod _ _ iha ihb =>
    obtain ⟨xa, rfl⟩ := iha
    obtain ⟨xb, rfl⟩ := ihb
    exact ⟨(xa, xb), rfl⟩
  | inl _ iha =>
    obtain ⟨xa, rfl⟩ := iha
    exact ⟨.inl xa, rfl⟩
  | inr _ ihb =>
    obtain ⟨xb, rfl⟩ := ihb
    exact ⟨.inr xb, rfl⟩
  | listNil => exact ⟨[], rfl⟩
  | listCons _ _ ihd itl =>
    obtain ⟨xhd, rfl⟩ := ihd
    obtain ⟨xtl, rfl⟩ := itl
    exact ⟨xhd :: xtl, rfl⟩

/-- Semantic trait flags (`Freeze`, `Send`, `Sync`, `Copy`) declared by an open nominal ADT. -/
structure AdtFlags where
  isFreeze : Bool
  isSend : Bool
  isSync : Bool
  isCopy : Bool := Bool.false
  deriving DecidableEq, Repr, Inhabited

/-! ## Types (`TyList`, `AdtSpec`, `Ty`) -/

mutual
/-- List of type arguments carried by an `AdtSpec`. -/
inductive TyList where
  | nil
  | cons (hd : Ty) (tl : TyList)
  deriving DecidableEq, Repr, Inhabited

/-- Specification of an open nominal wrapper / ADT (`Ty.adt spec`). -/
inductive AdtSpec where
  | mk (name : AdtName)
       (typeArgs : TyList)
       (szMinusOne : Nat)
       (model : ModelTy)
       (flags : AdtFlags)
       (regionArgs : List RegionVar := [])
       (regionBackModels : List (Option ModelTy) := [])
  deriving DecidableEq, Repr, Inhabited

/-- Types (`τ` in Figure 12 of arXiv:2404.02680, extended with `unsafeCell` and open `adt`). -/
inductive Ty where
  | bool
  | int
  | unit
  | pair (τ₀ τ₁ : Ty)
  | sum (τ₀ τ₁ : Ty)
  | ref (ρ : RegionVar) (τ : Ty)
  | refMut (ρ : RegionVar) (τ : Ty)
  | rawPtr (τ : Ty)
  | unsafeCell (τ : Ty)
  | adt (spec : AdtSpec)
  deriving DecidableEq, Repr, Inhabited
end

/-- Leaf induction principle for `LLBC.Ty` treating `adt spec` as a base case. -/
@[induction_eliminator]
theorem Ty.leaf_ind {motive : Ty → Prop}
    (bool : motive .bool)
    (int : motive .int)
    (unit : motive .unit)
    (pair : ∀ τ₀ τ₁, motive τ₀ → motive τ₁ → motive (.pair τ₀ τ₁))
    (sum : ∀ τ₀ τ₁, motive τ₀ → motive τ₁ → motive (.sum τ₀ τ₁))
    (ref : ∀ ρ τ, motive τ → motive (.ref ρ τ))
    (refMut : ∀ ρ τ, motive τ → motive (.refMut ρ τ))
    (rawPtr : ∀ τ, motive τ → motive (.rawPtr τ))
    (unsafeCell : ∀ τ, motive τ → motive (.unsafeCell τ))
    (adt : ∀ spec, motive (.adt spec)) :
    ∀ τ, motive τ :=
  @Ty.rec
    (motive_1 := fun _ => True)
    (motive_2 := fun _ => True)
    (motive_3 := motive)
    trivial
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial)
    bool int unit pair sum ref refMut rawPtr unsafeCell (fun spec _ => adt spec)

namespace TyList

/-- Convert a `List Ty` into a `TyList`. -/
def ofList : List Ty → TyList
  | [] => .nil
  | τ :: τs => .cons τ (ofList τs)

/-- Convert a `TyList` into a `List Ty`. -/
def toList : TyList → List Ty
  | .nil => []
  | .cons τ τs => τ :: toList τs

@[simp] theorem toList_ofList (τs : List Ty) : (ofList τs).toList = τs := by
  induction τs with
  | nil => rfl
  | cons _ _ ih => simp [ofList, toList, ih]

@[simp] theorem ofList_toList (τs : TyList) : ofList τs.toList = τs := by
  match τs with
  | .nil => rfl
  | .cons _ tl => simp [toList, ofList, ofList_toList tl]

end TyList

namespace AdtSpec

/-- Name of an `AdtSpec`. -/
def name : AdtSpec → AdtName
  | .mk n _ _ _ _ _ _ => n

/-- Type arguments of an `AdtSpec`. -/
def typeArgs : AdtSpec → TyList
  | .mk _ args _ _ _ _ _ => args

/-- Stack-level size minus one of an `AdtSpec`. -/
def szMinusOne : AdtSpec → Nat
  | .mk _ _ szm1 _ _ _ _ => szm1

/-- Stack-level size in `PL` memory cells (`szMinusOne + 1 ≥ 1`). -/
def sizeof : AdtSpec → Nat
  | .mk _ _ szm1 _ _ _ _ => szm1 + 1

theorem sizeof_pos (s : AdtSpec) : 1 ≤ s.sizeof := by
  cases s; simp [sizeof]

/-- Logical host model shape of an `AdtSpec`. -/
def model : AdtSpec → ModelTy
  | .mk _ _ _ m _ _ _ => m

/-- Semantic trait flags of an `AdtSpec`. -/
def flags : AdtSpec → AdtFlags
  | .mk _ _ _ _ f _ _ => f

/-- Region arguments of an `AdtSpec`. -/
def regionArgs : AdtSpec → List RegionVar
  | .mk _ _ _ _ _ rs _ => rs

/-- Per-region back models of an `AdtSpec` (`none` for shared, `some m` for mut). -/
def regionBackModels : AdtSpec → List (Option ModelTy)
  | .mk _ _ _ _ _ _ bms => bms

/-- Well-formedness of an `AdtSpec`: each region argument has a corresponding entry in `regionBackModels`. -/
def WF (s : AdtSpec) : Bool :=
  s.regionArgs.length == s.regionBackModels.length

end AdtSpec

mutual
/-- Whether any type in a `TyList` contains a reference type or ADT region argument. -/
def TyList.hasBorrows : TyList → Bool
  | .nil => Bool.false
  | .cons τ τs => τ.hasBorrows || τs.hasBorrows

/-- Whether an `AdtSpec` has any region argument or borrow-bearing type argument. -/
def AdtSpec.hasBorrows : AdtSpec → Bool
  | .mk _ args _ _ _ rs _ => !rs.isEmpty || args.hasBorrows

/-- Whether `τ` contains any reference type (`&^ρ τ` or `&^ρ mut τ`) or ADT region argument. -/
def Ty.hasBorrows : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasBorrows || τ₁.hasBorrows
  | .ref _ _ | .refMut _ _ => Bool.true
  | .unsafeCell τ => τ.hasBorrows
  | .adt s => s.hasBorrows
end

@[simp] theorem AdtSpec.hasBorrows_eq (s : AdtSpec) :
    s.hasBorrows = (!s.regionArgs.isEmpty || s.typeArgs.hasBorrows) := by
  cases s; rfl

mutual
/-- Whether region `ρ` appears in any type of a `TyList`. -/
def TyList.containsRegion (ρ : RegionVar) : TyList → Bool
  | .nil => Bool.false
  | .cons τ τs => τ.containsRegion ρ || τs.containsRegion ρ

/-- Whether region `ρ` appears in an `AdtSpec`. -/
def AdtSpec.containsRegion (ρ : RegionVar) : AdtSpec → Bool
  | .mk _ args _ _ _ rs _ => rs.contains ρ || args.containsRegion ρ

/-- Whether region `ρ` appears in `τ`. -/
def Ty.containsRegion (ρ : RegionVar) : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.containsRegion ρ || τ₁.containsRegion ρ
  | .ref ρ' τ | .refMut ρ' τ => (ρ == ρ') || τ.containsRegion ρ
  | .unsafeCell τ => τ.containsRegion ρ
  | .adt s => s.containsRegion ρ
end

@[simp] theorem AdtSpec.containsRegion_eq (ρ : RegionVar) (s : AdtSpec) :
    s.containsRegion ρ = (s.regionArgs.contains ρ || s.typeArgs.containsRegion ρ) := by
  cases s; rfl

mutual
/-- Whether any type in a `TyList` contains a shared borrow (`&^ρ τ` or `Adt` shared region). -/
def TyList.hasShrBorrows : TyList → Bool
  | .nil => Bool.false
  | .cons τ τs => τ.hasShrBorrows || τs.hasShrBorrows

/-- Whether an `AdtSpec` contains any shared borrow. -/
def AdtSpec.hasShrBorrows : AdtSpec → Bool
  | .mk _ args _ _ _ _ bms => bms.any Option.isNone || args.hasShrBorrows

/-- Whether `τ` contains any shared borrow (`&^ρ τ` or `Adt` shared region). -/
def Ty.hasShrBorrows : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasShrBorrows || τ₁.hasShrBorrows
  | .ref _ _ => Bool.true
  | .refMut _ τ | .unsafeCell τ => τ.hasShrBorrows
  | .adt s => s.hasShrBorrows
end

@[simp] theorem AdtSpec.hasShrBorrows_eq (s : AdtSpec) :
    s.hasShrBorrows = (s.regionBackModels.any Option.isNone || s.typeArgs.hasShrBorrows) := by
  cases s; rfl

mutual
/-- Whether any type in a `TyList` contains a mutable borrow in `R`. -/
def TyList.hasMutBorrowsIn (R : List RegionVar) : TyList → Bool
  | .nil => Bool.false
  | .cons τ τs => τ.hasMutBorrowsIn R || τs.hasMutBorrowsIn R

/-- Whether an `AdtSpec` contains any mutable borrow in `R`. -/
def AdtSpec.hasMutBorrowsIn (R : List RegionVar) : AdtSpec → Bool
  | .mk _ args _ _ _ rs bms =>
      (rs.zip bms).any (fun (ρ, bm) => R.contains ρ && bm.isSome) || args.hasMutBorrowsIn R

/-- Whether `τ` contains any mutable borrow in `R` (`&^ρ mut _` with `ρ ∈ R`, or `Adt` mut region in `R`). -/
def Ty.hasMutBorrowsIn (R : List RegionVar) : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasMutBorrowsIn R || τ₁.hasMutBorrowsIn R
  | .ref _ τ | .unsafeCell τ => τ.hasMutBorrowsIn R
  | .refMut ρ τ => R.contains ρ || τ.hasMutBorrowsIn R
  | .adt s => s.hasMutBorrowsIn R
end

@[simp] theorem AdtSpec.hasMutBorrowsIn_eq (R : List RegionVar) (s : AdtSpec) :
    s.hasMutBorrowsIn R =
      ((s.regionArgs.zip s.regionBackModels).any (fun (ρ, bm) => R.contains ρ && bm.isSome) ||
       s.typeArgs.hasMutBorrowsIn R) := by
  cases s; rfl

mutual
/-- Whether every type in a `TyList` satisfies `flatMut`. -/
def TyList.flatMut : TyList → Bool
  | .nil => Bool.true
  | .cons τ τs => τ.flatMut && τs.flatMut

/-- Strict Stage-1a `flatMut` predicate on an `AdtSpec`. -/
def AdtSpec.flatMut : AdtSpec → Bool
  | .mk _ args _ _ f rs _ =>
      !args.hasBorrows || (rs.isEmpty && f.isFreeze && args.flatMut)

/-- Strict Stage-1a `flatMut` predicate on `LLBC.Ty`. -/
def Ty.flatMut : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.flatMut && τ₁.flatMut
  | .ref _ τ => τ.flatMut
  | .refMut _ τ | .unsafeCell τ => !τ.hasBorrows
  | .adt s => s.flatMut
end

@[simp] theorem AdtSpec.flatMut_eq (s : AdtSpec) :
    s.flatMut =
      (!s.typeArgs.hasBorrows || (s.regionArgs.isEmpty && s.flags.isFreeze && s.typeArgs.flatMut)) := by
  cases s; rfl

mutual
/-- All region variables appearing in a `TyList`. -/
def TyList.allRegions : TyList → List RegionVar
  | .nil => []
  | .cons τ τs => τ.allRegions ++ τs.allRegions

/-- All region variables appearing in an `AdtSpec`. -/
def AdtSpec.allRegions : AdtSpec → List RegionVar
  | .mk _ args _ _ _ rs _ => rs ++ args.allRegions

/-- All region variables appearing in `τ`. -/
def Ty.allRegions : Ty → List RegionVar
  | .bool | .int | .unit | .rawPtr _ => []
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.allRegions ++ τ₁.allRegions
  | .ref ρ τ | .refMut ρ τ => ρ :: τ.allRegions
  | .unsafeCell τ => τ.allRegions
  | .adt s => s.allRegions
end

@[simp] theorem AdtSpec.allRegions_eq (s : AdtSpec) :
    s.allRegions = s.regionArgs ++ s.typeArgs.allRegions := by
  cases s; rfl

mutual
/-- Erase region variables from a `TyList`, normalizing all region identifiers to `0`. -/
def TyList.eraseRegions : TyList → TyList
  | .nil => .nil
  | .cons τ τs => .cons τ.eraseRegions τs.eraseRegions

/-- Erase region variables from an `AdtSpec`, normalizing all region identifiers to `0`. -/
def AdtSpec.eraseRegions : AdtSpec → AdtSpec
  | .mk n args szm1 m f rs bms =>
    .mk n args.eraseRegions szm1 m f (rs.map (fun _ => 0)) bms

/-- Erase region variables from an `LLBC.Ty`, normalizing all region identifiers to `0`. -/
def Ty.eraseRegions : Ty → Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair τ₀.eraseRegions τ₁.eraseRegions
  | .sum τ₀ τ₁ => .sum τ₀.eraseRegions τ₁.eraseRegions
  | .ref _ τ => .ref 0 τ.eraseRegions
  | .refMut _ τ => .refMut 0 τ.eraseRegions
  | .rawPtr τ => .rawPtr τ.eraseRegions
  | .unsafeCell τ => .unsafeCell τ.eraseRegions
  | .adt s => .adt s.eraseRegions
end

mutual
/-- Strip reference wrappers from a `TyList` and zero ADT region identifiers. -/
def TyList.stripRefs : TyList → TyList
  | .nil => .nil
  | .cons τ τs => .cons τ.stripRefs τs.stripRefs

/-- Normalize an `AdtSpec` under `stripRefs` (zeroing region arguments and stripping type arguments). -/
def AdtSpec.stripRefs : AdtSpec → AdtSpec
  | .mk n args szm1 m f rs bms =>
    .mk n args.stripRefs szm1 m f (rs.map (fun _ => 0)) bms

/-- Strip all reference wrappers (`&^ρ τ` and `&^ρ mut τ`) recursively from an `LLBC.Ty`. -/
def Ty.stripRefs : Ty → Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair τ₀.stripRefs τ₁.stripRefs
  | .sum τ₀ τ₁ => .sum τ₀.stripRefs τ₁.stripRefs
  | .ref _ τ | .refMut _ τ => τ.stripRefs
  | .rawPtr τ => .rawPtr τ.stripRefs
  | .unsafeCell τ => .unsafeCell τ.stripRefs
  | .adt s => .adt s.stripRefs
end

mutual
@[simp] theorem TyList.eraseRegions_idem : ∀ τs : TyList, τs.eraseRegions.eraseRegions = τs.eraseRegions
  | .nil => rfl
  | .cons τ τs => by simp [TyList.eraseRegions, Ty.eraseRegions_idem τ, TyList.eraseRegions_idem τs]

@[simp] theorem AdtSpec.eraseRegions_idem : ∀ s : AdtSpec, s.eraseRegions.eraseRegions = s.eraseRegions
  | .mk n args szm1 m f rs bms => by
    simp [AdtSpec.eraseRegions, TyList.eraseRegions_idem args, List.map_map, Function.comp_def]

@[simp] theorem Ty.eraseRegions_idem : ∀ τ : Ty, τ.eraseRegions.eraseRegions = τ.eraseRegions
  | .bool | .int | .unit => rfl
  | .pair τ₀ τ₁ => by simp [Ty.eraseRegions, Ty.eraseRegions_idem τ₀, Ty.eraseRegions_idem τ₁]
  | .sum τ₀ τ₁ => by simp [Ty.eraseRegions, Ty.eraseRegions_idem τ₀, Ty.eraseRegions_idem τ₁]
  | .ref _ τ => by simp [Ty.eraseRegions, Ty.eraseRegions_idem τ]
  | .refMut _ τ => by simp [Ty.eraseRegions, Ty.eraseRegions_idem τ]
  | .rawPtr τ => by simp [Ty.eraseRegions, Ty.eraseRegions_idem τ]
  | .unsafeCell τ => by simp [Ty.eraseRegions, Ty.eraseRegions_idem τ]
  | .adt s => by simp [Ty.eraseRegions, AdtSpec.eraseRegions_idem s]
end

mutual
@[simp] theorem TyList.stripRefs_eraseRegions : ∀ τs : TyList, τs.eraseRegions.stripRefs = τs.stripRefs
  | .nil => rfl
  | .cons τ τs => by simp [TyList.eraseRegions, TyList.stripRefs, Ty.stripRefs_eraseRegions τ, TyList.stripRefs_eraseRegions τs]

@[simp] theorem AdtSpec.stripRefs_eraseRegions : ∀ s : AdtSpec, s.eraseRegions.stripRefs = s.stripRefs
  | .mk n args szm1 m f rs bms => by
    simp [AdtSpec.eraseRegions, AdtSpec.stripRefs, TyList.stripRefs_eraseRegions args, List.map_map, Function.comp_def]

@[simp] theorem Ty.stripRefs_eraseRegions : ∀ τ : Ty, τ.eraseRegions.stripRefs = τ.stripRefs
  | .bool | .int | .unit => rfl
  | .pair τ₀ τ₁ => by simp [Ty.eraseRegions, Ty.stripRefs, Ty.stripRefs_eraseRegions τ₀, Ty.stripRefs_eraseRegions τ₁]
  | .sum τ₀ τ₁ => by simp [Ty.eraseRegions, Ty.stripRefs, Ty.stripRefs_eraseRegions τ₀, Ty.stripRefs_eraseRegions τ₁]
  | .ref _ τ => by simp [Ty.eraseRegions, Ty.stripRefs, Ty.stripRefs_eraseRegions τ]
  | .refMut _ τ => by simp [Ty.eraseRegions, Ty.stripRefs, Ty.stripRefs_eraseRegions τ]
  | .rawPtr τ => by simp [Ty.eraseRegions, Ty.stripRefs, Ty.stripRefs_eraseRegions τ]
  | .unsafeCell τ => by simp [Ty.eraseRegions, Ty.stripRefs, Ty.stripRefs_eraseRegions τ]
  | .adt s => by simp [Ty.eraseRegions, Ty.stripRefs, AdtSpec.stripRefs_eraseRegions s]
end

@[simp] theorem AdtSpec.eraseRegions_name (s : AdtSpec) : s.eraseRegions.name = s.name := by
  cases s; rfl

@[simp] theorem AdtSpec.eraseRegions_sizeof (s : AdtSpec) : s.eraseRegions.sizeof = s.sizeof := by
  cases s; rfl

@[simp] theorem AdtSpec.eraseRegions_model (s : AdtSpec) : s.eraseRegions.model = s.model := by
  cases s; rfl

@[simp] theorem AdtSpec.eraseRegions_flags (s : AdtSpec) : s.eraseRegions.flags = s.flags := by
  cases s; rfl

@[simp] theorem AdtSpec.eraseRegions_regionBackModels (s : AdtSpec) :
    s.eraseRegions.regionBackModels = s.regionBackModels := by
  cases s; rfl

@[simp] theorem AdtSpec.stripRefs_name (s : AdtSpec) : s.stripRefs.name = s.name := by
  cases s; rfl

@[simp] theorem AdtSpec.stripRefs_model (s : AdtSpec) : s.stripRefs.model = s.model := by
  cases s; rfl

mutual
/-- Structural equality of `LLBC.TyList` up to region identifiers. -/
inductive TyList.EqUpToRegions : TyList → TyList → Prop where
  | nil : TyList.EqUpToRegions .nil .nil
  | cons {τ τ' : Ty} {τs τs' : TyList}
      (hhd : Ty.EqUpToRegions τ τ') (htl : TyList.EqUpToRegions τs τs') :
      TyList.EqUpToRegions (.cons τ τs) (.cons τ' τs')

/-- Structural equality of `LLBC.AdtSpec` up to region identifiers (same `name`, `szMinusOne`,
    `model`, `flags`, `regionBackModels`, `regionArgs.length`, and pairwise `EqUpToRegions` on `typeArgs`). -/
inductive AdtSpec.EqUpToRegions : AdtSpec → AdtSpec → Prop where
  | mk {n : AdtName} {args args' : TyList} {szm1 : Nat} {m : ModelTy} {f : AdtFlags}
      {rs rs' : List RegionVar} {bms : List (Option ModelTy)}
      (hlen : rs.length = rs'.length) (hargs : TyList.EqUpToRegions args args') :
      AdtSpec.EqUpToRegions (.mk n args szm1 m f rs bms) (.mk n args' szm1 m f rs' bms)

/-- Structural equality of `LLBC.Ty` up to region identifiers. -/
inductive Ty.EqUpToRegions : Ty → Ty → Prop where
  | bool : Ty.EqUpToRegions .bool .bool
  | int : Ty.EqUpToRegions .int .int
  | unit : Ty.EqUpToRegions .unit .unit
  | pair {τ₀ τ₁ τ₀' τ₁' : Ty} (h₀ : Ty.EqUpToRegions τ₀ τ₀') (h₁ : Ty.EqUpToRegions τ₁ τ₁') :
      Ty.EqUpToRegions (.pair τ₀ τ₁) (.pair τ₀' τ₁')
  | sum {τ₀ τ₁ τ₀' τ₁' : Ty} (h₀ : Ty.EqUpToRegions τ₀ τ₀') (h₁ : Ty.EqUpToRegions τ₁ τ₁') :
      Ty.EqUpToRegions (.sum τ₀ τ₁) (.sum τ₀' τ₁')
  | ref (ρ ρ' : RegionVar) {τ τ' : Ty} (h : Ty.EqUpToRegions τ τ') :
      Ty.EqUpToRegions (.ref ρ τ) (.ref ρ' τ')
  | refMut (ρ ρ' : RegionVar) {τ τ' : Ty} (h : Ty.EqUpToRegions τ τ') :
      Ty.EqUpToRegions (.refMut ρ τ) (.refMut ρ' τ')
  | rawPtr {τ τ' : Ty} (h : Ty.EqUpToRegions τ τ') :
      Ty.EqUpToRegions (.rawPtr τ) (.rawPtr τ')
  | unsafeCell {τ τ' : Ty} (h : Ty.EqUpToRegions τ τ') :
      Ty.EqUpToRegions (.unsafeCell τ) (.unsafeCell τ')
  | adt {s s' : AdtSpec} (h : AdtSpec.EqUpToRegions s s') :
      Ty.EqUpToRegions (.adt s) (.adt s')
end

mutual
theorem TyList.EqUpToRegions.refl : ∀ τs : TyList, TyList.EqUpToRegions τs τs
  | .nil => .nil
  | .cons τ τs => .cons (Ty.EqUpToRegions.refl τ) (TyList.EqUpToRegions.refl τs)

theorem AdtSpec.EqUpToRegions.refl : ∀ s : AdtSpec, AdtSpec.EqUpToRegions s s
  | .mk _ args _ _ _ _ _ => .mk rfl (TyList.EqUpToRegions.refl args)

theorem Ty.EqUpToRegions.refl : ∀ τ : Ty, Ty.EqUpToRegions τ τ
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (Ty.EqUpToRegions.refl τ₀) (Ty.EqUpToRegions.refl τ₁)
  | .sum τ₀ τ₁ => .sum (Ty.EqUpToRegions.refl τ₀) (Ty.EqUpToRegions.refl τ₁)
  | .ref ρ τ => .ref ρ ρ (Ty.EqUpToRegions.refl τ)
  | .refMut ρ τ => .refMut ρ ρ (Ty.EqUpToRegions.refl τ)
  | .rawPtr τ => .rawPtr (Ty.EqUpToRegions.refl τ)
  | .unsafeCell τ => .unsafeCell (Ty.EqUpToRegions.refl τ)
  | .adt s => .adt (AdtSpec.EqUpToRegions.refl s)
end

mutual
theorem TyList.EqUpToRegions.symm : ∀ {τs₁ τs₂ : TyList},
    TyList.EqUpToRegions τs₁ τs₂ → TyList.EqUpToRegions τs₂ τs₁
  | _, _, .nil => .nil
  | _, _, .cons hhd htl => .cons (Ty.EqUpToRegions.symm hhd) (TyList.EqUpToRegions.symm htl)

theorem AdtSpec.EqUpToRegions.symm : ∀ {s₁ s₂ : AdtSpec},
    AdtSpec.EqUpToRegions s₁ s₂ → AdtSpec.EqUpToRegions s₂ s₁
  | _, _, .mk hlen hargs => .mk hlen.symm (TyList.EqUpToRegions.symm hargs)

theorem Ty.EqUpToRegions.symm : ∀ {τ₁ τ₂ : Ty},
    Ty.EqUpToRegions τ₁ τ₂ → Ty.EqUpToRegions τ₂ τ₁
  | _, _, .bool => .bool
  | _, _, .int => .int
  | _, _, .unit => .unit
  | _, _, .pair h₀ h₁ => .pair (Ty.EqUpToRegions.symm h₀) (Ty.EqUpToRegions.symm h₁)
  | _, _, .sum h₀ h₁ => .sum (Ty.EqUpToRegions.symm h₀) (Ty.EqUpToRegions.symm h₁)
  | _, _, .ref ρ ρ' h => .ref ρ' ρ (Ty.EqUpToRegions.symm h)
  | _, _, .refMut ρ ρ' h => .refMut ρ' ρ (Ty.EqUpToRegions.symm h)
  | _, _, .rawPtr h => .rawPtr (Ty.EqUpToRegions.symm h)
  | _, _, .unsafeCell h => .unsafeCell (Ty.EqUpToRegions.symm h)
  | _, _, .adt h => .adt (AdtSpec.EqUpToRegions.symm h)
end

mutual
theorem TyList.EqUpToRegions.trans : ∀ {τs₁ τs₂ τs₃ : TyList},
    TyList.EqUpToRegions τs₁ τs₂ → TyList.EqUpToRegions τs₂ τs₃ → TyList.EqUpToRegions τs₁ τs₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hhd₁ htl₁, .cons hhd₂ htl₂ =>
    .cons (Ty.EqUpToRegions.trans hhd₁ hhd₂) (TyList.EqUpToRegions.trans htl₁ htl₂)

theorem AdtSpec.EqUpToRegions.trans : ∀ {s₁ s₂ s₃ : AdtSpec},
    AdtSpec.EqUpToRegions s₁ s₂ → AdtSpec.EqUpToRegions s₂ s₃ → AdtSpec.EqUpToRegions s₁ s₃
  | _, _, _, .mk hlen₁ hargs₁, .mk hlen₂ hargs₂ =>
    .mk (hlen₁.trans hlen₂) (TyList.EqUpToRegions.trans hargs₁ hargs₂)

theorem Ty.EqUpToRegions.trans : ∀ {τ₁ τ₂ τ₃ : Ty},
    Ty.EqUpToRegions τ₁ τ₂ → Ty.EqUpToRegions τ₂ τ₃ → Ty.EqUpToRegions τ₁ τ₃
  | _, _, _, .bool, .bool => .bool
  | _, _, _, .int, .int => .int
  | _, _, _, .unit, .unit => .unit
  | _, _, _, .pair h₀₁ h₁₁, .pair h₀₂ h₁₂ =>
    .pair (Ty.EqUpToRegions.trans h₀₁ h₀₂) (Ty.EqUpToRegions.trans h₁₁ h₁₂)
  | _, _, _, .sum h₀₁ h₁₁, .sum h₀₂ h₁₂ =>
    .sum (Ty.EqUpToRegions.trans h₀₁ h₀₂) (Ty.EqUpToRegions.trans h₁₁ h₁₂)
  | _, _, _, .ref ρ₁ _ h₁, .ref _ ρ₃ h₂ => .ref ρ₁ ρ₃ (Ty.EqUpToRegions.trans h₁ h₂)
  | _, _, _, .refMut ρ₁ _ h₁, .refMut _ ρ₃ h₂ => .refMut ρ₁ ρ₃ (Ty.EqUpToRegions.trans h₁ h₂)
  | _, _, _, .rawPtr h₁, .rawPtr h₂ => .rawPtr (Ty.EqUpToRegions.trans h₁ h₂)
  | _, _, _, .unsafeCell h₁, .unsafeCell h₂ => .unsafeCell (Ty.EqUpToRegions.trans h₁ h₂)
  | _, _, _, .adt h₁, .adt h₂ => .adt (AdtSpec.EqUpToRegions.trans h₁ h₂)
end

mutual
def decTyListEqUpToRegions : (τs₁ τs₂ : TyList) → Decidable (TyList.EqUpToRegions τs₁ τs₂)
  | .nil, .nil => isTrue .nil
  | .cons τ₁ τs₁, .cons τ₂ τs₂ =>
    match decTyEqUpToRegions τ₁ τ₂, decTyListEqUpToRegions τs₁ τs₂ with
    | isTrue hhd, isTrue htl => isTrue (.cons hhd htl)
    | isFalse hhd, _ => isFalse (by intro h; cases h; exact hhd ‹_›)
    | _, isFalse htl => isFalse (by intro h; cases h; exact htl ‹_›)
  | .nil, .cons _ _ | .cons _ _, .nil => isFalse (by intro h; cases h)

def decAdtSpecEqUpToRegions : (s₁ s₂ : AdtSpec) → Decidable (AdtSpec.EqUpToRegions s₁ s₂)
  | .mk n₁ args₁ sz₁ m₁ f₁ rs₁ bms₁, .mk n₂ args₂ sz₂ m₂ f₂ rs₂ bms₂ =>
    if hn : n₁ = n₂ then
      if hsz : sz₁ = sz₂ then
        if hm : m₁ = m₂ then
          if hf : f₁ = f₂ then
            if hbms : bms₁ = bms₂ then
              if hlen : rs₁.length = rs₂.length then
                match decTyListEqUpToRegions args₁ args₂ with
                | isTrue hargs =>
                  isTrue (hn ▸ hsz ▸ hm ▸ hf ▸ hbms ▸ AdtSpec.EqUpToRegions.mk hlen hargs)
                | isFalse hargs =>
                  isFalse (by intro h; cases h; exact hargs ‹_›)
              else isFalse (by intro h; cases h; exact hlen ‹_›)
            else isFalse (by intro h; cases h; exact hbms rfl)
          else isFalse (by intro h; cases h; exact hf rfl)
        else isFalse (by intro h; cases h; exact hm rfl)
      else isFalse (by intro h; cases h; exact hsz rfl)
    else isFalse (by intro h; cases h; exact hn rfl)

def decTyEqUpToRegions : (τ₁ τ₂ : Ty) → Decidable (Ty.EqUpToRegions τ₁ τ₂)
  | .bool, .bool => isTrue .bool
  | .int, .int => isTrue .int
  | .unit, .unit => isTrue .unit
  | .pair τ₀ τ₁, .pair τ₀' τ₁' =>
    match decTyEqUpToRegions τ₀ τ₀', decTyEqUpToRegions τ₁ τ₁' with
    | isTrue h₀, isTrue h₁ => isTrue (.pair h₀ h₁)
    | isFalse h₀, _ => isFalse (by intro h; cases h; exact h₀ ‹_›)
    | _, isFalse h₁ => isFalse (by intro h; cases h; exact h₁ ‹_›)
  | .sum τ₀ τ₁, .sum τ₀' τ₁' =>
    match decTyEqUpToRegions τ₀ τ₀', decTyEqUpToRegions τ₁ τ₁' with
    | isTrue h₀, isTrue h₁ => isTrue (.sum h₀ h₁)
    | isFalse h₀, _ => isFalse (by intro h; cases h; exact h₀ ‹_›)
    | _, isFalse h₁ => isFalse (by intro h; cases h; exact h₁ ‹_›)
  | .ref ρ τ, .ref ρ' τ' =>
    match decTyEqUpToRegions τ τ' with
    | isTrue h => isTrue (.ref ρ ρ' h)
    | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
  | .refMut ρ τ, .refMut ρ' τ' =>
    match decTyEqUpToRegions τ τ' with
    | isTrue h => isTrue (.refMut ρ ρ' h)
    | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
  | .rawPtr τ, .rawPtr τ' =>
    match decTyEqUpToRegions τ τ' with
    | isTrue h => isTrue (.rawPtr h)
    | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
  | .unsafeCell τ, .unsafeCell τ' =>
    match decTyEqUpToRegions τ τ' with
    | isTrue h => isTrue (.unsafeCell h)
    | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
  | .adt s₁, .adt s₂ =>
    match decAdtSpecEqUpToRegions s₁ s₂ with
    | isTrue h => isTrue (.adt h)
    | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
  | .bool, .int | .bool, .unit | .bool, .pair _ _ | .bool, .sum _ _ | .bool, .ref _ _ | .bool, .refMut _ _ | .bool, .rawPtr _ | .bool, .unsafeCell _ | .bool, .adt _
  | .int, .bool | .int, .unit | .int, .pair _ _ | .int, .sum _ _ | .int, .ref _ _ | .int, .refMut _ _ | .int, .rawPtr _ | .int, .unsafeCell _ | .int, .adt _
  | .unit, .bool | .unit, .int | .unit, .pair _ _ | .unit, .sum _ _ | .unit, .ref _ _ | .unit, .refMut _ _ | .unit, .rawPtr _ | .unit, .unsafeCell _ | .unit, .adt _
  | .pair _ _, .bool | .pair _ _, .int | .pair _ _, .unit | .pair _ _, .sum _ _ | .pair _ _, .ref _ _ | .pair _ _, .refMut _ _ | .pair _ _, .rawPtr _ | .pair _ _, .unsafeCell _ | .pair _ _, .adt _
  | .sum _ _, .bool | .sum _ _, .int | .sum _ _, .unit | .sum _ _, .pair _ _ | .sum _ _, .ref _ _ | .sum _ _, .refMut _ _ | .sum _ _, .rawPtr _ | .sum _ _, .unsafeCell _ | .sum _ _, .adt _
  | .ref _ _, .bool | .ref _ _, .int | .ref _ _, .unit | .ref _ _, .pair _ _ | .ref _ _, .sum _ _ | .ref _ _, .refMut _ _ | .ref _ _, .rawPtr _ | .ref _ _, .unsafeCell _ | .ref _ _, .adt _
  | .refMut _ _, .bool | .refMut _ _, .int | .refMut _ _, .unit | .refMut _ _, .pair _ _ | .refMut _ _, .sum _ _ | .refMut _ _, .ref _ _ | .refMut _ _, .rawPtr _ | .refMut _ _, .unsafeCell _ | .refMut _ _, .adt _
  | .rawPtr _, .bool | .rawPtr _, .int | .rawPtr _, .unit | .rawPtr _, .pair _ _ | .rawPtr _, .sum _ _ | .rawPtr _, .ref _ _ | .rawPtr _, .refMut _ _ | .rawPtr _, .unsafeCell _ | .rawPtr _, .adt _
  | .unsafeCell _, .bool | .unsafeCell _, .int | .unsafeCell _, .unit | .unsafeCell _, .pair _ _ | .unsafeCell _, .sum _ _ | .unsafeCell _, .ref _ _ | .unsafeCell _, .refMut _ _ | .unsafeCell _, .rawPtr _ | .unsafeCell _, .adt _
  | .adt _, .bool | .adt _, .int | .adt _, .unit | .adt _, .pair _ _ | .adt _, .sum _ _ | .adt _, .ref _ _ | .adt _, .refMut _ _ | .adt _, .rawPtr _ | .adt _, .unsafeCell _ =>
    isFalse (by intro h; cases h)
end

instance : DecidableRel TyList.EqUpToRegions := decTyListEqUpToRegions
instance : DecidableRel AdtSpec.EqUpToRegions := decAdtSpecEqUpToRegions
instance : DecidableRel Ty.EqUpToRegions := decTyEqUpToRegions

private theorem list_map_zero_eq_iff {xs ys : List RegionVar} :
    xs.map (fun _ => (0 : RegionVar)) = ys.map (fun _ => (0 : RegionVar)) ↔
      xs.length = ys.length := by
  constructor
  · intro h
    have := congrArg List.length h
    simpa using this
  · intro h
    induction xs generalizing ys with
    | nil => cases ys with | nil => rfl | cons _ _ => simp at h
    | cons _ xs ih =>
      cases ys with
      | nil => simp at h
      | cons _ ys =>
        simp only [List.map_cons, List.cons.injEq, true_and]
        exact ih (Nat.succ.inj h)

mutual
theorem tyList_eqUpToRegions_of_eraseRegions_eq :
    ∀ {τs₁ τs₂ : TyList}, τs₁.eraseRegions = τs₂.eraseRegions → TyList.EqUpToRegions τs₁ τs₂
  | .nil, .nil, _ => .nil
  | .nil, .cons _ _, h => by simp [TyList.eraseRegions] at h
  | .cons _ _, .nil, h => by simp [TyList.eraseRegions] at h
  | .cons τ₁ τs₁, .cons τ₂ τs₂, h => by
    simp only [TyList.eraseRegions, TyList.cons.injEq] at h
    exact .cons (ty_eqUpToRegions_of_eraseRegions_eq h.1) (tyList_eqUpToRegions_of_eraseRegions_eq h.2)

theorem adtSpec_eqUpToRegions_of_eraseRegions_eq :
    ∀ {s₁ s₂ : AdtSpec}, s₁.eraseRegions = s₂.eraseRegions → AdtSpec.EqUpToRegions s₁ s₂
  | .mk n₁ args₁ sz₁ m₁ f₁ rs₁ bms₁, .mk n₂ args₂ sz₂ m₂ f₂ rs₂ bms₂, h => by
    simp only [AdtSpec.eraseRegions, AdtSpec.mk.injEq] at h
    rcases h with ⟨rfl, hargs, rfl, rfl, rfl, hrs, rfl⟩
    exact .mk (list_map_zero_eq_iff.mp hrs) (tyList_eqUpToRegions_of_eraseRegions_eq hargs)

theorem ty_eqUpToRegions_of_eraseRegions_eq :
    ∀ {τ₁ τ₂ : Ty}, τ₁.eraseRegions = τ₂.eraseRegions → Ty.EqUpToRegions τ₁ τ₂
  | .bool, .bool, _ => .bool
  | .int, .int, _ => .int
  | .unit, .unit, _ => .unit
  | .pair a₀ a₁, .pair b₀ b₁, h => by
    simp only [Ty.eraseRegions, Ty.pair.injEq] at h
    exact .pair (ty_eqUpToRegions_of_eraseRegions_eq h.1) (ty_eqUpToRegions_of_eraseRegions_eq h.2)
  | .sum a₀ a₁, .sum b₀ b₁, h => by
    simp only [Ty.eraseRegions, Ty.sum.injEq] at h
    exact .sum (ty_eqUpToRegions_of_eraseRegions_eq h.1) (ty_eqUpToRegions_of_eraseRegions_eq h.2)
  | .ref ρ a, .ref ρ' b, h => by
    simp only [Ty.eraseRegions, Ty.ref.injEq, true_and] at h
    exact .ref ρ ρ' (ty_eqUpToRegions_of_eraseRegions_eq h)
  | .refMut ρ a, .refMut ρ' b, h => by
    simp only [Ty.eraseRegions, Ty.refMut.injEq, true_and] at h
    exact .refMut ρ ρ' (ty_eqUpToRegions_of_eraseRegions_eq h)
  | .rawPtr a, .rawPtr b, h => by
    simp only [Ty.eraseRegions, Ty.rawPtr.injEq] at h
    exact .rawPtr (ty_eqUpToRegions_of_eraseRegions_eq h)
  | .unsafeCell a, .unsafeCell b, h => by
    simp only [Ty.eraseRegions, Ty.unsafeCell.injEq] at h
    exact .unsafeCell (ty_eqUpToRegions_of_eraseRegions_eq h)
  | .adt s₁, .adt s₂, h => by
    simp only [Ty.eraseRegions, Ty.adt.injEq] at h
    exact .adt (adtSpec_eqUpToRegions_of_eraseRegions_eq h)
  | .bool, .int, h | .bool, .unit, h | .bool, .pair _ _, h | .bool, .sum _ _, h | .bool, .ref _ _, h | .bool, .refMut _ _, h | .bool, .rawPtr _, h | .bool, .unsafeCell _, h | .bool, .adt _, h
  | .int, .bool, h | .int, .unit, h | .int, .pair _ _, h | .int, .sum _ _, h | .int, .ref _ _, h | .int, .refMut _ _, h | .int, .rawPtr _, h | .int, .unsafeCell _, h | .int, .adt _, h
  | .unit, .bool, h | .unit, .int, h | .unit, .pair _ _, h | .unit, .sum _ _, h | .unit, .ref _ _, h | .unit, .refMut _ _, h | .unit, .rawPtr _, h | .unit, .unsafeCell _, h | .unit, .adt _, h
  | .pair _ _, .bool, h | .pair _ _, .int, h | .pair _ _, .unit, h | .pair _ _, .sum _ _, h | .pair _ _, .ref _ _, h | .pair _ _, .refMut _ _, h | .pair _ _, .rawPtr _, h | .pair _ _, .unsafeCell _, h | .pair _ _, .adt _, h
  | .sum _ _, .bool, h | .sum _ _, .int, h | .sum _ _, .unit, h | .sum _ _, .pair _ _, h | .sum _ _, .ref _ _, h | .sum _ _, .refMut _ _, h | .sum _ _, .rawPtr _, h | .sum _ _, .unsafeCell _, h | .sum _ _, .adt _, h
  | .ref _ _, .bool, h | .ref _ _, .int, h | .ref _ _, .unit, h | .ref _ _, .pair _ _, h | .ref _ _, .sum _ _, h | .ref _ _, .refMut _ _, h | .ref _ _, .rawPtr _, h | .ref _ _, .unsafeCell _, h | .ref _ _, .adt _, h
  | .refMut _ _, .bool, h | .refMut _ _, .int, h | .refMut _ _, .unit, h | .refMut _ _, .pair _ _, h | .refMut _ _, .sum _ _, h | .refMut _ _, .ref _ _, h | .refMut _ _, .rawPtr _, h | .refMut _ _, .unsafeCell _, h | .refMut _ _, .adt _, h
  | .rawPtr _, .bool, h | .rawPtr _, .int, h | .rawPtr _, .unit, h | .rawPtr _, .pair _ _, h | .rawPtr _, .sum _ _, h | .rawPtr _, .ref _ _, h | .rawPtr _, .refMut _ _, h | .rawPtr _, .unsafeCell _, h | .rawPtr _, .adt _, h
  | .unsafeCell _, .bool, h | .unsafeCell _, .int, h | .unsafeCell _, .unit, h | .unsafeCell _, .pair _ _, h | .unsafeCell _, .sum _ _, h | .unsafeCell _, .ref _ _, h | .unsafeCell _, .refMut _ _, h | .unsafeCell _, .rawPtr _, h | .unsafeCell _, .adt _, h
  | .adt _, .bool, h | .adt _, .int, h | .adt _, .unit, h | .adt _, .pair _ _, h | .adt _, .sum _ _, h | .adt _, .ref _ _, h | .adt _, .refMut _ _, h | .adt _, .rawPtr _, h | .adt _, .unsafeCell _, h => by
    simp [Ty.eraseRegions] at h
end

mutual
theorem eraseRegions_eq_of_tyList_eqUpToRegions :
    ∀ {τs₁ τs₂ : TyList}, TyList.EqUpToRegions τs₁ τs₂ → τs₁.eraseRegions = τs₂.eraseRegions
  | _, _, .nil => rfl
  | _, _, .cons hhd htl => by
    simp [TyList.eraseRegions, eraseRegions_eq_of_ty_eqUpToRegions hhd,
      eraseRegions_eq_of_tyList_eqUpToRegions htl]

theorem eraseRegions_eq_of_adtSpec_eqUpToRegions :
    ∀ {s₁ s₂ : AdtSpec}, AdtSpec.EqUpToRegions s₁ s₂ → s₁.eraseRegions = s₂.eraseRegions
  | _, _, .mk hlen hargs => by
    simp [AdtSpec.eraseRegions, eraseRegions_eq_of_tyList_eqUpToRegions hargs,
      list_map_zero_eq_iff.mpr hlen]

theorem eraseRegions_eq_of_ty_eqUpToRegions :
    ∀ {τ₁ τ₂ : Ty}, Ty.EqUpToRegions τ₁ τ₂ → τ₁.eraseRegions = τ₂.eraseRegions
  | _, _, .bool => rfl
  | _, _, .int => rfl
  | _, _, .unit => rfl
  | _, _, .pair h₀ h₁ => by
    simp [Ty.eraseRegions, eraseRegions_eq_of_ty_eqUpToRegions h₀,
      eraseRegions_eq_of_ty_eqUpToRegions h₁]
  | _, _, .sum h₀ h₁ => by
    simp [Ty.eraseRegions, eraseRegions_eq_of_ty_eqUpToRegions h₀,
      eraseRegions_eq_of_ty_eqUpToRegions h₁]
  | _, _, .ref _ _ h => by simp [Ty.eraseRegions, eraseRegions_eq_of_ty_eqUpToRegions h]
  | _, _, .refMut _ _ h => by simp [Ty.eraseRegions, eraseRegions_eq_of_ty_eqUpToRegions h]
  | _, _, .rawPtr h => by simp [Ty.eraseRegions, eraseRegions_eq_of_ty_eqUpToRegions h]
  | _, _, .unsafeCell h => by simp [Ty.eraseRegions, eraseRegions_eq_of_ty_eqUpToRegions h]
  | _, _, .adt h => by simp [Ty.eraseRegions, eraseRegions_eq_of_adtSpec_eqUpToRegions h]
end

theorem adtSpecEqUpToRegions_iff_eraseRegions_eq {s₁ s₂ : AdtSpec} :
    AdtSpec.EqUpToRegions s₁ s₂ ↔ s₁.eraseRegions = s₂.eraseRegions :=
  ⟨eraseRegions_eq_of_adtSpec_eqUpToRegions, adtSpec_eqUpToRegions_of_eraseRegions_eq⟩

theorem AdtSpec.EqUpToRegions.name_eq {s₁ s₂ : AdtSpec} (h : AdtSpec.EqUpToRegions s₁ s₂) :
    s₁.name = s₂.name := by cases h; rfl

theorem AdtSpec.EqUpToRegions.model_eq {s₁ s₂ : AdtSpec} (h : AdtSpec.EqUpToRegions s₁ s₂) :
    s₁.model = s₂.model := by cases h; rfl

theorem AdtSpec.EqUpToRegions.sizeof_eq {s₁ s₂ : AdtSpec} (h : AdtSpec.EqUpToRegions s₁ s₂) :
    s₁.sizeof = s₂.sizeof := by cases h; rfl

theorem AdtSpec.EqUpToRegions.flags_eq {s₁ s₂ : AdtSpec} (h : AdtSpec.EqUpToRegions s₁ s₂) :
    s₁.flags = s₂.flags := by cases h; rfl

theorem AdtSpec.EqUpToRegions.regionBackModels_eq {s₁ s₂ : AdtSpec} (h : AdtSpec.EqUpToRegions s₁ s₂) :
    s₁.regionBackModels = s₂.regionBackModels := by cases h; rfl

theorem AdtSpec.EqUpToRegions.regionArgs_length_eq {s₁ s₂ : AdtSpec} (h : AdtSpec.EqUpToRegions s₁ s₂) :
    s₁.regionArgs.length = s₂.regionArgs.length := by
  cases h with | mk hlen _ => exact hlen

namespace Ty

/-- Construct an open `Ty.adt` from a `List Ty` of type arguments and a positive cell size `sz`. -/
def mkAdt (name : AdtName) (args : List Ty) (sz : Nat) (model : ModelTy) (flags : AdtFlags) : Ty :=
  .adt (.mk name (TyList.ofList args) (sz - 1) model flags [] [])

/-- Construct an open `Ty.adt` with region parameters and per-region back models. -/
def mkAdtWithRegions (name : AdtName) (regionArgs : List RegionVar) (args : List Ty)
    (sz : Nat) (model : ModelTy) (regionBackModels : List (Option ModelTy))
    (flags : AdtFlags) : Ty :=
  .adt (.mk name (TyList.ofList args) (sz - 1) model flags regionArgs regionBackModels)

@[simp]
theorem hasBorrows_adt (s : AdtSpec) :
    Ty.hasBorrows (.adt s) = (!s.regionArgs.isEmpty || s.typeArgs.hasBorrows) := by
  cases s; rfl

@[simp]
theorem containsRegion_adt (ρ : RegionVar) (s : AdtSpec) :
    Ty.containsRegion ρ (.adt s) = (s.regionArgs.contains ρ || s.typeArgs.containsRegion ρ) := by
  cases s; rfl

@[simp]
theorem hasShrBorrows_adt (s : AdtSpec) :
    Ty.hasShrBorrows (.adt s) = (s.regionBackModels.any Option.isNone || s.typeArgs.hasShrBorrows) := by
  cases s; rfl

@[simp]
theorem hasMutBorrowsIn_adt (R : List RegionVar) (s : AdtSpec) :
    Ty.hasMutBorrowsIn R (.adt s) =
      ((s.regionArgs.zip s.regionBackModels).any (fun (ρ, bm) => R.contains ρ && bm.isSome) ||
       s.typeArgs.hasMutBorrowsIn R) := by
  cases s; rfl

@[simp]
theorem flatMut_adt (s : AdtSpec) :
    Ty.flatMut (.adt s) =
      (!s.typeArgs.hasBorrows || (s.regionArgs.isEmpty && s.flags.isFreeze && s.typeArgs.flatMut)) := by
  cases s; rfl

@[simp]
theorem allRegions_adt (s : AdtSpec) :
    Ty.allRegions (.adt s) = s.regionArgs ++ s.typeArgs.allRegions := by
  cases s; rfl

/-- Size of a type in low-level `PL` memory cells (`sizeof` in Figure 26 of arXiv:2404.02680). -/
def sizeof : Ty → Nat
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ | .rawPtr _ => 1
  | .pair τ₀ τ₁ => τ₀.sizeof + τ₁.sizeof
  | .sum τ₀ τ₁ => 1 + max τ₀.sizeof τ₁.sizeof
  | .unsafeCell τ => τ.sizeof
  | .adt s => s.sizeof

theorem sizeof_pos (τ : Ty) : 1 ≤ τ.sizeof := by
  induction τ <;> simp [sizeof, AdtSpec.sizeof_pos] <;> omega

/-- Cell offset of the second component of a pair type (`sizeof(τ₀)` for `τ₀ × τ₁`). -/
def fstSize : Ty → Nat
  | .pair τ₀ _ => τ₀.sizeof
  | _ => 1

/-- Pointee type of a reference, raw pointer, or `UnsafeCell` type. -/
def derefTy : Ty → Ty
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => τ
  | τ => τ

/-- Field type of a pair or sum projection. -/
def projTy : Ty → Field → Ty
  | .pair τ₀ _, .fst => τ₀
  | .pair _ τ₁, .snd => τ₁
  | .sum τ₀ _, .left => τ₀
  | .sum _ τ₁, .right => τ₁
  | τ, _ => τ

/-- Whether `τ` implements `Copy` (excludes mutable references, `UnsafeCell`, and ADTs). -/
def isCopy : Ty → Bool
  | .bool | .int | .unit | .ref _ _ | .rawPtr _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isCopy && τ₁.isCopy
  | .refMut _ _ | .unsafeCell _ | .adt _ => Bool.false

/-- Whether `τ` implements `Freeze` (no unguarded interior mutability). -/
def isFreeze : Ty → Bool
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ | .rawPtr _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isFreeze && τ₁.isFreeze
  | .unsafeCell _ => Bool.false
  | .adt s => s.flags.isFreeze

/-- Whether `τ` implements `Sync` (`&T` is thread-shareable). -/
def isSync : Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .rawPtr _ | .unsafeCell _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isSync && τ₁.isSync
  | .ref _ τ | .refMut _ τ => τ.isSync
  | .adt s => s.flags.isSync

/-- Whether `τ` implements `Send` (`T` is safe to transfer across threads). -/
def isSend : Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isSend && τ₁.isSend
  | .refMut _ τ => τ.isSend
  | .ref _ τ => τ.isSync
  | .unsafeCell τ => τ.isSend
  | .adt s => s.flags.isSend

end Ty

/-- Places (`p ::= x : τ | *p | p.f`). -/
inductive Place where
  | var (x : Var) (τ : Ty := .int)
  | deref (p : Place)
  | proj (p : Place) (f : Field)
  deriving DecidableEq, Repr, Inhabited

namespace Place

/-- Type of a place `p`, derived from the root variable's type and projection path. -/
def ty : Place → Ty
  | .var _ τ => τ
  | .deref p => p.ty.derefTy
  | .proj p f => p.ty.projTy f

@[simp] theorem ty_var (x : Var) (τ : Ty) : (Place.var x τ).ty = τ := rfl
@[simp] theorem ty_deref (p : Place) : (Place.deref p).ty = p.ty.derefTy := rfl
@[simp] theorem ty_proj (p : Place) (f : Field) : (Place.proj p f).ty = p.ty.projTy f := rfl

end Place

/-- Literal constants (`true | false | () | n`). -/
inductive Lit where
  | bool (b : Bool)
  | int (n : Int)
  | unit
  deriving DecidableEq, Repr, Inhabited

/-- Operands (`op ::= move p | copy p | true | false | () | n | Left op | Right op | (op₀, op₁)`).
    `left` and `right` carry the sibling branch type (`τ₁` and `τ₀`, respectively). -/
inductive Operand where
  | move (p : Place)
  | copy (p : Place)
  | lit (l : Lit)
  | left (op : Operand) (τ₁ : Ty := .unit)
  | right (op : Operand) (τ₀ : Ty := .unit)
  | pair (op₀ op₁ : Operand)
  deriving DecidableEq, Repr, Inhabited

@[match_pattern] abbrev Operand.unit : Operand := .lit .unit
@[match_pattern] abbrev Operand.int (n : Int) : Operand := .lit (.int n)

/-- Unary operators (`uop ::= - | ¬`). -/
inductive UnOp where
  | neg
  | not
  deriving DecidableEq, Repr, Inhabited

/-- Binary operators (`bop ::= + | - | × | ≤ | =`). -/
inductive BinOp where
  | add
  | sub
  | mul
  | le
  | eq
  deriving DecidableEq, Repr, Inhabited

/-- Assignable rvalues (`rv ::= op | uop op | op₀ bop op₁ | &mut p | &p | &reserved p | &raw p`):
    - `LLBC` constructs: `mutBorrow`, `sharedBorrow`, `reservedBorrow`
    - `HLPL` construct: `rawPtr` -/
inductive Rval where
  | op (o : Operand)
  | unop (uop : UnOp) (o : Operand)
  | binop (bop : BinOp) (o₀ o₁ : Operand)
  | mutBorrow (p : Place)
  | sharedBorrow (p : Place)
  | reservedBorrow (p : Place)
  | rawPtr (p : Place)
  deriving DecidableEq, Repr, Inhabited

/-- Function identifier (`f ∈ FunName`). -/
abbrev FunName := String

/-- Statements (`s` in Figure 1 & Figure 12). -/
inductive Stmt where
  | skip
  | seq (s₀ s₁ : Stmt)
  | assign (p : Place) (rv : Rval)
  | ite (cond : Operand) (s₀ s₁ : Stmt)
  | matchSum (p : Place) (s₀ s₁ : Stmt)
  | output (p : Place)
  | ret
  | panic
  | abort
  | loop (s : Stmt)
  | brk (i : Nat)
  | cont (i : Nat)
  | callUnwind (dest : Place) (fnName : FunName) (args : List Operand) (onUnwind : Stmt)
  deriving DecidableEq, Repr, Inhabited

/-- Alias for unwinding panic (`UnwindResume`). -/
@[match_pattern] abbrev Stmt.unwind : Stmt := .panic

/-- Function call statement with an explicit unwind-edge statement defaulting to `.panic`. -/
@[match_pattern] abbrev Stmt.call (dest : Place) (fnName : FunName) (args : List Operand)
    (onUnwind : Stmt := .panic) : Stmt :=
  .callUnwind dest fnName args onUnwind

/-- Top-level function declaration
    `fn f<regions>(params) (locals) (retVar : retTy) { body }` (Figure 12 of arXiv:2404.02680). -/
structure FunDecl where
  name : FunName
  regions : List RegionVar := []
  params : List (Var × Ty)
  locals : List (Var × Ty)
  retVar : Var
  retTy : Ty
  body : Stmt
  outlives : List (RegionVar × RegionVar) := []
  deriving DecidableEq, Repr, Inhabited

/-- A program is a list of function declarations (`Prog`). -/
abbrev Prog := List FunDecl

/-- Look up a function declaration by name in a program. -/
def Prog.findFun? (prog : Prog) (f : FunName) : Option FunDecl :=
  prog.find? (fun d => d.name == f)

/-- Unified runtime values (`v` in LLBC / HLPL / HLPL+):
    - LLBC constructs: `loanMut`, `borrowMut`, `loanShr`, `borrowShr`, `borrowRes`,
      `unsafeCell`, `unsafeCellShr`, `adt`, `adtShr`
    - HLPL constructs: `loc` (`loc ℓ v`), `ptr` (`ptr ℓ`) -/
inductive Val where
  | lit (l : Lit)
  | left (v : Val) (τ₁ : Ty := .unit)
  | right (v : Val) (τ₀ : Ty := .unit)
  | pair (v₀ v₁ : Val)
  | bot (τ : Ty := .int)
  | loanMut (ℓ : Loan) (τ : Ty := .int)
  | borrowMut (ℓ : Loan) (v : Val)
  | loanShr (ℓ : Loan) (v : Val)
  | borrowShr (ℓ : Loan)
  | borrowRes (ℓ : Loan)
  | loc (ℓ : Loan) (v : Val)
  | ptr (ℓ : Loan)
  | rawPtr (bi : Nat) (off : Nat)
  | unsafeCell (τ : Ty) (cid : CellId) (vs : PL.PLVal)
  | unsafeCellShr (τ : Ty) (cid : CellId) (γ_sh : Nat)
  | adt (s : AdtSpec) (mv aux : ModelVal) (vs : PL.PLVal)
  | adtShr (s : AdtSpec) (mv aux : ModelVal)
  deriving DecidableEq, Repr, Inhabited

namespace Val

/-- Size of a runtime value in low-level `PL` memory cells (`sizeof` in Figure 31 of arXiv:2404.02680). -/
def sizeof : Val → Nat
  | .lit _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ | .rawPtr _ _ => 1
  | .bot τ | .loanMut _ τ => τ.sizeof
  | .pair v₀ v₁ => v₀.sizeof + v₁.sizeof
  | .left v τ₁ => 1 + max v.sizeof τ₁.sizeof
  | .right v τ₀ => 1 + max τ₀.sizeof v.sizeof
  | .loanShr _ v | .loc _ v => v.sizeof
  | .unsafeCell τ _ _ | .unsafeCellShr τ _ _ => τ.sizeof
  | .adt s _ _ _ | .adtShr s _ _ => s.sizeof

theorem sizeof_pos (v : Val) : 1 ≤ v.sizeof := by
  induction v <;> simp [sizeof, Ty.sizeof_pos, AdtSpec.sizeof_pos] <;> omega

/-- Pure LLBC value: contains no `loc` or `ptr`. -/
def isLLBC : Val → Bool
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .rawPtr _ _
  | .unsafeCell _ _ _ | .unsafeCellShr _ _ _ | .adt _ _ _ _ | .adtShr _ _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.isLLBC
  | .pair v₀ v₁ => v₀.isLLBC && v₁.isLLBC
  | .loc _ _ | .ptr _ => Bool.false

/-- Whether `v` has an outer `loan^{s,m}` (a loan not nested under `borrow^m`),
    used in `E-Assign` and `HLPL+-E-Assign`. -/
def hasOuterLoan : Val → Bool
  | .loanMut _ _ | .loanShr _ _ => Bool.true
  | .left v _ | .right v _ | .loc _ v => v.hasOuterLoan
  | .pair v₀ v₁ => v₀.hasOuterLoan || v₁.hasOuterLoan
  | .lit _ | .bot _ | .borrowMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _
  | .rawPtr _ _ | .unsafeCell _ _ _ | .unsafeCellShr _ _ _
  | .adt _ _ _ _ | .adtShr _ _ _ => Bool.false

/-- Whether identifier `ℓ` appears anywhere in `v` (in any loan, borrow, loc, or ptr construct). -/
def containsLoan (ℓ : Loan) : Val → Bool
  | .lit _ | .bot _ | .rawPtr _ _ | .unsafeCell _ _ _ | .unsafeCellShr _ _ _
  | .adt _ _ _ _ | .adtShr _ _ _ => Bool.false
  | .loanMut ℓ' _ | .borrowShr ℓ' | .borrowRes ℓ' | .ptr ℓ' => ℓ == ℓ'
  | .borrowMut ℓ' v | .loanShr ℓ' v | .loc ℓ' v => (ℓ == ℓ') || v.containsLoan ℓ
  | .left v _ | .right v _ => v.containsLoan ℓ
  | .pair v₀ v₁ => v₀.containsLoan ℓ || v₁.containsLoan ℓ

/-- Whether `v` contains no `.loanShr` wrapper anywhere. -/
def hasNoLoanShr : Val → Bool
  | .loanShr _ _ => Bool.false
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ | .rawPtr _ _
  | .unsafeCell _ _ _ | .unsafeCellShr _ _ _ | .adt _ _ _ _ | .adtShr _ _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loc _ v => v.hasNoLoanShr
  | .pair v₀ v₁ => v₀.hasNoLoanShr && v₁.hasNoLoanShr

/-- Recursively strip all `.loanShr` wrappers from `v : LLBC.Val`. -/
def stripShrLoans : Val → Val
  | .lit l => .lit l
  | .bot τ => .bot τ
  | .pair v₀ v₁ => .pair v₀.stripShrLoans v₁.stripShrLoans
  | .left v τ₁ => .left v.stripShrLoans τ₁
  | .right v τ₀ => .right v.stripShrLoans τ₀
  | .loanMut ℓ τ => .loanMut ℓ τ
  | .loanShr _ v => v.stripShrLoans
  | .borrowMut ℓ v => .borrowMut ℓ v.stripShrLoans
  | .borrowShr ℓ => .borrowShr ℓ
  | .borrowRes ℓ => .borrowRes ℓ
  | .loc ℓ v => .loc ℓ v.stripShrLoans
  | .ptr ℓ => .ptr ℓ
  | .rawPtr bi off => .rawPtr bi off
  | .unsafeCell τ cid vs => .unsafeCell τ cid vs
  | .unsafeCellShr τ cid γ_sh => .unsafeCellShr τ cid γ_sh
  | .adt s mv aux vs => .adt s mv aux vs
  | .adtShr s mv aux => .adtShr s mv aux

@[simp]
theorem sizeof_stripShrLoans (v : Val) :
    v.stripShrLoans.sizeof = v.sizeof := by
  induction v <;> simp_all [stripShrLoans, sizeof]

@[simp]
theorem hasNoLoanShr_stripShrLoans (v : Val) :
    v.stripShrLoans.hasNoLoanShr = Bool.true := by
  induction v <;> simp_all [stripShrLoans, hasNoLoanShr]

theorem stripShrLoans_eq_self {v : Val}
    (h : v.hasNoLoanShr = Bool.true) : v.stripShrLoans = v := by
  induction v <;> simp_all [stripShrLoans, hasNoLoanShr]

/-- Number of mutable loan markers `.loanMut ℓ _` appearing in `v`. -/
def countLoanMut (ℓ : Loan) : Val → Nat
  | .loanMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v | .loc _ v => v.countLoanMut ℓ
  | .pair v₀ v₁ => v₀.countLoanMut ℓ + v₁.countLoanMut ℓ
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .ptr _ | .rawPtr _ _
  | .unsafeCell _ _ _ | .unsafeCellShr _ _ _ | .adt _ _ _ _ | .adtShr _ _ _ => 0

/-- Number of shared loan wrappers `.loanShr ℓ _` appearing in `v`. -/
def countLoanShr (ℓ : Loan) : Val → Nat
  | .loanShr ℓ' v => (if ℓ == ℓ' then 1 else 0) + v.countLoanShr ℓ
  | .left v _ | .right v _ | .borrowMut _ v | .loc _ v => v.countLoanShr ℓ
  | .pair v₀ v₁ => v₀.countLoanShr ℓ + v₁.countLoanShr ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ | .rawPtr _ _
  | .unsafeCell _ _ _ | .unsafeCellShr _ _ _ | .adt _ _ _ _ | .adtShr _ _ _ => 0

end Val

/-- Copy judgment `⊢ copy v = v'`
    (Figure 3 of `pdf/rules.pdf` and `Copy-Loc`, `Copy-Ptr` in Figure 21 of arXiv:2404.02680). -/
inductive CopyVal : Val → Val → Prop where
  /-- `Copy-Scalar`: `v` is a literal value (boolean, integer, unit). -/
  | scalar (l : Lit) :
      CopyVal (.lit l) (.lit l)

  /-- `Copy-SharedBorrow`: `⊢ copy (borrow^s ℓ) = borrow^s ℓ`. -/
  | sharedBorrow (ℓ : Loan) :
      CopyVal (.borrowShr ℓ) (.borrowShr ℓ)

  /-- `Copy-Ptr`: `⊢ copy (ptr ℓ) = ptr ℓ` (HLPL / HLPL+). -/
  | ptr (ℓ : Loan) :
      CopyVal (.ptr ℓ) (.ptr ℓ)

  /-- `Copy-RawPtr`: `⊢ copy (rawPtr bi off) = rawPtr bi off`. -/
  | rawPtr (bi off : Nat) :
      CopyVal (.rawPtr bi off) (.rawPtr bi off)

  /-- `Copy-SharedLoan`: `⊢ copy v = v'` implies `⊢ copy (loan^s ℓ v) = v'`. -/
  | sharedLoan {ℓ : Loan} {v v' : Val}
      (hcopy : CopyVal v v') :
      CopyVal (.loanShr ℓ v) v'

  /-- `Copy-Loc`: `⊢ copy v = v'` implies `⊢ copy (loc ℓ v) = v'` (HLPL / HLPL+). -/
  | loc {ℓ : Loan} {v v' : Val}
      (hcopy : CopyVal v v') :
      CopyVal (.loc ℓ v) v'

  /-- `Copy-Sum` (`Left` case): `⊢ copy v = v'` implies `⊢ copy (Left v) = Left v'`. -/
  | sumLeft {v v' : Val} {τ₁ : Ty}
      (hcopy : CopyVal v v') :
      CopyVal (.left v τ₁) (.left v' τ₁)

  /-- `Copy-Sum` (`Right` case): `⊢ copy v = v'` implies `⊢ copy (Right v) = Right v'`. -/
  | sumRight {v v' : Val} {τ₀ : Ty}
      (hcopy : CopyVal v v') :
      CopyVal (.right v τ₀) (.right v' τ₀)

  /-- `Copy-Pair`: `⊢ copy v₀ = v'₀` and `⊢ copy v₁ = v'₁` implies `⊢ copy (v₀, v₁) = (v'₀, v'₁)`. -/
  | pair {v₀ v'₀ v₁ v'₁ : Val}
      (hcopy₀ : CopyVal v₀ v'₀)
      (hcopy₁ : CopyVal v₁ v'₁) :
      CopyVal (.pair v₀ v₁) (.pair v'₀ v'₁)

theorem CopyVal.sizeof_eq {v v' : Val} (h : CopyVal v v') : v'.sizeof = v.sizeof := by
  induction h <;> simp_all [Val.sizeof]

end LeanDev.LLBC
