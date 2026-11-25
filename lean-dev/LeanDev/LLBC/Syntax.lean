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

/-- Semantic trait flags (`Freeze`, `Send`, `Sync`) declared by an open nominal ADT. -/
structure AdtFlags where
  isFreeze : Bool
  isSend : Bool
  isSync : Bool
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
  | mk (name : AdtName) (typeArgs : TyList) (szMinusOne : Nat) (model : ModelTy) (flags : AdtFlags)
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
    (fun _ _ _ _ _ _ => trivial)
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
  | .mk n _ _ _ _ => n

/-- Type arguments of an `AdtSpec`. -/
def typeArgs : AdtSpec → TyList
  | .mk _ args _ _ _ => args

/-- Stack-level size minus one of an `AdtSpec`. -/
def szMinusOne : AdtSpec → Nat
  | .mk _ _ szm1 _ _ => szm1

/-- Stack-level size in `PL` memory cells (`szMinusOne + 1 ≥ 1`). -/
def sizeof : AdtSpec → Nat
  | .mk _ _ szm1 _ _ => szm1 + 1

theorem sizeof_pos (s : AdtSpec) : 1 ≤ s.sizeof := by
  cases s; simp [sizeof]

/-- Logical host model shape of an `AdtSpec`. -/
def model : AdtSpec → ModelTy
  | .mk _ _ _ m _ => m

/-- Semantic trait flags of an `AdtSpec`. -/
def flags : AdtSpec → AdtFlags
  | .mk _ _ _ _ f => f

end AdtSpec

namespace Ty

/-- Construct an open `Ty.adt` from a `List Ty` of type arguments and a positive cell size `sz`. -/
def mkAdt (name : AdtName) (args : List Ty) (sz : Nat) (model : ModelTy) (flags : AdtFlags) : Ty :=
  .adt (.mk name (TyList.ofList args) (sz - 1) model flags)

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

/-- Whether `τ` contains any reference type (`&^ρ τ` or `&^ρ mut τ`). -/
def hasBorrows : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ | .adt _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasBorrows || τ₁.hasBorrows
  | .ref _ _ | .refMut _ _ => Bool.true
  | .unsafeCell τ => τ.hasBorrows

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
  | loop (s : Stmt)
  | brk (i : Nat)
  | cont (i : Nat)
  | call (dest : Place) (fnName : FunName) (args : List Operand)
  deriving DecidableEq, Repr, Inhabited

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
