/-
  Environment State and Finite-Map Utilities for LLBC, HLPL, and HLPL+
  (Figure 1 of `pdf/rules.pdf` and Figures 13, 21 of arXiv:2404.02680).
-/
import Std.Data.ExtTreeMap
import Iris.Std.HeapInstances
import LeanDev.LLBC.Syntax

namespace LeanDev.LLBC

/-- Finite map container from `Ident` to values `V` (instance of `Iris.Std.LawfulFiniteMap`). -/
abbrev StateF := fun V => Std.ExtTreeMap Ident V

/-- Environment state (`Ω : id ⇀_fin v`), represented as an extensional finite map. -/
abbrev State := StateF Val

/-- Lookup identifier `id` in state `Ω`. -/
def State.get? (Ω : State) (id : Ident) : Option Val :=
  Iris.Std.PartialMap.get? (M := StateF) Ω id

instance : CoeFun State (fun _ => Ident → Option Val) where
  coe := State.get?

namespace State

/-- Pointwise extensionality of finite states. -/
@[ext]
theorem ext {Ω₁ Ω₂ : State} (h : ∀ id, Ω₁ id = Ω₂ id) : Ω₁ = Ω₂ :=
  Iris.Std.LawfulPartialMap.equiv_iff_eq (M := StateF).mp h

/-- Empty state. -/
def empty : State := Iris.Std.PartialMap.empty (M := StateF)

/-- Pure LLBC state: all bound values are pure LLBC values (no `loc` or `ptr`). -/
def isLLBC (Ω : State) : Prop :=
  ∀ id v, Ω id = some v → v.isLLBC = Bool.true

/-- Pure HLPL state: all bound values are pure HLPL values (no loans or borrows). -/
def isHLPL (Ω : State) : Prop :=
  ∀ id v, Ω id = some v → v.isHLPL = Bool.true

/-- Update binding `Ω[id ↦ w]`. -/
def set (Ω : State) (id : Ident) (w : Val) : State :=
  Iris.Std.PartialMap.insert (M := StateF) Ω id w

/-- Remove binding `Ω \ {id}` (used in `Le-RemoveAnon`). -/
def erase (Ω : State) (id : Ident) : State :=
  Iris.Std.PartialMap.delete (M := StateF) Ω id

/-- Pointwise loan/location identifier substitution `[ℓ_new / ℓ_old] Ω`. -/
def substLoan (Ω : State) (ℓ_new ℓ_old : Loan) : State :=
  Iris.Std.PartialMap.map (M := StateF) (Val.substLoan ℓ_new ℓ_old) Ω

@[simp]
theorem get?_empty_state (id : Ident) :
    State.get? (Iris.Std.PartialMap.empty (M := StateF) (V := Val)) id = none :=
  Iris.Std.LawfulPartialMap.get?_empty (M := StateF) id

@[simp]
theorem empty_apply (id : Ident) : State.empty id = none :=
  get?_empty_state id

@[simp]
theorem get?_insert_state (Ω : State) (id id' : Ident) (w : Val) :
    State.get? (Iris.Std.PartialMap.insert (M := StateF) Ω id w) id' =
      if id' == id then some w else Ω id' := by
  change Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.insert (M := StateF) Ω id w) id' = _
  rw [Iris.Std.LawfulPartialMap.get?_insert (M := StateF)]
  by_cases h : id = id'
  · subst h; simp
  · have h' : (id' == id) = Bool.false := beq_false_of_ne (Ne.symm h)
    simp [h, h', State.get?]

@[simp]
theorem set_apply (Ω : State) (id id' : Ident) (w : Val) :
    (Ω.set id w) id' = if id' == id then some w else Ω id' :=
  get?_insert_state Ω id id' w

@[simp]
theorem get?_delete_state (Ω : State) (id id' : Ident) :
    State.get? (Iris.Std.PartialMap.delete (M := StateF) Ω id) id' =
      if id' == id then none else Ω id' := by
  change Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.delete (M := StateF) Ω id) id' = _
  rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)]
  by_cases h : id = id'
  · subst h; simp
  · have h' : (id' == id) = Bool.false := beq_false_of_ne (Ne.symm h)
    simp [h, h', State.get?]

@[simp]
theorem erase_apply (Ω : State) (id id' : Ident) :
    (Ω.erase id) id' = if id' == id then none else Ω id' :=
  get?_delete_state Ω id id'

@[simp]
theorem get?_map_state (Ω : State) (f : Val → Val) (id : Ident) :
    State.get? (Iris.Std.PartialMap.map (M := StateF) f Ω) id =
      (Ω id).map f :=
  Iris.Std.LawfulPartialMap.get?_map (M := StateF)

@[simp]
theorem substLoan_apply (Ω : State) (ℓ_new ℓ_old : Loan) (id : Ident) :
    (Ω.substLoan ℓ_new ℓ_old) id = (Ω id).map (Val.substLoan ℓ_new ℓ_old) :=
  get?_map_state Ω (Val.substLoan ℓ_new ℓ_old) id

/-- Variable `x` is in the domain of `Ω` (`x ∈ dom(Ω)`). -/
def inDom (Ω : State) (x : Var) : Prop :=
  (Ω (.var x)).isSome

/-- Identifier `ℓ` appears anywhere in `Ω`. -/
def containsLoan (Ω : State) (ℓ : Loan) : Prop :=
  ∃ id v, Ω id = some v ∧ v.containsLoan ℓ

/-- Identifier `ℓ` is fresh in `Ω` (`ℓ ∉ Ω`). -/
def FreshLoan (Ω : State) (ℓ : Loan) : Prop :=
  ¬ Ω.containsLoan ℓ

/-- Whether `borrow^{s,r} ℓ` appears anywhere in `Ω`. -/
def containsBorrowShrRes (Ω : State) (ℓ : Loan) : Prop :=
  ∃ id v, Ω id = some v ∧ v.containsBorrowShrRes ℓ

/-- Whether `ptr ℓ` appears anywhere in `Ω`. -/
def containsPtr (Ω : State) (ℓ : Loan) : Prop :=
  ∃ id v, Ω id = some v ∧ v.containsPtr ℓ

/-- Whether `loc ℓ v'` appears anywhere in `Ω`. -/
def containsLocId (Ω : State) (ℓ : Loan) : Prop :=
  ∃ id v, Ω id = some v ∧ v.containsLocId ℓ

/-- Whether `ℓ` appears in any loan, borrow, or location in `Ω` (excluding `ptr ℓ`). -/
def containsNonPtrLoan (Ω : State) (ℓ : Loan) : Prop :=
  ∃ id v, Ω id = some v ∧ v.containsNonPtrLoan ℓ

end State

end LeanDev.LLBC
