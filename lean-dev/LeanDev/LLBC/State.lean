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

/-! ## Canonical Fresh Variable Shift (`State.freshVarShift`) -/

/-- Upper bound contribution of an environment identifier to variable shifting (`x.length + 1` for `.var x`). -/
def _root_.LeanDev.LLBC.Ident.varShiftBound : Ident → Nat
  | .var x => x.toList.length + 1
  | .unnamed _ => 0

/-- Canonical variable shift `k` such that for every bound program variable `x` in `Ω`,
    `x.toList.length + 1 ≤ k` (`0` when no program variables are bound). -/
def freshVarShift (Ω : State) : Nat :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω).foldr (fun p acc => max p.1.varShiftBound acc) 0

private theorem foldr_varShiftBound_le_iff (xs : List (Ident × Val)) (k : Nat) :
    xs.foldr (fun p acc => max p.1.varShiftBound acc) 0 ≤ k ↔
      ∀ p ∈ xs, p.1.varShiftBound ≤ k := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

theorem freshVarShift_le_iff (Ω : State) (k : Nat) :
    Ω.freshVarShift ≤ k ↔ ∀ x : Var, (Ω (.var x)).isSome → x.toList.length + 1 ≤ k := by
  simp only [freshVarShift, foldr_varShiftBound_le_iff]
  constructor
  · intro h x hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
    have hmem : (Ident.var x, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω) (k := .var x) (v := v)).mpr hv
    exact h (Ident.var x, v) hmem
  · intro h ⟨id, v⟩ hmem
    have hv : Ω id = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω) (k := id) (v := v)).mp hmem
    cases id with
    | unnamed _ => exact Nat.zero_le k
    | var x =>
      exact h x (by simp [hv])

theorem freshVarShift_eq_of_var_dom_iff {Ω₁ Ω₂ : State}
    (hdom : ∀ x : Var, (Ω₁ (.var x)).isSome ↔ (Ω₂ (.var x)).isSome) :
    Ω₁.freshVarShift = Ω₂.freshVarShift := by
  apply Nat.le_antisymm
  · rw [freshVarShift_le_iff]
    intro x hx
    exact (freshVarShift_le_iff Ω₂ Ω₂.freshVarShift).mp (Nat.le_refl _) x ((hdom x).mp hx)
  · rw [freshVarShift_le_iff]
    intro x hx
    exact (freshVarShift_le_iff Ω₁ Ω₁.freshVarShift).mp (Nat.le_refl _) x ((hdom x).mpr hx)

@[simp]
theorem freshVarShift_empty : State.empty.freshVarShift = 0 := by
  rw [← Nat.le_zero, freshVarShift_le_iff]
  intro x hx
  simp at hx

theorem freshVarShift_fresh (Ω : State) (x : Var) :
    Ω (.var (shiftVar Ω.freshVarShift x)) = none := by
  cases h : Ω (.var (shiftVar Ω.freshVarShift x)) with
  | none => rfl
  | some v =>
    have hle := (freshVarShift_le_iff Ω Ω.freshVarShift).mp (Nat.le_refl _)
      (shiftVar Ω.freshVarShift x) (by simp [h])
    rw [shiftVar_length] at hle
    omega

end State

end LeanDev.LLBC
