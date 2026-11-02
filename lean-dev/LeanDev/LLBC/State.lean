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
  by_cases h : id = id' <;> simp [h, Ne.symm, State.get?]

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
  by_cases h : id = id' <;> simp [h, Ne.symm, State.get?]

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

/-- Loan/borrow identifier `ℓ` is fresh in state `Ω` (`ℓ ∉ Ω`):
    `ℓ` appears neither as a loan (`loanMut`, `loanShr`), nor as a borrow (`borrowMut`, `borrowShr`, `borrowRes`),
    nor in any location or pointer in `Ω` (`¬ Ω.containsLoan ℓ`). -/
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

/-! ## Stack Frame Shifting (`State.shiftFrame`, `pushFrame`, `popFrame`) -/

/-- A state is single-frame if all bindings with `frame ≠ 0` are `none`. -/
def isSingleFrame (Ω : State) : Prop :=
  ∀ f x, f ≠ 0 → Ω (.scoped ⟨f, x⟩) = none

/-- Shift all scoped variable frame indices in `Ω` by `δ`. -/
def shiftFrame (δ : Int) (Ω : State) : State :=
  Iris.Std.FiniteMap.kmap (M := StateF) (M' := StateF) (Ident.shiftFrame δ) Ω

/-- Push a new stack frame (`frame ↦ frame + 1`, so staging frame `-1` becomes active frame `0`). -/
abbrev pushFrame (Ω : State) : State := Ω.shiftFrame 1

/-- Pop the active stack frame (`frame ↦ frame - 1`, so caller frame `1` becomes active frame `0`). -/
abbrev popFrame (Ω : State) : State := Ω.shiftFrame (-1)

theorem shiftFrame_eq_some_iff (δ : Int) (Ω : State) (id : Ident) (v : Val) :
    (Ω.shiftFrame δ) id = some v ↔ Ω (id.shiftFrame (-δ)) = some v := by
  change Iris.Std.PartialMap.get? (M := StateF) (Ω.shiftFrame δ) id = some v ↔
    Iris.Std.PartialMap.get? (M := StateF) Ω (id.shiftFrame (-δ)) = some v
  rw [← Iris.Std.LawfulFiniteMap.toList_get (M := StateF),
      ← Iris.Std.LawfulFiniteMap.toList_get (M := StateF)]
  have hperm := Iris.Std.LawfulFiniteMap.toList_kmap (M := StateF) (M' := StateF)
    (f := Ident.shiftFrame δ) (fun _ _ h => (Ident.shiftFrame_inj δ).mp h) (m := Ω)
  dsimp [shiftFrame]
  rw [hperm.mem_iff, List.mem_map]
  constructor
  · rintro ⟨⟨k, w⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨ heq_k, rfl ⟩
    have : k = id.shiftFrame (-δ) := by
      rw [← heq_k, Ident.shiftFrame_shiftFrame, Ident.shiftFrame_add_neg]
    subst this
    exact hmem
  · intro hmem
    refine ⟨(id.shiftFrame (-δ), v), hmem, ?_⟩
    simp

@[simp]
theorem shiftFrame_apply (δ : Int) (Ω : State) (id : Ident) :
    (Ω.shiftFrame δ) id = Ω (id.shiftFrame (-δ)) := by
  cases h : Ω (id.shiftFrame (-δ)) with
  | none =>
    cases h' : (Ω.shiftFrame δ) id with
    | none => rfl
    | some v =>
      have := (shiftFrame_eq_some_iff δ Ω id v).mp h'
      rw [h] at this; contradiction
  | some v =>
    exact (shiftFrame_eq_some_iff δ Ω id v).mpr h

@[simp]
theorem shiftFrame_zero (Ω : State) : Ω.shiftFrame 0 = Ω := by
  ext id; simp

@[simp]
theorem shiftFrame_shiftFrame (δ₁ δ₂ : Int) (Ω : State) :
    (Ω.shiftFrame δ₁).shiftFrame δ₂ = Ω.shiftFrame (δ₁ + δ₂) := by
  ext id; simp [Int.add_comm, Int.neg_add]

@[simp]
theorem popFrame_pushFrame (Ω : State) : Ω.pushFrame.popFrame = Ω := by
  ext id; simp

@[simp]
theorem pushFrame_popFrame (Ω : State) : Ω.popFrame.pushFrame = Ω := by
  ext id; simp

theorem shiftFrame_set (δ : Int) (Ω : State) (id : Ident) (v : Val) :
    (Ω.set id v).shiftFrame δ = (Ω.shiftFrame δ).set (id.shiftFrame δ) v := by
  ext id'
  simp only [shiftFrame_apply, set_apply]
  by_cases h : id' = id.shiftFrame δ
  · subst h
    simp [Ident.shiftFrame_shiftFrame]
  · have hne : id'.shiftFrame (-δ) ≠ id := by
      intro h_eq
      apply h
      rw [← h_eq, Ident.shiftFrame_shiftFrame, Ident.shiftFrame_neg_add]
    have h1 : (id'.shiftFrame (-δ) == id) = false := by simp [hne]
    have h2 : (id' == id.shiftFrame δ) = false := by simp [h]
    rw [h1, h2]

theorem shiftFrame_erase (δ : Int) (Ω : State) (id : Ident) :
    (Ω.erase id).shiftFrame δ = (Ω.shiftFrame δ).erase (id.shiftFrame δ) := by
  ext id'
  simp only [shiftFrame_apply, erase_apply]
  by_cases h : id' = id.shiftFrame δ
  · subst h
    simp [Ident.shiftFrame_shiftFrame]
  · have hne : id'.shiftFrame (-δ) ≠ id := by
      intro h_eq
      apply h
      rw [← h_eq, Ident.shiftFrame_shiftFrame, Ident.shiftFrame_neg_add]
    have h1 : (id'.shiftFrame (-δ) == id) = false := by simp [hne]
    have h2 : (id' == id.shiftFrame δ) = false := by simp [h]
    rw [h1, h2]

theorem shiftFrame_substLoan (δ : Int) (ℓ_new ℓ_old : Loan) (Ω : State) :
    (Ω.substLoan ℓ_new ℓ_old).shiftFrame δ = (Ω.shiftFrame δ).substLoan ℓ_new ℓ_old := by
  ext id; simp

@[simp]
theorem shiftFrame_isLLBC (δ : Int) (Ω : State) :
    (Ω.shiftFrame δ).isLLBC ↔ Ω.isLLBC := by
  constructor
  · intro h id v hv
    have := h (id.shiftFrame δ) v
    simp only [shiftFrame_apply, Ident.shiftFrame_shiftFrame, Ident.shiftFrame_add_neg] at this
    exact this hv
  · intro h id v hv
    simp only [shiftFrame_apply] at hv
    exact h (id.shiftFrame (-δ)) v hv

@[simp]
theorem shiftFrame_isHLPL (δ : Int) (Ω : State) :
    (Ω.shiftFrame δ).isHLPL ↔ Ω.isHLPL := by
  constructor
  · intro h id v hv
    have := h (id.shiftFrame δ) v
    simp only [shiftFrame_apply, Ident.shiftFrame_shiftFrame, Ident.shiftFrame_add_neg] at this
    exact this hv
  · intro h id v hv
    simp only [shiftFrame_apply] at hv
    exact h (id.shiftFrame (-δ)) v hv

theorem isLLBC.shiftFrame {Ω : State} (δ : Int) (h : Ω.isLLBC) : (Ω.shiftFrame δ).isLLBC :=
  (shiftFrame_isLLBC δ Ω).mpr h
theorem isLLBC.pushFrame {Ω : State} (h : Ω.isLLBC) : Ω.pushFrame.isLLBC := h.shiftFrame 1
theorem isLLBC.popFrame {Ω : State} (h : Ω.isLLBC) : Ω.popFrame.isLLBC := h.shiftFrame (-1)
theorem isHLPL.shiftFrame {Ω : State} (δ : Int) (h : Ω.isHLPL) : (Ω.shiftFrame δ).isHLPL :=
  (shiftFrame_isHLPL δ Ω).mpr h
theorem isHLPL.pushFrame {Ω : State} (h : Ω.isHLPL) : Ω.pushFrame.isHLPL := h.shiftFrame 1
theorem isHLPL.popFrame {Ω : State} (h : Ω.isHLPL) : Ω.popFrame.isHLPL := h.shiftFrame (-1)

@[simp]
theorem shiftFrame_containsLoan (δ : Int) (Ω : State) (ℓ : Loan) :
    (Ω.shiftFrame δ).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  constructor
  · rintro ⟨id, v, hv, hloan⟩
    simp only [shiftFrame_apply] at hv
    exact ⟨id.shiftFrame (-δ), v, hv, hloan⟩
  · rintro ⟨id, v, hv, hloan⟩
    refine ⟨id.shiftFrame δ, v, ?_, hloan⟩
    simp only [shiftFrame_apply, Ident.shiftFrame_shiftFrame, Ident.shiftFrame_add_neg, hv]

@[simp]
theorem shiftFrame_freshLoan (δ : Int) (Ω : State) (ℓ : Loan) :
    (Ω.shiftFrame δ).FreshLoan ℓ ↔ Ω.FreshLoan ℓ := by
  simp [FreshLoan]

@[simp]
theorem shiftFrame_containsBorrowShrRes (δ : Int) (Ω : State) (ℓ : Loan) :
    (Ω.shiftFrame δ).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  constructor
  · rintro ⟨id, v, hv, hloan⟩
    simp only [shiftFrame_apply] at hv
    exact ⟨id.shiftFrame (-δ), v, hv, hloan⟩
  · rintro ⟨id, v, hv, hloan⟩
    refine ⟨id.shiftFrame δ, v, ?_, hloan⟩
    simp only [shiftFrame_apply, Ident.shiftFrame_shiftFrame, Ident.shiftFrame_add_neg, hv]

@[simp]
theorem shiftFrame_containsPtr (δ : Int) (Ω : State) (ℓ : Loan) :
    (Ω.shiftFrame δ).containsPtr ℓ ↔ Ω.containsPtr ℓ := by
  constructor
  · rintro ⟨id, v, hv, hloan⟩
    simp only [shiftFrame_apply] at hv
    exact ⟨id.shiftFrame (-δ), v, hv, hloan⟩
  · rintro ⟨id, v, hv, hloan⟩
    refine ⟨id.shiftFrame δ, v, ?_, hloan⟩
    simp only [shiftFrame_apply, Ident.shiftFrame_shiftFrame, Ident.shiftFrame_add_neg, hv]

@[simp]
theorem shiftFrame_containsLocId (δ : Int) (Ω : State) (ℓ : Loan) :
    (Ω.shiftFrame δ).containsLocId ℓ ↔ Ω.containsLocId ℓ := by
  constructor
  · rintro ⟨id, v, hv, hloan⟩
    simp only [shiftFrame_apply] at hv
    exact ⟨id.shiftFrame (-δ), v, hv, hloan⟩
  · rintro ⟨id, v, hv, hloan⟩
    refine ⟨id.shiftFrame δ, v, ?_, hloan⟩
    simp only [shiftFrame_apply, Ident.shiftFrame_shiftFrame, Ident.shiftFrame_add_neg, hv]

@[simp]
theorem shiftFrame_containsNonPtrLoan (δ : Int) (Ω : State) (ℓ : Loan) :
    (Ω.shiftFrame δ).containsNonPtrLoan ℓ ↔ Ω.containsNonPtrLoan ℓ := by
  constructor
  · rintro ⟨id, v, hv, hloan⟩
    simp only [shiftFrame_apply] at hv
    exact ⟨id.shiftFrame (-δ), v, hv, hloan⟩
  · rintro ⟨id, v, hv, hloan⟩
    refine ⟨id.shiftFrame δ, v, ?_, hloan⟩
    simp only [shiftFrame_apply, Ident.shiftFrame_shiftFrame, Ident.shiftFrame_add_neg, hv]

end State

end LeanDev.LLBC
