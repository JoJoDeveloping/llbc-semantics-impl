/-
  Effect signatures, effect sums, subeffect typeclasses, and base effects (`BaseE`)
  for interaction trees (`ITree`).
  Adapted from `Aeneas.Data.Coinductive.Effect` for Lean v4.35.0.
-/

namespace LeanDev.ITree

/-- An effect signature with input/command type `I` and response/output family `O`. -/
structure Effect : Type (u + 1) where
  I : Type u
  O : I → Type u

/-- The empty effect signature with no operations. -/
def EmptyE : Effect.{u} where
  I := PEmpty.{u + 1}
  O i := PEmpty.elim i

@[simp]
theorem EmptyE_I : EmptyE.{u}.I = PEmpty.{u + 1} := rfl

/-- Disjoint sum of two effect signatures. -/
def SumE (E₁ E₂ : Effect.{u}) : Effect.{u} where
  I := E₁.I ⊕ E₂.I
  O
  | .inl i => E₁.O i
  | .inr i => E₂.O i

infixr:30 " ⊕ₑ " => SumE

@[simp]
theorem SumE_I (E₁ E₂ : Effect.{u}) : (E₁ ⊕ₑ E₂).I = (E₁.I ⊕ E₂.I) := rfl

@[simp]
theorem SumE_O_inl (E₁ E₂ : Effect.{u}) (i : E₁.I) : (E₁ ⊕ₑ E₂).O (.inl i) = E₁.O i := rfl

@[simp]
theorem SumE_O_inr (E₁ E₂ : Effect.{u}) (i : E₂.I) : (E₁ ⊕ₑ E₂).O (.inr i) = E₂.O i := rfl

-- Unification hints so `SumE.O` reduces at reducible transparency during unification.
unif_hint (E₁ E₂ : Effect.{u}) (T : Type u) (e : E₁.I) where
  E₁.O e ≟ T |- (E₁ ⊕ₑ E₂).O (Sum.inl e) ≟ T

unif_hint (E₁ E₂ : Effect.{u}) (T : Type u) (e : E₂.I) where
  E₂.O e ≟ T |- (E₁ ⊕ₑ E₂).O (Sum.inr e) ≟ T

/-- Subeffect embedding `E₁ -< E₂`: every `E₁` query maps to an `E₂` query
    whose responses map back to `E₁` responses. -/
class Subeffect (E₁ : Effect.{u}) (E₂ : Effect.{u}) where
  map : (i₁ : E₁.I) → (i₂ : E₂.I) × (E₂.O i₂ → E₁.O i₁)

infix:20 " -< " => Subeffect

instance {E₁ E₂ E' : Effect.{u}} [subl : E₁ -< E'] [subr : E₂ -< E'] :
    (E₁ ⊕ₑ E₂) -< E' where
  map
  | .inl x => subl.map x
  | .inr x => subr.map x

instance {E : Effect.{u}} : E -< E where
  map i := ⟨i, fun x => x⟩

instance {E : Effect.{u}} : EmptyE.{u} -< E where
  map i := PEmpty.elim i

instance (priority := mid) {E₁ E₂ E' : Effect.{u}} [sub : E₁ -< E₂] :
    E₁ -< (E₂ ⊕ₑ E') where
  map t := let ⟨i, f⟩ := sub.map t; ⟨.inl i, f⟩

instance (priority := low) {E₁ E₂ E' : Effect.{u}} [sub : E₁ -< E₂] :
    E₁ -< (E' ⊕ₑ E₂) where
  map t := let ⟨i, f⟩ := sub.map t; ⟨.inr i, f⟩

/-- Base failure/undefined-behavior effect operations (`panic` and `ub`). -/
inductive BaseE.I : Type u where
  | panic
  | ub
  deriving DecidableEq, Repr

/-- Base effect with `panic` and `ub` operations that never return (`PEmpty`). -/
def BaseE : Effect.{u} where
  I := BaseE.I.{u}
  O _ := PEmpty.{u + 1}

@[simp]
theorem BaseE_I : BaseE.{u}.I = BaseE.I.{u} := rfl

@[simp]
theorem BaseE_O (i : BaseE.I.{u}) : BaseE.{u}.O i = PEmpty.{u + 1} := rfl

end LeanDev.ITree
