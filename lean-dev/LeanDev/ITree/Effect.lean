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

instance instSubeffectSum {E₁ E₂ E' : Effect.{u}} [subl : E₁ -< E'] [subr : E₂ -< E'] :
    (E₁ ⊕ₑ E₂) -< E' where
  map
  | .inl x => subl.map x
  | .inr x => subr.map x

instance instSubeffectRefl {E : Effect.{u}} : E -< E where
  map i := ⟨i, fun x => x⟩

instance instSubeffectEmpty {E : Effect.{u}} : EmptyE.{u} -< E where
  map i := PEmpty.elim i

instance (priority := mid) instSubeffectInl {E₁ E₂ E' : Effect.{u}} [sub : E₁ -< E₂] :
    E₁ -< (E₂ ⊕ₑ E') where
  map t := ⟨.inl (sub.map t).1, (sub.map t).2⟩

instance (priority := low) instSubeffectInr {E₁ E₂ E' : Effect.{u}} [sub : E₁ -< E₂] :
    E₁ -< (E' ⊕ₑ E₂) where
  map t := ⟨.inr (sub.map t).1, (sub.map t).2⟩

@[simp]
theorem subeffect_map_refl {E : Effect.{u}} (i : E.I) :
    (@instSubeffectRefl E).map i = ⟨i, fun x => x⟩ := rfl

@[simp]
theorem subeffect_map_sum_inl {E₁ E₂ E' : Effect.{u}} [subl : E₁ -< E'] [subr : E₂ -< E']
    (x : E₁.I) :
    (@instSubeffectSum E₁ E₂ E' subl subr).map (.inl x) = subl.map x := rfl

@[simp]
theorem subeffect_map_sum_inr {E₁ E₂ E' : Effect.{u}} [subl : E₁ -< E'] [subr : E₂ -< E']
    (x : E₂.I) :
    (@instSubeffectSum E₁ E₂ E' subl subr).map (.inr x) = subr.map x := rfl

@[simp]
theorem subeffect_map_inl {E₁ E₂ E' : Effect.{u}} [sub : E₁ -< E₂] (t : E₁.I) :
    (@instSubeffectInl E₁ E₂ E' sub).map t = ⟨.inl (sub.map t).1, (sub.map t).2⟩ := rfl

@[simp]
theorem subeffect_map_inr {E₁ E₂ E' : Effect.{u}} [sub : E₁ -< E₂] (t : E₁.I) :
    (@instSubeffectInr E₁ E₂ E' sub).map t = ⟨.inr (sub.map t).1, (sub.map t).2⟩ := rfl

/-- Atomic undefined-behavior effect (`O _ = PEmpty`). -/
def UbE : Effect.{u} where
  I := PUnit.{u + 1}
  O _ := PEmpty.{u + 1}

@[simp]
theorem UbE_I : UbE.{u}.I = PUnit.{u + 1} := rfl

@[simp]
theorem UbE_O (i : UbE.{u}.I) : UbE.{u}.O i = PEmpty.{u + 1} := rfl

/-- Atomic non-unwinding abort effect (`O _ = PEmpty`). -/
def AbortE : Effect.{u} where
  I := PUnit.{u + 1}
  O _ := PEmpty.{u + 1}

@[simp]
theorem AbortE_I : AbortE.{u}.I = PUnit.{u + 1} := rfl

@[simp]
theorem AbortE_O (i : AbortE.{u}.I) : AbortE.{u}.O i = PEmpty.{u + 1} := rfl

/-- Atomic unwinding panic effect (`O _ = PEmpty`). -/
def UnwindE : Effect.{u} where
  I := PUnit.{u + 1}
  O _ := PEmpty.{u + 1}

@[simp]
theorem UnwindE_I : UnwindE.{u}.I = PUnit.{u + 1} := rfl

@[simp]
theorem UnwindE_O (i : UnwindE.{u}.I) : UnwindE.{u}.O i = PEmpty.{u + 1} := rfl

/-- Flat 3-tag base failure coproduct (`UbE + AbortE + UnwindE`). -/
inductive BaseE.I : Type u where
  | unwind
  | abort
  | ub
  deriving DecidableEq, Repr

@[match_pattern] abbrev BaseE.I.panic : BaseE.I.{u} := .unwind

/-- Base effect with `unwind`, `abort`, and `ub` operations that never return (`PEmpty`). -/
def BaseE : Effect.{u} where
  I := BaseE.I.{u}
  O _ := PEmpty.{u + 1}

@[simp]
theorem BaseE_I : BaseE.{u}.I = BaseE.I.{u} := rfl

@[simp]
theorem BaseE_O (i : BaseE.I.{u}) : BaseE.{u}.O i = PEmpty.{u + 1} := rfl

instance : UbE.{u} -< BaseE.{u} where
  map _ := ⟨.ub, PEmpty.elim⟩

instance : AbortE.{u} -< BaseE.{u} where
  map _ := ⟨.abort, PEmpty.elim⟩

instance : UnwindE.{u} -< BaseE.{u} where
  map _ := ⟨.unwind, PEmpty.elim⟩

end LeanDev.ITree
