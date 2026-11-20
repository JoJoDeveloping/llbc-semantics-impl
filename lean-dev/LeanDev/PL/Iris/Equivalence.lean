/-
  Equivalence between the fuel-indexed big-step semantics of `PL` (`LeanDev/PL/Semantics.lean`)
  and the small-step operational semantics of `PL.Iris` (`LeanDev/PL/Iris/Semantics.lean`).
-/
import LeanDev.PL.Syntax
import LeanDev.PL.Iris.SemanticFacts

namespace LeanDev.PL.Iris

open Iris.ProgramLogic
open Iris.ProgramLogic.Language.Notation
open Iris.ProgramLogic.EctxLanguage.Notation

/-! ## Section 1: Equivalence for `Place`, `Operand`, and `Rval` -/

/-! ## Section 3: Call Frame Equivalence (`PassArgs` / `InitVars` / `DropVars` / `PopReturn` ↔ `initCallFrame` / `popCallFrame`) -/

/-- Association-list lookup for `(Var × BlockId)` bindings. -/
def lookupVarBlock : List (Var × BlockId) → Var → Option BlockId
  | [], _ => none
  | (y, bi) :: rest, x => if x == y then some bi else lookupVarBlock rest x

@[simp]
theorem lookupVarBlock_nil (x : Var) : lookupVarBlock [] x = none := rfl

@[simp]
theorem lookupVarBlock_cons (y : Var) (bi : BlockId) (rest : List (Var × BlockId)) (x : Var) :
    lookupVarBlock ((y, bi) :: rest) x = if x == y then some bi else lookupVarBlock rest x := rfl

theorem lookupVarBlock_append_singleton {bs : List (Var × BlockId)} {x : Var} {bi : BlockId}
    (hnone : lookupVarBlock bs x = none) (y : Var) :
    lookupVarBlock (bs ++ [(x, bi)]) y = if y == x then some bi else lookupVarBlock bs y := by
  induction bs with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨z, b⟩
    simp only [lookupVarBlock_cons] at hnone ⊢
    by_cases hxz : x = z
    · subst hxz; simp at hnone
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte] at hnone
      by_cases hyz : y = z
      · subst hyz
        have hyx : (y == x) = false := beq_false_of_ne (Ne.symm hxz)
        simp [hyx]
      · simp [beq_false_of_ne hyz, ih hnone]

/-! ## Section 4: Statement and Program Equivalence -/

/-! ## Top-Level Equivalence Theorems -/

end LeanDev.PL.Iris
