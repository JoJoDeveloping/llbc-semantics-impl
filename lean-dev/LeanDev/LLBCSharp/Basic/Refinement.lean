import LeanDev.LLBCSharp.Basic.RefinementBase
import LeanDev.LLBCSharp.Basic.EnvState
import LeanDev.LLBCSharp.Basic.RefinementITree

/-!
# ITree-Backed State Refinement (`Refinement`)

Compatibility wrapper re-exporting `LeanDev.LLBCSharp.Basic.RefinementITree`
without any `LeanDev.HLLC` dependency.
-/

namespace LeanDev.LLBCSharp

abbrev StateRelCore := StateRelCoreI
abbrev StateRelM := @StateRelITree

theorem StateRelITree.toCore {E : LeanDev.ITree.Effect} {R : Type}
    {Ω₀ Ω₁ : State} {k₁ k₀ : ContITree E R}
    (hrel : StateRelITree Ω₀ Ω₁ k₁ k₀) : StateRelCore Ω₀ Ω₁ :=
  hrel.toCoreI

end LeanDev.LLBCSharp
