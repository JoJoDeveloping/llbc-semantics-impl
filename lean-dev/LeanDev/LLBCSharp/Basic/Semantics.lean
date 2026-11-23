import LeanDev.LLBCSharp.Basic.SemanticsBase
import LeanDev.LLBCSharp.Basic.Refinement
import LeanDev.LLBCSharp.Basic.SemanticsITree

/-!
# ITree-Backed Operational Semantics & Symbolic Evaluation (`Semantics`)

Compatibility wrapper re-exporting `LeanDev.LLBCSharp.Basic.SemanticsITree`
without any `LeanDev.HLLC` dependency.
-/

namespace LeanDev.LLBCSharp

abbrev CopyValEnv := @CopyValEnvI
abbrev EvalOpEnv := @EvalOpEnvI
abbrev SharedLoanStepEnv := @SharedLoanStepEnvI
abbrev translateUnOp := translateUnOpI
abbrev translateBinOp := translateBinOpI
abbrev EvalRvalEnv := @EvalRvalEnvI
abbrev ReleaseAbsValsHLLC := ReleaseAbsValsI
abbrev EvalArgsEnv := @EvalArgsEnvI
abbrev BindShrReleasesEnv := @BindShrReleasesEnvI
abbrev ReorgCore := ReorgCoreI
abbrev ReorgM := @ReorgITreeM

theorem ReorgITreeM.toCore {E : LeanDev.ITree.Effect} {R : Type} {m : SymMode}
    {Ω Ω' : State} {k_r k_l : ContITree E R}
    (hreorg : ReorgITreeM m Ω Ω' k_r k_l) : ReorgCore m Ω Ω' :=
  hreorg.toCoreI

end LeanDev.LLBCSharp
