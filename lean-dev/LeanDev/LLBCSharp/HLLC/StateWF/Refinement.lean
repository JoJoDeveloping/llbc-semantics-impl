/-
  Preservation of `State.WF` and `EnvState.WF` Across HLLC Refinement (`StateRelHLLC`, `StateRelEnv`).
-/
import LeanDev.LLBCSharp.StateWF.Refinement
import LeanDev.LLBCSharp.HLLC.StateWF.Basic

namespace LeanDev.LLBCSharp

/-- Forward preservation of `State.WF` under HLLC-translating refinement `StateRelHLLC`. -/
theorem StateRelHLLC.preserves_wf {Ω_l Ω_r : State} {k e : HLLC.Expr}
    (hrel : StateRelHLLC Ω_l Ω_r k e) (hΩ : Ω_l.WF) : Ω_r.WF :=
  hrel.toStateRel.preserves_wf hΩ

/-- Forward preservation of bundled `EnvState.WF` under `StateRelEnv`. -/
theorem StateRelEnv.preserves_wf {S_l S_r : EnvState}
    (hrel : StateRelEnv S_l S_r) (hS : S_l.WF) : S_r.WF :=
  ⟨hrel.preserves_rhoWF hS.toRhoWF, hrel.toStateRel.preserves_wf hS.wf_Ω⟩

/-- Alias for forward preservation of `EnvState.WF` under `StateRelEnv`. -/
theorem EnvState.WF.of_stateRelEnv {S_l S_r : EnvState}
    (hS : S_l.WF) (hrel : StateRelEnv S_l S_r) : S_r.WF :=
  hrel.preserves_wf hS

end LeanDev.LLBCSharp
