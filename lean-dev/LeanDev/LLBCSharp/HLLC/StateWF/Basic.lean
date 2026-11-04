/-
  Well-Formedness Invariants (`State.WF` / `StateWF` and `EnvState.WF` / `EnvStateWF`)
  on LLBC+ / LLBC# / Bundled HLLC States and Statements of Preservation & Inhabitation.
-/
import LeanDev.LLBCSharp.StateWF.Basic
import LeanDev.LLBCSharp.HLLC.StateWF.Counting
import LeanDev.LLBCSharp.HLLC.Basic.Simulation

namespace LeanDev.LLBCSharp

/-- Bundled state well-formedness invariant on `EnvState = (Ω, ρ)`:
    combines `S.RhoWF` (connecting `S.ρ` with `S.Ω` and forbidding `tmpVar` bindings)
    with `S.Ω.WF`. -/
structure EnvState.WF (S : EnvState) : Prop extends S.RhoWF where
  wf_Ω : S.Ω.WF

/-- Alias for `EnvState.WF`. -/
abbrev EnvStateWF (S : EnvState) : Prop := S.WF

/-! ## Inhabitation & Preservation of Basic Well-Formedness (`EnvState.WF`) -/

/-- The empty bundled state `EnvState.empty` satisfies `EnvState.WF` (inhabitation). -/
theorem EnvState.WF.empty : EnvState.empty.WF where
  toRhoWF := EnvState.rhoWF_empty
  wf_Ω := State.WF.empty

theorem EnvState.RhoWF.erase {S : EnvState} (h : S.RhoWF) (id : Ident) :
    (S.erase id).RhoWF where
  sym_bound σ hnot := by
    apply h.sym_bound σ
    intro hfresh
    apply hnot
    rintro (⟨id', v, hid', hcon⟩ | ⟨A, hA, hcon⟩)
    · simp only [EnvState.erase, State.erase_apply] at hid'
      split at hid' <;> try contradiction
      exact hfresh (Or.inl ⟨id', v, hid', hcon⟩)
    · exact hfresh (Or.inr ⟨A, hA, hcon⟩)
  abs_bound A hA := h.abs_bound A hA
  no_tmp := h.no_tmp

/-- Setting a loan-free environment identifier to `⊥` preserves `EnvState.WF`. -/
theorem EnvState.WF.set_bot {S : EnvState} (hS : S.WF) (id : Ident) (τ : Ty)
    (hnoLoans : ∀ w, S.Ω id = some w →
      ∀ ℓ, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    (S.set id (.bot τ)).WF where
  toRhoWF := hS.toRhoWF.set_bot id τ
  wf_Ω := hS.wf_Ω.set_bot id τ hnoLoans

/-- Erasing a loan-free environment identifier preserves `EnvState.WF`. -/
theorem EnvState.WF.erase {S : EnvState} (hS : S.WF) (id : Ident)
    (hnoLoans : ∀ w, S.Ω id = some w →
      ∀ ℓ, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    (S.erase id).WF where
  toRhoWF := hS.toRhoWF.erase id
  wf_Ω := hS.wf_Ω.erase id hnoLoans

end LeanDev.LLBCSharp
