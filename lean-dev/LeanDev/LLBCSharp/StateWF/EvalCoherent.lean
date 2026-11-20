/-
  Total Value Evaluation, Shared-Loan Evaluation Frame Lemmas, and Hole/Root Coherence
  Helpers for `EnvState.WF` (`ValCoherent`).
-/
import LeanDev.LLBCSharp.StateWF.BasicBase
import LeanDev.LLBCSharp.StateWF.Counting
import LeanDev.LLBCSharp.Basic.Semantics
namespace LeanDev.LLBCSharp

/-! ## 1. Basic Conversions Between `EvalVal`, `EvalValWithPrev`, and `EvalValDefault` -/

theorem EvalValDefault.of_evalVal_some {Ω : State} {ρ : HLLCEnv} {v : Val} {hv : HLLC.Val}
    (h : EvalVal Ω ρ v (some hv)) :
    EvalValDefault Ω ρ v (some hv) := by
  generalize hout : (some hv : Option HLLC.Val) = out at h
  induction h generalizing hv with
  | lit l => cases hout; exact .lit l
  | rawPtr bi off τ => cases hout; exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | @pair _ _ hv₀? hv₁? _ _ ih₀ ih₁ =>
    cases hv₀? with
    | none => simp [pairHLLCOpt] at hout
    | some a =>
      cases hv₁? with
      | none => simp [pairHLLCOpt] at hout
      | some b =>
        simp only [pairHLLCOpt_some_some, Option.some.injEq] at hout; subst hout
        exact .pair (ih₀ rfl) (ih₁ rfl)
  | @left _ τ hv? _ ih =>
    cases hv? with
    | none => simp at hout
    | some a => simp only [Option.map_some, Option.some.injEq] at hout; subst hout; exact .left τ (ih rfl)
  | @right _ τ hv? _ ih =>
    cases hv? with
    | none => simp at hout
    | some a => simp only [Option.map_some, Option.some.injEq] at hout; subst hout; exact .right τ (ih rfl)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hout)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hout)
  | borrowShr τ hfind _ ih => exact .borrowShr τ hfind (ih hout)
  | borrowRes τ hfind _ ih => exact .borrowRes τ hfind (ih hout)
  | bot _ | loanMut _ _ | ignored _ => cases hout

/-! ## 2. Type AST Depth and Total Evaluation of Shared Loans in `EnvState.WF` -/

/-! ## 3. Shared-Loan Evaluation Frame (`SharedLoansEvalPreserved`) -/

/-! ## 4. Hole Projection and `EvalHoleOrVal` Coherence Lemmas -/

/-! ## 6. Hole-Update Coherence for `SharedLoansEvalPreserved` and `EnvState.ValCoherent` -/

theorem Hole.uniqueAbsIn_of_update {Ω₁ Ω₂ : State} {h h' : Hole} {w : Val}
    (hupd : Ω₁.update h w = some Ω₂) (huniq : h'.UniqueAbsIn Ω₁) :
    h'.UniqueAbsIn Ω₂ := by
  unfold Hole.UniqueAbsIn at huniq ⊢
  cases habs : h'.absId? with
  | none => trivial
  | some a =>
    simp only [habs] at huniq ⊢
    unfold State.UniqueAbsAt at huniq ⊢
    have hmap := State.abs_map_absId_update hupd
    have hcnt : ∀ xs : List RegionAbs, xs.countP (fun B => B.absId == a) =
        (xs.map RegionAbs.absId).countP (· == a) := fun xs => by
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [List.countP_cons, ih]
    rw [hcnt Ω₂.abs, hmap, ← hcnt Ω₁.abs]; exact huniq

end LeanDev.LLBCSharp
