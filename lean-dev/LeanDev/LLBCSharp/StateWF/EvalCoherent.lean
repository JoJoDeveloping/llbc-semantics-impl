/-
  Total Value Evaluation, Shared-Loan Evaluation Frame Lemmas, and Hole/Root Coherence
  Helpers for `EnvState.WF` (`ValCoherent`).
-/
import LeanDev.LLBCSharp.StateWF.BasicBase
import LeanDev.LLBCSharp.StateWF.Counting
import LeanDev.LLBCSharp.Basic.Semantics
namespace LeanDev.LLBCSharp

/-! ## 1. Basic Conversions Between `EvalVal`, `EvalValWithPrev`, and `EvalValDefault` -/

theorem EvalValDefault.of_evalVal_some {Ω : State} {ρ : DataEnv} {v : Val} {dv : DataVal}
    (h : EvalVal Ω ρ v (some dv)) :
    EvalValDefault Ω ρ v (some dv) :=
  EvalValDefaultData.of_evalValData_some h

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
