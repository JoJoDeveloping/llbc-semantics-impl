import LeanDev.Translation.Coincidence
import LeanDev.LLBCSharp.CallFraming.ForwardSimulation

namespace LeanDev.LLBCSharp

/-- **Theorem 4.1 on Compiled `LeanDev.LLBC.State` (`forward_simulation_llbcSharp_to_llbc_compiled`)**:
    Given `Ω_llbc.isLLBC`, `StateRel (toSymbolicState Ω_llbc) Ω_sharp`, and
    `SymEvalStmt (toSymbolicProg prog) Ω_sharp (toSymbolicStmt s) S`, for every fuel `n` there exists
    a pure `LeanDev.LLBC` evaluation `LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc`
    that either diverges, panics, or terminates in a state `Ω₁_llbc` refining a branch in `S`. -/
theorem forward_simulation_llbcSharp_to_llbc_compiled
    {prog : LeanDev.LLBC.Prog} {Ω_llbc : LeanDev.LLBC.State} {Ω_sharp : State}
    {s : LeanDev.LLBC.Stmt} {S : List (Outcome × State)}
    (hhyp : SimPreservationHyp (toSymbolicProg prog))
    (hbc : ∀ fd ∈ toSymbolicProg prog, BorrowChecks (toSymbolicProg prog) fd)
    (hLLBC : Ω_llbc.isLLBC)
    (hsingle : Ω_llbc.isSingleFrame)
    (hWF : (toSymbolicState Ω_llbc).WF)
    (hrel : StateRel (toSymbolicState Ω_llbc) Ω_sharp)
    (heval : SymEvalStmt (toSymbolicProg prog) Ω_sharp (toSymbolicStmt s) S)
    (n : Nat) :
    LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div ∨
    (∃ Ω₁_llbc, Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc)) ∨
    (∃ r Ω₁_llbc Ω₁_sharp,
      r ≠ .panic ∧
      Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₁_llbc) ∧
      StateRel (toSymbolicState Ω₁_llbc) Ω₁_sharp ∧
      (toSymbolicOutcome r, Ω₁_sharp) ∈ S) := by
  have hconc : (toSymbolicState Ω_llbc).isConcrete := toSymbolicState_isConcrete Ω_llbc
  rcases forward_simulation_llbcSharp_to_llbc hhyp hbc hconc hWF hrel heval n with
    hdiv | ⟨Ω₁, hpanic⟩ | ⟨r_sharp, Ω₁, Ω₁_sharp, hr_np, hdone, hrel₁, hmem⟩
  · obtain ⟨res, _, _, hdiv_iff, _, _, heval_llbc⟩ := hdiv.to_llbc hLLBC hsingle
    have hres_div : res = .div := hdiv_iff.mp rfl
    subst hres_div
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    exact Or.inl heval_llbc
  · obtain ⟨res, hllbc, _, _, hpanic_ex, _, heval_llbc⟩ := hpanic.to_llbc hLLBC hsingle
    obtain ⟨Ω₁_llbc, hres_panic⟩ := hpanic_ex Ω₁ rfl
    subst hres_panic
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    exact Or.inr (Or.inl ⟨Ω₁_llbc, hllbc .panic Ω₁_llbc rfl, heval_llbc⟩)
  · obtain ⟨res, hllbc, _, _, _, hdone_eq, heval_llbc⟩ := hdone.to_llbc hLLBC hsingle
    have heq := hdone_eq r_sharp Ω₁ hr_np rfl
    cases res with
    | div => simp [toSymbolicStepResult] at heq
    | done r Ω₁_llbc =>
      simp only [toSymbolicStepResult, StepResult.done.injEq] at heq
      obtain ⟨hr_eq, hS_eq⟩ := heq
      subst hr_eq; subst hS_eq
      have hr_np' : r ≠ .panic := fun h => hr_np (by subst h; rfl)
      simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
      exact Or.inr (Or.inr ⟨r, Ω₁_llbc, Ω₁_sharp, hr_np', hllbc r Ω₁_llbc rfl, heval_llbc, hrel₁, hmem⟩)

end LeanDev.LLBCSharp
