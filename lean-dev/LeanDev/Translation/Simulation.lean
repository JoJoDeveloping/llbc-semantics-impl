import LeanDev.Translation.Coincidence
import LeanDev.LLBCSharp.CallFraming.ForwardSimulation

namespace LeanDev.LLBCSharp

/-- **Theorem 4.1 on Compiled `LeanDev.LLBC.State` (`forward_simulation_llbcSharp_to_llbc_compiled`)**:
    Given `StackRel 0 φ_top Ω_llbc Ω_conc`, `Ω_conc.WF`, `StateRel Ω_conc Ω_sharp`, and
    `SymEvalStmt (toSymbolicProg prog) Ω_sharp (toSymbolicStmt s) S`, for every fuel `n` there exists
    a pure `LeanDev.LLBC` evaluation `LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc`
    that either diverges, panics, or terminates in a state `Ω₁_llbc` related via `StackRel 0 φ_top`
    to a concrete `LLBCSharp` state `Ω₁_conc` refining a branch in `S`. -/
theorem forward_simulation_llbcSharp_to_llbc_compiled
    {prog : LeanDev.LLBC.Prog} {Ω_llbc : LeanDev.LLBC.State} {Ω_conc Ω_sharp : State}
    {s : LeanDev.LLBC.Stmt} {S : List (Outcome × State)}
    (hhyp : SimPreservationHyp (toSymbolicProg prog))
    (hbc : ∀ fd ∈ toSymbolicProg prog, BorrowChecks (toSymbolicProg prog) fd)
    (hstack : StackRel 0 φ_top Ω_llbc Ω_conc)
    (hWF : Ω_conc.WF)
    (hrel : StateRel Ω_conc Ω_sharp)
    (heval : SymEvalStmt (toSymbolicProg prog) Ω_sharp (toSymbolicStmt s) S)
    (n : Nat) :
    LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div ∨
    (∃ Ω₁_llbc, Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc)) ∨
    (∃ r Ω₁_llbc Ω₁_conc Ω₁_sharp,
      r ≠ .panic ∧
      Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₁_llbc) ∧
      StackRel 0 φ_top Ω₁_llbc Ω₁_conc ∧
      StateRel Ω₁_conc Ω₁_sharp ∧
      (toSymbolicOutcome r, Ω₁_sharp) ∈ S) := by
  rcases forward_simulation_llbcSharp_to_llbc hhyp hbc hstack.isConcrete hWF hrel heval n with
    hdiv | ⟨Ω₁, hpanic⟩ | ⟨r_sharp, Ω₁, Ω₁_sharp, hr_np, hdone, hrel₁, hmem⟩
  · obtain ⟨res, _, _, hdiv_iff, _, _, heval_llbc⟩ := hdiv.to_llbc hstack
    have hres_div : res = .div := hdiv_iff.mp rfl
    subst hres_div
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    exact Or.inl heval_llbc
  · obtain ⟨res, hllbc, _, _, hpanic_ex, _, heval_llbc⟩ := hpanic.to_llbc hstack
    obtain ⟨Ω₁_llbc, hres_panic⟩ := hpanic_ex Ω₁ rfl
    subst hres_panic
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    exact Or.inr (Or.inl ⟨Ω₁_llbc, hllbc .panic Ω₁_llbc rfl, heval_llbc⟩)
  · obtain ⟨res, hllbc, _, _, _, hdone_ex, heval_llbc⟩ := hdone.to_llbc hstack
    obtain ⟨Ω₁_llbc, hres_done, hstack₁⟩ := hdone_ex r_sharp Ω₁ hr_np rfl
    subst hres_done
    have hr_np' : ofSymbolicOutcome r_sharp ≠ .panic := by
      cases r_sharp <;> simp [ofSymbolicOutcome] at *
    have hr_round : toSymbolicOutcome (ofSymbolicOutcome r_sharp) = r_sharp :=
      toSymbolicOutcome_ofSymbolicOutcome r_sharp
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    exact Or.inr (Or.inr ⟨ofSymbolicOutcome r_sharp, Ω₁_llbc, Ω₁, Ω₁_sharp,
      hr_np', hllbc _ Ω₁_llbc rfl, heval_llbc, hstack₁, hrel₁, hr_round.symm ▸ hmem⟩)

end LeanDev.LLBCSharp
