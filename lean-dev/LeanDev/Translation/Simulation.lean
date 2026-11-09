import LeanDev.Translation.Coincidence
import LeanDev.LLBCSharp.CallFraming.ForwardSimulationHLLC

namespace LeanDev.LLBCSharp

/-- **Framed Theorem 4.1 on Compiled `LeanDev.LLBC.State` (`forward_simulation_llbcSharp_to_llbc_framed_compiled`)**:
    given a caller frame `Ω_f : State` and an order-preserving call-frame substitution
    `sub : IdSubst` (`CallFrameSubst sub Ω_sharp Ω_f`), a concrete `LLBC` state related via
    `StackRel 0 φ` to a well-formed concrete `S_conc` refining `Ω_f ∪ Ω_sharp[sub]`, and a symbolic
    evaluation `SymEvalStmtHLLC (toSymbolicProg prog) prog_hllc Ω_sharp (toSymbolicStmt s) S K e` with
    well-typed, synthesized leaf continuations, the HLLC-tracking forward simulation
    `forward_simulation_hllc_framed` yields a pure `LeanDev.LLBC` evaluation that diverges, panics,
    or terminates in a state refining a branch of `S` (allowing standalone modular simulation of
    functions with reference parameters `&'ρ τ` / `&'ρ mut τ`). -/
theorem forward_simulation_llbcSharp_to_llbc_framed_compiled
    {prog : LeanDev.LLBC.Prog} {prog_hllc : LeanDev.HLLC.Prog}
    {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω_llbc : LeanDev.LLBC.State} {S_conc : EnvState}
    {Ω_f Ω_sharp : State} {sub : IdSubst}
    {s : LeanDev.LLBC.Stmt} {S : List (Outcome × State)}
    {K : List LeanDev.HLLC.Expr} {e : LeanDev.HLLC.Expr} {τ_out : LeanDev.HLLC.Ty}
    (hbc : List.Forall₂ (BorrowChecksHLLC (toSymbolicProg prog) prog_hllc) (toSymbolicProg prog) prog_hllc)
    (hcc : ∀ sv, sv.frame < 0 → φ sv = none)
    (hstack : StackRel 0 φ Ω_llbc S_conc.Ω)
    (hWF : S_conc.WF)
    (hcall : CallFrameSubst sub Ω_sharp Ω_f)
    (hord : sub.OrderPreserving)
    (hnd_f : ∀ id w, Ω_f id = some w → w.isBot = Bool.false → w.hasNoDeadLeaves = Bool.true)
    (hnd_sharp : ∀ id w, Ω_sharp id = some w → w.isBot = Bool.false → w.hasNoDeadLeaves = Bool.true)
    (hrel : StateRel S_conc.Ω (Ω_f.union (Ω_sharp.applySubst sub)))
    (heval : SymEvalStmtHLLC (toSymbolicProg prog) prog_hllc Ω_sharp (toSymbolicStmt s) S K e)
    (hK : ContsWellTyped prog_hllc S K τ_out) (hsynth : ∀ k ∈ K, SynthCont k)
    (n : Nat) :
    LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div ∨
    (∃ Ω₁_llbc, Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc)) ∨
    (∃ r Ω₁_llbc Ω₁_conc Ω₁_sharp,
      r ≠ .panic ∧
      Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₁_llbc) ∧
      StackRel 0 φ Ω₁_llbc Ω₁_conc ∧
      StateRel Ω₁_conc (Ω_f.union (Ω₁_sharp.applySubst sub)) ∧
      (toSymbolicOutcome r, Ω₁_sharp) ∈ S) := by
  have hs : toSymbolicStmt s = (toSymbolicStmt s).renameVars (shiftVar 0) := by
    have h0 : shiftVar 0 = fun x => x := funext shiftVar_zero
    rw [h0, Stmt.renameVars_id]
  obtain ⟨S_fr, hΩ_fr, hrel_env⟩ := hrel.exists_envState_of_wf hWF
  have hsem : S_fr.TypedSemWF prog_hllc :=
    .of_noDeadLeaves (hrel_env.preserves_semWF (.of_isConcrete hstack.isConcrete hWF))
      (hΩ_fr ▸ State.union_applySubst_hasNoDeadLeaves hcall.inj hnd_f hnd_sharp)
  rcases forward_simulation_hllc_framed hbc n hcall hord heval τ_out S_conc S_fr
      ⟨hstack.isConcrete, hWF, fun _ => Iff.rfl, hcall.extBorrow, hΩ_fr, hsem, hrel_env⟩ hK hsynth with
    hdiv | ⟨⟨S₁, hpanic⟩, _⟩ | ⟨r_sharp, S₁, i, hi, _, S₁_fr, hr_np, hri, hdone, hΩ₁_fr, _, hrel₁, _⟩
  · have hdiv_l := (stepEvalStmtEnv_llbcPlus_iff_llbc hstack.isConcrete).mp hdiv
    obtain ⟨res, hsim, heval_llbc⟩ := StepEvalStmtEnv.to_llbc_stack hdiv_l hstack hcc hs
    cases hsim
    simpa only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] using Or.inl heval_llbc
  · have hpanic_l := (stepEvalStmtEnv_llbcPlus_iff_llbc hstack.isConcrete).mp hpanic
    obtain ⟨res, hsim, heval_llbc⟩ := StepEvalStmtEnv.to_llbc_stack hpanic_l hstack hcc hs
    cases hsim with
    | panic hllbc =>
      simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
      exact Or.inr (Or.inl ⟨_, hllbc, heval_llbc⟩)
    | done hr_false _ => exact False.elim (hr_false rfl)
  · have hdone_l := (stepEvalStmtEnv_llbcPlus_iff_llbc hstack.isConcrete).mp hdone
    obtain ⟨res, hsim, heval_llbc⟩ := StepEvalStmtEnv.to_llbc_stack hdone_l hstack hcc hs
    have hmem : (r_sharp, (S[i]'hi).2) ∈ S := by rw [← hri]; exact List.getElem_mem hi
    cases hsim with
    | panic _ => exact False.elim (hr_np rfl)
    | done _ hstack₁ =>
      have hr_np' : ofSymbolicOutcome r_sharp ≠ .panic := by
        cases r_sharp <;> simp [ofSymbolicOutcome] at *
      have hr_round : toSymbolicOutcome (ofSymbolicOutcome r_sharp) = r_sharp :=
        toSymbolicOutcome_ofSymbolicOutcome r_sharp
      simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
      exact Or.inr (Or.inr ⟨ofSymbolicOutcome r_sharp, _, S₁.Ω, (S[i]'hi).2,
        hr_np', hstack₁.is_llbc, heval_llbc, hstack₁, hΩ₁_fr ▸ hrel₁.toStateRel, hr_round.symm ▸ hmem⟩)

end LeanDev.LLBCSharp
