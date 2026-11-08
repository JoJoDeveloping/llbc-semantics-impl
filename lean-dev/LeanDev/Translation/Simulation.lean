import LeanDev.Translation.Coincidence
import LeanDev.LLBCSharp.CallFraming.ForwardSimulation

namespace LeanDev.LLBCSharp

private theorem empty_not_contains {P : Val → Bool} {Q : RegionAbs → Bool} :
    ¬ ((∃ id v, State.empty id = some v ∧ P v = true) ∨ (∃ A ∈ State.empty.abs, Q A = true)) := by
  rintro (⟨id, _, hg, _⟩ | ⟨_, hm, _⟩)
  · rw [State.empty_apply] at hg; cases hg
  · simp [State.empty] at hm

theorem CallFrameSubst.idSubst_empty (Ω_init : State) :
    CallFrameSubst IdSubst.idSubst Ω_init State.empty where
  inj := IdSubst.Injective.idSubst
  var_eq := rfl
  freshSym _ := empty_not_contains
  freshAbsId _ := by rintro ⟨_, hm, _⟩; simp [State.empty] at hm
  freshUnnamed _ := rfl
  disj_var _ := .inl rfl
  extBorrow _ hnf := False.elim (hnf empty_not_contains)
  noLoanShr_f_of_borrowMut _ _ := empty_not_contains
  noLoanMut_f_of_borrowShrRes _ _ := empty_not_contains
  noBorrowMut_f _ _ := empty_not_contains
  noBorrowShrRes_f_of_borrowMut _ _ := empty_not_contains

/-- **Framed Theorem 4.1 on Compiled `LeanDev.LLBC.State` (`forward_simulation_llbcSharp_to_llbc_framed_compiled`)**:
    Generalizes `forward_simulation_llbcSharp_to_llbc_compiled` with a caller frame `Ω_f : State`
    and call-frame substitution `sub : IdSubst` (`CallFrameSubst sub Ω_sharp Ω_f`), allowing
    standalone modular simulation of functions with reference parameters (`&'ρ τ` / `&'ρ mut τ`). -/
theorem forward_simulation_llbcSharp_to_llbc_framed_compiled
    {prog : LeanDev.LLBC.Prog} {prog_hllc : LeanDev.HLLC.Prog}
    {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω_llbc : LeanDev.LLBC.State} {S_conc : EnvState}
    {Ω_f Ω_sharp : State} {sub : IdSubst}
    {s : LeanDev.LLBC.Stmt} {S : List (Outcome × State)}
    {K : List LeanDev.HLLC.Expr} {e : LeanDev.HLLC.Expr}
    (hbc : ∀ fd ∈ toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc,
      BorrowChecksHLLC (toSymbolicProg prog) prog_hllc fd fd_hllc)
    (hcc : ∀ sv, sv.frame < 0 → φ sv = none)
    (hstack : StackRel 0 φ Ω_llbc S_conc.Ω)
    (hWF : S_conc.WF)
    (hcall : CallFrameSubst sub Ω_sharp Ω_f)
    (hrel : StateRel S_conc.Ω (Ω_f.union (Ω_sharp.applySubst sub)))
    (heval : SymEvalStmtHLLC (toSymbolicProg prog) prog_hllc Ω_sharp (toSymbolicStmt s) S K e)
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
  rcases forward_simulation_framed hbc n hstack.isConcrete hWF
      hcall (fun _ => Iff.rfl) hcall.extBorrow ⟨S_fr, hΩ_fr, hrel_env⟩ heval with
    hdiv | ⟨S₁, hpanic⟩ | ⟨r_sharp, S₁, Ω₁_sharp, hr_np, hmem, hdone, ⟨S₁_fr, hΩ₁_fr, hrel₁⟩⟩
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
    cases hsim with
    | panic _ => exact False.elim (hr_np rfl)
    | done _ hstack₁ =>
      have hr_np' : ofSymbolicOutcome r_sharp ≠ .panic := by
        cases r_sharp <;> simp [ofSymbolicOutcome] at *
      have hr_round : toSymbolicOutcome (ofSymbolicOutcome r_sharp) = r_sharp :=
        toSymbolicOutcome_ofSymbolicOutcome r_sharp
      simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
      exact Or.inr (Or.inr ⟨ofSymbolicOutcome r_sharp, _, S₁.Ω, Ω₁_sharp,
        hr_np', hstack₁.is_llbc, heval_llbc, hstack₁, hΩ₁_fr ▸ hrel₁.toStateRel, hr_round.symm ▸ hmem⟩)

/-- **Theorem 4.1 on Compiled `LeanDev.LLBC.State` (`forward_simulation_llbcSharp_to_llbc_compiled`)**:
    Given `StackRel 0 φ_top Ω_llbc S_conc.Ω`, `S_conc.WF`, `StateRel S_conc.Ω Ω_sharp`, and
    `SymEvalStmtHLLC (toSymbolicProg prog) prog_hllc Ω_sharp (toSymbolicStmt s) S K e`, for every
    fuel `n` there exists a pure `LeanDev.LLBC` evaluation
    `LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc` that either diverges, panics, or
    terminates in a state `Ω₁_llbc` related via `StackRel 0 φ_top` to a concrete `LLBCSharp` state
    `Ω₁_conc` refining a branch in `S`. -/
theorem forward_simulation_llbcSharp_to_llbc_compiled
    {prog : LeanDev.LLBC.Prog} {prog_hllc : LeanDev.HLLC.Prog}
    {Ω_llbc : LeanDev.LLBC.State} {S_conc : EnvState} {Ω_sharp : State}
    {s : LeanDev.LLBC.Stmt} {S : List (Outcome × State)}
    {K : List LeanDev.HLLC.Expr} {e : LeanDev.HLLC.Expr}
    (hbc : ∀ fd ∈ toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc,
      BorrowChecksHLLC (toSymbolicProg prog) prog_hllc fd fd_hllc)
    (hstack : StackRel 0 φ_top Ω_llbc S_conc.Ω)
    (hWF : S_conc.WF)
    (hrel : StateRel S_conc.Ω Ω_sharp)
    (heval : SymEvalStmtHLLC (toSymbolicProg prog) prog_hllc Ω_sharp (toSymbolicStmt s) S K e)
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
  rcases forward_simulation_llbcSharp_to_llbc hbc hstack.isConcrete hWF hrel heval n with
    hdiv | ⟨S₁, hpanic⟩ | ⟨r_sharp, S₁, Ω₁_sharp, hr_np, hdone, hrel₁, hmem⟩
  · obtain ⟨res, _, _, hdiv_iff, _, _, heval_llbc⟩ := hdiv.to_llbc hstack
    have hres_div : res = .div := hdiv_iff.mp rfl
    subst hres_div
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    exact Or.inl heval_llbc
  · obtain ⟨res, hllbc, _, _, hpanic_ex, _, heval_llbc⟩ := hpanic.to_llbc hstack
    obtain ⟨Ω₁_llbc, hres_panic⟩ := hpanic_ex S₁ rfl
    subst hres_panic
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    exact Or.inr (Or.inl ⟨Ω₁_llbc, hllbc .panic Ω₁_llbc rfl, heval_llbc⟩)
  · obtain ⟨res, hllbc, _, _, _, hdone_ex, heval_llbc⟩ := hdone.to_llbc hstack
    obtain ⟨Ω₁_llbc, hres_done, hstack₁⟩ := hdone_ex r_sharp S₁ hr_np rfl
    subst hres_done
    have hr_np' : ofSymbolicOutcome r_sharp ≠ .panic := by
      cases r_sharp <;> simp [ofSymbolicOutcome] at *
    have hr_round : toSymbolicOutcome (ofSymbolicOutcome r_sharp) = r_sharp :=
      toSymbolicOutcome_ofSymbolicOutcome r_sharp
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    exact Or.inr (Or.inr ⟨ofSymbolicOutcome r_sharp, Ω₁_llbc, S₁.Ω, Ω₁_sharp,
      hr_np', hllbc _ Ω₁_llbc rfl, heval_llbc, hstack₁, hrel₁, hr_round.symm ▸ hmem⟩)

end LeanDev.LLBCSharp
