/-
  Adequacy of `LLBC` with Respect to `PL` (End-to-End `PL ↔ LLBC` Bisimulation).

  This module states and proves the adequacy of the `LLBC` semantics with respect to the
  low-level pointer language `PL`, by composing:
  1. The `LLBC → HLPL` simulation (`LeanDev.LLBC.stepEvalStmt_llbc_to_hlpl`), and
  2. The `HLPL ↔ PL` simulation (`LeanDev.PL.stepEvalStmt_hlpl_to_pl`), together with
  3. Determinism of `PL` (`LeanDev.PL.StepEvalStmt.deterministic`).

  Notice that adequacy is purely a semantic bisimulation between `PL` and `LLBC` and is
  completely independent of symbolic borrow checking (`LLBC#`).
-/
import LeanDev.LLBC
import LeanDev.Simulations
import LeanDev.PL

namespace LeanDev

/-! ## 1. Composed `PL ↔ LLBC` State and Step-Result Relations -/

/-- Composed state relation between a `PL` state `Ω_pl` and a pure `LLBC` state `Ω_llbc`
    via an intermediate pure `HLPL` state `Ω_hlpl`. -/
def PLLLBCRel (Ω_pl : PL.State) (Ω_llbc : LLBC.State) : Prop :=
  Ω_llbc.isLLBC ∧
  ∃ Ω_hlpl : LLBC.State,
    Ω_hlpl.isHLPL ∧
    PL.PLHLPLRel Ω_pl Ω_hlpl ∧
    LLBC.StateRel Ω_hlpl Ω_llbc

/-- The empty `PL` state and the empty `LLBC` state are related by `PLLLBCRel`. -/
theorem PLLLBCRel.empty : PLLLBCRel PL.State.empty LLBC.State.empty := by
  have hempty_llbc : LLBC.State.empty.isLLBC := fun _ _ h => by simp [LLBC.State.empty] at h
  have hempty_hlpl : LLBC.State.empty.isHLPL := fun _ _ h => by simp [LLBC.State.empty] at h
  exact ⟨hempty_llbc, LLBC.State.empty, hempty_hlpl, PL.PLHLPLRel.empty, .refl LLBC.State.empty⟩

/-- Composed step-result relation between `PL.StepResult` and `LLBC.StepResult`. -/
inductive PLLLBCStepResultRel : PL.StepResult → LLBC.StepResult → Prop where
  | div : PLLLBCStepResultRel .div .div
  | done (r : LLBC.Outcome) {Ω_pl : PL.State} {Ω_llbc : LLBC.State} :
      PLLLBCRel Ω_pl Ω_llbc →
      PLLLBCStepResultRel (.done (PL.compileOutcome r) Ω_pl) (.done r Ω_llbc)

/-! ## 2. Forward Simulation, Backward Simulation, and Bisimulation (`PL ↔ LLBC`) -/

/-- Step-indexed forward simulation from `LLBC` to `PL` across `PLLLBCRel`:
    every `n`-step `LLBC` evaluation of `s` is matched by an `n`-step `PL` evaluation
    of the compiled statement `compileLLBCToPLStmt s` with a related result. -/
theorem stepEvalStmt_llbc_to_pl
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_llbc : LLBC.State}
    {s : LLBC.Stmt} {res_llbc : LLBC.StepResult}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (heval : LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc) :
    ∃ res_pl,
      PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
        (PL.compileLLBCToPLStmt s) res_pl ∧
      PLLLBCStepResultRel res_pl res_llbc := by
  rcases hrel with ⟨hLLBC, Ω_hlpl, hHLPL, hPL, hStateRel⟩
  obtain ⟨hdone_r, res_hlpl, hdone_l, heval_hlpl, hrel_hlpl⟩ :=
    LLBC.stepEvalStmt_llbc_to_hlpl hHLPL hLLBC hStateRel heval
  obtain ⟨res_pl, heval_pl, hrel_pl⟩ :=
    PL.stepEvalStmt_hlpl_to_pl hPL heval_hlpl
  refine ⟨res_pl, heval_pl, ?_⟩
  cases hrel_hlpl with
  | div =>
    cases hrel_pl with
    | div => exact .div
  | @done r Ω'_hlpl Ω'_llbc hStateRel' =>
    cases hrel_pl with
    | @done _ Ω'_pl _ hPL' =>
      exact .done r ⟨hdone_r r Ω'_llbc rfl, Ω'_hlpl, hdone_l r Ω'_hlpl rfl, hPL', hStateRel'⟩

/-- Step-indexed backward simulation from `PL` to `LLBC` across `PLLLBCRel`:
    whenever `s` evaluates in `LLBC` to `res_llbc`, any `PL` evaluation of the compiled
    statement `compileLLBCToPLStmt s` from a related state produces a result `res_pl`
    related to `res_llbc` by `PLLLBCStepResultRel`. -/
theorem backward_simulation_pl_to_llbc
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_llbc : LLBC.State}
    {s : LLBC.Stmt} {res_llbc : LLBC.StepResult} {res_pl : PL.StepResult}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (heval_llbc : LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc)
    (heval_pl : PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
      (PL.compileLLBCToPLStmt s) res_pl) :
    PLLLBCStepResultRel res_pl res_llbc := by
  obtain ⟨res_pl₀, heval_pl₀, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel heval_llbc
  rw [PL.StepEvalStmt.deterministic heval_pl heval_pl₀]
  exact hres_rel

/-- Step-indexed bisimulation between `LLBC` and `PL` across `PLLLBCRel`:
    every `LLBC` execution has a matching `PL` execution (existence / forward simulation)
    and every `PL` execution matches the `LLBC` execution (uniqueness / backward simulation). -/
theorem bisimulation_llbc_pl
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_llbc : LLBC.State}
    {s : LLBC.Stmt} {res_llbc : LLBC.StepResult}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (heval_llbc : LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc) :
    (∃ res_pl,
      PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
        (PL.compileLLBCToPLStmt s) res_pl ∧
      PLLLBCStepResultRel res_pl res_llbc) ∧
    (∀ res_pl,
      PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
        (PL.compileLLBCToPLStmt s) res_pl →
      PLLLBCStepResultRel res_pl res_llbc) :=
  ⟨stepEvalStmt_llbc_to_pl hrel heval_llbc,
    fun _ heval_pl => backward_simulation_pl_to_llbc hrel heval_llbc heval_pl⟩

/-- Terminating forward simulation from `LLBC` to `PL`. -/
theorem forward_simulation_llbc_to_pl
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_llbc Ω'_llbc : LLBC.State}
    {s : LLBC.Stmt} {r : LLBC.Outcome}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (heval : LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω'_llbc)) :
    ∃ Ω'_pl,
      PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
        (PL.compileLLBCToPLStmt s) (.done (PL.compileOutcome r) Ω'_pl) ∧
      PLLLBCRel Ω'_pl Ω'_llbc := by
  obtain ⟨res_pl, heval_pl, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel heval
  cases hres_rel with
  | done _ hrel' => exact ⟨_, heval_pl, hrel'⟩

/-- Divergence preservation from `LLBC` to `PL`. -/
theorem diverges_llbc_to_pl
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {s : LLBC.Stmt}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (hdiv : LLBC.Diverges .llbc prog Ω_llbc s) :
    PL.Diverges (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt s) := by
  intro n
  obtain ⟨res_pl, heval_pl, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel (hdiv n)
  cases hres_rel with
  | div => exact heval_pl

/-! ## 3. Statement, Function, and Program Adequacy (`PL ↔ LLBC` Bisimulation) -/

/-- Statement adequacy: for any related initial states `Ω_pl` and `Ω_llbc`,
    every `LLBC` execution of `s` in `prog` bisimulates with `PL` execution of
    `compileLLBCToPLStmt s` in `compileLLBCToPLProg prog`. -/
def StmtAdequate (prog : LLBC.Prog) (s : LLBC.Stmt) : Prop :=
  ∀ {Ω_pl : PL.State} {Ω_llbc : LLBC.State},
    PLLLBCRel Ω_pl Ω_llbc →
    ∀ n res_llbc,
      LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc →
      (∃ res_pl,
        PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
          (PL.compileLLBCToPLStmt s) res_pl ∧
        PLLLBCStepResultRel res_pl res_llbc) ∧
      (∀ res_pl,
        PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
          (PL.compileLLBCToPLStmt s) res_pl →
        PLLLBCStepResultRel res_pl res_llbc)

/-- Function adequacy: the body of `fd` is adequate in `prog`. -/
def FunAdequate (prog : LLBC.Prog) (fd : LLBC.FunDecl) : Prop :=
  StmtAdequate prog fd.body

/-- Program adequacy: every function declaration in `prog` is adequate (`PL ↔ LLBC` bisimulation). -/
def ProgAdequate (prog : LLBC.Prog) : Prop :=
  ∀ fd ∈ prog, FunAdequate prog fd

/-- Every `LLBC` statement is adequate with respect to `PL`. -/
theorem stmtAdequate (prog : LLBC.Prog) (s : LLBC.Stmt) : StmtAdequate prog s :=
  fun hrel _ _ heval => bisimulation_llbc_pl hrel heval

/-- Every `LLBC` function declaration is adequate with respect to `PL`. -/
theorem funAdequate (prog : LLBC.Prog) (fd : LLBC.FunDecl) : FunAdequate prog fd :=
  stmtAdequate prog fd.body

/-- Main Adequacy Theorem: every `LLBC` program bisimulates with its compiled `PL` program. -/
theorem progAdequate (prog : LLBC.Prog) : ProgAdequate prog :=
  fun fd _ => funAdequate prog fd

end LeanDev
