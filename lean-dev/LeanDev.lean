-- This module serves as the root of the `LeanDev` library.
-- Import modules here that should be built as part of the library.
import LeanDev.LLBC
import LeanDev.Simulations
import LeanDev.PL
import LeanDev.LLBCSharp
import LeanDev.Examples

namespace LeanDev

/-! ## End-to-End State and Step-Result Relations (`LLBC ↔ PL`) -/

/-- Composed state relation between a `PL` state `Ω_pl` and a pure `LLBC` state `Ω_llbc`
    via an intermediate pure `HLPL` state `Ω_hlpl`. -/
def PLLLBCRel (Ω_pl : PL.State) (Ω_llbc : LLBC.State) : Prop :=
  Ω_llbc.isLLBC ∧
  ∃ Ω_hlpl : LLBC.State,
    Ω_hlpl.isHLPL ∧
    PL.PLHLPLRel Ω_pl Ω_hlpl ∧
    LLBC.StateRel Ω_hlpl Ω_llbc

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

/-! ## End-to-End Compilation and Bisimulation (`LLBC ↔ PL` via `compileLLBCToPLStmt`) -/

/-- Unified step-indexed end-to-end forward simulation (`LLBC → PL`) for the composed compiler
    `PL.compileLLBCToPLStmt = PL.compileStmt ∘ LLBC.compileToHLPLStmt`,
    covering both terminating (`.done`) and diverging (`.div`) executions. -/
theorem stepEvalStmt_llbc_to_pl
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_llbc : LLBC.State}
    {s : LLBC.Stmt} {res_llbc : LLBC.StepResult}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (heval : LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc) :
    ∃ res_pl,
      PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt s) res_pl ∧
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

/-- End-to-end unique `PL` execution from an `LLBC` execution certificate. -/
theorem unique_pl_exec_of_llbc
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_llbc : LLBC.State}
    {s : LLBC.Stmt} {res_llbc : LLBC.StepResult}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (heval : LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc) :
    ∃ res_pl,
      PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt s) res_pl ∧
      PLLLBCStepResultRel res_pl res_llbc ∧
      ∀ res_pl', PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt s) res_pl' →
        res_pl' = res_pl := by
  obtain ⟨res_pl, heval_pl, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel heval
  exact ⟨res_pl, heval_pl, hres_rel, fun _ h' => PL.StepEvalStmt.deterministic h' heval_pl⟩

/-- **End-to-End Backward Simulation (`PL → LLBC`)**:
    Because `PL.StepEvalStmt` is deterministic, for any `LLBC` execution `Ω_llbc ⊢_llbc s ⇝^n res_llbc`,
    any `PL` execution `Ω_pl ⊢_pl compileLLBCToPLStmt s ⇝^n res_pl` from a related state `PLLLBCRel Ω_pl Ω_llbc`
    must be related to `res_llbc` via `PLLLBCStepResultRel res_pl res_llbc`. -/
theorem backward_simulation_pl_to_llbc
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_llbc : LLBC.State}
    {s : LLBC.Stmt} {res_llbc : LLBC.StepResult} {res_pl : PL.StepResult}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (heval_llbc : LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc)
    (heval_pl : PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt s) res_pl) :
    PLLLBCStepResultRel res_pl res_llbc := by
  obtain ⟨res_pl₀, _, hres_rel, huniq⟩ := unique_pl_exec_of_llbc hrel heval_llbc
  rw [huniq res_pl heval_pl]
  exact hres_rel

/-- **End-to-End Step-Indexed Bisimulation (`LLBC ↔ PL`)**:
    Given `PLLLBCRel Ω_pl Ω_llbc` and an `LLBC` execution `Ω_llbc ⊢_llbc s ⇝^n res_llbc`,
    `compileLLBCToPLStmt s` both steps in `PL` to a related result (forward simulation) and every
    `PL` step of `compileLLBCToPLStmt s` is related to `res_llbc` (backward simulation). -/
theorem bisimulation_llbc_pl
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_llbc : LLBC.State}
    {s : LLBC.Stmt} {res_llbc : LLBC.StepResult}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (heval_llbc : LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc) :
    (∃ res_pl, PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt s) res_pl ∧
      PLLLBCStepResultRel res_pl res_llbc) ∧
    (∀ res_pl, PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt s) res_pl →
      PLLLBCStepResultRel res_pl res_llbc) :=
  ⟨stepEvalStmt_llbc_to_pl hrel heval_llbc,
    fun _ heval_pl => backward_simulation_pl_to_llbc hrel heval_llbc heval_pl⟩

/-- End-to-end forward simulation from `LLBC` to `PL` (via `HLPL+` and `HLPL`):
    if `PLHLPLRel Ω_pl Ω_hlpl` and `StateRel Ω_hlpl Ω_llbc` (with `Ω_hlpl.isHLPL` and `Ω_llbc.isLLBC`),
    then any terminating `LLBC` evaluation `Ω_llbc ⊢_llbc s ⇝^n (r, Ω'_llbc)` simulates in `PL`
    to a unique terminating `PL` evaluation `Ω_pl ⊢_pl compileLLBCToPLStmt s ⇝^n (compileOutcome r, Ω'_pl)`
    with intermediate `Ω'_hlpl` satisfying `PLHLPLRel Ω'_pl Ω'_hlpl` and `StateRel Ω'_hlpl Ω'_llbc`. -/
theorem forward_simulation_llbc_to_pl
    {prog : LLBC.Prog} {n : Nat} {Ω_pl : PL.State} {Ω_hlpl Ω_llbc Ω'_llbc : LLBC.State}
    {s : LLBC.Stmt} {r : LLBC.Outcome}
    (hPL : PL.PLHLPLRel Ω_pl Ω_hlpl)
    (hHLPL : Ω_hlpl.isHLPL) (hLLBC : Ω_llbc.isLLBC)
    (hrel : LLBC.StateRel Ω_hlpl Ω_llbc)
    (heval : LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω'_llbc)) :
    ∃ Ω'_pl Ω'_hlpl,
      Ω'_hlpl.isHLPL ∧ Ω'_llbc.isLLBC ∧
      PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt s)
        (.done (PL.compileOutcome r) Ω'_pl) ∧
      PL.PLHLPLRel Ω'_pl Ω'_hlpl ∧
      LLBC.StateRel Ω'_hlpl Ω'_llbc := by
  obtain ⟨Ω'_hlpl, hHLPL', hLLBC', heval_hlpl, hrel'⟩ :=
    LLBC.forward_simulation_llbc_to_hlpl hHLPL hLLBC hrel heval
  obtain ⟨Ω'_pl, heval_pl, hPL'⟩ :=
    PL.forward_simulation_hlpl_to_pl hPL heval_hlpl
  exact ⟨Ω'_pl, Ω'_hlpl, hHLPL', hLLBC', heval_pl, hPL', hrel'⟩

/-- End-to-end divergence preservation from `LLBC` to `PL` (via `HLPL+` and `HLPL`):
    if `PLHLPLRel Ω_pl Ω_hlpl` and `StateRel Ω_hlpl Ω_llbc` (with `Ω_hlpl.isHLPL` and `Ω_llbc.isLLBC`),
    and `s` diverges from `Ω_llbc` in `LLBC`, then `PL.compileLLBCToPLStmt s` diverges from `Ω_pl` in `PL`. -/
theorem diverges_llbc_to_pl
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω_hlpl Ω_llbc : LLBC.State} {s : LLBC.Stmt}
    (hPL : PL.PLHLPLRel Ω_pl Ω_hlpl)
    (hHLPL : Ω_hlpl.isHLPL) (hLLBC : Ω_llbc.isLLBC)
    (hrel : LLBC.StateRel Ω_hlpl Ω_llbc)
    (hdiv : LLBC.Diverges .llbc prog Ω_llbc s) :
    PL.Diverges (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt s) := by
  have hdiv_hlpl := LLBC.diverges_llbc_to_hlpl hHLPL hLLBC hrel hdiv
  exact PL.diverges_hlpl_to_pl hPL hdiv_hlpl

/-- **End-to-End Divergence Bisimulation (`LLBC ↔ PL`)**:
    If `PLLLBCRel Ω_pl Ω_llbc` and `(Ω_llbc, s)` is safe (non-stuck) at every fuel `n`,
    then `PL.compileLLBCToPLStmt s` diverges in `PL` if and only if `s` diverges in `LLBC`. -/
theorem diverges_bisim_llbc_pl
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {s : LLBC.Stmt}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (hsafe : ∀ n, ∃ res_llbc, LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc) :
    PL.Diverges (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt s) ↔
      LLBC.Diverges .llbc prog Ω_llbc s := by
  refine ⟨fun hdiv_pl n => ?_, fun hdiv_llbc => ?_⟩
  · obtain ⟨res_llbc, heval_llbc⟩ := hsafe n
    have hres := backward_simulation_pl_to_llbc hrel heval_llbc (hdiv_pl n)
    cases hres with
    | div => exact heval_llbc
  · rcases hrel with ⟨hLLBC, Ω_hlpl, hHLPL, hPL, hStateRel⟩
    exact diverges_llbc_to_pl hPL hHLPL hLLBC hStateRel hdiv_llbc

/-- Full chain from `LLBCSharp` (`.llbcPlus` / `.llbc`) through `LeanDev.LLBC` and `HLPL` to `PL`
    on concrete states: any evaluation in `LLBCSharp` on a compiled `LLBC` state and statement
    induces a deterministic, non-stuck `PL` execution on the compiled `PL` statement. -/
theorem forward_simulation_llbcSharp_to_pl_empty
    {prog : LLBC.Prog} {n : Nat} {Ω'_llbc : LLBC.State} {s : LLBC.Stmt} {r : LLBC.Outcome}
    (hΩ'_llbc : Ω'_llbc.isLLBC)
    (heval_sharp : LLBCSharp.StepEvalStmt .llbcPlus (LLBCSharp.compileProg prog) n
      (LLBCSharp.compileState LLBC.State.empty)
      (LLBCSharp.compileStmt s)
      (.done (LLBCSharp.compileOutcome r) (LLBCSharp.compileState Ω'_llbc))) :
    ∃ Ω'_hlpl Ω'_pl,
      PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n PL.State.empty (PL.compileLLBCToPLStmt s)
        (.done (PL.compileOutcome r) Ω'_pl) ∧
      PL.PLHLPLRel Ω'_pl Ω'_hlpl ∧
      LLBC.StateRel Ω'_hlpl Ω'_llbc := by
  have hempty_llbc : LLBC.State.empty.isLLBC := fun _ _ h => by simp [LLBC.State.empty] at h
  have hempty_hlpl : LLBC.State.empty.isHLPL := fun _ _ h => by simp [LLBC.State.empty] at h
  have heval_llbc :=
    (LLBCSharp.stepEvalStmt_llbcPlus_done_compile_iff hempty_llbc hΩ'_llbc).mp heval_sharp
  obtain ⟨Ω'_pl, Ω'_hlpl, _, _, heval_pl, hPL', hrel'⟩ :=
    forward_simulation_llbc_to_pl PL.PLHLPLRel.empty hempty_hlpl hempty_llbc
      (.refl LLBC.State.empty) heval_llbc
  exact ⟨Ω'_hlpl, Ω'_pl, heval_pl, hPL', hrel'⟩

/-- End-to-end divergence preservation from `LLBCSharp` (`.llbcPlus`) to `PL` on the empty state. -/
theorem diverges_llbcSharp_to_pl_empty
    {prog : LLBC.Prog} {s : LLBC.Stmt}
    (hdiv_sharp : LLBCSharp.Diverges .llbcPlus (LLBCSharp.compileProg prog)
      (LLBCSharp.compileState LLBC.State.empty)
      (LLBCSharp.compileStmt s)) :
    PL.Diverges (PL.compileLLBCToPLProg prog) PL.State.empty (PL.compileLLBCToPLStmt s) := by
  have hempty_llbc : LLBC.State.empty.isLLBC := fun _ _ h => by simp [LLBC.State.empty] at h
  have hempty_hlpl : LLBC.State.empty.isHLPL := fun _ _ h => by simp [LLBC.State.empty] at h
  have hdiv_llbc := (LLBCSharp.diverges_llbcPlus_compile_iff hempty_llbc).mp hdiv_sharp
  exact diverges_llbc_to_pl PL.PLHLPLRel.empty hempty_hlpl hempty_llbc
    (.refl LLBC.State.empty) hdiv_llbc

/-! ## End-to-End Symbolic Borrow-Checking Soundness (`BorrowChecks` → `LLBC# → LLBC ↔ PL`, Theorems 4.1 & 4.2) -/

/-- **Theorem 4.1 (`forward_simulation_llbcSharp_to_llbc`, Section 4 of arXiv:2404.02680)**:
    For any borrow-checked program (`∀ fd ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd`),
    if `Ω_llbc.isLLBC`, `LLBCSharp.StateRel (LLBCSharp.compileState Ω_llbc) Ω_sharp`, and
    `LLBCSharp.SymEvalStmt (LLBCSharp.compileProg prog) Ω_sharp (LLBCSharp.compileStmt s) S`,
    then for every step index `n`, `Ω_llbc ⊢_{llbc} s` either diverges, panics, or terminates
    in a state `Ω₁_llbc` refining a branch `(compileOutcome r, Ω₁_sharp) ∈ S`. -/
theorem forward_simulation_llbcSharp_to_llbc
    {prog : LLBC.Prog} {Ω_llbc : LLBC.State} {Ω_sharp : LLBCSharp.State}
    {s : LLBC.Stmt} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    (hhyp : LLBCSharp.SimPreservationHyp (LLBCSharp.compileProg prog))
    (hbc : ∀ fd ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd)
    (hLLBC : Ω_llbc.isLLBC)
    (hrel : LLBCSharp.StateRel (LLBCSharp.compileState Ω_llbc) Ω_sharp)
    (heval : LLBCSharp.SymEvalStmt (LLBCSharp.compileProg prog) Ω_sharp (LLBCSharp.compileStmt s) S)
    (n : Nat) :
    LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div ∨
    (∃ Ω₁_llbc, Ω₁_llbc.isLLBC ∧
      LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc)) ∨
    (∃ r Ω₁_llbc Ω₁_sharp,
      r ≠ .panic ∧
      Ω₁_llbc.isLLBC ∧
      LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₁_llbc) ∧
      LLBCSharp.StateRel (LLBCSharp.compileState Ω₁_llbc) Ω₁_sharp ∧
      (LLBCSharp.compileOutcome r, Ω₁_sharp) ∈ S) :=
  LLBCSharp.forward_simulation_llbcSharp_to_llbc_compiled hhyp hbc hLLBC hrel heval n

/-- **Theorem 4.2 (`backward_simulation_pl_to_llbc_of_borrowChecks`, Section 4 of arXiv:2404.02680)**:
    For any borrow-checked program (`∀ fd ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd`),
    related concrete states `PLLLBCRel Ω_pl Ω_llbc`, and a symbolic evaluation certificate
    `LLBCSharp.SymEvalStmt (LLBCSharp.compileProg prog) Ω_sharp (LLBCSharp.compileStmt s) S`
    with `LLBCSharp.StateRel (LLBCSharp.compileState Ω_llbc) Ω_sharp`,
    every `PL` execution `Ω_pl ⊢_{pl} compileLLBCToPLStmt s ⇝^n res_pl` is safe and refines
    both `LLBC` and `LLBC#`. -/
theorem backward_simulation_pl_to_llbc_of_borrowChecks
    {prog : LLBC.Prog} {n : Nat}
    {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {Ω_sharp : LLBCSharp.State}
    {s : LLBC.Stmt} {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {res_pl : PL.StepResult}
    (hhyp : LLBCSharp.SimPreservationHyp (LLBCSharp.compileProg prog))
    (hbc : ∀ fd ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd)
    (hrel_pl : PLLLBCRel Ω_pl Ω_llbc)
    (hrel_sharp : LLBCSharp.StateRel (LLBCSharp.compileState Ω_llbc) Ω_sharp)
    (heval_sharp : LLBCSharp.SymEvalStmt (LLBCSharp.compileProg prog) Ω_sharp (LLBCSharp.compileStmt s) S)
    (heval_pl : PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
      (PL.compileLLBCToPLStmt s) res_pl) :
    (res_pl = .div ∧ LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div) ∨
    (∃ Ω₁_pl Ω₁_llbc,
      res_pl = .done .panic Ω₁_pl ∧
      PLLLBCRel Ω₁_pl Ω₁_llbc ∧
      LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc)) ∨
    (∃ r Ω₁_pl Ω₁_llbc Ω₁_sharp,
      r ≠ .panic ∧
      res_pl = .done (PL.compileOutcome r) Ω₁_pl ∧
      PLLLBCRel Ω₁_pl Ω₁_llbc ∧
      LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₁_llbc) ∧
      LLBCSharp.StateRel (LLBCSharp.compileState Ω₁_llbc) Ω₁_sharp ∧
      (LLBCSharp.compileOutcome r, Ω₁_sharp) ∈ S) :=
  LLBCSharp.backward_simulation_pl_to_llbc_of_borrowChecks
    hhyp hbc hrel_pl hrel_sharp heval_sharp heval_pl

end LeanDev
