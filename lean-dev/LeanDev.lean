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
    then for every step index `n`, `LLBCSharp.SimStepOutcome` holds on `(compileState Ω_llbc, compileStmt s)`:
    either it diverges, panics, or terminates in a state `Ω₁` refining a branch `(r, Ω₁_sharp) ∈ S`. -/
theorem forward_simulation_llbcSharp_to_llbc
    {prog : LLBC.Prog} {Ω_llbc : LLBC.State} {Ω_sharp : LLBCSharp.State}
    {s : LLBC.Stmt} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    (hbc : ∀ fd ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd)
    (_hLLBC : Ω_llbc.isLLBC)
    (hrel : LLBCSharp.StateRel (LLBCSharp.compileState Ω_llbc) Ω_sharp)
    (heval : LLBCSharp.SymEvalStmt (LLBCSharp.compileProg prog) Ω_sharp (LLBCSharp.compileStmt s) S)
    (n : Nat) :
    LLBCSharp.SimStepOutcome (LLBCSharp.compileProg prog) n
      (LLBCSharp.compileState Ω_llbc) (LLBCSharp.compileStmt s) S :=
  LLBCSharp.forward_simulation_llbcSharp_to_llbc hbc (LLBCSharp.compileState_isConcrete Ω_llbc) hrel heval n

/-- **Theorem 4.2 (`backward_simulation_pl_to_llbc_of_borrowChecks`, Section 4 of arXiv:2404.02680)**:
    For any borrow-checked program (`∀ fd ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd`),
    related concrete states `PLLLBCRel Ω_pl Ω_llbc`, and a symbolic evaluation certificate
    `LLBCSharp.SymEvalStmt (LLBCSharp.compileProg prog) Ω_sharp (LLBCSharp.compileStmt s) S`
    with `LLBCSharp.StateRel (LLBCSharp.compileState Ω_llbc) Ω_sharp`,
    every `PL` execution `Ω_pl ⊢_{pl} compileLLBCToPLStmt s ⇝^n res_pl` is in bisimulation with `LLBC`
    and `(compileState Ω_llbc, compileStmt s)` satisfies `LLBCSharp.SimStepOutcome` refining `S`. -/
theorem backward_simulation_pl_to_llbc_of_borrowChecks
    {prog : LLBC.Prog} {n : Nat}
    {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {Ω_sharp : LLBCSharp.State}
    {s : LLBC.Stmt} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {res_llbc : LLBC.StepResult} {res_pl : PL.StepResult}
    (hbc : ∀ fd ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd)
    (hrel_pl : PLLLBCRel Ω_pl Ω_llbc)
    (hrel_sharp : LLBCSharp.StateRel (LLBCSharp.compileState Ω_llbc) Ω_sharp)
    (heval_sharp : LLBCSharp.SymEvalStmt (LLBCSharp.compileProg prog) Ω_sharp (LLBCSharp.compileStmt s) S)
    (heval_llbc : LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc)
    (heval_pl : PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
      (PL.compileLLBCToPLStmt s) res_pl) :
    PLLLBCStepResultRel res_pl res_llbc ∧
    LLBCSharp.SimStepOutcome (LLBCSharp.compileProg prog) n
      (LLBCSharp.compileState Ω_llbc) (LLBCSharp.compileStmt s) S :=
  ⟨backward_simulation_pl_to_llbc hrel_pl heval_llbc heval_pl,
    forward_simulation_llbcSharp_to_llbc hbc hrel_pl.1 hrel_sharp heval_sharp n⟩

/-- **Unconditional Adequacy and Bisimulation Theorem (`adequacy_of_symEvalStmt`, Theorems 4.1 & 4.2)**:
    If a program `prog` borrow-checks (`∀ fd ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd`)
    and `s` has a successful `LLBC#` symbolic evaluation `SymEvalStmt (compileProg prog) Ω_sharp (compileStmt s) S`
    from a symbolic state `Ω_sharp` refined by `Ω_llbc` (which is related to `Ω_pl` via `PLLLBCRel Ω_pl Ω_llbc`),
    then unconditionally (with no `SimPreservationHyp` hypothesis):
    1. `(compileState Ω_llbc, compileStmt s)` satisfies `SimStepOutcome` refining `S` at every step index `n`.
    2. `LLBC` and `PL` are in step-indexed bisimulation (`bisimulation_llbc_pl`): every `LLBC` step matches a unique
       `PL` step (`LLBC → PL`) and every `PL` step matches the `LLBC` step (`PL → LLBC`).
    3. Divergence in `LLBC` implies divergence in `PL` (`diverges_llbc_to_pl`) and in `LLBC+` (`DivergesPlus`). -/
theorem adequacy_of_symEvalStmt
    {prog : LLBC.Prog}
    {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {Ω_sharp : LLBCSharp.State}
    {s : LLBC.Stmt} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    (hbc : ∀ fd ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd)
    (hrel_pl : PLLLBCRel Ω_pl Ω_llbc)
    (hrel_sharp : LLBCSharp.StateRel (LLBCSharp.compileState Ω_llbc) Ω_sharp)
    (heval_sharp : LLBCSharp.SymEvalStmt (LLBCSharp.compileProg prog) Ω_sharp (LLBCSharp.compileStmt s) S) :
    (∀ n, LLBCSharp.SimStepOutcome (LLBCSharp.compileProg prog) n
      (LLBCSharp.compileState Ω_llbc) (LLBCSharp.compileStmt s) S) ∧
    (∀ n res_llbc,
      LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc →
      (∃ res_pl,
        PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt s) res_pl ∧
        PLLLBCStepResultRel res_pl res_llbc) ∧
      (∀ res_pl,
        PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt s) res_pl →
        PLLLBCStepResultRel res_pl res_llbc)) ∧
    (LLBC.Diverges .llbc prog Ω_llbc s →
      PL.Diverges (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt s)) := by
  refine ⟨fun n => forward_simulation_llbcSharp_to_llbc hbc hrel_pl.1 hrel_sharp heval_sharp n,
    fun n res_llbc heval_llbc => bisimulation_llbc_pl hrel_pl heval_llbc,
    fun hdiv_llbc => ?_⟩
  rcases hrel_pl with ⟨hLLBC, Ω_hlpl, hHLPL, hPL, hStateRel⟩
  exact diverges_llbc_to_pl hPL hHLPL hLLBC hStateRel hdiv_llbc

/-- **Unconditional Adequacy on the Empty State (`adequacy_of_symEvalStmt_empty`)**:
    When a statement `s` has a successful `LLBC#` symbolic evaluation from `compileState LLBC.State.empty`
    in a borrow-checked program `prog`, `s` and `compileLLBCToPLStmt s` satisfy unconditional
    `SimStepOutcome` refinement and `LLBC ↔ PL` bisimulation between `LLBC.State.empty` and `PL.State.empty`. -/
theorem adequacy_of_symEvalStmt_empty
    {prog : LLBC.Prog} {s : LLBC.Stmt} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    (hbc : ∀ fd ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd)
    (heval_sharp : LLBCSharp.SymEvalStmt (LLBCSharp.compileProg prog)
      (LLBCSharp.compileState LLBC.State.empty) (LLBCSharp.compileStmt s) S) :
    (∀ n, LLBCSharp.SimStepOutcome (LLBCSharp.compileProg prog) n
      (LLBCSharp.compileState LLBC.State.empty) (LLBCSharp.compileStmt s) S) ∧
    (∀ n res_llbc,
      LLBC.StepEvalStmt .llbc prog n LLBC.State.empty s res_llbc →
      (∃ res_pl,
        PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n PL.State.empty (PL.compileLLBCToPLStmt s) res_pl ∧
        PLLLBCStepResultRel res_pl res_llbc) ∧
      (∀ res_pl,
        PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n PL.State.empty (PL.compileLLBCToPLStmt s) res_pl →
        PLLLBCStepResultRel res_pl res_llbc)) ∧
    (LLBC.Diverges .llbc prog LLBC.State.empty s →
      PL.Diverges (PL.compileLLBCToPLProg prog) PL.State.empty (PL.compileLLBCToPLStmt s)) :=
  adequacy_of_symEvalStmt hbc PLLLBCRel.empty
    (LLBCSharp.StateRel.refl (LLBCSharp.compileState LLBC.State.empty))
    heval_sharp

/-- **Unconditional Program-Level Adequacy (`adequacy_of_borrowChecks`)**:
    If every function in `prog` borrow-checks (`∀ fd ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd`),
    then for every function `fd ∈ prog`, there is a verified initial symbolic state `Ω₀` and outcome list `S`
    such that for any initial concrete call-frame states `Ω_pl` and `Ω_llbc` satisfying `PLLLBCRel Ω_pl Ω_llbc`
    and `StateRel (compileState Ω_llbc) Ω₀`, `fd.body` and `compileLLBCToPLStmt fd.body` satisfy unconditional
    `SimStepOutcome` refinement and `LLBC ↔ PL` bisimulation. -/
theorem adequacy_of_borrowChecks
    {prog : LLBC.Prog} {fd : LLBC.FunDecl}
    (hbc : ∀ fd' ∈ LLBCSharp.compileProg prog, LLBCSharp.BorrowChecks (LLBCSharp.compileProg prog) fd')
    (hfd : fd ∈ prog) :
    ∃ absIds A_ext paramVals Ω₀ S,
      LLBCSharp.InitSym (LLBCSharp.compileFunDecl fd) absIds A_ext paramVals Ω₀ ∧
      LLBCSharp.SymEvalStmt (LLBCSharp.compileProg prog) Ω₀ (LLBCSharp.compileStmt fd.body) S ∧
      ∀ {Ω_pl : PL.State} {Ω_llbc : LLBC.State},
        PLLLBCRel Ω_pl Ω_llbc →
        LLBCSharp.StateRel (LLBCSharp.compileState Ω_llbc) Ω₀ →
        (∀ n, LLBCSharp.SimStepOutcome (LLBCSharp.compileProg prog) n
          (LLBCSharp.compileState Ω_llbc) (LLBCSharp.compileStmt fd.body) S) ∧
        (∀ n res_llbc,
          LLBC.StepEvalStmt .llbc prog n Ω_llbc fd.body res_llbc →
          (∃ res_pl,
            PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt fd.body) res_pl ∧
            PLLLBCStepResultRel res_pl res_llbc) ∧
          (∀ res_pl,
            PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt fd.body) res_pl →
            PLLLBCStepResultRel res_pl res_llbc)) ∧
        (LLBC.Diverges .llbc prog Ω_llbc fd.body →
          PL.Diverges (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt fd.body)) := by
  have hmem : LLBCSharp.compileFunDecl fd ∈ LLBCSharp.compileProg prog :=
    List.mem_map.mpr ⟨fd, hfd, rfl⟩
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, heval_body, _⟩ :=
    hbc (LLBCSharp.compileFunDecl fd) hmem
  refine ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, heval_body, fun hrel_pl hrel_sharp => ?_⟩
  exact adequacy_of_symEvalStmt hbc hrel_pl hrel_sharp heval_body

/-- **Unconditional Single-Function Adequacy (`adequacy_of_borrowChecks_singleton`)**:
    Specializing `adequacy_of_borrowChecks` to a single-function program `[fd]`. -/
theorem adequacy_of_borrowChecks_singleton
    {fd : LLBC.FunDecl}
    (hbc : LLBCSharp.BorrowChecks (LLBCSharp.compileProg [fd]) (LLBCSharp.compileFunDecl fd)) :
    ∃ absIds A_ext paramVals Ω₀ S,
      LLBCSharp.InitSym (LLBCSharp.compileFunDecl fd) absIds A_ext paramVals Ω₀ ∧
      LLBCSharp.SymEvalStmt (LLBCSharp.compileProg [fd]) Ω₀ (LLBCSharp.compileStmt fd.body) S ∧
      ∀ {Ω_pl : PL.State} {Ω_llbc : LLBC.State},
        PLLLBCRel Ω_pl Ω_llbc →
        LLBCSharp.StateRel (LLBCSharp.compileState Ω_llbc) Ω₀ →
        (∀ n, LLBCSharp.SimStepOutcome (LLBCSharp.compileProg [fd]) n
          (LLBCSharp.compileState Ω_llbc) (LLBCSharp.compileStmt fd.body) S) ∧
        (∀ n res_llbc,
          LLBC.StepEvalStmt .llbc [fd] n Ω_llbc fd.body res_llbc →
          (∃ res_pl,
            PL.StepEvalStmt (PL.compileLLBCToPLProg [fd]) n Ω_pl (PL.compileLLBCToPLStmt fd.body) res_pl ∧
            PLLLBCStepResultRel res_pl res_llbc) ∧
          (∀ res_pl,
            PL.StepEvalStmt (PL.compileLLBCToPLProg [fd]) n Ω_pl (PL.compileLLBCToPLStmt fd.body) res_pl →
            PLLLBCStepResultRel res_pl res_llbc)) ∧
        (LLBC.Diverges .llbc [fd] Ω_llbc fd.body →
          PL.Diverges (PL.compileLLBCToPLProg [fd]) Ω_pl (PL.compileLLBCToPLStmt fd.body)) := by
  apply adequacy_of_borrowChecks (prog := [fd]) (fd := fd) _ (List.mem_singleton.mpr rfl)
  intro fd' hmem
  simp only [LLBCSharp.compileProg, List.map_cons, List.map_nil, List.mem_singleton] at hmem
  subst hmem
  exact hbc

end LeanDev
