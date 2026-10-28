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
import LeanDev.LLBCSharp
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

/-- **Theorem 4.2 (`backward_simulation_pl_to_llbc_of_borrowChecks`, Section 4 of arXiv:2404.02680)**:
    Given a borrow-checked program `LLBCSharp.toSymbolicProg prog`, related concrete states
    `PLLLBCRel Ω_pl Ω_llbc`, and a symbolic evaluation certificate
    `LLBCSharp.SymEvalStmt (LLBCSharp.toSymbolicProg prog) Ω_sharp (LLBCSharp.toSymbolicStmt s) S`
    from `LLBCSharp.StateRel (LLBCSharp.toSymbolicState Ω_llbc) Ω_sharp`,
    any `PL` execution `Ω_pl ⊢_{pl} compileLLBCToPLStmt s ⇝^n res_pl` is safe and corresponds to
    an `LLBC` execution `Ω_llbc ⊢_{llbc} s ⇝^n res_llbc` satisfying `PLLLBCStepResultRel res_pl res_llbc`. -/
theorem backward_simulation_pl_to_llbc_of_borrowChecks
    {prog : LLBC.Prog} {n : Nat}
    {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {Ω_sharp : LLBCSharp.State}
    {s : LLBC.Stmt} {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {res_pl : PL.StepResult}
    (hhyp : LLBCSharp.SimPreservationHyp (LLBCSharp.toSymbolicProg prog))
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, LLBCSharp.BorrowChecks (LLBCSharp.toSymbolicProg prog) fd)
    (hrel_pl : PLLLBCRel Ω_pl Ω_llbc)
    (hrel_sharp : LLBCSharp.StateRel (LLBCSharp.toSymbolicState Ω_llbc) Ω_sharp)
    (heval_sharp : LLBCSharp.SymEvalStmt (LLBCSharp.toSymbolicProg prog) Ω_sharp (LLBCSharp.toSymbolicStmt s) S)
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
      LLBCSharp.StateRel (LLBCSharp.toSymbolicState Ω₁_llbc) Ω₁_sharp ∧
      (LLBCSharp.toSymbolicOutcome r, Ω₁_sharp) ∈ S) := by
  rcases LLBCSharp.forward_simulation_llbcSharp_to_llbc_compiled hhyp hbc hrel_pl.1 hrel_sharp heval_sharp n with
    hdiv_llbc | ⟨Ω₁_llbc, _, hpanic_llbc⟩ | ⟨r, Ω₁_llbc, Ω₁_sharp, hr_np, _, hdone_llbc, hrel₁_sharp, hmem⟩
  · obtain ⟨res_pl₀, heval_pl₀, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel_pl hdiv_llbc
    have heq := PL.StepEvalStmt.deterministic heval_pl heval_pl₀
    subst heq
    cases hres_rel with
    | div => exact Or.inl ⟨rfl, hdiv_llbc⟩
  · obtain ⟨res_pl₀, heval_pl₀, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel_pl hpanic_llbc
    have heq := PL.StepEvalStmt.deterministic heval_pl heval_pl₀
    subst heq
    cases hres_rel with
    | @done _ Ω₁_pl _ hrel₁_pl =>
      exact Or.inr (Or.inl ⟨Ω₁_pl, Ω₁_llbc, rfl, hrel₁_pl, hpanic_llbc⟩)
  · obtain ⟨res_pl₀, heval_pl₀, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel_pl hdone_llbc
    have heq := PL.StepEvalStmt.deterministic heval_pl heval_pl₀
    subst heq
    cases hres_rel with
    | @done _ Ω₁_pl _ hrel₁_pl =>
      exact Or.inr (Or.inr ⟨r, Ω₁_pl, Ω₁_llbc, Ω₁_sharp, hr_np, rfl, hrel₁_pl, hdone_llbc, hrel₁_sharp, hmem⟩)

/-! ## 3. Statement, Function, and Program Adequacy & Safety (Theorems 4.1 & 4.2) -/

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

/-- **Function-level semantic safety (`FunSafe`)** (Theorems 4.1 & 4.2 of arXiv:2404.02680):
    A function `fd ∈ prog` is semantically safe if for its initial symbolic input state `Ω₀`
    (`LLBCSharp.InitSym`), every well-typed concrete input state (`PLLLBCRel Ω_pl Ω_llbc` and
    `LLBCSharp.StateRel (LLBCSharp.toSymbolicState Ω_llbc) Ω₀`, under
    `LLBCSharp.SimPreservationHyp (LLBCSharp.toSymbolicProg prog)`):
    - **LLBC Safety & Output Signature Refinement (Theorem 4.1)**: for every fuel bound `n`,
      concrete `LLBC` evaluation of `fd.body` from `Ω_llbc` either diverges (`.div`), panics (`.done .panic _`),
      or terminates normally with `.ret` (`LLBC.StepEvalStmt .llbc prog n Ω_llbc fd.body (.done .ret Ω₁_llbc)`)
      in a concrete `LLBC` state `Ω₁_llbc` that refines a target `FinalSym` output state `Ω₁`;
    - **PL Backward Simulation & Safety (Theorem 4.2)**: for every fuel bound `n` and `PL` result `res_pl`,
      if `PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt fd.body) res_pl`,
      then either both `PL` and `LLBC` diverge, both panic in `PLLLBCRel`-related states, or both
      return `.ret` in `PLLLBCRel`-related states `Ω₁_pl` and `Ω₁_llbc` where `Ω₁_llbc` refines a
      target `FinalSym` output state `Ω₁`. -/
def FunSafe (prog : LLBC.Prog) (fd : LLBC.FunDecl) : Prop :=
  let fd_sym := LLBCSharp.toSymbolicFunDecl fd
  let prog_sym := LLBCSharp.toSymbolicProg prog
  ∃ (absIds : List LLBCSharp.AbsId) (A_ext : LLBCSharp.RegionVar → List LLBCSharp.Val)
    (paramVals : List LLBCSharp.Val) (Ω₀ : LLBCSharp.State),
    LLBCSharp.InitSym fd_sym absIds A_ext paramVals Ω₀ ∧
    (∀ (_hhyp : LLBCSharp.SimPreservationHyp prog_sym)
       {Ω_pl : PL.State} {Ω_llbc : LLBC.State},
      PLLLBCRel Ω_pl Ω_llbc →
      LLBCSharp.StateRel (LLBCSharp.toSymbolicState Ω_llbc) Ω₀ →
      (∀ n : Nat,
        LLBC.StepEvalStmt .llbc prog n Ω_llbc fd.body .div ∨
        (∃ Ω₁_llbc, Ω₁_llbc.isLLBC ∧
          LLBC.StepEvalStmt .llbc prog n Ω_llbc fd.body (.done .panic Ω₁_llbc)) ∨
        (∃ Ω₁_llbc Ω₁_sharp Ω₁,
          Ω₁_llbc.isLLBC ∧
          LLBC.StepEvalStmt .llbc prog n Ω_llbc fd.body (.done .ret Ω₁_llbc) ∧
          LLBCSharp.StateRel (LLBCSharp.toSymbolicState Ω₁_llbc) Ω₁_sharp ∧
          LLBCSharp.StateRel Ω₁_sharp Ω₁ ∧
          LLBCSharp.FinalSym fd_sym absIds A_ext Ω₀ Ω₁_sharp Ω₁)) ∧
      (∀ (n : Nat) (res_pl : PL.StepResult),
        PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl (PL.compileLLBCToPLStmt fd.body) res_pl →
        (res_pl = .div ∧ LLBC.StepEvalStmt .llbc prog n Ω_llbc fd.body .div) ∨
        (∃ Ω₁_pl Ω₁_llbc,
          res_pl = .done .panic Ω₁_pl ∧
          PLLLBCRel Ω₁_pl Ω₁_llbc ∧
          LLBC.StepEvalStmt .llbc prog n Ω_llbc fd.body (.done .panic Ω₁_llbc)) ∨
        (∃ Ω₁_pl Ω₁_llbc Ω₁_sharp Ω₁,
          res_pl = .done (PL.compileOutcome .ret) Ω₁_pl ∧
          PLLLBCRel Ω₁_pl Ω₁_llbc ∧
          LLBC.StepEvalStmt .llbc prog n Ω_llbc fd.body (.done .ret Ω₁_llbc) ∧
          LLBCSharp.StateRel (LLBCSharp.toSymbolicState Ω₁_llbc) Ω₁_sharp ∧
          LLBCSharp.StateRel Ω₁_sharp Ω₁ ∧
          LLBCSharp.FinalSym fd_sym absIds A_ext Ω₀ Ω₁_sharp Ω₁)))

/-- Program safety: every function declaration in `prog` is semantically safe. -/
def ProgSafe (prog : LLBC.Prog) : Prop :=
  ∀ fd ∈ prog, FunSafe prog fd

/-- Program adequacy: every function in `prog` is both semantically safe (`ProgSafe`)
    and bisimulates with `PL` (`FunAdequate`). -/
def ProgAdequate (prog : LLBC.Prog) : Prop :=
  ProgSafe prog ∧ ∀ fd ∈ prog, FunAdequate prog fd

/-- Every `LLBC` statement is adequate with respect to `PL`. -/
theorem stmtAdequate (prog : LLBC.Prog) (s : LLBC.Stmt) : StmtAdequate prog s :=
  fun hrel _ _ heval => bisimulation_llbc_pl hrel heval

/-- Every `LLBC` function declaration is adequate with respect to `PL`. -/
theorem funAdequate (prog : LLBC.Prog) (fd : LLBC.FunDecl) : FunAdequate prog fd :=
  stmtAdequate prog fd.body

/-- Every `LLBC` program bisimulates with its compiled `PL` program. -/
theorem progBisimulation (prog : LLBC.Prog) : ∀ fd ∈ prog, FunAdequate prog fd :=
  fun fd _ => funAdequate prog fd

/-- A borrow-checked function `fd ∈ prog` is semantically safe (`FunSafe`). -/
theorem funSafe_of_borrowChecks
    {prog : LLBC.Prog} {fd : LLBC.FunDecl}
    (hbc : ∀ fd' ∈ LLBCSharp.toSymbolicProg prog, LLBCSharp.BorrowChecks (LLBCSharp.toSymbolicProg prog) fd')
    (hfd : fd ∈ prog) :
    FunSafe prog fd := by
  have hmem : LLBCSharp.toSymbolicFunDecl fd ∈ LLBCSharp.toSymbolicProg prog :=
    List.mem_map.mpr ⟨fd, hfd, rfl⟩
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, heval_body, hbranches⟩ :=
    hbc (LLBCSharp.toSymbolicFunDecl fd) hmem
  refine ⟨absIds, A_ext, paramVals, Ω₀, hinit,
    fun hhyp {Ω_pl Ω_llbc} hrel_pl hrel_sharp => ⟨?_, ?_⟩⟩
  · intro n
    rcases LLBCSharp.forward_simulation_llbcSharp_to_llbc_compiled hhyp hbc hrel_pl.1 hrel_sharp heval_body n with
      hdiv | ⟨Ω₁, hLLBC₁, hpanic⟩ | ⟨r, Ω₁, Ω₁_sharp, hr_np, hLLBC₁, hdone, hrel₁, hmem_S⟩
    · exact Or.inl hdiv
    · exact Or.inr (Or.inl ⟨Ω₁, hLLBC₁, hpanic⟩)
    · rcases hbranches (LLBCSharp.toSymbolicOutcome r, Ω₁_sharp) hmem_S with
        ⟨_, heq⟩ | ⟨Ω', Ω₁_tgt, heq, hfinal, hrel_tgt⟩
      · injection heq with hr_panic _
        cases r <;> simp [LLBCSharp.toSymbolicOutcome] at hr_panic
        contradiction
      · injection heq with hr_ret hΩ'
        subst hΩ'
        cases r <;> simp [LLBCSharp.toSymbolicOutcome] at hr_ret
        exact Or.inr (Or.inr ⟨Ω₁, Ω₁_sharp, Ω₁_tgt, hLLBC₁, hdone, hrel₁, hrel_tgt, hfinal⟩)
  · intro n res_pl heval_pl
    rcases backward_simulation_pl_to_llbc_of_borrowChecks hhyp hbc hrel_pl hrel_sharp heval_body heval_pl with
      hdiv | ⟨Ω₁_pl, Ω₁_llbc, hrfl, hrel₁, hpanic⟩ | ⟨r, Ω₁_pl, Ω₁_llbc, Ω₁_sharp, hr_np, hrfl, hrel₁, hdone, hrel₁_sharp, hmem_S⟩
    · exact Or.inl hdiv
    · exact Or.inr (Or.inl ⟨Ω₁_pl, Ω₁_llbc, hrfl, hrel₁, hpanic⟩)
    · rcases hbranches (LLBCSharp.toSymbolicOutcome r, Ω₁_sharp) hmem_S with
        ⟨_, heq⟩ | ⟨Ω', Ω₁_tgt, heq, hfinal, hrel_tgt⟩
      · injection heq with hr_panic _
        cases r <;> simp [LLBCSharp.toSymbolicOutcome] at hr_panic
        contradiction
      · injection heq with hr_ret hΩ'
        subst hΩ'
        cases r <;> simp [LLBCSharp.toSymbolicOutcome] at hr_ret
        subst hrfl
        exact Or.inr (Or.inr ⟨Ω₁_pl, Ω₁_llbc, Ω₁_sharp, Ω₁_tgt, rfl, hrel₁, hdone, hrel₁_sharp, hrel_tgt, hfinal⟩)

/-- A program whose functions all borrow-check is semantically safe (`ProgSafe`). -/
theorem progSafe_of_borrowChecks
    {prog : LLBC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, LLBCSharp.BorrowChecks (LLBCSharp.toSymbolicProg prog) fd) :
    ProgSafe prog :=
  fun _ hfd => funSafe_of_borrowChecks hbc hfd

/-- **Main Adequacy & Safety Theorem (`progAdequate_of_borrowChecks`)**:
    every borrow-checked `LLBC` program is both semantically safe (`ProgSafe`)
    and bisimulates with its compiled `PL` program (`ProgAdequate`). -/
theorem progAdequate_of_borrowChecks
    {prog : LLBC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, LLBCSharp.BorrowChecks (LLBCSharp.toSymbolicProg prog) fd) :
    ProgAdequate prog :=
  ⟨progSafe_of_borrowChecks hbc, progBisimulation prog⟩

/-- Backward compatibility alias for unconditional bisimulation adequacy. -/
theorem progAdequate (prog : LLBC.Prog) : ∀ fd ∈ prog, FunAdequate prog fd :=
  progBisimulation prog

end LeanDev
