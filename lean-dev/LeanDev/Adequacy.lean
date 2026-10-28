/-
  Adequacy of `LLBC` with Respect to `PL` (End-to-End `PL ↔ LLBC` Bisimulation & Safety).

  This module defines and proves the adequacy of the `LLBC` semantics with respect to the
  low-level pointer language `PL`, decomposed into modular, reusable components:
  1. Abstract transition-system definitions: `Safe`, `ForwardSim`, `BackwardSim`, and `Bisimilar`;
  2. Concrete state and step-result relations between `LLBC` and `PL`: `PLLLBCRel` and `PLLLBCStepResultRel`;
  3. Concrete `LLBC` and `PL` safety and bisimilarity: `LLBCSafe`, `PLSafe`, and `LLBCPLBisimilar`;
  4. Function- and program-level safety and adequacy: `FunSafe`, `ProgSafe`, `FunAdequate`, and `ProgAdequate`.
-/
import LeanDev.LLBC
import LeanDev.LLBCSharp
import LeanDev.Simulations
import LeanDev.PL

namespace LeanDev

/-! ## 1. Generic Transition-System Safety, Simulations, and Bisimilarity -/

/-- A configuration `(Ω, s)` is **safe** (never gets stuck) in a step-indexed transition system
    `step : Nat → State → Stmt → Result → Prop` if for every fuel bound `n`,
    evaluation produces a result `res`. -/
def Safe {State Stmt Result : Type}
    (step : Nat → State → Stmt → Result → Prop)
    (Ω : State) (s : Stmt) : Prop :=
  ∀ n : Nat, ∃ res : Result, step n Ω s res

/-- Step-indexed forward simulation from `(step₁, Ω₁, s₁)` to `(step₂, Ω₂, s₂)`:
    every execution in `step₁` is matched by an execution in `step₂` with a related result. -/
def ForwardSim {State₁ Stmt₁ Result₁ State₂ Stmt₂ Result₂ : Type}
    (step₁ : Nat → State₁ → Stmt₁ → Result₁ → Prop)
    (step₂ : Nat → State₂ → Stmt₂ → Result₂ → Prop)
    (resRel : Result₁ → Result₂ → Prop)
    (Ω₁ : State₁) (s₁ : Stmt₁) (Ω₂ : State₂) (s₂ : Stmt₂) : Prop :=
  ∀ n res₁, step₁ n Ω₁ s₁ res₁ → ∃ res₂, step₂ n Ω₂ s₂ res₂ ∧ resRel res₁ res₂

/-- Step-indexed backward simulation from `(step₂, Ω₂, s₂)` to `(step₁, Ω₁, s₁)`:
    every execution in `step₂` is matched by an execution in `step₁` with a related result. -/
def BackwardSim {State₁ Stmt₁ Result₁ State₂ Stmt₂ Result₂ : Type}
    (step₁ : Nat → State₁ → Stmt₁ → Result₁ → Prop)
    (step₂ : Nat → State₂ → Stmt₂ → Result₂ → Prop)
    (resRel : Result₁ → Result₂ → Prop)
    (Ω₁ : State₁) (s₁ : Stmt₁) (Ω₂ : State₂) (s₂ : Stmt₂) : Prop :=
  ∀ n res₂, step₂ n Ω₂ s₂ res₂ → ∃ res₁, step₁ n Ω₁ s₁ res₁ ∧ resRel res₁ res₂

/-- Two configurations `(Ω₁, s₁)` and `(Ω₂, s₂)` are **bisimilar** across transition systems
    `step₁` and `step₂` if each simulates the other in both directions. -/
def Bisimilar {State₁ Stmt₁ Result₁ State₂ Stmt₂ Result₂ : Type}
    (step₁ : Nat → State₁ → Stmt₁ → Result₁ → Prop)
    (step₂ : Nat → State₂ → Stmt₂ → Result₂ → Prop)
    (resRel : Result₁ → Result₂ → Prop)
    (Ω₁ : State₁) (s₁ : Stmt₁) (Ω₂ : State₂) (s₂ : Stmt₂) : Prop :=
  ForwardSim step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂ ∧
  BackwardSim step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂

/-- Safety is preserved by forward simulation: if `(Ω₁, s₁)` is safe in `step₁` and forward-simulates
    to `(Ω₂, s₂)` in `step₂`, then `(Ω₂, s₂)` is also safe in `step₂`. -/
theorem Safe.of_forwardSim {State₁ Stmt₁ Result₁ State₂ Stmt₂ Result₂ : Type}
    {step₁ : Nat → State₁ → Stmt₁ → Result₁ → Prop}
    {step₂ : Nat → State₂ → Stmt₂ → Result₂ → Prop}
    {resRel : Result₁ → Result₂ → Prop}
    {Ω₁ : State₁} {s₁ : Stmt₁} {Ω₂ : State₂} {s₂ : Stmt₂}
    (hfwd : ForwardSim step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂)
    (hsafe : Safe step₁ Ω₁ s₁) :
    Safe step₂ Ω₂ s₂ := by
  intro n
  obtain ⟨res₁, hstep₁⟩ := hsafe n
  obtain ⟨res₂, hstep₂, _⟩ := hfwd n res₁ hstep₁
  exact ⟨res₂, hstep₂⟩

/-- Forward-to-backward simulation lemma (CompCert / Section 4):
    if `(Ω₁, s₁)` is safe in `step₁`, forward-simulates to `(Ω₂, s₂)` in `step₂`, and `step₂` is
    deterministic, then `(step₂, Ω₂, s₂)` backward-simulates to `(step₁, Ω₁, s₁)`. -/
theorem BackwardSim.of_forwardSim_of_safe_of_det {State₁ Stmt₁ Result₁ State₂ Stmt₂ Result₂ : Type}
    {step₁ : Nat → State₁ → Stmt₁ → Result₁ → Prop}
    {step₂ : Nat → State₂ → Stmt₂ → Result₂ → Prop}
    {resRel : Result₁ → Result₂ → Prop}
    {Ω₁ : State₁} {s₁ : Stmt₁} {Ω₂ : State₂} {s₂ : Stmt₂}
    (hfwd : ForwardSim step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂)
    (hsafe : Safe step₁ Ω₁ s₁)
    (hdet₂ : ∀ n r₁ r₂, step₂ n Ω₂ s₂ r₁ → step₂ n Ω₂ s₂ r₂ → r₁ = r₂) :
    BackwardSim step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂ := by
  intro n res₂ hstep₂
  obtain ⟨res₁, hstep₁⟩ := hsafe n
  obtain ⟨res₂', hstep₂', hrel⟩ := hfwd n res₁ hstep₁
  have heq := hdet₂ n res₂ res₂' hstep₂ hstep₂'
  subst heq
  exact ⟨res₁, hstep₁, hrel⟩

/-- Bisimilarity follows from forward simulation, source safety, and target determinism. -/
theorem Bisimilar.of_forwardSim_of_safe_of_det {State₁ Stmt₁ Result₁ State₂ Stmt₂ Result₂ : Type}
    {step₁ : Nat → State₁ → Stmt₁ → Result₁ → Prop}
    {step₂ : Nat → State₂ → Stmt₂ → Result₂ → Prop}
    {resRel : Result₁ → Result₂ → Prop}
    {Ω₁ : State₁} {s₁ : Stmt₁} {Ω₂ : State₂} {s₂ : Stmt₂}
    (hfwd : ForwardSim step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂)
    (hsafe : Safe step₁ Ω₁ s₁)
    (hdet₂ : ∀ n r₁ r₂, step₂ n Ω₂ s₂ r₁ → step₂ n Ω₂ s₂ r₂ → r₁ = r₂) :
    Bisimilar step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂ :=
  ⟨hfwd, BackwardSim.of_forwardSim_of_safe_of_det hfwd hsafe hdet₂⟩

/-! ## 2. Composed `PL ↔ LLBC` State and Step-Result Relations -/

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

/-- Statement evaluation in `LLBC` forward-simulates to `PL` as an instance of `ForwardSim`. -/
theorem forwardSim_llbc_to_pl
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {s : LLBC.Stmt}
    (hrel : PLLLBCRel Ω_pl Ω_llbc) :
    ForwardSim
      (LLBC.StepEvalStmt .llbc prog)
      (PL.StepEvalStmt (PL.compileLLBCToPLProg prog))
      (fun res_llbc res_pl => PLLLBCStepResultRel res_pl res_llbc)
      Ω_llbc s Ω_pl (PL.compileLLBCToPLStmt s) :=
  fun _ _ heval => stepEvalStmt_llbc_to_pl hrel heval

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

/-! ## 3. Concrete Instantiations for `LLBC` and `PL` -/

/-- Concrete `LLBC` statement evaluation is safe from `Ω_llbc`. -/
def LLBCSafe (prog : LLBC.Prog) (Ω_llbc : LLBC.State) (s : LLBC.Stmt) : Prop :=
  Safe (LLBC.StepEvalStmt .llbc prog) Ω_llbc s

/-- Concrete `PL` statement evaluation is safe from `Ω_pl`. -/
def PLSafe (prog_pl : PL.Prog) (Ω_pl : PL.State) (s_pl : PL.Stmt) : Prop :=
  Safe (PL.StepEvalStmt prog_pl) Ω_pl s_pl

/-- Concrete `LLBC` and compiled `PL` executions of `s` from `(Ω_llbc, Ω_pl)` are bisimilar. -/
def LLBCPLBisimilar (prog : LLBC.Prog) (Ω_llbc : LLBC.State) (Ω_pl : PL.State) (s : LLBC.Stmt) : Prop :=
  Bisimilar
    (LLBC.StepEvalStmt .llbc prog)
    (PL.StepEvalStmt (PL.compileLLBCToPLProg prog))
    (fun res_llbc res_pl => PLLLBCStepResultRel res_pl res_llbc)
    Ω_llbc s Ω_pl (PL.compileLLBCToPLStmt s)

/-- A concrete `LLBC` state `Ω_llbc` is a well-typed input with respect to initial symbolic state `Ω₀`
    if it is a pure `LLBC` state refining `Ω₀`. -/
def WellTypedInput (Ω₀ : LLBCSharp.State) (Ω_llbc : LLBC.State) : Prop :=
  Ω_llbc.isLLBC ∧ LLBCSharp.StateRel (LLBCSharp.toSymbolicState Ω_llbc) Ω₀

/-- `PL` execution is safe whenever the related `LLBC` execution is safe. -/
theorem plSafe_of_llbcSafe
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {s : LLBC.Stmt}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (hsafe : LLBCSafe prog Ω_llbc s) :
    PLSafe (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt s) :=
  Safe.of_forwardSim (forwardSim_llbc_to_pl hrel) hsafe

/-- `LLBC` and `PL` executions are bisimilar whenever the `LLBC` execution is safe. -/
theorem llbcPLBisimilar_of_llbcSafe
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {s : LLBC.Stmt}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (hsafe : LLBCSafe prog Ω_llbc s) :
    LLBCPLBisimilar prog Ω_llbc Ω_pl s :=
  Bisimilar.of_forwardSim_of_safe_of_det
    (forwardSim_llbc_to_pl hrel)
    hsafe
    (fun _ _ _ h₁ h₂ => PL.StepEvalStmt.deterministic h₁ h₂)

/-- Symbolic evaluation of `s` in a borrow-checked program certifies that concrete `LLBC`
    evaluation is safe from any well-typed input state `Ω_llbc`. -/
theorem llbcSafe_of_symEvalStmt
    {prog : LLBC.Prog} {Ω_sharp : LLBCSharp.State} {s : LLBC.Stmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {Ω_llbc : LLBC.State}
    (hhyp : LLBCSharp.SimPreservationHyp (LLBCSharp.toSymbolicProg prog))
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, LLBCSharp.BorrowChecks (LLBCSharp.toSymbolicProg prog) fd)
    (heval_sym : LLBCSharp.SymEvalStmt (LLBCSharp.toSymbolicProg prog) Ω_sharp (LLBCSharp.toSymbolicStmt s) S)
    (hwt : WellTypedInput Ω_sharp Ω_llbc) :
    LLBCSafe prog Ω_llbc s := by
  intro n
  rcases LLBCSharp.forward_simulation_llbcSharp_to_llbc_compiled hhyp hbc hwt.1 hwt.2 heval_sym n with
    hdiv | ⟨Ω₁, _, hpanic⟩ | ⟨r, Ω₁, _, _, _, hdone, _, _⟩
  · exact ⟨.div, hdiv⟩
  · exact ⟨.done .panic Ω₁, hpanic⟩
  · exact ⟨.done r Ω₁, hdone⟩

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

/-! ## 4. Statement, Function, and Program Adequacy & Safety (Theorems 4.1 & 4.2) -/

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
    A function `fd ∈ prog` is semantically safe if there is an initial symbolic state `Ω₀`
    for `fd`'s signature (`InitSym`) such that for every well-typed concrete input state `Ω_llbc`
    refining `Ω₀` (`WellTypedInput Ω₀ Ω_llbc`), evaluating `fd.body` in `LLBC` is safe (`LLBCSafe`),
    and for every related `PL` state `Ω_pl` (`PLLLBCRel Ω_pl Ω_llbc`), evaluating the compiled
    body in `PL` is safe (`PLSafe`) and bisimilar to `LLBC` (`LLBCPLBisimilar`). -/
def FunSafe (prog : LLBC.Prog) (fd : LLBC.FunDecl) : Prop :=
  let fd_sym := LLBCSharp.toSymbolicFunDecl fd
  let prog_sym := LLBCSharp.toSymbolicProg prog
  ∃ (absIds : List LLBCSharp.AbsId) (A_ext : LLBCSharp.RegionVar → List LLBCSharp.Val)
    (paramVals : List LLBCSharp.Val) (Ω₀ : LLBCSharp.State),
    LLBCSharp.InitSym fd_sym absIds A_ext paramVals Ω₀ ∧
    ∀ (_hhyp : LLBCSharp.SimPreservationHyp prog_sym) {Ω_llbc : LLBC.State},
      WellTypedInput Ω₀ Ω_llbc →
      LLBCSafe prog Ω_llbc fd.body ∧
      ∀ {Ω_pl : PL.State},
        PLLLBCRel Ω_pl Ω_llbc →
        PLSafe (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt fd.body) ∧
        LLBCPLBisimilar prog Ω_llbc Ω_pl fd.body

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
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, heval_body, _⟩ :=
    hbc (LLBCSharp.toSymbolicFunDecl fd) hmem
  refine ⟨absIds, A_ext, paramVals, Ω₀, hinit, fun hhyp {Ω_llbc} hwt => ?_⟩
  have hsafe_llbc : LLBCSafe prog Ω_llbc fd.body :=
    llbcSafe_of_symEvalStmt hhyp hbc heval_body hwt
  refine ⟨hsafe_llbc, fun {Ω_pl} hrel => ?_⟩
  exact ⟨plSafe_of_llbcSafe hrel hsafe_llbc, llbcPLBisimilar_of_llbcSafe hrel hsafe_llbc⟩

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
