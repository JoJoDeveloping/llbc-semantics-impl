/-
  Adequacy of `LLBC` with Respect to `PL` (End-to-End `PL ↔ LLBC` Bisimulation & Safety).

  This module defines and proves the adequacy of the `LLBC` semantics with respect to the
  low-level pointer language `PL`, decomposed into modular, reusable components:
  1. Abstract transition-system definitions: `Safe`, `Simulation`, and `Bisimilar`;
  2. Concrete state and step-result relations between `LLBC` and `PL`: `PLLLBCRel` and `PLLLBCStepResultRel`;
  3. Concrete `LLBC` and `PL` safety and bisimilarity: `LLBCSafe`, `PLSafe`, and `LLBCPLBisimilar`;
  4. Function- and program-level safety: `FunSafe`, `ProgSafe`, and `ProgAdequate`.
-/
import LeanDev.LLBC
import LeanDev.LLBCSharp
import LeanDev.Translation
import LeanDev.Simulations
import LeanDev.PL
import LeanDev.HLLC

namespace LeanDev

/-! ## 1. Generic Transition-System Safety, Simulations, and Bisimilarity -/

/-- A configuration `(Ω, s)` is **safe** (never gets stuck) in a step-indexed transition system
    `step : Nat → State → Stmt → Result → Prop` if for every fuel bound `n`,
    evaluation produces a result `res`. -/
def Safe {State Stmt Result : Type}
    (step : Nat → State → Stmt → Result → Prop)
    (Ω : State) (s : Stmt) : Prop :=
  ∀ n : Nat, ∃ res : Result, step n Ω s res

/-- Step-indexed simulation from `(step₁, Ω₁, s₁)` to `(step₂, Ω₂, s₂)`:
    every execution in `step₁` is matched by an execution in `step₂` with a related result. -/
def Simulation {State₁ Stmt₁ Result₁ State₂ Stmt₂ Result₂ : Type}
    (step₁ : Nat → State₁ → Stmt₁ → Result₁ → Prop)
    (step₂ : Nat → State₂ → Stmt₂ → Result₂ → Prop)
    (resRel : Result₁ → Result₂ → Prop)
    (Ω₁ : State₁) (s₁ : Stmt₁) (Ω₂ : State₂) (s₂ : Stmt₂) : Prop :=
  ∀ n res₁, step₁ n Ω₁ s₁ res₁ → ∃ res₂, step₂ n Ω₂ s₂ res₂ ∧ resRel res₁ res₂

/-- Two configurations `(Ω₁, s₁)` and `(Ω₂, s₂)` are **bisimilar** across transition systems
    `step₁` and `step₂` if each simulates the other in both directions. -/
def Bisimilar {State₁ Stmt₁ Result₁ State₂ Stmt₂ Result₂ : Type}
    (step₁ : Nat → State₁ → Stmt₁ → Result₁ → Prop)
    (step₂ : Nat → State₂ → Stmt₂ → Result₂ → Prop)
    (resRel : Result₁ → Result₂ → Prop)
    (Ω₁ : State₁) (s₁ : Stmt₁) (Ω₂ : State₂) (s₂ : Stmt₂) : Prop :=
  Simulation step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂ ∧
  Simulation step₂ step₁ (fun r₂ r₁ => resRel r₁ r₂) Ω₂ s₂ Ω₁ s₁

/-- Safety is preserved by simulation: if `(Ω₁, s₁)` is safe in `step₁` and simulates
    to `(Ω₂, s₂)` in `step₂`, then `(Ω₂, s₂)` is also safe in `step₂`. -/
theorem Safe.of_simulation {State₁ Stmt₁ Result₁ State₂ Stmt₂ Result₂ : Type}
    {step₁ : Nat → State₁ → Stmt₁ → Result₁ → Prop}
    {step₂ : Nat → State₂ → Stmt₂ → Result₂ → Prop}
    {resRel : Result₁ → Result₂ → Prop}
    {Ω₁ : State₁} {s₁ : Stmt₁} {Ω₂ : State₂} {s₂ : Stmt₂}
    (hsim : Simulation step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂)
    (hsafe : Safe step₁ Ω₁ s₁) :
    Safe step₂ Ω₂ s₂ := by
  intro n
  obtain ⟨res₁, hstep₁⟩ := hsafe n
  obtain ⟨res₂, hstep₂, _⟩ := hsim n res₁ hstep₁
  exact ⟨res₂, hstep₂⟩

/-- Backward simulation from forward simulation (CompCert / Section 4):
    if `(Ω₁, s₁)` is safe in `step₁`, simulates to `(Ω₂, s₂)` in `step₂`, and `step₂` is
    deterministic, then `(step₂, Ω₂, s₂)` simulates back to `(step₁, Ω₁, s₁)`. -/
theorem Simulation.symm_of_safe_of_det {State₁ Stmt₁ Result₁ State₂ Stmt₂ Result₂ : Type}
    {step₁ : Nat → State₁ → Stmt₁ → Result₁ → Prop}
    {step₂ : Nat → State₂ → Stmt₂ → Result₂ → Prop}
    {resRel : Result₁ → Result₂ → Prop}
    {Ω₁ : State₁} {s₁ : Stmt₁} {Ω₂ : State₂} {s₂ : Stmt₂}
    (hsim : Simulation step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂)
    (hsafe : Safe step₁ Ω₁ s₁)
    (hdet₂ : ∀ n r₁ r₂, step₂ n Ω₂ s₂ r₁ → step₂ n Ω₂ s₂ r₂ → r₁ = r₂) :
    Simulation step₂ step₁ (fun r₂ r₁ => resRel r₁ r₂) Ω₂ s₂ Ω₁ s₁ := by
  intro n res₂ hstep₂
  obtain ⟨res₁, hstep₁⟩ := hsafe n
  obtain ⟨res₂', hstep₂', hrel⟩ := hsim n res₁ hstep₁
  have heq := hdet₂ n res₂ res₂' hstep₂ hstep₂'
  subst heq
  exact ⟨res₁, hstep₁, hrel⟩

/-- Bisimilarity follows from simulation, source safety, and target determinism. -/
theorem Bisimilar.of_simulation_of_safe_of_det {State₁ Stmt₁ Result₁ State₂ Stmt₂ Result₂ : Type}
    {step₁ : Nat → State₁ → Stmt₁ → Result₁ → Prop}
    {step₂ : Nat → State₂ → Stmt₂ → Result₂ → Prop}
    {resRel : Result₁ → Result₂ → Prop}
    {Ω₁ : State₁} {s₁ : Stmt₁} {Ω₂ : State₂} {s₂ : Stmt₂}
    (hsim : Simulation step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂)
    (hsafe : Safe step₁ Ω₁ s₁)
    (hdet₂ : ∀ n r₁ r₂, step₂ n Ω₂ s₂ r₁ → step₂ n Ω₂ s₂ r₂ → r₁ = r₂) :
    Bisimilar step₁ step₂ resRel Ω₁ s₁ Ω₂ s₂ :=
  ⟨hsim, Simulation.symm_of_safe_of_det hsim hsafe hdet₂⟩

/-- Backward compatibility alias for `Safe.of_simulation`. -/
abbrev Safe.of_forwardSim := @Safe.of_simulation

/-- Backward compatibility alias for `Bisimilar.of_simulation_of_safe_of_det`. -/
abbrev Bisimilar.of_forwardSim_of_safe_of_det := @Bisimilar.of_simulation_of_safe_of_det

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

/-- Statement evaluation in `LLBC` simulates to `PL` as an instance of `Simulation`. -/
theorem simulation_llbc_to_pl
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {s : LLBC.Stmt}
    (hrel : PLLLBCRel Ω_pl Ω_llbc) :
    Simulation
      (LLBC.StepEvalStmt .llbc prog)
      (PL.StepEvalStmt (PL.compileLLBCToPLProg prog))
      (fun res_llbc res_pl => PLLLBCStepResultRel res_pl res_llbc)
      Ω_llbc s Ω_pl (PL.compileLLBCToPLStmt s) :=
  fun _ _ heval => stepEvalStmt_llbc_to_pl hrel heval

/-- Backward compatibility alias for `simulation_llbc_to_pl`. -/
abbrev forwardSim_llbc_to_pl := @simulation_llbc_to_pl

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

/-- A concrete LLBC execution step at fuel `n` cannot simultaneously produce `.done .panic`
    and a non-panic outcome `.done r`. -/
theorem not_panic_and_done {prog : LLBC.Prog} {n : Nat} {Ω_llbc : LLBC.State} {s : LLBC.Stmt}
    {Ω₁_llbc Ω₂_llbc : LLBC.State} {r : LLBC.Outcome}
    {Ω_pl : PL.State} (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (hpanic : LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc))
    (hr_np : r ≠ .panic)
    (hdone : LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₂_llbc)) :
    False := by
  obtain ⟨res_pl₁, heval_pl₁, hrel₁⟩ := stepEvalStmt_llbc_to_pl hrel hpanic
  obtain ⟨res_pl₂, heval_pl₂, hrel₂⟩ := stepEvalStmt_llbc_to_pl hrel hdone
  have heq := PL.StepEvalStmt.deterministic heval_pl₁ heval_pl₂
  cases hrel₁ with
  | done hrel_pl₁ =>
    cases hrel₂ with
    | done hrel_pl₂ =>
      injection heq with heq_outcome _
      have heq_r : LLBC.Outcome.panic = r := PL.compileOutcome_inj.mp heq_outcome
      subst heq_r
      exact hr_np rfl

/-- A concrete LLBC execution step at fuel `n` cannot simultaneously produce `.done .panic`
    and divergence `.div`. -/
theorem not_panic_and_div {prog : LLBC.Prog} {n : Nat} {Ω_llbc : LLBC.State} {s : LLBC.Stmt}
    {Ω₁_llbc : LLBC.State}
    {Ω_pl : PL.State} (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (hpanic : LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc))
    (hdiv : LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div) :
    False := by
  obtain ⟨res_pl₁, heval_pl₁, hrel₁⟩ := stepEvalStmt_llbc_to_pl hrel hpanic
  obtain ⟨res_pl₂, heval_pl₂, hrel₂⟩ := stepEvalStmt_llbc_to_pl hrel hdiv
  have heq := PL.StepEvalStmt.deterministic heval_pl₁ heval_pl₂
  cases hrel₁ with
  | done hrel_pl₁ =>
    cases hrel₂ with
    | div =>
      contradiction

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

/-- A concrete `LLBC` state `Ω_llbc` is a well-typed input for `fd`
    if it is a pure `LLBC` state that refines any valid initial symbolic state `Ω₀` of `fd`. -/
def WellTypedInput (fd : LLBC.FunDecl) (Ω_llbc : LLBC.State) : Prop :=
  Ω_llbc.isLLBC ∧
  Ω_llbc.isSingleFrame ∧
  (LLBCSharp.toSymbolicState Ω_llbc).WF ∧
  ∀ {absIds : List LLBCSharp.AbsId} {A_ext : LLBCSharp.RegionVar → List LLBCSharp.Val}
    {paramVals : List LLBCSharp.Val} {Ω₀ : LLBCSharp.State},
    LLBCSharp.InitSym (LLBCSharp.toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀ →
    LLBCSharp.StateRel (LLBCSharp.toSymbolicState Ω_llbc) Ω₀

/-- `PL` execution is safe whenever the related `LLBC` execution is safe. -/
theorem plSafe_of_llbcSafe
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {s : LLBC.Stmt}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (hsafe : LLBCSafe prog Ω_llbc s) :
    PLSafe (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt s) :=
  Safe.of_simulation (simulation_llbc_to_pl hrel) hsafe

/-- `LLBC` and `PL` executions are bisimilar whenever the `LLBC` execution is safe. -/
theorem llbcPLBisimilar_of_llbcSafe
    {prog : LLBC.Prog} {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {s : LLBC.Stmt}
    (hrel : PLLLBCRel Ω_pl Ω_llbc)
    (hsafe : LLBCSafe prog Ω_llbc s) :
    LLBCPLBisimilar prog Ω_llbc Ω_pl s :=
  Bisimilar.of_simulation_of_safe_of_det
    (simulation_llbc_to_pl hrel)
    hsafe
    (fun _ _ _ h₁ h₂ => PL.StepEvalStmt.deterministic h₁ h₂)

/-- Symbolic evaluation of `s` in a borrow-checked program certifies that concrete `LLBC`
    evaluation is safe from any related concrete input state `Ω_llbc`. -/
theorem llbcSafe_of_symEvalStmt
    {prog : LLBC.Prog} {Ω_sharp : LLBCSharp.State} {s : LLBC.Stmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {Ω_llbc : LLBC.State}
    (hhyp : LLBCSharp.SimPreservationHyp (LLBCSharp.toSymbolicProg prog))
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, LLBCSharp.BorrowChecks (LLBCSharp.toSymbolicProg prog) fd)
    (heval_sym : LLBCSharp.SymEvalStmt (LLBCSharp.toSymbolicProg prog) Ω_sharp (LLBCSharp.toSymbolicStmt s) S)
    (hisLLBC : Ω_llbc.isLLBC)
    (hsingle : Ω_llbc.isSingleFrame)
    (hWF : (LLBCSharp.toSymbolicState Ω_llbc).WF)
    (hrel : LLBCSharp.StateRel (LLBCSharp.toSymbolicState Ω_llbc) Ω_sharp) :
    LLBCSafe prog Ω_llbc s := by
  intro n
  rcases LLBCSharp.forward_simulation_llbcSharp_to_llbc_compiled hhyp hbc hisLLBC hsingle hWF hrel heval_sym n with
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
    (hsingle : Ω_llbc.isSingleFrame)
    (hWF : (LLBCSharp.toSymbolicState Ω_llbc).WF)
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
  rcases LLBCSharp.forward_simulation_llbcSharp_to_llbc_compiled hhyp hbc hrel_pl.1 hsingle hWF hrel_sharp heval_sharp n with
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

/-! ## 4. Function and Program Safety (Theorems 4.1 & 4.2) -/

/-- **Function-level semantic safety (`FunSafe`)** (Theorems 4.1 & 4.2 of arXiv:2404.02680):
    A function `fd ∈ prog` is semantically safe if for every well-typed concrete input state `Ω_llbc`:
    - Concrete `LLBC` execution of `fd.body` is safe (`LLBCSafe prog Ω_llbc fd.body`); and
    - For every related `PL` state `Ω_pl` (`PLLLBCRel Ω_pl Ω_llbc`), concrete `LLBC` and compiled `PL`
      executions are bisimilar (`LLBCPLBisimilar prog Ω_llbc Ω_pl fd.body`).
    (Note that `PL` safety follows as a corollary from `LLBCSafe` and `LLBCPLBisimilar` via
    `plSafe_of_llbcSafe`.) -/
def FunSafe (prog : LLBC.Prog) (fd : LLBC.FunDecl) : Prop :=
  let prog_sym := LLBCSharp.toSymbolicProg prog
  ∀ (_hhyp : LLBCSharp.SimPreservationHyp prog_sym) {Ω_llbc : LLBC.State},
    WellTypedInput fd Ω_llbc →
    LLBCSafe prog Ω_llbc fd.body ∧
    ∀ {Ω_pl : PL.State},
      PLLLBCRel Ω_pl Ω_llbc →
      LLBCPLBisimilar prog Ω_llbc Ω_pl fd.body

/-- Program safety: every function declaration in `prog` is semantically safe. -/
def ProgSafe (prog : LLBC.Prog) : Prop :=
  ∀ fd ∈ prog, FunSafe prog fd

/-- Program adequacy: every function in `prog` is semantically safe (`ProgSafe`). -/
abbrev ProgAdequate (prog : LLBC.Prog) : Prop :=
  ProgSafe prog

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
  intro hhyp Ω_llbc hwt
  have hsafe_llbc : LLBCSafe prog Ω_llbc fd.body :=
    llbcSafe_of_symEvalStmt hhyp hbc heval_body hwt.1 hwt.2.1 hwt.2.2.1 (hwt.2.2.2 hinit)
  exact ⟨hsafe_llbc, fun {Ω_pl} hrel => llbcPLBisimilar_of_llbcSafe hrel hsafe_llbc⟩

theorem bindBotVars_get_eq {Ω : LLBCSharp.State}
    {vars : List (LLBCSharp.Var × LLBCSharp.Ty)} {id : LLBCSharp.Ident} {w : LLBCSharp.Val}
    (h : (Ω.bindBotVars vars) id = some w) :
    (∃ τ, w = .bot τ) ∨ Ω id = some w := by
  induction vars generalizing Ω with
  | nil => exact Or.inr h
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    rcases ih h with hbot | hget
    · exact Or.inl hbot
    · by_cases heq : id = .var x
      · subst heq; rw [LLBCSharp.State.set_self] at hget; cases hget; exact Or.inl ⟨τ, rfl⟩
      · rw [LLBCSharp.State.set_ne _ _ heq] at hget; exact Or.inr hget

theorem wf_bindBotVars {Ω : LLBCSharp.State} (hΩ : Ω.WF)
    (vars : List (LLBCSharp.Var × LLBCSharp.Ty))
    (hnoLoans : ∀ x τ w, (x, τ) ∈ vars → Ω (.var x) = some w →
      ∀ ℓ, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    (Ω.bindBotVars vars).WF := by
  induction vars generalizing Ω with
  | nil => exact hΩ
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    refine ih (hΩ.set_bot (.var x) τ (fun w hw => hnoLoans x τ w List.mem_cons_self hw)) ?_
    intro x' τ' w hmem hw ℓ
    by_cases heq : (.var x' : LLBCSharp.Ident) = .var x
    · rw [heq, LLBCSharp.State.set_self] at hw; cases hw; exact ⟨rfl, rfl⟩
    · rw [LLBCSharp.State.set_ne _ _ heq] at hw
      exact hnoLoans x' τ' w (List.mem_cons_of_mem _ hmem) hw ℓ

/-- A parameterless function `fd` (`fd.params = []`) accepts any pure `LLBC` state whose symbolic
    translation matches `fd`'s base initial state without region abstractions. -/
theorem WellTypedInput.of_params_nil {fd : LLBC.FunDecl} {Ω_llbc : LLBC.State}
    (hisLLBC : Ω_llbc.isLLBC)
    (hsingle : Ω_llbc.isSingleFrame)
    (hparams : fd.params = [])
    (henv : ∀ id, (LLBCSharp.toSymbolicState Ω_llbc) id =
      ((LLBCSharp.toSymbolicFunDecl fd).initSymState [] []) id)
    (habs : (LLBCSharp.toSymbolicState Ω_llbc).abs = []) :
    WellTypedInput fd Ω_llbc := by
  have hstate_eq₀ : LLBCSharp.toSymbolicState Ω_llbc =
      (LLBCSharp.toSymbolicFunDecl fd).initSymState [] [] := by
    apply LLBCSharp.State.ext
    · intro id; exact henv id
    · rw [habs]
      simp [LLBCSharp.FunDecl.initSymState]
  have hparams_sym : (LLBCSharp.toSymbolicFunDecl fd).params = [] := by
    simp [LLBCSharp.toSymbolicFunDecl, hparams]
  have hWF : (LLBCSharp.toSymbolicState Ω_llbc).WF := by
    rw [hstate_eq₀]
    simp only [LLBCSharp.FunDecl.initSymState, hparams_sym,
      LLBCSharp.State.pushAbsList, List.append_nil]
    refine (wf_bindBotVars LLBCSharp.State.WF.empty (LLBCSharp.toSymbolicFunDecl fd).locals
      (fun _ _ _ _ hw => by rw [LLBCSharp.State.empty_apply] at hw; cases hw)).set_bot
      (.var (LLBCSharp.toSymbolicFunDecl fd).retVar) (LLBCSharp.toSymbolicFunDecl fd).retTy ?_
    intro w hw ℓ
    rcases bindBotVars_get_eq hw with ⟨_, rfl⟩ | hemp
    · exact ⟨rfl, rfl⟩
    · rw [LLBCSharp.State.empty_apply] at hemp; cases hemp
  refine ⟨hisLLBC, hsingle, hWF, fun {absIds A_ext paramVals Ω₀} hinit => ?_⟩
  have ⟨hlen, hnodup, hext, hvals, hΩ₀⟩ :=
    LLBCSharp.InitSym.eq_of_params_nil hparams_sym hinit
  subst hΩ₀
  let As := (absIds.zip (LLBCSharp.toSymbolicFunDecl fd).regions).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := [] : LLBCSharp.RegionAbs })
  have hinit_push : (LLBCSharp.toSymbolicFunDecl fd).initSymState [] As =
      ((LLBCSharp.toSymbolicFunDecl fd).initSymState [] []).pushAbsList As := by
    simp [LLBCSharp.FunDecl.initSymState]
  rw [hinit_push]
  have hstate_eq : LLBCSharp.toSymbolicState Ω_llbc =
      (LLBCSharp.toSymbolicFunDecl fd).initSymState [] [] := by
    apply LLBCSharp.State.ext
    · intro id; exact henv id
    · rw [habs]
      simp [LLBCSharp.FunDecl.initSymState]
  rw [hstate_eq]
  have hempty : ∀ A ∈ As, A.vals = [] := by
    intro A hA
    simp only [As, List.mem_map, Prod.exists] at hA
    rcases hA with ⟨id, ρ, _, rfl⟩
    rfl
  have hnodup_ids : (As.map LLBCSharp.RegionAbs.absId).Nodup := by
    have hmap_zip : ∀ (l₁ : List LLBCSharp.AbsId) (l₂ : List LLBCSharp.RegionVar),
        l₁.length = l₂.length →
        ((l₁.zip l₂).map (fun (id, ρ) => ({ absId := id, regions := [ρ], vals := [] : LLBCSharp.RegionAbs }).absId)) = l₁ := by
      intro l₁
      induction l₁ with
      | nil => intros; rfl
      | cons a l₁ ih =>
        intro l₂ hlen_l₂
        cases l₂ with
        | nil => contradiction
        | cons b l₂ =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen_l₂
          simp [ih l₂ hlen_l₂]
    have hlen_sym : absIds.length = (LLBCSharp.toSymbolicFunDecl fd).regions.length := by
      simpa [LLBCSharp.toSymbolicFunDecl] using hlen
    have h_eq : As.map LLBCSharp.RegionAbs.absId = absIds := by
      dsimp [As]
      rw [List.map_map]
      exact hmap_zip absIds (LLBCSharp.toSymbolicFunDecl fd).regions hlen_sym
    rw [h_eq]
    exact hnodup
  have hfresh : ∀ A ∈ As, ((LLBCSharp.toSymbolicFunDecl fd).initSymState [] []).FreshAbsId A.absId := by
    intro A _
    apply LLBCSharp.State.FreshAbsId.of_abs_nil
    simp [LLBCSharp.FunDecl.initSymState]
  exact LLBCSharp.StateRel.le_intro_empty_absList hempty hnodup_ids hfresh

/-- Bind a list of `(Var, Ty)` variables to `.bot τ` in a concrete `LLBC` state `Ω`. -/
def LLBC.State.bindBotVars (Ω : LLBC.State) : List (LLBC.Var × LLBC.Ty) → LLBC.State
  | [] => Ω
  | (x, τ) :: rest => (Ω.set (.var x) (.bot τ)).bindBotVars rest

/-- Canonical concrete initial `LLBC` state for a parameterless function `fd`:
    binds all local variables in `fd.locals` and `fd.retVar` to `.bot`. -/
def LLBC.FunDecl.initState (fd : LLBC.FunDecl) : LLBC.State :=
  (LLBC.State.empty.bindBotVars fd.locals).set (.var fd.retVar) (.bot fd.retTy)

theorem toSymbolicState_empty :
    LLBCSharp.toSymbolicState LLBC.State.empty = LLBCSharp.State.empty := by
  refine LLBCSharp.State.ext (fun id => ?_) rfl
  simp only [LLBCSharp.toSymbolicState_apply, LLBC.State.empty_apply]
  rfl

theorem toSymbolicState_bindBotVars (Ω : LLBC.State) (vars : List (LLBC.Var × LLBC.Ty)) :
    LLBCSharp.toSymbolicState (Ω.bindBotVars vars) =
      (LLBCSharp.toSymbolicState Ω).bindBotVars (vars.map (fun (x, τ) => (x, LLBCSharp.toSymbolicTy τ))) := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    simp only [LLBC.State.bindBotVars, List.map_cons, LLBCSharp.State.bindBotVars]
    rw [ih (Ω.set (.var x) (.bot τ))]
    rw [LLBCSharp.toSymbolicState_set]
    rfl

theorem isLLBC_set_bot {Ω : LLBC.State} (hΩ : Ω.isLLBC) (id : LLBC.Ident) (τ : LLBC.Ty) :
    (Ω.set id (.bot τ)).isLLBC := by
  intro id' v h
  simp only [LLBC.State.set_apply] at h
  split at h
  · cases h; rfl
  · exact hΩ id' v h

theorem isLLBC_bindBotVars {Ω : LLBC.State} (hΩ : Ω.isLLBC) (vars : List (LLBC.Var × LLBC.Ty)) :
    (Ω.bindBotVars vars).isLLBC := by
  induction vars generalizing Ω with
  | nil => exact hΩ
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    exact ih (isLLBC_set_bot hΩ (.var x) τ)

theorem LLBC.FunDecl.initState_isLLBC (fd : LLBC.FunDecl) : fd.initState.isLLBC := by
  have hempty : LLBC.State.empty.isLLBC := fun _ _ h => by simp [LLBC.State.empty] at h
  exact isLLBC_set_bot (isLLBC_bindBotVars hempty fd.locals) (.var fd.retVar) fd.retTy

theorem isHLPL_set_bot {Ω : LLBC.State} (hΩ : Ω.isHLPL) (id : LLBC.Ident) (τ : LLBC.Ty) :
    (Ω.set id (.bot τ)).isHLPL := by
  intro id' v h
  simp only [LLBC.State.set_apply] at h
  split at h
  · cases h; rfl
  · exact hΩ id' v h

theorem isHLPL_bindBotVars {Ω : LLBC.State} (hΩ : Ω.isHLPL) (vars : List (LLBC.Var × LLBC.Ty)) :
    (Ω.bindBotVars vars).isHLPL := by
  induction vars generalizing Ω with
  | nil => exact hΩ
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    exact ih (isHLPL_set_bot hΩ (.var x) τ)

theorem LLBC.FunDecl.initState_isHLPL (fd : LLBC.FunDecl) : fd.initState.isHLPL := by
  have hempty : LLBC.State.empty.isHLPL := fun _ _ h => by simp [LLBC.State.empty] at h
  exact isHLPL_set_bot (isHLPL_bindBotVars hempty fd.locals) (.var fd.retVar) fd.retTy

theorem isSingleFrame_bindBotVars {Ω : LLBC.State} (hΩ : Ω.isSingleFrame) (vars : List (LLBC.Var × LLBC.Ty)) :
    (Ω.bindBotVars vars).isSingleFrame := by
  induction vars generalizing Ω with
  | nil => exact hΩ
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    exact ih (LLBCSharp.isSingleFrame.set_var hΩ x (.bot τ))

theorem LLBC.FunDecl.initState_isSingleFrame (fd : LLBC.FunDecl) : fd.initState.isSingleFrame := by
  have hempty : LLBC.State.empty.isSingleFrame := fun _ _ _ => by simp [LLBC.State.empty]
  exact LLBCSharp.isSingleFrame.set_var (isSingleFrame_bindBotVars hempty fd.locals) fd.retVar (.bot fd.retTy)

theorem LLBC.FunDecl.toSymbolicState_initState {fd : LLBC.FunDecl} (hparams : fd.params = []) :
    LLBCSharp.toSymbolicState fd.initState = (LLBCSharp.toSymbolicFunDecl fd).initSymState [] [] := by
  have hparams_sym : (LLBCSharp.toSymbolicFunDecl fd).params = [] := by
    simp [LLBCSharp.toSymbolicFunDecl, hparams]
  apply LLBCSharp.State.ext
  · intro id
    simp only [initState, LLBCSharp.FunDecl.initSymState, hparams_sym]
    change (LLBCSharp.toSymbolicState ((LLBC.State.empty.bindBotVars fd.locals).set (.var fd.retVar) (.bot fd.retTy))) id =
      ((((LLBCSharp.State.empty.bindVars []).bindBotVars (LLBCSharp.toSymbolicFunDecl fd).locals).set
        (.var (LLBCSharp.toSymbolicFunDecl fd).retVar) (.bot (LLBCSharp.toSymbolicTy fd.retTy))).pushAbsList []).get? id
    simp only [LLBCSharp.State.bindVars, LLBCSharp.State.pushAbsList]
    rw [LLBCSharp.toSymbolicState_set]
    rw [toSymbolicState_bindBotVars]
    rw [toSymbolicState_empty]
    rfl
  · simp only [initState, LLBCSharp.toSymbolicState_abs, LLBCSharp.FunDecl.initSymState_abs]

/-- The canonical initial state `fd.initState` of a parameterless function `fd` is a well-typed input. -/
theorem WellTypedInput.initState {fd : LLBC.FunDecl} (hparams : fd.params = []) :
    WellTypedInput fd fd.initState := by
  refine WellTypedInput.of_params_nil fd.initState_isLLBC fd.initState_isSingleFrame hparams ?_ rfl
  intro id
  rw [fd.toSymbolicState_initState hparams]

/-- Bind a list of `(Var, Nat)` variables to `.bot` blocks in a concrete `PL` state `Ω`. -/
def PL.State.bindBotVars (Ω : PL.State) : List (PL.Var × Nat) → PL.State
  | [] => Ω
  | (x, sz) :: rest => (Ω.allocVar x (List.replicate sz .bot)).bindBotVars rest

/-- Canonical concrete initial `PL` state for a `PL.FunDecl`:
    allocates all local variables in `fd.locals` and `fd.retVar` initialized to `.bot`. -/
def PL.FunDecl.initState (fd : PL.FunDecl) : PL.State :=
  (PL.State.empty.bindBotVars fd.locals).allocVar fd.retVar (List.replicate fd.retSz .bot)

/-- Canonical concrete initial `PL` state for a compiled `LLBC.FunDecl`. -/
abbrev LLBC.FunDecl.initPLState (fd : LLBC.FunDecl) : PL.State :=
  (PL.compileLLBCToPLFunDecl fd).initState

theorem bindBotVars_none_of_not_mem {Ω : LLBC.State} {vars : List (LLBC.Var × LLBC.Ty)} {x : LLBC.Var}
    (hΩ : Ω (.var x) = none) (hnot : x ∉ vars.map Prod.fst) :
    (Ω.bindBotVars vars) (.var x) = none := by
  induction vars generalizing Ω with
  | nil => exact hΩ
  | cons hd tl ih =>
    rcases hd with ⟨y, τ⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    apply ih
    · have hne : (.var x : LLBC.Ident) ≠ .var y := by
        intro h; injection h with h; injection h with _ h; exact hnot.1 h
      rw [LLBC.State.set_ne _ _ hne]
      exact hΩ
    · exact hnot.2

theorem plHLPLRel_bindBotVars {Ω_pl : PL.State} {Ω_hlpl : LLBC.State} {vars : List (LLBC.Var × LLBC.Ty)}
    (hrel : PL.PLHLPLRel Ω_pl Ω_hlpl)
    (hnodup : (vars.map Prod.fst).Nodup)
    (hfresh : ∀ x ∈ vars.map Prod.fst, Ω_hlpl (.var x) = none) :
    PL.PLHLPLRel (Ω_pl.bindBotVars (vars.map PL.compileVarDecl)) (Ω_hlpl.bindBotVars vars) := by
  induction vars generalizing Ω_pl Ω_hlpl with
  | nil => exact hrel
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hx_fresh : Ω_hlpl (.var x) = none := hfresh x (by simp)
    have hrel' := (PL.allocVar_preserves_pl_hlpl_rel (τ := τ) hrel hx_fresh).2
    apply ih hrel' hnodup.2
    intro y hy
    have hne : (.var y : LLBC.Ident) ≠ .var x := by
      intro h; injection h with h; injection h with _ h; subst h; exact hnodup.1 hy
    rw [LLBC.State.set_ne _ _ hne]
    exact hfresh y (by simp [hy])

/-- The canonical initial `PL` state `fd.initPLState` and `LLBC` state `fd.initState` are related by `PLLLBCRel`. -/
theorem PLLLBCRel.initPLState {fd : LLBC.FunDecl}
    (hnodup : (fd.retVar :: fd.locals.map Prod.fst).Nodup := by decide) :
    PLLLBCRel fd.initPLState fd.initState := by
  simp only [List.nodup_cons] at hnodup
  have hrel_locals : PL.PLHLPLRel (PL.State.empty.bindBotVars (fd.locals.map PL.compileVarDecl)) (LLBC.State.empty.bindBotVars fd.locals) :=
    plHLPLRel_bindBotVars PL.PLHLPLRel.empty hnodup.2 (fun _ _ => rfl)
  have hret_fresh : (LLBC.State.empty.bindBotVars fd.locals) (.var fd.retVar) = none :=
    bindBotVars_none_of_not_mem rfl hnodup.1
  have hrel_init : PL.PLHLPLRel fd.initPLState fd.initState :=
    (PL.allocVar_preserves_pl_hlpl_rel (τ := fd.retTy) hrel_locals hret_fresh).2
  exact ⟨fd.initState_isLLBC, fd.initState, fd.initState_isHLPL, hrel_init, .refl fd.initState⟩

/-- A program whose functions all borrow-check is semantically safe (`ProgSafe`). -/
theorem progSafe_of_borrowChecks
    {prog : LLBC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, LLBCSharp.BorrowChecks (LLBCSharp.toSymbolicProg prog) fd) :
    ProgSafe prog :=
  fun _fd hfd => funSafe_of_borrowChecks hbc hfd

/-- **Main Adequacy & Safety Theorem (`progAdequate_of_borrowChecks`)**:
    every borrow-checked `LLBC` program is semantically safe (`ProgAdequate`). -/
theorem progAdequate_of_borrowChecks
    {prog : LLBC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, LLBCSharp.BorrowChecks (LLBCSharp.toSymbolicProg prog) fd) :
    ProgAdequate prog :=
  progSafe_of_borrowChecks hbc

/-- Backward compatibility alias for `progAdequate_of_borrowChecks`. -/
abbrev progAdequate := @progAdequate_of_borrowChecks

/-! ## 5. Adequacy with Respect to HLLC (Section 5 of Translation Plan) -/

/-- A function `fd` in `prog` is refined by `fd_hllc` in `prog_hllc`
    (Section 5.1 of HLLC Translation Plan). -/
def FunRefinesHLLC (prog : LLBC.Prog) (prog_hllc : HLLC.Prog)
    (fd : LLBC.FunDecl) (fd_hllc : HLLC.FunDecl) : Prop :=
  prog_hllc.findFun? fd.name = some fd_hllc ∧
  fd_hllc.params.length = fd.params.length ∧
  ∃ absIds A_ext paramVals Ω₀ S K e,
    LLBCSharp.InitSym (LLBCSharp.toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀ ∧
    LLBCSharp.SymEvalStmtHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc Ω₀
      (LLBCSharp.toSymbolicStmt fd.body) S K e ∧
    K = LLBCSharp.makeFunBodyContinuations (LLBCSharp.toSymbolicFunDecl fd) S ∧
    fd_hllc.body = e ∧
    fd_hllc.name = fd.name ∧
    (∀ res ∈ S,
      (∃ Ω', res = (.panic, Ω')) ∨
      (∃ Ω' Ω₁, res = (.ret, Ω') ∧ LLBCSharp.FinalSym (LLBCSharp.toSymbolicFunDecl fd) absIds A_ext Ω₀ Ω' Ω₁ ∧ LLBCSharp.StateRel Ω' Ω₁))

/-- Program-level adequacy with respect to HLLC (Section 5.1 of HLLC Translation Plan). -/
def ProgAdequateHLLC (prog : LLBC.Prog) (prog_hllc : HLLC.Prog) : Prop :=
  ProgAdequate prog ∧
  ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, FunRefinesHLLC prog prog_hllc fd fd_hllc

/-- `BorrowChecksHLLC` implies `FunRefinesHLLC`. -/
theorem FunRefinesHLLC.of_borrowChecksHLLC {prog : LLBC.Prog} {prog_hllc : HLLC.Prog}
    {fd : LLBC.FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc
      (LLBCSharp.toSymbolicFunDecl fd) fd_hllc) :
    FunRefinesHLLC prog prog_hllc fd fd_hllc := by
  obtain ⟨hfind, hlen, absIds, A_ext, paramVals, Ω₀, S, K, e, hinit, heval, hK, hbody, hname, hres⟩ := hbc
  have hlen' : fd_hllc.params.length = fd.params.length := by
    simpa [LLBCSharp.toSymbolicFunDecl] using hlen
  exact ⟨hfind, hlen', absIds, A_ext, paramVals, Ω₀, S, K, e, hinit, heval, hK, hbody, hname, hres⟩

/-- `FunRefinesHLLC` implies `LLBCSharp.BorrowChecks`. -/
theorem borrowChecks_of_funRefinesHLLC
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl} {fd_hllc : HLLC.FunDecl}
    (hrefines : FunRefinesHLLC prog prog_hllc fd fd_hllc) :
    LLBCSharp.BorrowChecks (LLBCSharp.toSymbolicProg prog) (LLBCSharp.toSymbolicFunDecl fd) := by
  obtain ⟨_, _, absIds, A_ext, paramVals, Ω₀, S, K, e, hinit, heval, _, _, _, hres⟩ := hrefines
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, heval.toSymEvalStmt, hres⟩

/-- `ProgAdequateHLLC` implies all symbolic function declarations borrow-check. -/
theorem prog_borrowChecks_of_progAdequateHLLC
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog}
    (hadeq : ProgAdequateHLLC prog prog_hllc) :
    ∀ fd_sym ∈ LLBCSharp.toSymbolicProg prog,
      LLBCSharp.BorrowChecks (LLBCSharp.toSymbolicProg prog) fd_sym := by
  intro fd_sym hmem_sym
  obtain ⟨fd, hmem, rfl⟩ := List.mem_map.mp hmem_sym
  obtain ⟨fd_hllc, _, hrefines⟩ := hadeq.2 fd hmem
  exact borrowChecks_of_funRefinesHLLC hrefines

/-- A program where every function borrow-checks with HLLC target models is `ProgAdequateHLLC`. -/
theorem progAdequateHLLC_of_borrowChecksHLLC
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc fd fd_hllc) :
    ProgAdequateHLLC prog prog_hllc := by
  refine ⟨progAdequate_of_borrowChecks ?_, ?_⟩
  · intro fd_sharp hfd_sharp
    obtain ⟨fd_hllc, _, hbc_fd⟩ := hbc fd_sharp hfd_sharp
    exact LLBCSharp.borrowChecks_of_borrowChecksHLLC hbc_fd
  · intro fd hfd
    have hmem_sharp : LLBCSharp.toSymbolicFunDecl fd ∈ LLBCSharp.toSymbolicProg prog :=
      List.mem_map.mpr ⟨fd, hfd, rfl⟩
    obtain ⟨fd_hllc, hmem_hllc, hbc_fd⟩ := hbc (LLBCSharp.toSymbolicFunDecl fd) hmem_sharp
    exact ⟨fd_hllc, hmem_hllc, FunRefinesHLLC.of_borrowChecksHLLC hbc_fd⟩

/-- Determinism contradiction: an HLLC expression cannot simultaneously evaluate to a value
    and to panic (Theorems 4.3 & 5.1). -/
theorem hllc_val_and_panic_contradiction {prog_hllc : HLLC.Prog} {e : HLLC.Expr}
    {m₁ m₂ : Nat} {v : HLLC.Val}
    (hval : HLLC.StepEval prog_hllc m₁ e (.val v))
    (hpanic : HLLC.StepEval prog_hllc m₂ e .panic) :
    False := by
  have hval' := HLLC.StepEval.mono_fuel (Nat.le_max_left m₁ m₂) hval (fun h => by cases h)
  have hpanic' := HLLC.StepEval.mono_fuel (Nat.le_max_right m₁ m₂) hpanic (fun h => by cases h)
  have heq := HLLC.StepEval.deterministic hval' hpanic'
  nomatch heq

/-- Absence of panics derived from HLLC evaluation (Theorem 5.1 of Translation Plan).
    When an HLLC function model evaluates to a value (`.val v`), any execution of the corresponding
    concrete LLBC function cannot produce `.panic`. -/
theorem llbc_not_panic_of_hllc_eval_val
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl} {fuel : Nat} {v : HLLC.Val}
    (hadeq : ProgAdequateHLLC prog prog_hllc)
    (hmem : fd ∈ prog)
    (heval : HLLC.eval prog_hllc fuel fuel (.call fd.name []) = some (.val v)) :
    ∀ n Ω', ¬ LLBC.StepEvalStmt .llbc prog n fd.initState fd.body (.done .panic Ω') := by
  intro n Ω' hpanic
  have hstep_val := HLLC.stepEval_of_eval heval
  cases hstep_val with
  | callAbortArgs hargs => cases hargs
  | callVal hargs hfind hlen hbody_val =>
    cases hargs with
    | nil =>
      obtain ⟨fd_hllc, _hmem_hllc, hrefines⟩ := hadeq.2 fd hmem
      obtain ⟨hfind_ref, hlen_ref, _absIds, _A_ext, _paramVals, Ω₀, _S, _K, _e, hinit, heval_stmt, _hK, heq_body, _heq_name, _hres⟩ := hrefines
      have heq_fd : some fd_hllc = some _ := hfind_ref.symm.trans hfind
      injection heq_fd with heq_fd_decl
      subst heq_fd_decl
      have hparams : fd.params = [] := by
        cases h_p : fd.params with
        | nil => rfl
        | cons p ps =>
          have h1 : fd_hllc.params.length = 0 := hlen
          rw [h_p] at hlen_ref
          simp only [List.length_cons] at hlen_ref
          omega
      have hnodup : (fd.retVar :: fd.locals.map Prod.fst).Nodup := by
        cases hinit with
        | mk _ _ _ _ _ _ hnodupVars _ =>
          have hmap_locals : ((LLBCSharp.toSymbolicFunDecl fd).locals.map Prod.fst) = fd.locals.map Prod.fst := by
            simp [LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy]
          have hmap_params : ((LLBCSharp.toSymbolicFunDecl fd).params.map Prod.fst) = [] := by
            simp [LLBCSharp.toSymbolicFunDecl, hparams]
          have hret : (LLBCSharp.toSymbolicFunDecl fd).retVar = fd.retVar := rfl
          rw [hret, hmap_params, hmap_locals] at hnodupVars
          simpa using hnodupVars
      have hbc := prog_borrowChecks_of_progAdequateHLLC hadeq
      have hwt : WellTypedInput fd fd.initState := WellTypedInput.initState hparams
      have hrel₀ : LLBCSharp.StateRel (LLBCSharp.toSymbolicState fd.initState) Ω₀ := hwt.2.2.2 hinit
      have hrel : LLBCSharp.StateHLLCRel prog_hllc (LLBCSharp.toSymbolicState fd.initState) Ω₀
        (fun _ => .lit .unit) (fun _ => .lit .unit) [] := LLBCSharp.StateHLLCRel.of_stateRel hrel₀
      have hconc : (LLBCSharp.toSymbolicState fd.initState).isConcrete := LLBCSharp.toSymbolicState_isConcrete _
      have hsim := LLBCSharp.forward_simulation_llbcSharp_to_hllc hbc n hconc hwt.2.2.1 hrel heval_stmt
      rcases hsim with hdiv | ⟨Ω₁_l, _hpanic_plus, m, hm⟩ | ⟨r, Ω₁_l, _Ω₁_r, _i, _hi, hr_np, hdone_plus, _heq_S, _σ_env₁, _abs_backs₁, _ρ₁, _hrel₁⟩
      · have hdiv_llbc : LLBCSharp.StepEvalStmt .llbc (LLBCSharp.toSymbolicProg prog) n (LLBCSharp.toSymbolicState fd.initState) (LLBCSharp.toSymbolicStmt fd.body) .div :=
          (LLBCSharp.stepEvalStmt_llbcPlus_iff_llbc hconc).mp hdiv
        obtain ⟨res, _, _, hdiv_iff, _, _, heval_llbc⟩ :=
          hdiv_llbc.to_llbc fd.initState_isLLBC fd.initState_isSingleFrame
        have hres_div : res = .div := hdiv_iff.mp rfl
        subst hres_div
        simp only [LLBCSharp.ofSymbolicProg_toSymbolicProg, LLBCSharp.ofSymbolicStmt_toSymbolicStmt] at heval_llbc
        exact not_panic_and_div (PLLLBCRel.initPLState hnodup) hpanic heval_llbc
      · rw [LLBCSharp.Expr.substMany_nil] at hm
        subst heq_body
        have hparams_hllc : fd_hllc.params = [] := by
          cases h_p : fd_hllc.params with
          | nil => rfl
          | cons p ps =>
            have h1 : fd_hllc.params.length = 0 := hlen
            rw [h_p] at h1
            simp only [List.length_cons] at h1
            omega
        have hzip : (List.map Prod.fst fd_hllc.params).zip ([] : List HLLC.Val) = [] := by
          rw [hparams_hllc]; rfl
        have hsubst : fd_hllc.body.substMany [] = fd_hllc.body := rfl
        rw [hzip, hsubst] at hbody_val
        exact hllc_val_and_panic_contradiction hbody_val hm
      · have hdone_llbc : LLBCSharp.StepEvalStmt .llbc (LLBCSharp.toSymbolicProg prog) n (LLBCSharp.toSymbolicState fd.initState) (LLBCSharp.toSymbolicStmt fd.body) (.done r Ω₁_l) :=
          (LLBCSharp.stepEvalStmt_llbcPlus_iff_llbc hconc).mp hdone_plus
        obtain ⟨res, _, _, _, _, hdone_eq, heval_llbc⟩ :=
          hdone_llbc.to_llbc fd.initState_isLLBC fd.initState_isSingleFrame
        have heq_done := hdone_eq r Ω₁_l hr_np rfl
        cases res with
        | div => simp [LLBCSharp.toSymbolicStepResult] at heq_done
        | done r' Ω₁_llbc =>
          simp only [LLBCSharp.toSymbolicStepResult, LLBCSharp.StepResult.done.injEq] at heq_done
          obtain ⟨hr'_eq, _⟩ := heq_done
          simp only [LLBCSharp.ofSymbolicProg_toSymbolicProg, LLBCSharp.ofSymbolicStmt_toSymbolicStmt] at heval_llbc
          have hr'_np : r' ≠ .panic := by
            intro heq_p
            subst heq_p
            simp [LLBCSharp.toSymbolicOutcome] at hr'_eq
            subst hr'_eq
            exact hr_np rfl
          exact not_panic_and_done (PLLLBCRel.initPLState hnodup) hpanic hr'_np heval_llbc

/-- Inversion lemma for `PLLLBCStepResultRel` on a compiled `PL` panic result. -/
theorem PLLLBCStepResultRel.done_panic_inv {Ω'_pl : PL.State} {res_llbc : LLBC.StepResult}
    (h : PLLLBCStepResultRel (.done .panic Ω'_pl) res_llbc) :
    ∃ Ω'_llbc, res_llbc = .done .panic Ω'_llbc ∧ PLLLBCRel Ω'_pl Ω'_llbc := by
  generalize hres_pl : (PL.StepResult.done .panic Ω'_pl) = res_pl
  rw [hres_pl] at h
  cases h with
  | div => contradiction
  | done r hrel =>
    injection hres_pl with heq_outcome heq_state
    have heq_r : r = .panic := PL.compileOutcome_inj.mp heq_outcome.symm
    subst heq_r
    subst heq_state
    exact ⟨_, rfl, hrel⟩

/-- **End-to-End Soundness and Safety Theorem (`end_to_end_hllc_to_pl_safety`)**:
    Given an HLLC-adequate borrow-checked program `prog` (`ProgAdequateHLLC prog prog_hllc`)
    and a parameterless function `fd ∈ prog` whose pure functional HLLC translation evaluates to
    a value (`HLLC.eval prog_hllc fuel fuel (.call fd.name []) = some (.val v)`):
    1. Program safety: `prog` is semantically safe (`ProgSafe prog`).
    2. Concrete LLBC safety: `fd` never panics from its canonical initial state `fd.initState`.
    3. Compiled PL safety: compiled `PL` execution of `fd.body` is safe (`PLSafe`) and bisimilar.
    4. Compiled PL absence of panics: compiled `PL` execution never produces a panic outcome. -/
theorem end_to_end_hllc_to_pl_safety
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl} {fuel : Nat} {v : HLLC.Val}
    (hadeq : ProgAdequateHLLC prog prog_hllc)
    (hmem : fd ∈ prog)
    (hparams : fd.params = [])
    (heval : HLLC.eval prog_hllc fuel fuel (.call fd.name []) = some (.val v)) :
    ProgSafe prog ∧
    (∀ n Ω', ¬ LLBC.StepEvalStmt .llbc prog n fd.initState fd.body (.done .panic Ω')) ∧
    (∀ {Ω_pl : PL.State}, PLLLBCRel Ω_pl fd.initState →
      PLSafe (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt fd.body) ∧
      LLBCPLBisimilar prog fd.initState Ω_pl fd.body ∧
      ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
        (PL.compileLLBCToPLStmt fd.body) (.done .panic Ω'_pl)) := by
  have hsafe_prog : ProgSafe prog := hadeq.1
  have hno_panic_llbc := llbc_not_panic_of_hllc_eval_val hadeq hmem heval
  refine ⟨hsafe_prog, hno_panic_llbc, fun {Ω_pl} hrel_pl => ?_⟩
  have hwt : WellTypedInput fd fd.initState := WellTypedInput.initState hparams
  have hfun_safe := hsafe_prog fd hmem LLBCSharp.simPreservationHyp_holds hwt
  have hsafe_pl := plSafe_of_llbcSafe hrel_pl hfun_safe.1
  have hbisim := hfun_safe.2 hrel_pl
  refine ⟨hsafe_pl, hbisim, ?_⟩
  intro n Ω'_pl heval_pl
  obtain ⟨res_llbc, heval_llbc, hrel_res⟩ := hbisim.2 n (.done .panic Ω'_pl) heval_pl
  obtain ⟨Ω'_llbc, heq_llbc, _⟩ := PLLLBCStepResultRel.done_panic_inv hrel_res
  subst heq_llbc
  exact hno_panic_llbc n Ω'_llbc heval_llbc

/-- **Compiled PL Absence of Panics (`pl_not_panic_of_hllc_eval_val`)**:
    When the pure functional HLLC translation of a parameterless function `fd ∈ prog` evaluates
    to a value (`.val v`), any execution of the compiled `PL` function body from its canonical
    initial `PL` state `fd.initPLState` cannot produce `.panic`. -/
theorem pl_not_panic_of_hllc_eval_val
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl} {fuel : Nat} {v : HLLC.Val}
    (hadeq : ProgAdequateHLLC prog prog_hllc)
    (hmem : fd ∈ prog)
    (heval : HLLC.eval prog_hllc fuel fuel (.call fd.name []) = some (.val v))
    (hparams : fd.params = [] := by rfl)
    (hnodup : (fd.retVar :: fd.locals.map Prod.fst).Nodup := by decide) :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n fd.initPLState
      (PL.compileLLBCToPLStmt fd.body) (.done .panic Ω'_pl) :=
  (end_to_end_hllc_to_pl_safety hadeq hmem hparams heval).2.2 (PLLLBCRel.initPLState hnodup) |>.2.2

end LeanDev
