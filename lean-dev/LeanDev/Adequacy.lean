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

/-- Any concrete `LLBCSharp.State` `S` (`S.isConcrete`) is related to `ofSymbolicState S` via `StackRel 0 φ_top`. -/
theorem LLBCSharp.StackRel.ofSymbolicState {S : LLBCSharp.State} (hS : S.isConcrete) :
    LLBCSharp.StackRel 0 LLBCSharp.φ_top (LLBCSharp.ofSymbolicState S) S := by
  refine ⟨hS.1, LLBCSharp.ofSymbolicState_isLLBC S,
    fun x _ => by simp [LLBCSharp.φ_top, LLBCSharp.shiftVar_zero],
    fun x y h => by have := LLBCSharp.φ_top_eq_some h; cases this; simp [LLBCSharp.shiftVar_zero],
    fun sv x hgt h => by rw [LLBCSharp.φ_top_of_frame_ne_zero sv (by omega)] at h; contradiction,
    fun sv hlt _ => LLBCSharp.ofSymbolicState_isSingleFrame S sv.frame sv.name (by omega),
    fun sv hlt => LLBCSharp.φ_top_of_frame_ne_zero sv (by omega),
    fun sv hge hnone => ?_,
    fun sv₁ sv₂ y h₁ h₂ => by rw [LLBCSharp.φ_top_eq_some h₁, LLBCSharp.φ_top_eq_some h₂],
    fun u => ?_, fun sv y h => ?_, fun y hy => False.elim (hy ⟨0, y⟩ rfl)⟩
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n =>
      cases n with
      | zero => cases hnone
      | succ n => exact LLBCSharp.ofSymbolicState_isSingleFrame S (Int.ofNat (n + 1)) x (by intro h; cases h)
    | negSucc n => exfalso; change (Int.negSucc n : Int) ≥ 0 at hge; contradiction
  · change Option.Rel LLBCSharp.ValEraseRel
      ((LLBCSharp.ofSymbolicState S) (LLBCSharp.ofSymbolicIdent (.unnamed u))) (S (.unnamed u))
    rw [LLBCSharp.ofSymbolicState_apply]
    cases hget : S (.unnamed u) with
    | none => exact .none
    | some v => exact .some (LLBCSharp.ValEraseRel.ofSymbolicVal (hS.2 _ _ hget))
  · have hsv := LLBCSharp.φ_top_eq_some h; subst hsv
    change Option.Rel LLBCSharp.ValEraseRel
      ((LLBCSharp.ofSymbolicState S) (LLBCSharp.ofSymbolicIdent (.var y))) (S (.var y))
    rw [LLBCSharp.ofSymbolicState_apply]
    cases hget : S (.var y) with
    | none => exact .none
    | some v => exact .some (LLBCSharp.ValEraseRel.ofSymbolicVal (hS.2 _ _ hget))

/-- A concrete `LLBC` state `Ω_llbc` is a well-typed input for `fd`
    if there exist a stack mapping `φ` (empty on callee frames `< 0`) and a well-formed concrete
    bundled `LLBCSharp` state `S_conc` (`StackRel 0 φ Ω_llbc S_conc.Ω` and `S_conc.WF`) that
    refines any valid initial symbolic state `Ω₀` of `fd` framed by a caller frame `Ω_f` holding
    external loans (`CallFrameSubst sub Ω₀ Ω_f` and `StateRel S_conc.Ω (Ω_f.union (Ω₀.applySubst sub))`). -/
def WellTypedInput (fd : LLBC.FunDecl) (Ω_llbc : LLBC.State) : Prop :=
  ∃ (φ : LLBC.ScopedVar → Option LLBCSharp.Var) (S_conc : LLBCSharp.EnvState),
    (∀ sv, sv.frame < 0 → φ sv = none) ∧
    LLBCSharp.StackRel 0 φ Ω_llbc S_conc.Ω ∧
    S_conc.WF ∧
    ∀ {absIds : List LLBCSharp.AbsId} {A_ext : LLBCSharp.RegionVar → List LLBCSharp.Val}
      {paramVals : List LLBCSharp.Val} {Ω₀ : LLBCSharp.State},
      LLBCSharp.InitSym (LLBCSharp.toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀ →
      ∃ (Ω_f : LLBCSharp.State) (sub : LLBCSharp.IdSubst),
        LLBCSharp.CallFrameSubst sub Ω₀ Ω_f ∧
        LLBCSharp.StateRel S_conc.Ω (Ω_f.union (Ω₀.applySubst sub))

/-- Unframed specialization of `WellTypedInput` (`φ = φ_top`, `Ω_f = State.empty`, `sub = idSubst`)
    for parameterless or pure-value functions with no external caller borrows. -/
theorem WellTypedInput.of_unframed {fd : LLBC.FunDecl} {Ω_llbc : LLBC.State}
    {S_conc : LLBCSharp.EnvState}
    (hstack : LLBCSharp.StackRel 0 LLBCSharp.φ_top Ω_llbc S_conc.Ω)
    (hWF : S_conc.WF)
    (hrel : ∀ {absIds A_ext paramVals Ω₀},
      LLBCSharp.InitSym (LLBCSharp.toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀ →
      LLBCSharp.StateRel S_conc.Ω Ω₀) :
    WellTypedInput fd Ω_llbc := by
  refine ⟨LLBCSharp.φ_top, S_conc,
    fun sv hlt => LLBCSharp.φ_top_of_frame_ne_zero sv (by omega),
    hstack, hWF, fun {absIds A_ext paramVals Ω₀} hinit => ?_⟩
  refine ⟨LLBCSharp.State.empty, LLBCSharp.IdSubst.idSubst,
    LLBCSharp.CallFrameSubst.idSubst_empty Ω₀, ?_⟩
  have hunion : LLBCSharp.State.empty.union Ω₀ = Ω₀ := by ext id <;> simp
  rw [LLBCSharp.State.applySubst_idSubst, hunion]
  exact hrel hinit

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

/-- Symbolic HLLC evaluation of `s` in a borrow-checked program certifies that concrete `LLBC`
    evaluation is safe from any related concrete input state `Ω_llbc`. -/
theorem llbcSafe_of_symEvalStmt
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog}
    {S_conc : LLBCSharp.EnvState} {Ω_sharp : LLBCSharp.State} {s : LLBC.Stmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    {Ω_llbc : LLBC.State}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc fd fd_hllc)
    (heval_sym : LLBCSharp.SymEvalStmtHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc Ω_sharp
      (LLBCSharp.toSymbolicStmt s) S K e)
    (hstack : LLBCSharp.StackRel 0 LLBCSharp.φ_top Ω_llbc S_conc.Ω)
    (hWF : S_conc.WF)
    (hrel : LLBCSharp.StateRel S_conc.Ω Ω_sharp) :
    LLBCSafe prog Ω_llbc s := by
  intro n
  rcases LLBCSharp.forward_simulation_llbcSharp_to_llbc_compiled hbc hstack hWF hrel heval_sym n with
    hdiv | ⟨Ω₁, _, hpanic⟩ | ⟨r, Ω₁, _, _, _, _, hdone, _, _, _⟩
  · exact ⟨.div, hdiv⟩
  · exact ⟨.done .panic Ω₁, hpanic⟩
  · exact ⟨.done r Ω₁, hdone⟩

/-- Alias for `llbcSafe_of_symEvalStmt`. -/
abbrev llbcSafe_of_symEvalStmtHLLC := @llbcSafe_of_symEvalStmt

/-- **Theorem 4.2 (`backward_simulation_pl_to_llbc_of_borrowChecks`, Section 4 of arXiv:2404.02680)**:
    Given an HLLC borrow-checked program `LLBCSharp.toSymbolicProg prog`, related concrete states
    `PLLLBCRel Ω_pl Ω_llbc` and `LLBCSharp.StackRel 0 LLBCSharp.φ_top Ω_llbc S_conc.Ω`, and a symbolic
    evaluation certificate `LLBCSharp.SymEvalStmtHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc Ω_sharp (LLBCSharp.toSymbolicStmt s) S K e`
    from `LLBCSharp.StateRel S_conc.Ω Ω_sharp`,
    any `PL` execution `Ω_pl ⊢_{pl} compileLLBCToPLStmt s ⇝^n res_pl` is safe and corresponds to
    an `LLBC` execution `Ω_llbc ⊢_{llbc} s ⇝^n res_llbc` satisfying `PLLLBCStepResultRel res_pl res_llbc`. -/
theorem backward_simulation_pl_to_llbc_of_borrowChecks
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog} {n : Nat}
    {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {S_conc : LLBCSharp.EnvState} {Ω_sharp : LLBCSharp.State}
    {s : LLBC.Stmt} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K : List HLLC.Expr} {e : HLLC.Expr} {res_pl : PL.StepResult}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc fd fd_hllc)
    (hrel_pl : PLLLBCRel Ω_pl Ω_llbc)
    (hstack : LLBCSharp.StackRel 0 LLBCSharp.φ_top Ω_llbc S_conc.Ω)
    (hWF : S_conc.WF)
    (hrel_sharp : LLBCSharp.StateRel S_conc.Ω Ω_sharp)
    (heval_sharp : LLBCSharp.SymEvalStmtHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc Ω_sharp
      (LLBCSharp.toSymbolicStmt s) S K e)
    (heval_pl : PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
      (PL.compileLLBCToPLStmt s) res_pl) :
    (res_pl = .div ∧ LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div) ∨
    (∃ Ω₁_pl Ω₁_llbc,
      res_pl = .done .panic Ω₁_pl ∧
      PLLLBCRel Ω₁_pl Ω₁_llbc ∧
      LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc)) ∨
    (∃ r Ω₁_pl Ω₁_llbc Ω₁_conc Ω₁_sharp,
      r ≠ .panic ∧
      res_pl = .done (PL.compileOutcome r) Ω₁_pl ∧
      PLLLBCRel Ω₁_pl Ω₁_llbc ∧
      LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₁_llbc) ∧
      LLBCSharp.StackRel 0 LLBCSharp.φ_top Ω₁_llbc Ω₁_conc ∧
      LLBCSharp.StateRel Ω₁_conc Ω₁_sharp ∧
      (LLBCSharp.toSymbolicOutcome r, Ω₁_sharp) ∈ S) := by
  rcases LLBCSharp.forward_simulation_llbcSharp_to_llbc_compiled hbc hstack hWF hrel_sharp heval_sharp n with
    hdiv_llbc | ⟨Ω₁_llbc, _, hpanic_llbc⟩ |
    ⟨r, Ω₁_llbc, Ω₁_conc, Ω₁_sharp, hr_np, _, hdone_llbc, hstack₁, hrel₁_sharp, hmem⟩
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
      exact Or.inr (Or.inr ⟨r, Ω₁_pl, Ω₁_llbc, Ω₁_conc, Ω₁_sharp,
        hr_np, rfl, hrel₁_pl, hdone_llbc, hstack₁, hrel₁_sharp, hmem⟩)

/-- Alias for `backward_simulation_pl_to_llbc_of_borrowChecks`. -/
abbrev backward_simulation_pl_to_llbc_of_borrowChecksHLLC :=
  @backward_simulation_pl_to_llbc_of_borrowChecks

/-- Framed generalization of `llbcSafe_of_symEvalStmt` supporting a caller frame `Ω_f` and
    call-frame substitution `sub` (`CallFrameSubst sub Ω_sharp Ω_f`). -/
theorem llbcSafe_of_symEvalStmt_framed
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog}
    {φ : LLBC.ScopedVar → Option LLBCSharp.Var}
    {S_conc : LLBCSharp.EnvState} {Ω_f Ω_sharp : LLBCSharp.State} {sub : LLBCSharp.IdSubst}
    {s : LLBC.Stmt} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K : List HLLC.Expr} {e : HLLC.Expr} {Ω_llbc : LLBC.State}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc fd fd_hllc)
    (heval_sym : LLBCSharp.SymEvalStmtHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc Ω_sharp
      (LLBCSharp.toSymbolicStmt s) S K e)
    (hcc : ∀ sv, sv.frame < 0 → φ sv = none)
    (hstack : LLBCSharp.StackRel 0 φ Ω_llbc S_conc.Ω)
    (hWF : S_conc.WF)
    (hcall : LLBCSharp.CallFrameSubst sub Ω_sharp Ω_f)
    (hrel : LLBCSharp.StateRel S_conc.Ω (Ω_f.union (Ω_sharp.applySubst sub))) :
    LLBCSafe prog Ω_llbc s := by
  intro n
  rcases LLBCSharp.forward_simulation_llbcSharp_to_llbc_framed_compiled
    hbc hcc hstack hWF hcall hrel heval_sym n with
    hdiv | ⟨Ω₁, _, hpanic⟩ | ⟨r, Ω₁, _, _, _, _, hdone, _, _, _⟩
  · exact ⟨.div, hdiv⟩
  · exact ⟨.done .panic Ω₁, hpanic⟩
  · exact ⟨.done r Ω₁, hdone⟩

/-- **Framed Theorem 4.2 (`backward_simulation_pl_to_llbc_of_borrowChecks_framed`)**:
    Generalizes `backward_simulation_pl_to_llbc_of_borrowChecks` with a caller frame `Ω_f` and
    call-frame substitution `sub` (`CallFrameSubst sub Ω_sharp Ω_f`). -/
theorem backward_simulation_pl_to_llbc_of_borrowChecks_framed
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog} {n : Nat}
    {φ : LLBC.ScopedVar → Option LLBCSharp.Var}
    {Ω_pl : PL.State} {Ω_llbc : LLBC.State} {S_conc : LLBCSharp.EnvState}
    {Ω_f Ω_sharp : LLBCSharp.State} {sub : LLBCSharp.IdSubst}
    {s : LLBC.Stmt} {S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {K : List HLLC.Expr} {e : HLLC.Expr} {res_pl : PL.StepResult}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc fd fd_hllc)
    (hrel_pl : PLLLBCRel Ω_pl Ω_llbc)
    (hcc : ∀ sv, sv.frame < 0 → φ sv = none)
    (hstack : LLBCSharp.StackRel 0 φ Ω_llbc S_conc.Ω)
    (hWF : S_conc.WF)
    (hcall : LLBCSharp.CallFrameSubst sub Ω_sharp Ω_f)
    (hrel_sharp : LLBCSharp.StateRel S_conc.Ω (Ω_f.union (Ω_sharp.applySubst sub)))
    (heval_sharp : LLBCSharp.SymEvalStmtHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc Ω_sharp
      (LLBCSharp.toSymbolicStmt s) S K e)
    (heval_pl : PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
      (PL.compileLLBCToPLStmt s) res_pl) :
    (res_pl = .div ∧ LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div) ∨
    (∃ Ω₁_pl Ω₁_llbc,
      res_pl = .done .panic Ω₁_pl ∧
      PLLLBCRel Ω₁_pl Ω₁_llbc ∧
      LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc)) ∨
    (∃ r Ω₁_pl Ω₁_llbc Ω₁_conc Ω₁_sharp,
      r ≠ .panic ∧
      res_pl = .done (PL.compileOutcome r) Ω₁_pl ∧
      PLLLBCRel Ω₁_pl Ω₁_llbc ∧
      LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₁_llbc) ∧
      LLBCSharp.StackRel 0 φ Ω₁_llbc Ω₁_conc ∧
      LLBCSharp.StateRel Ω₁_conc (Ω_f.union (Ω₁_sharp.applySubst sub)) ∧
      (LLBCSharp.toSymbolicOutcome r, Ω₁_sharp) ∈ S) := by
  rcases LLBCSharp.forward_simulation_llbcSharp_to_llbc_framed_compiled
    hbc hcc hstack hWF hcall hrel_sharp heval_sharp n with
    hdiv_llbc | ⟨Ω₁_llbc, _, hpanic_llbc⟩ |
    ⟨r, Ω₁_llbc, Ω₁_conc, Ω₁_sharp, hr_np, _, hdone_llbc, hstack₁, hrel₁_sharp, hmem⟩
  · obtain ⟨res_pl₀, heval_pl₀, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel_pl hdiv_llbc
    cases PL.StepEvalStmt.deterministic heval_pl heval_pl₀
    cases hres_rel with | div => exact Or.inl ⟨rfl, hdiv_llbc⟩
  · obtain ⟨res_pl₀, heval_pl₀, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel_pl hpanic_llbc
    cases PL.StepEvalStmt.deterministic heval_pl heval_pl₀
    cases hres_rel with | @done _ Ω₁_pl _ hrel₁_pl =>
      exact Or.inr (Or.inl ⟨Ω₁_pl, Ω₁_llbc, rfl, hrel₁_pl, hpanic_llbc⟩)
  · obtain ⟨res_pl₀, heval_pl₀, hres_rel⟩ := stepEvalStmt_llbc_to_pl hrel_pl hdone_llbc
    cases PL.StepEvalStmt.deterministic heval_pl heval_pl₀
    cases hres_rel with | @done _ Ω₁_pl _ hrel₁_pl =>
      exact Or.inr (Or.inr ⟨r, Ω₁_pl, Ω₁_llbc, Ω₁_conc, Ω₁_sharp,
        hr_np, rfl, hrel₁_pl, hdone_llbc, hstack₁, hrel₁_sharp, hmem⟩)

/-! ## 4. Function and Program Safety (Theorems 4.1 & 4.2) -/

/-- **Function-level semantic safety (`FunSafe`)** (Theorems 4.1 & 4.2 of arXiv:2404.02680):
    A function `fd ∈ prog` is semantically safe if for every well-typed concrete input state `Ω_llbc`:
    - Concrete `LLBC` execution of `fd.body` is safe (`LLBCSafe prog Ω_llbc fd.body`); and
    - For every related `PL` state `Ω_pl` (`PLLLBCRel Ω_pl Ω_llbc`), concrete `LLBC` and compiled `PL`
      executions are bisimilar (`LLBCPLBisimilar prog Ω_llbc Ω_pl fd.body`).
    (Note that `PL` safety follows as a corollary from `LLBCSafe` and `LLBCPLBisimilar` via
    `plSafe_of_llbcSafe`.) -/
def FunSafe (prog : LLBC.Prog) (fd : LLBC.FunDecl) : Prop :=
  ∀ {Ω_llbc : LLBC.State},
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

theorem envWF_bindBotVars {Ω : LLBCSharp.State} {ρ : LLBCSharp.HLLCEnv}
    (hS : (LLBCSharp.EnvState.ofState Ω ρ).WF)
    (vars : List (LLBCSharp.Var × LLBCSharp.Ty))
    (hnoLoans : ∀ x τ w, (x, τ) ∈ vars → Ω (.var x) = some w →
      ∀ ℓ, w.containsLoanShr ℓ = Bool.false ∧ w.containsLoanMut ℓ = Bool.false) :
    (LLBCSharp.EnvState.ofState (Ω.bindBotVars vars) ρ).WF := by
  induction vars generalizing Ω with
  | nil => exact hS
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    refine ih (hS.set_bot (.var x) τ (fun w hw => hnoLoans x τ w List.mem_cons_self hw)) ?_
    intro x' τ' w hmem hw ℓ
    by_cases heq : (.var x' : LLBCSharp.Ident) = .var x
    · rw [heq, LLBCSharp.State.set_self] at hw; cases hw; exact ⟨rfl, rfl⟩
    · rw [LLBCSharp.State.set_ne _ _ heq] at hw
      exact hnoLoans x' τ' w (List.mem_cons_of_mem _ hmem) hw ℓ

/-- The base initial bundled symbolic state `initSymState [] []` of a parameterless function `fd`
    (`fd.params = []`) is well-formed. -/
theorem initSymState_nil_wf {fd : LLBC.FunDecl} (hparams : fd.params = []) :
    (LLBCSharp.EnvState.ofState ((LLBCSharp.toSymbolicFunDecl fd).initSymState [] [])
      LLBCSharp.HLLCEnv.empty).WF := by
  have hparams_sym : (LLBCSharp.toSymbolicFunDecl fd).params = [] := by
    simp [LLBCSharp.toSymbolicFunDecl, hparams]
  simp only [LLBCSharp.FunDecl.initSymState, hparams_sym,
    LLBCSharp.State.pushAbsList, List.append_nil]
  refine (envWF_bindBotVars LLBCSharp.EnvState.WF.empty (LLBCSharp.toSymbolicFunDecl fd).locals
    (fun _ _ _ _ hw => by rw [LLBCSharp.State.empty_apply] at hw; cases hw)).set_bot
    (.var (LLBCSharp.toSymbolicFunDecl fd).retVar) (LLBCSharp.toSymbolicFunDecl fd).retTy ?_
  intro w hw ℓ
  rcases bindBotVars_get_eq hw with ⟨_, rfl⟩ | hemp
  · exact ⟨rfl, rfl⟩
  · rw [LLBCSharp.State.empty_apply] at hemp; cases hemp

/-- Any valid initial symbolic state `Ω₀` of a parameterless function `fd` (`InitSym`) refines
    `fd`'s base initial state `initSymState [] []` (which only lacks the empty region abstractions). -/
theorem stateRel_initSymState_nil_of_initSym {fd : LLBC.FunDecl} (hparams : fd.params = [])
    {absIds : List LLBCSharp.AbsId} {A_ext : LLBCSharp.RegionVar → List LLBCSharp.Val}
    {paramVals : List LLBCSharp.Val} {Ω₀ : LLBCSharp.State}
    (hinit : LLBCSharp.InitSym (LLBCSharp.toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀) :
    LLBCSharp.StateRel ((LLBCSharp.toSymbolicFunDecl fd).initSymState [] []) Ω₀ := by
  have hparams_sym : (LLBCSharp.toSymbolicFunDecl fd).params = [] := by
    simp [LLBCSharp.toSymbolicFunDecl, hparams]
  let S_base : LLBCSharp.EnvState :=
    LLBCSharp.EnvState.ofState ((LLBCSharp.toSymbolicFunDecl fd).initSymState [] []) LLBCSharp.HLLCEnv.empty
  have ⟨hlen, hnodup, hext, hvals, hΩ₀⟩ :=
    LLBCSharp.InitSym.eq_of_params_nil hparams_sym hinit
  subst hΩ₀
  let As := (absIds.zip (LLBCSharp.toSymbolicFunDecl fd).regions).map (fun (id, ρ) =>
    { absId := id, regions := [ρ], vals := [] : LLBCSharp.RegionAbs })
  have hinit_push : (LLBCSharp.toSymbolicFunDecl fd).initSymState [] As =
      S_base.Ω.pushAbsList As := by
    simp [S_base, LLBCSharp.EnvState.ofState, LLBCSharp.FunDecl.initSymState]
  rw [hinit_push]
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
  have hfresh : ∀ A ∈ As, S_base.FreshAbsId A.absId := by
    intro A _
    apply LLBCSharp.State.FreshAbsId.of_abs_nil
    simp [S_base, LLBCSharp.EnvState.ofState, LLBCSharp.FunDecl.initSymState]
  obtain ⟨ρ', hrel_env⟩ := LLBCSharp.StateRelEnv.le_intro_empty_absList hempty hnodup_ids hfresh
  exact hrel_env.toStateRel

/-- A parameterless function `fd` (`fd.params = []`) accepts any pure `LLBC` state related via
    `StackRel 0 φ_top` to `fd`'s base initial state `(toSymbolicFunDecl fd).initSymState [] []`. -/
theorem WellTypedInput.of_params_nil {fd : LLBC.FunDecl} {Ω_llbc : LLBC.State}
    (hparams : fd.params = [])
    (hstack : LLBCSharp.StackRel 0 LLBCSharp.φ_top Ω_llbc
      ((LLBCSharp.toSymbolicFunDecl fd).initSymState [] [])) :
    WellTypedInput fd Ω_llbc :=
  WellTypedInput.of_unframed hstack (initSymState_nil_wf hparams)
    (fun hinit => stateRel_initSymState_nil_of_initSym hparams hinit)

/-- The canonical initial state `fd.initState` of a parameterless function `fd` is a well-typed input. -/
theorem WellTypedInput.initState {fd : LLBC.FunDecl} (hparams : fd.params = []) :
    WellTypedInput fd fd.initState :=
  WellTypedInput.of_params_nil hparams (LLBCSharp.StackRel.initState hparams)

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

/-! ## 5. Adequacy with Respect to HLLC (Section 5 of Translation Plan) -/

/-- Determinism contradiction: an HLLC expression cannot simultaneously evaluate to a value
    and to panic (Theorems 4.3 & 5.1). -/
theorem hllc_val_and_panic_contradiction {prog_hllc : HLLC.Prog} {e : HLLC.Expr}
    {m₁ m₂ : Nat} {v : HLLC.Val}
    (hval : HLLC.StepEval prog_hllc m₁ e (.val v))
    (hpanic : HLLC.StepEval prog_hllc m₂ e .panic) :
    False := by
  have hval := hval.mono_fuel (n' := max m₁ m₂) (by omega) (by grind)
  have hpanic := hpanic.mono_fuel (n' := max m₁ m₂) (by omega) (by grind)
  cases hval.deterministic hpanic

/-- A function `fd ∈ prog` borrow-checked against HLLC (`BorrowChecksHLLC`) is semantically safe
    (`FunSafe`). -/
theorem funSafe_of_borrowChecksHLLC
    {prog : LLBC.Prog} {prog_hllc_raw : HLLC.Prog} {fd : LLBC.FunDecl}
    (hbc : ∀ fd' ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd' fd_hllc)
    (hfd : fd ∈ prog) :
    FunSafe prog fd := by
  have hmem : LLBCSharp.toSymbolicFunDecl fd ∈ LLBCSharp.toSymbolicProg prog :=
    List.mem_map.mpr ⟨fd, hfd, rfl⟩
  obtain ⟨fd_hllc, _, hbc_fd⟩ := hbc (LLBCSharp.toSymbolicFunDecl fd) hmem
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval_body, _⟩ := hbc_fd
  intro Ω_llbc hwt
  rcases hwt with ⟨φ, S_conc, hcc, hstack, hWF, hinit_rel⟩
  obtain ⟨Ω_f, sub, hcall, hrel⟩ := hinit_rel hinit
  have hsafe_llbc : LLBCSafe prog Ω_llbc fd.body :=
    llbcSafe_of_symEvalStmt_framed hbc heval_body hcc hstack hWF hcall hrel
  exact ⟨hsafe_llbc, fun {Ω_pl} hrel => llbcPLBisimilar_of_llbcSafe hrel hsafe_llbc⟩

/-- A program whose functions all borrow-check against HLLC (`BorrowChecksHLLC`) is semantically
    safe (`ProgSafe`). -/
theorem progSafe_of_borrowChecksHLLC
    {prog : LLBC.Prog} {prog_hllc_raw : HLLC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd fd_hllc) :
    ProgSafe prog :=
  fun _fd hfd => funSafe_of_borrowChecksHLLC hbc hfd

/-- **Main Adequacy & Safety Theorem (`progAdequate_of_borrowChecksHLLC`)**:
    every `LLBC` program borrow-checked against the HLLC semantics (`BorrowChecksHLLC`) is
    semantically safe (`ProgAdequate`). -/
theorem progAdequate_of_borrowChecksHLLC
    {prog : LLBC.Prog} {prog_hllc_raw : HLLC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd fd_hllc) :
    ProgAdequate prog :=
  progSafe_of_borrowChecksHLLC hbc

/-- Alias for `progAdequate_of_borrowChecksHLLC`. -/
abbrev progAdequate := @progAdequate_of_borrowChecksHLLC

private theorem forall₂_of_all_mem_names_eq {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (hname_of_R : ∀ {a b}, R a b → g b = f a)
    {xs : List α} {ys : List β}
    (hall : ∀ a ∈ xs, ∃ b ∈ ys, R a b)
    (hnodup : (xs.map f).Nodup)
    (hnames : ys.map g = xs.map f) :
    List.Forall₂ R xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons _ _ => simp at hnames
  | cons a xs ih =>
    cases ys with
    | nil => simp at hnames
    | cons b ys =>
      simp only [List.map_cons, List.cons.injEq] at hnames
      simp only [List.map_cons, List.nodup_cons] at hnodup
      obtain ⟨b', hb'_mem, hR⟩ := hall a List.mem_cons_self
      have hgb' : g b' = f a := hname_of_R hR
      rcases List.mem_cons.mp hb'_mem with rfl | hb'_tl
      · refine .cons hR (ih (fun a' ha' => ?_) hnodup.2 hnames.2)
        obtain ⟨b₂, hb₂_mem, hR₂⟩ := hall a' (List.mem_cons_of_mem _ ha')
        rcases List.mem_cons.mp hb₂_mem with rfl | hb₂_tl
        · exfalso
          have hfa' : f a' ∈ xs.map f := List.mem_map_of_mem ha'
          rw [← hname_of_R hR₂, hnames.1] at hfa'
          exact hnodup.1 hfa'
        · exact ⟨b₂, hb₂_tl, hR₂⟩
      · exfalso
        have hgb'_tl : g b' ∈ ys.map g := List.mem_map_of_mem hb'_tl
        rw [hgb', hnames.2] at hgb'_tl
        exact hnodup.1 hgb'_tl

/-- Program-level adequacy with respect to HLLC (raw or simplified):
    The source program has pairwise distinct function names, is safe and bisimilar to compiled `PL`
    (`ProgAdequate prog`), and `prog_hllc` is (or simplifies) a raw HLLC program `prog_hllc_raw`
    whose declarations correspond 1-to-1 (`List.Forall₂`) with `toSymbolicProg prog` via `BorrowChecksHLLC`. -/
def ProgAdequateHLLC (prog : LLBC.Prog) (prog_hllc : HLLC.Prog) : Prop :=
  ProgAdequate prog ∧
  (prog.map LLBC.FunDecl.name).Nodup ∧
  ∃ prog_hllc_raw : HLLC.Prog,
    (prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw) ∧
    List.Forall₂ (LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw)
      (LLBCSharp.toSymbolicProg prog) prog_hllc_raw

private theorem toSymbolicProg_map_name (prog : LLBC.Prog) :
    (LLBCSharp.toSymbolicProg prog).map LLBCSharp.FunDecl.name = prog.map LLBC.FunDecl.name := by
  induction prog with
  | nil => rfl
  | cons hd tl _ => simp [LLBCSharp.toSymbolicProg, LLBCSharp.toSymbolicFunDecl]

private theorem forall₂_imp_all_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ a ∈ xs, ∃ b ∈ ys, R a b := by
  induction h with
  | nil => intro _ ha; nomatch ha
  | cons hhd _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | htl
    · exact ⟨_, List.mem_cons_self, hhd⟩
    · obtain ⟨b, hb, hR⟩ := ih a htl
      exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

/-- A program where every function borrow-checks with raw HLLC target models `prog_hllc_raw`
    satisfies `ProgAdequateHLLC prog prog_hllc_raw`. -/
theorem progAdequateHLLC_of_borrowChecksHLLC_raw
    {prog : LLBC.Prog} {prog_hllc_raw : HLLC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd fd_hllc)
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LLBC.FunDecl.name := by
      first | rfl | decide) :
    ProgAdequateHLLC prog prog_hllc_raw :=
  ⟨progAdequate_of_borrowChecksHLLC hbc, hnodup, prog_hllc_raw, Or.inl rfl,
    forall₂_of_all_mem_names_eq
      (fun hR => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hname, _⟩ := hR; exact hname)
      hbc (by rwa [toSymbolicProg_map_name]) (by rwa [toSymbolicProg_map_name])⟩

/-- A program where every function borrow-checks with HLLC target models `prog_hllc_raw`
    satisfies `ProgAdequateHLLC prog prog_hllc` (both when `prog_hllc = prog_hllc_raw` and
    when `prog_hllc = HLLC.simplifyProg prog_hllc_raw`). -/
theorem progAdequateHLLC_of_borrowChecksHLLC
    {prog : LLBC.Prog} {prog_hllc_raw prog_hllc : HLLC.Prog}
    (hbc : ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
      LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd fd_hllc)
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hnames : prog_hllc_raw.map HLLC.FunDecl.name = prog.map LLBC.FunDecl.name := by
      first | rfl | decide) :
    ProgAdequateHLLC prog prog_hllc :=
  ⟨progAdequate_of_borrowChecksHLLC hbc, hnodup, prog_hllc_raw, hprog,
    forall₂_of_all_mem_names_eq
      (fun hR => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hname, _⟩ := hR; exact hname)
      hbc (by rwa [toSymbolicProg_map_name]) (by rwa [toSymbolicProg_map_name])⟩

/-- Alias for `progAdequateHLLC_of_borrowChecksHLLC`. -/
abbrev progAdequateHLLC := @progAdequateHLLC_of_borrowChecksHLLC

/-- `ProgAdequateHLLC` implies all symbolic function declarations borrow-check against HLLC. -/
theorem prog_borrowChecks_of_progAdequateHLLC
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog}
    (hadeq : ProgAdequateHLLC prog prog_hllc) :
    ∃ prog_hllc_raw : HLLC.Prog,
      (prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw) ∧
      ∀ fd ∈ LLBCSharp.toSymbolicProg prog, ∃ fd_hllc ∈ prog_hllc_raw,
        LLBCSharp.BorrowChecksHLLC (LLBCSharp.toSymbolicProg prog) prog_hllc_raw fd fd_hllc := by
  obtain ⟨_, _, prog_hllc_raw, hprog, hfa⟩ := hadeq
  exact ⟨prog_hllc_raw, hprog, forall₂_imp_all_mem hfa⟩

/-- `ProgAdequateHLLC` implies the underlying program is `ProgAdequate`. -/
theorem progAdequate_of_progAdequateHLLC
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog}
    (hadeq : ProgAdequateHLLC prog prog_hllc) :
    ProgAdequate prog :=
  hadeq.1

/-! ## 6. Panic-Freedom Transfer from HLLC Evaluation (`llbc_not_panic_of_hllc_eval_val` & `pl_not_panic_of_hllc_eval_val`) -/

private theorem findFun?_toSymbolicProg_of_mem {prog : LLBC.Prog} {fd : LLBC.FunDecl}
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup)
    (hmem : fd ∈ prog) :
    (LLBCSharp.toSymbolicProg prog).findFun? fd.name = some (LLBCSharp.toSymbolicFunDecl fd) := by
  induction prog with
  | nil => nomatch hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [LLBCSharp.toSymbolicProg, List.map_cons, LLBCSharp.Prog.findFun?, List.find?_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hname : (LLBCSharp.toSymbolicFunDecl fd).name = fd.name := rfl
      simp [hname]
    · have hne : ((LLBCSharp.toSymbolicFunDecl hd).name == fd.name) = Bool.false := by
        apply beq_false_of_ne
        intro hEq
        have hEq' : hd.name = fd.name := hEq
        exact hnodup.1 (hEq' ▸ List.mem_map_of_mem htl)
      rw [hne]
      exact ih hnodup.2 htl

private theorem simplify_call_nil (fn : LLBC.FunName) :
    HLLC.simplify (.call fn []) = .call fn [] := by
  rw [HLLC.simplify_call, List.map_nil, HLLC.simplifyHead_eq]

private theorem hllc_eval_val_and_raw_panic_contradiction
    {prog_hllc_raw prog_hllc prog_hllc_ev : HLLC.Prog}
    {fn : LLBC.FunName} {fuel₁ fuel₂ m_panic : Nat} {v : HLLC.Val}
    (hprog : prog_hllc = prog_hllc_raw ∨ prog_hllc = HLLC.simplifyProg prog_hllc_raw)
    (hprog_ev : prog_hllc_ev = prog_hllc ∨ HLLC.simplifyProg prog_hllc_ev = prog_hllc)
    (heval : HLLC.eval prog_hllc_ev fuel₁ fuel₂ (.call fn []) = some (.val v))
    (hpanic_raw : HLLC.StepEval prog_hllc_raw m_panic (.call fn []) .panic) :
    False := by
  have hstep_ev : HLLC.StepEval prog_hllc_ev fuel₂ (.call fn []) (.val v) :=
    HLLC.stepEval_of_eval heval
  have ⟨m_val, v', hval_hllc⟩ : ∃ m_val v', HLLC.StepEval prog_hllc m_val (.call fn []) (.val v') := by
    rcases hprog_ev with rfl | rfl
    · exact ⟨fuel₂, v, hstep_ev⟩
    · obtain ⟨v', hv', _⟩ := HLLC.stepEval_simplify_val_sim hstep_ev
      rw [simplify_call_nil] at hv'
      exact ⟨fuel₂, v', hv'⟩
  have hpanic_hllc : HLLC.StepEval prog_hllc m_panic (.call fn []) .panic := by
    rcases hprog with rfl | rfl
    · exact hpanic_raw
    · have hp := HLLC.stepEval_simplify_panic hpanic_raw
      rwa [simplify_call_nil] at hp
  exact hllc_val_and_panic_contradiction hval_hllc hpanic_hllc

/-- **Absence of panics derived from HLLC evaluation (Theorem 5.1 of the Translation Plan)**:
    if the pure functional HLLC model of a parameterless function `fd ∈ prog` of an HLLC-adequate
    program (`ProgAdequateHLLC prog prog_hllc`) evaluates to a value (`HLLC.eval ... = some (.val v)`,
    on `prog_hllc` itself or on its unsimplified source), then no concrete `LLBC` execution of
    `fd.body` from the canonical initial state `fd.initState` panics. -/
theorem llbc_not_panic_of_hllc_eval_val
    {prog : LLBC.Prog} {prog_hllc prog_hllc_ev : HLLC.Prog} {fd : LLBC.FunDecl}
    {fuel₁ fuel₂ : Nat} {v : HLLC.Val}
    (hadeq : ProgAdequateHLLC prog prog_hllc)
    (hmem : fd ∈ prog)
    (heval : HLLC.eval prog_hllc_ev fuel₁ fuel₂ (.call fd.name []) = some (.val v))
    (hparams : fd.params = [] := by rfl)
    (hnodup_vars : (fd.retVar :: fd.locals.map Prod.fst).Nodup := by decide)
    (hprog_ev : prog_hllc_ev = prog_hllc ∨ HLLC.simplifyProg prog_hllc_ev = prog_hllc := by
      first | exact Or.inl rfl | exact Or.inr rfl) :
    ∀ n Ω', ¬ LLBC.StepEvalStmt .llbc prog n fd.initState fd.body (.done .panic Ω') := by
  intro n Ω' hpanic
  obtain ⟨_, hnodup, prog_hllc_raw, hprog, hfa⟩ := hadeq
  have hparams_sym : (LLBCSharp.toSymbolicFunDecl fd).params = [] := by
    simp [LLBCSharp.toSymbolicFunDecl, hparams]
  have hbody_eq : (LLBCSharp.toSymbolicFunDecl fd).body = LLBCSharp.toSymbolicStmt fd.body := rfl
  let S_base : LLBCSharp.EnvState :=
    LLBCSharp.EnvState.ofState ((LLBCSharp.toSymbolicFunDecl fd).initSymState [] []) LLBCSharp.HLLCEnv.empty
  have hstack : LLBCSharp.StackRel 0 LLBCSharp.φ_top fd.initState S_base.Ω :=
    LLBCSharp.StackRel.initState hparams
  have hrel_pl := PLLLBCRel.initPLState hnodup_vars
  rcases LLBCSharp.borrowChecksHLLC_body_sim hfa (findFun?_toSymbolicProg_of_mem hnodup hmem)
      hparams_sym n hstack.isConcrete (initSymState_nil_wf hparams) with
    hdiv | ⟨_, m, hm⟩ | ⟨r, S₁, hr_np, hdone⟩
  · rw [hbody_eq] at hdiv
    obtain ⟨res, _, _, hdiv_iff, _, _, heval_llbc⟩ := hdiv.to_llbc hstack
    rw [hdiv_iff.mp rfl] at heval_llbc
    simp only [LLBCSharp.ofSymbolicProg_toSymbolicProg, LLBCSharp.ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    exact not_panic_and_div hrel_pl hpanic heval_llbc
  · exact hllc_eval_val_and_raw_panic_contradiction hprog hprog_ev heval hm
  · rw [hbody_eq] at hdone
    obtain ⟨res, _, _, _, _, hdone_ex, heval_llbc⟩ := hdone.to_llbc hstack
    obtain ⟨Ω₁, rfl, _⟩ := hdone_ex r S₁ hr_np rfl
    simp only [LLBCSharp.ofSymbolicProg_toSymbolicProg, LLBCSharp.ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    have hr_np' : LLBCSharp.ofSymbolicOutcome r ≠ .panic := by
      cases r <;> simp [LLBCSharp.ofSymbolicOutcome] at hr_np ⊢
    exact not_panic_and_done hrel_pl hpanic hr_np' heval_llbc

/-- **End-to-End Soundness and Safety Theorem (`end_to_end_hllc_to_pl_safety`)**:
    Given an HLLC-adequate borrow-checked program `prog` (`ProgAdequateHLLC prog prog_hllc`) and a
    parameterless function `fd ∈ prog` whose pure functional HLLC translation evaluates to a value:
    1. Program safety: `prog` is semantically safe (`ProgSafe prog`).
    2. Concrete LLBC safety: `fd` never panics from its canonical initial state `fd.initState`.
    3. Compiled PL safety: compiled `PL` execution of `fd.body` is safe (`PLSafe`) and bisimilar.
    4. Compiled PL absence of panics: compiled `PL` execution never produces a panic outcome. -/
theorem end_to_end_hllc_to_pl_safety
    {prog : LLBC.Prog} {prog_hllc prog_hllc_ev : HLLC.Prog} {fd : LLBC.FunDecl}
    {fuel₁ fuel₂ : Nat} {v : HLLC.Val}
    (hadeq : ProgAdequateHLLC prog prog_hllc)
    (hmem : fd ∈ prog)
    (hparams : fd.params = [])
    (heval : HLLC.eval prog_hllc_ev fuel₁ fuel₂ (.call fd.name []) = some (.val v))
    (hnodup_vars : (fd.retVar :: fd.locals.map Prod.fst).Nodup := by decide)
    (hprog_ev : prog_hllc_ev = prog_hllc ∨ HLLC.simplifyProg prog_hllc_ev = prog_hllc := by
      first | exact Or.inl rfl | exact Or.inr rfl) :
    ProgSafe prog ∧
    (∀ n Ω', ¬ LLBC.StepEvalStmt .llbc prog n fd.initState fd.body (.done .panic Ω')) ∧
    (∀ {Ω_pl : PL.State}, PLLLBCRel Ω_pl fd.initState →
      PLSafe (PL.compileLLBCToPLProg prog) Ω_pl (PL.compileLLBCToPLStmt fd.body) ∧
      LLBCPLBisimilar prog fd.initState Ω_pl fd.body ∧
      ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n Ω_pl
        (PL.compileLLBCToPLStmt fd.body) (.done .panic Ω'_pl)) := by
  have hsafe_prog : ProgSafe prog := hadeq.1
  have hno_panic_llbc := llbc_not_panic_of_hllc_eval_val hadeq hmem heval hparams hnodup_vars hprog_ev
  refine ⟨hsafe_prog, hno_panic_llbc, fun {Ω_pl} hrel_pl => ?_⟩
  have hfun_safe := hsafe_prog fd hmem (WellTypedInput.initState hparams)
  have hbisim := hfun_safe.2 hrel_pl
  refine ⟨plSafe_of_llbcSafe hrel_pl hfun_safe.1, hbisim, fun n Ω'_pl heval_pl => ?_⟩
  obtain ⟨res_llbc, heval_llbc, hrel_res⟩ := hbisim.2 n (.done .panic Ω'_pl) heval_pl
  obtain ⟨Ω'_llbc, rfl, _⟩ := PLLLBCStepResultRel.done_panic_inv hrel_res
  exact hno_panic_llbc n Ω'_llbc heval_llbc

/-- Compiled `PL` absence of panics from the canonical initial `PL` state `fd.initPLState`,
    derived from HLLC evaluation of `fd`'s pure functional model to a value. -/
theorem pl_not_panic_of_hllc_eval_val
    {prog : LLBC.Prog} {prog_hllc prog_hllc_ev : HLLC.Prog} {fd : LLBC.FunDecl}
    {fuel₁ fuel₂ : Nat} {v : HLLC.Val}
    (hadeq : ProgAdequateHLLC prog prog_hllc)
    (hmem : fd ∈ prog)
    (heval : HLLC.eval prog_hllc_ev fuel₁ fuel₂ (.call fd.name []) = some (.val v))
    (hparams : fd.params = [] := by rfl)
    (hnodup_vars : (fd.retVar :: fd.locals.map Prod.fst).Nodup := by decide)
    (hprog_ev : prog_hllc_ev = prog_hllc ∨ HLLC.simplifyProg prog_hllc_ev = prog_hllc := by
      first | exact Or.inl rfl | exact Or.inr rfl) :
    ∀ n Ω'_pl, ¬ PL.StepEvalStmt (PL.compileLLBCToPLProg prog) n fd.initPLState
      (PL.compileLLBCToPLStmt fd.body) (.done .panic Ω'_pl) :=
  fun n Ω'_pl =>
    ((end_to_end_hllc_to_pl_safety hadeq hmem hparams heval hnodup_vars hprog_ev).2.2
      (PLLLBCRel.initPLState hnodup_vars)).2.2 n Ω'_pl

end LeanDev
