# HLLC (High-Level Lambda Calculus) Functional Translation & Verification Plan

**Target Codebase**: `lean-dev/LeanDev/` (`HLLC/`, `LLBCSharp/`, `LLBC/`, [`Adequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean), `Examples/`)  
**Foundational Literature**: Aeneas functional translation ([arXiv:2206.07185](https://arxiv.org/abs/2206.07185)) and symbolic execution / borrow checking for `LLBC#` ([arXiv:2404.02680](https://arxiv.org/abs/2404.02680), `rules.pdf`).  
**Status**: Architecture & Implementation Specification (Two-Layer `*HLLC` + `EnvState` Design)

---

## Executive Summary & Architectural Overview

The goal of this development is to define a pure functional language **HLLC** (High-Level Lambda Calculus), integrate it directly into the symbolic borrow-checker `LLBC#`, and prove an end-to-end refinement theorem:
$$\text{Well-Typed / Safe } e_{\text{HLLC}} \implies \text{Safe } P_{\text{LLBC}} \implies \text{Safe } P_{\text{PL}}$$
allowing users to verify Rust/LLBC programs by proving properties about their pure functional translations instead of reasoning directly about mutable heaps and borrow graphs.

```mermaid
flowchart TD
    Rust["Rust Source Program"] --> LLBC["LLBC (Operational Call-Stack Semantics)"]
    LLBC --> PL["PL (Low-Level Pointer Language)"]
    LLBC --> LLBCPlus["LLBC+ (Single-Frame Operational Semantics: StepEvalStmt)"]
    LLBCPlus --> LLBCSharp["LLBC# (Multi-Path Symbolic Execution: SymEvalStmt & BorrowChecks)"]
    LLBCSharp -->|"Synthesizes (*HLLC)"| HLLC["HLLC (Pure Functional Language)"]
    LLBCPlus <-->|"Simulated via EnvState (*Env)"| HLLC

    subgraph Verification["Program Verification Flow"]
        HLLC_Thm["Theorems on HLLC Model (e.g. choose, assertions)"]
        HLLC_Thm -->|"Adequacy / Forward Simulation"| LLBC_Safe["LLBC No-Panic & Functional Safety"]
        LLBC_Safe -->|"PL Bisimulation"| PL_Safe["PL Memory Safety & Absence of Panics/UB"]
    end
```

### Core Architectural Principles

1. **Substitution Semantics (Iris Style)**:
   - [`HLLC.Expr`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Syntax.lean) has an explicit value constructor `Expr.val (v : Val)`.
   - Closed values `HLLC.Val` contain `.lam x body` directly without needing runtime closure environments or mutable stores.
   - Closed-value substitution `Expr.subst x v e` (and `Expr.substMany e ρ`) replaces free variable occurrences and is an identity on `.val w`.

2. **Why HLLC Needs Two Layers (`*HLLC` Syntactic and `*Env` Semantic `EnvState`) — Whereas Base `LLBC#` Needed Only One**:
   A natural question when reading `LeanDev/LLBCSharp/HLLC/` is: *"Why do we have both `*HLLC` (`StateRelHLLC`, `ReorgHLLCM`, `SymEvalStmtHLLC`) and `*Env` (`EnvState`, `StateRelEnv`, `ReorgEnv`, `StepEvalStmtEnv`)? Didn't base `LLBC#` get by with a single `State`, `StateRel`, and `Reorg`?"*

   - **Why Base (Non-HLLC) `LLBC#` Only Needed One Layer**:
     In base `LLBC#` ([`LLBCSharp/Basic/`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Semantics.lean)), static multi-path symbolic execution (`SymEvalStmt`, `BorrowChecks`) and dynamic single-path operational execution (`StepEvalStmt`) both operate on plain `State`s without generating target expressions or maintaining runtime closures. Crucially, what concrete value a symbolic `.sym σ τ` stands for — or what concrete borrow-ending work a `RegionAbs` represents — does **not** need to be stored inside `State` at all; it is recorded implicitly inside the `StateRel Ω_l Ω_r` derivation tree.

   - **Why a Single-Layer HLLC Design Fails (The `StateRel.trans` & Intermediate-State Trap)**:
     Once HLLC functional translation is added, compile-time code generation and proof-time runtime evaluation cannot live in a single representation, *nor* can we skip `EnvState` and relate a concrete `Ω_l : State` directly to a symbolic `Ω_r : State` + `ρ : HLLCEnv` (as legacy `SimulationHLLC.lean`'s `StateHLLCRel` originally attempted):
     1. **Compile time has no runtime `HLLC.Val`s**: `SymEvalStmtHLLC` explores *all* branches of unknown symbolic values (`ifSymbolic`, `matchSymbolic`, `callSymbolic`) simultaneously. No concrete runtime `ρ : HLLCEnv` exists at compile time — the compiler can only transform open `HLLC.Expr` continuations (`k_r ↦ k_l`) over plain symbolic `State`s (`*HLLC`).
     2. **Proof-time `StateRel.trans` passes through non-concrete intermediate states with no `HLLC.Expr`**: The entire 50k-line `LLBC#` soundness architecture (`Reorg/`, `Join/`, `SubstAndFrame/`, `CallFraming/`) proves commutation (`Reorg.preserves_rel`, `Join.preserves_rel`, etc.) by **structural induction on `StateRel`**. In `StateRel.trans Ω₀ Ω₁ Ω₂` (arising at branch joins, loop invariants, and function call framings), the midpoint `Ω₁` is **partially symbolic** — it contains live `.sym σ τ` values and live `RegionAbs`s, yet `StateRel` carries no syntactic continuation `k₁` at `Ω₁`! To commute a reorganization step (such as `endMutBorrow` partially applying an abstraction's closure, or `endAbstraction` evaluating a merged abstraction's closure) across `Ω₀ ≤ Ω₁ ≤ Ω₂`, **every intermediate state `Ω₁` must carry its own live runtime `HLLCEnv` `ρ₁`** binding program variables `v_x`, symbolic values `_sym_σ`, and closed backward closures `_back_a`.
     3. **Solution — Bundle `(Ω, ρ)` into `EnvState` (`*Env`)**: Lifting `State` to [`EnvState = (Ω, ρ)`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L711-L714) makes `StateRelEnv` and `ReorgEnv` pure binary relations on `EnvState`, preserving the exact 2-state inductive commutation squares of base `LLBC#` (`Basic/Simulation` $\to$ `StateWF` $\to$ `Reorg` $\to$ `Join` $\to$ `SubstAndFrame` $\to$ `CallFraming`) verbatim across arbitrary symbolic intermediate states.

   - **No Cross-Product Bloat — Which Judgments Belong Where**:
     `*HLLC` and `*Env` are **not** two copies of everything; each execution regime has only one HLLC counterpart, and only the horizontal/vertical boundary relations (`StateRel` and `Reorg`) appear on both sides:

     | Base `LLBC#` Judgment | Syntactic Code-Gen (`*HLLC` on `State`) | Semantic Proof Layer (`*Env` on `EnvState`) | Why? |
     | :--- | :--- | :--- | :--- |
     | `SymEvalStmt`, `BorrowChecks` | `SymEvalStmtHLLC`, `BorrowChecksHLLC` | **None** *(no `SymEvalStmtEnv`)* | Static multi-path symbolic execution forks on unknown symbolic values where no runtime `HLLC.Val`s exist; it only synthesizes open `HLLC.Expr` ASTs. |
     | `StepEvalStmt` (and `CopyVal`, `EvalOp`, `EvalRval`, `EvalArgs`, `PassArgs`, `InitVars`, `DropVars`, `PopReturn`) | **None** *(no `StepEvalStmtHLLC`; `*HLLC` reuses base `EvalOp`/`EvalRval`/`EvalArgs` directly)* | `StepEvalStmtEnv` (and `CopyValEnv`, `EvalOpEnv`, `EvalRvalEnv`, `EvalArgsEnv`, `PassArgsEnv`, `InitVarsEnv`, `DropVarsEnv`, `PopReturnEnv`) | Single-path operational `LLBC+` execution never synthesizes HLLC syntax; in the simulation proof it tracks runtime `HLLC.Val` updates in `EnvState = (Ω, ρ)`. |
     | `StateRel` (`ToAbs`, `MergeAbs`) & `Reorg` (`ReleaseAbsVals`) | `StateRelHLLC` (`ToAbsHLLC`, `MergeAbsHLLC`) & `ReorgHLLCM` (`ReleaseAbsValsHLLC`) | `StateRelEnv` / `StateRelMEnv` (`ToAbsEnv`, `MergeAbsEnv`) & `ReorgEnv` | Sit on **both** boundaries: syntactically, `SymEvalStmtHLLC`/`BorrowChecksHLLC` wrap continuations across `.reorg`, `.postReorg`, `.join`, `.loopFixpoint`, and return; semantically, the 2-state simulation proof commutes `ReorgEnv` and `StepEvalStmtEnv` across `StateRelEnv` (including `StateRelEnv.trans`). |

   - **`*Env` Is Outside the End-to-End Trusted Codebase (TCB)**:
     `EnvState`, `StateRelEnv`, `ReorgEnv`, and `StepEvalStmtEnv` are **intermediate proof instruments**, not part of the trusted semantics. On concrete states, `StepEvalStmtEnv` projects/lifts two-ways to base `LLBCSharp.StepEvalStmt` (`EquivHLLC.lean`) $\to$ concrete `LLBC` $\to$ `PL` (`Adequacy.lean`), while target execution is pure `HLLC.StepEval` (`LeanDev/HLLC/Semantics.lean`). Only `BorrowChecksHLLC` (`*HLLC`) defines the verified compiler pass itself, and all value/closure evaluation helpers in both layers are expressed as fuel-free inductive `: Prop` relations (`TranslateValHLLC`, `EvalVal`, `EvalValWithPrev`, `EvalHoleOrVal`, `EvalPureHLLC`) rather than ad-hoc fuel-bounded functions.

   - **Single-Transition Bridge Lemmas Decouple Syntax Reduction from Commutation**:
     Bridge lemmas (`StateRelHLLC.eval_hllc`, `ReorgHLLCM.eval_hllc`, etc.) connect `*HLLC` and `*Env` one atomic step at a time: `(k_l.substMany Σ₁.ρ)` and `(k_r.substMany Σ₂.ρ)` are related by bidirectional `EvalEquiv` where `Σ₁ ↦ Σ₂` in `StateRelEnv` or `ReorgEnv`. Multi-step commutation then happens purely on `EnvState` without touching `HLLC.Expr` syntax.

3. **Active-Loan Arity & Real Closed Backward Closures in `ρ` (No Placeholders!)**:
   - Every region abstraction $A \in \Omega.\text{abs}$ is represented in HLLC by a backward closure variable `backVar A.absId`.
   - At any state $\Omega$, the arity and type of `backVar A.absId` are determined **solely by the active `.loanMut`s and `.borrowMut`s currently in $A.\text{vals}$**:
     - **Inputs**: one argument per active `.loanMut` currently in $A.\text{vals}$ ($q = A.\text{numLoansMut}$).
     - **Outputs**: one output per active `.borrowMut` currently in $A.\text{vals}$ ($p = A.\text{numBorrowsMut}$).
     - **Plain values and shared loans/borrows in $A.\text{vals}$**: contribute $0$ inputs and $0$ outputs.
   - When `Reorg.endMutBorrow` ends a borrow into the $i$-th active `.loanMut` of $A$, it **partially applies `backVar A.absId` at input $i$**, reducing its input arity by $1$.
   - When `Reorg.endAbstraction` ends $A$ (which by `ReleaseAbsVals` only occurs when $A$ has $0$ active `.loanMut`s left), `backVar A.absId` is a $0$-argument thunk $\lambda \_ \Rightarrow \dots$, and `endAbstraction` evaluates `backVar A.absId ()` to bind the released symbolic values `symVar σ_i` and anonymous aliases `anonVar u_i`.
   - **Strict No-Placeholder Discipline in `EnvState.ρ`**: Because `HLLC.Val` represents closures syntactically as closed `.lam x body` values and `(k.substMany ρ)` substitutes `ρ` directly into synthesized calls, **`ρ` must always store the real closed backward closures — never dummy `.lit .unit` placeholders**:
     - Whenever `ToAbsEnv`, `MergeAbsEnv`, `StateRelEnv.absPerm`, or `ReorgEnv.endMutBorrow` builds a new closure `.lam param body` that references variables from the pre-state environment `ρ` (such as `backVar A₀.absId` and `backVar A₁.absId` during `mergeAbs`), it **substitutes `ρ` into `body` (`body.substMany ρ`) before erasing consumed `anonVar` or old `backVar` bindings**, guaranteeing that the stored `HLLC.Val.lam` is closed.
     - When `ReorgEnv.endAbstraction` ends $A$, [`ApplyReleaseAbsValsEnv`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean#L964-L980) evaluates the closed closure at `ρ.lookup? (backVar A.absId)` on `.lit .unit` via the `: Prop` pure evaluation relation [`EvalPureHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L844-L846) (`∃ n, HLLC.StepEval [] n e (.val v)`), unpacks the returned tuple `(v₁, ..., v_p)`, erases `backVar A.absId`, and binds each `(symVar σ_i, anonVar u_i)` to `v_i`.

4. **HLLC-Aware `StateRel` (`ToAbs` and `MergeAbs`)**:
   - Backward closures are synthesized compositionally by `StateRel`:
     - `initSymWrapHLLC` initializes each function-entry region abstraction to the identity closure $\lambda z \Rightarrow z$.
     - `ToAbsHLLC` / `ToAbsEnv` creates base closures ($\lambda \_ \Rightarrow e_u$ for loan-free borrows, $\lambda z \Rightarrow z$ for simple reborrows, and general structural reconstruction via `reconstructBorrowedVal` for partial/composite borrows).
     - `MergeAbsHLLC` / `MergeAbsEnv` composes closures via loan-ID tables (`synthesizeMergeAbsCont` / `applyMergeAbsHLLC`), uniformly handling disjoint parallel composition (`union`), sequential loan-borrow cancellation (`mutCancel`, plugging $A_1$'s canceled `.borrowMut ℓ` output into $A_0$'s `.loanMut ℓ` input), and shared cancellation (`sharedCancel`).
   - This single `StateRelHLLC` continuation transformer handles **branch joins (`SymEvalStmtHLLC.join`)**, **loop invariants (`SymEvalStmtHLLC.loopFixpoint`)**, and **function returns (`BorrowChecksHLLC`)** uniformly.

5. **Totalized Translation Helpers & Separation of Equivalence vs. Soundness**:
   - Partial lookup and evaluation helpers (`holeToExprStateHLLC`, `HoleOrValToExprHLLC`, `holeUpdateExprHLLC`, `TranslateValHLLC`, `lookupLoanExpr`, `EvalHoleOrVal`, `EvalPureHLLC`) use benign typed/unit fallbacks (`defaultHLLCVal τ`, `defaultValOfHLLCTy τ`, `none` fallback branches) when invoked in judgment rules.
   - **Why fallbacks never weaken soundness**: Totalization cleanly decouples two orthogonal proof obligations:
     1. **Unconditional Lifting & Equivalence ([`EquivHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/EquivHLLC.lean))**: Every valid base `LLBC#` derivation (`StateRel`, `Reorg`, `StepEvalStmt`, `ToAbs`, `MergeAbs`) lifts unconditionally to `*Env` (and typed `*HLLC`) without threading deep state well-formedness invariants into existence proofs.
     2. **Typing & Simulation Soundness ([`TypingHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/TypingHLLC.lean) & Simulation)**: On reachable well-formed/well-typed states, typing preservation and the `StepEval` bridge/simulation theorems must prove that the real `some ...` branch is taken and every closure evaluates cleanly — any reachable fallback would immediately block typing or `StepEval` simulation.

---

## 1. The HLLC Language (`LeanDev/HLLC/`) — Completed & Verified

The foundational definitions, core metatheory, and verified AST simplifier for HLLC are authored in `LeanDev/HLLC/`:
- [`Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Syntax.lean): Types `Ty`, Iris-style mutually inductive `Expr` and `Val`, substitution `Expr.subst` and `Expr.substMany`, function declarations `FunDecl`, and programs `Prog`.
- [`Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean): Primitive unary/binary operations, mutually inductive fuel-indexed big-step relations `StepEval` and `StepEvalArgs` (where `appVal`, `callVal`, and `loopContinue` decrement fuel $n + 1 \to n$), computable fuel-indexed evaluator `eval`, termination query `eval?`, and monotone program weakening `StepEval.prog_weaken` (`(∀ fn fd, prog₁.findFun? fn = some fd → prog₂.findFun? fn = some fd) → StepEval prog₁ n e res → StepEval prog₂ n e res`, with corollary `StepEval.prog_weaken_empty` lifting `EvalPureHLLC` from `[]` to any `prog_hllc`).
- [`Typing.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Typing.lean):
  - Typing contexts `TyEnv`, expression typing `HasType`, value typing `ValHasType`, argument typing `ArgsHaveType`, function well-typedness `FunWellTyped`, program well-typedness `ProgWellTyped`, and LLBC type erasure `eraseTy : LLBC.Ty → HLLC.Ty` (with `eraseTySharp : LLBCSharp.Ty → HLLC.Ty` in [`HLLC/Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L163-L170)).
  - Unified big-step type safety theorem (`type_safety`, `args_type_safety`) proved by well-founded lexicographic induction on $(n, e.\text{numNodes})$.
- [`Determinism.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Determinism.lean): Determinism theorems (`StepEval.deterministic` and `StepEvalArgs.deterministic`).
- [`Simplifier.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Simplifier.lean), [`Simplifier/Typing.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Simplifier/Typing.lean), [`Simplifier/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Simplifier/Semantics.lean): Pure structural `let`/`β`-simplifier (`simplify`, `simplifyProg`) with proved typing preservation (`simplify_hasType`, `simplifyProg_wellTyped`) and full recursive semantic preservation (`stepEval_simplify`, `stepEval_simplify_val_of_hasNoLam`, `stepEval_simplify_panic`, `not_stepEval_panic_of_simplify_val`).

All implemented theorems in `LeanDev/HLLC/` (including `StepEval.prog_weaken` and `StepEval.prog_weaken_empty`) are proved without `sorry`.

---

## 2. The Core Correspondence (`LLBC#` $\leftrightarrow$ `HLLC`)

Every symbolic entity in an `LLBC#` state $\Omega$ maps deterministically to an HLLC variable or expression ([`HLLC/Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L20-L72)):

### 2.1 Canonical Variable Naming & Prefix Disambiguation

`HLLC.Var` is `String` (`abbrev Var := String`), with pairwise-disjoint prefixes separating each semantic namespace and **unary underscore encoding** (`String.ofList (List.replicate n '_')`) on numeric IDs so injectivity reduces to string length (`omega`):

| `LLBC#` / Compiler Entity | HLLC Variable Definition (`String`) | Helper | Introduced / Updated By |
| :--- | :--- | :--- | :--- |
| Program variable `.var x` | `"v_" ++ x` | [`progVar`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L20) `x` | `initSymWrapHLLC`, `assign`, `callSymbolic`, `endMutBorrow` |
| Anonymous variable `.unnamed u` | `"_unnamed_" ++ replicate u '_'` | [`anonVar`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L23) `u` | `assign`, `callSymbolic`, `ReleaseAbsValsHLLC`, `StateRel` (`moveValue`, `freshMutLoan`, `reborrowMutBorrow`, `freshSharedBorrow`, `anonValue`), `endMutBorrow` |
| Symbolic value `.sym σ τ` | `"_sym_" ++ replicate σ '_'` | [`symVar`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L26) `σ` | `initSymWrapHLLC`, `expandPair`, `matchSymbolic`, `assign`/`callSymbolic` (`bindValSyms`), `ReleaseAbsValsHLLC`, `StateRel` (`toSymbolic`, `reborrowSharedLoan`, `reborrowSharedBorrow`) |
| Region abstraction $A \in \Omega.\text{abs}$ | `"_back_" ++ replicate A.absId '_'` | [`backVar`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L29) `A.absId` | `initSymWrapHLLC`, `callSymbolic` (`InstSig`), `StateRel` (`toAbs`, `mergeAbs`, `reborrowSharedLoan`, `reborrowSharedBorrow`, `absPerm`), `endMutBorrow` (into $A$) |
| Synthesized local binder | `"_tmp_" ++ replicate idx '_'` | [`tmpVar`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L32) `idx` | `letTuple`, `ToAbs` / `MergeAbs` / `absPerm` / `endMutBorrow` lambda parameters, `buildLoopExpr` / `matchExit`, `translatePlace` sum projections |

**Key Disjointness & Non-Capture Invariants**:
1. **Cross-Namespace Disjointness**: Because `"v_"`, `"_unnamed_"`, `"_sym_"`, `"_back_"`, and `"_tmp_"` have pairwise-distinct two-character prefixes (`"v_"`, `"_u"`, `"_s"`, `"_b"`, `"_t"`), variables from different categories are unconditionally non-equal (`progVar_ne_symVar`, `progVar_ne_backVar`, `symVar_ne_backVar`, `*_ne_tmpVar`, etc.).
2. **Unary Length Injectivity**: Within each numeric namespace (`anonVar_inj`, `symVar_inj`, `backVar_inj`, `tmpVar_inj`), `(prefix ++ replicate m '_').length = prefix.length + m`, so equality of variable names reduces immediately to `m = n` via `omega`.
3. **Environment-Binder Disjointness (`HLLCEnv.NoTmpVars`)**: The semantic environment `ρ : HLLCEnv` in `EnvState` **only** binds `progVar`, `anonVar`, `symVar`, and `backVar` — never `tmpVar`. Consequently, `Expr.substMany _ ρ` pushes cleanly past all synthesized `letIn`, `lam`, `loop`, and `matchSum` binders (`tmpVar idx`) without capture or shadowing.

### 2.2 Value and Hole Translation ([`HLLC/Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean), [`HLLC/Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean))
- **Fuel-Free Relational Value Translation ([`TranslateValHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L81-L115) `: State → Val → HLLC.Expr → Prop`)**:
  - `.lit l` $\mapsto$ `.val (.lit (evalLit l))`
  - `.pair v₀ v₁` $\mapsto$ `.pair e₀ e₁`; `.left v _` / `.right v _` $\mapsto$ `.inl e` / `.inr e`
  - `.sym σ _` $\mapsto$ `.var (symVar σ)`
  - `.borrowMut ℓ v` / `.loanShr ℓ v`: value-transparent; recurse on `v`.
  - `.borrowShr ℓ τ` / `.borrowRes ℓ τ`: chased through $\Omega$ (across both `Ω.env` and `Ω.abs`) via [`Ω.findSharedLoanVal?`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/State.lean) `ℓ = some w` and translated recursively via `TranslateValHLLC Ω w e`.
  - `.bot τ` / `.loanMut _ τ` / `.ignored τ` $\mapsto$ `.val (defaultHLLCVal τ)` (a closed default value of type `eraseTySharp τ`, ensuring type preservation even on partially moved or borrowed composite values).
- **Hole Reading & Updating**:
  - [`holeToExprHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L30-L43) `: Hole → Option HLLC.Expr` projects paths rooted at `.id (.var x)` (`progVar x`) or `.id (.unnamed u)` (`anonVar u`), treating `.borrowMut`/`.loanShr` transparently, `.fst`/`.snd` via pair projections, and `.left`/`.right` via `matchSum` (returning `none` if `.abs _ _`).
  - [`holeToExprStateHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L46-L54) `Ω h`: inspects `(Ω.lookup h).map Val.stripLoans`; if `.sym σ _` or `.borrowMut _ (.sym σ _)`, returns `some (.var (symVar σ))`; if `.bot _`, `.loanMut _ _`, or `none`, returns `none`; otherwise delegates to `holeToExprHLLC h`.
  - [`HoleOrValToExprHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L144-L149) `Ω h v e : Prop`: takes `someHole` (`holeToExprStateHLLC Ω h = some e`, preserving previous subvalues at inner `.loanMut` / `.bot` leaves via projection from the root variable) when available, and `noneHole` (`TranslateValHLLC Ω v e`, filling `.bot`/`.loanMut`/`.ignored` with `defaultHLLCVal τ`) when `holeToExprStateHLLC Ω h = none` (e.g. for holes inside region abstractions or when reading a root `.bot`).
  - [`holeUpdateExprHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L58-L77) `: Hole → HLLC.Expr → Option (Var × HLLC.Expr)`: functionally rebuilds pairs/sums along `.fst`/`.snd`/`.left`/`.right` up to root `identToHLLC x`.

### 2.3 Active-Loan Arity of Region Abstractions
For any region abstraction $A \in \Omega.\text{abs}$:
- Let `A.loansMutTyped : List (Loan × HLLC.Ty)` be the list of `(ℓ, eraseTySharp τ)` for active `.loanMut ℓ τ` in $A.\text{vals}$ (in list order), with count $q = A.\text{numLoansMut}$.
- Let `A.borrowsMutTyped : List (Loan × HLLC.Ty)` be the list of `(ℓ, eraseTySharp v.ty)` for active `.borrowMut ℓ v` in $A.\text{vals}$ (in list order), with count $p = A.\text{numBorrowsMut}$.
- The closure `backVar A.absId` in HLLC always has erased function type `A.backFnTy`:
  $$\text{backVar } A.\text{absId} : (\tau_{\text{in}, 1} \times \dots \times \tau_{\text{in}, q}) \to (\tau_{\text{out}, 1} \times \dots \times \tau_{\text{out}, p})$$
  (where `mkTupleTy` maps `[]` to `.unit`, `[τ]` to `τ`, and $k \ge 2$ types to right-nested `.pair`s).
- Crucially, **plain values and shared loans/borrows in $A.\text{vals}$ contribute $0$ inputs and $0$ outputs**.

---

## 3. Syntactic Continuation Synthesis (`*HLLC` in `LeanDev/LLBCSharp/HLLC/Basic/`)

In continuation-passing style, symbolic/refinement steps move **forward** ($\Omega \mapsto \Omega'$) while HLLC continuations wrap **backward** ($k' \mapsto k$).

> **Design Rule (`Prop` Relations with Output Indices)**:
> - Every HLLC-enriched judgment (`ToAbsHLLC`, `ToAbsEnv`, `MergeAbsHLLC`, `MergeAbsEnv`, `ReleaseAbsValsHLLC`, `StateRelHLLC`, `StateRelEnv`, `ReorgHLLCM`, `ReorgEnv`, `SymEvalStmtHLLC`, `StepEvalStmtEnv`) is a `: Prop` inductive relation carrying its synthesized output (`k_out`, `ρ_out`, `pairs`, `shrPairs`, `e`, `S'`) as an explicit index. None are `Type`-valued.
> - Base `LLBC#` judgments that do not synthesize HLLC continuations (`RewriteBorrowShr*`, `SharedReborrowVal`, `Framable`, `InstSig`, `InitSym`, `FinalSym`, `CopyVal`, `EvalOp`, `EvalRval`, `EvalArgs`, `MatchBranch`, `ReadPlace`, `ResolvePlace`) are reused **directly** inside `*HLLC` rules without any `*HLLC` duplication. (Their `*Env` counterparts exist solely to thread `EnvState` through operational `StepEvalStmtEnv`; see Section 4.2.)

### 3.1 `ToAbsHLLC` and `MergeAbsHLLC` ([`HLLC/Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean))

#### `ToAbsHLLC e_u v As k idx k_out : Prop` Closure Synthesis
Given source expression $e_u$ representing `.unnamed u` in $\Omega_l$ where $\Omega_l(\texttt{.unnamed } u) = \text{some } v$ and fresh temporary counter `idx : Nat`, `ToAbsHLLC e_u v As k_r idx k_l` wraps continuation $k_r$ into $k_l$ with `letIn` bindings for `backVar A.absId` ($A \in As$):
- **`empty`**: $k_l = k_r$.
- **`plain` / `sharedBorrow`**: $0$ mutable loans, $0$ mutable borrows $\implies$ `let backVar absId = (λ _tmp_{idx} => ()) in k_r`.
- **`sharedLoan`**: synthesized via `synthesizeToAbsSharedLoan e_u v As absId k_r idx` (handling any nested abstractions inside `As` and binding `backVar absId` to `λ _tmp_{idx} => ()` when `0` mutable borrows are present).
- **`mutLoan absId regions ℓ τ`**: $1$ mutable loan, $0$ mutable borrows $\implies$ `let backVar absId = (λ _tmp_{idx} => ()) in k_r`.
- **`mutBorrow absId regions hnoBorBot hinner ...`** ($\text{borrow}^m \; \ell \; v \mapsto [A]$, where inner `hinner : ToAbs v As` decomposes $v$):
  Synthesized uniformly by [`synthesizeToAbsMutBorrow`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L196-L205) `e_u v As absId k_r idx` via `reconstructBorrowedVal`:
  - Extracts all active `.loanMut`s `(ℓ_i, τ_i)` in `As`, unpacks the lambda parameter `_tmp_{idx}` into local variables `loanVars`, and reconstructs $v$ by plugging each `loanVar` into its `.loanMut ℓ_i` position while reading $e_u$ at loan-free subtrees:
    - **Special case ($0$ active `.loanMut`s in $v$)**: reduces to `let backVar absId = (λ _ => e_u) in k_r`.
    - **Special case ($v = \text{loan}^m \; \ell_1 \; \tau$)**: reduces to `let backVar absId = (λ z => z) in k_r`.
- **`pair hl hr hdisj`**: binds `_tmp_{idx} = fst e_u` and `_tmp_{idx+1} = snd e_u`, composing `hl` and `hr` with `idx + 2`.
- **`sumLeft` / `sumRight`**: unwraps $e_u$ via `matchSum` into `_tmp_{idx}` (panicking on the unreachable variant) and recurses with `idx + 2`.
  *(On the `*Env` side, `ToAbsSourceExpr.unbound` is restricted strictly to `v.isBot = Bool.true`, producing `.val (defaultHLLCVal v.ty)` where only `ToAbs.empty` can fire; every non-`.bot` value in `.unnamed u` uses `ToAbsSourceExpr.bound` with `ρ.lookup? (anonVar u) = some hv`, so `projectSumLeftExpr` / `projectSumRightExpr` in `ToAbsEnv` reduce identically to `.val hv_inner`.)*

#### `MergeAbsHLLC A₀ A₁ A k_in k_out : Prop` Closure Composition
[`MergeAbsHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L387-L390) has a single constructor `.mk (h : MergeAbs A₀ A₁ A)` wrapping base `MergeAbs A₀ A₁ A` and synthesizing `k_out = synthesizeMergeAbsCont A₀ A₁ A k_in` via loan-ID lookup tables:
1. Unpacks the merged closure's input parameter into variables for `A.loansMutTyped` (`inTable`).
2. Calls `backVar A₁.absId` on the tuple of inputs for `A₁.loansMutTyped` (looked up in `inTable`), unpacking $A_1$'s outputs for `A₁.borrowsMutTyped` (`out1Table`).
3. Calls `backVar A₀.absId` on the tuple of inputs for `A₀.loansMutTyped` — looking up each loan `(ℓ, τ)` in **`out1Table ++ inTable`**, so any `.loanMut ℓ` in $A_0$ canceled by `.borrowMut ℓ` in $A_1$ (`MergeAbs.mutCancel`) automatically receives $A_1$'s corresponding borrow output, while uncanceled loans read from `inTable`!
4. Unpacks $A_0$'s borrow outputs (`out0Table`) and packs the merged output tuple for `A.borrowsMutTyped` from `out0Table ++ out1Table`.

This single table-driven definition handles `MergeAbs.union`, `MergeAbs.mutCancel`, and `MergeAbs.sharedCancel` uniformly without nested intermediate closures.

### 3.2 `StateRelHLLC` Continuation Transformer ([`HLLC/Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L533-L725))
Given `hrel : StateRelHLLC Ω_l Ω_r k_r k_l` and continuation $k_r$ for $\Omega_r$, produces continuation $k_l$ for $\Omega_l$:
- **`refl Ω k`**: $k_l = k_r$.
- **`trans h₁ h₂`**: transforms $k_r \mapsto k_{\text{mid}}$ along $h_2$, then $k_{\text{mid}} \mapsto k_l$ along $h_1$.
- **`toSymbolic`** ($\Omega_l[h \mapsto v] \le \Omega_r[h \mapsto \sigma : \tau]$):
  `let symVar σ = e_hv in k_r` where `HoleOrValToExprHLLC Ω_l h v e_hv`.
- **`moveValue` / `freshMutLoan` / `reborrowMutBorrow` / `freshSharedBorrow`**:
  Each allocates a fresh `.unnamed u` holding the moved/borrowed/reborrowed value from $h$ (with inner value $v$) and emits `let anonVar u = e_hv in k_r` via `HoleOrValToExprHLLC Ω_l h v e_hv` (additionally setting `let identToHLLC id_root = defaultHLLCVal τ` in `freshMutLoan` when `h = .id id_root` and `v.isBot = Bool.true`).
- **`anonValue`** (inserting clearable value $v$ at fresh `.unnamed u`):
  `let anonVar u = e_v in k_r` where `TranslateValHLLC Ω_l v e_v`.
- **`reborrowSharedLoan` / `reborrowSharedBorrow`** (splitting `.loanShr ℓ₀ v` via `SharedReborrowVal Ω_l v v_keep v_fresh splits` and pushing shared region abstraction `absId`):
  1. Binds any fresh `.sym σ _` inside `v_fresh` via `bindValSyms v_fresh e_hv ...` (`HoleOrValToExprHLLC Ω_l h_loan v e_hv`), and
  2. Binds the fresh shared abstraction's trivial backward closure `let backVar absId = (λ _tmp_0 => ()) in k_r`.
- **`toAbs`**: applies `ToAbsHLLC (.var (anonVar u)) v As k_r 0 k_l`.
- **`mergeAbs`**: applies `MergeAbsHLLC A₀ A₁ A k_r k_l`.
- **`absPerm`** (permuting `A.vals` to `vals'`): wraps $k_r$ with `synthesizeAbsPermCont A vals' k_r`, adapting `backVar A.absId` to the permuted `.loanMut` input order and `.borrowMut` output order.
- **No-op constructors on HLLC continuations** (`clearAbs`, `freshSharedLoan`, `absEndSharedLoan`, `absEndDupSharedBorrow`, `absClearValue`, `absDeconstructPair`, `absDeconstructSum`, `substLoan`):
  $k_l = k_r$.

### 3.3 `ReorgHLLCM` Continuation Transformer ([`HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean#L393-L532))
Given `hreorg : ReorgHLLCM m Ω Ω' k' k` and post-reorg continuation $k'$, produces pre-reorg continuation $k$:
- **`endMutBorrow`** (ending `.borrowMut ℓ v` at $h_{\text{borrow}}$ into `.loanMut ℓ τ` at $h_{\text{loan}}$ via `applyReorgEndMut`):
  Let `some e_v = holeToExprStateHLLC Ω h_borrow`.
  - **Case 1 ($h_{\text{loan}}$ is in `Ω.env`, with root `.var x` or `.unnamed u`)**:
    Unconditionally updates the root variable via `holeUpdateExprHLLC h_loan e_v`:
    `let x_root = e_upd in k'`.
  - **Case 2 ($h_{\text{loan}}$ is inside region abstraction $A \in \Omega.\text{abs}$)**:
    Partially applies `backVar A.absId` at loan `(ℓ, eraseTySharp τ)` to `e_v`, rebinding `backVar A.absId` to a closure over the remaining active `.loanMut`s `A'.loansMutTyped`.
- **`endAbstraction`** (ending $A \in \Omega.\text{abs}$ via [`ReleaseAbsValsHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean#L209-L234) `(Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs`):
  By `ReleaseAbsValsHLLC`, $A$ has $0$ active `.loanMut`s left; each `.borrowMut ℓ_i _` releases `(u_i, σ_i) ∈ pairs`, and each `.borrowShr ℓ_j` releases `(u_j, ℓ_j) ∈ shrPairs`. [`applyReorgEndAbs`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean#L439-L447) emits:
  1. `let (symVar σ₁, ..., symVar σ_p) = backVar A.absId ()`,
  2. `let anonVar u_i = symVar σ_i` for each `(u_i, σ_i) ∈ pairs`, and
  3. `let anonVar u_j = e_j` via `BindShrReleasesHLLC` (`TranslateValHLLC (Ω.removeAbs A.absId) (.borrowShr ℓ_j τ_j) e_j`) for each `(u_j, ℓ_j, τ_j) ∈ shrPairs`.
- **`expandPair`** (expanding `.sym σ (.pair τ₀ τ₁)` at $h$ into `(.sym σ₀ τ₀, .sym σ₁ τ₁)`):
  Emits `let symVar σ₀ = fst e_h` and `let symVar σ₁ = snd e_h` where `e_h = (holeToExprStateHLLC Ω h).getD (.val (.lit .unit))`.
- **`endSharedReservedBorrow` / `endSharedLoan` / `activateReserved` / `none`**: $k = k'$.
- **`seq h₁ h₂`**: composes `ReorgHLLCM m Ω₀ Ω₁ e₁ e₂` and `ReorgHLLCM m Ω₁ Ω₂ k e₁`.

### 3.4 `SymEvalStmtHLLC`, `initSymWrapHLLC`, `finalContHLLC`, and `BorrowChecksHLLC` ([`HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean#L536-L879))
- **`reorg` & `postReorg`**: prepend or append `ReorgHLLC` (`ReorgHLLCM .llbcSharp`) continuation transformations across symbolic branches.
- **`ifSymbolic` & `matchSymbolic`**:
  - `ifSymbolic`: emits `.ite (translateOperand Ω op) e₀ e₁` over branches `Ω'.substSym σ .true` and `Ω'.substSym σ .false`.
  - `matchSymbolic`: emits `.matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁`, binding fresh payload symbols `symVar σ₀` and `symVar σ₁` in the left/right branches.
- **`assign`** (`applyAssignHLLC`):
  1. If `!v_p.isBot`, saves the overwritten value at $p$ via `let anonVar u = translatePlace Ω p`.
  2. Evaluates `let _tmp_98 = translateRval Ω rv`, binds any fresh `.sym σ _` in $v$ (for `.op`, `.unop`, `.binop`) via `bindValSyms v (.var _tmp_98)`, and updates `let progVar p.rootVar = translatePlaceUpdate Ω p (.var _tmp_98) in k`.
- **`callSymbolic`** (`applyCallSymbolicHLLC`):
  1. If `!v_p.isBot`, saves `let anonVar u = translatePlace Ω dest`.
  2. Checks `hasMut := fd.params.any (fun (_, τ) => τ.hasMutBorrows)`:
     - If `hasMut = true`, unpacks `(retTmp, backVar A₁.absId, ..., backVar A_k.absId)` from `call fnName (args.map (translateOperand Ω))`.
     - If `hasMut = false`, unpacks `retTmp` directly from the call and binds trivial default closures for each $A \in As$.
  3. Binds any `.sym σ _` in `v_out.expandShrLoans As` from `retTmp` and updates `progVar dest.rootVar`.
- **`join`**: transforms each post-join continuation `K[j]` into pre-join continuation `K₀[i]` via `StateRelHLLC (S₀[i]).2 (S[j]).2 K[j] K₀[i]`.
- **`loopFixpoint`** (`buildLoopExpr`):
  - For invariant state $\Omega_{\text{inv}}$, `Ω_inv.loopAccVars` collects all non-`⊥` environment variables (`progVar` / `anonVar`), all `symVar σ` in `Ω_inv.allSyms`, and all `backVar A.absId` for $A \in \Omega_{\text{inv}}.\text{abs}$. *(Filtering out `v.isBot` here and leaving `.bot` unbound in `InitVarsEnv` are sound because in `LLBC#`, `.bot` values cannot be split into pairs or partially assigned: `translatePlaceUpdate_hasType` in [`TypingHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/TypingHLLC.lean#L2667-L2678) proves `v_root.isBot = Bool.false` whenever `h ≠ .id _`.)*
  - Each `.cont 0` branch refines $\Omega_{\text{inv}}$ via `StateRelHLLC Ω'_c Ω_inv (.inl (accTupleExpr Ω_inv.loopAccVars)) K_body[c]`.
  - Each $j$-th exit branch carries its own exit state's accumulator tuple `.inr (sumInj j S_exit.length (accTupleExpr (S_exit[j]).2.loopAccVars))`, unpacked in `bindExitVars` / `matchExit` before running `K_exit`.
  - Loop entry transforms `buildLoopExpr ...` from $\Omega_{\text{inv}}$ to $\Omega_0$ via `StateRelHLLC Ω₀ Ω_inv`.
- **`BorrowChecksHLLC`**:
  - Entry wrapper `initSymWrapHLLC` binds symbolic parameter components `(v_param.expandShrLoans Ω₀.abs)` from `progVar x_i` and binds each signature region abstraction `absId ∈ absIds` to the identity closure `λ _tmp_0 => _tmp_0`.
  - Return continuation `finalContHLLC fd absIds` returns `(e_ret, (backVar id_1, ..., backVar id_k))` when `fd.params` has mutable borrows (with `fd_hllc.retTy = eraseReturnTy fd`), or simply `e_ret` otherwise, transformed per returning branch via `StateRelHLLC Ω' Ω₁ (finalContHLLC fd absIds) K[i]`.
- **Decidable Typing Side-Conditions on `*HLLC` Rules**: Constructors such as `ReorgHLLCM.endMutBorrow`, `SymEvalStmtHLLC.assign`, `SymEvalStmtHLLC.callSymbolic`, and `SymEvalStmtHLLC.ifTrue`/`ifFalse`/`ifSymbolic` carry lightweight decidable typing alignment premises (`EqUpToRegions`, `eraseTySharp (stateValTy ...)`, `envTypesPreserved`) defaulted by `decide` / `rfl`, providing the exact type equalities needed by `TypingHLLC.lean` without burdening executable translation.

---

## 4. Bundled State (`EnvState`), Modular Invariants, and Simulation Proof

Because `StateRel` includes `StateRel.trans` relating arbitrary symbolic `LLBC#` states (not only concrete `LLBC+` states on the left), the semantic proof bundles $\Omega : \text{State}$ and the runtime HLLC value environment $\rho : \text{HLLCEnv}$ into [`EnvState`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L975-L980).

### 4.1 `EnvState`, Value/Hole Evaluation (`EvalHoleOrVal`), Closure Equivalence, and `EnvState.WF`

```lean
abbrev HLLCEnv := Iris.Std.FiniteMap Var HLLC.Val -- (AssocList-backed finite map)

structure EnvState where
  Ω : State
  ρ : HLLCEnv
```

- **Relational Value & Hole Evaluation ([`HLLC/Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L558-L700))**:
  - [`EvalVal Ω ρ v hv?`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L558-L591) `: Prop`: evaluates loan-free, non-bottom `LLBC#` values under `(Ω, ρ)` (`.lit` $\mapsto$ `some (.lit _)`, `.sym σ _` $\mapsto$ `ρ.lookup? (symVar σ)`, `.borrowShr ℓ` / `.borrowRes ℓ` $\mapsto$ `Ω.findSharedLoanVal? ℓ` recursively, `.bot` / `.loanMut` / `.ignored` $\mapsto$ `none`).
  - [`EvalValWithPrev Ω ρ v prev? hv?`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L665-L700) `: Prop`: refines `EvalVal` by seeding `.bot` and `.loanMut` leaves with `prev?` (projected via `fstHLLCOpt` / `sndHLLCOpt` / `inlPrevHLLCOpt` / `inrPrevHLLCOpt`), preserving previously bound subvalues across partial moves and borrows.
  - **`evalHolePrev? ρ h : Option HLLC.Val` and `EvalHoleOrVal Ω ρ h v hv? : Prop`**: exact semantic mirror of [`HoleOrValToExprHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L144-L149):
    - **`someHole` (`holeToExprStateHLLC Ω h = some _`)**: evaluates `v` via `EvalValWithPrev Ω ρ v (evalHolePrev? ρ h) hv?` (preserving previous subvalues at inner `.loanMut` / `.bot` leaves when `h` is rooted in `Ω.env`).
    - **`noneHole` (`holeToExprStateHLLC Ω h = none`)**: evaluates `v` via `EvalValDefault Ω ρ v hv?` (mapping `.bot τ` / `.loanMut ℓ τ` / `.ignored τ` to `some (defaultHLLCVal τ)`).
- **Pure Backward Closure Evaluation ([`EvalPureHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L844-L846) `: HLLC.Expr → Option HLLC.Val → Prop`)**:
  Evaluates closed backward closure applications under the empty function table `[]` (`some hv` iff `∃ n, HLLC.StepEval [] n e (.val hv)`), enabling `ReorgEnv.endAbstraction` to evaluate `backVar A.absId ()` without taking `prog_hllc` as a parameter (lifted to `prog_hllc` in Layer A via `HLLC.StepEval.prog_weaken` / `prog_weaken_empty`).
- **Black-Box Closure & Result Equivalence (`ClosureEquiv`, `HLLCValEquiv`, `EvalEquiv`)**:
  Because every backward closure stored at `backVar A.absId` is a pure first-order `Tuple → Tuple` function (neither inputs nor outputs contain closures in `LLBC#` translations), we define in [`HLLC/Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean):
  ```lean
  -- TODO: a logical relation (indexed by `HLLC.Ty`) would be more principled,
  -- but we do not (yet) need to care about higher-order functions.
  def ClosureEquiv (f₁ f₂ : HLLC.Val) : Prop :=
    ∀ (arg : HLLC.Val) (out : Option HLLC.Val),
      EvalPureHLLC (.app (.val f₁) (.val arg)) out ↔
      EvalPureHLLC (.app (.val f₂) (.val arg)) out
  ```
  with `HLLCValEquiv : HLLC.Val → HLLC.Val → Prop` defined structurally on `.lit`/`.pair`/`.inl`/`.inr` and via `ClosureEquiv` on `.lam` (reducing to `=` when `v.hasNoLam`), and `HLLCResultEquiv` / `EvalEquiv` mirroring [`Simplifier/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Simplifier/Semantics.lean#L1573-L1576):
  ```lean
  inductive HLLCResultEquiv : HLLC.Result → HLLC.Result → Prop where
    | val {v₁ v₂ : HLLC.Val} : HLLCValEquiv v₁ v₂ → HLLCResultEquiv (.val v₁) (.val v₂)
    | panic : HLLCResultEquiv .panic .panic

  def EvalEquiv (prog_hllc : HLLC.Prog) (e₁ e₂ : HLLC.Expr) : Prop :=
    (∀ m₁ res₁, res₁ ≠ .div → HLLC.StepEval prog_hllc m₁ e₁ res₁ →
      ∃ m₂ res₂, HLLC.StepEval prog_hllc m₂ e₂ res₂ ∧ HLLCResultEquiv res₁ res₂) ∧
    (∀ m₂ res₂, res₂ ≠ .div → HLLC.StepEval prog_hllc m₂ e₂ res₂ →
      ∃ m₁ res₁, HLLC.StepEval prog_hllc m₁ e₁ res₁ ∧ HLLCResultEquiv res₁ res₂)
  ```

#### Single-State Well-Formedness Invariants on `Σ : EnvState`
Single-state invariants on `EnvState` split into two layers:
1. **Structural & Value-Coherent `Σ.WF` (`EnvState.WF Σ` in [`HLLC/StateWF/Basic.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/StateWF/Basic.lean))**:
   - `wf_Ω : Σ.Ω.WF`: operational borrow/loan well-formedness of `Σ.Ω`.
   - `uniqueLoanShr : Σ.Ω.UniqueLoanShr` (`∀ ℓ, AtMostOneOf (Val.countLoanShr ℓ) Σ.Ω`): every shared loan identifier `ℓ` occurs at most once across `Σ.Ω`, ensuring `State.findSharedLoanVal? ℓ` is canonical and invariant under unrelated updates.
   - `loanShrClean : Σ.Ω.LoanShrClean` (`IsZeroOf Val.badLoanShrClean Σ.Ω`): every `.loanShr ℓ u` in `Σ.Ω` has `u.canTakeImmBor = Bool.true` (no `.bot`, `.loanMut`, `.borrowRes`, or `.ignored` inside shared loans), ensuring shared-borrow chase via `EvalVal` always yields `some hv`.
   - `toRhoWF : Σ.RhoWF` (maintained without `Σ.Ω.WF` by `EnvState.stepTo` / `HLLCEnv.syncToState`):
     - `sym_bound`: `¬ Σ.Ω.FreshSym σ → (Σ.ρ.lookup? (symVar σ)).isSome`.
     - `abs_bound`: every $A \in \Sigma.\Omega.\text{abs}$ has `backVar A.absId` bound in `Σ.ρ`.
     - `no_tmp`: `Σ.ρ.NoTmpVars` (`Σ.ρ` never binds `tmpVar idx`).
   - `valCoherent : Σ.ValCoherent`:
     ```lean
     def EnvState.ValCoherent (S : EnvState) : Prop :=
       ∀ (id : Ident) (w : Val),
         S.Ω id = some w → w.isBot = Bool.false →
         ∃ hv, S.ρ.lookup? (identToHLLC id) = some hv ∧
           EvalValWithPrev S.Ω S.ρ w (some hv) (some hv)
     ```
     Adding `uniqueLoanShr`, `loanShrClean`, and `valCoherent` on `EnvState.WF` (rather than raw `RhoWF`) keeps `S.Ω.WF`-free `RhoWF` proofs untouched while giving `ValCoherent` preservation full access to shared-loan uniqueness and cleanliness.
2. **Semantic Typing & Total-Closure Sync (`EnvState.SemWF prog_hllc Σ`)** — *used by the bridge and simulation theorems*:
   - `Σ.WF` (giving `wf_Ω`, `toRhoWF`, and `val_coherent` for all non-`.bot` `Ω id = some w`).
   - **Symbolic Value Typing**: Every `.sym σ τ` occurring in `Σ.Ω` has `Σ.ρ.lookup? (symVar σ) = some v_σ` with `ValHasType prog_hllc v_σ (eraseTySharp τ)`.
   - **Region Abstraction Closure Typing & Total Evaluation**: Every $A \in \Sigma.\Omega.\text{abs}$ has `Σ.ρ.lookup? (backVar A.absId) = some (.lam x body)` closed and well-typed at `A.backFnTy`, totally evaluating via `EvalPureHLLC` on any well-typed input tuple of $A.\text{numLoansMut}$ values to `some out` (a well-typed output tuple of $A.\text{numBorrowsMut}$ values).

> **Concrete State Specialization**:
> When `Σ.Ω.isConcrete` (no `.sym` and `Σ.Ω.abs = []`), `EvalVal` / `EvalValWithPrev` depend only on `Σ.Ω` at live leaves. Initializing `Σ.ρ` from `Σ.Ω` immediately satisfies both `Σ.WF` and `Σ.SemWF prog_hllc`.

---

### 4.2 Binary Relations on `EnvState`: `StateRelEnv`, `ReorgEnv`, and `StepEvalStmtEnv`

None of `StateRelEnv`, `ReorgEnv`, or `StepEvalStmtEnv` take `prog_hllc` as an argument; their environment updates are `: Prop` relations over the pre-state `(Ω, ρ)` and rule parameters (wrapped in `S.stepTo Ω' ρ'` to enforce `RhoWF` synchronization):

- **`StateRelEnv S_l S_r`** (and merge-counting `StateRelMEnv m S_l S_r` in [`HLLC/Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L860-L1275)):
  - `refl` / `trans`: reflexive and transitive on `EnvState`.
  - **`envEquiv Ω ρ₀ ρ₁` (`StateRelEnv ⟨Ω, ρ₀⟩ ⟨Ω, ρ₁⟩`)**: relates two environments on the **same** `Ω` whenever they agree on the **live data of `Ω`**:
    - **`symVar σ`** (`¬ Ω.FreshSym σ`): both bound and related by `HLLCValEquiv`;
    - **`backVar A.absId`** ($A \in \Omega.\text{abs}$): both bound to `.lam`s related by `ClosureEquiv`;
    - **`identToHLLC id`** (`Ω id = some w` with `w.isBot = Bool.false`): both bound (`some hv₀`, `some hv₁`), matching `w`'s `.pair` / `.inl` / `.inr` structure and equal at all live (non-`.bot`, non-`.loanMut`) leaves (ignoring dead variables and dead `.bot`/`.loanMut` leaves such as `42` vs `0` in `FreshMutLoanRel.step_pullback`).
  - `toSymbolic`: binds `symVar σ` via `EvalHoleOrVal S_l.Ω S_l.ρ h v hv?`.
  - `moveValue` / `reborrowMutBorrow` / `freshSharedBorrow`: binds `anonVar u` via `EvalHoleOrVal S_l.Ω S_l.ρ h v hv?` (preserving previous subvalues on inner `.loanMut` / `.bot` leaves).
  - `freshMutLoan`: binds `anonVar u` via `EvalHoleOrVal S_l.Ω S_l.ρ h v hv?`; when `h = .id id_root` and `v.isBot = Bool.true`, sets `identToHLLC id_root ↦ defaultHLLCVal τ` (aligning with `StateRelHLLC.freshMutLoan` while preserving `v = .bot τ` support for `FreshMutLoanRel.step_pullback`), and otherwise runs `RefreshHoleRootEnv`.
  - `anonValue`: binds `anonVar u` via `EvalValDefault S_l.Ω S_l.ρ v hv?`.
  - `reborrowSharedLoan` / `reborrowSharedBorrow`: evaluates via `EvalHoleOrVal`, binds fresh `.sym`s in `v_fresh` via `bindValSymsOptEnv`, and sets `backVar absId` to `.lam (tmpVar 0) (.val (.lit .unit))`.
  - `toAbs`: erases `anonVar u` and applies [`ToAbsEnv`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L362-L410) (substituting `ρ` into synthesized closure bodies so every `backVar A.absId` is bound to a closed `.lam`; `ToAbsSourceExpr.unbound` is restricted to `v.isBot = Bool.true`).
  - `mergeAbs`: applies [`MergeAbsEnv`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L510-L530) — **substituting `S_l.ρ` into the composed closure body before erasing `backVar A₀.absId` and `backVar A₁.absId`**, then binding `backVar A.absId` to the closed composed `.lam`.
  - `clearAbs`: erases `backVar A.absId` from `S_l.ρ`.
  - `absPerm`: updates `backVar A.absId` via `applyAbsPermHLLC` (substituting `S_l.ρ` into the permutation adapter body so the updated closure remains closed).
  - All other constructors preserve `S_l.ρ` (up to `stepTo`).

- **`ReorgEnv m S S'`** (and `ReorgStarEnv` in [`HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean#L990-L1080)):
  - `expandPair`: unpacks `S.ρ.lookup? (symVar σ) = some (.pair v₀ v₁)` into `symVar σ₀ ↦ v₀` and `symVar σ₁ ↦ v₁`.
  - `endMutBorrow` (`ApplyReorgEndMutEnv`):
    - If `h_loan` is in `S.Ω.env`, updates `identToHLLC root` in `ρ` via `EvalValWithPrev` seeded with the previous root value.
    - If `h_loan` is inside $A \in S.\Omega.\text{abs}$ at active `.loanMut` index $i$, partially applies `backVar A.absId` at index $i$ and **substitutes `S.ρ`** into the wrapper closure body before rebinding `backVar A.absId`.
  - `endAbstraction` (`ApplyReleaseAbsValsEnv`): evaluates the closed $0$-argument closure `S.ρ.lookup? (backVar A.absId)` on `.lit .unit` via `EvalPureHLLC`, unpacks the returned $p$-tuple `(v₁, ..., v_p)`, erases `backVar A.absId`, and binds `symVar σ_k ↦ v_k`, `anonVar u_k ↦ v_k` (plus `anonVar u_shr` for released shared borrows).
  - `seq` / `none` / shared & reserved reorganization steps: compose or preserve `S.ρ`.

- **`StepEvalStmtEnv m prog n S s res`** ([`HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean#L1775-L1888)):
  Operational fuel-indexed big-step evaluation lifted to `EnvState` (using `CopyValEnv`, `EvalOpEnv`, `EvalRvalEnv`, `EvalArgsEnv`, `PassArgsEnv`, `InitVarsEnv`, `DropVarsEnv`, `PopReturnEnv`, and `ApplyAssignWriteEnv` — using `EvalHoleOrVal` / `EvalValWithPrev` on non-`.bot` overwritten `v_p` saves), proved two-way equivalent to base `StepEvalStmt` in [`EquivHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/EquivHLLC.lean#L913-L959).

---

### 4.3 Orthogonal Proof Architecture: Bridge Lemmas vs. Commutation Lemmas

Splitting `*HLLC` and `*Env` factors the soundness proof into two orthogonal layers, using **existential HLLC fuel (`∃ m`)** and **bidirectional `EvalEquiv`** uniformly:
- **Why HLLC fuel stays existential (`∃ m`)**: `StepEvalStmtEnv.reorg` consumes `0` LLBC fuel (`n + 1 ↦ n + 1`), whereas `HLLC.StepEval.appVal` decrements HLLC fuel (`n + 1 ↦ n`) on closure calls in `endAbstraction` (required by `type_safety`'s `(n, e.numNodes)` termination measure). Distinct HLLC fuels reconcile at the top level via `StepEval.mono_fuel` + [`hllc_val_and_panic_contradiction`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean#L626-L633).
- **Why bidirectional `EvalEquiv` (over `HLLCResultEquiv`) is required**: Sequential composition (`s₀ ; panic`), loops, and calls need both backward (`K[i] → e` at `ret`) and forward (`e → K[i]` and `.panic ↔ .panic` on aborting continuations) propagation, while functions with `&mut` parameters return `(retVal, backClosures)` containing `.lam`s that match up to `HLLCValEquiv`.

#### Layer A: Single-Transition Bridge Lemmas (`*HLLC` Syntax $\to$ `*Env` + `EvalEquiv`)
Each bridge lemma involves only a **single** symbolic transition ($\Omega_1 \mapsto \Omega_2$) and shows that the `letIn` / closure wrappers synthesized by `*HLLC` preserve `EvalEquiv` from `Σ₁.ρ` to `Σ₂.ρ`:

```lean
/-- Horizontal Bridge: Evaluating StateRelHLLC let-bindings steps Σ₁ to Σ₂ with StateRelEnv Σ₁ Σ₂. -/
theorem StateRelHLLC.eval_hllc
    {prog_hllc : HLLC.Prog} {Σ₁ : EnvState} {Ω₂ : State} {k₂ k₁ : HLLC.Expr}
    (hΣ₁ : Σ₁.SemWF prog_hllc)
    (hrel : StateRelHLLC Σ₁.Ω Ω₂ k₂ k₁) :
    ∃ Σ₂, Σ₂.Ω = Ω₂ ∧ Σ₂.SemWF prog_hllc ∧ StateRelEnv Σ₁ Σ₂ ∧
      EvalEquiv prog_hllc (k₂.substMany Σ₂.ρ) (k₁.substMany Σ₁.ρ)

/-- Vertical Bridge: Evaluating ReorgHLLCM let-bindings steps Σ to Σ' with ReorgEnv Σ Σ'. -/
theorem ReorgHLLCM.eval_hllc
    {prog_hllc : HLLC.Prog} {Σ : EnvState} {Ω' : State} {k' k : HLLC.Expr}
    (hΣ : Σ.SemWF prog_hllc)
    (hreorg : ReorgHLLCM .llbcSharp Σ.Ω Ω' k' k) :
    ∃ Σ', Σ'.Ω = Ω' ∧ Σ'.SemWF prog_hllc ∧ ReorgEnv .llbcSharp Σ Σ' ∧
      EvalEquiv prog_hllc (k'.substMany Σ'.ρ) (k.substMany Σ.ρ)
```
Additionally, for `StateRelEnv.envEquiv Ω ρ₀ ρ₁`, any continuation `e` well-typed under `Ω` satisfies `EvalEquiv prog_hllc (e.substMany ρ₀) (e.substMany ρ₁)`, proved by syntactic lifting + direct rule induction on `HLLC.StepEval` (mirroring [`StepEval.of_simExpr`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Simplifier/Semantics.lean#L1659-L1662) in the simplifier and applying `ClosureEquiv` + `StepEval.prog_weaken_empty` at `.app`).

#### Layer B: Two-State Commutation Lemmas on `EnvState` (Full Unified Cutover Replacing Old `State`-Only Semantics)
- **Why constructive `StateRelEnv` is needed (and why `State`-only `StateRel` / `Reorg` cannot be kept under the hood)**: When `endMutBorrow` ends a loan inside $A$, or `mergeAbs` cancels an internal loan-borrow pair, or `absClearValue` drops a plain value, `LLBC#` replaces that entry in `A.vals` with `.ignored τ` — erasing the concrete value from `Ω` so it survives *only* inside `ρ(backVar A.absId)`. Any intermediate step that forgot `ρ` (operating only on `State`) would lose the runtime closure updates and symbolic bindings, making it impossible to derive `StateRelEnv Σ'_l Σ'_r` or simulate `(e.substMany Σ_r.ρ)`.
- **Full Single-Semantics Cutover**: Rather than maintaining duplicate `State`-only `StateRel`, `Reorg`, `StepEvalStmt`, `SymEvalStmt`, and `BorrowChecks` alongside `*Env` / `*HLLC`, we delete the duplicated old semantics and old borrow-checker completely and port the entire `LLBCSharp/` proof stack (`Reborrow/`, `Reorg/`, `LLBCPlus/`, `SubstAndFrame/`, `CallFraming/`, `Translation/`) directly to `EnvState` (`StateRelEnv`, `ReorgEnv`, `StepEvalStmtEnv`) and `SymEvalStmtHLLC` / `BorrowChecksHLLC`, closing non-identical closure wrappers via `StateRelEnv.envEquiv` + [`stepEval_app_lam_val`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Simplifier/Semantics.lean#L111-L113) / [`semEquiv_letIn_val`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Simplifier/Semantics.lean#L65-L66):

```lean
theorem ReorgEnv.preserves_rel
    {Σ_l Σ_r Σ'_r : EnvState}
    (hΣ_l : Σ_l.WF)
    (hrel : StateRelEnv Σ_l Σ_r)
    (hreorg : ReorgEnv .llbcSharp Σ_r Σ'_r) :
    ∃ Σ'_l, ReorgStarEnv .llbcPlus Σ_l Σ'_l ∧ StateRelEnv Σ'_l Σ'_r
```

**Why `StateRelEnv.trans` works seamlessly**:
```text
Σ₀  ──── h₁ ────>  Σ₁  ──── h₂ ────>  Σ₂
│                  │                  │
│ ReorgEnv         │ ReorgEnv         │ ReorgEnv
▼                  ▼                  ▼
Σ'₀ ─── h'₁ ───>  Σ'₁ ─── h'₂ ───>  Σ'₂
```
In the `trans h₁ h₂` case (`Σ₀ ≤ Σ₁ ≤ Σ₂`):
1. IH on `h₂` and `Σ₂ ↪ Σ'₂` yields `Σ'₁` with `Σ₁ ↪* Σ'₁` and `h'₂ : Σ'₁ ≤ Σ'₂`.
2. IH on `h₁` and `Σ₁ ↪* Σ'₁` yields `Σ'₀` with `Σ₀ ↪* Σ'₀` and `h'₁ : Σ'₀ ≤ Σ'₁`.
3. `StateRelEnv.trans h'₁ h'₂` yields `Σ'₀ ≤ Σ'₂`.

**Why the Base Commutation Squares Hold (Up to `StateRelEnv.envEquiv`)**:
- **`endMutBorrow` into $A$ across `toAbs` ([`ToAbs.update_loanMut`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Reorg/EndMutBorrow.lean#L3114-L3220))**:
  On $\Sigma_r$, partially applying `backVar A.absId = (λ z => z)` to $v_r$ produces a closed $0$-argument wrapper closure returning $v_r$. On $\Sigma_l$, `endMutBorrow` updates `.unnamed u` from `.borrowMut ℓ_mb (.loanMut ℓ τ)` to `.borrowMut ℓ_mb v_r`, and `ToAbsEnv` produces `(λ _ => v_r)`. The two `.lam`s are syntactically distinct, so they are related by `ClosureEquiv` inside `StateRelEnv.envEquiv`.
- **`endAbstraction` across `toAbs` ([`EndAbstraction/StripAbs.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Reorg/EndAbstraction/StripAbs.lean))**:
  On $\Sigma_r$, `ReorgEnv.endAbstraction` evaluates `backVar A.absId ()` via `EvalPureHLLC` and binds `symVar σ` to that value; on $\Sigma_l$, `StateRelEnv.toSymbolic` binds `symVar σ` via `EvalHoleOrVal`, agreeing up to `HLLCValEquiv`.
- **`endAbstraction` across `mergeAbs` ([`EndAbstraction/Preservation.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Reorg/EndAbstraction/Preservation.lean#L1553-L1557))**:
  When $A_m$ (merged from $A_0$ and $A_1$) is ended on $\Sigma_r$, `EvalPureHLLC` evaluates `backVar A_m.absId ()`: calling $A_1$'s closed closure on `()` to get its borrow outputs (including canceled $y_\ell$), plugging $y_\ell$ into $A_0$'s closed closure, and returning `(out₀, out₁_rem)`. On $\Sigma_l$, `endAbsWithLoans_comm_mergeAbs_same_ty` executes (1) `endAbstraction A₁`, (2) `endMutBorrow` for each canceled loan $\ell$ (partially applying $A_0$'s closure to $y_\ell$), and (3) `endAbstraction A₀`. By determinism of `EvalPureHLLC`, both paths bind every released `symVar σ_i` and `anonVar u_i` to the exact same `HLLC.Val`!

---

## 5. Top-Level Simulation, Adequacy, and `Choose.lean` Trace

### 5.1 Forward Simulation, `callSymbolic` Bridge, & End-to-End Adequacy (`ForwardSimulation.lean`, [`Adequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean))

```lean
theorem forward_simulation_llbcSharp_to_hllc
    {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecksHLLC prog prog_hllc fd fd_hllc)
    (n : Nat) :
    ∀ {Σ_l Σ_r : EnvState} {s : Stmt} {S : List (Outcome × State)}
      {K : List HLLC.Expr} {e : HLLC.Expr},
      Σ_l.isConcrete → Σ_l.SemWF prog_hllc → Σ_r.SemWF prog_hllc →
      StateRelEnv Σ_l Σ_r →
      SymEvalStmtHLLC prog prog_hllc Σ_r.Ω s S K e →
      -- 1. Divergence in LLBC+
      (StepEvalStmtEnv .llbcPlus prog n Σ_l s .div) ∨
      -- 2. Panic in LLBC+ actively steps to .panic in HLLC
      (∃ Σ'_l, StepEvalStmtEnv .llbcPlus prog n Σ_l s (.done .panic Σ'_l) ∧
        ∃ m, HLLC.StepEval prog_hllc m (e.substMany Σ_r.ρ) .panic) ∨
      -- 3. Non-panic termination in LLBC+ matches a symbolic branch continuation via EvalEquiv
      (∃ r Σ'_l Σ'_r (i : Nat) (hi : i < S.length),
        r ≠ .panic ∧
        StepEvalStmtEnv .llbcPlus prog n Σ_l s (.done r Σ'_l) ∧
        S[i]'hi = (r, Σ'_r.Ω) ∧
        Σ'_l.isConcrete ∧ Σ'_l.SemWF prog_hllc ∧ Σ'_r.SemWF prog_hllc ∧
        StateRelEnv Σ'_l Σ'_r ∧
        EvalEquiv prog_hllc ((K[i]'(by omega)).substMany Σ'_r.ρ) (e.substMany Σ_r.ρ))
```

- **Dedicated `callSymbolic` Callee-to-Caller Bridge (`LeanDev/LLBCSharp/CallFraming/CallSymbolic.lean`)**:
  In the inductive step for `SymEvalStmtHLLC.callSymbolic` (`dest := fnName(args)`), `callSymbolic_preserves` connects the callee's `BorrowChecksHLLC` contract (`initSymWrapHLLC` + `finalContHLLC` on `fd_hllc`) with the fuel-$n$ induction hypothesis and `CallFraming` (`InstSig`):
  - **`callDiv`**: immediate Branch 1.
  - **`callPanic`**: IH on `fd.body` yields `∃ m, HLLC.StepEval prog_hllc m (fd_hllc.body.substMany ...) .panic`, so `.call fnName ...` evaluates to `.panic` and [`applyCallSymbolicHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean#L548-L570) aborts to `.panic` (Branch 2).
  - **`callRet`**: IH on `fd.body` + `StateRelHLLC.eval_hllc` at `finalContHLLC` shows `.call fnName ...` evaluates to a result `HLLCValEquiv` to `(retVal, backClosures)`, updating the caller environment to a state related by `StateRelEnv` (via `StateRelEnv.envEquiv` on the instantiated abstractions `As`) so continuation `k` satisfies `EvalEquiv` (Branch 3).

- **End-to-End Adequacy for Both Raw & Simplified `prog_hllc` ([`Adequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean))**:
  Combining `forward_simulation_llbcSharp_to_hllc` with concrete `StepEvalStmtEnv .llbc` $\leftrightarrow$ `LLBC.StepEvalStmt .llbc` (`Translation/`), `LLBC` $\leftrightarrow$ `PL` bisimulation, and [`HLLC.stepEval_simplify_panic`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Simplifier/Semantics.lean#L2125-L2130) establishes:
  - `progAdequateHLLC_of_borrowChecksHLLC` (and its simplified counterpart over [`BorrowChecksSimplifiedHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/TranslateHLLC.lean#L1177-L1181) where `prog_hllc = HLLC.simplifyProg prog_hllc_raw`): if concrete `LLBC` panicked, Branch 2 would give `.panic` in `prog_hllc_raw`, which `stepEval_simplify_panic` pushes forward to `.panic` in simplified `prog_hllc`!
  - `llbc_not_panic_of_hllc_eval_val` & `pl_not_panic_of_hllc_eval_val`: if `HLLC.eval prog_hllc fuel d (.call fd.name []) = some (.val v)` (on either raw or simplified `prog_hllc`), then by [`hllc_val_and_panic_contradiction`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean) neither `LLBC` nor compiled `PL` execution of `fd` ever panics for any step count $n$.
  - `end_to_end_hllc_to_pl_safety`: full `ProgSafe prog`, `LLBC` panic-freedom, `PLSafe`, `LLBCPLBisimilar`, and `PL` panic-freedom from a single pure `HLLC.eval` proof (`by rfl`).

### 5.2 Complete Trace of `choose` Under the Unified Pipeline

Consider `choose<'a>(b: bool, x: &'a mut i32, y: &'a mut i32) -> &'a mut i32` ([`Examples/Choose.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Choose.lean)):
1. **`InitSym` & `initSymWrapHLLC` ($\Omega_0$)**:
   - Parameters: `b ↦ .sym 0 .bool`, `x ↦ .borrowMut 0 (.sym 1 .int)`, `y ↦ .borrowMut 1 (.sym 2 .int)`.
   - Initial signature abstraction $A_0 \in \Omega_0.\text{abs}$:
     `vals = [.borrowMut 0 _, .borrowMut 1 _, .loanMut 0 .int, .loanMut 1 .int]` ($2$ borrows, $2$ loans).
   - `initSymWrapHLLC` wraps the translated body with:
     ```lean
     let _sym_ = v_b in
     let _sym__ = v_x in
     let _sym___ = v_y in
     let _back_ = (λ _tmp_ => _tmp_) in
     <body_expr>
     ```
     *(shown below with readable indices `sym_0`, `sym_1`, `sym_2`, `back_0` for `symVar 0..2` and `backVar 0`)*.
2. **`then` Branch (`ret := move x; return`)**:
   - `ret := move x` sets `v_ret = v_x`.
   - `ReorgHLLCM.endMutBorrow` ends `y` (`.borrowMut 1 (.sym 2 .int)`) into $A_0$'s second active `.loanMut` (`.loanMut 1 .int`), partially applying `back_0` at loan `1`:
     ```lean
     let back_0 = (λ z_0 => back_0 (z_0, sym_2))
     ```
     Now $A_0$ has $1$ active `.loanMut` (`.loanMut 0 .int`) and $2$ active `.borrowMut`s.
   - At `BorrowChecksHLLC` (`StateRelHLLC Ω' Ω₁`):
     - `reborrowMutBorrow` reborrows `ret` ($\ell = 0 \to \ell_{\text{ret}} = 2$) into `.unnamed u`, emitting `let anon_u = sym_1`.
     - `toAbs` converts `.unnamed u` (`borrow^m 0 (loan^m 2 int)`) into $A_1$ (`[.borrowMut 0 _, .loanMut 2 .int]`), emitting `let back_1 = (λ z_2 => z_2)`.
     - `toSymbolic` coarsens `ret`'s inner value to `.sym 3 .int`, emitting `let sym_3 = sym_1`.
     - `mergeAbs` (`MergeAbs.mutCancel` canceling `.loanMut 0` in $A_0$ with `.borrowMut 0` in $A_1$ into $A_0'$) emits:
       ```lean
       let back_0 = (λ z_2 => let y_0 = back_1 z_2 in back_0 y_0)
       ```
     - `finalContHLLC` at $\Omega_1$ returns `(v_ret, back_0)`, which $\beta$-reduces to `(v_x, λ z_2 => (z_2, v_y))`!
3. **`else` Branch (`ret := move y; return`)**:
   - Symmetrically ends `x` into $A_0$'s first active `.loanMut` (`.loanMut 0 .int`), reborrows `ret`, and returns `(v_ret, back_0)`, which $\beta$-reduces to `(v_y, λ z_2 => (v_x, z_2))`!

---

## 6. Unified Single-Semantics Cutover, Parallelization Graph & Strengthened Boundary Lemmas

### 6.1 Cutover Inventory: What Gets Deleted vs. Kept
- **Exists Only Once (Retained in `LLBCSharp/Basic/`)**:
  - [`Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Syntax.lean), [`Val.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Val.lean), [`State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/State.lean), [`Holes.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Holes.lean).
  - Structural `State`-level building blocks in [`Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Refinement.lean) (`ToAbs`, `MergeAbs`, `RewriteBorrowShr`, `RewriteBorrowShrRes`, `RewriteBorrowShrList`, `SharedReborrowVal`) and [`Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Semantics.lean) (`ResolvePlace`, `ReadPlace`, `SharedLoanStep`, `MatchBranch`, `ProjBorrow`, `InitExtern`, `ProjOutput`, `InstSig`, `InitSym`, `FinalSym`), plus `MarkedState` in [`Join/MarkedState.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Join/MarkedState.lean) (used by `CallFraming/Projections.lean`).
- **Exists Twice (Deleted & Replaced)**:
  - **Old `LLBCSharp` Operational & Refinement Semantics & Temporary Equivalence Scaffolding**: `StateRel`, `ValStateRel`, `StateRelM`, `CopyVal`, `EvalOp`, `EvalRval`, `EvalArgs`, `ReleaseAbsVals`, `Reorg`, `ReorgStar`, `InitVars`, `PassArgs`, `DropVars`, `PopReturn`, `StepEvalStmt`, `Diverges`, `SymEvalStmt`, `BorrowChecks`, [`Basic/Simulation.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Simulation.lean), [`Join/Collapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Join/Collapse.lean), and [`HLLC/EquivHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/EquivHLLC.lean) $\to$ replaced directly by their `HLLC/Basic/*` drop-in counterparts (`StateRelEnv` + `StateRelHLLC`, `ValStateRelEnv`, `StateRelMEnv`, `*Env` operational judgments, `SymEvalStmtHLLC`, `BorrowChecksHLLC`; standalone `eraseTySharp ↔ stripRefs` and `EvalVal*.exists` helpers move into `Basic/State.lean`).
  - **Old Borrow-Checker (`Examples/Utils/`)**: `checkBranch`, `checkBorrowChecks`, `borrowChecks_of_checkBorrowChecks` in [`BorrowCheck.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/BorrowCheck.lean) and all old `SymEvalStmt` / `StateRel` / `Reorg` checker-soundness theorems in [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean), [`JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean), and [`ReorgAndStateRel.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean) $\to$ deleted (retaining only `initStateAuto?` and untrusted candidate-search heuristics called by [`TranslateHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/TranslateHLLC.lean)).

### 6.2 Topological Build Order & Parallelization Plan

```mermaid
flowchart TD
    S0["Stage 0: Core Cutover (Merge HLLC/Basic/* into LLBCSharp/Basic/*, delete Join/Collapse & old checker)"]
    S1a["Stage 1a: StateWF/* (EnvState.WF preservation)"]
    S1b["Stage 1b: Reborrow/* (Lift PostRel, LoanInsideStep, SBInsideStep to StateRelEnv)"]
    S2A["Stage 2 Track A: Reorg/* (Base + Pullback, then 6 reorg rules in parallel -> ReorgEnv.preserves_rel)"]
    S2B["Stage 2 Track B: LLBCPlus/* (RenameAnon + ResolveAndAssign, then 5 op/rval modules in parallel)"]
    S2C["Stage 2 Track C: SubstAndFrame/* (ClosedEnv + IdSubst, SubstPreservation, Union, ExtBorrowInv, Frame)"]
    S2D["Stage 2 Track D: Translation/* (Concrete .llbc <-> LLBC) + Layer A HLLC Bridges (StateRelHLLC/ReorgHLLCM.eval_hllc)"]
    S3a["Stage 3a: CallFraming/IfSymbolic.lean"]
    S3b["Stage 3b: CallFraming/MatchSymbolic.lean"]
    S3c["Stage 3c: CallFraming/Projections.lean + CallSymbolic.lean"]
    S4["Stage 4: ForwardSimulation.lean & Adequacy.lean"]

    S0 --> S1a --> S1b
    S1b --> S2A
    S1b --> S2B
    S1b --> S2C
    S0 --> S2D
    S2A --> S3a & S3b & S3c
    S2B --> S3a & S3b & S3c
    S2C --> S3a & S3b & S3c
    S2D --> S3c
    S3a & S3b & S3c --> S4
```

1. **Stage 0 — Core Semantics & Borrow-Checker Cutover (Sequential)**:
   - Delete old borrow-checker in `Examples/Utils/`, merge `HLLC/Basic/{State,Refinement,Semantics,Simulation}.lean` into `LLBCSharp/Basic/`, delete `Join/Collapse.lean`, and lock down the strengthened boundary theorem signatures.
2. **Stage 1 — Foundation Layer (Sequential prerequisite for Stage 2)**:
   - **Stage 1a (`StateWF/`)**: Prove `EnvState.WF` preservation (`Counting`, `Basic`, `Refinement`, `Semantics`).
   - **Stage 1b (`Reborrow/`)**: Lift `BorrowRewrite`, `PathLift`, `Split`, `Closure`, `PostRel`, `LoanInsideStep`, `SBInsideStep`, and `Sync` to `StateRelEnv`.
3. **Stage 2 — 4 Disjoint Parallel Workstreams** (encapsulated by `SimPreservationHyp`):
   - **Track A (`Reorg/`)**: After `Reorg/{Base,Pullback}.lean`, the **6 reorganization rules** (`ActivateReserved`, `EndShrResBorrow`, `EndSharedLoan`, `EndMutBorrow`, `EndAbstraction/*`, `ExpandPair/*`) are mutually independent and can themselves be proved in parallel before assembling `Reorg/Preservation.lean`.
   - **Track B (`LLBCPlus/`)**: After `RenameAnon.lean` and `ResolveAndAssign.lean`, `MatchBranch`, `Copy`, `MutBorrow`, `ReservedBorrow`, and `SharedBorrow/{FreshLoan,Reborrow}` run in parallel and assemble in `LLBCPlus/Preservation.lean`.
   - **Track C (`SubstAndFrame/`)**: Proves `IdSubst` (`shiftVars` / `applySubst`), `SubstPreservation` (`substSymEnv`), `Union`, `ExtBorrowInv`, and `Frame` (`EnvState.union`) completely independently of Tracks A & B.
   - **Track D (`Translation/` + Layer A Pure HLLC Bridges)**: Ports `Translation/` (`StepEvalStmtEnv .llbc` $\leftrightarrow$ `LLBC.StepEvalStmt .llbc`, where concrete execution has no `.sym` or `abs`) and proves Layer A syntactic-to-semantic HLLC bridges (`StateRelHLLC.eval_hllc`, `ReorgHLLCM.eval_hllc`, `envEquiv` continuation equivalence).
4. **Stage 3 — `CallFraming/` (3-Way Parallel once Tracks A–C land)**:
   - `IfSymbolic.lean`, `MatchSymbolic.lean`, and `Projections.lean` + `CallSymbolic.lean` run independently in parallel.
5. **Stage 4 — Top-Level Simulation & End-to-End Adequacy**:
   - Assemble `ForwardSimulation.lean` (`forward_simulation_llbcSharp_to_hllc`) and direct HLLC-to-LLBC-to-PL adequacy in `Adequacy.lean`.

### 6.3 The 5 Strengthenings Required on the Encapsulating Boundary Lemmas

To ensure every parallel track in Stages 2–3 composes cleanly without unprovable subgoals:

1. **Strengthen `Ω_l.WF` $\to$ `S_l.WF` (`EnvState.WF`) Across All Preservation Lemmas (Tracks A, B, C, Stage 3)**:
   - Every commutation lemma (`ReorgEnv.preserves_rel`, `EvalOpEnv.preserves_rel`, `EvalRvalEnv.preserves_rel`, `AssignWriteEnv.preserves_rel`, and every obligation of `SimPreservationHyp`) takes `(hS_l : S_l.WF)` (bundling `wf_Ω`, `uniqueLoanShr`, `loanShrClean`, `RhoWF`, and `valCoherent`).
   - *Why required*: Commuting `StateRelEnv.toSymbolic` (which evaluates `v` via `EvalVal`) past `endMutBorrow`, `moveValue`, or `assign` (which read/write root identifiers in `S_l.ρ` via `EvalHoleOrVal`) needs `S_l.ValCoherent` + `uniqueLoanShr` + `loanShrClean` to discharge `StateRelEnv.envEquiv` (`ValLiveAgree`).

2. **Pair/Closure Shape & `SemWF` Alignment (Track A `ExpandPair` / `EndAbstraction` & Stage 4)**:
   - `ReorgEnv.expandPair` carries `(hlook_ρ : S.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁))`. When `S_r` steps via `expandPair`, `hlook_ρ` holds on `S_r`; across `StateRelEnv S_l S_r`, either `σ` already existed in `S_l` (preserved as `.pair` by `HLLCValEquiv`) or was introduced by `toSymbolic` on `v` of product type (so `EvalVal` yields `.pair`).
   - In Stage 4 (`HLLC.StepEval` backward simulation of `letTuple` in `applyAbsPermHLLC` / `endAbstraction`), `SemWF prog_hllc S` guarantees every `.sym σ τ` has `ValHasType` and every `backVar A.absId` closure maps well-typed `.loanMut` inputs to a well-typed output tuple matching `A.borrowsMutTyped`.

3. **`ValStateRel` $\to$ `ValStateRelEnv` Binding Both `.var x` and `progVar x` (Track B — `LLBCPlus/`)**:
   - `ValStateRelEnv v_l S_l v_r S_r` quantifies over fresh `x : Var` setting **both** `S.Ω.set (.var x) v` **and** `S.ρ.setOpt (progVar x) hv?` (`EvalVal S.Ω S.ρ v hv?`), transporting `ValLiveAgree` on evaluated operand/rvalue results directly into `AssignWriteEnv` and branch conditions.

4. **`ClosedEnv`, `IdSubst` (`shiftVars`), and Disjoint-Domain Framing (`EnvState.union`) (Track C — `SubstAndFrame/`)**:
   - **Closed values in `ρ` (`ClosedEnv S.ρ`)**: Every `HLLC.Val` stored in `S.ρ` has no free variables (all synthesized `.lam` bodies apply `.substMany ρ` upon creation). Consequently, `EnvState.applySubst sub` only renames keys (`progVar`, `anonVar`, `symVar`, `backVar`) in `S.ρ` without needing to rename inside closure bodies!
   - **`BorrowChecksHLLC.shiftVars`**: Shifts `FunDecl` variables `x ↦ x + k` and renames free `progVar x ↦ progVar (x + k)` in `e_body` and `K`.
   - **`EnvState.union S_f S_l` (`Frame.lean`)**: Restricts/prioritizes `ρ` domains via `DomWF` (`LeFramable`), ensuring frame-owned variables/symbols/abstractions in `S_f.ρ` remain untouched across callee execution.

5. **Branch-Determinism on `S_r.ρ (symVar σ)` in `IfSymbolic`/`MatchSymbolic` & HLLC Bridge in `CallSymbolic` (Stage 3 — `CallFraming/`)**:
   - `ifSymbolic_preserves` must expose `S'_r.ρ.lookup? (symVar σ) = some (.lit (.bool true))` in the `.true` disjunct and `some (.lit (.bool false))` in the `.false` disjunct (with `substSymEnv` erasing `symVar σ`).
   - `matchSymbolic_preserves` must expose `∃ hv₀, S_r.ρ.lookup? (symVar σ) = some (.inl hv₀)` (updating `ρ` with `symVar σ₀ ↦ hv₀`) in the left disjunct, and symmetrically `some (.inr hv₁)` (`symVar σ₁ ↦ hv₁`) in the right disjunct—guaranteeing `HLLC.StepEval` takes the **exact same** `ite` / `matchSum` branch as concrete `LLBC+`!
   - `callSymbolic_preserves` replaces `BorrowChecks prog fd` with `BorrowChecksHLLC prog prog_hllc fd fd_hllc` (`prog_hllc.findFun? fnName = some fd_hllc`), connecting callee panic to `HLLC.StepEval ... .panic` and callee normal return to `StateRelEnv` + `EvalEquiv` on the caller continuation.

---

## 7. Phased Implementation Roadmap

### Phase 1: HLLC Language, Metatheory & Simplifier (`LeanDev/HLLC/`)
- [x] Define HLLC syntax, substitution, big-step semantics, and computable evaluator ([`Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Syntax.lean), [`Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean)).
- [x] Prove `StepEval.deterministic` and `StepEvalArgs.deterministic` ([`Determinism.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Determinism.lean)).
- [x] Prove unified big-step `type_safety`, `StepEval.mono_fuel`, `stepEval_of_eval`, and `eval_iff_stepEval` ([`Typing.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Typing.lean), [`Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean)).
- [x] Implement verified HLLC simplifier (`simplify`, `simplifyProg`) and prove typing preservation (`simplifyProg_wellTyped`) and semantic preservation (`stepEval_simplify`, `stepEval_simplify_panic`) ([`Simplifier.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Simplifier.lean), [`Simplifier/Typing.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Simplifier/Typing.lean), [`Simplifier/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Simplifier/Semantics.lean)).
- [x] Add monotone program weakening `StepEval.prog_weaken` and corollary `StepEval.prog_weaken_empty` to [`Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean).

### Phase 2: Syntactic `*HLLC` Judgments, Typing, Translator & Old-Checker Removal (`LeanDev/LLBCSharp/HLLC/`, `LeanDev/Examples/`)
- [x] Implement `ToAbsHLLC` and `MergeAbsHLLC` closure synthesis and `StateRelHLLC` continuation transformation as `: Prop` relations with output indices ([`HLLC/Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean)).
- [x] Implement `ReorgHLLCM`, `SymEvalStmtHLLC`, and `BorrowChecksHLLC` ([`HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean)).
- [x] Prove full end-to-end HLLC typing preservation (`progWellTyped_of_borrowChecksHLLC`, `progWellTyped_of_translateProg?`) in [`TypingHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/TypingHLLC.lean).
- [x] Migrate [`Adequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean), [`Examples/Utils/Adequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/Adequacy.lean), and all **29** examples in `LeanDev/Examples/*.lean` exclusively to `BorrowChecksHLLC` / `BorrowChecksSimplifiedHLLC`.
- [x] Delete obsolete old borrow-checker (`checkBorrowChecks` and old `SymEvalStmt` / `StateRel` / `Reorg` checker proofs) from `LeanDev/Examples/Utils/`.

### Phase 3: Bundled `EnvState`, `EnvState.WF` (`ValCoherent`), & Stage 0–1 Cutover
- [x] Define `EnvState`, `EvalVal`, `EvalValWithPrev`, `EvalHoleOrVal`, `EvalPureHLLC`, `ClosureEquiv`, `HLLCValEquiv`, `HLLCResultEquiv`, `EvalEquiv`, `StateRelEnv` (with live-scoped `envEquiv`), `ReorgEnv` (with `hlook_ρ` on `expandPair`), and `StepEvalStmtEnv` ([`HLLC/Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean), [`HLLC/Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean), [`HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean)).
- [x] Complete Stage 1a: `UniqueLoanShr`, `LoanShrClean`, and `ValCoherent` preservation in `EnvState.WF` across `StateRelEnv`, `ReorgEnv`, and `StepEvalStmtEnv`.
- [x] Execute Stage 0 Cutover: replace duplicated `LLBCSharp/Basic/{Refinement,Semantics,Simulation}.lean` and `LLBCSharp/StateWF/*` with `HLLC/Basic/*` + `HLLC/StateWF/*`, and delete `Join/Collapse.lean`.
- [x] Complete Stage 1b: lift `Reborrow/*` (`PostRel`, `LoanInsideStep`, `SBInsideStep`, `Sync`) to `StateRelEnv`.

### Phase 4: Parallel Stage 2 & Stage 3 Proof Migration (`Reorg/`, `LLBCPlus/`, `SubstAndFrame/`, `Translation/`, `CallFraming/`)
- [ ] **Stage 2 Track A (`Reorg/`)**: Lift `Reorg/{Base,Pullback}` and the 6 parallel reorg rules (`ActivateReserved`, `EndShrResBorrow`, `EndSharedLoan`, `EndMutBorrow`, `EndAbstraction/*`, `ExpandPair/*`) to `ReorgEnv.preserves_rel`.
  - [x] `Reorg/Base.lean`: 0 sorries (4,638 lines verified).
  - [x] `Reorg/Pullback.lean`: 0 sorries (4,628 lines verified).
  - [x] `Reorg/EndShrResBorrow.lean`: 0 sorries (2,206 lines verified).
  - [x] `Reorg/ActivateReserved.lean`: 0 sorries (3,126 lines verified).
  - [x] `Reorg/EndSharedLoan.lean`: 0 sorries (4,176 lines verified).
  - [x] `Reorg/EndMutBorrow.lean`: 0 sorries (7,792 lines verified).
  - [x] `Reorg/ExpandPair/Helpers.lean`: 0 sorries (1,091 lines verified).
  - [x] `Reorg/ExpandPair/Reborrow.lean`: 0 sorries (2,183 lines verified).
  - [x] `Reorg/ExpandPair/Preservation.lean`: 0 sorries (1,245 lines verified).
  - [ ] `Reorg/EndAbstraction/*`:
    - [x] `Reorg/EndAbstraction/StripLoans.lean`: 0 sorries (3,955 lines verified).
    - [ ] `Reorg/EndAbstraction/Reborrow.lean` (in progress — Subagent C).
    - [ ] `Reorg/EndAbstraction/StripAbs.lean`.
    - [ ] `Reorg/EndAbstraction/Preservation.lean`.
- [ ] **Stage 2 Track B (`LLBCPlus/`)**: Lift `EvalOpEnv`, `EvalRvalEnv`, `CopyValEnv`, `MatchBranch`, and `AssignWriteEnv` preservation to `ValStateRelEnv` / `StateRelEnv`.
  - [x] `LLBCPlus/RenameAnon.lean`: 0 sorries.
  - [x] `LLBCPlus/MatchBranch.lean`: 0 sorries.
  - [x] `LLBCPlus/SharedBorrow/FreshLoan.lean`: 0 sorries.
  - [ ] Track B1 modules (`ReservedBorrow`, `ResolveAndAssign`, `MutBorrow`, `SharedBorrow/Reborrow`, `Copy`) (in progress — Subagent F).
  - [ ] `LLBCPlus/Preservation.lean` (`StepEvalStmtEnv.preserves_rel_of_reorg`) (in progress — Subagent B).
- [x] **Stage 2 Track C (`SubstAndFrame/`)**: Proved `ClosedEnv` + `IdSubst` (`shiftVars` / `applySubst`), `SubstPreservation` (`substSymEnv`), `Union`, `ExtBorrowInv`, and `Frame` (`EnvState.union`) (4,620 lines verified).
- [x] **Stage 2 Track D (`Translation/` + Layer A Pure HLLC Bridges)**: Ported concrete `.llbc` equivalence in `Translation/` to `StepEvalStmtEnv .llbc`, and proved `EnvState.SemWF` + Layer A bridges (`StateRelHLLC.eval_hllc`, `ReorgHLLCM.eval_hllc`, `envEquiv` continuation equivalence, `BridgeReorg.lean`).
- [ ] **Stage 3 (`CallFraming/` — 3-Way Parallel)**: Prove branch-deterministic `IfSymbolic.lean`, `MatchSymbolic.lean`, and `BorrowChecksHLLC`-backed `Projections.lean` + `CallSymbolic.lean`.

### Phase 5: Stage 4 Top-Level Simulation, Adequacy & End-to-End Litmus Verification
- [ ] Prove `forward_simulation_llbcSharp_to_hllc` in `ForwardSimulation.lean`.
- [ ] Prove direct `progAdequateHLLC_of_borrowChecksHLLC`, `llbc_not_panic_of_hllc_eval_val`, `pl_not_panic_of_hllc_eval_val`, and `end_to_end_hllc_to_pl_safety` (for both raw and simplified `prog_hllc` via `stepEval_simplify_panic`) in [`Adequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean).
- [ ] Verify end-to-end panic-freedom theorems on simplified `prog_hllc` across [`Choose.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Choose.lean) and `LeanDev/Examples/`.
- [ ] Verify full `lake build` with standard Lean axioms only (no `sorryAx`).
