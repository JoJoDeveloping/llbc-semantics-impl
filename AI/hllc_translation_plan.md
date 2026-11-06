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
     `EnvState`, `StateRelEnv`, `ReorgEnv`, and `StepEvalStmtEnv` are **intermediate proof instruments**, not part of the trusted semantics. On concrete states, `StepEvalStmtEnv` projects/lifts two-ways to base `LLBCSharp.StepEvalStmt` (`EquivHLLC.lean`) $\to$ concrete `LLBC` $\to$ `PL` (`Adequacy.lean`), while target execution is pure `HLLC.StepEval` (`LeanDev/HLLC/Semantics.lean`). Only `BorrowChecksHLLC` (`*HLLC`) defines the verified compiler pass itself, and all value/closure evaluation helpers in both layers should be expressed as fuel-free inductive `: Prop` relations (`TranslateValHLLC`, `EvalVal`, `EvalClosureExpr`) rather than ad-hoc fuel-bounded functions.

   - **Single-Transition Bridge Lemmas Decouple Syntax Reduction from Commutation**:
     Bridge lemmas (`StateRelHLLC.eval_hllc`, `ReorgHLLCM.eval_hllc`, etc.) connect `*HLLC` and `*Env` one atomic step at a time: evaluating a synthesized wrapper `(k_l.substMany Σ₁.ρ)` in `HLLC.StepEval` steps to `(k_r.substMany Σ₂.ρ)` where `Σ₁ ↦ Σ₂` in `StateRelEnv` or `ReorgEnv`. Multi-step commutation then happens purely on `EnvState` without touching `HLLC.Expr` syntax.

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
     - When `ReorgEnv.endAbstraction` ends $A$, [`applyReleaseAbsValsEnv`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean#L964-L980) evaluates the closed closure at `ρ.lookup? (backVar A.absId)` on `.lit .unit` using the pure fuel-bounded evaluator [`evalClosureExpr`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L901-L949), unpacks the returned tuple `(v₁, ..., v_p)`, erases `backVar A.absId`, and binds each `(symVar σ_i, anonVar u_i)` to `v_i`.

4. **HLLC-Aware `StateRel` (`ToAbs` and `MergeAbs`)**:
   - Backward closures are synthesized compositionally by `StateRel`:
     - `initSymWrapHLLC` initializes each function-entry region abstraction to the identity closure $\lambda z \Rightarrow z$.
     - `ToAbsHLLC` / `ToAbsEnv` creates base closures ($\lambda \_ \Rightarrow e_u$ for loan-free borrows, $\lambda z \Rightarrow z$ for simple reborrows, and general structural reconstruction via `reconstructBorrowedVal` for partial/composite borrows).
     - `MergeAbsHLLC` / `MergeAbsEnv` composes closures via loan-ID tables (`synthesizeMergeAbsCont` / `applyMergeAbsHLLC`), uniformly handling disjoint parallel composition (`union`), sequential loan-borrow cancellation (`mutCancel`, plugging $A_1$'s canceled `.borrowMut ℓ` output into $A_0$'s `.loanMut ℓ` input), and shared cancellation (`sharedCancel`).
   - This single `StateRelHLLC` continuation transformer handles **branch joins (`SymEvalStmtHLLC.join`)**, **loop invariants (`SymEvalStmtHLLC.loopFixpoint`)**, and **function returns (`BorrowChecksHLLC`)** uniformly.

5. **Totalized Translation Helpers & Separation of Equivalence vs. Soundness**:
   - Partial lookup and evaluation helpers (`holeToExprStateHLLC`, `holeOrValToExprHLLC`, `holeUpdateExprHLLC`, `translateValHLLC`, `lookupLoanExpr`, `evalClosureExpr`) are totalized with benign typed/unit fallbacks (`defaultHLLCVal τ`, `defaultValOfHLLCTy τ`, `.getD (.val (.lit .unit))`) when invoked in judgment rules.
   - **Why fallbacks never weaken soundness**: Totalization cleanly decouples two orthogonal proof obligations:
     1. **Unconditional Lifting & Equivalence ([`EquivHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/EquivHLLC.lean))**: Every valid base `LLBC#` derivation (`StateRel`, `Reorg`, `StepEvalStmt`, `ToAbs`, `MergeAbs`) lifts unconditionally to `*Env` (and typed `*HLLC`) without threading deep state well-formedness invariants into existence proofs.
     2. **Typing & Simulation Soundness ([`TypingHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/TypingHLLC.lean) & Simulation)**: On reachable well-formed/well-typed states, typing preservation and the `StepEval` bridge/simulation theorems must prove that the real `some ...` branch is taken and every closure evaluates cleanly — any reachable fallback would immediately block typing or `StepEval` simulation.

---

## 1. The HLLC Language (`LeanDev/HLLC/`) — Completed & Verified

The foundational definitions and core metatheory for HLLC are authored in `LeanDev/HLLC/`:
- [`Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Syntax.lean): Types `Ty`, Iris-style mutually inductive `Expr` and `Val`, substitution `Expr.subst` and `Expr.substMany`, function declarations `FunDecl`, and programs `Prog`.
- [`Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean): Primitive unary/binary operations, mutually inductive fuel-indexed big-step relations `StepEval` and `StepEvalArgs` (where `appVal`, `callVal`, and `loopContinue` decrement fuel $n + 1 \to n$), computable fuel-indexed evaluator `eval`, and termination query `eval?`.
- [`Typing.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Typing.lean):
  - Typing contexts `TyEnv`, expression typing `HasType`, value typing `ValHasType`, argument typing `ArgsHaveType`, function well-typedness `FunWellTyped`, program well-typedness `ProgWellTyped`, and LLBC type erasure `eraseTy : LLBC.Ty → HLLC.Ty` (with `eraseTySharp : LLBCSharp.Ty → HLLC.Ty` in [`HLLC/Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L835-L842)).
  - Unified big-step type safety theorem (`type_safety`, `args_type_safety`) proved by well-founded lexicographic induction on $(n, e.\text{numNodes})$.
- [`Determinism.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Determinism.lean): Determinism theorems (`StepEval.deterministic` and `StepEvalArgs.deterministic`).

All theorems in `LeanDev/HLLC/` (`StepEval.deterministic`, `type_safety`, `StepEval.mono_fuel`, `stepEval_of_eval`, `eval_iff_stepEval`) are proved without `sorry`.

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
- **Value Translation (`translateValHLLC : State → Val → HLLC.Expr`)** (defined via fuel-bounded `translateValAuxHLLC (Ω.maxLoan + 2) Ω v`):
  - `.lit l` $\mapsto$ `.val (.lit (evalLit l))`
  - `.pair v₀ v₁` $\mapsto$ `.pair (translateValHLLC Ω v₀) (translateValHLLC Ω v₁)`
  - `.left v _` / `.right v _` $\mapsto$ `.inl (translateValHLLC Ω v)` / `.inr (translateValHLLC Ω v)`
  - `.sym σ _` $\mapsto$ `.var (symVar σ)`
  - `.borrowMut ℓ v` / `.loanShr ℓ v`: value-transparent; recurse on `v`.
  - `.borrowShr ℓ` / `.borrowRes ℓ`: chased through $\Omega$ (across both `Ω.env` and `Ω.abs`) via [`Ω.findSharedLoanVal?`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L829-L830) `ℓ` to the unique `.loanShr ℓ w` in $\Omega$ and translated recursively (decrementing fuel; fallback `.val (.lit .unit)`).
  - `.bot τ` / `.loanMut _ τ` / `.ignored τ` $\mapsto$ `.val (defaultHLLCVal τ)` (a closed default value of type `eraseTySharp τ`, ensuring type preservation even on partially moved or borrowed composite values).
- **Hole Reading & Updating**:
  - [`holeToExprHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L73-L83) `: Hole → Option HLLC.Expr` projects paths rooted at `.id (.var x)` (`progVar x`) or `.id (.unnamed u)` (`anonVar u`), treating `.borrowMut`/`.loanShr` transparently, `.fst`/`.snd` via pair projections, and `.left`/`.right` via `matchSum` (returning `none` if `.abs _ _`).
  - [`holeToExprStateHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L87-L92) `Ω h`: inspects `(Ω.lookup h).map Val.stripLoans`; if `.sym σ _` or `.borrowMut _ (.sym σ _)`, returns `some (.var (symVar σ))`; if `.bot _`, `.loanMut _ _`, or `none`, returns `none`; otherwise delegates to `holeToExprHLLC h`.
  - [`holeOrValToExprHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L132-L133) `Ω h v`: `(holeToExprStateHLLC Ω h).getD (translateValHLLC Ω v)`, seamlessly handling holes inside region abstractions by falling back to `translateValHLLC Ω v`.
  - [`holeUpdateExprHLLC`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L95-L109) `: Hole → HLLC.Expr → Option (Var × HLLC.Expr)`: functionally rebuilds pairs/sums along `.fst`/`.snd`/`.left`/`.right` up to root `identToHLLC x`.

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
- **`plain` / `sharedBorrow` / `sharedLoan`**: $0$ mutable loans, $0$ mutable borrows $\implies$ `let backVar absId = (λ _tmp_{idx} => ()) in k_r`.
- **`mutLoan absId regions ℓ τ`**: $1$ mutable loan, $0$ mutable borrows $\implies$ `let backVar absId = (λ _tmp_{idx} => ()) in k_r`.
- **`mutBorrow absId regions hnoBorBot hinner ...`** ($\text{borrow}^m \; \ell \; v \mapsto [A]$, where inner `hinner : ToAbs v As` decomposes $v$):
  Synthesized uniformly by [`synthesizeToAbsMutBorrow`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L196-L205) `e_u v As absId k_r idx` via `reconstructBorrowedVal`:
  - Extracts all active `.loanMut`s `(ℓ_i, τ_i)` in `As`, unpacks the lambda parameter `_tmp_{idx}` into local variables `loanVars`, and reconstructs $v$ by plugging each `loanVar` into its `.loanMut ℓ_i` position while reading $e_u$ at loan-free subtrees:
    - **Special case ($0$ active `.loanMut`s in $v$)**: reduces to `let backVar absId = (λ _ => e_u) in k_r`.
    - **Special case ($v = \text{loan}^m \; \ell_1 \; \tau$)**: reduces to `let backVar absId = (λ z => z) in k_r`.
- **`pair hl hr hdisj`**: binds `_tmp_{idx} = fst e_u` and `_tmp_{idx+1} = snd e_u`, composing `hl` and `hr` with `idx + 2`.
- **`sumLeft` / `sumRight`**: unwraps $e_u$ via `matchSum` into `_tmp_{idx}` (panicking on the unreachable variant) and recurses with `idx + 2`.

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
  `let symVar σ = holeOrValToExprHLLC Ω_l h v in k_r`.
- **`moveValue` / `freshMutLoan` / `reborrowMutBorrow` / `freshSharedBorrow`**:
  Each allocates a fresh `.unnamed u` holding the moved/borrowed/reborrowed value from $h$ (with inner value $v$) and emits:
  `let anonVar u = holeOrValToExprHLLC Ω_l h v in k_r`.
- **`anonValue`** (inserting clearable value $v$ at fresh `.unnamed u`):
  `let anonVar u = translateValHLLC Ω_l v in k_r`.
- **`reborrowSharedLoan` / `reborrowSharedBorrow`** (splitting `.loanShr ℓ₀ v` via `SharedReborrowVal Ω_l v v_keep v_fresh splits` and pushing shared region abstraction `absId`):
  1. Binds any fresh `.sym σ _` inside `v_fresh` via `bindValSyms v_fresh (holeOrValToExprHLLC Ω_l h_loan v) ...`, and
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
  3. `let anonVar u_j = translateValHLLC (Ω.removeAbs A.absId) (.borrowShr ℓ_j)` for each `(u_j, ℓ_j) ∈ shrPairs`.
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
  - For invariant state $\Omega_{\text{inv}}$, `Ω_inv.loopAccVars` collects all non-`⊥` environment variables (`progVar` / `anonVar`), all `symVar σ` in `Ω_inv.allSyms`, and all `backVar A.absId` for $A \in \Omega_{\text{inv}}.\text{abs}$.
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

### 4.1 `EnvState`, `evalVal`, `evalClosureExpr`, and Well-Formedness (`EnvState.WF` & Semantic Sync)

```lean
abbrev HLLCEnv := Iris.Std.FiniteMap Var HLLC.Val -- (AssocList-backed finite map)

structure EnvState where
  Ω : State
  ρ : HLLCEnv
```

- **Value Valuation (`evalVal Ω ρ v : Option HLLC.Val`)** ([`HLLC/Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L878-L892)):
  Evaluates any loan-free, non-bottom `LLBC#` value $v$ under $(\Omega, \rho)$ (using fuel `Ω.maxLoan + 2` for shared-loan chasing):
  - `.lit l` $\mapsto$ `some (.lit (evalLit l))`
  - `.pair v₀ v₁` $\mapsto$ pair of recursive `evalVal`s; `.left` / `.right` $\mapsto$ `.inl` / `.inr`
  - `.sym σ _` $\mapsto$ `ρ.lookup? (symVar σ)`
  - `.borrowMut _ v` / `.loanShr _ v` $\mapsto$ `evalVal Ω ρ v`
  - `.borrowShr ℓ` / `.borrowRes ℓ` $\mapsto$ `Ω.findSharedLoanVal? ℓ >>= evalValAux n Ω ρ`
  - `.bot _` / `.loanMut _ _` / `.ignored _` $\mapsto$ `none`
- **Pure Backward Closure Evaluation (`evalClosureExpr e : Option HLLC.Val`)** ([`HLLC/Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean#L901-L949)):
  Evaluates closed backward closure applications (built from `letIn`, `lam`, `app`, tuples, `matchSum`, and values) without needing an external `HLLC.Prog` parameter, enabling `ReorgEnv.endAbstraction` to evaluate `backVar A.absId ()` directly on `(Ω, ρ)`.

#### Single-State Well-Formedness Invariants on `Σ : EnvState`
Single-state invariants on `EnvState` split into two layers:
1. **Structural `Σ.WF` (`EnvState.WF Σ` in [`HLLC/StateWF/Basic.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/StateWF/Basic.lean))** — *already implemented and proved preserved across all `*Env` relations*:
   - `Σ.Ω.WF`: operational borrow/loan well-formedness of `Σ.Ω`.
   - `Σ.RhoWF` (maintained automatically by `EnvState.stepTo` / `HLLCEnv.syncToState`):
     - `sym_bound`: every `.sym σ _` occurring in `Σ.Ω` is bound in `Σ.ρ` (`¬ Σ.Ω.FreshSym σ → (Σ.ρ.lookup? (symVar σ)).isSome`).
     - `abs_bound`: every $A \in \Sigma.\Omega.\text{abs}$ has `backVar A.absId` bound in `Σ.ρ`.
     - `no_tmp`: `Σ.ρ.NoTmpVars` (`Σ.ρ` never binds `tmpVar idx`).
2. **Semantic Value & Closure Sync (`EnvState.SemWF prog_hllc Σ`)** — *used by the bridge and simulation theorems*:
   - **Program & Anonymous Variable Sync**: For every `.var x` or `.unnamed u` in `Σ.Ω.env` with value $v$ such that `evalVal Σ.Ω Σ.ρ v = some hv`, `Σ.ρ.lookup? (identToHLLC id) = some hv`.
   - **Symbolic Value Typing**: Every `.sym σ τ` occurring in `Σ.Ω` has `Σ.ρ.lookup? (symVar σ) = some v_σ` with `ValHasType prog_hllc v_σ (eraseTySharp τ)`.
   - **Region Abstraction Closure Typing & Total Evaluation**: Every $A \in \Sigma.\Omega.\text{abs}$ has `Σ.ρ.lookup? (backVar A.absId) = some (.lam x body)` closed and well-typed at `A.backFnTy`, totally evaluating on any well-typed input tuple of $A.\text{numLoansMut}$ values to a well-typed output tuple of $A.\text{numBorrowsMut}$ values.

> **Concrete State Specialization**:
> When `Σ.Ω.isConcrete` (no `.sym` and `Σ.Ω.abs = []`), `evalVal Σ.Ω Σ.ρ v` is independent of `Σ.ρ`. Initializing `Σ.ρ` from `Σ.Ω` immediately satisfies both `Σ.WF` and `Σ.SemWF prog_hllc`.

---

### 4.2 Binary Relations on `EnvState`: `StateRelEnv`, `ReorgEnv`, and `StepEvalStmtEnv`

None of `StateRelEnv`, `ReorgEnv`, or `StepEvalStmtEnv` take `prog_hllc` as an argument; their environment updates are deterministic functions of the pre-state `(Ω, ρ)` and rule parameters (wrapped in `S.stepTo Ω' ρ'` to enforce `RhoWF` synchronization):

- **`StateRelEnv S_l S_r`** (and merge-counting `StateRelMEnv m S_l S_r` in [`HLLC/Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L738-L1275)):
  - `refl` / `trans`: reflexive and transitive on `EnvState`.
  - `toSymbolic`: binds `symVar σ` to `evalVal S_l.Ω S_l.ρ v`.
  - `moveValue` / `freshMutLoan` / `reborrowMutBorrow` / `freshSharedBorrow` / `anonValue`: binds `anonVar u` to `evalVal S_l.Ω S_l.ρ v`.
  - `reborrowSharedLoan` / `reborrowSharedBorrow`: binds fresh `.sym`s in `v_fresh` via `bindValSymsOptEnv` and sets `backVar absId` to `.lam (tmpVar 0) (.val (.lit .unit))`.
  - `toAbs`: erases `anonVar u` and applies [`ToAbsEnv`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L276-L318) (which substitutes `ρ` into synthesized closure bodies via `applyToAbsMutBorrowEnv` so every `backVar A.absId` is bound to a closed `.lam`).
  - `mergeAbs`: applies [`MergeAbsEnv`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean#L422-L425) / `applyMergeAbsHLLC` — **substituting `S_l.ρ` into the composed closure body before erasing `backVar A₀.absId` and `backVar A₁.absId`**, then binding `backVar A.absId` to the closed composed `.lam`.
  - `clearAbs`: erases `backVar A.absId` from `S_l.ρ`.
  - `absPerm`: updates `backVar A.absId` via `applyAbsPermHLLC` (substituting `S_l.ρ` into the permutation adapter body so the updated closure remains closed).
  - All other constructors preserve `S_l.ρ` (up to `stepTo`).

- **`ReorgEnv m S S'`** (and `ReorgStarEnv` in [`HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean#L990-L1080)):
  - `expandPair`: unpacks `S.ρ.lookup? (symVar σ) = some (.pair v₀ v₁)` into `symVar σ₀ ↦ v₀` and `symVar σ₁ ↦ v₁`.
  - `endMutBorrow` (`applyReorgEndMutEnv`):
    - If `h_loan` is in `S.Ω.env`, updates `identToHLLC root` in `ρ` with `evalVal Ω' ρ w` of the updated root value.
    - If `h_loan` is inside $A \in S.\Omega.\text{abs}$ at active `.loanMut` index $i$, partially applies `backVar A.absId` at index $i$ to `evalVal S.Ω S.ρ v` and **substitutes `S.ρ`** into the wrapper closure body before rebinding `backVar A.absId`.
  - `endAbstraction` (`applyReleaseAbsValsEnv`): evaluates the closed $0$-argument closure `S.ρ.lookup? (backVar A.absId)` on `.lit .unit` via `evalClosureExpr`, unpacks the returned $p$-tuple `(v₁, ..., v_p)`, erases `backVar A.absId`, and binds `symVar σ_k ↦ v_k`, `anonVar u_k ↦ v_k` (plus `anonVar u_shr` for released shared borrows).
  - `seq` / `none` / shared & reserved reorganization steps: compose or preserve `S.ρ`.

- **`StepEvalStmtEnv m prog n S s res`** ([`HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean#L1401-L1510)):
  Operational fuel-indexed big-step evaluation lifted to `EnvState` (using `CopyValEnv`, `EvalOpEnv`, `EvalRvalEnv`, `EvalArgsEnv`, `PassArgsEnv`, `InitVarsEnv`, `DropVarsEnv`, `PopReturnEnv`, `bindOpSymsEnv`, `bindRvalSymsEnv`, and `applyAssignWriteEnv`), proved two-way equivalent to base `StepEvalStmt` in [`EquivHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/EquivHLLC.lean#L913-L959).

---

### 4.3 Orthogonal Proof Architecture: Bridge Lemmas vs. Commutation Lemmas

Splitting `*HLLC` and `*Env` factors the soundness proof into two orthogonal layers:

#### Layer A: Single-Transition Bridge Lemmas (`*HLLC` Syntax $\to$ `*Env` + `HLLC.StepEval`)
Each bridge lemma involves only a **single** symbolic transition ($\Omega_1 \mapsto \Omega_2$) and shows that evaluating the `letIn` / closure wrappers synthesized by `*HLLC` under `Σ₁.ρ` steps in `HLLC.StepEval` to the deterministic environment `Σ₂.ρ` produced by `*Env`:

```lean
/-- Horizontal Bridge: Evaluating StateRelHLLC let-bindings steps Σ₁ to Σ₂ with StateRelEnv Σ₁ Σ₂. -/
theorem StateRelHLLC.eval_hllc
    {prog_hllc : HLLC.Prog} {Σ₁ : EnvState} {Ω₂ : State} {k₂ k₁ : HLLC.Expr}
    (hΣ₁ : Σ₁.SemWF prog_hllc)
    (hrel : StateRelHLLC Σ₁.Ω Ω₂ k₂ k₁) :
    ∃ Σ₂, Σ₂.Ω = Ω₂ ∧ Σ₂.SemWF prog_hllc ∧ StateRelEnv Σ₁ Σ₂ ∧
      ∀ n v, HLLC.StepEval prog_hllc n (k₂.substMany Σ₂.ρ) (.val v) →
        ∃ m, HLLC.StepEval prog_hllc m (k₁.substMany Σ₁.ρ) (.val v)

/-- Vertical Bridge: Evaluating ReorgHLLCM let-bindings steps Σ to Σ' with ReorgEnv Σ Σ'. -/
theorem ReorgHLLCM.eval_hllc
    {prog_hllc : HLLC.Prog} {Σ : EnvState} {Ω' : State} {k' k : HLLC.Expr}
    (hΣ : Σ.SemWF prog_hllc)
    (hreorg : ReorgHLLCM .llbcSharp Σ.Ω Ω' k' k) :
    ∃ Σ', Σ'.Ω = Ω' ∧ Σ'.SemWF prog_hllc ∧ ReorgEnv .llbcSharp Σ Σ' ∧
      ∀ n v, HLLC.StepEval prog_hllc n (k'.substMany Σ'.ρ) (.val v) →
        ∃ m, HLLC.StepEval prog_hllc m (k.substMany Σ.ρ) (.val v)
```

#### Layer B: Two-State Commutation Lemmas on `EnvState`
The commutation theorems over `Reorg/`, `LLBCPlus/`, and `CallFraming/` have the **exact same 2-state structure** as the existing `LLBC#` proof, with `EnvState` in place of `State`:

```lean
theorem ReorgEnv.preserves_rel
    {prog_hllc : HLLC.Prog} {Σ_l Σ_r Σ'_r : EnvState}
    (hΣ_l : Σ_l.SemWF prog_hllc)
    (hrel : StateRelEnv Σ_l Σ_r)
    (hreorg : ReorgEnv .llbcPlus Σ_r Σ'_r) :
    ∃ Σ'_l, ReorgEnv .llbcPlus Σ_l Σ'_l ∧ StateRelEnv Σ'_l Σ'_r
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
1. IH on `h₂` and `Σ₂ ↪ Σ'₂` yields `Σ'₁` with `Σ₁ ↪ Σ'₁` and `h'₂ : Σ'₁ ≤ Σ'₂`.
2. IH on `h₁` and `Σ₁ ↪ Σ'₁` yields `Σ'₀` with `Σ₀ ↪ Σ'₀` and `h'₁ : Σ'₀ ≤ Σ'₁`.
3. `StateRelEnv.trans h'₁ h'₂` yields `Σ'₀ ≤ Σ'₂`.

**Why the Base Commutation Squares Hold (Enabled by Real Closed Closures in `ρ`)**:
- **`endMutBorrow` into $A$ across `toAbs` ([`ToAbs.update_loanMut`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Reorg/EndMutBorrow.lean#L3114-L3220))**:
  On $\Sigma_r$, partially applying `backVar A.absId = (λ z => z)` to $v_r$ produces a closed $0$-argument closure returning $v_r$. On $\Sigma_l$, `endMutBorrow` updates `.unnamed u` from `.borrowMut ℓ_mb (.loanMut ℓ τ)` to `.borrowMut ℓ_mb v_r`, and `ToAbsEnv` produces a closed $0$-argument closure returning `evalVal v_r`. Their input/output behavior is extensionally identical.
- **`endAbstraction` across `toAbs` ([`EndAbstraction/StripAbs.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Reorg/EndAbstraction/StripAbs.lean))**:
  On $\Sigma_r$, `ReorgEnv.endAbstraction` evaluates `backVar A.absId ()` via `evalClosureExpr` (yielding `evalVal Σ_l.Ω Σ_l.ρ w`) and binds `symVar σ` to that value. On $\Sigma_l$, `StateRelEnv.toSymbolic` binds `symVar σ` directly to `evalVal Σ_l.Ω Σ_l.ρ w`.
- **`endAbstraction` across `mergeAbs` ([`EndAbstraction/Preservation.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Reorg/EndAbstraction/Preservation.lean#L1553-L1557))**:
  When $A_m$ (merged from $A_0$ and $A_1$) is ended on $\Sigma_r$, `evalClosureExpr` evaluates the closed merged closure `backVar A_m.absId ()`: calling $A_1$'s closed closure on `()` to get its borrow outputs (including canceled $y_\ell$), plugging $y_\ell$ into $A_0$'s closed closure, and returning `(out₀, out₁_rem)`. On $\Sigma_l$, `endAbsWithLoans_comm_mergeAbs_same_ty` executes (1) `endAbstraction A₁`, (2) `endMutBorrow` for each canceled loan $\ell$ (partially applying $A_0$'s closure to $y_\ell$), and (3) `endAbstraction A₀`. By determinism of HLLC evaluation, both paths bind every released `symVar σ_i` and `anonVar u_i` to the exact same `HLLC.Val`!

---

## 5. Top-Level Simulation, Adequacy, and `Choose.lean` Trace

### 5.1 Forward Simulation & End-to-End Adequacy (`SimulationHLLC.lean`, [`Adequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean))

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
      -- 2. Panic in LLBC+ implies non-value evaluation (panic or divergence) in HLLC
      (∃ Σ'_l, StepEvalStmtEnv .llbcPlus prog n Σ_l s (.done .panic Σ'_l) ∧
        ∀ m v, ¬ HLLC.StepEval prog_hllc m (e.substMany Σ_r.ρ) (.val v)) ∨
      -- 3. Non-panic termination in LLBC+ matches a symbolic branch continuation in HLLC
      (∃ r Σ'_l Σ'_r (i : Nat) (hi : i < S.length),
        r ≠ .panic ∧
        StepEvalStmtEnv .llbcPlus prog n Σ_l s (.done r Σ'_l) ∧
        S[i]'hi = (r, Σ'_r.Ω) ∧
        Σ'_l.isConcrete ∧ Σ'_l.SemWF prog_hllc ∧ Σ'_r.SemWF prog_hllc ∧
        StateRelEnv Σ'_l Σ'_r ∧
        ∀ m_k v, HLLC.StepEval prog_hllc m_k ((K[i]'(by omega)).substMany Σ'_r.ρ) (.val v) →
          ∃ m, HLLC.StepEval prog_hllc m (e.substMany Σ_r.ρ) (.val v))
```

In [`Adequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean#L700-L843), `forward_simulation_llbcSharp_to_hllc` combines with `StepEvalStmtEnv` $\leftrightarrow$ `StepEvalStmt` equivalence (`EquivHLLC.lean`), `LLBC+` $\leftrightarrow$ `LLBC` equivalence on concrete states, and `LLBC` $\leftrightarrow$ `PL` bisimulation to establish:
- `progAdequateHLLC_of_borrowChecksHLLC`: every program passing `BorrowChecksHLLC` satisfies `ProgAdequateHLLC prog prog_hllc`.
- `llbc_not_panic_of_hllc_eval_val` & `pl_not_panic_of_hllc_eval_val`: if `HLLC.eval prog_hllc fuel d (.call fd.name []) = some (.val v)`, then neither `LLBC` nor compiled `PL` execution of `fd` ever panics for any step count $n$.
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

## 6. Phased Implementation Roadmap

### Phase 1: HLLC Language & Metatheory (`LeanDev/HLLC/`)
- [x] Define HLLC syntax, substitution, big-step semantics, and computable evaluator ([`Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Syntax.lean), [`Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean)).
- [x] Prove `StepEval.deterministic` and `StepEvalArgs.deterministic` ([`Determinism.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Determinism.lean)).
- [x] Prove unified big-step `type_safety`, `StepEval.mono_fuel`, `stepEval_of_eval`, and `eval_iff_stepEval` ([`Typing.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Typing.lean), [`Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean)).

### Phase 2: Syntactic `*HLLC` Judgments, Equivalence, Typing & Translator (`LeanDev/LLBCSharp/HLLC/`, `LeanDev/Examples/`)
- [x] Implement `ToAbsHLLC` and `MergeAbsHLLC` closure synthesis and `StateRelHLLC` continuation transformation as `: Prop` relations with output indices ([`HLLC/Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean)).
- [x] Implement `ReorgHLLCM` (`expandPair`, unconditional `endMutBorrow` with partial application on abstraction loans, `endAbstraction` binding `symVar` and `anonVar` via `ReleaseAbsValsHLLC`), `SymEvalStmtHLLC` (including `postReorg`, `ifSymbolic`, `matchSymbolic`, `assign`, `callSymbolic`, `join`, `loopFixpoint`), and `BorrowChecksHLLC` ([`HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean)).
- [x] Prove projection equivalence from `*HLLC` to base `LLBC#` (`stateRel_of_hllc`, `reorg_of_hllcM`, `symEvalStmt_of_hllc`, `borrowChecks_of_borrowChecksHLLC`) and two-way equivalence between base `LLBC#` and `*Env` (`stateRel_iff_stateRelEnv`, `reorg_iff_reorgEnv`, `stepEvalStmt_iff_stepEvalStmtEnv`) ([`EquivHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/EquivHLLC.lean)).
- [x] Prove HLLC typing preservation for `ToAbsHLLC`, `MergeAbsHLLC`, `StateRelHLLC`, and `ReleaseAbsValsHLLC` (`toAbsHLLC_hasType`, `synthesizeMergeAbsCont_hasType`, `stateRelHLLC_hasType`) ([`TypingHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/TypingHLLC.lean)).
- [ ] Complete HLLC typing preservation for `ReorgHLLCM`, `SymEvalStmtHLLC`, and `BorrowChecksHLLC` in [`TypingHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/TypingHLLC.lean) and typed `LLBC#` $\to$ `*HLLC` lifting in [`EquivHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/EquivHLLC.lean).
- [ ] Unstub [`TranslateHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/TranslateHLLC.lean) against the finalized `*HLLC` constructors and regenerate verified HLLC models across `LeanDev/Examples/`.

### Phase 3: Bundled `EnvState`, Structural/Semantic `WF`, & Bridge Lemmas (`LeanDev/LLBCSharp/HLLC/`)
- [x] Define `EnvState`, `evalVal`, `evalClosureExpr` (real closed backward closures in `ρ` with no placeholders), `RhoWF`, `StateRelEnv` / `StateRelMEnv`, `ReorgEnv`, `StepEvalStmtEnv`, and mode/concrete simulation helpers ([`HLLC/Basic/State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/State.lean), [`HLLC/Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean), [`HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean), [`HLLC/Basic/Simulation.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Simulation.lean)).
- [x] Prove structural `EnvState.WF` (`S.RhoWF` + `S.Ω.WF`: `NoTmpVars`, `sym_bound`, `abs_bound`) preservation across `StateRelEnv`, `ReorgEnv`, and `StepEvalStmtEnv` ([`HLLC/StateWF/Basic.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/StateWF/Basic.lean), [`HLLC/StateWF/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/StateWF/Refinement.lean), [`HLLC/StateWF/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/StateWF/Semantics.lean)).
- [ ] Define and prove semantic value/closure sync preservation (`EnvState.SemWF`) and single-transition bridge lemmas (`StateRelHLLC.eval_hllc`, `ReorgHLLCM.eval_hllc`, and statement evaluation bridge lemmas), migrating [`SimulationHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/SimulationHLLC.lean) off legacy `StateHLLCRel`.

### Phase 4: Two-State Commutation & Forward Simulation (`LeanDev/LLBCSharp/`)
- [ ] Lift `Reorg.preserves_rel` (`EndMutBorrow`, `ExpandPair`, `EndAbstraction`) to `ReorgEnv.preserves_rel` on `EnvState`.
- [ ] Lift `LLBCPlus` statement preservation (`CopyValEnv`, `MoveVal`, `EvalOpEnv`, `EvalRvalEnv`, `AssignWriteEnv`) to `EnvState`.
- [ ] Lift `CallSymbolic` (`InstSig` closure instantiation) and `ForwardSimulation` to prove `forward_simulation_llbcSharp_to_hllc`.

### Phase 5: Adequacy & End-to-End Litmus Verification (`LeanDev/Adequacy.lean` & `LeanDev/Examples/`)
- [ ] Prove `FunRefinesHLLC`, `ProgAdequateHLLC`, `llbc_not_panic_of_hllc_eval_val`, `pl_not_panic_of_hllc_eval_val`, and `end_to_end_hllc_to_pl_safety` in [`Adequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean).
- [ ] Uncomment and verify the end-to-end panic-freedom theorems across [`Choose.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Choose.lean) and all example files in `LeanDev/Examples/`.
- [ ] Verify full `lake build` with standard Lean axioms only (no `sorryAx`).
