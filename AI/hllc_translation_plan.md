# HLLC (High-Level Lambda Calculus) Functional Translation & Verification Plan

**Target Codebase**: `lean-dev/LeanDev/` (`HLLC/`, `LLBCSharp/`, `LLBC/`, `Adequacy.lean`, `Examples/`)  
**Foundational Literature**: Aeneas functional translation ([arXiv:2206.07185](https://arxiv.org/abs/2206.07185)) and symbolic execution / borrow checking for `LLBC#` ([arXiv:2404.02680](https://arxiv.org/abs/2404.02680), `rules.pdf`).  
**Status**: Architecture & Implementation Specification (Revamped Unified `EnvState` Design)

---

## Executive Summary & Architectural Overview

The goal of this development is to define a pure functional language **HLLC** (High-Level Lambda Calculus), integrate it directly into the symbolic borrow-checker `LLBC#`, and prove an end-to-end refinement theorem:
$$\text{Well-Typed / Safe } e_{\text{HLLC}} \implies \text{Safe } P_{\text{LLBC}} \implies \text{Safe } P_{\text{PL}}$$
allowing users to verify Rust/LLBC programs by proving properties about their pure functional translations instead of reasoning directly about mutable heaps and borrow graphs.

```mermaid
flowchart TD
    Rust["Rust Source Program"] --> LLBC["LLBC (Operational Call-Stack Semantics)"]
    LLBC --> PL["PL (Low-Level Pointer Language)"]
    LLBC --> LLBCPlus["LLBC+ (Single-Frame Reorganization System)"]
    LLBCPlus --> LLBCSharp["LLBC# (HLLC-Aware Symbolic Execution & Borrow Checking)"]
    LLBCSharp -->|Synthesizes & Refines| HLLC["HLLC (Pure Functional Language)"]
    
    subgraph Verification["Program Verification Flow"]
        HLLC_Thm["Theorems on HLLC Model (e.g. choose, assertions)"]
        HLLC_Thm -->|Adequacy / Refinement Theorem| LLBC_Safe["LLBC No-Panic & Functional Safety"]
        LLBC_Safe -->|PL Bisimulation| PL_Safe["PL Memory Safety & Absence of UB"]
    end
```

### Core Architectural Principles

1. **Substitution Semantics (Iris Style)**:
   - `HLLC.Expr` has an explicit value constructor `Expr.val (v : Val)`.
   - Closed values `Val` contain `.lam x body` without needing closure environments or mutable stores.
   - Closed-value substitution `Expr.subst x v e` (and `Expr.substMany e ρ`) replaces free variable occurrences and is an identity on `.val w`.
2. **Active-Loan Arity of Region Abstractions**:
   - Every region abstraction $A \in \Omega.\text{abs}$ is represented in HLLC by a backward closure variable `back_{A.absId}`.
   - The signature of `back_{A.absId}` at any state $\Omega$ is determined **solely by the active `.loanMut`s and `.borrowMut`s currently in $A.\text{vals}$**:
     - **Inputs**: one argument per active `.loanMut` currently in $A.\text{vals}$.
     - **Outputs**: one output per active `.borrowMut` currently in $A.\text{vals}$.
     - **Plain values in $A.\text{vals}$** (from `ToAbs.plain` or left behind after a `.loanMut` is ended): contribute $0$ inputs and $0$ outputs.
   - When `Reorg.endMutBorrow` ends a borrow into the $i$-th active `.loanMut` of $A$, it **partially applies `back_{A.absId}` at input $i$**, reducing its arity by $1$.
   - When `Reorg.endAbstraction` ends $A$ (which by `ReleaseAbsVals` only occurs when $A$ has $0$ active `.loanMut`s left), `back_{A.absId}` is a $0$-argument thunk $\lambda () \Rightarrow \dots$, and `endAbstraction` binds the released symbolic values `_sym_{σ_i}` to `back_{A.absId} ()`.
3. **HLLC-Aware `StateRel` (`ToAbs` and `MergeAbs`)**:
   - Backward closures are synthesized compositionally by `StateRel`:
     - `InitSym` initializes each function-entry region abstraction to the identity closure $\lambda \vec{z} \Rightarrow \vec{z}$.
     - `ToAbs` creates base closures ($\lambda () \Rightarrow e_u$ for loan-free borrows, $\lambda z \Rightarrow z$ for reborrows).
     - `MergeAbs` composes closures (`union` = parallel product; `mutCancel` = sequential composition plugging $A_1$'s $j$-th borrow output into $A_0$'s $i$-th loan input).
   - This single `StateRel` continuation transformer handles **branch joins (`SymEvalStmt.join`)**, **loop invariants (`SymEvalStmt.loopFixpoint`)**, and **function returns (`BorrowChecks`)**, completely eliminating ad-hoc return-continuation heuristics (`makeFunBodyContinuations`).
4. **Bundled State (`EnvState`) for Modular Transitive Proofs**:
   - Because `StateRel` is transitive (`StateRel.trans`) and does not require its LHS state $\Omega_l$ to be concrete, the semantic proof bundles $(\Omega : \text{State}, \rho : \text{HLLC.Env})$ into a single structure `EnvState`.
   - All connecting invariants between $\Omega$ and $\rho$ live in a modular single-state well-formedness predicate `Σ.WF` (`EnvState.WF`).
   - Semantic refinement (`StateRelEnv Σ_l Σ_r`) and reorganization (`ReorgEnv m Σ Σ'`) remain binary relations on `EnvState`, preserving the exact 2-state commutation structure of the existing 50k-line `LLBC#` proof.

---

## 1. The HLLC Language (`LeanDev/HLLC/`) — Completed & Verified

The foundational definitions and core metatheory for HLLC are authored in `LeanDev/HLLC/`:
- [`Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Syntax.lean): Types `Ty`, Iris-style mutually inductive `Expr` and `Val`, capture-avoiding substitution `Expr.subst`, `Expr.substMany`, function declarations `FunDecl`, and programs `Prog`.
- [`Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean): Primitive unary/binary operations, mutually inductive big-step relations `StepEval` and `StepEvalArgs` (where `appVal`, `callVal`, and `loopContinue` decrement fuel $n + 1 \to n$), computable fuel-indexed evaluator `eval`, and termination query `eval?`.
- [`Typing.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Typing.lean):
  - Typing contexts `TyEnv`, expression typing `HasType`, value typing `ValHasType`, argument typing `ArgsHaveType`, function well-typedness `FunWellTyped`, program well-typedness `ProgWellTyped`, and type erasure `eraseTy : LLBC.Ty → HLLC.Ty`.
  - Unified big-step type safety theorem (`type_safety`, `args_type_safety`) proved by well-founded lexicographic induction on $(n, e.\text{numNodes})$.
- [`Determinism.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Determinism.lean): Determinism theorems (`StepEval.deterministic` and `StepEvalArgs.deterministic`).

All theorems in `LeanDev/HLLC/` (`StepEval.deterministic`, `type_safety`, `StepEval.mono_fuel`, `stepEval_of_eval`, `eval_iff_stepEval`) are fully proved without `sorry`.

---

## 2. The Core Correspondence (`LLBC#` $\leftrightarrow$ `HLLC`)

Every symbolic entity in an `LLBC#` state $\Omega$ maps deterministically to an HLLC variable or expression:

### 2.1 Canonical Variable Naming & Prefix Disambiguation

`HLLC.Var` remains `String` (`abbrev Var := String`), with pairwise-disjoint string prefixes separating each semantic namespace and indexed temporaries preventing nested binder capture:

| `LLBC#` / Compiler Entity | HLLC Variable Name (`String`) | Helper | Introduced / Updated By |
| :--- | :--- | :--- | :--- |
| Program variable `.var x` | `s!"v_{x}"` | `progVar x` | `InitSym`, `assign`, `callSymbolic`, `endMutBorrow` |
| Anonymous variable `.unnamed u` | `s!"_unnamed_{u}"` | `anonVar u` | `assign`, `callSymbolic`, `ReleaseAbsVals`, `StateRel` (`moveValue`, `freshMutLoan`) |
| Symbolic value `.sym σ τ` | `s!"_sym_{σ}"` | `symVar σ` | `InitSym`, `expandInt`/`Bool`/`Pair`, `callSymbolic`, `ReleaseAbsVals`, `StateRel.toSymbolic` |
| Region abstraction $A \in \Omega.\text{abs}$ | `s!"_back_{A.absId}"` | `backVar A.absId` | `InitSym`, `callSymbolic` (`InstSig`), `StateRel` (`toAbs`, `mergeAbs`), `endMutBorrow` (into $A$) |
| Compiler-synthesized local binder | `s!"_tmp_{idx}"` | `tmpVar idx` | `letPair` / `letTuple`, `buildBackBindings`, `ToAbs` / `MergeAbs` lambda params, `loop` accumulator, `matchSum` |

**Key Disjointness & Non-Capture Invariants**:
1. **Cross-Namespace Disjointness**: Because `v_`, `_unnamed_`, `_sym_`, `_back_`, and `_tmp_` have pairwise-distinct two-character prefixes (`"v_"`, `"_u"`, `"_s"`, `"_b"`, `"_t"`), variables from different categories are unconditionally non-equal (`progVar x ≠ symVar σ`, `progVar x ≠ backVar a`, `symVar σ ≠ backVar a`, etc.) for all `x : String`.
2. **Environment-Binder Disjointness**: The semantic environment `ρ : HLLC.Env` in `EnvState` **only** binds `progVar`, `anonVar`, `symVar`, and `backVar` — never `tmpVar`. Consequently, `Expr.substMany _ ρ` pushes cleanly past all synthesized `let`, `lam`, `loop`, and `matchSum` binders (`tmpVar idx`) without capture or shadowing.
3. **Nested Temporary Hygiene**: Allocating local temporaries from a monotonically increasing index `idx : Nat` (`_tmp_0`, `_tmp_1`, ...) within each synthesized construct (`letTuple`, `buildBackBindings`, `ToAbs`/`MergeAbs` closures) reduces non-shadowing to `i ≠ j` (discharged by `omega`).

### 2.2 Value and Hole Translation
- **Value Translation (`translateValHLLC : State → Val → HLLC.Expr`)**:
  - `.lit l` $\mapsto$ `.lit l`
  - `.pair v₀ v₁` $\mapsto$ `.pair (translateValHLLC Ω v₀) (translateValHLLC Ω v₁)`
  - `.left v _` / `.right v _` $\mapsto$ `.inl (translateValHLLC Ω v)` / `.inr (translateValHLLC Ω v)`
  - `.sym σ _` $\mapsto$ `.var (symVar σ)`
  - `.borrowMut ℓ v` / `.loanShr ℓ v`: value-transparent; translate to `translateValHLLC Ω v`.
  - `.borrowShr ℓ`: chased through $\Omega$ via `Ω.findLoanShrVal? ℓ` to the unique `.loanShr ℓ v_shr` in $\Omega$ and translated via `translateValHLLC Ω v_shr` (using fuel-bounded `translateValHLLCFuel` for structural termination).
  - `.loanMut _ _` / `.bot _` / `.ignored _` $\mapsto$ `.unit` (placeholders; never read before being overwritten).
- **Hole Reading & Updating (`holeToExprStateHLLC Ω h`, `holeUpdateExprHLLC Ω h rhs`)**:
  - `.id (.var x)` reads/updates `progVar x`; `.id (.unnamed u)` reads/updates `anonVar u`.
  - `.step h .borrowMut` and `.step h .loanShr` are transparent.
  - `.step h .fst` and `.step h .snd` project/rebuild pairs.
  - Looking up `h` in $\Omega$ strips outer shared loans (`(Ω.lookup h).map Val.stripLoans`): if the stripped value is `.borrowMut _ (.sym σ _)` or `.sym σ _`, `holeToExprStateHLLC Ω h` directly reads `.var (symVar σ)`.

### 2.3 Active-Loan Arity of Region Abstractions
For any region abstraction $A \in \Omega.\text{abs}$:
- Let $A.\text{loansMut} : \text{List Loan}$ be the list of active `.loanMut ℓ τ` in $A.\text{vals}$ (in list order), with count $q = A.\text{numLoansMut}$.
- Let $A.\text{borrowsMut} : \text{List Loan}$ be the list of active `.borrowMut ℓ _` in $A.\text{vals}$ (in list order), with count $p = A.\text{numBorrowsMut}$.
- The closure `back_{A.absId}` in HLLC always has arity:
  $$\text{back}_{A.\text{absId}} : (\tau_{\text{in}, 1} \times \dots \times \tau_{\text{in}, q}) \to (\tau_{\text{out}, 1} \times \dots \times \tau_{\text{out}, p})$$
  (where a $0$-tuple is `.unit`, a $1$-tuple is the single value, and a $k$-tuple for $k \ge 2$ is right-nested pairs).
- Crucially, **plain values in $A.\text{vals}$ contribute $0$ inputs and $0$ outputs**.

---

## 3. Exact Additions to `LLBC#` Definitions (`LeanDev/LLBCSharp/HLLC/Basic/`)

In continuation-passing style, operational/refinement steps move **forward** ($\Omega \mapsto \Omega'$) while HLLC continuations wrap **backward** ($k' \mapsto k$).

> **Design Rule (`Prop` Relations with Output Indices & Zero Duplication)**:
> - Every HLLC-enriched judgment (`ToAbsHLLC`, `ToAbsEnv`, `MergeAbsHLLC`, `MergeAbsEnv`, `ReleaseAbsValsHLLC`, `StateRelHLLC`, `StateRelEnv`, `ReorgHLLCM`, `ReorgEnv`, `SymEvalStmtHLLC`, `StepEvalStmtEnv`) is a `: Prop` inductive relation carrying its synthesized output (`k_out`, `ρ_out`, `pairs`, `e`, `Σ'`) as an explicit index. None are `Type`-valued.
> - Judgments that do not synthesize or transform HLLC continuations or environments (`RewriteBorrowShr*`, `SharedReborrowVal`, `Framable`, `ProjInput*`, `ProjOutput*`, `InitExtern*`, `InstSig`, `InitSym`, `FinalSym`, `CopyVal`, `EvalOp`, `EvalRval`, `EvalArgs`, `MatchBranch`, `readPlace?`, `resolvePlace?`) are reused **directly** from `LeanDev.LLBCSharp.Basic.{Refinement,Semantics}` without any `*HLLC` duplication.

### 3.1 `ToAbsHLLC` and `MergeAbsHLLC` ([`HLLC/Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean))

#### `ToAbsHLLC v As e_u k_in k_out : Prop` Closure Synthesis
Given an expression $e_u$ representing `.unnamed u` in $\Omega_l$ where $\Omega_l(\texttt{.unnamed } u) = \text{some } v$, a derivation `htoAbs : ToAbsHLLC v As e_u k_r k_l` wraps continuation $k_r$ into $k_l$ with `let`-bindings for `back_{A.absId}` ($A \in As$):
- **`empty`**: $k_l = k_r$.
- **`plain absId regions hplain`**: $0$ loans, $0$ borrows $\implies$ `let back_{absId} = λ _ => () in k_r`.
- **`sharedBorrow` / `sharedLoan`**: $0$ mutable loans, $0$ mutable borrows $\implies$ `let back_{absId} = λ _ => () in k_r`.
- **`mutLoan absId regions ℓ τ`**: $1$ mutable loan, $0$ mutable borrows $\implies$ `let back_{absId} = λ z => () in k_r` (and when nested inside `mutBorrow`, exposes input `z`).
- **`mutBorrow absId regions hnoBorBot hinner ...`** ($\text{borrow}^m \; \ell \; v \mapsto [A]$ where $A.\text{vals} = \text{borrow}^m \; \ell \; \_ :: As.\text{flatMap vals}$):
  - **Case 1 ($v$ has $0$ active `.loanMut`s, e.g. `hinner` is `empty` or `plain`)**:
    $A$ has $0$ inputs and $1$ output ($\ell$, whose current value in $\Omega_l$ is $e_u$):
    ```lean
    let back_{absId} = (λ _ => e_u) in k_r
    ```
  - **Case 2 ($v$ has active `.loanMut`s, e.g. $v = \text{loan}^m \; \ell_1 \; \tau$ via `ToAbsHLLC.mutLoan`)**:
    $A$ has $1$ input ($z_{\ell_1}$) and $1$ output ($\ell$):
    ```lean
    let back_{absId} = (λ z => z) in k_r
    ```
    (More generally, if $v$ is a pair/sum containing a mix of plain values in $e_u$ and `.loanMut`s in $As$, `back_{absId}` takes the tuple of `.loanMut` inputs and reconstructs $v$ by plugging those inputs into the `.loanMut` positions of $e_u$.)
- **`pair hl hr hdisj`**:
  Binds `let (u_l, u_r) = e_u` and composes the bindings of `hl` (with `u_l`) and `hr` (with `u_r`).
- **`sumLeft` / `sumRight`**: unwrap `e_u` and recurse on `hinner`.

#### `MergeAbsHLLC A₀ A₁ A k_in k_out : Prop` Closure Composition
Given `hmerge : MergeAbsHLLC A₀ A₁ A k_r k_l`, wraps $k_r$ into $k_l$ with `let back_{A.absId} = ...` synthesized from `back_{A₀.absId}` and `back_{A₁.absId}`:
- **`union A₀ A₁ absId`**:
  Splits the $(q_0 + q_1)$ loan inputs into $(\text{in}_0, \text{in}_1)$, calls both closures, and combines their $(p_0 + p_1)$ borrow outputs:
  ```lean
  let back_{absId} = λ (in₀, in₁) =>
    let out₀ = back_{A₀.absId}(in₀) in
    let out₁ = back_{A₁.absId}(in₁) in
    (out₀, out₁)
  in k_r
  ```
- **`mutCancel`** (cancels `.loanMut ℓ τ` at active loan index $i$ of $A_0$ with `.borrowMut ℓ _` at active borrow index $j$ of $A_1$, on top of `hmerge : MergeAbsHLLC A₀' A₁' A k_r k_mid`):
  Calls `back_{A₁.absId}` on $A_1$'s loan inputs $\text{in}_1$, extracts its $j$-th borrow output $y_\ell$, inserts $y_\ell$ at position $i$ of $A_0$'s remaining loan inputs $\text{in}_{0,\text{rem}}$, calls `back_{A₀.absId}`, and returns the remaining borrow outputs:
  ```lean
  let back_{A.absId} = λ (in₀_rem, in₁) =>
    let (out₁_rem, y_ℓ) = back_{A₁.absId}(in₁) in
    let out₀ = back_{A₀.absId}(insert_at i y_ℓ in₀_rem) in
    (out₀, out₁_rem)
  in k_r
  ```
- **`sharedCancel`**:
  Shared loans/borrows do not affect mutable loan/borrow positions; uses the closure synthesized by the inner `hmerge`.

### 3.2 `StateRelHLLC` Continuation Transformer ([`HLLC/Basic/Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean))
Given `hrel : StateRelHLLC Ω_l Ω_r k_r k_l` and continuation $k_r$ for $\Omega_r$, produces continuation $k_l$ for $\Omega_l$:
- **`refl Ω`**: $k_l = k_r$.
- **`trans h₁ h₂`**: transforms $k_r$ along $h_2$ to $k_{\text{mid}}$, then along $h_1$ to $k_l$.
- **`toSymbolic`** ($\Omega_l[h \mapsto v] \le \Omega_r[h \mapsto \sigma : \tau]$):
  `let _sym_{σ} = holeToExprStateHLLC Ω_l h in k_r`.
- **`moveValue`** ($\Omega_l[h \mapsto v] \le \Omega_1[h \mapsto \bot], \_u \mapsto v$):
  `let _unnamed_{u} = holeToExprStateHLLC Ω_l h in k_r`.
- **`freshMutLoan`** ($\Omega_l[h \mapsto v] \le \Omega_1[h \mapsto \text{loan}^m \; \ell], \_u \mapsto \text{borrow}^m \; \ell \; v$):
  `let _unnamed_{u} = holeToExprStateHLLC Ω_l h in k_r`.
- **`freshSharedBorrow`** ($\Omega_l[h \mapsto \text{loan}^s \; \ell \; w] \le \Omega_1, \_u \mapsto \text{borrow}^s \; \ell$):
  `let _unnamed_{u} = holeToExprStateHLLC Ω_l h in k_r` (matching the chased shared-borrow valuation `evalVal Ω_1 ρ (.borrowShr ℓ) = evalVal Ω_l ρ w`).
- **`reborrowSharedLoan` / `reborrowSharedBorrow`** (replacing `.loanShr ℓ v` or `.borrowShr ℓ` at $h$ by $v'$ via `SharedReborrowVal`):
  `bindValSyms v' (holeToExprHLLC Ω_l h) k_r`, binding any fresh `.sym σ _` introduced by `SharedReborrowVal.sym`.
- **`toAbs`**: applies `ToAbsHLLC` closure synthesis from `.var (anonVar u)` to $k_r$.
- **`mergeAbs`**: applies `MergeAbsHLLC` closure synthesis from `back_{A₀.absId}` and `back_{A₁.absId}` to $k_r$.
- **`absPerm`**: permutes the active `.loanMut` inputs and `.borrowMut` outputs of `back_{A.absId}` according to `hperm`.
- **All other constructors** (`reborrowMutBorrow`, `clearAbs`, `freshSharedLoan`, `absEndSharedLoan`, `absEndDupSharedBorrow`, `absClearValue`, `absDeconstructPair`, `absDeconstructSum`, `anonValue`, `substLoan`):
  $k_l = k_r$.

### 3.3 `ReorgHLLCM` Continuation Transformer ([`HLLC/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean))
Given `hreorg : ReorgHLLCM m Ω Ω' k' k` and post-reorg continuation $k'$, produces pre-reorg continuation $k$:
- **`endMutBorrow`** (ending `.borrowMut ℓ v` at $h_{\text{borrow}}$ into `.loanMut ℓ τ` at $h_{\text{loan}}$):
  Let $e_{\text{bor}} = \text{holeToExprStateHLLC } \Omega \; h_{\text{borrow}}$.
  - **Case 1 ($h_{\text{loan}}$ is in $\Omega.\text{env}$, with root `.var x` or `.unnamed u`)**:
    Unconditionally updates the root variable (no `.unnamed` suppression!):
    ```lean
    let (root, e_upd) = holeUpdateExprHLLC Ω h_loan e_bor
    let root = e_upd in k'
    ```
  - **Case 2 ($h_{\text{loan}}$ is inside abstraction $A \in \Omega.\text{abs}$ at active `.loanMut` index $i$)**:
    Partially applies `back_{A.absId}` at input $i$ to $e_{\text{bor}}$:
    ```lean
    let back_{A.absId} = (λ rest => back_{A.absId}(insert_at i e_bor rest)) in k'
    ```
- **`endAbstraction`** (ending $A \in \Omega.\text{abs}$ via `ReleaseAbsValsHLLC Ω A.vals Ω' pairs`):
  By `ReleaseAbsValsHLLC`, $A$ has $0$ active `.loanMut`s left, and each `.borrowMut ℓ_i _` in $A.\text{vals}$ is released into `.unnamed u_i ↦ .borrowMut ℓ_i (.sym σ_i τ_i)` with `(u_i, σ_i) ∈ pairs`.
  Binds both the released symbolic variables `_sym_{σ_i}` and the anonymous variables `_unnamed_{u_i}` to the output of `back_{A.absId} ()`:
  ```lean
  let (_sym_{σ₁}, ..., _sym_{σ_p}) = back_{A.absId} () in
  let _unnamed_{u₁} = _sym_{σ₁} in ... in k'
  ```
- **`expandPair`** (expanding `.sym σ (τ₀, τ₁)` at $h$ into `(.sym σ₀ τ₀, .sym σ₁ τ₁)`):
  ```lean
  let _sym_{σ₀} = fst (_sym_{σ}) in
  let _sym_{σ₁} = snd (_sym_{σ}) in k'
  ```
- **`endSharedReservedBorrow` / `endSharedLoan` / `activateReserved` / `none`**: $k = k'$.
- **`seq h₁ h₂`**: transforms $k_2 \mapsto k_1 \mapsto k_0$.

### 3.4 `SymEvalStmtHLLC`, `InitSym`, `FinalSym`, and `BorrowChecksHLLC`
- **`assign`** ($p := rv$, saving overwritten value $v_p$ at $p$ into `.unnamed u`):
  1. If $v_p \ne \text{.bot } \_$, emit `let _unnamed_{u} = translatePlace Ω p`.
  2. For `.op`, `.unop`, and `.binop`, wrap with `bindValSyms v (translateRval Ω rv) ...` to bind any fresh symbolic values introduced by `CopyVal.sym` or symbolic `EvalUnop`/`EvalBinop`.
  3. Emit `let p.var = translatePlaceUpdate Ω p e_rv in k`.
- **`callSymbolic`** ($p := f(\vec{op})$, saving overwritten $v_{\text{dest}}$ at $p$ into `.unnamed u_{\text{dest}}$, and instantiating `InstSig` with return value $v_{\text{out}}$ and abstractions $A_{\text{sig}} = [A_1, \dots, A_k]$):
  1. If $v_{\text{dest}} \ne \text{.bot } \_$, emit `let _unnamed_{u_dest} = translatePlace Ω p`.
  2. Emit `let (v_ret_tmp, (back_{A₁.absId}, ..., back_{A_k.absId})) = call f (args.map (translateOperand Ω))`.
  3. Bind any `.sym σ _` inside $v_{\text{out}}$ from `v_ret_tmp`, and emit `let p.var = translatePlaceUpdate Ω p v_ret_tmp in k`.
- **`join`** ($S_0 \leadsto S$ where each branch $(r_i, \Omega_{0, i}) \in S_0$ refines $(r_i, \Omega_j) \in S$ via `hrel_i : StateRelHLLC Ω_{0, i} Ω_j K[j] K₀[i]`):
  Uses `hrel_i` to transform post-join continuation $K[j]$ into pre-join continuation $K_0[i]$.
- **`loopFixpoint`** (entry $\Omega_0 \le \Omega_{\text{inv}}$, body evaluation from $\Omega_{\text{inv}}$ to $S_{\text{body}}$):
  Let $\vec{v}_{\text{inv}}$ be the tuple of live program variables and `back_{A.absId}` closures of $\Omega_{\text{inv}}$.
  - For each `.cont 0` branch $(.cont \; 0, \Omega'_c)$, uses `StateRelHLLC Ω'_c Ω_inv (.inl v_inv) K_body[c]` to transform `.inl v_inv` into the branch continuation $K_{\text{body}}[c]$.
  - For each $j$-th exit branch $(o_j, \Omega'_j)$, passes `.inr (sumInj j m (exit_tuple_j))` (and unpacks the exit tuple in the post-loop `matchExit` continuations $K$).
  - At loop entry $\Omega_0$, uses `StateRelHLLC Ω₀ Ω_inv` to transform `let _exit = loop v_inv v_inv e_body in matchExit _exit K` into the pre-loop expression.
- **`InitSym` & `FinalSym` in `BorrowChecksHLLC`**:
  - **`InitSym`**: Reuses `InitSym` from `Basic/Semantics.lean`. `initSymWrapHLLC` binds each `.sym σ _` in `paramVals[i]` from parameter `x_i`, and for each initial signature abstraction $A_{\text{id}} \in A_{\text{in}}$ binds the identity closure `let back_{id} = (λ z => z)`.
  - **`FinalSym` & `BorrowChecksHLLC`**: Reuses `FinalSym` from `Basic/Semantics.lean`. Target state $\Omega_1$ has return variable `fd.retVar` and output abstractions $A_{\text{sig}} = [A_1, \dots, A_k]$.
    The canonical target continuation `finalContHLLC fd absIds` at $\Omega_1$ is:
    ```lean
    (fd.retVar, (back_{A₁.absId}, ..., back_{A_k.absId}))
    ```
    (or simply `fd.retVar` when $A_{\text{sig}}$ has no mutable borrows/loans).
    Each returning branch $(.ret, \Omega')$ transforms `finalContHLLC fd absIds` via `StateRelHLLC Ω' Ω₁ (finalContHLLC fd absIds) K[i]` to obtain its branch continuation $K[i]$.

---

## 4. Bundled State (`EnvState`), Modular Invariants, and Simulation Proof

Because `StateRel` has `StateRel.trans` and relates arbitrary symbolic `LLBC#` states (not just concrete `LLBC+` states on the left), we bundle $\Omega : \text{State}$ and the HLLC runtime environment $\rho : \text{HLLC.Env}$ into a single structure `EnvState`.

### 4.1 `EnvState` and Single-State Well-Formedness (`EnvState.WF`)

```lean
abbrev HLLC.Env := List (Var × HLLC.Val)

structure EnvState where
  Ω : State
  ρ : HLLC.Env
```

Given $\rho$, any loan-free, non-bottom value $v : \text{Val}$ in $\Omega$ has a deterministic HLLC valuation `evalVal Ω ρ v : Option HLLC.Val`:
- `.lit l` $\mapsto$ `some (.lit l)`
- `.pair v₀ v₁` $\mapsto$ `Option.map2 .pair (evalVal Ω ρ v₀) (evalVal Ω ρ v₁)`
- `.left v _` / `.right v _` $\mapsto$ `Option.map .inl (evalVal Ω ρ v)` / `Option.map .inr (evalVal Ω ρ v)`
- `.sym σ _` $\mapsto$ `ρ.lookup (symVar σ)`
- `.borrowMut _ v` / `.loanShr _ v` $\mapsto$ `evalVal Ω ρ v`
- `.borrowShr ℓ` $\mapsto$ looks up `.loanShr ℓ v_shr` in $\Omega$ and evaluates `evalVal Ω ρ v_shr`

#### Modular Single-State Invariant `Σ.WF` (`EnvState.WF prog_hllc Σ`)
All invariants connecting `Σ.Ω` and `Σ.ρ` are properties of a **single** `Σ : EnvState`:
1. **Operational WF**: `Σ.Ω.WF`.
2. **Program & Anonymous Variable Sync**:
   - For every `.var x` in `Σ.Ω.env` with value $v$ containing no `.loanMut` or `.bot`:
     `Σ.ρ.lookup (progVar x) = evalVal Σ.Ω Σ.ρ v`.
   - For every `.unnamed u` in `Σ.Ω.env` with value $v$ containing no `.loanMut` or `.bot`:
     `Σ.ρ.lookup (anonVar u) = evalVal Σ.Ω Σ.ρ v`.
3. **Symbolic Value Sync**:
   - Every `.sym σ τ` occurring in `Σ.Ω` has `Σ.ρ.lookup (symVar σ) = some v_σ` with `ValHasType prog_hllc v_σ (eraseTy τ)`.
4. **Region Abstraction Closure Sync**:
   - Every $A \in \Sigma.\Omega.\text{abs}$ has `Σ.ρ.lookup (backVar A.absId) = some v_clos`, where $v_{\text{clos}}$ is a closed total closure mapping any tuple of $A.\text{numLoansMut}$ values (of types matching $A$'s active `.loanMut`s) to a tuple of $A.\text{numBorrowsMut}$ values (of types matching $A$'s active `.borrowMut`s).

> **Concrete State Specialization**:
> When `Σ.Ω.isConcrete` (no `.sym` and `Σ.Ω.abs = []`), `evalVal Σ.Ω Σ.ρ v` is independent of `Σ.ρ` and equals `eraseVal Σ.Ω v`. Thus `Σ.WF` on a concrete state directly states that `Σ.ρ` maps every loan-free variable $x$ to `eraseVal Σ.Ω (Σ.Ω (.var x))`.

---

### 4.2 Binary Relations on `EnvState`: `StateRelEnv` and `ReorgEnv`

#### `StateRelEnv prog_hllc Σ_l Σ_r` ($\Sigma_l \le \Sigma_r$)
A transitive binary relation on `EnvState` whose first projection is `StateRel Σ_l.Ω Σ_r.Ω`:
- **`refl Σ`**: `StateRelEnv prog_hllc Σ Σ`.
- **`trans`**: `StateRelEnv prog_hllc Σ₀ Σ₁ → StateRelEnv prog_hllc Σ₁ Σ₂ → StateRelEnv prog_hllc Σ₀ Σ₂`.
- **`toSymbolic`** ($\Sigma_l.\Omega[h \mapsto v] \le \Sigma_r.\Omega[h \mapsto \sigma : \tau]$):
  `Σ_r.ρ = (symVar σ, v_h) :: Σ_l.ρ` where `evalHoleVal Σ_l.Ω Σ_l.ρ h = some v_h`.
- **`moveValue` / `freshMutLoan` / `freshSharedBorrow`** ($h \mapsto v$ into `.unnamed u`):
  `Σ_r.ρ = (anonVar u, v_h) :: Σ_l.ρ` where `evalHoleVal Σ_l.Ω Σ_l.ρ h = some v_h`.
- **`reborrowSharedLoan` / `reborrowSharedBorrow`** (replacing `.loanShr ℓ v` or `.borrowShr ℓ` at $h$ by $v'$ via `SharedReborrowVal`):
  `Σ_r.ρ = bindValSymsEnv v' v_h Σ_l.ρ` where `evalHoleVal Σ_l.Ω Σ_l.ρ h = some v_h`, binding any fresh `.sym σ _` introduced by `SharedReborrowVal.sym`.
- **`toAbs`** (`.unnamed u ↦ v` into $As$ via `ToAbsEnv prog_hllc Σ_l.Ω Σ_l.ρ v As v_u Σ_r.ρ`):
  For each $A \in As$, `Σ_r.ρ.lookup (backVar A.absId)` has the input/output semantics of `ToAbs` relative to `evalVal Σ_l.Ω Σ_l.ρ`:
  - Loan-free `mutBorrow` (`.borrowMut ℓ w` with $0$ active `.loanMut`s): evaluating the closure on `.unit` yields `evalVal Σ_l.Ω Σ_l.ρ w`.
  - Reborrow `mutBorrow` (`.borrowMut ℓ (.loanMut ℓ₁ τ)`): evaluating the closure on any $z$ yields $z$.
- **`mergeAbs`** ($A_0, A_1 \mapsto A$ via `MergeAbsEnv prog_hllc A₀ A₁ A Σ_l.ρ Σ_r.ρ`):
  `Σ_r.ρ.lookup (backVar A.absId)` is extensionally equivalent to the composition (`union` or `mutCancel`) of `Σ_l.ρ.lookup (backVar A₀.absId)` and `Σ_l.ρ.lookup (backVar A₁.absId)`.
- **All other constructors**: `Σ_r.ρ = Σ_l.ρ`.

#### `ReorgEnv prog_hllc m Σ Σ'` ($\Sigma \hookrightarrow_m \Sigma'$)
A binary transition relation on `EnvState` whose first projection is `Reorg m Σ.Ω Σ'.Ω` and whose environment update `Σ.ρ ↦ Σ'.ρ` is **uniquely determined** by $(\Sigma, \text{hreorg})$:
- **`expandPair`**: sets `_sym_{σ₀} ↦ v₀` and `_sym_{σ₁} ↦ v₁` where `Σ.ρ.lookup (symVar σ) = some (.pair v₀ v₁)`.
- **`endMutBorrow` into `Σ.Ω.env`**: updates the root variable (`x` or `_unnamed_u`) in `Σ'.ρ` with the updated value of $h_{\text{loan}}$ under `evalVal Σ.Ω Σ.ρ`.
- **`endMutBorrow` into $A \in \Sigma.\Omega.\text{abs}$ (at active loan index $i$)**: updates `back_{A.absId}` in `Σ'.ρ` to the closure partially applied at index $i$ to `evalVal Σ.Ω Σ.ρ v`.
- **`endAbstraction A`**: evaluates `Σ.ρ.lookup (backVar A.absId)` on `.unit` (unique by `StepEval.deterministic`!) to $(u_1, \dots, u_p)$ and binds both `_sym_{σ_i} ↦ u_i` and `_unnamed_{u_i} ↦ u_i` in `Σ'.ρ` via `ReleaseAbsValsHLLC`.
- **`seq`**: relational composition `ReorgEnv prog_hllc m Σ₀ Σ₁ → ReorgEnv prog_hllc m Σ₁ Σ₂ → ReorgEnv prog_hllc m Σ₀ Σ₂`.

---

### 4.3 Orthogonal Proof Architecture: Bridge Lemmas vs. Commutation Lemmas

Bundling `EnvState` splits the simulation proof into two independent layers:

#### Layer A: Single-State Bridge Lemmas (Syntax $\to$ `EnvState` + `StepEval`)
These lemmas involve only a single transition $\Sigma \mapsto \Sigma'$ and show that the `let`-bindings emitted by `StateRel`, `Reorg`, and `StepEvalStmt` step in HLLC (`StepEval`) according to `StateRelEnv`, `ReorgEnv`, and `StepEnv`:

```lean
/-- Horizontal Bridge: Evaluating StateRel let-bindings steps Σ₁ to Σ₂ with StateRelEnv Σ₁ Σ₂. -/
theorem StateRel.eval_hllc
    {prog_hllc : HLLC.Prog} {Σ₁ : EnvState} {Ω₂ : State} {k₂ k₁ : HLLC.Expr}
    (hΣ₁ : Σ₁.WF prog_hllc)
    (hrel : StateRel Σ₁.Ω Ω₂ k₂ k₁) :
    ∃ Σ₂, Σ₂.Ω = Ω₂ ∧ Σ₂.WF prog_hllc ∧ StateRelEnv prog_hllc Σ₁ Σ₂ ∧
      ∀ n v, HLLC.StepEval prog_hllc n (k₂.substMany Σ₂.ρ) (.val v) →
        ∃ m, HLLC.StepEval prog_hllc m (k₁.substMany Σ₁.ρ) (.val v)

/-- Vertical Bridge: Evaluating Reorg let-bindings steps Σ to Σ' with ReorgEnv Σ Σ'. -/
theorem Reorg.eval_hllc
    {prog_hllc : HLLC.Prog} {Σ : EnvState} {Ω' : State} {k' k : HLLC.Expr}
    (hΣ : Σ.WF prog_hllc)
    (hreorg : Reorg .llbcSharp Σ.Ω Ω' k' k) :
    ∃ Σ', Σ'.Ω = Ω' ∧ Σ'.WF prog_hllc ∧ ReorgEnv prog_hllc .llbcSharp Σ Σ' ∧
      ∀ n v, HLLC.StepEval prog_hllc n (k'.substMany Σ'.ρ) (.val v) →
        ∃ m, HLLC.StepEval prog_hllc m (k.substMany Σ.ρ) (.val v)
```

#### Layer B: Two-State Commutation Lemmas on `EnvState`
The commutation theorems over `Reorg/`, `LLBCPlus/`, and `CallFraming/` have the **exact same 2-state structure** as the existing `LLBC#` proof, with `EnvState` in place of `State`:

```lean
theorem ReorgEnv.preserves_rel
    {prog_hllc : HLLC.Prog} {Σ_l Σ_r Σ'_r : EnvState}
    (hΣ_l : Σ_l.WF prog_hllc)
    (hrel : StateRelEnv prog_hllc Σ_l Σ_r)
    (hreorg : ReorgEnv prog_hllc .llbcPlus Σ_r Σ'_r) :
    ∃ Σ'_l, ReorgEnv prog_hllc .llbcPlus Σ_l Σ'_l ∧ StateRelEnv prog_hllc Σ'_l Σ'_r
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

**Why the Base Commutation Squares Hold**:
- **`endMutBorrow` into $A$ across `toAbs` ([`ToAbs.update_loanMut`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Reorg/EndMutBorrow.lean#L3114-L3220))**:
  On $\Sigma_r$, partially applying `back_A = λ z => z` to $v_r$ produces a $0$-argument closure returning $v_r$. On $\Sigma_l$, `endMutBorrow` updates `.unnamed u` from `.borrowMut ℓ_mb (.loanMut ℓ τ)` to `.borrowMut ℓ_mb v_r`, and `toAbs` (via `ToAbs.plain`) produces a $0$-argument closure returning `evalVal v_r`. Their input/output behavior is identical.
- **`endAbstraction` across `toAbs` ([`EndAbstraction/StripAbs.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Reorg/EndAbstraction/StripAbs.lean))**:
  On $\Sigma_r$, `endAbstraction` calls `back_A ()` (which by `StateRelEnv.toAbs` evaluates to `evalVal Σ_l.Ω Σ_l.ρ w`) and binds `_sym_σ` to that value. On $\Sigma_l$, `toSymbolic` binds `_sym_σ` directly to `evalVal Σ_l.Ω Σ_l.ρ w`.
- **`endAbstraction` across `mergeAbs` ([`EndAbstraction/Preservation.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Reorg/EndAbstraction/Preservation.lean#L1553-L1557))**:
  When $A_m$ (merged from $A_0$ and $A_1$) is ended on $\Sigma_r$, `back_{A_m} ()` evaluates `back_{A_1} ()` to get `(out₁_rem, y_ℓ)`, plugs $y_\ell$ into `back_{A_0}`, and returns `(out₀, out₁_rem)`. On $\Sigma_l$, `endAbsWithLoans_comm_mergeAbs_same_ty` executes (1) `endAbstraction A₁` (evaluating `back_{A_1} ()`), (2) `endMutBorrow` for each canceled loan $\ell$ (partially applying `back_{A_0}` to $y_\ell$), and (3) `endAbstraction A₀` (evaluating `back_{A_0} ()`). By `StepEval.deterministic`, both paths bind the released `_sym_{σ_i}` variables to the exact same values!

---

## 5. Top-Level Simulation, Adequacy, and `Choose.lean` Trace

### 5.1 Forward Simulation Theorem (`ForwardSimulation.lean`)

```lean
theorem forward_simulation_llbcSharp_to_hllc
    {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, BorrowChecks prog prog_hllc fd fd_hllc)
    (n : Nat) :
    ∀ {Σ_l Σ_r : EnvState} {s : Stmt} {S : List (Outcome × State)}
      {K : List HLLC.Expr} {e : HLLC.Expr},
      Σ_l.Ω.isConcrete → Σ_l.WF prog_hllc → Σ_r.WF prog_hllc →
      StateRelEnv prog_hllc Σ_l Σ_r →
      SymEvalStmt prog prog_hllc Σ_r.Ω s S K e →
      -- 1. Divergence in LLBC+
      (StepEvalStmt .llbcPlus prog n Σ_l.Ω s .div) ∨
      -- 2. Panic in LLBC+ implies panic (or divergence for insufficient fuel) in HLLC
      (∃ Ω'_l, StepEvalStmt .llbcPlus prog n Σ_l.Ω s (.done .panic Ω'_l) ∧
        ∀ m v, ¬ HLLC.StepEval prog_hllc m (e.substMany Σ_r.ρ) (.val v)) ∨
      -- 3. Non-panic termination in LLBC+ matches the branch continuation in HLLC
      (∃ r Σ'_l Σ'_r (i : Nat) (hi : i < S.length),
        r ≠ .panic ∧
        StepEvalStmt .llbcPlus prog n Σ_l.Ω s (.done r Σ'_l.Ω) ∧
        S[i] = (r, Σ'_r.Ω) ∧
        Σ'_l.Ω.isConcrete ∧ Σ'_l.WF prog_hllc ∧ Σ'_r.WF prog_hllc ∧
        StateRelEnv prog_hllc Σ'_l Σ'_r ∧
        ∀ m_k v, HLLC.StepEval prog_hllc m_k (K[i].substMany Σ'_r.ρ) (.val v) →
          ∃ m, HLLC.StepEval prog_hllc m (e.substMany Σ_r.ρ) (.val v))
```

### 5.2 Complete Trace of `choose` Under the Unified Pipeline

Consider `choose<'a>(b: bool, x: &'a mut i32, y: &'a mut i32) -> &'a mut i32`:
1. **`InitSym` ($\Omega_0$)**:
   - Parameters: `b ↦ .sym 0 .bool`, `x ↦ .borrowMut 0 (.sym 1 .int)`, `y ↦ .borrowMut 1 (.sym 2 .int)`.
   - Initial signature abstraction $A_0 \in \Omega_0.\text{abs}$:
     `vals = [.borrowMut 0 _, .borrowMut 1 _, .loanMut 0 .int, .loanMut 1 .int]` ($2$ borrows, $2$ loans).
   - `InitSym` emits:
     ```lean
     let _sym_0 = b in
     let _sym_1 = x in
     let _sym_2 = y in
     let back_0 = (λ (z_0, z_1) => (z_0, z_1)) in
     <body_expr>
     ```
2. **`then` Branch (`ret := move x; return`)**:
   - `ret := move x` sets `ret = x`.
   - `Reorg.endMutBorrow` ends `y` (`.borrowMut 1 (.sym 2 .int)`) into $A_0$'s second active `.loanMut` (`.loanMut 1 .int`, index $1$), emitting partial application of `back_0` at index $1$:
     ```lean
     let back_0 = (λ z_0 => back_0 (z_0, y))
     ```
     Now $A_0$ has $1$ active `.loanMut` (`.loanMut 0 .int`) and $2$ active `.borrowMut`s.
   - At `BorrowChecks` (`StateRel Ω' Ω₁`):
     - `reborrowMutBorrow` + `toAbs` reborrows `ret` ($\ell = 0 \to \ell_{\text{ret}} = 2$), creating $A_1$ (`[.borrowMut 0 _, .loanMut 2 .int]`) with `let back_1 = (λ z_2 => z_2)`.
     - `toSymbolic` coarsens `ret` to `.sym 3 .int`, emitting `let _sym_3 = ret`.
     - `mergeAbs` (`MergeAbs.mutCancel` canceling `.loanMut 0` in $A_0$ with `.borrowMut 0` in $A_1$ into $A_0'$) emits:
       ```lean
       let back_0 = (λ z_2 => let y_0 = back_1 z_2 in back_0 y_0)
       ```
     - `k_final(Ω₁)` returns `(ret, back_0)`, which β-reduces to `(x, λ z_2 => (z_2, y))`!
3. **`else` Branch (`ret := move y; return`)**:
   - Symmetrically ends `x` into $A_0$'s first active `.loanMut` (index $0$), reborrows `ret`, and returns `(ret, back_0)`, which β-reduces to `(y, λ z_2 => (x, z_2))`!

---

## 6. Phased Implementation Roadmap

### Phase 1: HLLC Language & Metatheory (`LeanDev/HLLC/`)
- [x] Define HLLC syntax, substitution, big-step semantics, and computable evaluator (`LeanDev/HLLC/Syntax.lean`, `LeanDev/HLLC/Semantics.lean`).
- [x] Prove `StepEval.deterministic` and `StepEvalArgs.deterministic` (`LeanDev/HLLC/Determinism.lean`).
- [x] Prove unified big-step `type_safety`, `StepEval.mono_fuel`, `stepEval_of_eval`, and `eval_iff_stepEval` (`LeanDev/HLLC/Typing.lean`, `LeanDev/HLLC/Semantics.lean`).

### Phase 2: HLLC-Aware `StateRel`, `Reorg`, `SymEvalStmt`, and `BorrowChecks` (`LeanDev/LLBCSharp/HLLC/`)
- [x] Implement `ToAbsHLLC` and `MergeAbsHLLC` closure synthesis and `StateRelHLLC` continuation transformation as `: Prop` relations with output indices (`LeanDev/LLBCSharp/HLLC/Basic/Refinement.lean`).
- [x] Implement `ReorgHLLCM` HLLC translation (`expandPair`, unconditional `endMutBorrow` with partial application on abstraction loans, `endAbstraction` binding `_sym_{σ_i}` and `_unnamed_{u_i}` via `ReleaseAbsValsHLLC : Prop`) (`LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean`).
- [x] Implement `SymEvalStmtHLLC` (`assign` and `callSymbolic` binding `_unnamed_u` for overwritten values and binding fresh `.sym` values; `join` and `loopFixpoint` using `StateRelHLLC` continuation transformation; multi-variable loop accumulators) and `BorrowChecksHLLC` (`LeanDev/LLBCSharp/HLLC/Basic/Semantics.lean`).
- [x] Prove projection equivalence between `HLLC`-enriched judgments and base `LLBC#` judgments (`LeanDev/LLBCSharp/HLLC/EquivHLLC.lean`) and end-to-end HLLC typing preservation (`LeanDev/LLBCSharp/HLLC/TypingHLLC.lean`).
- [ ] Update `LeanDev/Examples/Utils/TranslateHLLC.lean` and regenerate HLLC models for all examples in `LeanDev/Examples/`, verifying `eval` produces expected results on all tests (including `example1`, `precise_reborrow_mut`, `choose`, `nested_loop`).

### Phase 3: Bundled `EnvState` & Single-State Bridge Lemmas (`LeanDev/LLBCSharp/HLLC/`)
- [x] Define `EnvState`, `evalVal`, `EnvState.WF`, `StateRelEnv`, `ReorgEnv`, `StepEvalStmtEnv`, and `SimPreservationHypEnv` (`LeanDev/LLBCSharp/HLLC/Basic/{State,Refinement,Semantics,Simulation}.lean`).
- [x] Prove `HLLCEnv.NoTmpVars` preservation across all `StateRelEnv`, `ReorgEnv`, and `StepEvalStmtEnv` transitions (`LeanDev/LLBCSharp/HLLC/StateWF/{Basic,Counting,Refinement,Semantics}.lean`).
- [ ] Prove full `EnvState.WF` preservation (`StateRelEnv.preserves_wf`, `ReorgEnv.preserves_wf`, `StepEvalStmtEnv.preserves_wf`, and `EnvState.WF.of_isConcrete`) and single-state bridge lemmas (`StateRelHLLC.eval_hllc`, `ReorgHLLCM.eval_hllc`, `SymEvalStmtHLLC.eval_hllc`).

### Phase 4: Two-State Commutation & Forward Simulation (`LeanDev/LLBCSharp/`)
- [ ] Lift `Reorg.preserves_rel` (`EndMutBorrow`, `ExpandPair`, `EndAbstraction`) to `ReorgEnv.preserves_rel` on `EnvState`.
- [ ] Lift `LLBCPlus` statement preservation (`CopyVal`, `MoveVal`, `EvalOp`, `EvalRval`, `Assign`) to `EnvState`.
- [ ] Lift `CallSymbolic` (`InstSig` closure instantiation) and `ForwardSimulation` to prove `forward_simulation_llbcSharp_to_hllc`.

### Phase 5: Adequacy & End-to-End Litmus Verification (`LeanDev/Adequacy.lean` & `LeanDev/Examples/`)
- [ ] Prove `llbc_not_panic_of_hllc_eval_val` and `pl_not_panic_of_hllc_eval_val` in `LeanDev/Adequacy.lean`.
- [ ] Uncomment and verify the end-to-end panic-freedom theorems across `LeanDev/Examples/Choose.lean` and all example files in `LeanDev/Examples/`.
- [ ] Verify full `lake build` with standard Lean axioms only (no `sorryAx`).
