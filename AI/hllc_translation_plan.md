# HLLC (High-Level Lambda Calculus) Functional Translation & Verification Plan

**Target Codebase**: `lean-dev/LeanDev/` (`HLLC/`, `LLBCSharp/`, `LLBC/`, `Adequacy.lean`, `Examples/`)  
**Foundational Literature**: Aeneas functional translation ([arXiv:2206.07185](https://arxiv.org/abs/2206.07185)) and symbolic execution / borrow checking for `LLBC#` ([arXiv:2404.02680](https://arxiv.org/abs/2404.02680), `rules.pdf`).  
**Status**: Architecture & Implementation Specification  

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
    LLBCPlus --> LLBCSharp["LLBC# (Symbolic Execution & Borrow Checking)"]
    LLBCSharp -->|Constructs & Refines| HLLC["HLLC (Pure Functional Language)"]
    
    subgraph Verification["Program Verification Flow"]
        HLLC_Thm["Theorems on HLLC Model (e.g. choose, assertions)"]
        HLLC_Thm -->|Adequacy / Refinement Theorem| LLBC_Safe["LLBC No-Panic & Functional Safety"]
        LLBC_Safe -->|PL Bisimulation| PL_Safe["PL Memory Safety & Absence of UB"]
    end
```

### Core Design Decisions

1. **Substitution Semantics (Iris Style)**:
   - `HLLC.Expr` has an explicit value constructor `Expr.val (v : Val)`.
   - Closed values `Val` contain `.lam x body` without needing closure environments or mutable stores.
   - Closed-value substitution `Expr.subst x v e` replaces free variable occurrences and is an identity on `.val w`.
2. **Sum-Based Accumulator Loops (Option B)**:
   - Loop syntax: `Expr.loop e_init x_acc e_body`.
   - Fuel-indexed evaluation evaluates `e_init` to `v_init`, then evaluates `e_body.subst x_acc v_init`:
     - If the body returns `.val (.inl v_next)`, the loop continues with accumulator `v_next` (`loop (.val v_next) x_acc e_body`).
     - If the body returns `.val (.inr v_out)`, the loop terminates and yields `.val v_out`.
3. **Per-Branch Continuation-Passing Symbolic Execution (Approach 1)**:
   - In `LLBC#`, symbolic execution produces a branch list $S : \text{List (Outcome} \times \text{State)}$.
   - Rather than maintaining an explicit, global loop-nesting depth $d$, symbolic execution pairs $S$ with a per-branch continuation vector $K : \text{List HLLC.Expr}$ of matching length ($|K| = |S|$).
   - Each element $k_i \in K$ specifies what HLLC expression to run when the statement completes along branch $(o_i, \Omega_i)$.
   - Multi-level `break n` and `continue n` are handled purely by routing and peeling sum injections (`inj_{j, m}` and `matchExit_m`) through loop continuations.

---

## 1. The HLLC Language (`LeanDev/HLLC/`)

The foundational definitions and core metatheory for HLLC are authored in `LeanDev/HLLC/`:
- [`Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Syntax.lean): Types `Ty`, Iris-style mutually inductive `Expr` and `Val`, capture-avoiding substitution `Expr.subst`, `Expr.substMany`, function declarations `FunDecl`, and programs `Prog`.
- [`Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Semantics.lean): Primitive unary/binary operations, mutually inductive big-step relations `StepEval` and `StepEvalArgs` (where `appVal`, `callVal`, and `loopContinue` decrement fuel $n + 1 \to n$), computable fuel-indexed evaluator `eval`, and termination query `eval?`.
- [`Typing.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Typing.lean):
  - Typing contexts `TyEnv`, expression typing `HasType`, value typing `ValHasType`, argument typing `ArgsHaveType`, function well-typedness `FunWellTyped`, program well-typedness `ProgWellTyped`, and type erasure `eraseTy : LLBC.Ty → HLLC.Ty`.
  - Context congruence (`HasType.congr_ctx`), substitution lemmas (`HasType.subst`, `HasType.substMany`), canonical forms, operator soundness (`UnOpHasType.eval_sound`, `BinOpHasType.eval_sound`).
  - Inductive evaluation result typing `ResultHasType prog res τ` and argument list result typing `ArgsResultHasType prog res τs`.
  - Invariant metric `Expr.numNodes` giving weight 1 to `.var` and `.val`, satisfying $(e.\text{subst } x \; v).\text{numNodes} = e.\text{numNodes}$.
  - Unified big-step type safety theorem (`type_safety`, `args_type_safety`) proved by well-founded lexicographic induction on $(n, e.\text{numNodes})$.
- [`Determinism.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC/Determinism.lean): Determinism theorems (`StepEval.deterministic` and `StepEvalArgs.deterministic`) proved by mutual induction over big-step derivations.
- [`HLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/HLLC.lean): Umbrella re-export for the `LeanDev.HLLC` library.

### Completed & Verified Metatheory

The following core metatheory theorems have been fully proved and verified with standard Lean axioms (no `sorry`, verified with `lake env leanchecker LeanDev.HLLC`):

```lean
/-- StepEval is deterministic for equal fuel bounds. -/
theorem StepEval.deterministic {prog : Prog} {n : Nat} {e : Expr} {r₁ r₂ : Result}
    (h₁ : StepEval prog n e r₁) (h₂ : StepEval prog n e r₂) : r₁ = r₂

/-- StepEvalArgs is deterministic for equal fuel bounds. -/
theorem StepEvalArgs.deterministic {prog : Prog} {n : Nat} {args : List Expr} {r₁ r₂ : Result ⊕ List Val}
    (h₁ : StepEvalArgs prog n args r₁) (h₂ : StepEvalArgs prog n args r₂) : r₁ = r₂

/-- Unified big-step type safety (progress + preservation) via ResultHasType. -/
theorem type_safety {prog : Prog} (hprog : ProgWellTyped prog)
    (n : Nat) {e : Expr} {τ : Ty} (ht : HasType prog [] e τ) :
    ∃ res : Result,
      StepEval prog n e res ∧
      ResultHasType prog res τ

/-- Fuel monotonicity for terminating evaluations. -/
theorem StepEval.mono_fuel {prog : Prog} {n n' : Nat} {e : Expr} {res : Result}
    (hle : n ≤ n') (heval : StepEval prog n e res) (hne : res ≠ .div) :
    StepEval prog n' e res

/-- Soundness of computable evaluation with respect to inductive StepEval. -/
theorem stepEval_of_eval {prog : Prog} {n : Nat} {e : Expr} :
    StepEval prog n e (eval prog n e)

/-- Equivalence between eval and StepEval. -/
theorem eval_iff_stepEval {prog : Prog} {n : Nat} {e : Expr} {res : Result} :
    eval prog n e = res ↔ StepEval prog n e res
```

---

## 2. Translating Types, Values, Borrows, and Function Signatures

### 2.1 Type Erasure & Backward Function Signatures

In pure functional translations (following Aeneas §2 & §4):
- References carry no runtime representation; they are erased to the types of their referents:
  $$\text{eraseTy}(\& \tau) = \text{eraseTy}(\tau), \qquad \text{eraseTy}(\& \text{mut } \tau) = \text{eraseTy}(\tau)$$
- Function signatures that take mutable borrows are translated into functions that return **both** the forward return value and **backward functions** (or closures) that take the updated values of borrowed data and propagate them back to their callers:
  - If a function has no lifetime regions or borrows (e.g. `fn add(x: i32, y: i32) -> i32`), its HLLC signature is:
    $$\text{add} : \text{int} \to \text{int} \to \text{int}$$
  - If a function takes mutable borrows and re-borrows them into its return value with region $\rho$ (such as `choose<'a>(b: bool, x: &'a mut i32, y: &'a mut i32) -> &'a mut i32`), the backward function for region $\rho$ takes the updated return value and produces a pair of updated inputs:
    $$\text{choose} : \text{bool} \to \text{int} \to \text{int} \to \big(\text{int} \times (\text{int} \to \text{int} \times \text{int})\big)$$
  - If a mutable borrow is not tied to the return value and ends when the function returns (e.g. `fn inc(x: &mut i32)`), the backward update is returned immediately:
    $$\text{inc} : \text{int} \to \text{unit} \times \text{int}$$

### 2.2 Symbolic State and Reorganization Translation

During `LLBC#` symbolic execution:
1. **Reading & Copying**:
   - Reading `p` where $p \mapsto \text{borrow}^m(\ell, v)$ extracts the current value $v$.
   - Reading `p` where $p \mapsto \text{loan}^s(\ell, v)$ or $\text{borrow}^s(\ell)$ extracts $v$ (erasing the shared borrow).
2. **Assignments & In-Place Mutations**:
   - `*p = e` updates the value inside `borrow^m(\ell, _)` to $v_{\text{new}}$ in $\Omega^\#$, and in HLLC corresponds to binding the new value via `let p_new = e in ...`.
3. **Ending Mutable Borrows (`Reorg.endMutBorrow`)**:
   - When a mutable borrow $\text{borrow}^m(\ell, v)$ ends, `Reorg` writes $v$ back into the corresponding loan slot $\text{loan}^m(\ell, \tau)$.
   - In HLLC, no extra computation is needed: the symbolic binding of $v$ now directly flows into the consumer of the loan.
4. **Ending Region Abstractions (`Reorg.endAbstraction`)**:
   - An abstraction $A_j$ introduced by a function call or loop invariant contains input borrows and output loans.
   - Associated with $A_j$ is a backward closure `back_A_j : HLLC.Expr`.
   - When $A_j$ ends, HLLC generates a call to `back_A_j` passing the values currently held in $A_j$'s output loans:
     $$\texttt{let } (\vec{x}_{\text{restored}}) = \text{back\_A\_j}(\vec{v}_{\text{output}}) \texttt{ in } \dots$$
     restoring the original borrowed variables.

---

## 3. Continuation-Passing Symbolic Execution (`S` and `K`, Approach 1)

### 3.1 Extended Judgments

We define HLLC-extended symbolic execution judgments in [`LLBCSharp/HLLC/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/Semantics.lean) (connected to the original `LLBC#` judgments in [`LLBCSharp/HLLC/EquivHLLC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/HLLC/EquivHLLC.lean)):

1. **`SymEvalStmtHLLC`**:
   ```lean
   inductive SymEvalStmtHLLC (prog : Prog) (prog_hllc : HLLC.Prog) :
       State → Stmt → List (Outcome × State) → List HLLC.Expr → HLLC.Expr → Prop
   ```
   $\Omega \vdash_{\text{llbc\#}} s \leadsto (S, K) \Downarrow e$:
   Under program `prog` and functional environment `prog_hllc`, statement $s$ evaluated from state $\Omega$ produces branches $S = [(o_1, \Omega_1), \dots, (o_k, \Omega_k)]$. Given continuation vector $K = [k_1, \dots, k_k]$ (where $k_i$ is executed in $\Omega_i$), the statement elaborates into the composite expression $e$.

2. **`SymEvalContHLLC`**:
   ```lean
   inductive SymEvalContHLLC (prog : Prog) (prog_hllc : HLLC.Prog) :
       List (Outcome × State) → Stmt → List (Outcome × State) → List HLLC.Expr → List HLLC.Expr → Prop
   ```
   $S_0 \vdash_{\text{cont}} s_1 \leadsto S \Downarrow (K, K_0)$:
   Given branch list $S_0$ and next statement $s_1$, threads $s_1$ through all `.unit` outcomes of $S_0$ and propagates non-unit outcomes to form $S$. Given outer continuations $K$ for $S$, constructs the continuation vector $K_0$ for $S_0$.

3. **`SymEvalLoopContHLLC`**:
   ```lean
   inductive SymEvalLoopContHLLC (prog : Prog) (prog_hllc : HLLC.Prog) :
       List (Outcome × State) → Stmt → List (Outcome × State) → List HLLC.Expr → List HLLC.Expr → Prop
   ```
   $S_{\text{exit}} \vdash_{\text{loop}} s \leadsto S \Downarrow (K, K_{\text{exit}})$:
   Transforms loop body exit branches $S_{\text{exit}}$ into post-loop branches $S$ by shifting `.brk` and `.cont` counters. Given continuations $K$ for $S$, constructs the exit continuation vector $K_{\text{exit}}$.

---

### 3.2 Rule Specifications

#### Leaf Statements
- **`E-Skip`**:
  $$\frac{}{\Omega \vdash \texttt{skip} \leadsto ([(.unit, \Omega)], [k]) \Downarrow k}$$
- **`E-Return`**:
  $$\frac{}{\Omega \vdash \texttt{ret} \leadsto ([(.ret, \Omega)], [k]) \Downarrow k}$$
- **`E-Panic`**:
  $$\frac{}{\Omega \vdash \texttt{panic} \leadsto ([(.panic, \Omega)], [k]) \Downarrow \text{Expr.panic}}$$
- **`E-Break`**:
  $$\frac{}{\Omega \vdash \texttt{break } i \leadsto ([(.brk \; i, \Omega)], [k]) \Downarrow k}$$
- **`E-Continue`**:
  $$\frac{}{\Omega \vdash \texttt{continue } i \leadsto ([(.cont \; i, \Omega)], [k]) \Downarrow k}$$
- **`E-Assign`**:
  $$\frac{\dots}{\Omega \vdash p := rv \leadsto ([(.unit, \Omega')], [k]) \Downarrow \texttt{let } x_v = e_{rv} \texttt{ in } k}$$

#### Sequential Composition (`seq` & `SymEvalCont`)
- **`E-Seq`**:
  $$\frac{\Omega \vdash s_0 \leadsto (S_0, K_0) \Downarrow e_0 \qquad S_0 \vdash_{\text{cont}} s_1 \leadsto S \Downarrow (K, K_0)}{\Omega \vdash s_0; s_1 \leadsto (S, K) \Downarrow e_0}$$
- **`SymEvalCont.nil`**:
  $$\frac{}{[] \vdash_{\text{cont}} s_1 \leadsto [] \Downarrow ([], [])}$$
- **`SymEvalCont.consUnit`**:
  $$\frac{\Omega \vdash s_1 \leadsto (S_1, K_1) \Downarrow k_{\text{unit}} \qquad \text{rest} \vdash_{\text{cont}} s_1 \leadsto S_{\text{rest}} \Downarrow (K_{\text{rest}}, K_{0,\text{rest}})}{((.unit, \Omega) :: \text{rest}) \vdash_{\text{cont}} s_1 \leadsto (S_1 ++ S_{\text{rest}}) \Downarrow (K_1 ++ K_{\text{rest}}, k_{\text{unit}} :: K_{0,\text{rest}})}$$
- **`SymEvalCont.consNonUnit`** ($r \ne .unit$):
  $$\frac{\text{rest} \vdash_{\text{cont}} s_1 \leadsto S_{\text{rest}} \Downarrow (K_{\text{rest}}, K_{0,\text{rest}})}{((r, \Omega) :: \text{rest}) \vdash_{\text{cont}} s_1 \leadsto ((r, \Omega) :: S_{\text{rest}}) \Downarrow (k :: K_{\text{rest}}, k :: K_{0,\text{rest}})}$$

#### Conditionals & Matches
- **`E-IfSymbolic`**:
  $$\frac{\Omega'[\text{true}/\sigma] \vdash s_0 \leadsto (S_0, K_0) \Downarrow e_0 \qquad \Omega'[\text{false}/\sigma] \vdash s_1 \leadsto (S_1, K_1) \Downarrow e_1}{\Omega \vdash \texttt{if } \sigma \texttt{ then } s_0 \texttt{ else } s_1 \leadsto (S_0 ++ S_1, K_0 ++ K_1) \Downarrow \texttt{ite } (\text{Expr.var } \sigma) \; e_0 \; e_1}$$
- **`E-MatchSymbolic`**:
  $$\frac{\Omega[\text{Left } \sigma_0/\sigma] \vdash s_0 \leadsto (S_0, K_0) \Downarrow e_0 \qquad \Omega[\text{Right } \sigma_1/\sigma] \vdash s_1 \leadsto (S_1, K_1) \Downarrow e_1}{\Omega \vdash \texttt{match } \sigma \leadsto (S_0 ++ S_1, K_0 ++ K_1) \Downarrow \texttt{match } (\text{Expr.var } \sigma) \texttt{ with } \text{Left } \sigma_0 \Rightarrow e_0 \mid \text{Right } \sigma_1 \Rightarrow e_1}$$

#### Function Calls (`callSymbolic`)
- Evaluates arguments $\vec{op} \Downarrow \vec{v}_{\text{arg}}$, instantiates signature via `InstSig`, and generates:
  $$\texttt{let } (v_{\text{ret}}, \vec{back}) = \text{Expr.call } \text{fnName} \; (\vec{e}_{\text{args}}) \texttt{ in } k$$
  where each backward function in $\vec{back}$ is attached to its corresponding newly introduced `RegionAbs` in $\Omega_{\text{abs}}$.

#### Loops (`loopFixpoint` & `SymEvalLoopCont`)
- Let $\Omega_{\text{inv}}$ have live loop accumulator variables $\vec{x}_{\text{acc}}$ initialized to $\vec{e}_{\text{init}}$ in $\Omega_0$.
- Loop body produces $S_{\text{body}}$, partitioned into:
  - Continue branches: $(.cont \; 0, \Omega'_c)$ with accumulator update $\vec{e}_{c}$.
  - Exit branches: $S_{\text{exit}} = [(o_1, \Omega_1), \dots, (o_m, \Omega_m)]$ with exit values $\vec{e}_j$.
- Body continuation vector $K_{\text{body}}$ assigns:
  - For each continue branch: $\texttt{inl } \vec{e}_c$.
  - For each $j$-th exit branch: $\texttt{inr } (\text{inj}_{j, m}(\vec{e}_j))$.
- Loop body elaborates into $e_{\text{body}}$.
- The outer loop expression is:
  $$\texttt{let } x_{\text{exit}} = \text{Expr.loop } \vec{e}_{\text{init}} \; \vec{x}_{\text{acc}} \; e_{\text{body}} \texttt{ in } \text{matchExit}_m(x_{\text{exit}}, K)$$
  where $\text{matchExit}_m$ unrolls the right-nested sum and plugs in the post-loop continuations $K = [k_1, \dots, k_m]$.

---

### 3.3 Complete Worked Trace: `NestedLoop.lean`

Consider the example [`lean-dev/LeanDev/Examples/NestedLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedLoop.lean):
```rust
fn main() {
    let mut x = 0;
    let mut p = &mut x;
    loop {
        loop {
            p = &mut (*p);
            if *p == 0 { *p = *p + 1; continue 0; }
            else if *p == 1 { *p = *p + 1; continue 1; }
            else if *p == 2 { *p = *p + 1; break 0; }
            else { break 1; }
        }
        *p = *p + 1;
        continue 0;
    }
    assert!(x == 4);
}
```

The symbolic execution and continuation vectors proceed as follows:

| Stage | Branch List ($S$) | Continuation Vector ($K$) | Synthesized HLLC Expression |
| :--- | :--- | :--- | :--- |
| **Top Exit** | $[(.ret, \Omega_{\text{ret}}), (.panic, \Omega_{\text{panic}})]$ | $[\texttt{val .unit}, \texttt{panic}]$ | Function termination |
| **Post-Outer** | $[(.unit, \Omega_{b4})]$ | $[k_{\text{post}}]$ | $\texttt{let } x_{\text{final}} = p_{\text{outer}} \texttt{ in ite } (x_{\text{final}} == 4) \; (\texttt{val .unit}) \; \texttt{panic}$ |
| **Outer Exit** | $[(.brk \; 0, \Omega_{b4})]$ | $[k_{\text{post}}]$ | 1 exit branch from outer loop |
| **Outer Body** | $[(.cont \; 0, \Omega_{b2}), (.cont \; 0, \Omega'_{b3}), (.brk \; 0, \Omega_{b4})]$ | $[\texttt{inl } p_{\text{cont1}}, \texttt{inl } p'_3, \texttt{inr } p_{\text{brk1}}]$ | Body of outer loop with accumulator $p_{\text{outer}}$ |
| **Post-Inner** | $[(.cont \; 0, \Omega_{b2}), (.unit, \Omega_{b3}), (.brk \; 0, \Omega_{b4})]$ | $[\texttt{inl } p_{\text{cont1}}, (\texttt{let } p'_3 = p_{\text{brk0}} + 1 \texttt{ in inl } p'_3), \texttt{inr } p_{\text{brk1}}]$ | $K_{\text{inner}}$ produced by `SymEvalCont` over $s_{\text{after}}$ |
| **Inner Exit** | $[(.cont \; 1, \Omega_{b2}), (.brk \; 0, \Omega_{b3}), (.brk \; 1, \Omega_{b4})]$ | Same 3 continuations ($K_{\text{inner}}$) | 3 exit branches from inner loop ($m = 3$) |
| **Inner Body** | $[(.cont \; 0, \Omega_{b1}), (.cont \; 1, \Omega_{b2}), (.brk \; 0, \Omega_{b3}), (.brk \; 1, \Omega_{b4})]$ | $[\texttt{inl } p_1, \texttt{inr } (\texttt{inl } p_2), \texttt{inr } (\texttt{inr } (\texttt{inl } p_3)), \texttt{inr } (\texttt{inr } (\texttt{inr } p_4))]$ | Body of inner loop with accumulator $p_{\text{inner}}$ |

The synthesized pure functional HLLC program evaluates cleanly with `eval`:
- Outer 1: inner steps $0 \to 1 \to 2$, exits with `p_cont1 = 2`, outer continues at $2$.
- Outer 2: inner steps $2 \to 3$, exits with `p_brk0 = 3`, runs $p = 3 + 1 = 4$, outer continues at $4$.
- Outer 3: inner takes `else`, exits with `p_brk1 = 4`, outer exits with $4$.
- Post-loop: asserts $4 == 4 \to$ returns `val .unit` without panicking.

---

## 4. Semantic Refinement & Simulation Proof (`LLBC(#)` $\leftrightarrow$ `HLLC`)

### 4.1 The Relational Invariant: `StateHLLCRel`

To connect concrete `LLBC+` states $\Omega_l$ with symbolic `LLBC#` states $\Omega_r$ and HLLC evaluation, we define:
```lean
def StateHLLCRel (prog_hllc : HLLC.Prog) (Ω_l : State) (Ω_r : State)
    (σ_env : SymId → HLLC.Val) (abs_backs : AbsId → HLLC.Val) : Prop
```
This judgment asserts:
1. $\Omega_l \le \Omega_r$ (`StateRel Ω_l Ω_r`).
2. For every active symbolic variable $\sigma \in \Omega_r$, `σ_env σ` is the type-erased value of the concrete value residing at the corresponding location in $\Omega_l$.
3. For every region abstraction $A \in \Omega_r.\text{abs}$, `abs_backs A.absId` is a valid backward function: when applied to the concrete values that fill $A$'s output loans upon `Reorg.endAbstraction`, it evaluates to the tuple of values that restore $A$'s input borrows in $\Omega_l$.

### 4.2 Forward Simulation Theorem

```lean
/-- Main Refinement Theorem: Symbolic execution refines concrete LLBC+ into HLLC. -/
theorem forward_simulation_llbcSharp_to_hllc
    {prog : Prog} {prog_hllc : HLLC.Prog}
    (hbc : ∀ fd ∈ prog, BorrowChecks prog fd)
    (n : Nat) :
    ∀ {Ω_l Ω_r : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      {σ_env : SymId → HLLC.Val} {abs_backs : AbsId → HLLC.Val},
      Ω_l.isConcrete → Ω_l.WF →
      StateHLLCRel prog_hllc Ω_l Ω_r σ_env abs_backs →
      SymEvalStmt prog prog_hllc Ω_r s S K e →
      -- 1. Divergence
      (StepEvalStmt .llbcPlus prog n Ω_l s .div) ∨
      -- 2. Panic in LLBC matches panic in HLLC
      (∃ Ω₁_l, StepEvalStmt .llbcPlus prog n Ω_l s (.done .panic Ω₁_l) ∧
        ∃ m, HLLC.StepEval prog_hllc m e .panic) ∨
      -- 3. Non-panic termination in LLBC matches the corresponding branch continuation in HLLC
      (∃ r Ω₁_l Ω₁_r (i : Nat) (hi : i < S.length),
        r ≠ .panic ∧
        StepEvalStmt .llbcPlus prog n Ω_l s (.done r Ω₁_l) ∧
        S.get ⟨i, hi⟩ = (r, Ω₁_r) ∧
        ∃ σ_env₁ abs_backs₁,
          StateHLLCRel prog_hllc Ω₁_l Ω₁_r σ_env₁ abs_backs₁ ∧
          ∃ m v, HLLC.StepEval prog_hllc m e (.val v) ∧
            ∃ m_k, HLLC.StepEval prog_hllc m_k (K.get ⟨i, hi⟩) (.val v))
```

### 4.3 Semantic Consequence: Soundness of HLLC Reasoning

By determinism of HLLC (`HLLC.StepEval.deterministic`):
$$\text{If } e \Downarrow_{\text{HLLC}} \texttt{.val } v \implies \text{No concrete execution of } s \text{ can ever evaluate to } \texttt{.panic}$$

Thus, **proving that an assertion holds in HLLC guarantees that the assertion never fails in LLBC (or compiled PL)**!

---

## 5. Adequacy Extension (`LeanDev/Adequacy.lean`) & The `Choose.lean` Litmus Test

### 5.1 Adequacy Theorem Extension

We extend [`LeanDev/Adequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean) with:

```lean
/-- A function fd in prog is refined by fd_hllc in prog_hllc. -/
def FunRefinesHLLC (prog : LLBC.Prog) (prog_hllc : HLLC.Prog)
    (fd : LLBC.FunDecl) (fd_hllc : HLLC.FunDecl) : Prop :=
  ∃ absIds A_ext paramVals Ω₀ S K e,
    LLBCSharp.InitSym (LLBCSharp.toSymbolicFunDecl fd) absIds A_ext paramVals Ω₀ ∧
    LLBCSharp.SymEvalStmt (LLBCSharp.toSymbolicProg prog) prog_hllc Ω₀
      (LLBCSharp.toSymbolicStmt fd.body) S K e ∧
    fd_hllc.body = e

/-- Program-level adequacy with respect to HLLC. -/
def ProgAdequateHLLC (prog : LLBC.Prog) (prog_hllc : HLLC.Prog) : Prop :=
  ProgAdequate prog ∧
  ∀ fd ∈ prog, ∃ fd_hllc ∈ prog_hllc, FunRefinesHLLC prog prog_hllc fd fd_hllc

/-- Absence of panics derived from HLLC evaluation. -/
theorem llbc_not_panic_of_hllc_eval_val
    {prog : LLBC.Prog} {prog_hllc : HLLC.Prog} {fd : LLBC.FunDecl} {fuel : Nat} {v : HLLC.Val}
    (hadeq : ProgAdequateHLLC prog prog_hllc)
    (hmem : fd ∈ prog)
    (heval : HLLC.eval prog_hllc fuel (.call fd.name []) = .val v) :
    ∀ n Ω', ¬ LLBC.StepEvalStmt .llbc prog n fd.initState fd.body (.done .panic Ω')
```

### 5.2 The `Choose.lean` Litmus Test

In [`lean-dev/LeanDev/Examples/Choose.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Choose.lean):
```rust
fn choose<'a>(b: bool, x: &'a mut i32, y: &'a mut i32) -> &'a mut i32 {
    if b { x } else { y }
}
fn main() {
    let mut x = 0; let mut y = 0;
    let px = &mut x; let py = &mut y;
    let pz = choose(true, px, py);
    *pz = *pz + 1;
    assert!(*pz == 1);
    assert!(x == 1);
    assert!(y == 0);
}
```

The translated HLLC declarations are:
1. `chooseDecl_hllc`:
   $$\texttt{fun } (b, x, y) \Rightarrow \texttt{ite } b \; (x, \lambda z \Rightarrow (z, y)) \; (y, \lambda z \Rightarrow (x, z))$$
2. `mainDecl_hllc`:
   ```lean
   let x = 0 in
   let y = 0 in
   let (pz, back) = choose true x y in
   let pz = pz + 1 in
   assert (pz == 1);
   let (x, y) = back pz in
   assert (x == 1);
   assert (y == 0);
   val .unit
   ```

3. **Litmus Test Proof**:
   ```lean
   theorem choose_prog_adequate_hllc : ProgAdequateHLLC prog choose_prog_hllc := ...

   theorem choose_main_hllc_eval :
       HLLC.eval choose_prog_hllc 100 (.call "main" []) = .val .unit := by
     decide

   theorem choose_main_never_panics :
       ∀ n Ω', ¬ LLBC.StepEvalStmt .llbc prog n mainDecl.initState mainDecl.body (.done .panic Ω') :=
     llbc_not_panic_of_hllc_eval_val choose_prog_adequate_hllc (by simp [prog]) choose_main_hllc_eval
   ```

---

## 6. Phased Implementation Roadmap

### Phase 1: HLLC Metatheory (`LeanDev/HLLC/`)
- [x] Prove `StepEval.deterministic` and `StepEvalArgs.deterministic` in `LeanDev/HLLC/Determinism.lean`.
- [x] Define `ResultHasType` and `ArgsResultHasType` and prove unified big-step `type_safety` in `LeanDev/HLLC/Typing.lean`.
- [x] Prove `StepEval.mono_fuel` in `LeanDev/HLLC/Semantics.lean`.
- [x] Prove `stepEval_of_eval` and `eval_iff_stepEval` in `LeanDev/HLLC/Semantics.lean`.

### Phase 2: Continuation-Passing `SymEvalStmtHLLC` in `LLBCSharp/HLLC/` & `Examples/Utils/`
- [x] Define `ReorgHLLC`, `SymEvalStmtHLLC`, `SymEvalContHLLC`, `SymEvalLoopContHLLC`, and `BorrowChecksHLLC` in `LeanDev/LLBCSharp/HLLC/Semantics.lean`.
- [ ] Prove equivalence with `LLBC#` in `LeanDev/LLBCSharp/HLLC/EquivHLLC.lean`.
- [x] Update `LeanDev/Examples/Utils/TranslateHLLC.lean` automation (`evalStmtAutoHLLC?`, `evalContAutoHLLC?`, `evalLoopContAutoHLLC?`, `translateFunDecl?`, `translateProg?`) to compute the elaborated `HLLC.Expr` / `HLLC.Prog` alongside branch lists and prove `BorrowChecksHLLC`.

### Phase 3: Semantic Refinement Proof (`LeanDev/LLBCSharp/HLLC/`)
- [x] Define `StateHLLCRel` and state simulation theorems in `LeanDev/LLBCSharp/HLLC/SimulationHLLC*.lean`.
- [ ] Prove preservation of `StateHLLCRel` across `Reorg`, `Assign`, `IfSymbolic`, `MatchSymbolic`, `LoopFixpoint`, and `CallSymbolic` in `SimulationHLLCHelpers.lean` and `SimulationHLLCCont.lean`.
- [ ] Prove `forward_simulation_llbcSharp_to_hllc` and `forward_simulation_fun_hllc` in `SimulationHLLC.lean` (and HLLC well-typedness in `TypingHLLC.lean`).

### Phase 4: Adequacy Integration (`LeanDev/Adequacy.lean`)
- [ ] Add `FunRefinesHLLC`, `ProgAdequateHLLC`, `llbc_not_panic_of_hllc_eval_val`, and `pl_not_panic_of_hllc_eval_val` to `LeanDev/Adequacy.lean`.
- [ ] Formally verify the HLLC adequacy and panic-freedom theorems in `LeanDev/Adequacy.lean` (removing `sorry`).

### Phase 5: Examples & Litmus Test Verification (`LeanDev/Examples/`)
- [x] Split `LeanDev/Examples/Utils.lean` into modular files under `LeanDev/Examples/Utils/` (`FormatLLBC`, `FormatPL`, `FormatHLLC`, `Ergonomics`, `ReorgAndStateRel`, `EvalStmt`, `BorrowCheck`, `TranslateHLLC`).
- [x] Update all 19 examples in `LeanDev/Examples/` to generate their certified `HLLC` models (`all_examples_borrowChecksHLLC` proved with standard axioms).
- [ ] Wire up the litmus test in `LeanDev/Examples/Choose.lean` and `LeanDev/Examples.lean` (`choose_main_never_panics`, `all_panic_examples_never_panic`).
- [ ] Verify `lake build` compiles cleanly with standard axioms only (no `sorryAx`).
