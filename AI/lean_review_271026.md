# Comprehensive Correspondence Review & Roadmap (`lean-dev` vs. `2404.02680.pdf`, `rules.tex`, and `src/`)

**Date**: 2026-10-27  
**Scope**: Full review of the Lean 4 formalization in [`lean-dev/`](../lean-dev) against the arXiv paper ([`pdf/2404.02680.pdf`](../pdf/2404.02680.pdf)), taking into account the allowed divergences in [`pdf/rules.tex`](../pdf/rules.tex) ([`pdf/rules.pdf`](../pdf/rules.pdf)) and the Rust reference interpreter in [`src/`](../src).

---

## Executive Summary

1. **Build & Proof Status**: All files in [`lean-dev/LeanDev/`](../lean-dev/LeanDev) and [`lean-dev/LeanDev.lean`](../lean-dev/LeanDev.lean) compile with **0 `sorry`s and 0 user `axiom`s**.
2. **Completed Parts (Sections 2–3 & Appendices A–B)**:
   - The concrete semantics of `LLBC`, `HLPL`, `HLPL+`, and `PL`, the `LLBC` validity preservation theorem ([`StepEvalStmt.preserves_wf`](../lean-dev/LeanDev/LLBC/Validity.lean)), and the entire forward simulation and divergence-preservation chain $\text{LLBC} \to \text{HLPL}^+ \to \text{HLPL} \to \text{PL}$ (Lemmas A.1–A.8, Theorem A.9, Corollary A.10, Lemmas B.1–B.7, Theorem B.8, Theorem 3.1 / B.9) are fully mechanized.
3. **Allowed Divergences (Sanctioned by `pdf/rules.tex` and `src/`)**:
   - Replacing path-based read/write judgments (Paper Figs. 19–20) with explicit holes (`Hole`, `ValStep`), `State.lookup` ($\Omega(h)$), `State.update` ($\Omega[h \leftarrow w]$), and mutually inductive place resolution (`ResolvePlace` $\Rightarrow^k$ and `ResolvePlaceIn` $\rightarrow^k$) as specified in [`pdf/rules.tex`](../pdf/rules.tex#L156-L370) and [`src/llbc/interp/holes.rs`](../src/llbc/interp/holes.rs) / [`places.rs`](../src/llbc/interp/places.rs).
   - Omitting heap allocation (`Box τ`, `new op`, `free p`) and recursive/user-defined types ($\mu X.\tau$, $T$), matching [`pdf/rules.tex`](../pdf/rules.tex#L54-L98) and [`src/llbc/types.rs`](../src/llbc/types.rs) / [`statements.rs`](../src/llbc/statements.rs#L19-L20).
   - Adding `output p` (`Stmt.output`) and distinguishing sum projections (`.left`, `.right`) from pair projections (`.fst`, `.snd`), matching [`pdf/rules.tex`](../pdf/rules.tex#L65-L90) and [`src/llbc/statements.rs`](../src/llbc/statements.rs#L22).
   - Separating `Operand` evaluation (`EvalOp`) from `Rval` evaluation (`EvalRval`), adding `&reserved p` to the syntax of `Rval`, and fixing the unary (`-`, `¬`) and binary (`+`, `-`, `×`, `≤`, `=`) operators as in [`pdf/rules.tex`](../pdf/rules.tex#L72-L81) and [`src/llbc/operands.rs`](../src/llbc/operands.rs) / [`operators.rs`](../src/llbc/interp/operators.rs).
4. **Remaining Gaps & Issues**:
   - **Group 1**: Definition and rule bugs in `lean-dev` (most critically an unsound symbolic reorganization bug in `LLBCSharp.Reorg`, singleton-outcome loop rules in `SymEvalStmt`, and the flat variable namespace in `E-Call`) that **must be fixed before the final theorems can be proved**.
   - **Group 2**: Unproved theorems from **Section 4 / Appendices C–D** (`LLBC+` preservation of $\le$, framing, modular borrow-checking soundness Theorem 4.1, and unconditional backward simulation Theorem 4.2) and **Section 5 / Appendix E** (Join and Collapse Theorem 5.1).
   - **Group 3**: Side-conditions and structural constraints in `lean-dev` that are stronger than those in [`pdf/2404.02680.pdf`](../pdf/2404.02680.pdf), [`pdf/rules.tex`](../pdf/rules.tex), and [`src/`](../src) and should be weakened or discharged via invariants.

---

## Group 1: Definitions and Rules That Must Be Fixed for Establishing the Final Theorems

These issues are blocking bugs or missing definitions in the current rules of [`lean-dev/`](../lean-dev) that either make the target theorems **false as stated** or prevent them from being formulated and proved.

### 1.1 [CRITICAL] Remove Unsound Single-Branch Symbolic Expansions from `LLBCSharp.Reorg`

- **Location**: [`lean-dev/LeanDev/LLBCSharp/Semantics.lean`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L368-L416) (`Reorg.expandSumLeft`, `Reorg.expandSumRight`, `Reorg.expandBoolTrue`, `Reorg.expandBoolFalse`, `Reorg.expandMutBorrow`, `Reorg.expandSharedBorrow`).
- **Problem**:
  - In [`pdf/2404.02680.pdf`](../pdf/2404.02680.pdf) (Figure 36, p. 61), the **only** symbolic expansion rules in `Reorg` ($\Omega \hookrightarrow \Omega'$) are `Reorg-SymbolicBox` and `Reorg-SymbolicPair` ($\Omega[\sigma : (\tau_0, \tau_1)] \hookrightarrow \Omega[(\sigma_0 : \tau_0, \sigma_1 : \tau_1)/\sigma]$), which deterministically expand single-variant types.
  - Symbolic branching on `bool` and `sum` is handled **exclusively** by `E-IfThenElse-Symbolic` ([`SymEvalStmt.ifSymbolic`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L953-L959)) and `E-Match-Symbolic` ([`SymEvalStmt.matchSymbolic`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L972-L980)), which require **both** branches ($\Omega'[\text{true}/\sigma]$ and $\Omega'[\text{false}/\sigma]$, or `Left` and `Right`) to succeed.
  - However, [`LLBCSharp.Reorg`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L368-L416) still includes six extra rules for `m = .llbcPlus ∨ m = .llbcSharp`:
    1. `expandSumLeft`: $\Omega[\sigma : \tau_0 + \tau_1] \hookrightarrow \Omega[\text{Left}(\sigma_0 : \tau_0)/\sigma]$
    2. `expandSumRight`: $\Omega[\sigma : \tau_0 + \tau_1] \hookrightarrow \Omega[\text{Right}(\sigma_1 : \tau_1)/\sigma]$
    3. `expandBoolTrue`: $\Omega[\sigma : \text{bool}] \hookrightarrow \Omega[\text{true}/\sigma]$
    4. `expandBoolFalse`: $\Omega[\sigma : \text{bool}] \hookrightarrow \Omega[\text{false}/\sigma]$
    5. `expandMutBorrow`: updates a single hole `h` from $\sigma : \&^\rho\ \text{mut}\ \tau$ to $\text{borrow}^m\ \ell\ (\sigma' : \tau)$ (creating a dangling mutable borrow with no corresponding $\text{loan}^m\ \ell$)
    6. `expandSharedBorrow`: updates a single hole `h` from $\sigma : \&^\rho\ \tau$ to $\text{borrow}^s\ \ell$ (creating a dangling shared borrow with no corresponding $\text{loan}^s\ \ell$)
- **Why This Blocks the Final Theorems**:
  1. **Breaks Theorem 4.1 (`BorrowChecks` Soundness)**: Because [`SymEvalStmt.reorg`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L922-L925) can apply any `Reorg .llbcSharp` step before evaluating a statement, a `SymEvalStmt` derivation can apply `Reorg.expandBoolTrue` to specialize $\sigma : \text{bool}$ to `true` and then evaluate `if op then s₀ else s₁` using `SymEvalStmt.ifTrue`, **completely skipping `s₁`** even if `s₁` has a borrow error and gets stuck at runtime when $\sigma = \text{false}$.
  2. **Breaks Lemma C.3 (`Reorg-Preserves-LLBC+-Rel`)**: If $\Omega_l \le \Omega_r$ via `Le-ToSymbolic` where $\Omega_l(x) = \text{false}$ and $\Omega_r(x) = (\sigma : \text{bool})$, and $\Omega_r \hookrightarrow_{\text{llbc}^+} \Omega_r[\text{true}/\sigma]$ via `Reorg.expandBoolTrue`, there is no $\Omega_l'$ such that $\Omega_l \hookrightarrow_{\text{llbc}^*} \Omega_l'$ and $\Omega_l' \le \Omega_r[\text{true}/\sigma]$.
- **Required Fix**:
  - Remove `expandSumLeft`, `expandSumRight`, `expandBoolTrue`, `expandBoolFalse`, `expandMutBorrow`, and `expandSharedBorrow` from [`LLBCSharp.Reorg`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L368-L416) (and remove the helper lemmas `expandBoolTrue_recover` / `expandBoolFalse_recover` from [`LLBCSharp/Simulation.lean`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean#L809-L830)), keeping only `Reorg.expandPair`.

---

### 1.2 [CRITICAL] Generalize `SymEvalStmt` Loop Rules to Multi-Branch Outcome Lists

- **Location**: [`lean-dev/LeanDev/LLBCSharp/Semantics.lean`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1016-L1046) (`SymEvalStmt.loopBreakInner`, `loopBreakOuter`, `loopContinueInner`, `loopContinueOuter`, `loopPanic`, `loopReturn`).
- **Problem**:
  - Each loop rule in `SymEvalStmt` currently requires the loop body $s$ to evaluate to a **singleton** outcome list: e.g., `SymEvalStmt prog Ω s [(.brk 0, Ω')]` or `SymEvalStmt prog Ω s [(.cont 0, Ω')]`.
  - Whenever a loop body contains a symbolic conditional (`ifSymbolic` or `matchSymbolic`), evaluating the body $s$ produces a list `S_body` with **two or more** branches (for instance, `[(.brk 0, Ω₁), (.cont 0, Ω₂)]` in a `while` loop!). None of the current `SymEvalStmt.loop*` constructors can ever apply to a multi-branch `S_body`.
- **Required Fix**:
  - Replace the six singleton `loop*` constructors in [`SymEvalStmt`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1016-L1046) with a single rule:
    ```lean
    | loop {Ω : State} {s : Stmt} {S_body S : List (Outcome × State)}
        (hbody : SymEvalStmt prog Ω s S_body)
        (hcont : SymEvalLoopCont prog S_body s S) :
        SymEvalStmt prog Ω (.loop s) S
    ```
    paired with an inductive continuation judgment `SymEvalLoopCont` in the `mutual` block (analogous to [`SymEvalCont`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1067-L1078) for `.seq`) that maps each branch `(r, Ω') ∈ S_body` according to `r`:
    - `(.brk 0, Ω')` $\mapsto [(\text{.unit}, \Omega')]$
    - `(.brk (i + 1), Ω')` $\mapsto [(\text{.brk } i, \Omega')]$
    - `(.cont 0, Ω')` $\mapsto S_{\text{next}}$ where `SymEvalStmt prog Ω' (.loop s) S_next`
    - `(.cont (i + 1), Ω')` $\mapsto [(\text{.cont } i, \Omega')]$
    - `(.panic, Ω')` $\mapsto [(\text{.panic}, \Omega')]$
    - `(.ret, Ω')` $\mapsto [(\text{.ret}, \Omega')]$

---

### 1.3 [HIGH] Support Call Stack Shadowing (`stack`) or Call-Site $\alpha$-Renaming in `E-Call`

- **Location**:
  - [`lean-dev/LeanDev/LLBC/Semantics.lean`](../lean-dev/LeanDev/LLBC/Semantics.lean#L369-L414) (`InitVars`, `PassArgs`, `DropVars`, `PopReturn`, `StepEvalStmt.call*`)
  - [`lean-dev/LeanDev/PL/Semantics.lean`](../lean-dev/LeanDev/PL/Semantics.lean#L481-L550) (`PL.InitVars`, `PL.PassArgs`, `PL.DropVars`, `PL.PopReturn`)
  - [`lean-dev/LeanDev/LLBCSharp/Semantics.lean`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L447-L491) (`LLBCSharp.InitVars`, `LLBCSharp.PassArgs`, `LLBCSharp.DropVars`, `LLBCSharp.PopReturn`)
- **Problem**:
  - In [`pdf/2404.02680.pdf`](../pdf/2404.02680.pdf) (Figs. 13, 16, 21, 25, 30, 35) and [`src/llbc/state.rs`](../src/llbc/state.rs#L44), states maintain a call stack `stack : [[x]]` and `E-PushStack` / `E-PopStack` shadow caller variables when pushing a new frame and restore them upon return.
  - Alternatively, [`pdf/rules.tex`](../pdf/rules.tex#L578-L618) (`E-Call`) avoids an explicit stack by **$\alpha$-renaming** the callee's parameters $\vec{x}$, locals $\vec{y}$, and `return` to fresh variable names $\vec{z}, \vec{w}, x_{\text{ret}} \notin \text{dom}(\Omega^{(m)})$ and evaluating $s[\vec{z}/\vec{x}, \vec{w}/\vec{y}, x_{\text{ret}}/\text{return}]$.
  - Currently, `lean-dev` implements neither: `PassArgs` and `InitVars` require `hfresh : Ω (.var x) = none` for the callee's **literal declared variable names** in a flat environment `Ω`.
- **Why This Blocks the Final Theorems**:
  1. **Recursive functions always get stuck**: Any recursive or mutually recursive call to `f` immediately gets stuck in `PassArgs` / `InitVars` because `f.params`, `f.locals`, and `f.retVar` are already bound in the caller's environment $\Omega$.
  2. **Blocks modular framing in Theorem 4.1 (Lemma D.5)**: In `BorrowChecks prog fd`, `fd.body` is symbolically evaluated from `fd.initSymState`, whose environment binds `fd.params`, `fd.locals`, and `fd.retVar`. At a concrete call site `dest := f(args)` inside a caller (which could be `f` itself or another function `g` with overlapping variable names), framing the caller's environment $\Omega_f$ around the callee execution requires either stack frame separation (as in `framable` in Fig. 43 of the paper) or variable $\alpha$-renaming (`Eval-Subst-LLBC+`, Lemma D.2).
- **Required Fix (Two Options)**:
  - **Option A (Recommended — Matches `pdf/rules.tex` & Minimizes Changes to `State`)**: Add variable renaming `Stmt.renameVars` and allow `StepEvalStmt.call*` in `LLBC`, `PL`, and `LLBCSharp` to pick fresh variable names $\vec{z}, \vec{w}, x_{\text{ret}} \notin \text{dom}(\Omega)$ and execute the renamed body $fd.\text{body}[\vec{z}/\vec{x}, \vec{w}/\vec{y}, x_{\text{ret}}/fd.\text{retVar}]$.
  - **Option B (Matches `2404.02680.pdf`)**: Save shadowed caller bindings on a stack in `State` (or pass the saved caller bindings across the `callRet`/`callPanic`/`callDiv` rule) so `InitVars`/`PassArgs` overwrite/shadow caller variables and `DropVars`/`PopReturn` restore them.

---

### 1.4 [HIGH] Define `Framable` (Figure 43) and Fix Post-State Freshness in `FinalSym` (Figure 44)

- **Location**: [`lean-dev/LeanDev/LLBCSharp/Semantics.lean`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1101-L1150).
- **Problems**:
  1. **Missing `Framable` predicate and state union ($\Omega_1 \cup \Omega_f$)**:
     - Figure 43 of [`pdf/2404.02680.pdf`](../pdf/2404.02680.pdf) defines `framable Ω_f Ω` (no borrows in $\Omega_f$, and for every loan $\ell$ in $\Omega_f$, $\ell \notin \Omega$) and partial state composition $\Omega \cup \Omega_f$, which are required to state and prove Lemmas D.3, D.4, D.5, D.6, and D.7.
  2. **`FinalSym` freshness only checked against $\Omega_0$ instead of branch post-state $\Omega'$**:
     - In [`FinalSym.mk`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1123-L1129) and [`FunBorrowSpec`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1133-L1137), a single target state $\Omega_1$ is constructed up front with `hret : ProjOutput Ω₀ fd.retTy v_out A_out_ret`, which only ensures that the symbolic values and loans in `v_out` and `A_out_ret` are fresh with respect to $\Omega_0$.
     - During symbolic execution $\Omega_0 \vdash_{\text{llbc}^\#} fd.\text{body} \leadsto S$, fresh symbolic values and loans are allocated along each branch $(r, \Omega') \in S$. In Figure 10 / Figure 44 (`Final`), the fresh symbolic values and loans generated for $\tau_{\text{ret}}$ in $\Omega_1^\#$ must be fresh with respect to $\Omega'$ (or each returning branch $\Omega'$ must refine $\Omega_1^\#$ for a `FinalSym` instance whose `ProjOutput` IDs are fresh in both $\Omega_0$ and $\Omega'$).
- **Required Fix**:
  - Define `State.Disjoint`, `State.union` ($\Omega \cup \Omega_f$), and `Framable Ω_f Ω` in `LeanDev/LLBCSharp/Refinement.lean` (or `Semantics.lean`).
  - In [`BorrowChecks`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1143-L1150), quantify `FinalSym` per returning branch $(.ret, \Omega') \in S$ with `ProjOutput` fresh in $\Omega_0$ and $\Omega'$ (or require `ProjOutput (Ω₀ ∪ Ω')`).

---

### 1.5 [OPTIONAL / SECTION 5] Formalize `join_v`, `join_Ω`, and Collapse ($\searrow$) (Figures 11, 45–48)

- **Location**: Currently absent from [`lean-dev/LeanDev/LLBCSharp/`](../lean-dev/LeanDev/LLBCSharp).
- **Problem**:
  - Section 5 and Appendix E of [`pdf/2404.02680.pdf`](../pdf/2404.02680.pdf) (marked values $\lvert v \rvert$ and $\vdots v \vdots$, `proj_marked`, `sloans_incl`, `wf_join_hole`, `join_v` in Figs. 45 & 47, `join_Ω` in Fig. 46, and collapse $\Omega \searrow \Omega'$ in Fig. 48) are not yet formalized.
- **Required Fix**:
  - If Theorem 5.1 (`Join-Collapse-Le`) is part of the target theorem suite, add `LeanDev/LLBCSharp/Join.lean` formalizing Figures 45–48.

---

## Group 2: Theorems That Need to Be Established

Once Group 1 is addressed, the following lemmas and theorems from [`pdf/2404.02680.pdf`](../pdf/2404.02680.pdf) need to be mechanized to complete the paper's metatheory.

### 2.1 Appendix C: Forward Simulation of `LLBC+` Across $\Omega_l \le \Omega_r$

In [`lean-dev/LeanDev/LLBCSharp/Simulation.lean`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean), currently only concrete stability (`stepEvalStmt_llbcPlus_iff_llbc`) and `StateRel.absPerm` simulation (`EvalOp.of_perm_absVals`, `EvalRval.of_perm_absVals`) are proved. The full Appendix C simulation requires:

1. **Lemma C.1 (`Rvalue-Preserves-LLBC+-Rel`, p. 61)**:
   - For any $\Omega_l \le \Omega_r$:
     - If $\Omega_r \vdash_{\text{llbc}^+} op \Downarrow (v_r, \Omega'_r)$, there exist $v_l, \Omega'_l$ such that $\Omega_l \vdash_{\text{llbc}^+} op \Downarrow (v_l, \Omega'_l)$ and $(v_l, \Omega'_l) \le (v_r, \Omega'_r)$ (`ValStateRel v_l Ω'_l v_r Ω'_r`).
     - If $\Omega_r \vdash_{\text{llbc}^+} rv \Downarrow (v_r, \Omega'_r)$, there exist $v_l, \Omega'_l$ such that $\Omega_l \vdash_{\text{llbc}^+} rv \Downarrow (v_l, \Omega'_l)$ and $(v_l, \Omega'_l) \le (v_r, \Omega'_r)$.
2. **Lemma C.2 (`Assign-Preserves-LLBC+-Rel`, p. 65)**:
   - If $(v_l, \Omega_l) \le (v_r, \Omega_r)$ and $\Omega_r$ resolves $p \Rightarrow^{\text{mut}} h_r$ with $\Omega_r(h_r) = v_{p,r}$ having no outer loans, updates $h_r \leftarrow v_r$, and binds $\_u \mapsto v_{p,r}$ to yield $\Omega'_r$, then $\Omega_l$ resolves $p \Rightarrow^{\text{mut}} h_l$, updates $h_l \leftarrow v_l$, and binds $\_u \mapsto v_{p,l}$ to yield $\Omega'_l$ with $\Omega'_l \le \Omega'_r$.
3. **Lemma C.3 (`Reorg-Preserves-LLBC+-Rel`, p. 66)**:
   - If $\Omega_l \le \Omega_r$ and $\Omega_r \hookrightarrow_{\text{llbc}^+} \Omega'_r$, there exists $\Omega'_l$ such that $\Omega_l \hookrightarrow_{\text{llbc}^+}^* \Omega'_l$ and $\Omega'_l \le \Omega'_r$.
   - *Key cases*: `Reorg-End-MutBorrow`, `Reorg-End-SharedReservedBorrow`, `Reorg-End-SharedLoan`, `Reorg-Activate-Reserved`, `Reorg-SymbolicPair` (`expandPair`), and `Reorg-End-Abstraction` (`endAbstraction`).
4. **Theorem C.4 (`Eval-Preserves-LLBC+-Rel`, p. 71)**:
   - If $\Omega_l \le \Omega_r$ and `StepEvalStmt .llbcPlus prog n Ω_r s res_r`, then:
     - If `res_r = .done r Ω'_r`, then either $\Omega_l$ panics (`StepEvalStmt .llbcPlus prog n Ω_l s (.done .panic Ω'_l)`) or terminates with the same outcome `r` (`StepEvalStmt .llbcPlus prog n Ω_l s (.done r Ω'_l)`) with $\Omega'_l \le \Omega'_r$.
     - If `res_r = .div`, then either $\Omega_l$ panics or `StepEvalStmt .llbcPlus prog n Ω_l s .div`.

---

### 2.2 Appendix D & Section 4: Framing, Modular Calls, and Theorems 4.1 & 4.2

1. **Lemma D.1 (`Le-Subst`, p. 72)**:
   - Preservation of $\Omega_l \le \Omega_r$ under loan substitutions $[\ell_1/\ell_0]$, symbolic value substitutions $[v/\sigma]$, and variable renamings.
2. **Lemma D.2 (`Eval-Subst-LLBC+`, p. 72)**:
   - Preservation of `StepEvalStmt .llbcPlus` under fresh identifier/variable renamings and concrete instantiations $[v/\sigma]$.
3. **Lemma D.3 (`Frame-Rel`, p. 72)**:
   - If $\Omega_0 \le \Omega_1$ and `Framable Ω_f Ω₀` (with fresh IDs in $\Omega_1$ disjoint from $\Omega_f$), then $\Omega_0 \cup \Omega_f \le \Omega_1 \cup \Omega_f$.
4. **Lemma D.4 (`Frame-Eval-LLBC+`, p. 72)**:
   - If `StepEvalStmt .llbcPlus prog n Ω₀ s (.done r Ω₁)` and `Framable Ω_f Ω₀`, then `StepEvalStmt .llbcPlus prog n (Ω₀ ∪ Ω_f) s (.done r (Ω₁ ∪ Ω_f))`.
5. **Lemmas D.6 & D.7 (`Frame Body - Value` and `Frame Body`, pp. 76–77)**:
   - Connecting the caller's argument values $\vec{v}$ and `InstSig` abstractions with the callee's `InitSym` state $\Omega_0^\#$ and `FinalSym` state $\Omega_1^\#$ via `ToAbs`, `MergeAbs`, and `StateRel`.
6. **Theorem 4.1 / Lemma D.5 (`Soundness of LLBC# Borrow-Checking`, pp. 21 & 73)**:
   - If $(\forall fd \in prog,\ \text{BorrowChecks}\ prog\ fd)$, $\Omega \le \Omega^\#$ (with $\Omega$ concrete), and `SymEvalStmt prog Ω# s S#`, then for every step index $n$, there exists `res` such that `StepEvalStmt .llbc prog n Ω s res`, and whenever `res = .done r Ω'`, either `r = .panic` or there exists `(r, Ω'#) ∈ S#` with $\Omega' \le \Omega'^\#$.
7. **Theorem 4.2 (`Backward Simulation Between PL and LLBC for Borrow-Checked Functions`, p. 22)**:
   - Combine Theorem 4.1 with [`backward_simulation_pl_to_llbc`](../lean-dev/LeanDev.lean#L80-L90) and [`bisimulation_llbc_pl`](../lean-dev/LeanDev.lean#L95-L106) so that for any program $prog$ satisfying $\forall fd \in prog,\ \text{BorrowChecks}\ prog\ fd$, concrete `LLBC` safety (`∃ res_llbc, LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc`) is **derived automatically** from `BorrowChecks` rather than assumed as an external hypothesis.

---

### 2.3 Appendix E & Section 5: Soundness of Join and Collapse (Theorem 5.1)

If Section 5 is included in the formalization goals:
1. **Lemma E.1 (`Join-Val-ToAbs`, p. 84)** & **Lemma E.2 (`Join-Val-Le`, p. 86)**: Soundness of value join `join_v` with respect to `ToAbs` and $\le$.
2. **Lemma E.3 (`Join-Env-Le`, p. 89)**: Soundness of environment join `join_Ω` into marked states.
3. **Lemma E.4 (`Collapse-Marked`, p. 90)** & **Theorem 5.1 (`Join-Collapse-Le`, p. 25)**: If $\text{join}_\Omega\ \Omega_0\ \Omega_1 = \Omega_2$ and $\Omega_2 \searrow \Omega_3$, then $\Omega_0 \le \Omega_3$ and $\Omega_1 \le \Omega_3$.

---

## Group 3: Weakening of Potentially Too-Strong Side-Conditions

The following side-conditions and structural constraints in [`lean-dev/`](../lean-dev) are stronger than those in [`pdf/2404.02680.pdf`](../pdf/2404.02680.pdf), [`pdf/rules.tex`](../pdf/rules.tex), and [`src/`](../src). While they did not block the proof of Theorem 3.1 ($\text{LLBC} \to \text{PL}$), weakening them brings the formalization into closer 1-to-1 correspondence with the paper.

### 3.1Strengthened Side-Conditions in `LLBC.StateRel` (`HLPL+` Refinement, Figure 24)

- **Location**: [`lean-dev/LeanDev/LLBC/Semantics.lean`](../lean-dev/LeanDev/LLBC/Semantics.lean#L696-L738).
- **Details**:
  1. **`StateRel.mutBorrowToPtr` (lines 699–710 vs. `Le-MutBorrow-To-Ptr` in Fig. 24)**:
     - Adds `hnotInShr : h_loan.insideSharedValue = Bool.false` and `hsize : v.sizeof = τ.sizeof`, which are not premises of `Le-MutBorrow-To-Ptr` in Figure 24.
  2. **`StateRel.mergeLocs` (lines 723–729 vs. `Le-Merge-Locs` in Fig. 24)**:
     - Figure 24 only requires $\forall v',\ \text{loc}\ \ell'\ v' \notin \Omega[\text{loc}\ \ell\ v]$.
     - `LeanDev` requires `hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ` and `hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ'` (forbidding both $\ell$ and $\ell'$ from appearing in any loan, borrow, or location outside the merged site).
  3. **`StateRel.removeAnon` (lines 714–718 vs. `Le-RemoveAnon` in Fig. 24)**:
     - Requires `hv : v.isHLPL = Bool.true` and `hnoLoc : v.containsLoc = Bool.false` (additionally forbidding `ptr ℓ`), whereas Figure 24 states `no borrow, loan ∈ v`.
- **Recommendation**: Weaken `removeAnon` and `mergeLocs` to their exact Figure 24 conditions (or derive the stronger conditions from state well-formedness where needed in `HLPLPlusPreservation.lean`).

---

### 3.2 Extra `Reorg.sharedLoanToLoc` Rule in `HLPL+`

- **Location**: [`lean-dev/LeanDev/LLBC/Semantics.lean`](../lean-dev/LeanDev/LLBC/Semantics.lean#L335-L342).
- **Details**:
  - `Reorg.sharedLoanToLoc` allows $\Omega[h \leftarrow \text{loan}^s\ \ell\ v] \hookrightarrow_{\text{hlpl}^+} \Omega[h \leftarrow \text{loc}\ \ell\ v]$ in `.hlplPlus` mode when $\text{borrow}^{s,r}\ \ell \notin \Omega$.
  - This constructor is not present in Figure 23 of [`pdf/2404.02680.pdf`](../pdf/2404.02680.pdf).
- **Recommendation**: Check whether `Reorg.sharedLoanToLoc` can be eliminated in [`HLPLPlusPreservation.lean`](../lean-dev/LeanDev/Simulations/HLPLPlusPreservation.lean) by using `StateRel.sharedLoanToLoc` (`Le-SharedLoan-To-Loc`) on the refinement relation instead of stepping `Ω_l` via `Reorg`.

---

### 3.3 Explicit Type Annotations and `sizeof` Side-Conditions in `LLBC` / `HLPL` / `LLBCSharp` Operational Rules

- **Location**:
  - [`lean-dev/LeanDev/LLBC/Holes.lean`](../lean-dev/LeanDev/LLBC/Holes.lean#L245) (`ResolvePlace.projPairSnd`, `ReadPlace.mk`)
  - [`lean-dev/LeanDev/LLBC/Semantics.lean`](../lean-dev/LeanDev/LLBC/Semantics.lean#L183) (`EvalOp.move`, `EvalRval.mutBorrow`, `Reorg.endMutBorrow`, `Reorg.activateReserved`, `StepEvalStmt.assign`, `PassArgs.cons`, `DropVars.cons`, `PopReturn.mk`)
  - [`lean-dev/LeanDev/LLBCSharp/Holes.lean`](../lean-dev/LeanDev/LLBCSharp/Holes.lean#L270) and [`lean-dev/LeanDev/LLBCSharp/Semantics.lean`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L173)
- **Details**:
  - Neither [`pdf/rules.tex`](../pdf/rules.tex) nor [`src/llbc/`](../src/llbc) attaches static types `τ` to places (`Place.var x τ`), bottom (`.bot τ`), mutable loans (`.loanMut ℓ τ`), or sum injections (`.left v τ₁`, `.right v τ₀`), nor do they check `v.sizeof = τ.sizeof` or `v₀.sizeof = p.ty.fstSize` during `LLBC` place resolution, moves, borrows, or reorganizations.
  - In [`pdf/2404.02680.pdf`](../pdf/2404.02680.pdf) (Appendix B, p. 50), type-size agreement is an invariant of well-typed programs used only when translating projections and writes to cell offsets in `PL`.
- **Recommendation**: Either factor the `sizeof` equality checks out of the operational rules into a `TypedState` / `SizedState` invariant preserved by evaluation, or prove an erasure theorem showing that for well-typed states the `sizeof` side-conditions are automatically satisfied and never restrict operational steps.

---

### 3.4 Synthetic `Rval.rawPtr` Compilation Pass (`compileToHLPLStmt`)

- **Location**: [`lean-dev/LeanDev/LLBC/Compilation.lean`](../lean-dev/LeanDev/LLBC/Compilation.lean#L21-L27) and [`lean-dev/LeanDev/LLBC/Syntax.lean`](../lean-dev/LeanDev/LLBC/Syntax.lean#L174).
- **Details**:
  - In `lean-dev`, `Rval` has a 7th constructor `.rawPtr p`, and `compileToHLPLRval` rewrites `.mutBorrow p`, `.sharedBorrow p`, and `.reservedBorrow p` into `.rawPtr p`.
  - In [`pdf/2404.02680.pdf`](../pdf/2404.02680.pdf) (Figure 22, rule `E-Pointer`), `HLPL` and `LLBC` share the exact same `Rval` syntax (`&mut p`, `&p`, `&reserved p`) without a syntactic compilation pass between `LLBC` and `HLPL`.
- **Recommendation**: Low priority, as `PL.compileRval` maps all borrow/pointer rvalues to the same `PL.Rval.addrOf p` anyway; alternatively, allow `EvalRval.rawPtr` in `.hlpl` / `.hlplPlus` to directly match `.mutBorrow p`, `.sharedBorrow p`, and `.reservedBorrow p`.

---

### 3.5 Minor Premise Differences in `ResolvePlaceIn.sharedLoan` and `LLBCSharp.Reorg.activateReserved`

- **Location**:
  - [`lean-dev/LeanDev/LLBC/Holes.lean`](../lean-dev/LeanDev/LLBC/Holes.lean#L281-L285) (`ResolvePlaceIn.sharedLoan`)
  - [`lean-dev/LeanDev/LLBCSharp/Semantics.lean`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L343-L356) (`Reorg.activateReserved`)
- **Details**:
  1. `ResolvePlaceIn.sharedLoan` uses `ResolvePlaceIn` ($\rightarrow^{\text{imm}}$) as its premise (matching `R-SharedLoan` in Figure 19 of `2404.02680.pdf`), whereas [`pdf/rules.tex`](../pdf/rules.tex#L217) (`P-SharedLoan`) and [`src/llbc/interp/places.rs`](../src/llbc/interp/places.rs#L42-L50) use `ResolvePlace` ($\Rightarrow^{\text{imm}}$, unwrapping at most one shared loan per step). Note that [`State.WF.resolvePlaceIn_unwraps_at_most_one_loanShr`](../lean-dev/LeanDev/LLBC/Validity.lean#L2826) already proves the two are equivalent on valid `LLBC` states.
  2. `LLBCSharp.Reorg.activateReserved` checks both `hloanNotAbs : h_loan.insideAbs = Bool.false` and `hborNotAbs : h_borrow.insideAbs = Bool.false`, whereas Figure 18 / [`pdf/rules.tex`](../pdf/rules.tex#L486) only states that the hole of the shared loan is not inside a shared value or a region abstraction (though reserved borrows never appear inside region abstractions in reachable states).

---

## Roadmap for Fixing and Completing the Formalization

```mermaid
flowchart TD
    P1["Phase 1: Fix Blocking Definitions (Group 1)\n1.1 Remove unsound expandBool*/Sum*/Borrow* from LLBCSharp.Reorg\n1.2 Generalize SymEvalStmt.loop to multi-branch SymEvalLoopCont\n1.3 Add call-site α-renaming or call stack for E-Call\n1.4 Define Framable & fix FinalSym freshness"]
    P2["Phase 2: Prove Appendix C (Group 2.1)\n2.1.1 Lemma C.1 (EvalOp / EvalRval preserve ≤)\n2.1.2 Lemma C.2 (Assign preserves ≤)\n2.1.3 Lemma C.3 (Reorg .llbcPlus preserves ≤)\n2.1.4 Theorem C.4 (StepEvalStmt .llbcPlus preserves ≤)"]
    P3["Phase 3: Prove Appendix D & Theorems 4.1–4.2 (Group 2.2)\n2.2.1 Lemmas D.1–D.2 (Substitution for ≤ and LLBC+)\n2.2.2 Lemmas D.3–D.4 (Framing for ≤ and LLBC+)\n2.2.3 Lemmas D.6–D.7 (Signature framing across ToAbs / MergeAbs)\n2.2.4 Theorem 4.1 (Soundness of BorrowChecks)\n2.2.5 Theorem 4.2 (Unconditional PL → LLBC backward simulation)"]
    P4["Phase 4: Side-Condition Weakening & Optional Section 5 (Groups 2.3 & 3)\n3.1–3.5 Weaken HLPL+ StateRel & sizeof side-conditions\n1.5 & 2.3 Formalize Join / Collapse & prove Theorem 5.1"]

    P1 --> P2 --> P3 --> P4
```

### Phase 1: Fix Blocking Definitions in `LLBCSharp` and `LLBC` (Group 1)
1. **Clean up `LLBCSharp.Reorg`** ([`LeanDev/LLBCSharp/Semantics.lean`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L368-L416)): Delete `expandSumLeft`, `expandSumRight`, `expandBoolTrue`, `expandBoolFalse`, `expandMutBorrow`, and `expandSharedBorrow`, and update [`LeanDev/LLBCSharp/Simulation.lean`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean).
2. **Generalize `SymEvalStmt` loops** ([`LeanDev/LLBCSharp/Semantics.lean`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1016-L1046)): Replace singleton-outcome loop constructors with `SymEvalStmt.loop` + `SymEvalLoopCont`, and update `StepEvalStmt.to_symEvalStmt` and `SymEvalStmt.to_stepEvalStmt_of_isConcrete` in [`LeanDev/LLBCSharp/Simulation.lean`](../lean-dev/LeanDev/LLBCSharp/Simulation.lean#L905-L1105).
3. **Add `Framable` and update `FinalSym` / `BorrowChecks`** ([`LeanDev/LLBCSharp/Refinement.lean`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean), [`LeanDev/LLBCSharp/Semantics.lean`](../lean-dev/LeanDev/LLBCSharp/Semantics.lean#L1123-L1150)).
4. **Add call-site $\alpha$-renaming or stack shadowing for `E-Call`** across `LLBC`, `PL`, and `LLBCSharp` so recursive calls and overlapping caller/callee local variable names are supported.

### Phase 2: Prove Appendix C (`LLBC+` Forward Simulation Over $\le$, Group 2.1)
1. Create `LeanDev/LLBCSharp/LLBCPlusPreservation.lean` (mirroring the structure of [`LeanDev/Simulations/HLPLPlusPreservation.lean`](../lean-dev/LeanDev/Simulations/HLPLPlusPreservation.lean)).
2. Prove hole/lookup/update transfer lemmas across each constructor of [`LLBCSharp.StateRel`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L138-L344) (leveraging the existing `StateRel.absPerm` infrastructure in [`Refinement.lean`](../lean-dev/LeanDev/LLBCSharp/Refinement.lean#L454-L553)).
3. Prove **Lemma C.1** (`EvalOp` and `EvalRval` simulation), **Lemma C.2** (`assign` simulation), **Lemma C.3** (`Reorg .llbcPlus` simulation), and **Theorem C.4** (`StepEvalStmt .llbcPlus` simulation).

### Phase 3: Prove Appendix D and Establish Theorems 4.1 & 4.2 (Group 2.2)
1. Create `LeanDev/LLBCSharp/Framing.lean` and prove **Lemmas D.1–D.4** (substitution and frame rules for `StateRel` and `StepEvalStmt .llbcPlus`).
2. Prove **Lemmas D.6–D.7** (`Frame Body - Value` and `Frame Body`), connecting `InitSym`, `FinalSym`, and `InstSig`.
3. Prove **Theorem 4.1 (Lemma D.5)** by induction on the fuel $n$ and the `SymEvalStmt` derivation, using Theorem C.4 for `E-Reorg`, Lemma D.2 for `ifSymbolic` / `matchSymbolic`, and Lemmas D.4 + D.7 + the outer induction hypothesis at fuel $n - 1$ for `callSymbolic`.
4. Prove **Theorem 4.2** in [`LeanDev.lean`](../lean-dev/LeanDev.lean) by discharging the concrete `LLBC` safety hypothesis of [`backward_simulation_pl_to_llbc`](../lean-dev/LeanDev.lean#L80-L90) and [`diverges_bisim_llbc_pl`](../lean-dev/LeanDev.lean#L147-L160) using Theorem 4.1 and [`Translation.lean`](../lean-dev/LeanDev/LLBCSharp/Translation.lean).

### Phase 4: Side-Condition Weakening & Optional Section 5 (Groups 2.3 & 3)
1. Weaken the extra premises in `LLBC.StateRel` (`mutBorrowToPtr`, `mergeLocs`, `removeAnon`) and remove `Reorg.sharedLoanToLoc` if no longer needed.
2. (Optional, if Section 5 is in scope) Formalize `join_v`, `join_Ω`, and $\searrow$ in `LeanDev/LLBCSharp/Join.lean` and prove Lemmas E.1–E.4 and **Theorem 5.1 (`Join-Collapse-Le`)**.
