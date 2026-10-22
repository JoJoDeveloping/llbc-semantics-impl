# From Concrete to Symbolic LLBC: How the Symbolic Borrow Checker Works

This document provides a deep dive into the **symbolic borrow checker** ($\text{LLBC}^\sharp$) introduced in **"Sound Borrow-Checking for Rust via Symbolic Semantics"** (Ho, Fromherz, Protzenko, ICFP 2024 / [arXiv:2404.02680](https://arxiv.org/abs/2404.02680)), and details the exact generalizations required to lift the **concrete operational semantics** ($\text{LLBC}$) into a **static, modular, sound borrow checker** ($\text{LLBC}^\sharp$).

---

## 1. Repository Map & Big-Picture Architecture

This workspace contains both sides of the formalization and implementation:

| Component | Location | Role |
|---|---|---|
| **Concrete $\text{LLBC}$ Formal Rules** | [pdf/rules.tex](../pdf/rules.tex) ([pdf/rules.pdf](../pdf/rules.pdf)) | LaTeX inference rules for concrete $\text{LLBC}$ (syntax, holes, place resolution, rvalues, reorganizations, statements, loops). |
| **Concrete $\text{LLBC}$ Reference Interpreter** | [src/llbc/](../src/llbc/mod.rs) | Executable Rust reference interpreter for concrete $\text{LLBC}$ with explicit reorganization commands. |
| **Lean 4 Mechanization ($\text{LLBC} \to \text{HLPL}^+ \to \text{HLPL}$)** | [lean-dev/LeanDev/LLBC/](../lean-dev/LeanDev/LLBC/Semantics.lean), [lean-dev/LeanDev/Simulations/](../lean-dev/LeanDev/Simulations/LLBCToHLPLPlus.lean) | Mechanized unified syntax/semantics for $\text{LLBC}$, $\text{HLPL}$, and hybrid $\text{HLPL}^+$, plus the forward simulation proof. |
| **Symbolic $\text{LLBC}^\sharp$ Borrow Checker (Aeneas)** | [supplementary/aeneas/compiler/](../supplementary/aeneas/compiler/Interpreter.ml) | Full OCaml implementation of the symbolic execution engine, region abstractions, projectors, merges, joins, and loop fixed points. |

### The Paper's Three-Stage Soundness Chain

The paper proves that symbolic execution in $\text{LLBC}^\sharp$ is a **sound static borrow checker** for a CompCert-style low-level pointer-and-heap language ($\text{PL}$) via a chain of forward simulations:

$$\text{PL} \;\longleftrightarrow\; \text{HLPL} \;\longleftarrow\; \text{HLPL}^+ \;\longleftarrow\; \text{LLBC} \;\longleftarrow\; \text{LLBC}^+ \;\longleftarrow\; \text{LLBC}^\sharp$$

1. **Low-Level to High-Level Pointers ($\text{PL} \leftrightarrow \text{HLPL}$)**: $\text{PL}$ uses raw memory blocks/addresses; $\text{HLPL}$ replaces addresses with abstract location/pointer pairs $(\mathsf{loc}\ \ell\ v,\ \mathsf{ptr}\ \ell)$.
2. **Concrete Borrow Calculus ($\text{LLBC} \to \text{HLPL}$ via $\text{HLPL}^+$)**: Concrete $\text{LLBC}$ replaces raw pointers with **structured loans and borrows** ($\mathsf{loan}^m\ \ell$, $\mathsf{borrow}^m\ \ell\ v$, $\mathsf{loan}^s\ \ell\ v$, $\mathsf{borrow}^s\ \ell$, $\mathsf{borrow}^r\ \ell$). Any borrow-rule violation causes concrete $\text{LLBC}$ to **get stuck**.
3. **Symbolic Borrow Calculus ($\text{LLBC}^\sharp \to \text{LLBC}$ via $\text{LLBC}^+$)**: Symbolic $\text{LLBC}^\sharp$ abstracts concrete values into **symbolic values** ($\sigma$) and abstracts parts of the borrow graph into **region abstractions** ($A(\rho)$). If a program does not get stuck in $\text{LLBC}^\sharp$, it cannot get stuck in concrete $\text{LLBC}$ for *any* valid runtime inputs, and therefore executes safely in $\text{PL}$.

---

## 2. Baseline: How Concrete $\text{LLBC}$ Dynamically Borrow-Checks a Single Execution

Before generalizing to $\text{LLBC}^\sharp$, recall how concrete $\text{LLBC}$ ([pdf/rules.tex](../pdf/rules.tex), [lean-dev/LeanDev/LLBC/Syntax.lean](../lean-dev/LeanDev/LLBC/Syntax.lean)) enforces Rust's ownership and aliasing discipline on a single concrete execution:

1. **Tree-Structured Values with Explicit Loans & Borrows**:
   $$v ::= \mathsf{true} \mid \mathsf{false} \mid () \mid n \mid \mathsf{Left}\ v \mid \mathsf{Right}\ v \mid (v_0, v_1) \mid \bot \mid \mathsf{loan}^m\ \ell \mid \mathsf{borrow}^m\ \ell\ v \mid \mathsf{loan}^s\ \ell\ v \mid \mathsf{borrow}^s\ \ell \mid \mathsf{borrow}^r\ \ell$$
   - **Mutable borrow (`E-MutBorrow`)**: Evaluating `&mut p` resolves $p \xRightarrow{\mathsf{mut}} h$, checks $\bot, \mathsf{loan}^{s,m}, \mathsf{borrow}^r \notin \Omega(h) = v$, replaces hole $h$ with $\mathsf{loan}^m\ \ell$ ($\Omega[h \leftarrow \mathsf{loan}^m\ \ell]$), and returns $\mathsf{borrow}^m\ \ell\ v$. Ownership of $v$ literally moves *inside* the mutable borrow until the borrow ends.
   - **Shared borrow (`E-SharedBorrow`)**: Evaluating `&p` resolves $p \xRightarrow{\mathsf{imm}} h$, checks $\bot, \mathsf{loan}^m, \mathsf{borrow}^r \notin \Omega(h) = v$, wraps $v$ in $\mathsf{loan}^s\ \ell\ v$ (or reuses an existing outer $\mathsf{loan}^s\ \ell$), and returns $\mathsf{borrow}^s\ \ell$.
   - **Two-phase reserved borrow (`E-ReservedBorrow`)**: Evaluating `&reserved p` requires $\mathsf{mut}$ access at $p$, wraps $v$ in $\mathsf{loan}^s\ \ell\ v$, and returns $\mathsf{borrow}^r\ \ell$.
2. **Access Capabilities ($k \in \{\mathsf{imm}, \mathsf{mut}, \mathsf{mov}\}$)**:
   - Place resolution $\Omega \vdash p \xRightarrow{k} h$ ([pdf/rules.tex](../pdf/rules.tex#L198-L265), [Holes.lean](../lean-dev/LeanDev/LLBC/Holes.lean)) enforces that:
     - Shared loans ($\mathsf{loan}^s\ \ell\ v$) and shared borrows (`*p` on $\mathsf{borrow}^s\ \ell$) can only be traversed when $k = \mathsf{imm}$ (`P-SharedLoan`, `P-Deref-SharedBorrow`).
     - Mutable borrows (`*p` on $\mathsf{borrow}^m\ \ell\ v$) can be traversed for $k \in \{\mathsf{imm}, \mathsf{mut}\}$, **never** $k = \mathsf{mov}$ (`P-Deref-MutBorrow`: you cannot move out of a dereferenced mutable borrow without overwriting).
     - Mutable loans ($\mathsf{loan}^m\ \ell$), reserved borrows ($\mathsf{borrow}^r\ \ell$), and $\bot$ cannot be traversed at all.
3. **Destructive Moves and Ghost/Anonymous Retentions**:
   - `E-Move` requires $p \xRightarrow{\mathsf{mov}} h$ and $\bot, \mathsf{loan}^{s,m}, \mathsf{borrow}^r \notin v$, leaving $\bot$ at $h$.
   - `E-Assign` ($p := rv$) evaluates $rv \Downarrow (v, \Omega')$, resolves $p \xRightarrow{\mathsf{mut}} h$, requires the overwritten value $v_p = \Omega'(h)$ to have **no outer loans** ($\mathsf{loan}^{s,m}$ not nested inside a $\mathsf{borrow}^m$), updates $h \leftarrow v$, and saves the overwritten value in a fresh **anonymous variable** $\_u \mapsto v_p$ so any active borrows *inside* $v_p$ remain in the state until ended.
4. **Non-Deterministic Reorganization ($\Omega \hookrightarrow \Omega'$, `E-Reorg`)**:
   - Before any statement (`E-Reorg`), the state can non-deterministically reorganize ([pdf/rules.tex](../pdf/rules.tex#L458-L503)):
     - `Reorg-End-MutBorrow`: $\Omega[\mathsf{loan}^m\ \ell,\ \mathsf{borrow}^m\ \ell\ v] \hookrightarrow \Omega[v,\ \bot]$ (when the borrow hole is not inside a borrowed value and $\mathsf{loan}^{s,m}, \mathsf{borrow}^r \notin v$).
     - `Reorg-End-SharedReservedBorrow`: $\Omega[\mathsf{borrow}^{s,r}\ \ell] \hookrightarrow \Omega[\bot]$ (when not inside a borrowed value).
     - `Reorg-End-SharedLoan`: $\Omega[\mathsf{loan}^s\ \ell\ v] \hookrightarrow \Omega[v]$ (when no $\mathsf{borrow}^{s,r}\ \ell$ remains anywhere in $\Omega$).
     - `Reorg-Activate-Reserved`: $\Omega[\mathsf{loan}^s\ \ell\ v,\ \mathsf{borrow}^r\ \ell] \hookrightarrow \Omega[\mathsf{loan}^m\ \ell,\ \mathsf{borrow}^m\ \ell\ v]$ (when all other shared borrows of $\ell$ have ended, the loan hole is not inside a shared value, and $\mathsf{loan}^{s,m}, \mathsf{borrow}^r \notin v$).

---

## 3. Why Concrete $\text{LLBC}$ Cannot Be Used Directly as a Static Borrow Checker

While concrete $\text{LLBC}$ dynamically catches borrow errors on a single concrete trace, turning it into a **static, modular borrow checker** requires overcoming four fundamental limitations:

1. **Unknown Runtime Values**: Static checking must verify a function for *all* possible runtime arguments and intermediate values (integers, booleans, enums, references) without executing concrete values.
2. **Modularity Across Function Calls**: In concrete $\text{LLBC}$, a function call inlines and executes the callee's body (`eval_transparent_function_call_concrete` in [InterpreterStatements.ml](../supplementary/aeneas/compiler/InterpreterStatements.ml#L1257-L1347)). A static borrow checker must check each function **modularly** using only callee **signatures** and lifetime constraints (e.g., `fn choose<'a>(b: bool, x: &'a mut i32, y: &'a mut i32) -> &'a mut i32`), where the exact aliasing between inputs and outputs is hidden behind lifetimes.
3. **Path Sensitivity & Non-Determinism**: Concrete $\text{LLBC}$ takes a single branch at `if`/`match` and relies on angelic non-determinism in `E-Reorg` to pick which borrows to end and when. A static checker must explore *all* feasible control-flow paths and replace non-deterministic `E-Reorg` with a **deterministic, demand-driven reorganization and lazy expansion algorithm**.
4. **Unbounded Loops**: Concrete $\text{LLBC}$ unrolls `loop s` step-by-step (`E-Loop-Continue-Inner`). When a loop reborrows references across iterations (e.g., traversing a linked list via `cur = &mut (*cur).next`), unrolling creates an unbounded chain of loans and borrows. Static checking requires **abstract interpretation (environment joins and fixed points)** to summarize arbitrary loop iterations in finite time.

---

## 4. The 7 Generalizations from Concrete ($\text{LLBC}$) to Symbolic ($\text{LLBC}^\sharp$)

To go from concrete $\text{LLBC}$ to symbolic $\text{LLBC}^\sharp$, the paper introduces seven interconnected generalizations.

```mermaid
flowchart TD
    subgraph Concrete["Concrete Semantics (LLBC)"]
        CV["Concrete Values v\n(Literals, Pairs, Sums,\n⊥, Loans, Borrows)"]
        CS["Flat Environment\nState Ω\n(id ⇀ v)"]
        CR["Non-Deterministic\nReorganization\n(Ω ↪ Ω' via E-Reorg)"]
        CC["Inlined Function Calls\n& Unrolled Loops\n(E-Step-Call,\nE-Loop-Continue)"]
    end

    subgraph Symbolic["Symbolic Borrow Checker (LLBC#)"]
        SV["1. Symbolic Values\nσ : τ\n(Region-typed;\nlazy expansion)"]
        RA["2. Region Abstractions\nA(ρ) &\nAbstraction Values\n(avalue)"]
        PR["3. Borrow & Loan\nProjectors\n(proj_b, proj_l\nover signatures)"]
        DR["4. Demand-Driven\nReorg &\nReorg-End-Abs\n(Lazy σ-expansion +\nending abstractions)"]
        MC["5. Modular Calls\n(E-Call-Symbolic)\n& Top-Level\nborrow_checks"]
        LP["6. Loop Joins,\nProjection Markers\n(|·|, ⋮·⋮) &\nCollapse (↘)"]
        MT["7. Hybrid LLBC+ &\nRefinement Ω ≤ Ω#\n(Le-ToSymbolic,\nLe-ToAbs,\nLe-MergeAbs)"]
    end

    CV -->|"Generalize\nvalues"| SV
    CS -->|"Generalize\nstate"| RA
    RA -->|"Populate via\nsignatures"| PR
    CR -->|"Make\nsyntax-directed"| DR
    CC -->|"Abstract\ncalls"| MC
    CC -->|"Fixed points\nfor loops"| LP
    Concrete -.->|"Soundness\nSimulation"| MT
    Symbolic -.->|"Soundness\nSimulation"| MT
```

---

### Generalization 1: Extending Values with Region-Typed Symbolic Values ($\sigma : \tau$)

In concrete $\text{LLBC}$, runtime values have no region annotations and all scalars/ADTs are concrete. In $\text{LLBC}^\sharp$ ([Values.ml](../supplementary/aeneas/compiler/Values.ml#L62-L82)):

$$v^\sharp ::= \dots \mid \sigma$$

#### What is a Region $r$ in a Type $\tau$? (And is it a Set of Loans?)
**No — unlike Rust's NLL/Polonius, a region $r$ in a type $\tau$ is *not* a set of loans.**
In $\text{LLBC}^\sharp$, there is a clean separation between **region identifiers ($r$)** in types, **region sets ($\rho$)** owned by an abstraction, and **loans/borrows ($\ell$)** stored inside values and abstractions:

1. **A Region $r \in \mathsf{RegionVar}$ in a Type (`rty`) is an Abstract Lifetime Identifier (Tag)**:
   - Region-annotated types (`rty` in [TypesUtils.ml](../supplementary/aeneas/compiler/TypesUtils.ml#L52-L67)) have the grammar:
     $$\tau ::= \mathsf{bool} \mid \mathsf{int} \mid (\tau_0, \tau_1) \mid \tau_0 + \tau_1 \mid \mathord{\&}^r\ \tau \mid \mathord{\&}^r\ \mathsf{mut}\ \tau$$
   - Here, $r$ (`RFVar r_id` or `RStatic`, instantiated from signature lifetime parameters `'a`, `'b`) is simply an **atomic name/label** attached to a reference type $\mathord{\&}^r\ \tau$ or $\mathord{\&}^r\ \mathsf{mut}\ \tau$. It does **not** hold a set of loans itself.
2. **How $r$ Connects Types to Loans and Borrows (via Region Abstractions $A(\rho)$)**:
   - Each **region abstraction** $A(\rho)$ in the environment $\Omega^\sharp$ owns a **set of region identifiers** $\rho = \{r_1, \dots, r_k\}$ (initially a single region or SCC of mutually-outliving regions from a function call, or a union $\rho_0 \cup \rho_1$ after merging two abstractions).
   - Every active region $r$ in $\Omega^\sharp$ is owned by **at most one** region abstraction $A(\rho)$ in $\Omega^\sharp$ ($r \in \rho$).
   - The region $r$ in a type $\tau$ acts as a **routing tag** for projectors ($\mathsf{proj}^b_\rho(v^\sharp : \tau)$ and $\mathsf{proj}^\ell_\rho(\sigma : \tau)$):
     - When projecting a value $v^\sharp : \tau$ into $A(\rho)$, the projector walks $v^\sharp$ and $\tau$ in parallel. At each reference $\mathord{\&}^r\ \mathsf{mut}\ \tau'$ (or $\mathord{\&}^r\ \tau'$), it checks **$r \in \rho$**: if true, the borrow at that position in $v^\sharp$ is captured into $A(\rho)$; if false ($r \notin \rho$), that borrow is ignored by $A(\rho)$.
     - Dually, when a symbolic value $\sigma : \mathord{\&}^r\ \mathsf{mut}\ \tau'$ is expanded into a fresh borrow $\mathsf{borrow}^m\ \ell\ \sigma'$, the unique abstraction $A(\rho)$ with $r \in \rho$ receives the matching loan $\mathsf{loan}^m\ \ell$.
3. **Contrast with NLL / Polonius ("Regions as Sets of Loans")**:
   - In **NLL / Polonius**, a region/origin `'a` *is* defined extensionally as a **set of loans** $\{\ell_1, \ell_2, \dots\}$, and outlives constraints `'a : 'b` are solved as subset constraints $\{\ell \in \text{'b}\} \subseteq \{\ell \in \text{'a}\}$.
   - In **$\text{LLBC}^\sharp$**, a region $r$ is just a **lifetime identifier**, while the **region abstraction $A(\rho)$** is the actual stateful container in $\Omega^\sharp$ that holds the **structured borrows (`ABorrow`)** and **loans (`ALoan`)** associated with $\rho$. Keeping $r$ as a type-level routing tag and $A(\rho)$ as a value-level container preserves the exact **tree structure** of nested borrows and tracks *which* symbolic value $\sigma_{\text{back}}$ must be given back to *which* loan $\mathsf{loan}^m\ \ell$ when lifetime $\rho$ ends.

#### How Symbolic Values Use Region-Annotated Types
- **Symbolic Values Carry Region-Annotated Types**: Every symbolic value $\sigma$ (`symbolic_value = { sv_id; sv_ty }`) carries a **type with regions** (`rty`), such as `(&'a mut i32, &'b i32)` or `Option<&'a mut T>`.
  - Why? Because even before $\sigma$ is inspected, its type $\tau$ tells the borrow checker which region identifiers ($r \in \mathsf{regions}(\tau)$) have borrows or loans hidden inside $\sigma$.
- **Implicit Borrow Projector in Regular Values**: When $\sigma$ appears in a regular environment binding $x \mapsto \sigma$, it represents the value *and any borrows* contained in $\sigma$ (an implicit borrow projector).
- **Ended Regions Inside Symbolic Values**: In concrete $\text{LLBC}$, a moved or ended subvalue is explicitly $\bot$. In $\text{LLBC}^\sharp$, if a region $r$ appearing in $\sigma$'s type $\tau$ has already ended ($r \in \Omega^\sharp.\mathsf{ended\_regions}$), then $\sigma$ logically contains $\bot$ at the $\mathord{\&}^r$ position (`bottom_in_value ctx.ended_regions v` in [InterpreterExpressions.ml](../supplementary/aeneas/compiler/InterpreterExpressions.ml#L58-L60)). Thus, moving, copying, or reading $\sigma$ is forbidden once any region $r$ in its type has ended.
- **Generalizing Rvalues and Operators** ([InterpreterExpressions.ml](../supplementary/aeneas/compiler/InterpreterExpressions.ml#L467-L651)):
  - **Unary/Binary Operators (`E-UnOp-Symbolic`, `E-BinOp-Symbolic`)**: Evaluating $-op$, $\lnot op$, $op_0 \oplus op_1$, or $op_0 \bowtie op_1$ reorganizes and evaluates the operands (checking they contain no $\bot$ or outer loans) and returns a **fresh symbolic value** $\sigma_{\text{res}}$ of the output type (`int` or `bool`), rather than requiring concrete integer/boolean literals.
  - **Copying (`Copy-Symbolic` / `copy_value`)**: A symbolic value $\sigma : \tau$ can be copied if $\tau$ is primitively copyable (`ty_is_copyable`). If $\tau$ contains shared borrows, $\sigma$ is eagerly expanded before copying (`expand_primitively_copyable_at_place` in [InterpreterExpressions.ml](../supplementary/aeneas/compiler/InterpreterExpressions.ml#L27-L47)) or expanded with a distinct shared borrow ID per copied occurrence.

---

### Generalization 2: Region Abstractions ($A(\rho)$) and Abstraction Values (`avalue`)

To abstract the unknown borrow graph across function calls and loop iterations, $\text{LLBC}^\sharp$ extends the state $\Omega^\sharp$ from a map of variables $id \rightharpoonup v$ to an ordered environment containing both variable bindings and **region abstractions** $A(\rho)\{\vec{av}\}$ ([Values.ml](../supplementary/aeneas/compiler/Values.ml#L815-L843)):

$$\Omega^\sharp ::= \varnothing \mid \Omega^\sharp,\ x \mapsto v^\sharp \mid \Omega^\sharp,\ \_u \mapsto v^\sharp \mid \Omega^\sharp,\ A_i(\rho)\{\vec{av}\}$$

#### What is a Region Abstraction $A(\rho)$?
A region abstraction $A(\rho)$ is a "black-box ownership bag" associated with a set of lifetimes/regions $\rho$:
1. **Consumed Borrows (`ABorrow` in [Values.ml](../supplementary/aeneas/compiler/Values.ml#L548-L718))**: Borrows from the caller environment that were passed *into* the abstraction (e.g., as arguments to a function call) and are held by $A(\rho)$ for the duration of lifetime $\rho$:
   - $\mathsf{borrow}^m\ \ell\ av$ (`AMutBorrow (pm, bid, child_av)`),
   - $\mathsf{borrow}^s\ \ell$ (`ASharedBorrow (pm, bid)`),
   - Projected shared reborrows (`AProjSharedBorrow asb`).
2. **Provided Loans (`ALoan` in [Values.ml](../supplementary/aeneas/compiler/Values.ml#L374-L537))**: Loans created by the abstraction whose corresponding borrows were handed *out* to the environment (e.g., returned by a function call):
   - $\mathsf{loan}^m\ \ell\ av$ (`AMutLoan (pm, lid, child_av)`),
   - $\mathsf{loan}^s\ \ell\ v\ av$ (`ASharedLoan (pm, lids, shared_val, child_av)`).
3. **Symbolic Projectors (`ASymbolic aproj` in [Values.ml](../supplementary/aeneas/compiler/Values.ml#L277-L339))**: Delayed borrow or loan projections over unexpanded symbolic values $\sigma$.
4. **Ignored Values (`AIgnored` / `_`)**: Placeholders for subvalues whose regions do not belong to $\rho$.

#### Why Region Abstractions Solve Modular Aliasing
Suppose we have `x -> loan^m l0` and `px -> borrow^m l0 0`, and we call `py = id<'a>(move px)` where `fn id<'a>(&'a mut i32) -> &'a mut i32`.
In $\text{LLBC}^\sharp$, after the call (and after expanding the returned symbolic value $\sigma_{\text{ret}}$ into $\mathsf{borrow}^m\ \ell_1\ \sigma_1$):
```text
x   -> loan^m l0
px  -> ⊥
A('a) { borrow^m l0 _, loan^m l1 _ }
py  -> borrow^m l1 σ1
```
Notice how $A(\text{'a})$ links $\ell_0$ and $\ell_1$ without needing to know what `id` did internally:
- As long as `py` ($\mathsf{borrow}^m\ \ell_1\ \sigma_1$) is in use, $A(\text{'a})$ still owns the active loan $\mathsf{loan}^m\ \ell_1$.
- Because $A(\text{'a})$ contains an active loan, **$A(\text{'a})$ cannot be ended**.
- Because $A(\text{'a})$ cannot be ended, the borrow $\mathsf{borrow}^m\ \ell_0$ inside $A(\text{'a})$ cannot be ended, so `x` ($\mathsf{loan}^m\ \ell_0$) remains locked!
- As soon as we want to access `x` again, the borrow checker must end $\mathsf{loan}^m\ \ell_0 \implies$ end $A(\text{'a}) \implies$ end $\mathsf{loan}^m\ \ell_1 \implies$ end `py` ($\mathsf{borrow}^m\ \ell_1\ \sigma_1$)!

#### Region Hierarchy & Outlives Constraints (`parents` and `ancestors_regions`)
When a function signature has multiple lifetimes with outlives constraints (e.g., `'b : 'a`, meaning `'b` outlives `'a`, either explicitly in `where 'b : 'a` or implicitly via a nested reference `&'a mut &'b mut T`), [RegionsHierarchy.ml](../supplementary/aeneas/compiler/RegionsHierarchy.ml#L43-L299):
1. Builds a dependency graph of lifetimes in the signature,
2. Computes **Strongly Connected Components (SCCs)** to group mutually outliving regions ($\text{'a} : \text{'b} \land \text{'b} : \text{'a}$) into a single **region group** $\rho_i$,
3. Records parent/ancestor relationships (`parents`, `ancestors_regions`): if `'b : 'a`, then $A(\text{'a})$ is a parent of $A(\text{'b})$, enforcing that the shorter-lived abstraction $A(\text{'a})$ must end before $A(\text{'b})$.

---

### Generalization 3: Borrow Projectors ($\mathsf{proj}^b_\rho$) and Loan Projectors ($\mathsf{proj}^\ell_\rho$)

How do values enter and leave a region abstraction $A(\rho)$ when they may be arbitrarily nested pairs, ADTs, or unexpanded symbolic values $\sigma$? $\text{LLBC}^\sharp$ introduces two dual **projector operators** ([InterpreterProjectors.ml](../supplementary/aeneas/compiler/InterpreterProjectors.ml)):

#### 1. Borrow Projector: $\mathsf{proj}^b_\rho(v^\sharp : \tau)$ (`apply_proj_borrows` in [InterpreterProjectors.ml](../supplementary/aeneas/compiler/InterpreterProjectors.ml#L94-L227))
Applied to an input value $v^\sharp$ of region-annotated type $\tau$ to extract the borrows belonging to region set $\rho$:
- **No Relevant Regions**: If $\mathsf{regions}(\tau) \cap \rho = \emptyset$, $\mathsf{proj}^b_\rho(v^\sharp : \tau) = \_$ (`AIgnored`).
- **Pairs / ADTs**: $\mathsf{proj}^b_\rho((v_0, v_1) : (\tau_0, \tau_1)) = (\mathsf{proj}^b_\rho(v_0 : \tau_0),\ \mathsf{proj}^b_\rho(v_1 : \tau_1))$.
- **Mutable Borrow**: For $\mathsf{borrow}^m\ \ell\ v' : \mathord{\&}^r\ \mathsf{mut}\ \tau'$:
  - If $r \in \rho$: produces `AMutBorrow (l, proj^b_ρ(v' : τ'))`.
  - If $r \notin \rho$: ignores the outer borrow (`AIgnoredMutBorrow`) and projects the inner value $\mathsf{proj}^b_\rho(v' : \tau')$.
- **Shared Borrow**: For $\mathsf{borrow}^s\ \ell : \mathord{\&}^r\ \tau'$:
  - If $r \in \rho$: produces `ASharedBorrow l`.
  - If $r \notin \rho$: looks up the backing shared loan $\mathsf{loan}^s\ \ell\ v_{\text{shared}}$ in $\Omega^\sharp$ and projects **shared reborrows** over $v_{\text{shared}}$ (`apply_proj_borrows_on_shared_borrow` in [InterpreterProjectors.ml](../supplementary/aeneas/compiler/InterpreterProjectors.ml#L15-L92)), inserting fresh reborrow IDs $\ell'$ into the shared loan if inner borrows belong to $\rho$.
- **Symbolic Value**: For an unexpanded symbolic value $\sigma$, reduction is **suspended** as a symbolic borrow projector `AProjBorrows (σ, τ)` ($\mathsf{proj}^b_\rho(\sigma : \tau)$) inside $A(\rho)$.

#### 2. Loan Projector: $\mathsf{proj}^\ell_\rho(\sigma : \tau)$ (`AProjLoans` in [Values.ml](../supplementary/aeneas/compiler/Values.ml#L278-L317), [InterpreterProjectors.ml](../supplementary/aeneas/compiler/InterpreterProjectors.ml#L262-L316))
Applied to a fresh symbolic value $\sigma : \tau$ produced by a function call (or an input symbolic value when initializing a function's body) and placed inside $A(\rho)$:
- If $\mathsf{regions}(\tau) \cap \rho = \emptyset$, it immediately reduces to `_` (`AIgnored`).
- Otherwise, it waits inside $A(\rho)$ as `AProjLoans (σ, [])` ($\mathsf{proj}^\ell_\rho(\sigma : \tau)$). Whenever $\sigma$ is later expanded in the environment, $\mathsf{proj}^\ell_\rho(\sigma : \tau)$ reduces in lockstep to populate $A(\rho)$ with the corresponding `AMutLoan` or `ASharedLoan`!

---

### Generalization 4: Lazy Symbolic Expansion & Demand-Driven Reorganization

In concrete $\text{LLBC}$, values are always concrete and reorganization ($\Omega \hookrightarrow \Omega'$) is non-deterministic (`E-Reorg`). In $\text{LLBC}^\sharp$, reorganization is generalized in three ways:

#### A. Lazy Symbolic Expansion (`Reorg-Expand-*` / [InterpreterExpansion.ml](../supplementary/aeneas/compiler/InterpreterExpansion.ml))
Symbolic values $\sigma : \tau$ are **not** expanded eagerly into infinite trees; they are expanded **lazily on demand** when an operation needs to inspect their structure (e.g., projecting a field `p.fst`, dereferencing `*p`, copying a shared reference, or branching on `if`/`match`):

| Type $\tau$ of $\sigma$ | Environment Substitution for $\sigma$ | Effect on $\mathsf{proj}^\ell_\rho(\sigma : \tau)$ in $A(\rho)$ | Effect on $\mathsf{proj}^b_\rho(\sigma : \tau)$ in $A(\rho)$ |
|---|---|---|---|
| **Pair / Struct** $(\tau_0, \tau_1)$ | $\sigma \mapsto (\sigma_0, \sigma_1)$ (fresh $\sigma_0, \sigma_1$) | $(\mathsf{proj}^\ell_\rho(\sigma_0 : \tau_0),\ \mathsf{proj}^\ell_\rho(\sigma_1 : \tau_1))$ | $(\mathsf{proj}^b_\rho(\sigma_0 : \tau_0),\ \mathsf{proj}^b_\rho(\sigma_1 : \tau_1))$ |
| **Mutable Ref** $\mathord{\&}^r\ \mathsf{mut}\ \tau'$ ($r \notin \mathsf{ended}$) | $\sigma \mapsto \mathsf{borrow}^m\ \ell\ \sigma'$ (fresh $\ell, \sigma'$) | `AMutLoan (ℓ, proj^ℓ_ρ(σ'))` if $r \in \rho$, else `AIgnoredMutLoan` | `AMutBorrow (ℓ, proj^b_ρ(σ'))` if $r \in \rho$, else `AIgnoredMutBorrow` |
| **Shared Ref** $\mathord{\&}^r\ \tau'$ ($r \notin \mathsf{ended}$) | Each copy of $\sigma \mapsto \mathsf{borrow}^s\ \ell_i$ (fresh $\ell_i$ per instance) | `ASharedLoan ({ℓ_i}, σ', proj^ℓ_ρ(σ'))` if $r \in \rho$ | `AProjSharedBorrow` (reborrowing $\ell_i$ if $r \in \rho$) |
| **Boolean** $\mathsf{bool}$ (at `if`) | **Branches into 2 states**: $\Omega^\sharp[\sigma \mapsto \mathsf{true}]$ and $\Omega^\sharp[\sigma \mapsto \mathsf{false}]$ | `_` (`AIgnored`) | `_` (`AIgnored`) |
| **Sum / Enum** $\tau_0 + \tau_1$ (at `match`) | **Branches into 2 states**: $\Omega^\sharp[\sigma \mapsto \mathsf{Left}\ \sigma_0]$ and $\Omega^\sharp[\sigma \mapsto \mathsf{Right}\ \sigma_1]$ | $\mathsf{Left}(\mathsf{proj}^\ell_\rho(\sigma_0))$ / $\mathsf{Right}(\mathsf{proj}^\ell_\rho(\sigma_1))$ | $\mathsf{Left}(\mathsf{proj}^b_\rho(\sigma_0))$ / $\mathsf{Right}(\mathsf{proj}^b_\rho(\sigma_1))$ |

*(Note: In implementation, Aeneas also uses `greedy_expand_symbolic_values` in [InterpreterExpansion.ml](../supplementary/aeneas/compiler/InterpreterExpansion.ml#L594-L689) to eagerly expand non-branching symbolic values that contain borrows—such as tuples of references—so that projectors over references reduce immediately.)*

#### B. Ending Region Abstractions (`Reorg-End-Abs` / `end_abstraction` in [InterpreterBorrows.ml](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L1170-L1465))
In concrete $\text{LLBC}$, only individual borrows and loans are ended (`Reorg-End-MutBorrow`, `Reorg-End-SharedReservedBorrow`, `Reorg-End-SharedLoan`). $\text{LLBC}^\sharp$ adds the rule **`Reorg-End-Abs`** to end a region abstraction $A(\rho)$:
- **When can $A(\rho)$ end?**
  1. $A(\rho)$ is marked endable (`abs.can_end = true`), and
  2. $A(\rho)$ contains **no remaining active loans** (`AMutLoan`, `ASharedLoan`, or unended `AProjLoans`). If $A(\rho)$ still owns active loans $\ell$, those loans' corresponding borrows (in the environment or in child abstractions) must be ended *before* $A(\rho)$ can end!
- **What happens when $A(\rho)$ ends?**
  1. For every **mutable borrow** `AMutBorrow (l, av)` held inside $A(\rho)$, $A(\rho)$ gives back a **fresh symbolic value** $\sigma_{\text{back}}$ (`convert_avalue_to_given_back_value` in [InterpreterBorrows.ml](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L1226)) to the corresponding loan $\mathsf{loan}^m\ \ell$ in $\Omega^\sharp$!
     - *Key insight*: Why a fresh symbolic value $\sigma_{\text{back}}$ instead of the original value $v$ that was borrowed? Because the function that consumed $\mathsf{borrow}^m\ \ell\ v$ into $A(\rho)$ could have mutated the target of $\ell$ arbitrarily while lifetime $\rho$ was active! Replacing $\mathsf{loan}^m\ \ell$ with a fresh $\sigma_{\text{back}}$ soundly over-approximates any possible mutation performed through that borrow.
  2. For every **shared borrow** `ASharedBorrow l` held inside $A(\rho)$, $\ell$ is removed from its corresponding shared loan (`give_back_shared`).
  3. For every **symbolic borrow projector** `AProjBorrows (σ, τ)` held inside $A(\rho)$, a fresh symbolic value $\sigma_{\text{back}}$ is given back to the corresponding loan projector `AProjLoans` (`give_back_symbolic_value` in [InterpreterBorrows.ml](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L1277-L1284)).
  4. The regions $\rho$ owned by $A(\rho)$ are added to $\Omega^\sharp.\mathsf{ended\_regions}$, and $A(\rho)$ is removed from $\Omega^\sharp$.

#### C. Ending a Borrow Whose Loan Is Inside an Abstraction (`give_back_value`)
Conversely, when a mutable borrow $\mathsf{borrow}^m\ \ell\ v$ in the environment ends (`Reorg-End-MutBorrow`) and its backing loan $\mathsf{loan}^m\ \ell$ is an `AMutLoan` inside a region abstraction $A(\rho)$:
- The borrow in the environment becomes $\bot$.
- The `AMutLoan` in $A(\rho)$ is marked ended (`AEndedMutLoan`), and if $v$ contains inner borrows (in the general nested-borrows case), $v$ is projected into `given_back` inside $A(\rho)$.

#### D. Demand-Driven Reorganization Algorithm ([InterpreterPaths.ml](../supplementary/aeneas/compiler/InterpreterPaths.ml), [InterpreterExpressions.ml](../supplementary/aeneas/compiler/InterpreterExpressions.ml#L68-L96))
Instead of guessing reorganizations non-deterministically via `E-Reorg`, the symbolic interpreter reorganizes $\Omega^\sharp$ **on demand** whenever a statement accesses a place $p$ with capability $k \in \{\mathsf{imm}, \mathsf{mut}, \mathsf{mov}\}$ (`access_rplace_reorganize_and_read`):
1. **Along the path to $p$ (`update_ctx_along_read_place`)**: Walk $p$ from its root variable. At each projection/dereference step:
   - If the current value is a symbolic value $\sigma$, **expand** $\sigma$.
   - If the current value contains a loan that blocks traversal (e.g., $\mathsf{loan}^m\ \ell$ on a read, or $\mathsf{loan}^s\ \ell$ on a mutable access), **end** that loan (by ending its corresponding borrow(s) and/or the abstraction $A(\rho)$ holding them).
   - If dereferencing or mutating through a reserved borrow $\mathsf{borrow}^r\ \ell$, **activate/promote** it (`promote_reserved_mut_borrow`).
2. **At the target hole $h$ of $p$ (`end_loans_at_place`)**:
   - If $k = \mathsf{imm}$, end any $\mathsf{loan}^m$ inside $\Omega^\sharp(h)$.
   - If $k \in \{\mathsf{mut}, \mathsf{mov}\}$, end *all* loans ($\mathsf{loan}^m$ and $\mathsf{loan}^s$) inside $\Omega^\sharp(h)$.
3. **Cycle Detection**: While recursively ending borrows and abstractions, the interpreter maintains a `chain` of borrow/abstraction IDs currently being ended ([InterpreterBorrows.ml](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L735-L760)). If an ID in `chain` is requested to end again, or if an abstraction with `can_end = false` must be ended, borrow-checking **fails**.

---

### Generalization 5: Modular Function Calls (`E-Call-Symbolic`) and Top-Level `borrow_checks`

In concrete $\text{LLBC}$, statements evaluate deterministically (modulo `E-Reorg`) to a single `(r, Ω')`, and function calls inline the callee's body. In $\text{LLBC}^\sharp$, statement evaluation $\Omega^\sharp \vdash s \leadsto S^\sharp$ produces a **list/set of outcome states** $S^\sharp$ (due to branching on symbolic booleans/enums), and function calls are evaluated **modularly** using only signatures.

#### 1. Modular Function Call (`E-Call-Symbolic`, Figure 9 / [InterpreterStatements.ml](../supplementary/aeneas/compiler/InterpreterStatements.ml#L1387-L1530))
To evaluate `dest := f(op_1, ..., op_n)` where `f` has signature $\forall \vec{\rho}.\ (\tau_1, \dots, \tau_n) \to \tau_{\text{ret}}$:
1. Reorganize and evaluate operands $op_1, \dots, op_n$ to values $v_1, \dots, v_n$.
2. Instantiate the region groups of `f`'s signature with fresh region sets $\rho_1, \dots, \rho_k$ (preserving outlives parent relationships).
3. Allocate a **fresh symbolic value** $\sigma_{\text{ret}} : \tau_{\text{ret}}$ for the return value.
4. For each region group $\rho_i$, push a fresh region abstraction $A_i(\rho_i)$ (`FunCall (call_id, rg_id)`, with `can_end = true`) containing:
   $$A_i(\rho_i)\Big\{\mathsf{proj}^b_{\rho_i}(v_1 : \tau_1),\ \dots,\ \mathsf{proj}^b_{\rho_i}(v_n : \tau_n),\ \mathsf{proj}^\ell_{\rho_i}(\sigma_{\text{ret}} : \tau_{\text{ret}})\Big\}$$
5. Assign $\sigma_{\text{ret}}$ to `dest` (`assign_to_place`).

#### 2. Top-Level Modular Borrow-Checking of a Function (`borrow_checks`, Figure 10 / [Interpreter.ml](../supplementary/aeneas/compiler/Interpreter.ml#L180-L623))
How does $\text{LLBC}^\sharp$ borrow-check a function definition `fn f<regions>(x_1: τ_1, ..., x_n: τ_n) -> τ_ret { body }`?
1. **Initialization (`init` / `initialize_symbolic_context_for_fun` in [Interpreter.ml](../supplementary/aeneas/compiler/Interpreter.ml#L180-L263))**:
   - Allocate fresh symbolic values $\sigma_1 : \tau_1, \dots, \sigma_n : \tau_n$ for the inputs.
   - For each region group $\rho_i$ in `f`'s signature, create an **input region abstraction** $A^{\text{in}}_i(\rho_i)$ (`SynthInput rg_id`) with **`can_end = false` (pinned!)**, containing **loan projectors** over the inputs:
     $$A^{\text{in}}_i(\rho_i)\Big\{\mathsf{proj}^\ell_{\rho_i}(\sigma_1 : \tau_1),\ \dots,\ \mathsf{proj}^\ell_{\rho_i}(\sigma_n : \tau_n)\Big\}$$
     *(Intuition: From `f`'s perspective, the caller lent $\sigma_1, \dots, \sigma_n$ to `f`, so $A^{\text{in}}_i(\rho_i)$ holds the backing loans!)*
   - Bind $\mathsf{ret} \mapsto \bot$, $x_1 \mapsto \sigma_1, \dots, x_n \mapsto \sigma_n$, and local variables $\mapsto \bot$.
2. **Symbolic Execution of `body` (`eval_function_body`)**:
   - Execute `body` symbolically from $\Omega^\sharp_{\text{init}}$, obtaining a set of final states $S^\sharp$. Every branch must reach `return` or `panic` without getting stuck.
3. **Return & Lifetime Outlives Verification (`evaluate_function_symbolic_synthesize_backward_from_return` in [Interpreter.ml](../supplementary/aeneas/compiler/Interpreter.ml#L277-L485))**:
   - For each state $\Omega^\sharp_{\text{final}}$ reaching `return`:
     1. **Pop the stack frame (`pop_frame`)**: Move $v_{\text{ret}}$ out of $\mathsf{ret}$ and drop all local variables (`drop_value`). If any local variable still has an unended loan (e.g., because $v_{\text{ret}}$ or an input abstraction still borrows a local variable), dropping it must end that borrow; since $v_{\text{ret}}$ is held aside and input abstractions have `can_end = false`, returning a reference to a local variable fails!
     2. **Consume $v_{\text{ret}}$ into Return Abstractions**: Instantiate fresh return region groups $\rho'_1, \dots, \rho'_k$ and push **return abstractions** $A^{\text{ret}}_i(\rho'_i)$ (`SynthRet rg_id`) containing $\mathsf{proj}^b_{\rho'_i}(v_{\text{ret}} : \tau_{\text{ret}})$.
     3. **Verify Lifetime Constraints by Ending Input Abstractions One by One**:
        - For each region group $i \in \{1, \dots, k\}$:
          - Unpin (`can_end = true`) **only** $A^{\text{in}}_i(\rho_i)$, $A^{\text{ret}}_i(\rho'_i)$, and their **ancestor** region groups (i.e., shorter-lived regions $\rho_j$ such that $\rho_i$ outlives $\rho_j$, written $\rho_i : \rho_j$). Keep all other input/return abstractions pinned (`can_end = false`).
          - Force the ending of $A^{\text{in}}_i(\rho_i)$ (`end_abstraction`).
          - *Why does this check outlives constraints?* Suppose `f<'a, 'b>(x: &'a mut i32) -> &'b mut i32` returns `x` without `'a : 'b`. Then $A^{\text{in}}(\text{'a})$ holds $\mathsf{loan}^m\ \ell$, and $A^{\text{ret}}(\text{'b})$ holds $\mathsf{borrow}^m\ \ell$. When we try to end $A^{\text{in}}(\text{'a})$, we must first end its loan $\mathsf{loan}^m\ \ell$, which requires ending $A^{\text{ret}}(\text{'b})$. Because `'a` does not outlive `'b`, $\text{'b}$ is not in the ancestor set of $\text{'a}$, so $A^{\text{ret}}(\text{'b})$ has `can_end = false`—and borrow checking fails!

---

### Generalization 6: Loops via Abstraction Merging (`MergeAbs`), Pointwise Joins (`join`), Projection Markers (`PLeft`/`PRight`), and Collapse ($\searrow$)

In concrete $\text{LLBC}$, `loop s` is evaluated by recursive unrolling (`E-Loop-Continue-Inner` in [pdf/rules.tex](../pdf/rules.tex#L620-L625)). In $\text{LLBC}^\sharp$ (Section 5 of the paper, implemented in [InterpreterLoops.ml](../supplementary/aeneas/compiler/InterpreterLoops.ml), [InterpreterLoopsFixedPoint.ml](../supplementary/aeneas/compiler/InterpreterLoopsFixedPoint.ml), [InterpreterLoopsMatchCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsMatchCtxs.ml), and [InterpreterLoopsJoinCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsJoinCtxs.ml)), loops are checked by computing a **loop invariant environment (fixed point)** $\Omega^\sharp_{\text{inv}}$ at the loop entry using an **environment join** ($\mathsf{join}$) followed by a **collapse** ($\searrow$) operation.

#### Why Loops Are Hard in a Borrow Calculus
Consider a loop that walks a mutable reference down a data structure (or reborrows in a loop):
- **Before iteration 1 ($\Omega^\sharp_0$)**: `x -> loan^m l0`, `p -> borrow^m l0 v0`.
- **At `continue` after iteration 1 ($\Omega^\sharp_1$)**: `x -> loan^m l0`, $A_1(\rho_1)\{\mathsf{borrow}^m\ \ell_0,\ \mathsf{loan}^m\ \ell_1\}$, `p -> borrow^m l1 σ1`.
- **At `continue` after iteration 2 ($\Omega^\sharp_2$)**: `x -> loan^m l0`, $A_1(\rho_1)\{\mathsf{borrow}^m\ \ell_0,\ \mathsf{loan}^m\ \ell_1\}$, $A_2(\rho_2)\{\mathsf{borrow}^m\ \ell_1,\ \mathsf{loan}^m\ \ell_2\}$, `p -> borrow^m l2 σ2`.

Without summarizing the chain of borrows and abstractions, every iteration adds a new abstraction $A_k$ and never reaches a fixed point!

#### Step A: Directional Merging of Region Abstractions (`Merge-AbsMut` / `merge_abstractions` in [InterpreterBorrows.ml](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L2850-L2914))
Given two region abstractions $A_0(\rho_0)$ and $A_1(\rho_1)$, the merge operation $A_0 \bowtie A_1$ combines them into a single abstraction $A_2(\rho_0 \cup \rho_1)$:
- **Canceling Internal Loan-Borrow Pairs (`Merge-AbsMut`)**: If a loan $\mathsf{loan}^m\ \ell_1$ in the **left** abstraction $A_0$ matches a borrow $\mathsf{borrow}^m\ \ell_1$ in the **right** abstraction $A_1$, both are eliminated from $A_2$!
  $$A_0\{\mathsf{borrow}^m\ \ell_0,\ \mathsf{loan}^m\ \ell_1\} \;\bowtie\; A_1\{\mathsf{borrow}^m\ \ell_1,\ \mathsf{loan}^m\ \ell_2\} \;\leadsto\; A_2\{\mathsf{borrow}^m\ \ell_0,\ \mathsf{loan}^m\ \ell_2\}$$
- **Why Directionality Matters**: Only loans from the *left* abstraction $A_0$ are canceled with borrows from the *right* abstraction $A_1$ (never both ways simultaneously). If we canceled in both directions at once, two mutually dependent abstractions $A_0\{\mathsf{loan}^m\ \ell_0,\ \mathsf{borrow}^m\ \ell_1\}$ and $A_1\{\mathsf{borrow}^m\ \ell_0,\ \mathsf{loan}^m\ \ell_1\}$ (a deadly borrow cycle!) would cancel to an empty abstraction $A_2\{\}$, which would be unsound!

#### Step B: Pointwise Environment Join (`join_ctxs`) and Projection Markers (`PLeft`, `PRight`)
When joining two environments $\Omega^\sharp_l$ (e.g., loop entry) and $\Omega^\sharp_r$ (e.g., end of loop body at `continue`), they share a common **fixed prefix** of variables and pre-existing abstractions (`fixed_ids`), followed by fresh abstractions/anonymous values introduced in each branch.
1. **Pointwise Value Join on the Prefix (`MakeJoinMatcher` in [InterpreterLoopsMatchCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsMatchCtxs.ml#L540-L864))**:
   - **`Join-Same`**: If $v_l = v_r$ (same literal, same symbolic value $\sigma$, or same loan/borrow ID with identical inner values), keep $v_l$.
   - **`Join-Symbolic`** ([InterpreterLoopsMatchCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsMatchCtxs.ml#L747-L805)): If $v_l \neq v_r$ and neither contains borrows, active loans, or $\bot$, return a **fresh symbolic value** $\sigma_{\text{new}}$.
   - **`Join-MutBorrows` (Same ID $\ell_0 = \ell_1$, Different Inner Values $v_0 \neq v_1$)** ([InterpreterLoopsMatchCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsMatchCtxs.ml#L569-L663)): Join inner values $v_0, v_1 \leadsto v$, allocate fresh $\ell'$ and fresh abstraction $A(\rho)\{\mathsf{borrow}^m\ \ell_0,\ \mathsf{loan}^m\ \ell'\}$, and return $\mathsf{borrow}^m\ \ell'\ v$.
   - **`Join-MutBorrows` (Different IDs $\ell_0 \neq \ell_1$: $\mathsf{borrow}^m\ \ell_0\ v_0$ vs. $\mathsf{borrow}^m\ \ell_1\ v_1$)** ([InterpreterLoopsMatchCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsMatchCtxs.ml#L664-L715)):
     - Allocate a fresh borrow ID $\ell_2$, a fresh symbolic value $\sigma_2$, and a fresh region abstraction linking $\ell_0$ (from the left) and $\ell_1$ (from the right) to $\ell_2$:
       $$A(\rho)\Big\{\,|\mathsf{borrow}^m\ \ell_0|,\ \vdots\mathsf{borrow}^m\ \ell_1\vdots,\ \mathsf{loan}^m\ \ell_2\,\Big\}$$
     - Return $\mathsf{borrow}^m\ \ell_2\ \sigma_2$.
   - **`Join-Bottom` ($\bot$ on one side, $v$ on the other)** ([InterpreterLoopsMatchCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsMatchCtxs.ml#L806-L844)): Provided $v$ has no outer loans, convert $v$ into a fresh marked region abstraction ($|\cdot|$ if $v$ was on the left, $\vdots\cdot\vdots$ if $v$ was on the right) and return $\bot$.
2. **Why Projection Markers (`proj_marker = PNone | PLeft | PRight` in [Values.ml](../supplementary/aeneas/compiler/Values.ml#L181)) Are Essential**:
   - In the paper's notation, $|\cdot|$ (`PLeft`) marks loans/borrows originating from $\Omega^\sharp_l$, and $\vdots\cdot\vdots$ (`PRight`) marks loans/borrows originating from $\Omega^\sharp_r$.
   - All fresh abstractions in the suffix of $\Omega^\sharp_l$ are also marked with $|\cdot|$ (`PLeft`), and all fresh abstractions in the suffix of $\Omega^\sharp_r$ are marked with $\vdots\cdot\vdots$ (`PRight`) ([InterpreterLoopsJoinCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsJoinCtxs.ml#L705-L720)).
   - *Why not omit markers?* Suppose in $\Omega^\sharp_l$ (or across two variables $p, q$), $\ell_0$ was used twice or a loan $\mathsf{loan}^m\ \ell_0$ was dropped on one side. Without markers, putting $\mathsf{borrow}^m\ \ell_0$ into an abstraction during `Join-MutBorrows` would lose track of *which branch* supplied $\ell_0$. Markers ensure that a borrow/loan is valid in the joined state **if and only if** it is accounted for in **both** $\Omega^\sharp_l$ ($|\cdot|$) and $\Omega^\sharp_r$ ($\vdots\cdot\vdots$)!

#### Step C: The Collapse Operation ($\vdash \Omega^\sharp_j \searrow \Omega^\sharp_c$, `collapse_ctx` in [InterpreterLoopsJoinCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsJoinCtxs.ml#L493-L537))
After `join_ctxs` produces an intermediate environment $\Omega^\sharp_j$ containing markers $|\cdot|$ and $\vdots\cdot\vdots$, the **collapse** operation $\Omega^\sharp_j \searrow \Omega^\sharp_c$ eliminates the markers in two steps:
1. **Reduce Loan-Borrow Pairs (`reduce_ctx_with_markers`)**: Merge fresh abstractions where one abstraction contains a loan $\ell$ and another contains the corresponding borrow $\ell$. (An unmarked borrow/loan $X$ is equivalent to the pair $|X|, \vdots X\vdots$ via `abs_split_markers` in [InterpreterBorrows.ml](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L2302-L2321)).
2. **Collapse Complementary Markers (`collapse_ctx_collapse` & `merge_abstractions_merge_markers`)**: Merge any two fresh abstractions that contain the **same** borrow/loan ID $\ell$ with **complementary markers** ($|\cdot|$ and $\vdots\cdot\vdots$), and inside each abstraction simplify complementary pairs:
   $$|\mathsf{borrow}^m\ \ell|,\ \vdots\mathsf{borrow}^m\ \ell\vdots \;\leadsto\; \mathsf{borrow}^m\ \ell \qquad\text{and}\qquad |\mathsf{loan}^m\ \ell|,\ \vdots\mathsf{loan}^m\ \ell\vdots \;\leadsto\; \mathsf{loan}^m\ \ell$$
3. **Marker-Freedom Condition (Theorem 5.1, `Join-Collapse-Le`)**:
   - Collapse succeeds if and only if **no markers remain** in $\Omega^\sharp_c$ (`not (eval_ctx_has_markers ctx)` in [InterpreterLoopsJoinCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsJoinCtxs.ml#L536)).
   - By **Theorem 5.1 (`Join-Collapse-Le`)**, if $\Omega^\sharp_l, \Omega^\sharp_r \vdash \mathsf{join}\ \Omega^\sharp_l\ \Omega^\sharp_r \leadsto \Omega^\sharp_j$ and $\vdash \Omega^\sharp_j \searrow \Omega^\sharp_c$ with **no marked values remaining in $\Omega^\sharp_c$**, then both original environments refine the collapsed environment:
     $$\Omega^\sharp_l \le \Omega^\sharp_c \qquad\text{and}\qquad \Omega^\sharp_r \le \Omega^\sharp_c$$

#### Step D: Computing the Loop Fixed Point ([InterpreterLoopsFixedPoint.ml](../supplementary/aeneas/compiler/InterpreterLoopsFixedPoint.ml#L388-L650))
To evaluate `loop { s }` from entry state $\Omega^\sharp_0$:
1. Run `s` symbolically from the current candidate loop-entry environment $\Omega^\sharp_{\text{cur}}$ (initially $\Omega^\sharp_0$, after preparing shared loans via `prepare_ashared_loans` and ending borrows that die inside the first iteration).
2. Collect all states $\Omega^\sharp_{\text{cont}, 1}, \dots, \Omega^\sharp_{\text{cont}, m}$ that reach `continue 0`.
3. Join and collapse $\Omega^\sharp_{\text{cur}}$ with $\Omega^\sharp_{\text{cont}, 1}, \dots, \Omega^\sharp_{\text{cont}, m}$ (ending any conflicting loans/borrows triggered by `ValueMatchFailure` and retrying) to obtain $\Omega^\sharp_{\text{next}}$.
4. Check if $\Omega^\sharp_{\text{next}}$ is equivalent to $\Omega^\sharp_{\text{cur}}$ modulo $\alpha$-renaming of fresh borrow/abstraction/symbolic IDs (`equiv_ctxs`). If yes, $\Omega^\sharp_{\text{cur}}$ is the **loop fixed point**!

---

### Generalization 7: Metatheory — Hybrid Language $\text{LLBC}^+$ and the Refinement Order $\Omega \le \Omega^\sharp$

How does the paper prove that symbolic execution in $\text{LLBC}^\sharp$ is a sound over-approximation of concrete execution in $\text{LLBC}$?
It uses the exact same **hybrid-language proof technique** mechanized for $\text{LLBC} \to \text{HLPL}^+ \to \text{HLPL}$ in [lean-dev/LeanDev/LLBC/Semantics.lean](../lean-dev/LeanDev/LLBC/Semantics.lean#L570-L639) and [lean-dev/LeanDev/Simulations/LLBCToHLPLPlus.lean](../lean-dev/LeanDev/Simulations/LLBCToHLPLPlus.lean):

1. **Hybrid Language $\text{LLBC}^+$ (Section 4.2 & Appendix C)**:
   - $\text{LLBC}^+$ is the union of concrete $\text{LLBC}$ and symbolic $\text{LLBC}^\sharp$: its states can contain concrete values, symbolic values $\sigma$, and region abstractions $A(\rho)$ simultaneously.
   - Crucially, $\text{LLBC}^+$ **excludes `E-Call-Symbolic`** (evaluating function calls inline via `E-Step-Call` instead), so that concrete $\text{LLBC}$ is a **stable subset** of $\text{LLBC}^+$.
2. **The Refinement / Abstraction Relation $\Omega_0 \le \Omega_1$ on $\text{LLBC}^+$ States (Figures 8 & 37)**:
   - Written $\Omega_0 \le \Omega_1$ ("$\Omega_0$ is more concrete than / refines $\Omega_1$", or "$\Omega_1$ safely abstracts $\Omega_0$"), defined as the reflexive transitive closure of local state-rewriting rules:
     - **`Le-ToSymbolic`**: Replace any subvalue $v$ (containing no loans, borrows, or $\bot$) with a fresh symbolic value $\sigma : \tau$.
     - **`Le-ToAbs`** (Figure 38): Convert an anonymous variable $\_u \mapsto v$ (containing borrows/loans) into fresh region abstractions $A(\rho)$ (`convert_value_to_abstractions`).
     - **`Le-MergeAbs`** (Figure 39): Merge two region abstractions $A_0 \bowtie A_1$ into $A_2$ (`merge_abstractions`).
     - **`Le-Reborrow-MutBorrow-Abs`**: Insert a fresh identity region abstraction $A(\rho)\{\mathsf{borrow}^m\ \ell,\ \mathsf{loan}^m\ \ell'\}$ between a loan $\mathsf{loan}^m\ \ell$ and its borrow $\mathsf{borrow}^m\ \ell\ v$ (replacing the borrow with $\mathsf{borrow}^m\ \ell'\ v$).
     - **`Le-MoveValue`**: Move an unused subvalue out of a variable into a fresh anonymous binding $\_u \mapsto v$, leaving $\bot$ behind.
     - **`Le-ClearAbs` / `Le-RemoveAnon`**: Drop an empty region abstraction $A(\rho)\{\}$ or an anonymous binding $\_u \mapsto v$ containing no loans or borrows.
3. **Stability of $\le$ and Modular Call Simulation (Theorem 4.2)**:
   - First, $\text{LLBC}^+$ evaluation preserves $\le$: if $\Omega_0 \le \Omega_1$ and $\Omega_1$ does not get stuck on statement $s$, then $\Omega_0$ does not get stuck and steps to $\Omega'_0 \le \Omega'_1$.
   - Second, if every function $f$ in the program satisfies **`borrow_checks` $f$**, then whenever a caller state $\Omega^\sharp$ executes a modular call via **`E-Call-Symbolic`** to produce $\Omega'^\sharp$, the concrete inlined execution of $f$'s body from any $\Omega \le \Omega^\sharp$ is simulated by $f$'s symbolic execution (`borrow_checks` $f$) and returns a state $\Omega'$ satisfying $\Omega' \le \Omega'^\sharp$ (by converting the callee's frame and abstractions via `Le-ToSymbolic`, `Le-ToAbs`, and `Le-MergeAbs`)!

---

## 5. Complete Reference of New Value & Abstraction-Value (`avalue`) Constructors

When moving from concrete $\text{LLBC}$ to symbolic $\text{LLBC}^\sharp$ ([Values.ml](../supplementary/aeneas/compiler/Values.ml)), values split into two distinct syntactic categories:
1. **Regular Values ($v^\sharp$ / `value` / `typed_value`)** — bound to local or anonymous variables ($x \mapsto v^\sharp$, $\_u \mapsto v^\sharp$) in the environment $\Omega^\sharp$.
2. **Abstraction Values ($av$ / `avalue` / `typed_avalue`)** — stored inside **Region Abstractions** $A_i(\rho)\{av_1, \dots, av_k\}$ in $\Omega^\sharp$.

### 5.1 What Does the `A` Prefix Mean, and What is $av$ (`avalue`)?

- **What `V` vs. `A` stands for**:
  - **`V` = Regular `Value`**: Constructors prefixed with `V` (`VLiteral`, `VAdt`, `VBottom`, `VBorrow`, `VLoan`, `VSymbolic`) live in regular variable bindings (`value` in [Values.ml:69-81](../supplementary/aeneas/compiler/Values.ml#L69-L81)).
  - **`A` = `Abstraction` value**: As noted in [Values.ml:5-7](../supplementary/aeneas/compiler/Values.ml#L5-L7) (*"I often write 'abstract' (value, borrow content, etc.) while I should write 'abstraction' (because those values are not abstract, they simply are inside abstractions)"*), the prefix **`A` stands for "Abstraction"** (`avalue`, `aloan_content`, `aborrow_content`, `aproj`). Every `A*` constructor is a node that can **only exist inside a Region Abstraction $A(\rho)$**.
- **What is $av$ (`avalue` / `typed_avalue`)?**
  - An **abstraction value** $av$ ([`avalue`](../supplementary/aeneas/compiler/Values.ml#L346-L358)) is a **region-projected value tree** owned by a specific region abstraction $A(\rho)$.
  - When a regular value $v^\sharp : \tau$ is projected into $A(\rho)$ via $\mathsf{proj}^b_\rho(v^\sharp : \tau)$ (or $\mathsf{proj}^\ell_\rho(\sigma : \tau)$), the result is an $av$ whose **tree shape mirrors $\tau$**, keeping the borrows/loans whose region $r$ belongs to $\rho$ ($r \in \rho$) and replacing subtrees or outer layers belonging to other regions ($r \notin \rho$) with **`AIgnored*` placeholders**.
  - Keeping $av$ as a structured tree (rather than a flat set of loan/borrow IDs) is required for two reasons:
    1. **Nested borrows (`&'a mut &'b mut T`)**: When an outer borrow (`'a`) ends and gives back a fresh symbolic value $\sigma_{\text{back}} : \mathord{\&}^{\text{'b}}\ \mathsf{mut}\ T$, the inner abstraction $A(\text{'b})$ must know *where* in the tree $\sigma_{\text{back}}$ was given back so it can project $\sigma_{\text{back}}$'s `'b`-loans into $A(\text{'b})$.
    2. **Pure functional translation (synthesis)**: Aeneas uses the tree structure of `avalue`s (and their `AEnded*` variants) to synthesize the pure backward functions corresponding to each region group $\rho$.

---

### 5.2 New Constructors in Regular Values ($v^\sharp$ / `value`)

Compared to concrete $\text{LLBC}$, the regular value grammar ([`value`](../supplementary/aeneas/compiler/Values.ml#L69-L81)) adds **only one** new constructor:

| Paper Syntax | OCaml Constructor ([Values.ml](../supplementary/aeneas/compiler/Values.ml#L69-L131)) | Meaning |
|---|---|---|
| $c$ | `VLiteral lit` | Concrete primitive scalar (boolean, integer, unit). |
| $(v_0, v_1)$ / $\mathsf{Left}\ v$ | `VAdt { variant_id; field_values }` | Tuple, struct, or enum variant containing `typed_value` fields. |
| $\bot$ | `VBottom` | Uninitialized, moved-out, or ended-borrow hole. |
| $\mathsf{borrow}^m\ \ell\ v$ | `VBorrow (VMutBorrow (l, v))` | Active mutable borrow $\ell$ carrying its borrowed value $v$ inside. |
| $\mathsf{borrow}^s\ \ell$ | `VBorrow (VSharedBorrow l)` | Active shared borrow $\ell$ (value stays at the `VSharedLoan`). |
| $\mathsf{borrow}^r\ \ell$ | `VBorrow (VReservedMutBorrow l)` | Two-phase reserved mutable borrow $\ell$ (acts shared until promoted). |
| $\mathsf{loan}^m\ \ell$ | `VLoan (VMutLoan l)` | Active mutable loan $\ell$ left behind at the borrowed place. |
| $\mathsf{loan}^s\ L\ v$ | `VLoan (VSharedLoan (L, v))` | Active shared loan with active shared/reserved tag set $L$ and value $v$. |
| **$\sigma : \tau$ (NEW)** | **`VSymbolic { sv_id; sv_ty }`** | **Unknown symbolic value $\sigma$ of region-annotated type $\tau$ (`rty`). Acts as an implicit borrow projector for any borrows hidden in $\tau$.** |

---

### 5.3 All Constructors of Abstraction Values ($av$ / `avalue`)

Inside a region abstraction $A(\rho)\{\vec{av}\}$, each $av$ is built from [`avalue`](../supplementary/aeneas/compiler/Values.ml#L346-L358):

$$av ::= (av_1, av_2) \mid \_ \mid \mathsf{borrow}^m_\pm\ \ell\ av \mid \mathsf{borrow}^s_\pm\ \ell \mid \mathsf{loan}^m_\pm\ \ell\ av \mid \mathsf{loan}^s_\pm\ L\ v\ av \mid \mathsf{proj}^b_\rho(\sigma : \tau) \mid \mathsf{proj}^\ell_\rho(\sigma : \tau) \mid \text{(ignored/ended variants)}$$

*(Note: $\pm$ represents the optional **projection marker** `proj_marker = PNone | PLeft | PRight` used during loop joins: unmarked, $|\cdot|$, or $\vdots\cdot\vdots$.)*

#### Category 1: Structural & Ignored Nodes ([`avalue`](../supplementary/aeneas/compiler/Values.ml#L346-L362))
| Constructor | Paper Notation | Meaning |
|---|---|---|
| `AAdt { variant_id; field_values }` | $(av_0, av_1)$ | Tuple/struct/enum wrapper inside an abstraction holding projected field `avalue`s. |
| `AIgnored` | $\_$ | **Ignored subvalue**: a subvalue whose type contains no borrows in $\rho$ ($\mathsf{regions}(\tau) \cap \rho = \emptyset$). |
| `ABottom` | $\bot$ | Temporary placeholder during internal borrow reduction. |

#### Category 2: Abstraction Borrows (`ABorrow of aborrow_content`, [Values.ml:548-718](../supplementary/aeneas/compiler/Values.ml#L548-L718))
These represent borrows **consumed** from the environment into $A(\rho)$ (via $\mathsf{proj}^b_\rho(v^\sharp : \tau)$, e.g. from function arguments):

| Constructor | Paper Notation | Meaning & Why It Exists |
|---|---|---|
| `AMutBorrow (pm, l, child_av)` | $\mathsf{borrow}^m\ \ell\ av$ | **Owned mutable borrow**: $A(\rho)$ owns the outer mutable borrow $\ell$ ($r \in \rho$). Unlike `VMutBorrow (l, v)` which holds a concrete value $v$, `AMutBorrow` holds a projected `child_av` (which is `AIgnored` (`_`) if there are no nested borrows, or another `aborrow_content` if projecting a nested borrow `&'a mut &'b mut T`). |
| `ASharedBorrow (pm, l)` | $\mathsf{borrow}^s\ \ell$ | **Owned shared borrow**: $A(\rho)$ holds the shared borrow tag $\ell$ ($r \in \rho$), preventing the backing `VSharedLoan` / `ASharedLoan` from ending until $A(\rho)$ ends. |
| **`AIgnoredMutBorrow (opt_l, child_av)`** | $\_\ (\text{wrapping } av)$ | **Ignored outer mutable borrow wrapping an owned inner borrow** (see detailed walkthrough below). Used when projecting $\mathsf{borrow}^m\ \ell_1\ (\mathsf{borrow}^m\ \ell_0\ v) : \mathord{\&}^{\text{'a}}\ \mathsf{mut}\ \mathord{\&}^{\text{'b}}\ \mathsf{mut}\ T$ into $A(\text{'b})$ where `'a` $\notin \{\text{'b}\}$ (outer borrow ignored) but `'b` $\in \{\text{'b}\}$ (inner borrow owned) — or into $A(\text{'a})$ where the inner `'b` borrow is ignored (`opt_l = None`). |
| `AProjSharedBorrow asb_list` | $\mathsf{borrow}^s\ \{\ell'_i, \dots\}$ | **Projected shared reborrow**: When projecting a shared borrow $\mathsf{borrow}^s\ \ell : \mathord{\&}^{\text{'a}}\ \mathord{\&}^{\text{'b}}\ \mathsf{mut}\ T$ into $A(\text{'b})$ where the outer `'a` is *not* in `'b`, $A(\text{'b})$ looks up the shared value behind $\ell$ and records fresh shared reborrow tags (`AsbBorrow l'`) or suspended shared reborrow projectors (`AsbProjReborrows (σ, τ)`) on the inner `'b` borrows. |
| `AEndedMutBorrow (msv, child_av)` | $\_\ (\text{ended})$ | **Ended mutable borrow**: Replaces `AMutBorrow` when $A(\rho)$ ends; remembers the fresh symbolic value `msv` ($\sigma_{\text{back}}$) that was given back to $\mathsf{loan}^m\ \ell$ for functional code synthesis. |
| `AEndedSharedBorrow` | $\_\ (\text{ended})$ | **Ended shared borrow**: Replaces `ASharedBorrow` once ended. |
| `AEndedIgnoredMutBorrow { child; given_back; given_back_span }` | — | **Ended ignored outer mutable borrow**: Replaces `AIgnoredMutBorrow (Some l1, child)` in $A(\text{'b})$ when the parent abstraction $A(\text{'a})$ ends $\ell_1$ and gives back $\sigma_{\text{back}} : \mathord{\&}^{\text{'b}}\ \mathsf{mut}\ T$; `given_back` holds the newly projected loan projector $\mathsf{proj}^\ell_{\text{'b}}(\sigma_{\text{back}})$! |

#### Category 3: Abstraction Loans (`ALoan of aloan_content`, [Values.ml:374-537](../supplementary/aeneas/compiler/Values.ml#L374-L537))
These represent loans **provided** by $A(\rho)$ to the environment (via $\mathsf{proj}^\ell_\rho(\sigma : \tau)$, e.g. for function return values or function body inputs):

| Constructor | Paper Notation | Meaning & Why It Exists |
|---|---|---|
| `AMutLoan (pm, l, child_av)` | $\mathsf{loan}^m\ \ell\ av$ | **Owned mutable loan**: $A(\rho)$ issued mutable loan $\ell$ ($r \in \rho$) to a $\mathsf{borrow}^m\ \ell\ v$ outside $A(\rho)$. **$A(\rho)$ cannot end while any `AMutLoan` is active.** (`child_av` is `_` unless `f<'a>() -> &'a mut &'a mut T` returns nested borrows in the same region `'a`). |
| `ASharedLoan (pm, L, v, child_av)` | $\mathsf{loan}^s\ L\ v\ av$ | **Owned shared loan**: $A(\rho)$ issued shared loan tags $L$ over value $v$ ($r \in \rho$). **$A(\rho)$ cannot end until all shared borrows in $L$ have ended.** |
| **`AIgnoredMutLoan (opt_l, child_av)`** | $\_\ (\text{wrapping } av)$ | **Ignored outer mutable loan wrapping an owned inner loan** (dual to `AIgnoredMutBorrow`). Created when expanding $\sigma : \mathord{\&}^{\text{'a}}\ \mathsf{mut}\ \mathord{\&}^{\text{'b}}\ \mathsf{mut}\ T$ into $\mathsf{borrow}^m\ \ell_0\ (\mathsf{borrow}^m\ \ell_1\ \sigma_1)$ inside $A(\text{'b})$: the outer loan $\ell_0$ belongs to `'a` $\notin \{\text{'b}\}$, so $A(\text{'b})$ records `AIgnoredMutLoan (Some l0, AMutLoan (l1, _))`. |
| `AIgnoredSharedLoan child_av` | $\_\ (\text{wrapping } av)$ | **Ignored outer shared loan wrapping an inner loan**: Created when expanding $\sigma : \mathord{\&}^{\text{'a}}\ \mathord{\&}^{\text{'b}}\ T$ inside $A(\text{'b})$. |
| `AEndedMutLoan { child; given_back; given_back_span }` | $\_\ (\text{ended})$ | **Ended mutable loan**: Replaces `AMutLoan (l, child)` when the environment ends $\mathsf{borrow}^m\ \ell\ v$ and returns $v$ to $A(\rho)$. If $v$ itself contains nested borrows belonging to $\rho$, they are projected into `given_back : typed_avalue`! |
| `AEndedSharedLoan (v, child_av)` | $\_\ (\text{ended})$ | **Ended shared loan**: Replaces `ASharedLoan (L, v, child_av)` once all shared borrows in $L$ have ended; keeps $v$ in case $v$ contains inner borrows. |
| `AEndedIgnoredMutLoan { child; given_back; given_back_span }` | — | **Ended ignored outer mutable loan**: Replaces `AIgnoredMutLoan (Some l0, child)` in $A(\text{'b})$ when the environment ends the outer borrow $\ell_0$ (returning $v_{\text{inner}} : \mathord{\&}^{\text{'b}}\ \mathsf{mut}\ T$); projects $v_{\text{inner}}$'s `'b`-borrows into `given_back`! |

#### Category 4: Symbolic Projectors (`ASymbolic of aproj`, [Values.ml:277-339](../supplementary/aeneas/compiler/Values.ml#L277-L339))
These represent **suspended projectors** over an unexpanded symbolic value $\sigma : \tau$ inside $A(\rho)$:

| Constructor | Paper Notation | Meaning |
|---|---|---|
| `AProjBorrows (σ, τ)` | $\mathsf{proj}^b_\rho(\sigma : \tau)$ | Suspended **borrow projector** over $\sigma : \tau$ in $A(\rho)$. Reduces to `ABorrow` / `AAdt` / `AIgnored` nodes as soon as $\sigma$ is expanded. |
| `AProjLoans (σ, given_back_list)` | $\mathsf{proj}^\ell_\rho(\sigma : \tau)$ | Suspended **loan projector** over $\sigma : \tau$ in $A(\rho)$. Reduces to `ALoan` / `AAdt` / `AIgnored` nodes if $\sigma$ is expanded; or accumulates `(msv, aproj)` pairs in `given_back_list` if unexpanded $\sigma$ was passed into child abstractions via `AProjBorrows` that subsequently ended. |
| `AEndedProjLoans (msv, given_back_list)` | $\_\ (\text{ended})$ | Ended loan projector (once all `AProjBorrows` intersecting $\sigma$ have ended). |
| `AEndedProjBorrows msv` | $\_\ (\text{ended})$ | Ended borrow projector (records the fresh symbolic value `msv` given back when $A(\rho)$ ended). |
| `AIgnoredProjBorrows` | $\_$ | Ignored projector placeholder. |

---

### 5.4 Deep Dive: Why Do `AIgnoredMutBorrow` and `AIgnoredMutLoan` Exist?

In the simplified paper rules without nested mutable borrows, a mutable borrow $\mathord{\&}^r\ \mathsf{mut}\ \tau$ never contains another mutable borrow $\mathord{\&}^{r'}\ \mathsf{mut}\ \tau'$ inside $\tau$, so projecting a borrow either captures it ($r \in \rho \implies \mathsf{borrow}^m\ \ell$) or ignores the entire subtree ($r \notin \rho \implies \_$).

In full Rust (and in Aeneas), **nested mutable borrows** like `ppx: &'a mut &'b mut u32` (where `'b : 'a`, so `'b` outlives `'a`) are legal and common. Here is the concrete scenario from [Values.ml:604-645](../supplementary/aeneas/compiler/Values.ml#L604-L645) showing why `AIgnoredMutBorrow` is essential:

1. **Initial state before calling `fn f<'a, 'b>(ppx: &'a mut &'b mut u32)`**:
   ```text
   x   -> VMutLoan l0
   px  -> VMutLoan l1
   ppx -> VMutBorrow l1 (VMutBorrow l0 0)   // type: &'a mut &'b mut u32
   ```
   Here $\ell_1$ is the outer borrow (`'a`) of `px`, and $\ell_0$ is the inner borrow (`'b`) of `x`.

2. **Projecting `ppx` into $A(\text{'a})$ and $A(\text{'b})$ during `f(move ppx)`**:
   - In **$A(\text{'a})$**: the outer region is `'a` $\in \{\text{'a}\}$ (owned), and the inner region is `'b` $\notin \{\text{'a}\}$ (ignored):
     ```text
     A('a) { AMutBorrow l1 (AIgnoredMutBorrow None AIgnored) }
     ```
   - In **$A(\text{'b})$** (which has parent $A(\text{'a})$ because `'b : 'a`): the outer region is `'a` $\notin \{\text{'b}\}$ (ignored!), and the inner region is `'b` $\in \{\text{'b}\}$ (owned!):
     ```text
     A('b) { AIgnoredMutBorrow (Some l1) (AMutBorrow l0 AIgnored) }
     ```

3. **Why did $A(\text{'b})$ have to remember `Some l1` in `AIgnoredMutBorrow`?**
   - Suppose the shorter lifetime `'a` now ends (`end_abstraction` on $A(\text{'a})$) so the caller can read `px` again.
   - During the call `f(move ppx)`, `f` had mutable access (`&'a mut`) to `px` (`&'b mut u32`), so `f` may have mutated `px` to point to a borrow derived from `x` ($\ell_0$)!
   - Therefore, when $A(\text{'a})$ ends $\ell_1$, it gives back a **fresh symbolic value** $\sigma_0 : \mathord{\&}^{\text{'b}}\ \mathsf{mut}\ \mathtt{u32}$ to `px` (`px -> σ0`).
   - Because $\sigma_0$ has type $\mathord{\&}^{\text{'b}}\ \mathsf{mut}\ \mathtt{u32}$ (region `'b`!), **who owns the backing loan for the borrow inside $\sigma_0$?** $A(\text{'b})$!
   - Because $A(\text{'b})$ recorded `AIgnoredMutBorrow (Some l1) (AMutBorrow l0 _)`, when $\ell_1$ ends and produces $\sigma_0$, $A(\text{'b})$ automatically replaces `AIgnoredMutBorrow (Some l1) ...` with:
     ```text
     A('b) {
       AEndedIgnoredMutBorrow {
         child      = AMutBorrow l0 AIgnored;
         given_back = AProjLoans (σ0 : &'b mut u32);   // <-- new loan projector for σ0!
       }
     }
     ```
   - When the caller subsequently dereferences `px` (`*px`), $\sigma_0$ expands to $\mathsf{borrow}^m\ \ell_2\ \sigma_1$, and `given_back` in $A(\text{'b})$ reduces to `AMutLoan l2 _`. Thus $A(\text{'b})$ now links $\mathsf{borrow}^m\ \ell_0$ to $\mathsf{loan}^m\ \ell_2$, keeping `x` ($\mathsf{loan}^m\ \ell_0$) locked for as long as the new `px` ($\mathsf{borrow}^m\ \ell_2\ \sigma_1$) is in use!

---

## 6. Summary Comparison: Concrete $\text{LLBC}$ vs. Symbolic $\text{LLBC}^\sharp$

| Dimension | Concrete $\text{LLBC}$ ([pdf/rules.tex](../pdf/rules.tex), [src/llbc/](../src/llbc/mod.rs), [lean-dev/](../lean-dev/LeanDev/LLBC/Semantics.lean)) | Symbolic $\text{LLBC}^\sharp$ ([supplementary/aeneas/compiler/](../supplementary/aeneas/compiler/Interpreter.ml)) |
|---|---|---|
| **Primary Goal** | Dynamic operational semantics for a single concrete execution | Static, modular borrow checker & functional translator for all executions |
| **Values ($v$ vs. $v^\sharp$)** | Concrete literals, pairs, sums, $\bot$, loans $\mathsf{loan}^{s,m}$, borrows $\mathsf{borrow}^{s,m,r}$ | Adds region-typed **symbolic values** $\sigma : \tau$ (`VSymbolic`) |
| **Environment ($\Omega$ vs. $\Omega^\sharp$)** | Partial map $id \rightharpoonup_{\text{fin}} v$ ($id ::= x \mid \_x$) | Ordered bindings $id \mapsto v^\sharp$ **plus Region Abstractions** $A_i(\rho)\{\vec{av}\}$ and `ended_regions` |
| **Types** | Region-erased types | Region-annotated types (`rty`) on symbolic values, projectors, and abstractions |
| **Operators (`uop`, `bop`)** | Compute concrete arithmetic/boolean result (`E-BinOp-Arith/Cmp`) | Return a **fresh symbolic value** $\sigma_{\text{res}}$ (`eval_unary_op_symbolic`, `eval_binary_op_symbolic`) |
| **Reorganization ($\hookrightarrow$)** | Non-deterministic `E-Reorg` over 4 loan/borrow rules | **Demand-driven** reorganization along place accesses + **lazy $\sigma$-expansion** + **`Reorg-End-Abs`** |
| **Ending a Borrow** | Restores the exact value $v$ held inside $\mathsf{borrow}^m\ \ell\ v$ to $\mathsf{loan}^m\ \ell$ | Ending `AMutBorrow l` inside $A(\rho)$ gives back a **fresh symbolic value** $\sigma_{\text{back}}$ to $\mathsf{loan}^m\ \ell$ |
| **Branching (`if`, `match`)** | Evaluates the single branch matching concrete `true`/`false` or `Left`/`Right` | Expands symbolic scrutinee $\sigma$ into **multiple symbolic states** and checks **all** branches |
| **Function Calls** | Inlines and executes callee body on a new stack frame (`E-Step-Call`) | **Modular (`E-Call-Symbolic`)**: instantiates signature regions $\rho_i$, creates $A_i(\rho_i)$ with $\mathsf{proj}^b_{\rho_i}$ (inputs) and $\mathsf{proj}^\ell_{\rho_i}(\sigma_{\text{ret}})$ (output) |
| **Loops (`loop s`)** | Step-indexed recursive unrolling (`E-Loop-Continue-Inner`) | **Fixed-point computation**: merges abstractions (`Merge-AbsMut`), joins states with markers ($|\cdot|, \vdots\cdot\vdots$), and collapses ($\searrow$) |

---

## 7. Codebase Navigation Guide for Symbolic $\text{LLBC}^\sharp$

If you want to inspect the implementation of any rule from the paper in [supplementary/aeneas/compiler/](../supplementary/aeneas/compiler/), use this direct lookup table:

- **Values, Symbolic Values, Projectors, Region Abstractions, Markers**:
  - [`symbolic_value`](../supplementary/aeneas/compiler/Values.ml#L63-L66), [`value`](../supplementary/aeneas/compiler/Values.ml#L69-L81), [`proj_marker`](../supplementary/aeneas/compiler/Values.ml#L181), [`aproj`](../supplementary/aeneas/compiler/Values.ml#L277-L339), [`avalue`](../supplementary/aeneas/compiler/Values.ml#L346-L358), [`aloan_content`](../supplementary/aeneas/compiler/Values.ml#L374-L537), [`aborrow_content`](../supplementary/aeneas/compiler/Values.ml#L548-L718), [`abs`](../supplementary/aeneas/compiler/Values.ml#L821-L843), [`symbolic_expansion`](../supplementary/aeneas/compiler/Values.ml#L871-L876) in [Values.ml](../supplementary/aeneas/compiler/Values.ml).
- **Environment State & Invariants**:
  - [`env_elem`](../supplementary/aeneas/compiler/Contexts.ml), [`eval_ctx`](../supplementary/aeneas/compiler/Contexts.ml) in [Contexts.ml](../supplementary/aeneas/compiler/Contexts.ml).
  - Borrow/loan matching, no-$\bot$-under-borrow, and typing invariants: [`check_invariants`](../supplementary/aeneas/compiler/Invariants.ml#L50-L377) in [Invariants.ml](../supplementary/aeneas/compiler/Invariants.ml).
- **Signature Region Hierarchy (Outlives Graph & SCCs)**:
  - [`compute_regions_hierarchy_for_sig`](../supplementary/aeneas/compiler/RegionsHierarchy.ml#L43-L299) in [RegionsHierarchy.ml](../supplementary/aeneas/compiler/RegionsHierarchy.ml).
- **Borrow & Loan Projectors ($\mathsf{proj}^b_\rho, \mathsf{proj}^\ell_\rho$)**:
  - [`apply_proj_borrows`](../supplementary/aeneas/compiler/InterpreterProjectors.ml#L94-L227), [`apply_proj_borrows_on_shared_borrow`](../supplementary/aeneas/compiler/InterpreterProjectors.ml#L15-L92), [`apply_proj_loans_on_symbolic_expansion`](../supplementary/aeneas/compiler/InterpreterProjectors.ml#L262-L316) in [InterpreterProjectors.ml](../supplementary/aeneas/compiler/InterpreterProjectors.ml).
- **Lazy Symbolic Expansion (`Reorg-Expand-*`)**:
  - [`apply_symbolic_expansion_to_target_avalues`](../supplementary/aeneas/compiler/InterpreterExpansion.ml#L51-L148), [`expand_symbolic_value_borrow`](../supplementary/aeneas/compiler/InterpreterExpansion.ml#L404-L444), [`expand_symbolic_bool`](../supplementary/aeneas/compiler/InterpreterExpansion.ml#L446-L470), [`expand_symbolic_adt`](../supplementary/aeneas/compiler/InterpreterExpansion.ml#L533-L564) in [InterpreterExpansion.ml](../supplementary/aeneas/compiler/InterpreterExpansion.ml).
- **Ending Borrows, Ending Region Abstractions (`Reorg-End-Abs`), and Merging Abstractions (`Le-MergeAbs`, `Merge-AbsMut`)**:
  - [`end_borrow`](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L1466), [`end_abstraction_borrows`](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L1170-L1320), [`end_proj_loans_symbolic`](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L1344-L1464), [`promote_reserved_mut_borrow`](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L1574-L1630), [`destructure_abs`](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L1631-L1800), [`merge_abstractions`](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L2850-L2914) in [InterpreterBorrows.ml](../supplementary/aeneas/compiler/InterpreterBorrows.ml).
- **Modular Function Calls (`E-Call-Symbolic`) & Top-Level `borrow_checks`**:
  - [`eval_function_call_symbolic_from_inst_sig`](../supplementary/aeneas/compiler/InterpreterStatements.ml#L1387-L1530) in [InterpreterStatements.ml](../supplementary/aeneas/compiler/InterpreterStatements.ml).
  - [`initialize_symbolic_context_for_fun`](../supplementary/aeneas/compiler/Interpreter.ml#L180-L263), [`evaluate_function_symbolic_synthesize_backward_from_return`](../supplementary/aeneas/compiler/Interpreter.ml#L277-L485), [`evaluate_function_symbolic`](../supplementary/aeneas/compiler/Interpreter.ml#L493-L623) in [Interpreter.ml](../supplementary/aeneas/compiler/Interpreter.ml).
- **Loop Joins (`Join-*`), Collapse ($\searrow$), and Fixed Points**:
  - Value join rules (`Join-MutBorrows`, `Join-Symbolic`, `Join-Bottom`): [`MakeJoinMatcher`](../supplementary/aeneas/compiler/InterpreterLoopsMatchCtxs.ml#L540-L864) in [InterpreterLoopsMatchCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsMatchCtxs.ml).
  - Environment join & collapse (`join_ctxs`, `collapse_ctx`, `reduce_ctx`): [`reduce_ctx_with_markers`](../supplementary/aeneas/compiler/InterpreterLoopsJoinCtxs.ml#L207-L328), [`collapse_ctx`](../supplementary/aeneas/compiler/InterpreterLoopsJoinCtxs.ml#L528-L537), [`join_ctxs`](../supplementary/aeneas/compiler/InterpreterLoopsJoinCtxs.ml#L656-L800) in [InterpreterLoopsJoinCtxs.ml](../supplementary/aeneas/compiler/InterpreterLoopsJoinCtxs.ml).
  - Loop entry fixed-point iteration: [`compute_loop_entry_fixed_point`](../supplementary/aeneas/compiler/InterpreterLoopsFixedPoint.ml#L388-L650) in [InterpreterLoopsFixedPoint.ml](../supplementary/aeneas/compiler/InterpreterLoopsFixedPoint.ml).

---

## 8. Worked Step-by-Step Examples: Function Calls, Resolving Abstractions, and Nested Abstractions

Before walking through concrete Rust programs, here is the exact **5-step resolution algorithm** (`end_abstraction_aux` in [InterpreterBorrows.ml:1004-1100](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L1004-L1100)) that Aeneas executes whenever a region abstraction $A(\rho)$ must be ended:

1. **Pin & Cycle Check**: Verify `abs.can_end = true` and add `AbsId abs_id` to the active reorganization `chain` (failing if a cycle is detected).
2. **End Parent Abstractions First (`end_abstractions_aux ... abs.parents`)**: Any shorter-lived parent abstraction $A_{\text{parent}}(\rho_p)$ (where $\rho$ outlives $\rho_p$, i.e. $\rho : \rho_p$) must be ended *before* $A(\rho)$ can end.
3. **End All Loans Owned by $A(\rho)$ (`end_abstraction_loans`)**:
   - For every concrete loan `AMutLoan l` or `ASharedLoan L` inside $A(\rho)$, recursively end the matching borrow $\ell$ in the environment (or if $\ell$ is inside another abstraction $A'(\rho')$, recursively end $A'(\rho')$ first!).
   - For every symbolic loan projector `AProjLoans (σ : τ)` inside $A(\rho)$, find any intersecting borrow projector `AProjBorrows (σ : τ')` in downstream abstractions, end those abstractions first, and mark `AProjLoans` as `AEndedProjLoans`.
4. **End All Borrows Held by $A(\rho)$ and Give Back Fresh Symbolic Values (`end_abstraction_borrows`)**:
   - Traverse $A(\rho)$ bottom-up:
   - Each `AMutBorrow (l, av)` generates a **fresh symbolic value** $\sigma_{\text{back}}$, transitions to `AEndedMutBorrow (σ_back, av)`, and gives $\sigma_{\text{back}}$ back to the waiting `VMutLoan l` in $\Omega^\sharp$ (and if any child abstraction holds `AIgnoredMutBorrow (Some l, child)`, updates it to `AEndedIgnoredMutBorrow` with `given_back = AProjLoans σ_back`).
   - Each `ASharedBorrow l` transitions to `AEndedSharedBorrow` and removes $\ell$ from its backing `VSharedLoan`.
   - Each `AProjBorrows (σ, τ)` generates a fresh $\sigma_{\text{back}}$, transitions to `AEndedProjBorrows σ_back`, and registers $\sigma_{\text{back}}$ in the upstream `AProjLoans` list.
5. **Mark Regions as Ended & Remove $A(\rho)$**: Add $\rho$ to $\Omega^\sharp.\mathsf{ended\_regions}$ and remove $A(\rho)$ from $\Omega^\sharp$.

---

### Example 1: Single-Region Function Call (`choose<'a>`) — Creating, Expanding, and Resolving an Abstraction

Consider calling a function `choose` that takes a boolean and two mutable references with the same lifetime `'a` and returns one of them:

```rust
fn choose<'a>(b: bool, x: &'a mut u32, y: &'a mut u32) -> &'a mut u32;

fn caller(b: bool) {
    let mut x = 10;
    let mut y = 20;
    let px = &mut x;
    let py = &mut y;
    let z = choose(b, move px, move py);
    *z = 99;
    let sum = x + y; // <-- forces resolution of choose's abstraction!
}
```

#### Step 1: Before the call `choose(b, move px, move py)`
Assume `b` is initialized with symbolic value $\sigma_b : \mathsf{bool}$. After evaluating `let px = &mut x; let py = &mut y;`:
```text
b  -> σ_b : bool
x  -> VMutLoan l0
y  -> VMutLoan l1
px -> VMutBorrow l0 10
py -> VMutBorrow l1 20
```

#### Step 2: Evaluating `let z = choose(b, move px, move py)` (`E-Call-Symbolic`)
1. `choose`'s signature has one region group $\rho_0 = \{\text{'a}\}$. Aeneas instantiates it with a fresh region $r_0$ ($\rho_0 = \{r_0\}$).
2. Moving `px` and `py` sets `px -> ⊥` and `py -> ⊥`.
3. Aeneas allocates a fresh symbolic return value $\sigma_{\text{ret}} : \mathord{\&}^{r_0}\ \mathsf{mut}\ \mathtt{u32}$.
4. Aeneas creates region abstraction $A_0(\{r_0\})$ by applying borrow projectors $\mathsf{proj}^b_{\{r_0\}}$ to the arguments and loan projector $\mathsf{proj}^\ell_{\{r_0\}}$ to $\sigma_{\text{ret}}$:
   - $\mathsf{proj}^b_{\{r_0\}}(\sigma_b : \mathsf{bool}) = \mathtt{AIgnored}$ (`_`)
   - $\mathsf{proj}^b_{\{r_0\}}(\mathtt{VMutBorrow}\ \ell_0\ 10 : \mathord{\&}^{r_0}\ \mathsf{mut}\ \mathtt{u32}) = \mathtt{AMutBorrow}(\ell_0, \mathtt{AIgnored})$
   - $\mathsf{proj}^b_{\{r_0\}}(\mathtt{VMutBorrow}\ \ell_1\ 20 : \mathord{\&}^{r_0}\ \mathsf{mut}\ \mathtt{u32}) = \mathtt{AMutBorrow}(\ell_1, \mathtt{AIgnored})$
   - $\mathsf{proj}^\ell_{\{r_0\}}(\sigma_{\text{ret}} : \mathord{\&}^{r_0}\ \mathsf{mut}\ \mathtt{u32}) = \mathtt{AProjLoans}(\sigma_{\text{ret}} : \mathord{\&}^{r_0}\ \mathsf{mut}\ \mathtt{u32})$
```text
b  -> σ_b : bool
x  -> VMutLoan l0
y  -> VMutLoan l1
px -> ⊥
py -> ⊥
A0({r0}) {
  AIgnored,
  AMutBorrow l0 _,
  AMutBorrow l1 _,
  AProjLoans (σ_ret : &r0 mut u32)
}
z  -> σ_ret : &r0 mut u32
```

#### Step 3: Expanding $\sigma_{\text{ret}}$ and Evaluating `*z = 99`
To dereference `*z` (or during greedy reference expansion right after the call), Aeneas expands $\sigma_{\text{ret}} : \mathord{\&}^{r_0}\ \mathsf{mut}\ \mathtt{u32} \mapsto \mathtt{VMutBorrow}\ \ell_2\ \sigma_1$ ($\ell_2, \sigma_1$ fresh).
- In `z`, $\sigma_{\text{ret}}$ becomes `VMutBorrow l2 σ1`.
- In $A_0(\{r_0\})$, `AProjLoans (σ_ret)` reduces in lockstep to `AMutLoan l2 _`.
- Then `*z = 99` overwrites $\sigma_1$ inside `VMutBorrow l2` with `99` (saving $\sigma_1$ in an anonymous variable `_u -> σ1`):
```text
x  -> VMutLoan l0
y  -> VMutLoan l1
A0({r0}) {
  AMutBorrow l0 _,
  AMutBorrow l1 _,
  AMutLoan l2 _
}
z  -> VMutBorrow l2 99
```

#### Step 4: Reading `x` in `let sum = x + y` — Demand-Driven Resolution of $A_0(\{r_0\})$
To evaluate `x + y`, Aeneas needs $\mathsf{imm}$ access to `x`:
1. **Conflict at `x`**: `x` contains `VMutLoan l0`, which blocks reading `x`. Aeneas calls `end_borrow l0`.
2. **Locate `l0`**: Borrow $\ell_0$ is an `AMutBorrow l0 _` inside abstraction $A_0(\{r_0\})$. Therefore, Aeneas must end the entire abstraction $A_0(\{r_0\})$ (`end_abstraction A0`).
3. **Step 3 of `end_abstraction A0` (End $A_0$'s loans first)**:
   - $A_0(\{r_0\})$ owns an active loan `AMutLoan l2 _`.
   - Before $A_0$ can end, it must end loan $\ell_2$ (`end_borrow l2`).
   - Borrow $\ell_2$ is at `z -> VMutBorrow l2 99`. Ending $\ell_2$ replaces `z` with `⊥` and gives `99` back to `AMutLoan l2` in $A_0$, turning it into `AEndedMutLoan { child = _; given_back = _; given_back_span = 99 }`:
   ```text
   A0({r0}) {
     AMutBorrow l0 _,
     AMutBorrow l1 _,
     AEndedMutLoan { given_back_span = 99 }
   }
   z  -> ⊥
   ```
4. **Step 4 of `end_abstraction A0` (End $A_0$'s borrows and give back fresh symbolic values)**:
   - Now $A_0$ has **no remaining active loans**.
   - Ending `AMutBorrow l0 _` generates a fresh symbolic value $\sigma_x : \mathtt{u32}$ and gives it back to `x` (`x -> σ_x`).
   - Ending `AMutBorrow l1 _` generates a fresh symbolic value $\sigma_y : \mathtt{u32}$ and gives it back to `y` (`y -> σ_y`).
5. **Step 5 of `end_abstraction A0` (Remove $A_0$)**:
   - $r_0$ is added to `ended_regions` and $A_0$ is removed from $\Omega^\sharp$:
   ```text
   x   -> σ_x : u32
   y   -> σ_y : u32
   z   -> ⊥
   sum -> σ_sum : u32   // result of σ_x + σ_y
   ```
   Notice that ending `x`'s loan $\ell_0$ automatically ended `z` ($\ell_2$) *and* restored both `x` and `y` with fresh symbolic values $\sigma_x, \sigma_y$ (reflecting that either `x` or `y` may have been mutated to `99` via `*z = 99`).

---

### Example 2: Chained Function Calls with Unexpanded Symbolic Tuples (`AProjLoans` $\leftrightarrow$ `AProjBorrows`)

This example (from [Values.ml:291-316](../supplementary/aeneas/compiler/Values.ml#L291-L316)) shows how abstractions interact when a function returns a composite value containing borrows (`(&'a mut u32, &'a mut u32)`) that is passed *directly* into another function with *two distinct lifetimes* (`'b` and `'c`):

```rust
fn make_pair<'a>(x: &'a mut u32, y: &'a mut u32) -> (&'a mut u32, &'a mut u32);
fn consume_pair<'b, 'c>(p: (&'b mut u32, &'c mut u32)) -> (&'b mut u32, &'c mut u32);

fn caller() {
    let mut x = 1;
    let mut y = 2;
    let p = make_pair(&mut x, &mut y);
    let q = consume_pair(move p);
    // Suppose we now end the first borrow q.0, then read x:
    let _ = x;
}
```

#### Step 1: After `let p = make_pair(&mut x, &mut y)` (before expanding `p`)
Suppose $\sigma_0 : (\mathord{\&}^{r_a}\ \mathsf{mut}\ \mathtt{u32},\ \mathord{\&}^{r_a}\ \mathsf{mut}\ \mathtt{u32})$ is the symbolic pair returned by `make_pair`:
```text
x -> VMutLoan l0
y -> VMutLoan l1
A0({ra}) {
  AMutBorrow l0 _,
  AMutBorrow l1 _,
  AProjLoans (σ0 : (&ra mut u32, &ra mut u32), [])
}
p -> σ0 : (&ra mut u32, &ra mut u32)
```

#### Step 2: After `let q = consume_pair(move p)`
`consume_pair` has **two independent region groups** $\rho_b = \{r_b\}$ and $\rho_c = \{r_c\}$ because `'b` and `'c` are not constrained to outlive each other. Moving `p` ($\sigma_0$) into `consume_pair` creates **two new abstractions** $A_1(\{r_b\})$ and $A_2(\{r_c\})$, each holding an `AProjBorrows` over $\sigma_0$ (typed with `consume_pair`'s signature regions $r_b, r_c$) and an `AProjLoans` over the returned $\sigma_1 : (\mathord{\&}^{r_b}\ \mathsf{mut}\ \mathtt{u32},\ \mathord{\&}^{r_c}\ \mathsf{mut}\ \mathtt{u32})$:
```text
x -> VMutLoan l0
y -> VMutLoan l1
A0({ra}) {
  AMutBorrow l0 _,
  AMutBorrow l1 _,
  AProjLoans (σ0 : (&ra mut u32, &ra mut u32), [])
}
p -> ⊥
A1({rb}) {
  AProjBorrows (σ0 : (&rb mut u32, &rc mut u32)),
  AProjLoans   (σ1 : (&rb mut u32, &rc mut u32), [])
}
A2({rc}) {
  AProjBorrows (σ0 : (&rb mut u32, &rc mut u32)),
  AProjLoans   (σ1 : (&rb mut u32, &rc mut u32), [])
}
q -> σ1 : (&rb mut u32, &rc mut u32)
```
Notice how **one** loan projector `AProjLoans(σ0)` in $A_0(\{r_a\})$ is now split across **two** borrow projectors `AProjBorrows(σ0)` in $A_1(\{r_b\})$ and $A_2(\{r_c\})$!

#### Step 3: Reading `x` (`let _ = x`) — Ending Intersecting Projectors Across $A_0, A_1, A_2$
When `let _ = x` requires ending `VMutLoan l0`:
1. `l0` is inside $A_0(\{r_a\})$, so Aeneas calls `end_abstraction A0`.
2. $A_0$ contains an active loan projector `AProjLoans (σ0)`. Aeneas calls `end_proj_loans_symbolic` ([InterpreterBorrows.ml:1344-1464](../supplementary/aeneas/compiler/InterpreterBorrows.ml#L1344-L1464)), which searches $\Omega^\sharp$ for any `AProjBorrows (σ0, _)` whose projected type intersects $\{r_a\}$.
3. **First intersection ($A_1(\{r_b\})$)**:
   - Aeneas calls `end_abstraction A1`.
   - $A_1$ first ends its own `AProjLoans (σ1)` (since $\sigma_1$ is only in `q` in the regular environment, `AProjLoans (σ1)` in $A_1$ becomes `AEndedProjLoans`, and $r_b$ is added to `ended_regions`, invalidating the first component of `q`).
   - Next, $A_1$ ends its `AProjBorrows (σ0, (&rb mut u32, &rc mut u32))`: it generates a fresh given-back symbolic value $\sigma_{\text{back}, 1}$ and appends $(\sigma_{\text{back}, 1},\ \mathtt{AProjBorrows}(\dots))$ to $A_0$'s `AProjLoans(σ0)` accumulation list (`give_back_symbolic_value`).
   - $A_1(\{r_b\})$ is removed from $\Omega^\sharp$.
4. **Second intersection ($A_2(\{r_c\})$)**:
   - `end_proj_loans_symbolic` re-checks $\sigma_0$ and finds the remaining `AProjBorrows (σ0)` in $A_2(\{r_c\})$.
   - Aeneas calls `end_abstraction A2`, which ends $A_2$'s `AProjLoans (σ1)`, generates a second fresh symbolic value $\sigma_{\text{back}, 2}$, appends it to $A_0$'s `AProjLoans(σ0)` list, and removes $A_2(\{r_c\})$.
5. **Finishing $A_0(\{r_a\})$**:
   - Now **no** `AProjBorrows (σ0)` remain anywhere in $\Omega^\sharp$, so $A_0$'s `AProjLoans (σ0)` transitions to `AEndedProjLoans (σ0, [σ_back1; σ_back2])`.
   - Finally, $A_0$ ends `AMutBorrow l0 _` and `AMutBorrow l1 _`, giving fresh symbolic values back to `x` and `y`, and removes $A_0$.

---

### Example 3: Nested Borrows & Parent/Child Abstractions (`&'a mut &'b mut u32` and `AIgnoredMutBorrow`)

Consider a function that takes a **nested mutable reference** `ppx: &'a mut &'b mut u32` (for instance, re-pointing an iterator or cursor reference `px` to a sub-element while keeping the underlying target borrowed for `'b`):

```rust
// Implicitly requires 'b : 'a ('b outlives 'a) because &'b mut u32 is behind &'a mut
fn advance<'a, 'b>(ppx: &'a mut &'b mut u32);

fn caller() {
    let mut x = 0;
    let mut px = &mut x;       // px : &'b mut u32 (borrows x as l0)
    let ppx = &mut px;         // ppx: &'a mut &'b mut u32 (borrows px as l1)
    advance(move ppx);

    // Phase A: Access `px` (requires ending 'a, but NOT 'b!)
    *px = 42;

    // Phase B: Access `x` (requires ending 'b as well!)
    let final_x = x;
}
```

#### Step 1: State Before `advance(move ppx)`
```text
x   -> VMutLoan l0
px  -> VMutLoan l1
ppx -> VMutBorrow l1 (VMutBorrow l0 0)
```

#### Step 2: Evaluating `advance(move ppx)` — Creating Parent/Child Abstractions
1. **Region Hierarchy ([RegionsHierarchy.ml](../supplementary/aeneas/compiler/RegionsHierarchy.ml))**: Because `&'a mut &'b mut u32` is well-formed only if `'b : 'a` (`'b` outlives `'a`), Aeneas creates two region groups $\rho_a = \{r_a\}$ and $\rho_b = \{r_b\}$ where **$A_0(\{r_a\})$ is a parent of $A_1(\{r_b\})$** (`A1.parents = {A0}`).
2. **Projecting `ppx` into $A_0(\{r_a\})$ and $A_1(\{r_b\})$**:
   - In **$A_0(\{r_a\})$** (shorter-lived outer region $r_a$): owns outer borrow $\ell_1$ ($r_a \in \{r_a\}$), ignores inner borrow $\ell_0$ ($r_b \notin \{r_a\}$):
     $$\mathsf{proj}^b_{\{r_a\}}(\mathtt{ppx}) = \mathtt{AMutBorrow}\ \ell_1\ (\mathtt{AIgnoredMutBorrow}\ \mathtt{None}\ \mathtt{AIgnored})$$
   - In **$A_1(\{r_b\})$** (longer-lived inner region $r_b$, `parents = {A0}`): ignores outer borrow $\ell_1$ ($r_a \notin \{r_b\}$) *but records `Some l1`*, and owns inner borrow $\ell_0$ ($r_b \in \{r_b\}$):
     $$\mathsf{proj}^b_{\{r_b\}}(\mathtt{ppx}) = \mathtt{AIgnoredMutBorrow}\ (\mathtt{Some}\ \ell_1)\ (\mathtt{AMutBorrow}\ \ell_0\ \mathtt{AIgnored})$$

```text
x   -> VMutLoan l0
px  -> VMutLoan l1
ppx -> ⊥
A0({ra}, parents={}) {
  AMutBorrow l1 (AIgnoredMutBorrow None _)
}
A1({rb}, parents={A0}) {
  AIgnoredMutBorrow (Some l1) (AMutBorrow l0 _)
}
```

#### Step 3: Phase A — Evaluating `*px = 42` (Ending $A_0(\{r_a\})$ While Keeping $A_1(\{r_b\})$ Alive!)
To evaluate `*px = 42`, Aeneas needs $\mathsf{mut}$ access to `*px`:
1. **Conflict at `px`**: `px` holds `VMutLoan l1`. Aeneas calls `end_borrow l1`.
2. **Locate `l1`**: `l1` is owned by $A_0(\{r_a\})$, so Aeneas calls `end_abstraction A0`.
   *(Note: $A_0$ has no parents and no active loans, so $A_0$ can end without ending $A_1(\{r_b\})$!)*
3. **Ending `AMutBorrow l1` in $A_0(\{r_a\})$**:
   - Aeneas generates a fresh symbolic value $\sigma_0 : \mathord{\&}^{r_b}\ \mathsf{mut}\ \mathtt{u32}$ to give back to $\ell_1$.
   - `give_back_value l1 σ0` does **two** things across $\Omega^\sharp$:
     1. In `px`, it replaces `VMutLoan l1` with $\sigma_0 : \mathord{\&}^{r_b}\ \mathsf{mut}\ \mathtt{u32}$.
     2. In $A_1(\{r_b\})$, it finds `AIgnoredMutBorrow (Some l1) (AMutBorrow l0 _)` and replaces it with **`AEndedIgnoredMutBorrow`**, injecting a **loan projector** `AProjLoans (σ0 : &rb mut u32)` into `given_back`!
   - $A_0(\{r_a\})$ is removed from $\Omega^\sharp$:
   ```text
   x   -> VMutLoan l0
   px  -> σ0 : &rb mut u32
   ppx -> ⊥
   A1({rb}, parents={}) {
     AEndedIgnoredMutBorrow {
       child      = AMutBorrow l0 _;
       given_back = AProjLoans (σ0 : &rb mut u32);
     }
   }
   ```
4. **Dereferencing `*px = 42`**:
   - Accessing `*px` expands $\sigma_0 : \mathord{\&}^{r_b}\ \mathsf{mut}\ \mathtt{u32} \mapsto \mathtt{VMutBorrow}\ \ell_2\ \sigma_1$.
   - In $A_1(\{r_b\})$, `AProjLoans (σ0)` reduces to `AMutLoan l2 _`.
   - Writing `42` to `*px` updates `px -> VMutBorrow l2 42`:
   ```text
   x   -> VMutLoan l0
   px  -> VMutBorrow l2 42
   ppx -> ⊥
   A1({rb}, parents={}) {
     AEndedIgnoredMutBorrow {
       child      = AMutBorrow l0 _;
       given_back = AMutLoan l2 _;
     }
   }
   ```
   Look at $A_1(\{r_b\})$: it now holds both `AMutBorrow l0` (locking `x`) and `AMutLoan l2` (lent to the new `px`)!

#### Step 4: Phase B — Evaluating `let final_x = x` (Ending $A_1(\{r_b\})$)
Now the caller reads `x`:
1. `x` holds `VMutLoan l0`, which is inside $A_1(\{r_b\})$, triggering `end_abstraction A1`.
2. $A_1(\{r_b\})$ first ends its active loan `AMutLoan l2 _`, which ends `px -> VMutBorrow l2 42` (`px -> ⊥`).
3. Next, $A_1(\{r_b\})$ ends its borrow `AMutBorrow l0 _`, giving a fresh symbolic value $\sigma_x : \mathtt{u32}$ back to `x` (`x -> σ_x`).
4. $A_1(\{r_b\})$ is removed, and `final_x` gets $\sigma_x$.

*(What if the caller had tried to read `x` **before** Phase A, while $A_0(\{r_a\})$ was still alive? Reading `x` would call `end_abstraction A1`, and Step 2 of `end_abstraction A1` (`end_abstractions_aux ... A1.parents`) would **automatically end the parent abstraction $A_0(\{r_a\})$ first**, then end $A_1(\{r_b\})$!)*

---

### Example 4: Borrow-Checking a Function Body & Catching Missing Outlives Constraints (`SynthInput` & `SynthRet`)

Finally, let us trace how Aeneas borrow-checks a function definition itself (`evaluate_function_symbolic` in [Interpreter.ml:180-485](../supplementary/aeneas/compiler/Interpreter.ml#L180-L485)), and see how pinned abstractions (`can_end = false`) catch illegal lifetime relationships:

```rust
// Suppose the programmer writes this WITHOUT declaring `'a : 'b`:
fn bad_reborrow<'a, 'b>(x: &'a mut u32) -> &'b mut u32 {
    &mut *x
}
```

1. **Step 1: Initialize Symbolic Context (`initialize_symbolic_context_for_fun`)**:
   - Create fresh input symbolic value $\sigma_0 : \mathord{\&}^{\text{'a}}\ \mathsf{mut}\ \mathtt{u32}$ for parameter `x`.
   - Create **pinned input abstractions** (`can_end = false`) for each signature region group ($\rho_a = \{\text{'a}\}$ and $\rho_b = \{\text{'b}\}$, with no parent relation because `'a : 'b` is not declared):
     ```text
     A_in('a, can_end=false) { AProjLoans (σ0 : &'a mut u32) }
     A_in('b, can_end=false) { AIgnored }
     x   -> σ0 : &'a mut u32
     ret -> ⊥
     ```
2. **Step 2: Symbolically Execute the Body (`ret = &mut *x`)**:
   - Dereferencing `*x` expands $\sigma_0 \mapsto \mathtt{VMutBorrow}\ \ell_0\ \sigma_1$, reducing `AProjLoans (σ0)` in `A_in('a)` to `AMutLoan l0 _`.
   - Evaluating `&mut *x` creates a reborrow $\ell_1$ inside $\ell_0$:
     ```text
     A_in('a, can_end=false) { AMutLoan l0 _ }
     A_in('b, can_end=false) { AIgnored }
     x   -> VMutBorrow l0 (VMutLoan l1)
     ret -> VMutBorrow l1 σ1
     ```
3. **Step 3: Pop Frame & Project Return Value into `SynthRet` (`consume_return_value`)**:
   - Move `ret` out and project it (with return type $\mathord{\&}^{\text{'b}}\ \mathsf{mut}\ \mathtt{u32}$) into a return abstraction `A_ret('b)`:
     ```text
     A_in('a,  can_end=false) { AMutLoan l0 _ }
     A_in('b,  can_end=false) { AIgnored }
     x -> VMutBorrow l0 (VMutLoan l1)
     A_ret('b, can_end=false) { AMutBorrow l1 _ }
     ```
4. **Step 4: End Input Abstractions One Region Group at a Time**:
   - Aeneas tests ending lifetime `'a`: it sets `can_end = true` **only** on `A_in('a)`, `A_ret('a)` (if any), and regions outlived by `'a` (`ancestors_regions` of `'a`, which is $\emptyset$ because `'a : 'b` was not declared!). Crucially, **`A_ret('b)` remains pinned (`can_end = false`)**.
   - Now Aeneas calls `end_abstraction A_in('a)`:
     1. `A_in('a)` must end its active loan `AMutLoan l0 _`.
     2. Ending $\ell_0$ attempts to end `x -> VMutBorrow l0 (VMutLoan l1)`.
     3. Because `VMutBorrow l0` contains an inner loan `VMutLoan l1`, Aeneas must first end loan $\ell_1$ (`end_borrow l1`).
     4. Borrow $\ell_1$ is inside `A_ret('b)` (`AMutBorrow l1 _`), so Aeneas calls `end_abstraction A_ret('b)`.
     5. **`A_ret('b)` has `can_end = false` $\implies$ `craise "Can't end abstraction A_ret('b) as it is set as non-endable"`!**
   - Conversely, if the signature declares `'a : 'b`, then `'b` is in the ancestor set of `'a`, so `A_ret('b)` *is* unpinned (`can_end = true`) when ending `A_in('a)`, and verification succeeds!
