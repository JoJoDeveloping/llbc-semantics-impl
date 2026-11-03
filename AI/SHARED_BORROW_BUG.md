# Duplicate Shared Borrow Bug in Aeneas and Formalization Fix for arXiv:2404.02680

This document provides:
1. An overview of the bug found in Aeneas (`InterpAbs.ml:941`) and its counterpart in the paper *Sound Borrow-Checking for Rust via Symbolic Semantics* ([arXiv:2404.02680](file:///usr/local/google/home/jhostert/internship/aeneas/haoyi/2404.02680.pdf), Figure 48, p. 83).
2. The Rust source and LLBC AST of the counterexample.
3. A step-by-step trace through the $\text{LLBC}^\#$ operational semantics showing how the joined state $\Omega_j$ gets stuck during collapse ($\searrow$).
4. The proposed rule fixes for Figure 48 and Figure 39 of the paper.
5. An explanation of how the rules handle both the 1-argument `freeze(px)` and 2-argument `freeze(px, ry)` variants, along with their mapping to the OCaml implementation.
6. The formal soundness proof showing that the new rules preserve Lemma E.3, Lemma E.4, and Theorem 5.1 (`Join-Collapse-Le`).

---

## 1. Overview of the Bug

When branching control-flow paths merge, Aeneas joins the symbolic evaluation contexts $\Omega_0$ and $\Omega_1$ into a joined context $\Omega_j = \Omega_0 \sqcup \Omega_1$ using projection markers ($\fbox{$\cdot$}$ for left, $\dashbox{$\cdot$}$ for right). Afterwards, it simplifies $\Omega_j$ via **collapse** ($\searrow$) and **merge abstractions** ($\bowtie$) to eliminate all markers and restore a valid marker-free $\text{LLBC}^\#$ environment.

### In the Aeneas Implementation
In `InterpAbs.ml` (lines 927–946 prior to fix):
```ocaml
let bids0, bids1 =
  ( MarkedBorrowId.Set.of_list (List.map fst (List.map tavalue_to_borrow_id avalues0)),
    MarkedBorrowId.Set.of_list (List.map fst (List.map tavalue_to_borrow_id avalues1)) )
in
let common_bids = MarkedBorrowId.Set.inter bids0 bids1 in
if not (MarkedBorrowId.Set.is_empty common_bids) then
  [%internal_error] span (* Line 941 *)
```
When two abstractions $A_0$ and $A_1$ being merged both contain a shared borrow with the *same marker* (e.g. `(PLeft, bid)`), the implementation threw an internal error because it only expected duplicate borrows to carry dual markers (`PLeft` vs `PRight`) or to be distinct.

### In the Paper ([arXiv:2404.02680](file:///usr/local/google/home/jhostert/internship/aeneas/haoyi/2404.02680.pdf))
In **Figure 48 (p. 83, *Rules to Collapse States*)**:
- Rule `Collapse-Dup-SharedBorrow` pairs a left-marked borrow $\fbox{\text{borrow}^s\,\ell}$ with a right-marked borrow $\dashbox{\text{borrow}^s\,\ell}$ (modulo a typographical error in the paper which wrote $\text{borrow}^m$ instead of $\text{borrow}^s$).
- There is **no rule** to collapse two identical same-marked shared borrows ($\fbox{\text{borrow}^s\,\ell}$ and $\fbox{\text{borrow}^s\,\ell}$, or $\dashbox{\text{borrow}^s\,\ell}$ and $\dashbox{\text{borrow}^s\,\ell}$) within or across abstractions.
- Consequently, any program that duplicates a shared borrow in one branch while performing an operation requiring abstraction synthesis in the other branch produces duplicate marked shared borrows that cannot be eliminated by $\searrow$.

---

## 2. Counterexample Program

### 2.1 Rust Source Code

We consider two variants:
- **Variant A (1-argument `freeze`)**: Matches [`ptrs-example/src/shared_borrow_bug.rs`](file:///usr/local/google/home/jhostert/internship/aeneas/haoyi/ptrs-example/src/shared_borrow_bug.rs).
- **Variant B (2-argument `freeze`)**: Explicitly passes `ry` into `freeze`, introducing both left- and right-marked borrows for loan $\ell_y$.

```rust
// Variant B: 2-argument freeze
fn freeze<'a>(x: &'a mut i32, _y: &'a i32) -> &'a i32 {
    let px = &*x;
    px
}

pub fn dup_shared_borrow(b: bool) -> i32 {
    let mut x = 0;
    let y = 1;
    let ry = &y;
    let (s1, s2) = if b {
        (ry, ry) // Both s1 and s2 borrow y directly
    } else {
        let px = &mut x;
        let q = freeze(px, ry); // Region abstraction consumes px and ry, produces q
        (q, q)
    };
    *s1 + *s2
}
```

### 2.2 LLBC Representation

Using the LLBC syntax of Figure 12 (p. 32):

```text
fn freeze<'a>(x : &'a mut i32, y : &'a i32)()(ret : &'a i32) {
    px := &(*x);
    ret := move px
}

fn dup_shared_borrow<>(b : bool)(x, y : i32, ry, s1, s2, p, q : &'_ i32, px : &'_ mut i32)(ret : i32) {
    x := 0_i32;
    y := 1_i32;
    ry := &y;
    if copy b then {
        s1 := copy ry;
        s2 := copy ry
    } else {
        px := &mut x;
        q := freeze(move px, copy ry);
        s1 := copy q;
        s2 := move q
    };
    ret := (*s1) + (*s2)
}
```

---

## 3. Symbolic Semantics Trace to Stuck State

### 3.1 Environments Before Join

#### Prior to Branching ($\Omega_{\text{pre}}$)
Variable $y$ is shared-loaned under id $\ell_y$:
$$\Omega_{\text{pre}} = \bigl\{ x \mapsto 0,\; y \mapsto \text{loan}^s\,\ell_y\,1,\; ry \mapsto \text{borrow}^s\,\ell_y \bigr\}$$

#### End of `then` Branch ($\Omega_0$)
Both $s_1$ and $s_2$ hold copies of $\text{borrow}^s\,\ell_y$:
$$\Omega_0 = \bigl\{ x \mapsto 0,\; y \mapsto \text{loan}^s\,\ell_y\,1,\; ry \mapsto \text{borrow}^s\,\ell_y,\; s_1 \mapsto \text{borrow}^s\,\ell_y,\; s_2 \mapsto \text{borrow}^s\,\ell_y \bigr\}$$

#### End of `else` Branch ($\Omega_1$)
Borrowing $x$ creates mutable loan $\ell_x$. Calling `freeze` consumes $\text{borrow}^m\,\ell_x\,0$ and $\text{borrow}^s\,\ell_y$, generating call abstraction $A_f$ with fresh return shared loan $\ell_q$:
$$\Omega_1 = \bigl\{ x \mapsto \text{loan}^m\,\ell_x,\; y \mapsto \text{loan}^s\,\ell_y\,1,\; ry \mapsto \text{borrow}^s\,\ell_y,\; s_1 \mapsto \text{borrow}^s\,\ell_q,\; s_2 \mapsto \text{borrow}^s\,\ell_q,\; A_f \bigr\}$$
where:
$$A_f = A_f\,\bigl\{ \text{borrow}^m\,\ell_x\,\_,\; \text{borrow}^s\,\ell_y,\; \text{loan}^s\,\ell_q\,\sigma_q \bigr\}$$

---

### 3.2 Join: $\Omega_0 \sqcup \Omega_1 \leadsto \Omega_j$

Applying the join rules (Figures 45 and 46, pp. 81–82):
1. **Variable $x$ (`Join-Other-MutLoan` + `Join-MutLoans`)**:
   Joining $0$ and $\text{loan}^m\,\ell_x$ introduces fresh $\ell'_x, \ell_{x2}$ and abstractions:
   - $\fbox{A_{x0}} = A_{x0}\,\{ \fbox{\text{borrow}^m\,\ell'_x\,\_} \}$
   - $A_x = A_x\,\{ \fbox{\text{loan}^m\,\ell'_x},\; \dashbox{\text{loan}^m\,\ell_x},\; \text{borrow}^m\,\ell_{x2}\,\_ \}$
   - Environment maps $x \mapsto \text{loan}^m\,\ell_{x2}$.
2. **Variables $y, ry$ (`Join-Same`)**:
   Unchanged: $y \mapsto \text{loan}^s\,\ell_y\,1,\; ry \mapsto \text{borrow}^s\,\ell_y$.
3. **Variable $s_1$ (`Join-SharedBorrows`)**:
   Joining $\text{borrow}^s\,\ell_y$ with $\text{borrow}^s\,\ell_q$ yields $s_1 \mapsto \text{borrow}^s\,\ell_{s1}$ and fresh abstraction:
   $$A_{s1}\,\bigl\{ \fbox{\text{borrow}^s\,\ell_y},\; \dashbox{\text{borrow}^s\,\ell_q},\; \text{loan}^s\,\ell_{s1}\,\sigma_1 \bigr\}$$
4. **Variable $s_2$ (`Join-SharedBorrows`)**:
   Joining $\text{borrow}^s\,\ell_y$ with $\text{borrow}^s\,\ell_q$ yields $s_2 \mapsto \text{borrow}^s\,\ell_{s2}$ and fresh abstraction:
   $$A_{s2}\,\bigl\{ \fbox{\text{borrow}^s\,\ell_y},\; \dashbox{\text{borrow}^s\,\ell_q},\; \text{loan}^s\,\ell_{s2}\,\sigma_2 \bigr\}$$
5. **Existing abstraction $A_f$ (`Join-AbsRight`)**:
   Because $A_f \in \Omega_1 \setminus \Omega_0$, all its contents receive the right marker:
   $$\dashbox{A_f} = A_f\,\bigl\{ \dashbox{\text{borrow}^m\,\ell_x\,\_},\; \dashbox{\text{borrow}^s\,\ell_y},\; \dashbox{\text{loan}^s\,\ell_q\,\sigma_q} \bigr\}$$

---

### 3.3 Collapse Phase ($\searrow$) Getting Stuck

The collapse process attempts to eliminate all markers:
1. Merging $A_{x0}$, $A_x$, and $A_f$ via `Collapse-Merge-Abs`, `MergeAbs-Mut-MarkedLeft`, and `MergeAbs-Mut-MarkedRight` successfully eliminates $\ell'_x$ and $\ell_x$, resulting in:
   $$A_{xf} = A_{xf}\,\bigl\{ \text{borrow}^m\,\ell_{x2}\,\_,\; \dashbox{\text{borrow}^s\,\ell_y},\; \dashbox{\text{loan}^s\,\ell_q\,\sigma_q} \bigr\}$$
2. Merging $A_{xf}$ with $A_{s1}$ eliminates $\dashbox{\text{borrow}^s\,\ell_q}$ against $\dashbox{\text{loan}^s\,\ell_q\,\sigma_q}$ using `MergeAbs-Shared-MarkedRight`:
   $$A_1 = A_1\,\bigl\{ \text{borrow}^m\,\ell_{x2}\,\_,\; \fbox{\text{borrow}^s\,\ell_y},\; \dashbox{\text{borrow}^s\,\ell_y},\; \dashbox{\text{loan}^s\,\ell_q\,\sigma_q},\; \text{loan}^s\,\ell_{s1}\,\sigma_1 \bigr\}$$
3. Merging $A_1$ with $A_{s2}$ eliminates the second $\dashbox{\text{borrow}^s\,\ell_q}$ against $\dashbox{\text{loan}^s\,\ell_q\,\sigma_q}$. However, both $A_1$ and $A_{s2}$ contain $\fbox{\text{borrow}^s\,\ell_y}$.
   - Unioning the elements yields:
     $$A_{\text{merged}} = A_{\text{merged}}\,\bigl\{ \text{borrow}^m\,\ell_{x2}\,\_,\; \mathbf{\fbox{\text{borrow}^s\,\ell_y}},\; \mathbf{\fbox{\text{borrow}^s\,\ell_y}},\; \dashbox{\text{borrow}^s\,\ell_y},\; \dots \bigr\}$$
   - Applying `Collapse-Dup-SharedBorrow` pairs one $\fbox{\text{borrow}^s\,\ell_y}$ with the single $\dashbox{\text{borrow}^s\,\ell_y}$, producing an unmarked $\text{borrow}^s\,\ell_y$.
   - **The second $\fbox{\text{borrow}^s\,\ell_y}$ remains without a dual partner and cannot be eliminated.**
   - Since $\Omega$ still contains marked values ($\fbox{\cdot}$), the collapse cannot produce a valid marker-free $\text{LLBC}^\#$ environment. **Evaluation is stuck.**

---

## 4. Proposed Formal Rules

To resolve this issue, the paper's collapse relations must include rules to deduplicate shared borrows carrying the **same marker**.

### 4.1 Fix 1: Same-Marker Shared Borrow Deduplication

In **Figure 48 (p. 83, *Rules to Collapse States*)**, correct the typo in `Collapse-Dup-SharedBorrow` and add `Collapse-Same-SharedBorrow`:

$$\frac{}{\Omega, A \cup \{ \fbox{\text{borrow}^s\,\ell}, \dashbox{\text{borrow}^s\,\ell} \} \searrow \Omega, A \cup \{ \text{borrow}^s\,\ell \}} \quad \text{\sc (Collapse-Dup-SharedBorrow)}$$

$$\frac{}{\Omega, A \cup \{ \fbox{\text{borrow}^s\,\ell}, \fbox{\text{borrow}^s\,\ell} \} \searrow \Omega, A \cup \{ \fbox{\text{borrow}^s\,\ell} \}} \quad \text{\sc (Collapse-Same-SharedBorrow-Left)}$$

$$\frac{}{\Omega, A \cup \{ \dashbox{\text{borrow}^s\,\ell}, \dashbox{\text{borrow}^s\,\ell} \} \searrow \Omega, A \cup \{ \dashbox{\text{borrow}^s\,\ell} \}} \quad \text{\sc (Collapse-Same-SharedBorrow-Right)}$$

Equivalently, during binary abstraction merge $\vdash A_0 \bowtie A_1 = A$ (matching the implementation in `InterpAbs.ml`):

$$\frac{\vdash (A_0 \cup \{\fbox{\text{borrow}^s\,\ell}\}) \bowtie A_1 = A}{\vdash (A_0 \cup \{\fbox{\text{borrow}^s\,\ell}\}) \bowtie (A_1 \cup \{\fbox{\text{borrow}^s\,\ell}\}) = A} \quad \text{\sc (MergeAbs-Dup-SharedBorrow-Left)}$$

$$\frac{\vdash (A_0 \cup \{\dashbox{\text{borrow}^s\,\ell}\}) \bowtie A_1 = A}{\vdash (A_0 \cup \{\dashbox{\text{borrow}^s\,\ell}\}) \bowtie (A_1 \cup \{\dashbox{\text{borrow}^s\,\ell}\}) = A} \quad \text{\sc (MergeAbs-Dup-SharedBorrow-Right)}$$

### 4.2 Fix 2: Eliminating Shared Borrow Markers Against Unmarked Loans

In programs where loan $\ell$ is live and unmarked in $\Omega$ (e.g. `loan}^s\,\ell\,v \in \Omega$ from variable $y$), but borrow $\ell$ appears marked in an abstraction without an opposing marked borrow, the marker can be soundly removed:

$$\frac{\text{loan}^s\,\ell\,v \in \Omega}{\Omega, A \cup \{ \fbox{\text{borrow}^s\,\ell} \} \searrow \Omega, A \cup \{ \text{borrow}^s\,\ell \}} \quad \text{\sc (Collapse-Unmarked-SharedLoan-Left)}$$

$$\frac{\text{loan}^s\,\ell\,v \in \Omega}{\Omega, A \cup \{ \dashbox{\text{borrow}^s\,\ell} \} \searrow \Omega, A \cup \{ \text{borrow}^s\,\ell \}} \quad \text{\sc (Collapse-Unmarked-SharedLoan-Right)}$$

### 4.3 Fix 3: Eliminating Unreferenced Marked Shared Loans

When marked shared loans inside abstractions have had all their borrows eliminated:

$$\frac{\text{no borrow}^{s,r}\,\ell \in \Omega}{\Omega, A \cup \{ \fbox{\text{loan}^s\,\ell\,v} \} \searrow \Omega, A} \quad \text{\sc (Collapse-Elim-SharedLoan-Left)}$$

$$\frac{\text{no borrow}^{s,r}\,\ell \in \Omega}{\Omega, A \cup \{ \dashbox{\text{loan}^s\,\ell\,v} \} \searrow \Omega, A} \quad \text{\sc (Collapse-Elim-SharedLoan-Right)}$$

---

## 5. Applicability to 1-Arg vs 2-Arg `freeze`

| Program Variant | Borrows for $\ell_y$ in joined abstractions | Deduplication Rule Applied | Marker Removal Rule Applied |
| :--- | :--- | :--- | :--- |
| **2-arg `freeze(px, ry)`** | $\fbox{\text{borrow}^s\,\ell_y}, \fbox{\text{borrow}^s\,\ell_y}, \dashbox{\text{borrow}^s\,\ell_y}$ | `Collapse-Same-SharedBorrow-Left` merges the two left-marked borrows | `Collapse-Dup-SharedBorrow` pairs left and right markers into unmarked $\text{borrow}^s\,\ell_y$ |
| **1-arg `freeze(px)`** | $\fbox{\text{borrow}^s\,\ell_y}, \fbox{\text{borrow}^s\,\ell_y}$ | `Collapse-Same-SharedBorrow-Left` merges the two left-marked borrows | `Collapse-Unmarked-SharedLoan-Left` strips the remaining marker using $y \mapsto \text{loan}^s\,\ell_y\,1 \in \Omega$ |

### Mapping to OCaml Implementation
1. **Fix 1 (`MergeAbs-Dup-SharedBorrow-Left/Right`)**:
   Implemented in `InterpAbs.ml` in `merge_abstractions_merge_loan_borrow_pairs`:
   ```ocaml
   let merge_ashared_borrows (bid, sid) (ty0, pm0) (ty1, pm1) =
     if pm0 = pm1 && pm0 <> PNone then
       (* Deduplicate same-marker shared borrows *)
       Some (ty0, pm0, ABorrow (ASharedBorrow (pm0, bid, sid)))
   ```
2. **Fix 2 (`Collapse-Unmarked-SharedLoan`)**:
   Implemented in `InterpReduceCollapse.ml` as `eliminate_shared_borrow_markers` (lines 126–236).
3. **Fix 3 (`Collapse-Elim-SharedLoan`)**:
   Implemented in `InterpReduceCollapse.ml` as `eliminate_shared_loans` (lines 23–54).

---

## 6. Soundness Proof

We show that adding these rules preserves **Theorem 5.1 (`Join-Collapse-Le`, p. 25)** by verifying **Lemma E.4 (`Collapse-Le`, p. 85)**:

> **Lemma E.4 (`Collapse-Le`)**: If $\Omega \searrow \Omega'$, then $\lfloor\Omega\rfloor_L \le \lfloor\Omega'\rfloor_L$ and $\lfloor\Omega\rfloor_R \le \lfloor\Omega'\rfloor_R$.

Recall the projection functions $\lfloor\cdot\rfloor_L$ and $\lfloor\cdot\rfloor_R$ (Definition E.1, p. 84):
- $\lfloor\cdot\rfloor_L$ retains unmarked and left-marked ($\fbox{\cdot}$) elements (dropping the $\fbox{\cdot}$ marker) and erases all right-marked ($\dashbox{\cdot}$) elements.
- $\lfloor\cdot\rfloor_R$ retains unmarked and right-marked ($\dashbox{\cdot}$) elements (dropping the $\dashbox{\cdot}$ marker) and erases all left-marked ($\fbox{\cdot}$) elements.

### Case 1: `Collapse-Same-SharedBorrow-Left`
Let $\Omega = \Omega_0, A \cup \{ \fbox{\text{borrow}^s\,\ell}, \fbox{\text{borrow}^s\,\ell} \}$ and $\Omega' = \Omega_0, A \cup \{ \fbox{\text{borrow}^s\,\ell} \}$.
1. **Left projection $\lfloor\cdot\rfloor_L$**:
   $$\lfloor\Omega\rfloor_L = \lfloor\Omega_0\rfloor_L, \lfloor A\rfloor_L \cup \{ \text{borrow}^s\,\ell, \text{borrow}^s\,\ell \}$$
   $$\lfloor\Omega'\rfloor_L = \lfloor\Omega_0\rfloor_L, \lfloor A\rfloor_L \cup \{ \text{borrow}^s\,\ell \}$$
   By rule `Le-Abs-End-DupSharedBorrow` (Figure 37, p. 62):
   $$\frac{}{\Omega_1, A_1 \cup \{ \text{borrow}^s\,\ell, \text{borrow}^s\,\ell \} \le \Omega_1, A_1 \cup \{ \text{borrow}^s\,\ell \}}$$
   we immediately obtain $\lfloor\Omega\rfloor_L \le \lfloor\Omega'\rfloor_L$.
2. **Right projection $\lfloor\cdot\rfloor_R$**:
   Both $\fbox{\text{borrow}^s\,\ell}$ occurrences are erased under $\lfloor\cdot\rfloor_R$:
   $$\lfloor\Omega\rfloor_R = \lfloor\Omega_0\rfloor_R, \lfloor A\rfloor_R = \lfloor\Omega'\rfloor_R$$
   By `Le-Refl`, $\lfloor\Omega\rfloor_R \le \lfloor\Omega'\rfloor_R$.

### Case 2: `Collapse-Same-SharedBorrow-Right`
Follows symmetrically to Case 1 with the roles of $\lfloor\cdot\rfloor_L$ and $\lfloor\cdot\rfloor_R$ interchanged.

### Case 3: `Collapse-Unmarked-SharedLoan-Left`
Let $\Omega = \Omega_0, A \cup \{ \fbox{\text{borrow}^s\,\ell} \}$ and $\Omega' = \Omega_0, A \cup \{ \text{borrow}^s\,\ell \}$, where $\text{loan}^s\,\ell\,v \in \Omega_0$ is unmarked.
1. **Left projection $\lfloor\cdot\rfloor_L$**:
   Both sides contain the unmarked borrow $\text{borrow}^s\,\ell$, so $\lfloor\Omega\rfloor_L = \lfloor\Omega'\rfloor_L$, and $\le$ holds by `Le-Refl`.
2. **Right projection $\lfloor\cdot\rfloor_R$**:
   $$\lfloor\Omega\rfloor_R = \lfloor\Omega_0\rfloor_R, \lfloor A\rfloor_R \quad\text{and}\quad \lfloor\Omega'\rfloor_R = \lfloor\Omega_0\rfloor_R, \lfloor A\rfloor_R \cup \{ \text{borrow}^s\,\ell \}$$
   Because $\text{loan}^s\,\ell\,v$ is unmarked in $\Omega_0$, we have $\text{loan}^s\,\ell\,\lfloor v\rfloor_R \in \lfloor\Omega_0\rfloor_R$.
   - By `Le-Fresh-SharedBorrow` (Figure 37, p. 62), a fresh shared borrow $\text{borrow}^s\,\ell$ can be introduced:
     $$\lfloor\Omega_0\rfloor_R, \lfloor A\rfloor_R \le \lfloor\Omega_0\rfloor_R, \lfloor A\rfloor_R, \text{borrow}^s\,\ell$$
   - By `Le-ToAbs` + `ToAbs-SharedBorrow` (Figure 36, p. 61), $\text{borrow}^s\,\ell$ is placed in a singleton abstraction:
     $$\dots \le \lfloor\Omega_0\rfloor_R, \lfloor A\rfloor_R, A_{\text{fresh}}\,\{ \text{borrow}^s\,\ell \}$$
   - By `Le-MergeAbs` (Figure 37, p. 62), $A_{\text{fresh}}$ is merged into $\lfloor A\rfloor_R$:
     $$\dots \le \lfloor\Omega_0\rfloor_R, \lfloor A\rfloor_R \cup \{ \text{borrow}^s\,\ell \} = \lfloor\Omega'\rfloor_R$$
   Thus, $\lfloor\Omega\rfloor_R \le \lfloor\Omega'\rfloor_R$.

### Case 4: `Collapse-Elim-SharedLoan-Left`
Let $\Omega = \Omega_0, A \cup \{ \fbox{\text{loan}^s\,\ell\,v} \}$ and $\Omega' = \Omega_0, A$, with no borrow of $\ell$ in $\Omega$.
1. **Right projection $\lfloor\cdot\rfloor_R$**:
   The left-marked loan is erased, so $\lfloor\Omega\rfloor_R = \lfloor\Omega'\rfloor_R$ (holds by `Le-Refl`).
2. **Left projection $\lfloor\cdot\rfloor_L$**:
   $$\lfloor\Omega\rfloor_L = \lfloor\Omega_0\rfloor_L, \lfloor A\rfloor_L \cup \{ \text{loan}^s\,\ell\,\lfloor v\rfloor_L \} \quad\text{and}\quad \lfloor\Omega'\rfloor_L = \lfloor\Omega_0\rfloor_L, \lfloor A\rfloor_L$$
   Since no borrow of $\ell$ exists in $\Omega$, by `Le-Abs-End-SharedLoan` and `Le-Abs-ClearValue` (Figure 37, p. 62):
   $$\lfloor\Omega_0\rfloor_L, \lfloor A\rfloor_L \cup \{ \text{loan}^s\,\ell\,\lfloor v\rfloor_L \} \le \lfloor\Omega_0\rfloor_L, \lfloor A\rfloor_L$$
   Thus, $\lfloor\Omega\rfloor_L \le \lfloor\Omega'\rfloor_L$.

All cases satisfy Lemma E.4. Therefore, by Lemma E.2, Lemma E.3, and Lemma E.4, **Theorem 5.1 (`Join-Collapse-Le`)** holds:
$$\Omega_0 \le \Omega_2 \quad\text{and}\quad \Omega_1 \le \Omega_2 \quad\text{where}\quad \Omega_0, \Omega_1 \vdash \text{join}_\Omega\;\Omega_0\;\Omega_1 \leadsto \Omega_j \searrow^* \Omega_2.$$
