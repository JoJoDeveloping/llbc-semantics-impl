# Known Borrow-Checking Limitations & Edge-Case Examples

This document collects valid Rust / LLBC programs that **should** borrow-check
semantically, classifying each by whether it is a limitation of:

-   **Computable Checker / Heuristics**
    ([`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean),
    [`JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean),
    [`ReorgAndStateRel.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean))
    — i.e., a valid derivation *already exists* in the declarative `LLBCSharp`
    rules (`SymEvalStmt`, `StateRel`, `JoinVal`, `Collapse`, `Reorg`), or
-   **Declarative Theory**
    ([`LeanDev/LLBCSharp/Basic/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Semantics.lean),
    [`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean),
    [`Refinement.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Refinement.lean),
    [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean),
    and
    [`Generic/BorrowCheck.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean))
    — i.e., no derivation exists in the current inductive judgments without
    extending the rules.

--------------------------------------------------------------------------------

## Summary Table

| \#      | Example / Pattern  | Category        | Status / Where the Limitation Lives                                                                                                                           |
| ------- | ------------------ | --------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| **1.1** | Loops reborrowing  | **Heuristic     | Supported via `synthesizeLoopInvariant?` / `postReorgForLoopBody` in                                                                                          |
:         : a shared reference : (Resolved)**    : [`EvalStmt.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean) — see            :
:         : (`&'a T`)          :                 : [`SharedBorrowLoop.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SharedBorrowLoop.lean)        :
| **1.2** | Loops mutating     | **Heuristic     | Supported via recursive `alignValAtHoleSteps`, `joinAndCollapse?`, and `widenStatePlainList` in                                                               |
:         : composite values   : (Resolved)**    : [`ReorgAndStateRel.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean), :
:         : containing borrows :                 : [`JoinCollapse.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean), and     :
:         : (`(&'a mut i32,    :                 : [`EvalStmt.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean) — see            :
:         : &'a mut i32)`)     :                 : [`CompositeBorrowLoop.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/CompositeBorrowLoop.lean)  :
| **1.3** | Multi-`continue`   | **Heuristic     | Supported via fixed-point `joinStateList?` + `checkStateRelWithJoin` in                                                                                       |
:         : loops reborrowing  : (Resolved)**    : [`EvalStmt.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean) — see            :
:         : distinct targets   :                 : [`MultiContinueLoop.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MultiContinueLoop.lean)      :
:         : across branches    :                 :                                                                                                                                                               :
| **2.1** | Heterogeneous sum  | **Theory        | [`SymEvalStmtITree.loop`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean)    |
:         : variants with      : (`LLBCSharp`)** : (single invariant state `Ω₁`) +                                                                                                                               :
:         : borrows            :                 : [`JoinCollapse.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean) /        :
:         : (`Left(&mut x)`    :                 : [`StateRel.toSymbolic`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Refinement.lean)         :
:         : vs. `Right(())`)   :                 :                                                                                                                                                               :
:         : across a **loop    :                 :                                                                                                                                                               :
:         : header**           :                 :                                                                                                                                                               :
| **2.2** | One-sided dead     | **Heuristic &   | `SymEvalStmt.postReorg` + `postReorgForJoin` / `postReorgForLoopBody` in                                                                                      |
:         : nested borrow      : Theory          : [`EvalStmt.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean) — see            :
:         : blocking eager     : (Resolved)**    : [`PostReorg.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PostReorg.lean) and                  :
:         : `Join-MutBorrows`  :                 : [`PostReorgLoop.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PostReorgLoop.lean)              :
| **3.1** | Ending a joined    | **Theory        | Stages 1b–2b verify 2-level & general-DAG nested mutable borrows, shared reborrowing (`&'b (&'a T)`), `Mutex::incr`, multi-outer/multi-inner/depth-3 callees  |
:         : mutable borrow of  : (`LLBCSharp`,   : (`DagBorrows`), and flat-mut split projectors (`EitherMut`, `Pair2Mut` in `SplitProj`), with                                                                  :
:         : a non-plain type   : Stages 1b–4     : `paramKeyPreserving`/`AbsProj.keyPres`/`InternalLink.pendingMut`/`Stmt.noEmitBackCalls` removed, `remSlotTys` moved out of TCB `LLBC/*`, real `mv`-dependent  :
:         : (`&mut (&'a mut    : Complete)**     : `adtForgetBackVal`, and all hypothesis-bundling structs removed. Stages 3, 3b (`3b-1`/`3b-2`/`3b-3`), and 4 add polymorphic generic borrow-checking           :
:         : T)`) whose loan is :                 : (`LLBCSharp/Generic/*`), `&'a Int` instantiation (`noShrBorrows`/`hasTopRef` lift + linear concrete `.borrowShr` in `splitPendingMutBorrow{,Multi}`), DAG     :
:         : inside an          :                 : externs (`ExternFunNested.WellFormedDag` for borrow-generalized `mem\:\:swap` at `&'a mut Int` and `&'a Int`), direct `PL`-level `Mutex<&'b mut Int>`         :
:         : abstraction;       :                 : adequacy (`MutexBorrowAdequacy.mutex_borrow_swap_adequate`; safe `LLBC` `LinkedProgNested` extern integration of `Mutex<&'b mut Int>` remains open),          :
:         : nested borrows     :                 : multi-lifetime fan-out (`(&'2 mut Int, &'3 mut Int)`), and polymorphic `box_leak_val` / `leak_and_swap`. All **114** closed adequacy entry points in          :
:         : across calls;      :                 : [`Examples.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean) (**113** borrow-checked         :
:         : generic            :                 : compiled `LLBC` programs + **1** direct `PL`-level Iris adequacy client `MutexBorrowAdequacy.mutex_borrow_swap_adequate`) verify with `[propext,              :
:         : borrow-checking &  :                 : Classical.choice, Quot.sound]`, zero `sorry`, and zero `LLBC/*` TCB edits. Residual structural guards and generic boundaries are tracked in §3.2 and §3.3     :
:         : borrow-generalized :                 :                                                                                                                                                               :
:         : unsafe externs     :                 :                                                                                                                                                               :
| **4.1** | Multi-variable /   | **Theory        | Single-`x_acc` `.loop` in historical `HLLC/Semantics.lean` & hardcoded continuations in `LLBCSharp/HLLC/Basic/Semantics.lean` (superseded by ITree semantics) |
:         : multi-borrow loop  : (`HLLC`         :                                                                                                                                                               :
:         : accumulators and   : translation,    :                                                                                                                                                               :
:         : multi-region       : historical)**   :                                                                                                                                                               :
:         : backward functions :                 :                                                                                                                                                               :
:         : in HLLC            :                 :                                                                                                                                                               :

--------------------------------------------------------------------------------

## 1. Computable Checker / Heuristic Loop Patterns (Now Resolved in `LLBCSharp`)

In the declarative theory,
[`SymEvalStmtITree.loop`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean)
accepts *any* invariant state `Ω₁` satisfying `StateRel Ω₀ Ω₁` and
`StateRel Ω_cont Ω₁` for all `(.cont 0, Ω_cont) ∈ S`. All three loop patterns
below are now automatically borrow-checked and proved adequate:

### 1.1 Loops Reborrowing a Shared Reference (`&'a T`) — **Resolved ([`SharedBorrowLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SharedBorrowLoop.lean))**

```rust
fn walk_shared_pair<'a>(mut p: &'a (i32, i32)) -> &'a i32 {
    let mut c = 0;
    loop {
        if c == 1 {
            return &(*p).0;
        }
        p = &(*p);
        c = c + 1;
        continue;
    }
}
```

-   **How it is handled**: `postReorgForLoopBody` ends overwritten anonymous
    shared/reserved borrows (`findAnonShrResBorrow?`) and orphaned shared loans
    at the end of each loop iteration, and `synthesizeLoopInvariant?` widens
    modified plain loop variables (`c`) via `widenStatePlainList` while
    preserving the shared loan on `*p`. Verified in
    [`SharedBorrowLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SharedBorrowLoop.lean).

### 1.2 Loops Mutating Composite Values Containing Borrows (`(&'a mut i32, &'a mut i32)`) — **Resolved ([`CompositeBorrowLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/CompositeBorrowLoop.lean))**

```rust
fn swap_in_loop<'a>(x: &'a mut i32, y: &'a mut i32) {
    let mut pair: (&'a mut i32, &'a mut i32) = (x, y);
    let mut i = 0;
    loop {
        if i == 2 {
            break;
        }
        pair = (&mut (*pair.1), &mut (*pair.0));
        i = i + 1;
        continue;
    }
}
```

-   **How it is handled**: `synthesizeLoopInvariant?` evaluates the loop body,
    clears variables that are `.bot` at loop entry via `clearVarsToTargetBot`,
    joins `Ω_start` with the `.cont 0` branch states via `joinStateList?`
    (`JoinVal.pair` + `JoinVal.mutBorrows` + `CollapseStar`), widens plain
    sub-values via `widenStatePlainList`, and aligns composite sub-holes
    recursively via `alignValAtHoleSteps` and `checkStateRelWithJoin`. Verified
    in
    [`CompositeBorrowLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/CompositeBorrowLoop.lean).

### 1.3 Multi-`continue` Loops Requiring a Join of Distinct Targets — **Resolved ([`MultiContinueLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MultiContinueLoop.lean))**

```rust
fn reborrow_either_in_loop(b: bool) -> i32 {
    let mut x = 0;
    let mut y = 0;
    let mut p = &mut x;
    loop {
        *p = *p + 1;
        if *p == 10 {
            break;
        }
        if b {
            p = &mut (*p);
            continue;
        } else {
            p = &mut y;
            continue;
        }
    }
    x + y
}
```

-   **How it is handled**: `synthesizeLoopInvariant?` joins `Ω_start` (where `p`
    borrows `x`) across all `.cont 0` branch states (where `p` borrows `x` on
    one branch and `y` on the other) via `joinStateList?` and
    `widenStatePlainList`, producing a single loop region abstraction holding
    `.loanMut ℓ_x` and `.loanMut ℓ_y`, and `evalLoopContAuto?` verifies each
    `.cont 0` branch against `Ω_inv` via `checkStateRelWithJoin`. After the loop
    breaks, the loop abstraction is ended so both `x` and `y` can be read again.
    Verified in
    [`MultiContinueLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MultiContinueLoop.lean).

--------------------------------------------------------------------------------

## 2. Hybrid & Declarative `LLBCSharp` Theory Limitations

### 2.1 Heterogeneous Sum Variants Carrying Borrows (`Left(&mut x)` vs. `Right(())`) — **Theory Limitation (in Loops / Joins)**

```rust
fn option_mut_ref(b: bool) {
    let mut x = 0;
    let opt: Either<&mut i32, ()> = if b {
        Left(&mut x)
    } else {
        Right(())
    };
    match opt {
        Left(p) => { *p = 1; }
        Right(_) => {}
    }
}
```

-   **In straight-line code (Works)**: Because `SymEvalStmt` is multi-path,
    `joinUnitOutcomes` falls back to `S₀ ++ S₁` when `joinAndCollapse?` returns
    `none`, and `match opt` evaluates `Match-Left` on the first branch and
    `Match-Right` on the second branch.
-   **At a loop header (Theory limitation in `LLBCSharp`)**:
    -   [`SymEvalStmtITree.loop`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean)
        requires a **single** invariant state `Ω₁ : State` (not a
        disjunction/list of states) that is refined by both the loop entry state
        and all `.cont 0` states.
    -   If `opt : Either<&mut i32, ()>` is `Left(borrow^m ℓ v)` on loop entry
        and `Right(())` on `continue` (and `opt` is matched inside the loop),
        there is **no value `v_inv : Val`** in `LLBCSharp` such that `StateRel`
        relates both `Left(borrow^m ℓ v)` and `Right(())` to `v_inv` while
        keeping `opt` matchable:
        -   `StateRel.toSymbolic` (and `JoinVal.symbolic`) requires
            `v.isPlainVal = true` (no borrows or loans),
        -   `JoinVal` only has homogeneous `Join-Inl` (`.left ⊔ .left`) and
            `Join-Inr` (`.right ⊔ .right`), and
        -   Replacing `opt` with `.bot` makes a subsequent `match opt` stuck.
-   **Comparison with OCaml Aeneas (Partially Resolved in Stages 1–3;
    Heterogeneous Sum Joining Open)**:
    -   Symbolic loan/borrow projectors (`Val.symB`,
        `AbsProj.{projLoans,projBorrows}`, and positional
        `StateRelITree.{splitProjLoans,splitProjBorrows}`) were added in Stages
        1–3
        ([`SplitProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SplitProj.lean),
        [`LLBCSharp/Generic/BorrowCheck.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean)),
        resolving borrow-bearing sum/ADT splitting (`EitherMut`, `Pair2Mut`) and
        generic type parameters `T`.
    -   However, heterogeneous sum-variant *joining* (`Left(&mut x)` vs.
        `Right(())` across a loop header) remains open because `JoinVal` /
        `StateRel.toSymbolic` still only forms `.symB` from
        identical-constructor or parameter/call roots rather than joining
        `.left` against `.right` directly into a borrow-bearing symbolic sum
        `.symB σ ((&'a mut T) + unit)` (cf. Aeneas's
        [`InterpMatchCtxs.ml`](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/interp/InterpMatchCtxs.ml)
        and
        [`InterpProjectors.ml`](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/interp/InterpProjectors.ml)).

### 2.2 One-Sided Dead Nested Borrow at a Branch Join or Loop End — **Resolved (`SymEvalStmt.postReorg` Added to Theory & Checker)**

```rust
fn one_sided_nested_borrow<'a>(b: bool, x: &'a mut i32) {
    let mut r: &'a mut i32 = x;
    let mut tmp: &'a mut i32;
    if b {
        tmp = &mut (*r);
        *tmp = 1;
        // `tmp` is dead after the `if`, but not yet ended
    } else {
        *r = 2;
    }
    *r = 3;
}
```

-   **Why eager `JoinVal` fails at the end of `if` without prior
    reorganization**: In the `then` branch, `r = borrow^m ℓ_x (loan^m ℓ_tmp)`
    and `tmp = borrow^m ℓ_tmp 1`; in the `else` branch, `r = borrow^m ℓ_x 2` and
    `tmp = ⊥`. `JoinVal.mutBorrows` requires `v₀.canTakeMutBor = true`
    (`loan^{s,m} ∉ v₀`), which fails on `r` because `loan^m ℓ_tmp` is still
    inside `r`.
-   **Theory & Checker status (Resolved)**:
    -   **In the theory (Resolved)**:
        [`SymEvalStmtITree.postReorg`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean)
        (and
        [`SymEvalStmtGen.postReorg`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean))
        allow arbitrary `Reorg .llbcSharp` transitions on each branch outcome
        `(r, Ω₀) ∈ S₀` *after* a statement or branch body finishes, before
        `join` or `loop` fixpoint is applied.
    -   **In the checker (Resolved)**: `postReorgForJoin` and
        `postReorgForLoopBody` in
        [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean)
        automatically end borrows in variables that are `.bot` on peer branches
        (or `.bot` at loop entry) as well as orphaned shared loans after
        branch/loop bodies complete, proven sound via
        `symEvalStmt_of_postReorgOutcomes` (`SymEvalStmtITree.postReorg`). See
        [`PostReorg.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PostReorg.lean)
        and
        [`PostReorgLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PostReorgLoop.lean).

### 3.1 Ending a Joined Mutable Borrow of a Non-Plain Type (`&mut (&'a mut T)`) Whose Loan Lives Inside an Abstraction — **Resolved Across Stages 1b–4 (`LLBCSharp`)**

```rust
fn join_nested_mut<'a>(b: bool, x: &'a mut i32, y: &'a mut i32) {
    let mut px: &'a mut i32 = x;
    let mut py: &'a mut i32 = y;
    let pp: &mut (&'a mut i32) = if b { &mut px } else { &mut py };
    // Suppose `pp` is joined via `Join-MutBorrows`, then dropped so `px` can be read:
    let _ = *px;
}
```

-   **Historical restriction in
    [`ReorgCoreI.endMutBorrow`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean)
    /
    [`ReorgITreeM.endMutBorrow`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean)**:
    -   Joining `pp` across the two branches via `JoinVal.mutBorrows` places
        `.loanMut ℓ₂ (.refMut 0 .int)` inside a joined region abstraction `A`,
        while `pp` holds `.borrowMut ℓ₂ (.borrowMut ℓ_ext v)`.
    -   Later, to read `px`, we must end `A` (`Reorg.endAbstraction`), which
        requires `A.hasNoLoans = true`, so we must first end `.loanMut ℓ₂`
        inside `A`.
    -   Plain `Reorg.endMutBorrow` carries
        `hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true`,
        which is bypassed in Stages 1b–3b by `ReorgCoreI.splitPendingMutBorrow`
        and `ReorgCoreI.splitPendingMutBorrowMulti` (routing nested borrows and
        projectors into pending child/pipe abstractions).
-   **Comparison with OCaml Aeneas**:
    -   Aeneas supports *ending* a mutable borrow of a non-plain type whose loan
        is inside an abstraction by projecting the given-back value via
        [`apply_proj_borrows`](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/interp/InterpProjectors.ml#L102-L253)
        into `AEndedMutLoan { child; given_back; ... }`
        ([`give_back_value`](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/interp/InterpBorrows.ml#L494-L513)).
        However, *joining* two distinct outer mutable borrows of a nested-borrow
        type (`&mut (&'a mut T)` with `bid0 ≠ bid1`) at a control-flow join is
        not supported in Aeneas either
        ([`match_mut_borrows`](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/interp/InterpMatchCtxs.ml#L1081-L1082)).
-   **Stage 1b Status (Wave B-1 + Wave B-2 Complete)**:
    -   **Supported & verified**: 2-level nested mutable borrows of shapes
        `&'b mut &'a mut Int`, `&'b mut (&'a mut Int, Int)`,
        `&'b mut RefMut<'a, Int>`, and `&'b mut MutexGuard<'a, Int>` across
        safe/unsafe calls, joins, nested returns, and loops (`swap_inner`,
        `rebor_pair_set`, `join_nested_mut_*`, `box_leak_mut`, `id_nested`,
        `rebor_pair_swap_tuple` in
        [`NestedMutSwap.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwap.lean)
        and
        [`BoxLeakMut.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/BoxLeakMut.lean);
        `RefMut` / `MutexGuard` / loop clients in
        [`UnsafeRefMut.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeRefMut.lean),
        [`UnsafeMutexGuard.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeMutexGuard.lean),
        [`UnsafeMutexGuardLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeMutexGuardLoop.lean)),
        plus `Option<&mut T>` on flat callees.
    -   **Wave B-2 Hygiene & TCB Cleanup (Complete)**:
        -   **Option 3 Half B**: `paramKeyPreserving` and `AbsProj.keyPres` are
            completely removed across the entire repository; projection-loan
            tracking uses `containsProjsLoan`.
        -   **`remSlotTys` moved out of TCB `LLBC/*`**: `LLBC.FunDecl` and
            `LLBC.FunSig` carry no `remSlotTys` field. Borrow-checker / ITree
            `remSlotTys` slot-ordering hints live strictly in non-TCB
            [`LLBCSharp.SafeFunDecl` / `SafeProg`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/Syntax.lean)
            and
            [`ExternFunNested.remSlotTys`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean);
            [`LinkedProgNested.toPLProg`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean)
            erases them via `lp.safeFuns.toLLBCProg` before invoking TCB
            `PL.compileProg`.
-   **Stage 2a Status (Layer 0a + All 3 Mandatory Carryovers Complete)**:
    -   **`rebor_pair_swap`**
        (`&'b mut (&'a mut Int, &'a mut Int) -> &'b mut &'a mut Int`):
        `Ty.noDualMutPairAt` replaced by `Ty.nestedPairCleanAt` with
        type-directed `flattenDataValsToTys` / `bindCallBacksFor`
        (`StmtSoundNestedPairInner`, `StmtSoundNestedCall*`);
        `main_rebor_pair_swap_adequate` (`32`) verified in
        [`NestedMutSwapAdequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwapAdequacy.lean).
    -   **`get`** (`&'b mut &'a mut Int -> &'b mut Int`): dropped
        `w.hasNoLoansOrBorrows` from `SplitPendingArgOK.borrowMut` and added
        `outerMergeLoansVal` (`ReorgSoundSplitPending{,Final}`);
        `main_get_unchanged_adequate` (`20`) and `main_get_replaced_adequate`
        (`12`) verified in
        [`NestedMutSwapAdequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwapAdequacy.lean).
    -   **`VecMutRef<'a, Int>` (pure `EmptyE`)**: generalized
        `adtForgetBackVal (s : AdtSpec) (idx : Nat) (mv : ModelVal)`
        (`modelValToBackDataVal`) and `SemAdtEntry.hForgetVal` so forgotten ADTs
        return their real semantic model value without `SpecE`; verified
        `VecMutRefLib` (`0→1→2` dynamic heap growth,
        `new`/`push`/`get_mut`/`free`) + `main_push_mutate_free_adequate`
        (`147`) and `main_push_mutate_forget_adequate` (`42`) in
        [`UnsafeVecMutRef.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeVecMutRef.lean).
    -   **Cleanup**: dead cyclic `InternalLink.pendingMut` deleted from
        `SemanticsBase.lean` / `OwnStateNestedShrSpine.lean`.
-   **Stage 2b Status (Layer `0b-i` + `0b-ii` `#9a`/`#9b` + `0b-iii`
    Complete)**:
    -   **Layer `0b-i` (Feature B shared reborrowing)**: `OwnValShrSplit`,
        Option A `sharedUnfold` (`&'b (&'a T)`), verified in
        [`OutlivesAndSharedRebor.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/OutlivesAndSharedRebor.lean)
        (`main_rebor_shr_adequate`, `main_rebor_shr3_adequate`,
        `main_rebor_shr_pair_adequate`).
    -   **Layer `0b-ii` `#9a`**: 3-arg `SlotKey.childOut prodId consId idx`,
        per-edge `edgeOutTys`, live `remAbsShr` / `HandoffEdge.shrPred` (`#6`),
        deletion of `Stmt.noEmitBackCalls` in favor of `RegionAbs.noPureShr`
        (`#11`), verified in
        [`MutexIncr.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MutexIncr.lean)
        (`main_incr_adequate`).
    -   **Layer `0b-ii` `#9b` (General Region-DAG, Multi-Outer, Multi-Inner,
        Depth-≥-3 Callees)**: `wellShapedDagSig`, `buildDagAbsList`, standalone
        `InitSymDag` / `FinalSymDag` / `InstSigDag`,
        `ReorgCoreI.splitPendingMutBorrowMulti`,
        `ReorgCoreI.expandSymRefMutNested`, full DAG function-body & call-site
        Iris soundness (`FnSoundDag{Init,Main,Top,Final}`,
        `StmtSoundDag{Contract,WF,Out,Pre,Post,Post2,Final}`), verified
        end-to-end in
        [`DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean):
        -   Sibling outlives: `main_choose_outlives_true_adequate` (`119`),
            `main_choose_outlives_false_adequate` (`109`),
            `main_id_second_outlives_adequate` (`110`).
        -   Multi-outer (`(outerOf ρ).length ≥ 2`): `main_f_mut2_adequate`
            (`33`).
        -   Multi-inner (`splitPendingMutBorrowMulti`):
            `main_rebor_multi_inner_adequate` (`30`).
        -   Depth-3 nested mutable borrow callees:
            `idMut3OnlyProg_fnSpecs_sound` (`set_mut3`, `id_mut3`).
    -   **Layer `0b-iii` (Split-Projector Rules `splitProjLoans` &
        `splitProjBorrows`)**: positional region-mask splitting (`projPosMask`,
        `maskCoverEq`, `isProjMaskSplit`), option-returning `mergeGB` /
        `splitGB` give-back combinators (turning shape/tag mismatch into
        `ITree.panic` discharged by the user's WP proof),
        `StateRelITree.{splitProjLoans,splitProjBorrows}` guarded by
        `(hflat : τ.flatMut = Bool.true)`, companion Iris soundness
        (`OwnValSplitProj`, `StateRelSoundSplitProj`) wired into
        `stateRelITree_nested_sound`, automated post-call elaborator synthesis,
        verified end-to-end in
        [`SplitProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SplitProj.lean):
        -   Pure safe `.sum` tag-matched splitting (`EitherMut`):
            `main_split_proj_true_adequate` (`120`),
            `main_split_proj_false_adequate` (`210`),
            `main_split_proj_adequate (c : Bool)` (`if c then 120 else 210`).
        -   2-region `.adt` ascending-index splitting (`Pair2Mut`):
            `main_pair2_split_adequate` (`300`).
-   **Stage 3 Status (Generic Borrow-Checking & Single-Lifetime Instantiation
    Complete)**:
    -   Generic borrow-checking syntax, inductive judgment, and parametric
        substitution soundness across
        [`LLBCSharp/Generic/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/Syntax.lean),
        [`BorrowCheck.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean),
        [`SubstInitFinal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstInitFinal.lean),
        [`SubstInitFinalDag.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstInitFinalDag.lean),
        [`SubstTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTop.lean),
        [`SubstTopExpand.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpand.lean),
        [`SubstTopNestedCall.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopNestedCall.lean),
        and
        [`GenDerivs.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/GenDerivs.lean).
    -   Polymorphic `id<T>`, `swap<'0, T>`, `choose<'0, T>`,
        `f_mut2<'0, '1, T>`, and `swap_via_guards<'0, T>` are borrow-checked
        **once** generically and instantiated into concrete
        `BorrowChecksSafeNested` derivations and closed adequacy proofs across
        `Int`, `&'a mut Int`, `Cell<Int>`, `Mutex<Int>`, and
        `MutexGuard<'a, Int>` (`20` adequacy theorems in
        [`GenericSafe.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafe.lean),
        [`GenericSafeAdequacyPure.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyPure.lean),
        and
        [`GenericSafeAdequacyMutex.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyMutex.lean)).
-   **Stage 3b-1 Status (Shared-Borrow Instantiation `&'a Int` &
    `noShrBorrows`/`hasTopRef` Lift Complete)**:
    -   Dropped `noShrBorrows` and `hasTopRef` from `ValidTySubst` (`14 → 12`
        conjuncts), generalized `Ty.nestedChildGiveBackSomeDag`
        (`!τ_in.hasMutBorrowsIn [r] || (giveBackDataTyDag? [r] τ_in).isSome` in
        [`SemanticsDagBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean)),
        and extended `Val.canSplitPendingMut`, `SplitPendingArgOK{,Dag}`,
        `splitPendingByTy{,Dag}`, and
        `ReorgSoundSplitPending{,Final,Multi,MultiFinal}` to transfer concrete
        `.borrowShr` leaves linearly into `A_pipe` while conserving total
        shared-borrow fractions.
    -   Closes `&'a Int` instantiations of `swap`, `choose`, and `f_mut2`
        (`swap_shr_int_adequate`, `choose_shr_int_adequate`,
        `f_mut2_shr_int_adequate` in
        [`GenericSafeInstShr.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeInstShr.lean)).
-   **Stage 3b-2 Status (DAG Externs for Borrow-Generalized `mem::swap` & Direct
    `PL`-Level `Mutex<&'b mut Int>` Adequacy)**:
    -   Added `ExternFunNested.WellFormedDag` and
        `pl_adequate_lit_of_linkedProgDag_wp` in
        [`LinkedProgNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean)
        and
        [`LinkedProgNestedAdequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNestedAdequacy.lean),
        linking borrow-generalized `mem::swap` at `&'a mut Int` and `&'a Int`
        ([`MemSwapBorrow.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MemSwapBorrow.lean),
        [`MemSwapShrBorrow.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MemSwapShrBorrow.lean),
        [`GenericSafeAdequacyMemSwapBorrow.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyMemSwapBorrow.lean):
        `mem_swap_mut_int_adequate`,
        [`GenericSafeAdequacyMemSwapShr.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyMemSwapShr.lean):
        `mem_swap_shr_int_adequate`).
    -   Separately proved 4 borrow-generalized `PL`-level `LWP` specs for
        `Mutex<&'b mut Int>`
        ([`MutexGuardBorrow.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MutexGuardBorrow.lean):
        `mutex_new_borrow_wp`, `mutex_lock_borrow_wp`,
        `guard_deref_mut_borrow_wp`, `guard_drop_borrow_wp`) and closed
        [`MutexBorrowAdequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MutexBorrowAdequacy.lean)
        (`mutex_borrow_swap_adequate`, returning `57`) on a **hand-written
        `PL.Prog` client** composing those 4 `LWP` specs with
        `memSwapPLDeclOf (.refMut 2 .int)` — **not** a borrow-checked compiled
        `LLBC` program via `LinkedProgNested` / `ExternFunNested.WellFormedDag`.
        Safe `LLBC` `LinkedProgNested` extern integration of
        `Mutex<&'b mut Int>` (`guard_deref_mut` on
        `&'1 mut MutexGuard<'0, &'b mut Int>`) remains **open** (gated on `.adt`
        `flatMut`; see §3.3).
-   **Stage 3b-3 Status (Multi-Lifetime Fan-Out `(&'2 mut Int, &'3 mut Int)`
    Complete)**:
    -   Generalized single-region `ValidTySubst` to multi-abstraction
        `ValidTySubstMulti` fan-out across
        [`SubstCoreFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstCoreFanout.lean),
        [`SubstInitFinalDagFanoutTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstInitFinalDagFanoutTop.lean),
        [`SubstTopFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopFanout.lean),
        and
        [`SubstTopExpandFanoutDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandFanoutDeriv.lean).
    -   Closes `(&'2 mut Int, &'3 mut Int)` instantiations of `id`, `swap`,
        `choose`, and `f_mut2` (`id_mut_pair_adequate`,
        `swap_mut_pair_adequate`, `choose_mut_pair_adequate`,
        `f_mut2_mut_pair_adequate` in
        [`GenericSafeInstIdMutPair.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeInstIdMutPair.lean)
        and
        [`GenericSafeAdequacyMulti.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyMulti.lean)
        /
        [`Multi2`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyMulti2.lean)
        /
        [`Multi3`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyMulti3.lean)).
-   **Stage 4 Status (Polymorphic Safe+Unsafe `box_leak_val` / `leak_and_swap`
    Complete)**:
    -   Verified polymorphic `box_leak_val<'0, T: 'static>` + `leak_and_swap`
        ([`BoxLeakGenDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BoxLeakGenDeriv.lean),
        [`GenericSafeInstBoxLeak.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeInstBoxLeak.lean),
        [`GenericSafeAdequacyBoxLeak.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyBoxLeak.lean)),
        closing `leak_and_swap_int_adequate` and `leak_and_swap_cell_adequate`.
-   **Adequacy status**: All **114** closed adequacy entry points in
    [`Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean)
    (**113** borrow-checked compiled `LLBC` programs — `57` Stage 1a + `25`
    Stage 1b/2a/2b + `31` Stage 3 / Stage 3b / Stage 4 generic &
    borrow-generalized `LLBC` programs — plus **1** direct `PL`-level Iris
    adequacy client `MutexBorrowAdequacy.mutex_borrow_swap_adequate`) are closed
    `_root_.Iris.ProgramLogic.adequate .NotStuck` theorems with strictly
    standard axioms (`[propext, Classical.choice, Quot.sound]`), zero `sorry`s,
    and zero `LLBC/*` TCB edits.

### 3.2 Known Core / Nested / DAG Guard Inventory

Every known program-rejecting core/nested/DAG structural side condition is
tracked below:

| Guard / Restriction                     | What It Rejects / Requires                                        | Where It Lives                                                                                                                                                                                 | Status / Planned |
:                                         :                                                                   :                                                                                                                                                                                                : Owner            :
| --------------------------------------- | ----------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------- |
| Nested callee parameter `Ty.noRefInRef` | Rejects `&'b (&'a T)` parameters on nested/DAG callees (flat      | [`funDeclNestedSigWF` / `funDeclDagSigWF`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean),                                 | Flat resolved    |
: (`isEmpty || params.all Ty.noRefInRef`) : callers & callees support `&'b (&'a T)` via Layer `0b-i`)         : [`Stage1bSound.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/Stage1bSound.lean)                                         : (`#8b`);         :
:                                         :                                                                   :                                                                                                                                                                                                : nested/DAG       :
:                                         :                                                                   :                                                                                                                                                                                                : deferred         :
| Layer `0b-i` shared-reborrow guards     | `Ty.canUnfoldShared` is `false` for                               | [`Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Syntax.lean),                                                      | Open             |
: (`Ty.canUnfoldShared`,                  : `.sum`/`.adt`/`.refMut`/`.rawPtr`/`.unsafeCell` pointees          : [`SemanticsBase.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean)                                        :                  :
: `opaqueSharedRetOk`)                    : (blocking shared-reborrow unfolding through those pointees);      :                                                                                                                                                                                                :                  :
:                                         : calls passing an opaque `&ρ_b τ_in` argument additionally require :                                                                                                                                                                                                :                  :
:                                         : `opaqueSharedRetOk` (callee `retTy` may not mention any region of :                                                                                                                                                                                                :                  :
:                                         : `τ_in` other than `ρ_b`)                                          :                                                                                                                                                                                                :                  :
| `wellShapedDagSig` (`#9b`) —            | Resolved for general DAG callees &                                | [`SemanticsDagBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean),                                  | Partially        |
: **depth-≥-3, sibling outlives,          : depth-2/sibling/multi-outer/multi-inner callers in `#9b`          : [`Examples/DagBorrows.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean)                                            : resolved         :
: multi-outer, multi-inner**              : (`choose_outlives`, `id_second_outlives`, `f_mut2`,               :                                                                                                                                                                                                : (`#9b` + Stage   :
:                                         : `id_pair_mut`, `set_mut3`, `id_mut3`);                            :                                                                                                                                                                                                : 3b-1); remaining :
:                                         : `nestedChildGiveBackSomeDag` generalized in Stage 3b-1 for        :                                                                                                                                                                                                : checks open      :
:                                         : shared-only inner regions (`&'b mut &'a Int`); still requires     :                                                                                                                                                                                                :                  :
:                                         : `noDeepAdtShr`, `nestedParamInnerCleanDag`,                       :                                                                                                                                                                                                :                  :
:                                         : `mayEmitDirectMutProjDag` disjointness, return alignment          :                                                                                                                                                                                                :                  :
:                                         : (`retNestedChildMatchesEraseDag`), `isDagAcyclic`, and outlives   :                                                                                                                                                                                                :                  :
:                                         : endpoint membership in `regions`                                  :                                                                                                                                                                                                :                  :
| Depth-≥-3 concrete local-root calling   | Concrete local-root ending of depth-≥-3 borrows stops at `endMut` | [`Examples/DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean),                                            | Open post-`#9b`  |
: (`main_mut3_*`) & depth-3-in-depth-3    : because `OwnVal.ProjResMut` does not propagate `resBor`           : [`StmtSoundDagPost.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundDagPost.lean)                                 : limitation       :
: wrappers (`wrap_set_mut3`)              : hop-by-hop across multiple nested levels; depth-3 wrappers        :                                                                                                                                                                                                :                  :
:                                         : calling depth-3 callees hit a redundant transitive `waitsOn` edge :                                                                                                                                                                                                :                  :
:                                         : in `mergeAbsWaits` (`A2.waitsOn = [4, 1]` vs `[4]`). Depth-3      :                                                                                                                                                                                                :                  :
:                                         : callees themselves (`set_mut3`, `id_mut3`) compile and certify    :                                                                                                                                                                                                :                  :
:                                         : via `idMut3OnlyProg_fnSpecs_sound`                                :                                                                                                                                                                                                :                  :
| Split-projector rules (`splitProjLoans` | Flat-mut split projectors (`EitherMut`, `Pair2Mut`) resolved in   | [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean),                                    | Resolved         |
: / `splitProjBorrows`) &                 : Layer `0b-iii` (`Examples/SplitProj.lean`); split rules require   : [`StateRelSoundSplitProj.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StateRelSoundSplitProj.lean),                    : (`0b-iii`) for   :
: `wellShapedDagSig.noNestedMutInSumDag`  : `hflat \: τ.flatMut = true` (excluding nested `.refMut r1         : [`Examples/SplitProj.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SplitProj.lean)                                              : `τ.flatMut =     :
:                                         : (.refMut r2 T)`), `hnr \: τ.noRawPtrRegions = true`, `hnotValSym` :                                                                                                                                                                                                : true`; guards    :
:                                         : (`splitProjLoans` fires only once `.symB σ` has left all values), :                                                                                                                                                                                                : explicit         :
:                                         : and `hfreshGlobal`/`hlocalFresh`; `mergeGB`/`splitGB` return      :                                                                                                                                                                                                :                  :
:                                         : `Option` (`none` → `ITree.panic` discharged by user WP);          :                                                                                                                                                                                                :                  :
:                                         : `noNestedMutInSumDag` still guards nested `&mut` under a `.sum`   :                                                                                                                                                                                                :                  :
:                                         : on DAG callees                                                    :                                                                                                                                                                                                :                  :
| `hasSelfNestedMut == false` & `!isEmpty | Rejects `&'a mut &'a T`; forbids residual slot hints on flat      | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean),                                        | By design        |
: || (remSlotTys.isEmpty &&               : Stage 1a functions                                                : [`LinkedProgNested.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean)                                                  :                  :
: remEdgeSlotTys.isEmpty)`                :                                                                   :                                                                                                                                                                                                :                  :
| `InstSig.mkNested.hord` /               | Requires nested mutable borrows in call arguments to appear       | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean),                                        | Stage 2b         |
: `InstSigDag.hord`                       : before symbolic projectors in fixed slot order                    : [`SemanticsDagBase.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean)                                  :                  :
| `FinalSym.mkNested` / `FinalSymDag.mk`  | `mutBeforeSymProj` / `houtlInLinksOrder` / `hnoMutRemEmpty`       | [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean),                                        | Stage 2b + Stage |
: link-ordering & `remSlotTys` /          : enforce residual link ordering matching declared `remSlotTysFor`  : [`Generic/BorrowCheck.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean)                                  : 3b-1             :
: `remEdgeSlotTys`                        : / `remEdgeSlotTysFor`; Stage 3b-1 dropped `!hasShrBorrows` from   :                                                                                                                                                                                                :                  :
:                                         : `mutBeforeSymProj{Gen,Dag}` and weakened                          :                                                                                                                                                                                                :                  :
:                                         : `FinalSymDag.mk.hlinksValid` to `fd.hasMutSignature = true ∨      :                                                                                                                                                                                                :                  :
:                                         : (l.dataTy ρ).isSome = true` (allowing zero-`DataVal`              :                                                                                                                                                                                                :                  :
:                                         : shared-borrow `.symProj` links such as `choose<'0, &'2 Int>`)     :                                                                                                                                                                                                :                  :
| Extern & entry-point signature          | General DAG extern signatures **resolved in Stage 3b-2** via      | [`LinkedProgNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean),                                                  | DAG externs      |
: restrictions                            : `ExternFunNested.WellFormedDag` /                                 : [`LinkedProgNestedAdequacy.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNestedAdequacy.lean),                                 : (`mem\:\:swap`)  :
: (`ExternFunNested.WellFormedDag`,       : `pl_adequate_lit_of_linkedProgDag_wp` for borrow-generalized      : [`LinkedProg.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProg.lean)                                                              : **Resolved       :
: `outlives = []`)                        : `mem\:\:swap` at `&'a mut Int` and `&'a Int`; **safe `LLBC`       :                                                                                                                                                                                                : (Stage 3b-2)**;  :
:                                         : `LinkedProgNested` extern integration of `Mutex<&'b mut Int>`     :                                                                                                                                                                                                : safe `LLBC`      :
:                                         : (`guard_deref_mut` on `&'1 mut MutexGuard<'0, &'b mut Int>`)      :                                                                                                                                                                                                : `Mutex<&'b mut   :
:                                         : remains OPEN** (gated on `.adt` `flatMut`, see §3.3 —             :                                                                                                                                                                                                : Int>` linking    :
:                                         : `MutexBorrowAdequacy.mutex_borrow_swap_adequate` proves a direct  :                                                                                                                                                                                                : **Open**;        :
:                                         : hand-written `PL.Prog` client); flat Stage 1a externs still       :                                                                                                                                                                                                : entry-point      :
:                                         : require `outlives.isEmpty` and top-level entry points require     :                                                                                                                                                                                                : `outlives = []`  :
:                                         : `sig.outlives = []`                                               :                                                                                                                                                                                                : by design        :
| `splitPendingMutBorrow` /               | Multi-inner-region outer loans (`&'b mut (&'c mut Int, &'d mut    | [`Val.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Val.lean),                                                            | **Resolved       |
: `splitPendingMutBorrowMulti`            : Int)`) **resolved in `#9b`** (`main_rebor_multi_inner_adequate`); : [`SemanticsITree.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean),                                     : (`#9b` + Stage   :
:                                         : `&'b mut &'a T` exit **resolved in Stage 3b-1** for               : [`ReorgSoundSplitPendingFinal.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundSplitPendingFinal.lean),          : 3b-1)** for      :
:                                         : `EqUpToRegions τ_v τ' ∧ !τ'.hasTopRef ∧ τ'.flatMut ∧              : [`ReorgSoundSplitPendingMultiFinal.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundSplitPendingMultiFinal.lean) : `EqUpToRegions ∧ :
:                                         : τ'.noRawPtrRegions`, transferring concrete `.borrowShr` leaves    :                                                                                                                                                                                                : !hasTopRef ∧     :
:                                         : linearly into `A_pipe` (with per-target `borLeavesFrac`           :                                                                                                                                                                                                : flatMut ∧        :
:                                         : conservation in `splitPendingMutBorrowMulti`)                     :                                                                                                                                                                                                : noRawPtrRegions` :
| `toAbs.hnonNested`,                     | `toAbs` rejects nested borrows into abstractions; ending an       | [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean),                                    | Open             |
: `endAbstraction`/`endAbstractionNested` : abstraction requires no active waiter (`hnoWaiter`) and flat      : [`SemanticsITree.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean)                                      :                  :
: (`hwaits`/`hnoWaiter`), and flat-only   : `endAbstraction` requires `waitsOn = []`                          :                                                                                                                                                                                                :                  :
: `mergeAbs`                              :                                                                   :                                                                                                                                                                                                :                  :
| `absChildOutShrInputs` (`#6`) —         | Upgraded from `emp` to live per-edge `remAbsShr` +                | [`OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean),                                     | **Resolved       |
: **RESOLVED in `#9a`**                   : `HandoffEdge.shrPred` + `outerChildEdgeShr` across                : [`StmtSoundNested.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNested.lean)                                   : (`#9a`)**        :
:                                         : `OwnStateNested`, `ConcreteAbsInterp{Outer,Pipe,Main}NestedG`,    :                                                                                                                                                                                                :                  :
:                                         : `ConcreteAbsInterpDag{Pipe,Main}G`, and `funSpecPostNested`       :                                                                                                                                                                                                :                  :
| `Stmt.noEmitBackCalls` (`#11`) →        | `Stmt.noEmitBackCalls` deleted globally and replaced by           | [`State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/State.lean),                                                        | Partially        |
: `RegionAbs.noPureShr`                   : per-abstraction `RegionAbs.noPureShr` +                           : [`Translation/Syntax.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/Syntax.lean),                                             : resolved         :
:                                         : `StateRelITree.absTaintNoPureShr`; safe `&Mutex<T>` helpers whose : [`Examples/MutexIncr.lean`](file\:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MutexIncr.lean)                                              : (`#9a`);         :
:                                         : `emitBack = true` callee abstraction ends before exit verify with :                                                                                                                                                                                                : safe-wrapper     :
:                                         : `pureShrOk = true` (`Examples/MutexIncr.lean`). Remaining guard\: :                                                                                                                                                                                                : signature-taint  :
:                                         : `pureShrOk` is hardcoded `true` on `SafeFunDecl`                  :                                                                                                                                                                                                : guard open       :
:                                         : (`Translation/Syntax.lean`); flat `InitSym`/`FinalSym.mk` pin     :                                                                                                                                                                                                :                  :
:                                         : `noPureShr \:= !fd.isPureShrCallee`, whereas nested/DAG           :                                                                                                                                                                                                :                  :
:                                         : `InitSym.mkNested`/`FinalSym.mkNested`/`InitSymDag`/`FinalSymDag` :                                                                                                                                                                                                :                  :
:                                         : pin `noPureShr \:= fd.hasMutSignature || !fd.isPureShrCallee`,    :                                                                                                                                                                                                :                  :
:                                         : `MergeAbs` ORs `noPureShr`, `splitPendingMutBorrow{,Multi}` ORs   :                                                                                                                                                                                                :                  :
:                                         : `!noShrPipeSymB`, and taint only goes `false → true`, so a safe   :                                                                                                                                                                                                :                  :
:                                         : function cannot exit with a signature abstraction that absorbed   :                                                                                                                                                                                                :                  :
:                                         : an `emitBack = true` callee's abstraction (e.g., a safe wrapper   :                                                                                                                                                                                                :                  :
:                                         : returning `guard_deref_mut(g)` directly)                          :                                                                                                                                                                                                :                  :
| `mergeAbsWaits` (`hnoBoth`,             | `hmergeWaiters ≤ 1` and `duplicable ∨ waiterCount ≤ 1` **dropped  | [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean)                                     | Partially        |
: `hdisjWaits`, `hnoReach`) &             : in `#9a`** via per-edge `SlotKey.childOut prodId consId idx` +    :                                                                                                                                                                                                : resolved (`#9a`) :
: `mergeParentChildWaits`                 : `RegionAbs.edgeOutTys`; remaining pending-free / disjoint-waits   :                                                                                                                                                                                                :                  :
: (`hnoPending₀/₁`, `hnoOtherWaiter₁`,    : merge preconditions stay                                          :                                                                                                                                                                                                :                  :
: `hdisjWaits`, `hnoReach₁₀`)             :                                                                   :                                                                                                                                                                                                :                  :
| `UniversalNestedCtxWF.{hresLoan_indep,  | `ctx.resLoan` ignores return `DataVal` (`hresLoan_indep`),        | [`OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean)                                      | Open             |
: hresBor_dup, hresLoan_dup}` &           : `ctx.resBor`/`ctx.resLoan` are duplicable, and forwarded nested   :                                                                                                                                                                                                :                  :
: `splitLoanCtx` `⌜shr = []⌝`             : loan residuals require empty shared list (`shr = []`)             :                                                                                                                                                                                                :                  :

### 3.3 Generic Borrow-Checking Residual Boundaries (Stages 3 / 3b / 4)

The Stage 3 / 3b / 4 generic borrow-checking layer
([`LLBCSharp/Generic/`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/Syntax.lean))
retains eight explicit architectural boundaries:

1.  **Shared reference to a type parameter `&'ρ T` requires `T: 'static`
    (`noBorrows = true`)**:
    -   In
        [`Generic/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/Syntax.lean),
        `GTy.hasTopRefGen` / `hasTopRefOf` returns `!tp.noBorrows` on `.tvar` so
        that `&'ρ T` cannot instantiate to `&'ρ &'b U` and violate
        `Ty.noRefInRef` on nested/DAG callees. Mutable references `&'ρ mut T`
        and ADTs `&'ρ Adt<T>` still accept borrow-bearing `T`
        (`noBorrows = false`).
2.  **Borrow-bearing `T` inside generic `swap_via_guards<'0, T>`
    (`&'0 Mutex<T>`) & safe `LLBC` `Mutex<&'b mut Int>` linking (OPEN)**:
    -   Generic `swap_via_guards<'0, T>` requires `noBorrows := true` on `T`
        because interior-mutability `Mutex<T>` / `MutexGuard<'0, T>`
        (`regionBackModels := [none]`) with a borrow-bearing payload `T` hits
        three orthogonal gaps in the current nested-borrow model:
        `OwnVal.ProjResMut = False` for `b ∈ R`,
        `giveBackDataTy? [b] (&'0 Mutex<T>) = none`, and `llbcShrLeaves` not
        traversing `.adt` payloads — requiring RustBelt-style global
        lifetime-cancellation token bags.
    -   [`MutexBorrowAdequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MutexBorrowAdequacy.lean)
        (`mutex_borrow_swap_adequate`, returning `57`) verifies
        `Mutex<&'b mut Int>` + `guard_deref_mut` + `mem::swap` on a **direct
        hand-written `PL.Prog` Iris client** composing the 4 `PL`-level `LWP`
        specs in
        [`MutexGuardBorrow.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MutexGuardBorrow.lean)
        (`mutex_new_borrow_wp`, `mutex_lock_borrow_wp`,
        `guard_deref_mut_borrow_wp`, `guard_drop_borrow_wp`) with
        `memSwapPLDeclOf (.refMut 2 .int)` — **not** via `LinkedProgNested` /
        `ExternFunNested.WellFormedDag`. Safe `LLBC` `LinkedProgNested` extern
        integration of `Mutex<&'b mut Int>` (`guard_deref_mut` on
        `&'1 mut MutexGuard<'0, &'b mut Int>`) remains **open**, gated on the
        `.adt` `flatMut` rule below.
3.  **Input-`.symB` forwarding into nested-borrow callees
    (`projPartitionOkGen`)**:
    -   Generic wrappers forwarding a reborrowed input `.symB` directly into a
        nested-borrow callee (e.g., `call_mem_swap<T>` with `noBorrows = false`)
        are blocked by `projPartitionOkGen` in
        [`Generic/BorrowCheck.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean).
        Direct concrete safe callers invoking borrow-generalized `mem::swap`
        verify cleanly via `ExternFunNested.WellFormedDag` in
        [`GenericSafeAdequacyMemSwapBorrow.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyMemSwapBorrow.lean)
        and
        [`GenericSafeAdequacyMemSwapShr.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyMemSwapShr.lean).
4.  **`.adt` `flatMut` rule (`LLBC/Syntax.lean` &
    `LLBCSharp/Basic/Syntax.lean`)**:
    -   In
        [`LLBC/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBC/Syntax.lean)
        (`AdtSpec.flatMut`) and
        [`LLBCSharp/Basic/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Syntax.lean)
        (`Ty.flatMut` / `Ty.nestedMutShapeOk` both delegate `.adt s` to
        `s.flatMut`), an ADT satisfies `flatMut` iff
        `!args.hasBorrows || (rs.isEmpty && isFreeze && args.flatMut)`:
        -   `MutexGuard<'2, Int>` has `args = [Int]`
            (`args.hasBorrows = false`), so `flatMut = true` — hence
            `id<MutexGuard<'2, Int>>`
            ([`SubstTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTop.lean))
            and Stage 1b `&'1 mut MutexGuard<'0, Int>`
            ([`UnsafeMutexGuard.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeMutexGuard.lean))
            both work.
        -   `MutexGuard<'0, &'b mut Int>` has `args = [&'b mut Int]`
            (`args.hasBorrows = true`), `rs = [0] ≠ []`, and `isFreeze = false`,
            so `flatMut = false` and hence `nestedMutShapeOk = false`
            ([`LLBCSharp/Basic/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Syntax.lean));
            consequently `guard_deref_mut` on
            `&'1 mut MutexGuard<'0, &'b mut Int>` is not classified as a
            nested-borrow signature (`nestedInnerRegions* = []`), causing
            `InitSym` / `ExternFnBodySoundNested` to treat it as flat Stage 1a
            where `&'1 mut MutexGuard<'0, &'b mut Int>` fails `ProjInput`.
            Lifting this requires relaxing `.adt` `flatMut` across TCB
            `LLBC/Syntax.lean`, `LLBCSharp/Basic/Syntax.lean`, and `OwnVal`.
5.  **Flat-only scope of `SubstTopExpand{,Fanout}`**:
    -   Reference-expanding substitution (`expandRefMut = true` in
        [`SubstTopExpand.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpand.lean)
        and
        [`SubstTopExpandFanoutDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandFanoutDeriv.lean))
        covers flat Stage 1a generic derivations without `.callSymbolic`,
        `.endAbstraction*`, `.splitPendingMutBorrow`, or `.mergeAbs*`.
6.  **Remaining `ValidTySubst` / `ValidTySubstMulti` conjuncts**:
    -   [`ValidTySubst`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/Syntax.lean)
        (`12` conjuncts) and
        [`ValidTySubstMulti`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstCoreFanout.lean)
        (`12` conjuncts) require `noRefInRef`, `flatMut`, `isFlatSymForget`,
        `noRawPtrRegions`, `allRegions.length ≤ 1` (`ValidTySubst`) vs.
        `allRegions.Nodup` (`ValidTySubstMulti`), trait bounds (`isCopy`,
        `isFreeze`, `isSend`, `isSync`, `noBorrows`), disjointness of
        `τs.allRegions` from `fnRegions`, and pairwise region disjointness
        across distinct type parameters.
7.  **Per-instantiation `θ` lowering validation premises**:
    -   Lowering theorems (`borrowChecksSafeNested_of_genDeriv_*` in
        [`SubstTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTop.lean),
        [`SubstTopFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopFanout.lean),
        [`SubstTopNestedCall.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopNestedCall.lean),
        [`SubstTopExpand.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpand.lean),
        and
        [`SubstTopExpandFanoutDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandFanoutDeriv.lean))
        take decidable per-`θ` concrete-validity side conditions
        (`FunDecl*SubstWF*`, `symEvalStmtGen_valid*`, `GenDeriv*ExitValid*`, and
        `SymEvalStmtGenSplitTaintOk` / `ReorgGen.splitPendingTaintOk`)
        discharged at each monomorphization site rather than a single
        `θ`-universal `∀ θ, ValidTySubst ... → BorrowChecksSafeNested` theorem.
8.  **Fan-out-only restrictions**:
    -   Multi-region DAG fan-out (`GenDerivDagExitValidFanout` in
        [`SubstTopFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopFanout.lean))
        forbids `.mutLoan` residual links on any implicit region `q` with
        `1 < (toSymbolicTy (θ q.1.id)).allRegions.length` (allowing only
        `.symProj` links, e.g., `choose<(&'2 mut Int, &'3 mut Int)>` with
        per-region `remSlotTys` via
        [`SubstInitFinalDagFanoutTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstInitFinalDagFanoutTop.lean))
        and requires `(gLinkLLBCTy? θ c l).isSome = true` unconditionally on
        implicit-region residual links.
    -   Path-indexed expand+fan-out (`FunDeclFlatSubstWFExpandFanout` in
        [`SubstTopExpandFanoutDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandFanoutDeriv.lean))
        additionally requires
        `flatTvarShapeOkExpandFanout (toSymbolicTy (θ tp.id)) = true` and
        `tp.outlivesRegions = []` whenever `tp.noBorrows = false` and
        `(toSymbolicTy (θ tp.id)).hasBorrows = true`.

--------------------------------------------------------------------------------

## 4. `HLLC` Target Semantics & Translation Theory Limitations (Historical)

In the earlier `HLLC` functional-translation backend (`HLLC/Semantics.lean`,
`HLLC/Syntax.lean`, and `LLBCSharp/HLLC/Basic/Semantics.lean`, superseded by the
ITree semantics in
[`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean)):

1.  **Single-variable loop accumulator in `HLLC.Expr.loop`**:
    -   `HLLC.Expr.loop (e_init : Expr) (x_acc : Var) (e_body : Expr)` binds a
        single variable `x_acc : Var`, and `makeLoopBodyContinuations` in
        `SymEvalStmtHLLC` packs only a single loop-carried variable /
        single-slot loop abstraction `A_loop` rather than a general tuple of all
        modified plain locals and active loop abstractions.
2.  **Hardcoded backward-function continuation shapes in
    `makeFunBodyContinuations` and `SymEvalCallSymbolicHLLC`**:
    -   While `LLBCSharp` (`InitSym`, `FinalSym`, `InstSig`, `BorrowChecks`) is
        fully general over arbitrary region lists `fd.regions` and
        parameter/return types, `makeFunBodyContinuations` and
        `SymEvalCallSymbolicHLLC` pattern-match on a fixed set of
        region/parameter shapes (0/1/2 mutable borrows, 1/2 regions) when
        constructing HLLC backward lambda expressions.
