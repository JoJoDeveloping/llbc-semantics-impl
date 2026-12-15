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

## Summary Overview

-   **1.1 — Loops reborrowing a shared reference (`&'a T`)** (**Heuristic,
    Resolved**): Supported via `synthesizeLoopInvariant?` /
    `postReorgForLoopBody` in
    [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean)
    — see
    [`SharedBorrowLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SharedBorrowLoop.lean).
-   **1.2 — Loops mutating composite values containing borrows
    (`(&'a mut i32, &'a mut i32)`)** (**Heuristic, Resolved**): Supported via
    recursive `alignValAtHoleSteps`, `joinAndCollapse?`, and
    `widenStatePlainList` in
    [`ReorgAndStateRel.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean),
    [`JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean),
    and
    [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean)
    — see
    [`CompositeBorrowLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/CompositeBorrowLoop.lean).
-   **1.3 — Multi-`continue` loops reborrowing distinct targets across
    branches** (**Heuristic, Resolved**): Supported via fixed-point
    `joinStateList?` + `checkStateRelWithJoin` in
    [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean)
    — see
    [`MultiContinueLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MultiContinueLoop.lean).
-   **2.1 — Flat heterogeneous sum variants with borrows (`Left(&mut x)` /
    `Left(&x)` / `Either<&mut A, &mut B>`) across a loop header** (**Theory &
    Checker, Resolved for flat (`τ.flatMut = true`) sums; Nested `&mut` in sums
    Open**): Resolved in Stages 1–3 via
    [`Val.symB`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Val.lean),
    [`SymEvalStmtITree.expandSymSum`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean),
    symmetric borrow/proj cancellation in
    [`JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean),
    and early-`break` cleanup in
    [`TranslateITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITree.lean)
    — see
    [`SumBorrowLoops.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SumBorrowLoops.lean).
    Non-flat nested mutable borrows inside sums (`!τ.flatMut`) remain open.
-   **2.2 — One-sided dead nested borrow blocking eager `Join-MutBorrows`**
    (**Heuristic & Theory, Resolved**): `SymEvalStmt.postReorg` +
    `postReorgForJoin` / `postReorgForLoopBody` in
    [`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean)
    — see
    [`PostReorg.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PostReorg.lean)
    and
    [`PostReorgLoop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PostReorgLoop.lean).
-   **3.1 — Ending a joined mutable borrow of a non-plain type
    (`&mut (&'a mut T)`) whose loan is inside an abstraction; nested borrows
    across calls; generic borrow-checking & borrow-generalized unsafe externs**
    (**Theory (`LLBCSharp`, Stages 1b–4 Complete)**): Stages 1b–2b verify
    2-level & general-DAG nested mutable borrows, shared reborrowing
    (`&'b (&'a T)`), `Mutex::incr`, multi-outer/multi-inner/depth-3 callees
    (`DagBorrows`), and flat-mut split projectors (`EitherMut`, `Pair2Mut` in
    `SplitProj`), with
    `paramKeyPreserving`/`AbsProj.keyPres`/`InternalLink.pendingMut`/`Stmt.noEmitBackCalls`
    removed, `remSlotTys` and `remEdgeSlotTys` moved out of TCB `LLBC/*` and
    automatically inferred purely from function signatures
    (`Translation/InferRemSlots.lean`, so `#compile_llbc_prog` compiles plain
    `LLBC.Prog`s directly), real `mv`-dependent `adtForgetBackVal`, and all
    hypothesis-bundling structs removed. Stages 3, 3b (`3b-1`/`3b-2`/`3b-3`),
    and 4 add polymorphic generic borrow-checking (`LLBCSharp/Generic/*`),
    `&'a Int` instantiation (`noShrBorrows`/`hasTopRef` lift + linear concrete
    `.borrowShr` in `splitPendingMutBorrow{,Multi}`), DAG externs
    (`ExternFunNested.WellFormedDag` for borrow-generalized `mem::swap` at
    `&'a mut Int` and `&'a Int`), direct `PL`-level `Mutex<&'b mut Int>`
    adequacy (`MutexBorrowAdequacy.mutex_borrow_swap_adequate`; safe `LLBC`
    `LinkedProgNested` extern integration of `Mutex<&'b mut Int>` remains open),
    multi-lifetime fan-out (`(&'2 mut Int, &'3 mut Int)` plus repeated lifetimes
    inside `T` such as `(&'2 mut Int, &'2 mut Int)`, `(&'2 mut Int, &'2 Int)`,
    `(&'2 Int, &'2 Int)`, and `((&'2 mut Int, &'3 mut Int), &'2 mut Int)`),
    `&mut`-in-`T` generic composition (`apply_id_twice<&'2 mut Int>` via
    `SubstTopExpandCall`) and 2-tier nested `&'2 mut (&'3 mut Int)` inside `T`
    (`SubstNestedTvarTop`), polymorphic regionless `box_leak_val<T: 'static>` /
    `leak_and_swap<T: 'static>`, and first-class `'static` lifetimes
    (`staticRegion := 0xFFFFFFFF`, `0`-backward-closure `'static`-only ABI,
    `'static ↦ 'a` call coercion, `freezeStatic`, polymorphic `T: 'static` at
    `&'static Int` / `&'static mut Int` via `Generic/SubstStatic.lean`, and
    detached `spawn_detached` capturing `'static` references via
    `static_spawn_detached_adequate` — verified in `StaticLifetimes.lean`).
    Residual structural guards, generic boundaries, and `'static` scope
    boundaries are tracked in §3.2, §3.3, and §5.
-   **4.1 — Multi-variable / multi-borrow loop accumulators and multi-region
    backward functions in HLLC** (**Theory (`HLLC` translation, historical)**):
    Single-`x_acc` `.loop` in historical `HLLC/Semantics.lean` & hardcoded
    continuations in `LLBCSharp/HLLC/Basic/Semantics.lean` (superseded by ITree
    semantics).
-   **6.1 — `panic=unwind` stack unwinding, call `onUnwind` cleanup edges,
    `abort`, and `catch_unwind`** (**Theory, Elaborator, Generic Lowering, &
    Flagship Case Studies Complete; Scope Boundaries Explicit**): 3-outcome
    failure separation (`PL.Iris.Effect.{panic, abort, ret, brk, cont}` with UB
    as operational stuckness in `PL.Iris`, and
    `ITree.BaseE.{unwind, abort, ub}`, `ITree.catchUnwind`,
    `FailPost.{onUnwind, onAbort}` / `wpWithAbort`), Rust-MIR-style
    `Stmt.call ... (onUnwind : Stmt := .panic)` + `Stmt.abort` (and polymorphic
    `GStmt.call ... onUnwind` + `GStmt.abort`), topology-preserving panic exit
    (`FinalSym{,Nested,Dag,Gen}Panic`, `InstSig{,Dag}Panic`, `GInstSigPanic`),
    3-tier `FnLean` ABI synthesized by `#compile_llbc_prog` / `#compile_llbc`,
    `abortExtern` + Regime A/B `catchUnwind{,FlatRet}Extern` + polymorphic
    `gCatchUnwind{,2,Mut}Sig`, **15** new closed `.NotStuck` adequacy theorems
    (`cs1`–`cs8` in
    [`PanicUnwindCore.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindCore.lean),
    [`PanicUnwindRAII.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindRAII.lean),
    and
    [`PanicUnwindGeneric.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindGeneric.lean),
    re-exported by
    [`PanicUnwind.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwind.lean)),
    plus executable and declarative §6.1.9 borrow-checker rejection theorems in
    [`PanicUnwindReject.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindReject.lean).
    All **162** closed adequacy entry points in
    [`Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean)
    verify under `[propext, Classical.choice, Quot.sound]` with zero `sorry`.
    Intentional scope and `PL.Iris` operational-modeling boundaries are tracked
    in §6.2.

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

### 2.1 Heterogeneous Sum Variants Carrying Borrows (`Left(&mut x)` vs. `Right(())`) — **Resolved for Flat Sum Borrows (`SumBorrowLoops.lean`); Nested `&mut` in Sums Open**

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
-   **At a loop header with flat borrow-bearing sums (`Pattern A/B/C`,
    Resolved)**:
    -   [`SumBorrowLoops.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SumBorrowLoops.lean)
        verifies 4 end-to-end programs via `#compile_llbc_prog` and closed
        `PL.Iris` `.NotStuck` adequacy covering:
        1.  **Pattern A (local & `'0` param `Either<&'a mut Int, ()>`)**:
            concrete `Left(&mut x)` entry without pre-loop `if/else`, widening
            with `Right(())` at the loop header via `.symB` projectors,
            symmetric multi-kind `merge{Mut,Shr,Proj}Cancel` cancellation in
            [`JoinCollapse.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/JoinCollapse.lean)
            and
            [`StateRelITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/StateRelITree.lean),
            and early `break` teardown on `.symB` both when returning directly
            (`hasNonRetOuterEnvLoan` + `.ret` `expandSymSumFallback` in
            [`TranslateITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITree.lean))
            and before post-loop `match opt`.
        2.  **Pattern B (`Either<&'a Int, ()>`)**: shared-borrow sum loops
            across local stack borrows and `'0` parameters read via both `copy`
            and `move` projections.
        3.  **Pattern C (`Either<&'a mut Int, &'b mut Int>`)**: two-variant
            mutable-borrow loops alternating `Left(&mut *x)` and
            `Right(&mut *y)` in both single-region (`regions := [0]`) and
            distinct-region (`regions := [0, 1]`) callees.
-   **Remaining boundary (Non-flat nested `&mut` in sums, `!τ.flatMut`)**:
    -   Flat borrow-bearing sum widening relies on
        [`Val.symB`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Val.lean)
        plus `SymEvalStmtITree.expandSymSum`, which require sum variant payloads
        not to contain nested mutable borrows (`!τ.flatMut`, e.g.,
        `Either<&mut (&mut Int), ()>` or `&mut (Either<&mut Int, ()>)`), and
        remains open outside the flat sum fragment (cf. Aeneas's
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
        -   **Zero `remSlotTys` / `remEdgeSlotTys` on input, generic, and
            linking ASTs**: `LLBC.FunDecl`, `LLBC.FunSig`, `GFunDecl`,
            `SafeFunDecl`, and `ExternFunNested` carry no `remSlotTys` or
            `remEdgeSlotTys` fields; residual borrow slots on internal
            `LLBCSharp.FunDecl` are inferred purely from the function signature
            in
            [`Translation/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/Syntax.lean)
            and
            [`LinkedProgNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean).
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
        `ITree.ub` discharged by the user's WP proof),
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
-   **Stage 4 & First-Class `'static` Lifetimes Status (Regionless
    `box_leak_val` / `leak_and_swap`, `freezeStatic`, Polymorphic `T: 'static`,
    & `'static` `spawn_detached` Complete)**:
    -   Upgraded polymorphic `box_leak_val<T: 'static> -> &'static mut T` and
        `leak_and_swap<T: 'static>(x: T, y: T) -> &'static mut T` to true
        regionless `'static` signatures (`regions := []`, `0` backward closures)
        across
        [`BoxLeakVal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/BoxLeakVal.lean),
        [`BoxLeakGenDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BoxLeakGenDeriv.lean),
        [`GenericSafeInstBoxLeak.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeInstBoxLeak.lean),
        and
        [`GenericSafeAdequacyBoxLeak.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeAdequacyBoxLeak.lean),
        closing `leak_and_swap_int_adequate` and `leak_and_swap_cell_adequate`.
    -   Added first-class `'static` lifetimes (`staticRegion := 0xFFFFFFFF`,
        `Ty.staticShapeOk`, `FunDecl.hasNonStaticMutSignature`,
        `ReorgCoreI.{freezeStatic, dropStaticMut, dropStaticLoanMut,
        clearStaticAbs}`, persistent static-abstraction ownership
        (`OwnAbsEntryNested`'s `A.isStatic = true` branch) in
        [`OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean),
        polymorphic borrow-bearing `'static` instantiation in
        [`Generic/SubstStatic.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstStatic.lean),
        and `'static`-capturing `spawn_detached` soundness in
        [`SpawnStaticSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnStaticSound.lean)),
        verified across 4 closed `.NotStuck` adequacy theorems and 12 negative
        `by decide` tests in
        [`StaticLifetimes.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/StaticLifetimes.lean)
        (`static_box_leak_mut_adequate`, `static_mutex_freeze_adequate`,
        `static_spawn_detached_adequate`, `static_poly_id_pair_swap_adequate`).
        See §5 for the full `'static` scope inventory.
-   **Adequacy status**: All **162** closed adequacy entry points in
    [`Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean)
    (**161** borrow-checked compiled `LLBC` programs — `63` Stage 1a + `27`
    Stage 1b/2a/2b + `50` Stage 3 / Stage 3b / Stage 4 generic adequacy + `2`
    Stage 3b-2 borrow-generalized `mem::swap` adequacy + `4` first-class
    `'static` lifetime adequacy + `15` `panic=unwind` / `catch_unwind` / `abort`
    flagship adequacy — plus **1** direct `PL`-level Iris adequacy client
    `MutexBorrowAdequacy.mutex_borrow_swap_adequate`) are closed
    `_root_.Iris.ProgramLogic.adequate .NotStuck` theorems with strictly
    standard axioms (`[propext, Classical.choice, Quot.sound]`) and zero
    `sorry`s.

### 3.2 Known Core / Nested / DAG Guard Inventory

Every known program-rejecting core/nested/DAG structural side condition is
tracked below:

-   **Nested callee parameter `Ty.noRefInRef`
    (`isEmpty || params.all Ty.noRefInRef`)** — *Flat resolved (`#8b`);
    nested/DAG deferred*: Rejects `&'b (&'a T)` parameters on nested/DAG callees
    (flat callers & callees support `&'b (&'a T)` via Layer `0b-i`). Lives in
    [`funDeclNestedSigWF` / `funDeclDagSigWF`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean)
    and
    [`Stage1bSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/Stage1bSound.lean).
-   **Layer `0b-i` shared-reborrow guards (`Ty.canUnfoldShared`,
    `opaqueSharedRetOk`)** — *Open*: `Ty.canUnfoldShared` is `false` for
    `.sum`/`.adt`/`.refMut`/`.rawPtr`/`.unsafeCell` pointees (blocking
    shared-reborrow unfolding through those pointees); calls passing an opaque
    `&ρ_b τ_in` argument additionally require `opaqueSharedRetOk` (callee
    `retTy` may not mention any region of `τ_in` other than `ρ_b`). Lives in
    [`Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Syntax.lean)
    and
    [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean).
-   **`wellShapedDagSig` (`#9b`) — depth-≥-3, sibling outlives, multi-outer,
    multi-inner** — *Partially resolved (`#9b` + Stage 3b-1); remaining checks
    open*: Resolved for general DAG callees &
    depth-2/sibling/multi-outer/multi-inner callers in `#9b` (`choose_outlives`,
    `id_second_outlives`, `f_mut2`, `id_pair_mut`, `set_mut3`, `id_mut3`);
    `nestedChildGiveBackSomeDag` generalized in Stage 3b-1 for shared-only inner
    regions (`&'b mut &'a Int`); still requires `noDeepAdtShr`,
    `nestedParamInnerCleanDag`, `mayEmitDirectMutProjDag` disjointness, return
    alignment (`retNestedChildMatchesEraseDag`), `isDagAcyclic`, and outlives
    endpoint membership in `regions`. Lives in
    [`SemanticsDagBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean)
    and
    [`Examples/DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean).
-   **Depth-≥-3 concrete local-root calling (`main_mut3_*`) & depth-3-in-depth-3
    wrappers (`wrap_set_mut3`)** — *Open post-`#9b` limitation*: Concrete
    local-root ending of depth-≥-3 borrows stops at `endMut` because
    `OwnVal.ProjResMut` does not propagate `resBor` hop-by-hop across multiple
    nested levels; depth-3 wrappers calling depth-3 callees hit a redundant
    transitive `waitsOn` edge in `mergeAbsWaits` (`A2.waitsOn = [4, 1]` vs
    `[4]`). Depth-3 callees themselves (`set_mut3`, `id_mut3`) compile and
    certify via `idMut3OnlyProg_fnSpecs_sound`. Lives in
    [`Examples/DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean)
    and
    [`StmtSoundDagPost.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundDagPost.lean).
-   **Split-projector rules (`splitProjLoans` / `splitProjBorrows`) &
    `wellShapedDagSig.noNestedMutInSumDag`** — *Resolved (`0b-iii`) for
    `τ.flatMut = true`; guards explicit*: Flat-mut split projectors
    (`EitherMut`, `Pair2Mut`) resolved in Layer `0b-iii`
    ([`Examples/SplitProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SplitProj.lean));
    split rules require `hflat : τ.flatMut = true` (excluding nested
    `.refMut r1 (.refMut r2 T)`), `hnr : τ.noRawPtrRegions = true`, `hnotValSym`
    (`splitProjLoans` fires only once `.symB σ` has left all values), and
    `hfreshGlobal`/`hlocalFresh`; `mergeGB`/`splitGB` return `Option` (`none` →
    `ITree.ub` discharged by user WP); `noNestedMutInSumDag` still guards nested
    `&mut` under a `.sum` on DAG callees. Lives in
    [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean)
    and
    [`StateRelSoundSplitProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StateRelSoundSplitProj.lean).
-   **`hasSelfNestedMut == false` &
    `!isEmpty || (remSlotTys.isEmpty && remEdgeSlotTys.isEmpty)`** — *By
    design*: Rejects `&'a mut &'a T`; forbids residual slot hints on flat Stage
    1a functions. Lives in
    [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean)
    and
    [`LinkedProgNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean).
-   **`InstSig.mkNested.hord` / `InstSigDag.hord`** — *Stage 2b*: Requires
    nested mutable borrows in call arguments to appear before symbolic
    projectors in fixed slot order. Lives in
    [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean)
    and
    [`SemanticsDagBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean).
-   **`FinalSym.mkNested` / `FinalSymDag.mk` link-ordering & signature-inferred
    `remSlotTys` / `remEdgeSlotTys`** — ***Signature-Only Inference Implemented
    ([`Translation/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/Syntax.lean),
    [`Translation/InferRemSlots.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/InferRemSlots.lean))***:
    `SafeFunDecl.toSymbolicFunDecl`, `ExternFunNested.toSymbolicStub`,
    `substGFunDecl`, `#compile_llbc_prog`, and `#compile_llbc` infer both
    `remSlotTys` and `remEdgeSlotTys` deterministically from
    `(regions, params, retTy, outlives)` alone (`inferRemSlotTysSig`
    whole-slot-first + `.pair` leaf fallback, and `inferRemEdgeSlotTysSig` Kahn
    topological peeling over `outlivesChildrenFor` with
    `immediateActiveShorts`), with `remSlotTys` / `remEdgeSlotTys` fields
    deleted from `SafeFunDecl`, `ExternFunNested`, and `GFunDecl`. Three
    structural boundaries remain in the underlying `FinalSym*` /
    `EraseBackRegion*` representation: (1) bodies that internally
    overwrite/reborrow a returned nested borrow when `paramNest = retNest`
    (`dup_rebor` / `rebor_id_nested`), which would require fusing
    `(back_pipe_ρ, back_main_ρ)` into a single per-region backward closure
    across `EraseBackRegion*` and `IrisWP`; (2) branching multi-target outlives
    (`'0 : '1, '0 : '2` where one `'0` loan dynamically flows to `'1` on one
    branch and `'2` on another), which would require `Option`/tagged dynamic
    edge payloads in `FinalSymDag`; and (3) field-splitting mutations on a
    nested same-region mutable-borrow pair `s : &'b mut (&'a mut T, &'a mut U)`
    when `retNest = []` (`(*s).0 = move y`, emitting leaf `[T, U]`
    `InternalLink`s vs. whole-slot `[.pair T U]` preserved by
    `subtractSlotDataTys` for generic `T = (&'a mut T, &'a mut U)` lowering),
    which would require `.pair` residual-slot normalization in `FinalSym*` /
    `EraseBackRegion*` (raw `LLBCSharp.FunDecl` declarations via `#compile_llbc`
    can still set explicit leaf `remSlotTys`). Lives in
    [`InferRemSlots.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/InferRemSlots.lean),
    [`SemanticsBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean),
    and
    [`Generic/BorrowCheck.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean).
-   **Extern & entry-point signature restrictions
    (`ExternFunNested.WellFormedDag`, `outlives = []`)** — *DAG externs
    (`mem::swap`) **Resolved (Stage 3b-2)**; safe `LLBC` `Mutex<&'b mut Int>`
    linking **Open**; entry-point `outlives = []` by design*: General DAG extern
    signatures resolved in Stage 3b-2 via `ExternFunNested.WellFormedDag` /
    `pl_adequate_lit_of_linkedProgDag_wp` for borrow-generalized `mem::swap` at
    `&'a mut Int` and `&'a Int`; **safe `LLBC` `LinkedProgNested` extern
    integration of `Mutex<&'b mut Int>` (`guard_deref_mut` on
    `&'1 mut MutexGuard<'0, &'b mut Int>`) remains OPEN** (gated on `.adt`
    `flatMut`, see §3.3 — `MutexBorrowAdequacy.mutex_borrow_swap_adequate`
    proves a direct hand-written `PL.Prog` client); flat Stage 1a externs still
    require `outlives.isEmpty` and top-level entry points require
    `sig.outlives = []`. Lives in
    [`LinkedProgNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNested.lean),
    [`LinkedProgNestedAdequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNestedAdequacy.lean),
    and
    [`LinkedProg.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProg.lean).
-   **`splitPendingMutBorrow` / `splitPendingMutBorrowMulti`** — ***Resolved
    (`#9b` + Stage 3b-1)** for
    `EqUpToRegions ∧ !hasTopRef ∧ flatMut ∧ noRawPtrRegions`*:
    Multi-inner-region outer loans (`&'b mut (&'c mut Int, &'d mut Int)`)
    resolved in `#9b` (`main_rebor_multi_inner_adequate`); `&'b mut &'a T` exit
    resolved in Stage 3b-1 for
    `EqUpToRegions τ_v τ' ∧ !τ'.hasTopRef ∧ τ'.flatMut ∧ τ'.noRawPtrRegions`,
    transferring concrete `.borrowShr` leaves linearly into `A_pipe` (with
    per-target `borLeavesFrac` conservation in `splitPendingMutBorrowMulti`).
    Lives in
    [`Val.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Val.lean),
    [`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean),
    [`ReorgSoundSplitPendingFinal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundSplitPendingFinal.lean),
    and
    [`ReorgSoundSplitPendingMultiFinal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/ReorgSoundSplitPendingMultiFinal.lean).
-   **`toAbs.hnonNested`, `endAbstraction`/`endAbstractionNested`
    (`hwaits`/`hnoWaiter`), and flat-only `mergeAbs`** — *Open*: `toAbs` rejects
    nested borrows into abstractions; ending an abstraction requires no active
    waiter (`hnoWaiter`) and flat `endAbstraction` requires `waitsOn = []`.
    Lives in
    [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean)
    and
    [`SemanticsITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean).
-   **`absChildOutShrInputs` (`#6`)** — ***Resolved (`#9a`)***: Upgraded from
    `emp` to live per-edge `remAbsShr` + `HandoffEdge.shrPred` +
    `outerChildEdgeShr` across `OwnStateNested`,
    `ConcreteAbsInterp{Outer,Pipe,Main}NestedG`,
    `ConcreteAbsInterpDag{Pipe,Main}G`, and `funSpecPostNested`. Lives in
    [`OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean)
    and
    [`StmtSoundNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNested.lean).
-   **`Stmt.noEmitBackCalls` (`#11`) → `RegionAbs.noPureShr`** — *Partially
    resolved (`#9a`); safe-wrapper signature-taint guard open*:
    `Stmt.noEmitBackCalls` deleted globally and replaced by per-abstraction
    `RegionAbs.noPureShr` + `StateRelITree.absTaintNoPureShr`; safe `&Mutex<T>`
    helpers whose `emitBack = true` callee abstraction ends before exit verify
    with `pureShrOk = true`
    ([`Examples/MutexIncr.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/MutexIncr.lean)).
    Remaining guard: while `LLBCSharp.FunDecl` and `LLBC.FunSig` default
    `pureShrOk` to `true` (and support `pureShrOk := false`, tested directly in
    [`Examples/NoPureShrCertRegression.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NoPureShrCertRegression.lean)),
    `SafeFunDecl` in
    [`Translation/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/Syntax.lean)
    currently hardcodes `toSymbolicFunDecl.pureShrOk = true`; flat
    `InitSym`/`FinalSym.mk` (and `collectFinalSteps?` in
    [`TranslateITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITree.lean))
    pin `noPureShr := !fd.isPureShrCallee`, whereas nested/DAG
    `InitSym.mkNested`/`FinalSym.mkNested`/`InitSymDag`/`FinalSymDag` pin
    `noPureShr := fd.hasNonStaticMutSignature || !fd.isPureShrCallee` (with
    `noPureShr := false` on `'static` abstractions), `MergeAbs` ORs `noPureShr`,
    `splitPendingMutBorrow{,Multi}` ORs `!noShrPipeSymB`, and taint only goes
    `false → true`, so a `SafeFunDecl` (`pureShrOk = true`) cannot exit with a
    signature abstraction that absorbed an `emitBack = true` callee's
    abstraction (e.g., returning `guard_deref_mut(g)` directly without extending
    `SafeFunDecl` with a `pureShrOk` field). Lives in
    [`State.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/State.lean).
-   **`mergeAbsWaits` (`hnoBoth`, `hdisjWaits`, `hnoReach`) &
    `mergeParentChildWaits` (`hnoPending₀/₁`, `hnoOtherWaiter₁`, `hdisjWaits`,
    `hnoReach₁₀`)** — *Partially resolved (`#9a`)*: `hmergeWaiters ≤ 1` and
    `duplicable ∨ waiterCount ≤ 1` dropped in `#9a` via per-edge
    `SlotKey.childOut prodId consId idx` + `RegionAbs.edgeOutTys`; remaining
    pending-free / disjoint-waits merge preconditions stay in
    [`RefinementITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean).
-   **`UniversalNestedCtxWF.{hresLoan_indep, hresBor_dup, hresLoan_dup}` &
    `splitLoanCtx` `⌜shr = []⌝`** — *Open*: `ctx.resLoan` ignores return
    `DataVal` (`hresLoan_indep`), `ctx.resBor`/`ctx.resLoan` are duplicable, and
    forwarded nested loan residuals require empty shared list (`shr = []`).
    Lives in
    [`OwnStateNested.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean).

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
5.  **Scope of `SubstTopExpand{,Call,Fanout}` & bare-`.tvar` `flatTvarShapeOk`
    on bare `&'a T`**:
    -   Reference-expanding substitution (`expandRefMut = true`) now covers flat
        Stage 1a generic derivations
        ([`SubstTopExpand.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpand.lean)),
        flat generic-calling-generic `.callSymbolic` + `.mergeAbs` composition
        (`MergeAbsGen.projCancel` → `MergeAbs.mutCancel` in
        [`SubstTopExpandCall.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandCall.lean),
        verified end-to-end on `apply_id_twice<&'2 mut Int>` in
        [`GenericSafeComposeMut.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeComposeMut.lean)),
        and multi-region / repeated-lifetime expand+fan-out (`id` and
        `pair_swap` on `(&'2 mut Int, &'3 mut Int)`,
        `(&'2 mut Int, &'2 mut Int)`, and
        `((&'2 mut Int, &'3 mut Int), &'2 mut Int)` via
        [`SubstTopExpandFanoutMerge.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandFanoutMerge.lean)
        and
        [`SubstTopExpandFanoutDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandFanoutDeriv.lean),
        without `.endAbstraction*` or `.splitPendingMutBorrow`).
    -   2-tier nested mutable references `T = &'a mut τ_in` (`τ_in.hasBorrows ∧
        τ_in.flatMut ∧ giveBackDataTy? [b] τ_in = some (eraseTyData τ_in)`, e.g.
        `T = &'2 mut (&'3 mut Int)`) on top-level/tuple type-parameter generics
        (`id`, `pair_swap`, `outerRegionsOfImplicit r_tp = []`) lower directly
        into Stage 1b `BorrowChecksSemNested` via
        [`SubstNestedTvarTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstNestedTvarTop.lean)
        (verified end-to-end in
        [`GenericSafeMutInT.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeMutInT.lean)),
        whereas 3-tier `swap<'0, &'2 mut (&'3 mut Int)>`
        (`&'0 mut (&'2 mut (&'3 mut Int))`) remains gated on depth-3 local-root
        `ProjResMut` propagation (§3.2).
    -   For non-expanding lowering (`expandRefMut = false`), bare `.tvar`
        parameter/return positions outside `&'ρ mut T` require
        `SubstInstSig.flatTvarShapeOk false` (`!τ.hasBorrows || τ.isSymProjHead`
        in
        [`SubstInstSig.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstInstSig.lean)
        and `SubstInitFinalDag.tvarSymProjOk`), where `Ty.isSymProjHead` holds
        on `.adt` and `.sum` heads (e.g., `MutexGuard<'2, Int>`,
        `Option<&'2 Int>` in `pair_swap` and `apply_id_twice`), whereas bare
        `&'2 Int` lowers under `&'ρ mut T` (`swap<'0, &'2 Int>`,
        `choose<'0, &'2 Int>`, `f_mut2<'0, '1, &'2 Int>`) rather than bare
        top-level `T`.
6.  **Remaining `ValidTySubst` / `ValidTySubstMulti` / `ValidTySubstNested2` /
    `ValidTyInstGen` conjuncts**:
    -   [`ValidTySubst`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/Syntax.lean)
        (`14` conjuncts) and
        [`ValidTySubstMulti`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstCoreFanout.lean)
        (`13` conjuncts — `τs.allRegions.Nodup` is lifted, supporting repeated
        lifetimes inside a single `T` via `mapRegionDedup`,
        `substGAbsProjDedup?`, and `SubstTopExpandFanoutMerge`, verified in
        [`GenericSafeRepeatedLifetimes.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeRepeatedLifetimes.lean))
        require `noRefInRef`, `flatMut`, `isFlatSymForget`, `noRawPtrRegions`,
        `allRegions.length ≤ 1` (`ValidTySubst` only), trait bounds (`isCopy`,
        `isFreeze`, `isSend`, `isSync`, `noBorrows`), disjointness of
        `τs.allRegions` from `fnRegions`, pairwise region disjointness across
        distinct type parameters, `τs.containsRegion staticRegion = false`, and
        `tp.isStatic = true → τs.nonStaticRegions = []`;
        [`ValidTySubstNested2`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstNestedTvarCore.lean)
        relaxes `flatMut` on top-level `.tvar`s to 2-tier `.refMut ρ_out τ_in`
        (`τ_in.flatMut = true`); generic call-site
        [`ValidTyInstGen`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean)
        (`17` conjuncts) additionally enforces
        `tp.outlivesRegions ≠ [] → τ.hasBorrowsOf tps = false` and `'static`
        shape / non-escalation invariants on outlives-free
        `SymEvalStmtGen.callSymbolic` callees.
7.  **Per-instantiation `θ` lowering validation premises**:
    -   Lowering theorems (`borrowChecksSafeNested_of_genDeriv_*` in
        [`SubstTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTop.lean),
        [`SubstTopFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopFanout.lean),
        [`SubstTopNestedCall.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopNestedCall.lean),
        [`SubstTopExpand.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpand.lean),
        [`SubstTopExpandCall.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandCall.lean),
        [`SubstTopExpandFanoutDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandFanoutDeriv.lean),
        and
        [`SubstNestedTvarTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstNestedTvarTop.lean))
        take decidable per-`θ` concrete-validity side conditions
        (`FunDecl*SubstWF*`, `symEvalStmtGen_valid*`, `GenDeriv*ExitValid*`, and
        `SymEvalStmtGenSplitTaintOk{,_fan}` / `ReorgGen.splitPendingTaintOk*`)
        discharged at each monomorphization site rather than a single
        `θ`-universal `∀ θ, ValidTySubst ... → BorrowChecksSafeNested` theorem.
8.  **Fan-out-only restrictions**:
    -   Multi-region DAG fan-out (`GenDerivDagExitValidFanout` in
        [`SubstTopFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopFanout.lean))
        forbids `.mutLoan` residual links on any implicit region `q` with
        `1 < (toSymbolicTy (θ q.1.id)).allRegions.eraseDups.length` (allowing
        `.symProj` links — including 0-`DataVal` shared-borrow links such as
        `choose<'0, (&'2 Int, &'2 Int)>` under `hasMutSignature = true`, mixed
        `choose<'0, (&'2 mut Int, &'2 Int)>`, and multi-mutable
        `choose<(&'2 mut Int, &'3 mut Int)>` /
        `choose<(&'2 mut Int, &'2 mut Int)>` with deduplicated per-region
        `remSlotTys` via
        [`SubstInitFinalDagFanoutTop.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstInitFinalDagFanoutTop.lean)).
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

--------------------------------------------------------------------------------

## 5. First-Class `'static` Lifetimes: Supported Fragment & Explicit Boundaries

### 5.1 Supported & Verified `'static` Fragment

First-class `'static` lifetimes are represented by the reserved sentinel region
`staticRegion : LLBC.RegionVar := 0xFFFFFFFF`
([`Basic/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Syntax.lean))
and verified end-to-end without `'static`-specific `LLBC/*`, `PL/*`, `ITree/*`,
or `Translation/*` TCB extensions:

-   **Zero-backward-closure ABI (`FunDecl.hasNonStaticMutSignature`)**:
    Functions whose signatures mention only `'static` borrows (`regions = []`,
    `hasNonStaticMutSignature = false`) emit **`0` backward closures** in ITree
    semantics (`EraseReturn*`, `wrapReturnData*`, `finalCont*ITree`,
    `applyCallSymbolic*ITree`) and Iris postconditions (`funSpecPost*`), while
    internal `SemEnv.backs` binds a no-op stub (`fun _ => .ret []`) for static
    abstraction IDs.
-   **Call-argument `'static ↦ 'a` coercion without `'a ↦ 'static` escalation**:
    `WellTypedArg{,Nested,Dag}` permits `'static` shared and mutable borrows to
    satisfy finite callee lifetime parameters `'a ∈ fd.regions`, while rejecting
    any finite `'a` or stack loan from satisfying `&'static U` or
    `&'static mut U` (verified positively and negatively in
    [`StaticLifetimes.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/StaticLifetimes.lean)).
-   **Demand-driven mutable-to-shared freezing & static teardown**:
    `ReorgCoreI.freezeStatic` freezes an unaliased `&'static mut U` (`loanMut ℓ`
    inside a static abstraction + shared loan `loanShr ℓ v` in the environment)
    into persistent shared `'static` ownership (`OwnAbsEntryNested`'s
    `A.isStatic = true` branch), and `dropStaticMut` / `dropStaticLoanMut` /
    `clearStaticAbs` tear down leaked `'static` mutable borrows at statement or
    branch exit (including pre-join `substLoan` + `toSymbolic` alignment across
    `if/else` branches).
-   **Regionless `box_leak_val` / `leak_and_swap<T: 'static>`, polymorphic
    `T: 'static`, and `'static` `spawn_detached`**:
    -   [`BoxLeakVal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/BoxLeakVal.lean)
        and
        [`BoxLeakGenDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BoxLeakGenDeriv.lean)
        verify `box_leak_val<T: 'static>(x: T) -> &'static mut T` and
        `leak_and_swap<T: 'static>(x: T, y: T) -> &'static mut T` with
        `regions = []` (`leak_and_swap_int_adequate`,
        `leak_and_swap_cell_adequate` in
        [`GenericSafeInstBoxLeak.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeInstBoxLeak.lean)).
    -   [`Generic/SubstStatic.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstStatic.lean)
        lowers `TyParamDecl.isStatic = true` generics (`id_static<T: 'static>`,
        `pair_swap_static<T: 'static, U: 'static>`) at borrow-bearing `'static`
        types (`&'static Int`, `&'static mut Int`) via
        `static_poly_id_pair_swap_adequate`.
    -   [`SpawnStaticSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnStaticSound.lean)
        proves `spawnDetachedStatic_sound`, allowing `spawn_detached` worker
        environments to capture `Send` `'static` references
        (`&'static AtomicI32`, `&'static Mutex<Int>`, and pairs thereof) by
        re-indexing shared-loan tokens across thread generation IDs
        (`shrTokMatch_send`), verified end to end in
        `static_spawn_detached_adequate`.

### 5.2 Intentional `'static` Non-Goals & Residual Boundaries

1.  **Flat-pointee top-level/pair `'static` discipline (`Ty.staticShapeOk` &
    `FunDecl.regionsStaticWF`)**:
    -   Directly under `&'static U` or `&'static mut U`, the pointee `U` must be
        borrow-free (`!U.hasBorrows && U.noRawPtrRegions`, e.g. `Int`,
        `(Int, Bool)`, `Option<Int>`, `Cell<Int>`, `Mutex<Int>`, `AtomicI32`),
        and `staticRegion` is forbidden inside `.sum`
        (`Option<&'static mut U>`), `.adt` (`MutexGuard<'static, U>`),
        `.unsafeCell`, nested references (`&'static (&'a U)`,
        `&'a mut (&'static U)`, `&'static mut (&'static U)`), explicit
        `fd.regions`, and `fd.outlives`. This guarantees no `.symB` or `AbsProj`
        ever mentions `staticRegion` and every static abstraction has
        `projs = []`.
2.  **Global `static S: T = ...` item declarations**:
    -   `LLBC.Prog` does not model static global item declarations; `'static`
        references are dynamically created via `box_leak_val` (or received as
        function parameters).
3.  **Reborrowing `&'static mut` into a new `'static` mutable reference
    outliving `p`, and return-position `'static ↦ 'a` coercion**:
    -   Finite `'a` reborrows (`let q: &'0 mut _ = &mut *p`) and call-argument
        `'static ↦ 'a` coercion work directly via `Reorg.endMutBorrow` and
        `WellTypedArg`, whereas reborrowing `&mut *p` or `&mut (*p).0` into a
        new `&'static mut` reference outliving `p`, or returning
        `p: &'static [mut] U` directly at return type `&'0 [mut] U`, is out of
        scope.
4.  **Live inner shared sub-borrows, duplicated returned `'static` shared
    borrows, and heterogeneous `'static` branch joins**:
    -   Passing an outer `&'static U` reference `q` to a call (or freezing `p`
        via `freezeStatic`) requires any inner shared sub-borrows
        `sub = &((*q).0)` to have ended first via `Reorg.endSharedLoan`.
    -   Returning duplicated `'static` shared references `(p, p)` aliasing the
        same loan ID, returning `'static` shared sub-borrows
        `&((*q).0) -> &'static V`, retaining `'static` typing across
        `if c { p1 } else { p2 }` joins of two pre-existing simultaneously live
        `&'static U` borrows, or joining a branch-local `box_leak_val` borrow
        with a stack borrow remain out of scope (branch-local newly leaked
        `&'static mut U` allocations on both sides of `if/else` join cleanly via
        pre-join `substLoan` + `toSymbolic`, verified in
        `static_box_leak_mut_adequate`).
5.  **Scope of generic `TyParamDecl.isStatic` lowering**:
    -   Borrow-bearing `'static` instantiations (`&'static U`, `&'static mut U`,
        and pairs thereof) lower through
        [`Generic/SubstStatic.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstStatic.lean)
        for regionless pure-routing generics (`regions = []`, e.g., `id_static`
        and `pair_swap_static`), while borrow-free `T: NoBorrows + 'static`
        generics calling `box_leak_val` lower through
        [`BoxLeakGenDeriv.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BoxLeakGenDeriv.lean)
        and `SubstTop.lean`. Generalizing `SubstTop{,Fanout,Expand,NestedTvar}`
        to mix borrow-bearing `'static` type arguments with finite lifetime
        parameters in the same generic function remains future work.
6.  **Joinable `spawn_joinable` with `'static` captures (vs.
    `spawn_detached`)**:
    -   [`SpawnStaticSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnStaticSound.lean)
        extends `spawn_detached` to worker environments capturing `Send`
        `'static` references, whereas `spawn_joinable` (and scoped
        region-polymorphic thread spawning) in
        [`SpawnSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnSound.lean)
        remains scoped to borrow-free `τ_Env` / `τ_Ret`.

--------------------------------------------------------------------------------

## 6. `panic=unwind` Stack Unwinding, Call Unwind Edges, `abort`, & `catch_unwind`

### 6.1 Supported & Verified `panic=unwind` Fragment

The `panic=unwind` extension
([`PLAN_PANIC_UNWIND.md`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/PLAN_PANIC_UNWIND.md))
distinguishes catchable stack unwinding from non-catchable process abort and
undefined behavior end-to-end across `PL`, `LLBC`, `ITree`, `LLBCSharp`, `Elab`,
`Generic`, and `Examples`:

-   **Three-outcome failure model & `ITree.catchUnwind`**:
    -   `PL.Iris.Effect` (`panic | abort | ret | brk | cont` in
        [`PL/Iris/Syntax.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Iris/Syntax.lean),
        with Undefined Behavior modeled as operational stuckness — irreducible
        expressions with `toVal = none`) and `ITree.BaseE`
        (`unwind | abort | ub` in
        [`ITree/Effect.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/ITree/Effect.lean))
        separate catchable unwinding (`.eff .panic` / `ITree.unwind`),
        non-catchable abort (`.eff .abort` / `ITree.abort`), and stuck UB
        (`PL.Iris` stuckness / `ITree.ub`).
    -   `ITree.catchUnwind`
        ([`ITree/ITree.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/ITree/ITree.lean))
        intercepts `BaseE.unwind` (`.inr ()`) while passing `BaseE.abort`,
        `BaseE.ub`, and user effects `E` through untouched; `wpWithFail` /
        `wpWithAbort` (`FailPost` in
        [`ITree/Iris/WeakestPre.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/ITree/Iris/WeakestPre.lean))
        soundly track independent `onUnwind` and `onAbort` postconditions while
        `ITree.ub` requires `False`.
-   **Rust-MIR-style call `onUnwind` cleanup edges & `Stmt.abort`**:
    -   `LLBC.Stmt.call`, `PL.Stmt.call`, `LLBCSharp.Stmt.call`, and
        `Generic.GStmt.call` carry an explicit `(onUnwind : *Stmt := .panic)`
        cleanup continuation (lowering via `PL.Iris.Expr.onUnwind` /
        `EctxItem.onUnwind`), alongside `Stmt.abort` / `GStmt.abort`
        (`UnwindTerminate(InCleanup)` / `std::process::abort`).
    -   Unwind edges execute arbitrary real `LLBC` code — RAII guard drop calls
        (`MutexGuard::drop`, `RefMut::drop`), `Vec<Int>` pop/free loops, caller
        `&mut` mutations, and nested `onUnwind := .abort` double-panic guards —
        verified in `cs5a`, `cs5b`, `cs6c`, `cs8a`, and `cs8b`.
-   **Topology-preserving `.panic` exit & 3-tier `FnLean` ABI**:
    -   `FinalSym{,Nested,Dag}Panic`, `InstSig{,Dag}Panic`, `FinalSymGenPanic`,
        and `GInstSigPanic` preserve the function's full parameter region-DAG
        topology `(paramTys, retTy)` while omitting `ProjOutput` on `retTy`
        (`A_out = ∅`), returning panic-edge backward closures `FnPanicData E`
        (`FnOutcome E := FnRetData E ⊕ FnPanicData E`) proved sound in
        [`StmtSoundProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundProj.lean),
        [`StmtSoundNestedCallPanic.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNestedCallPanic.lean),
        [`StmtSoundDagCallPanic.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundDagCallPanic.lean),
        [`FnSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/FnSound.lean),
        [`FnSoundNestedPanic.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/FnSoundNestedPanic.lean),
        [`FnSoundDagPanic.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/FnSoundDagPanic.lean),
        [`SubstPanicCore.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstPanicCore.lean),
        [`SubstPanicFanout.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstPanicFanout.lean),
        and
        [`SubstTopExpandCallPanic.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandCallPanic.lean).
    -   `#compile_llbc_prog` and `#compile_llbc`
        ([`CompileLLBC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/CompileLLBC.lean))
        keep clean Tier-1/Tier-2 `EraseReturn*` signatures for all non-mutable
        and non-unwinding functions while emitting Tier-3
        `EraseReturn* ⊕ ErasePanicReturn*` (`FnLeanPanic*`) only when a function
        both has `hasNonStaticMutSignature = true` and may unwind.
-   **Higher-order `catch_unwind` & `abort` externs and flagship case studies**:
    -   [`Examples/Lib/PanicUnwind.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/PanicUnwind.lean)
        and
        [`Examples/Lib/PanicUnwindFlatRet.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/PanicUnwindFlatRet.lean)
        provide `abortExtern`, Regime A `catchUnwindExtern` (arbitrary Stage 1a
        / 1b-nested / 2b-DAG / `'static` `τ_Env` with `!τ_R.hasMutBorrows`),
        Regime B `catchUnwindFlatRetExtern` (Stage 1a flat mutable-borrow
        `Result<τ_R, ()>`), and polymorphic `gCatchUnwind{,2,Mut}Sig` (plus
        library `gAbortSig` / `gAbortUnitSig` signatures alongside generic
        `GStmt.abort`).
    -   [`PanicUnwindCore.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindCore.lean),
        [`PanicUnwindRAII.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindRAII.lean),
        and
        [`PanicUnwindGeneric.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindGeneric.lean)
        (aggregated in
        [`PanicUnwind.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwind.lean))
        verify **15** closed `.NotStuck` `PL` adequacy theorems across
        `cs1`–`cs8` (including `.eff .abort` adequacy for `cs7` and `cs8b` plus
        negative `cs7_wp_no_abort_false`), while
        [`PanicUnwindReject.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindReject.lean)
        (with companions `PanicUnwindReject{Base,Reorg,Rel}.lean`) verifies both
        executable (`by decide`) and declarative (`¬ BorrowChecksSem*`) semantic
        borrow-checker rejection theorems for §6.1.9.

### 6.2 Intentional `panic=unwind` Scope & Modeling Boundaries

1.  **Stage 1b/2b nested mutable borrows inside `catch_unwind`'s return type
    `τ_R` (`PLAN_PANIC_UNWIND.md` §1.2 & §5.3, Open)**:
    -   Regime A (`catchUnwindExtern`) supports arbitrary Stage 1b nested, Stage
        2b region-DAG (`outlives`), and `'static` borrows in the callback
        environment `τ_Env` (`cs2`, `cs3`, `cs5a` static) when
        `!τ_R.hasMutBorrows && !τ_R.containsRegion staticRegion &&
        τ_R.noRefInRef && τ_R.flatMut && τ_R.noRawPtrRegions`, and Regime B
        (`catchUnwindFlatRetExtern`) supports Stage 1a flat mutable-borrow
        returns `Result<τ_R, ()>` (`cs4`, `Result<&'0 mut Int, ()>`).
    -   Returning a Stage 1b/2b *nested* mutable borrow inside `Result<τ_R, ()>`
        (e.g., `τ_R = &'1 mut &'0 mut Int`, where
        `(.sum τ_R .unit).flatMut = false`) or a `'static` borrow inside
        `Result<τ_R, ()>` (forbidden by `Ty.staticShapeOk` in `.sum`, §5.2 #1)
        remains out of scope, gated on the general non-flat `&mut`-in-`.sum`
        boundary (§2.1, §3.2).
2.  **Unit panic payload (`PLAN_PANIC_UNWIND.md` §1.1 & §5.3, By Design)**:
    -   `PL.Iris.Effect.panic` and `ITree.BaseE.unwind` model control-flow stack
        unwinding without a dynamic `Box<dyn Any + Send>` payload value, so
        `catch_unwind` returns `.sum τ_R .unit` (`Result<τ_R, ()>`).
3.  **3-state RAII guards (`MutexGuard`, `RefMut`, unpoisoned) vs. 2-state
    callback combinators (`PLAN_PANIC_UNWIND.md` §1.1 & §5.4, By Design)**:
    -   3-state guard-based `Mutex::lock() -> MutexGuard<'0, T>`
        ([`MutexGuardSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MutexGuardSound.lean))
        and `RefCell::borrow_mut() -> RefMut<'0, T>`
        ([`RefMutSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/RefMutSound.lean))
        support real `guard_drop` / `refcell3DropMut` calls on `onUnwind` edges
        (unlocking the `Mutex` without poisoning — matching `parking_lot::Mutex`
        / non-poisoning lock semantics — and restoring the `RefCell` borrow flag
        `-1 → 0`, `cs5a` & `cs5b(i)`), as well as `ManuallyDrop`-style guard
        leaks (fresh guards leak directly at `.panic` exits via `ToAbs.symB`,
        while guards already borrowed via `refmut_deref_mut` are absorbed via an
        explicit safe `manually_drop_refmut` call using `ToAbs.symB` prior to
        panicking, `cs5b(ii)`) and catchable `RefCell` double-borrow panics
        (`cs5b(ii)`).
    -   By contrast, the 2-state callback combinators `mutexWithLockExtern`
        ([`AtomicMutex.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/AtomicMutex.lean),
        [`MutexScope.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MutexScope.lean))
        and `refcellWithBorrow{,Mut}ExternOf`
        ([`RefCellSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/RefCellSound.lean))
        have no leaked state and execute `onUnwind := .abort` if their callback
        panics.
4.  **Cross-thread child panic & abort propagation (`PLAN_PANIC_UNWIND.md` §1.2
    & §5.4, Deferred)**:
    -   `catch_unwind` catches panics within the current thread. If a child
        thread spawned via `spawn_joinable` or `thread::scope` panics
        (`tag = -1`), `joinExtern` and `scope2Extern`
        ([`SpawnSound.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnSound.lean))
        terminate via `PL.Stmt.abort` / `ITree.abort` rather than catching the
        panic across thread boundaries, while `spawn_detached` absorbs a child's
        own unwinding at the child thread root (`wp_threadRoot_panic`), and
        `spawnDetachedContSpec` / `spawnJoinableContSpec`
        ([`SpawnSpecs.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnSpecs.lean))
        statically forbid child `abort` (`wpWith` with `Φ_abort = False`).
5.  **Generic `&'0 mut T` (`noBorrows = false`) direct forwarding into
    `gCatchUnwindMutSig` (§3.3 #3 `projPartitionOkGen`)**:
    -   As with `gMemSwapSig` (§3.3 #3), forwarding a reborrowed input `.symB`
        under `&'0 mut T` with `noBorrows = false` directly into
        `gCatchUnwindMutSig` (`fn catch_unwind_mut<'0, T, R>(&'0 mut T)`) is
        blocked by `projPartitionOkGen` in `Generic/BorrowCheck.lean`. Open
        type-parameter environments `gCatchUnwindSig` / `gCatchUnwind2Sig` at
        `Env = &'0 mut Int` and `(&'0 mut Int, &'1 mut Int)` (`cs6a`, `cs6b`),
        `gCatchUnwindMutSig` + generic `GStmt.call ... onUnwind` at
        `T: NoBorrows` (`cs6c`), polymorphic callers holding a Stage 1b/2b
        nested `ctx: &'0 mut U` parameter across `gCatchUnwindMutSig(r)`
        (`run_guarded_nested_mut` taking `(r: &'1 mut T, ctx: &'0 mut U)` at
        `T = Int, U = (&'2 mut Int, &'3 mut Int)` via `SubstTopFanoutCall`,
        preserving `ctx` across the call while `r` crosses `catch_unwind_mut`,
        `cs6d`), and direct concrete Stage 1b/2b nested/DAG `catch_unwind`
        environments (`cs2`, `cs3`) all verify end-to-end.
6.  **`PL.Iris` operational-modeling boundaries (`PLAN_PANIC_UNWIND.md`
    §2.2(2)–(3), By Design)**:
    -   *Frame retention on `.eff .panic` / `.eff .abort`*: In
        [`PL/Iris/Semantics.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Iris/Semantics.lean),
        `callWrapPanicS` and `callWrapAbortS` intentionally keep `σ' = σ`
        without calling `popCallFrame` (`deallocBlock`), so borrow-checked safe
        functions that leak stack-backed Iris invariants (`UnsafeCell`,
        `RefCell`, `Mutex`, `ToAbs.symB`) do not falsely fail `deallocBlock`'s
        `allIdle` check upon unwinding. Safe `LLBC` code clears all locals to
        `.bot` via `FinalSym*Panic` and cannot form dangling stack pointers,
        whereas `PL.Iris` does not detect stack-use-after-unwind UB for
        hand-written `unsafe` `PL` externs that escape a raw pointer to their
        own stack frame before panicking.
    -   *Thread-local terminal `.val (.eff .abort)`*: `threadRootAbortS` models
        `.val (.eff .abort)` as an uncatchable thread-local terminal Iris value
        in `iris-lean`'s `ProgramLogic.adequate` (which checks the return
        predicate `φ` on thread `0` and `NotStuck` across the thread pool)
        rather than a machine-wide thread-pool halt flag; at the `LLBC`
        specification layer, `spawnDetachedContSpec` and `spawnJoinableContSpec`
        statically require `Φ_abort = False` on spawned threads.
7.  **Dead `onUnwind` blocks on statically non-unwinding calls
    (`PLAN_PANIC_UNWIND.md` §4.2 & §5.1, By Design)**:
    -   When `calleeMay = false` (a safe callee whose body has no `.panic` exit,
        or an extern declared non-unwinding via `externMayUnwind f = false` /
        `sig.noUnwind = true`), `SymEvalStmtITree` and `evalStmtITree?` take the
        1-branch call rule and do not symbolically evaluate any dead syntactic
        `onUnwind` block attached to that call. This is sound because 1-branch
        `applyCallSymbolicITree` maps an unexpected `.inr _` panic outcome to
        `ITree.ub` (`wpWithFail` obligation `False`), while calls with
        `calleeMay = true` symbolically check both normal and `onUnwind` edges
        (see `badUnwindEdgeUseMovedG_exec_rejects` in
        [`PanicUnwindReject.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/PanicUnwindReject.lean)).
