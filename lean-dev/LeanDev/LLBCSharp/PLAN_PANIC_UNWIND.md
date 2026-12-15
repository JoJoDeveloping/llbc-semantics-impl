# Architectural & Implementation Plan: `panic=unwind`, Call Unwind Edges, Panic-Edge Backward Closures, & `catch_unwind`

> **Status: Design Specification (Pre-Implementation)** — Covers end-to-end
> support for `panic=unwind` across `PL` / `PL.Iris`, `LLBC` / `LLBC#` per-call
> unwind edges (`Stmt.call dest fn args (onUnwind : Stmt := .panic)` +
> `Stmt.abort` matching Rust MIR / Charon `on_unwind` cleanup blocks,
> `UnwindResume`, and `UnwindTerminate`), `ITree` (`UbE`, `AbortE`, `UnwindE`,
> `wpWithAbort`, `ITree.catchUnwind`), `LLBC#` symbolic borrow checking
> (`FinalSym*Panic` and panic-edge backward closures across Stage 1a, Stage 1b,
> Stage 2b DAG, Wave-2 `'static`, and Stage 3/3b/4 generics), `IrisWP`
> soundness, `#compile_llbc_prog`, and higher-order `std::panic::catch_unwind` /
> `std::process::abort` externs.

## 1. Architectural Overview, Core Design Invariants, & Scope Boundary

Under `panic=abort`, every `Stmt.panic` (`LLBC.Stmt.panic` /
`LLBCSharp.Stmt.panic`) was treated as an uncatchable whole-thread termination:
`SymEvalStmtITree.panic`
([SemanticsITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L3532))
discarded its continuation `k` in favor of `fun _ => ITree.panic`,
`SymEvalStmtITree.callSymbolic{,Dag}`
([SemanticsITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L3539-L3582))
emitted only a `.unit` normal-return branch, `BorrowChecksSem{,Nested,Dag}`
([SemanticsITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L3841-L3845))
required zero final-state reorganization on `(.panic, Ω')` branches, and
`funSpecPostNested`
([StmtSoundNested.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNested.lean#L588))
returned bare `|={E}=> i.Φ_panic` without returning any region-abstraction
ownership `ConcreteAbsInterp*` to callers.

Supporting **`panic=unwind`** fundamentally changes the semantic contract across
both imperative `PL` and functional `ITree` translation:

-   **In imperative `PL.Iris`**, stack and heap mutations happen in place on
    `RtState.heap`. When a callee mutates `*x = 42` through `x: &'0 mut Int` and
    panics, and an ancestor frame catches that panic via `catch_unwind`, `*x` in
    `RtState.heap` holds `42` after `catch_unwind` returns `Err(())`.
-   **In functional `ITree` translation**, mutable-borrow updates are propagated
    **exclusively** by running region backward closures (`BackClosure E`) when
    borrowed lifetimes end. If a panicking callee discarded its backward
    closures, any caller catching the panic via `catch_unwind` and subsequently
    reading `x` after `'0` ends would observe the stale pre-call value of `x` in
    `ITree` while observing `42` in `PL.Iris` — breaking Iris soundness!

Therefore, every borrow-bearing function that unwinds must reorganize its final
symbolic state on `.panic` edges (`FinalSym*Panic`) and emit **panic-edge
backward closures** restoring all borrowed caller inputs (`&'a T`, `&'a mut T`,
open ADTs, nested `&'b mut &'a mut T`, general `outlives` region-DAG borrows,
`'static` borrows, and generic `T`) across arbitrarily many unwinding call
frames up to `catch_unwind`.

### 1.1 Four User-Confirmed Design Pillars

1.  **Rust/Charon Per-Call Unwind Edges (`Stmt.call ... onUnwind`) & `abort`
    (`UnwindTerminate`) (`A1`)**:
    -   Directly mirroring Rust MIR (`TerminatorKind::Call { ..., unwind }`,
        `ResumeUnwind`, `Abort` in
        [minirust.rs](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/charon/charon/src/minirust.rs#L504-L574))
        and Charon's structured LLBC
        (`StatementKind::Call { call, dest, on_unwind }`, `UnwindResume`,
        `UnwindTerminate` in
        [structured.rs](file:///usr/local/google/home/jhostert/internship/aeneas/aeneas/src/charon/charon/src/ast/bodies/structured.rs#L108-L142)),
        **every function call** in `PL.Stmt`, `LLBC.Stmt`, `LLBCSharp.Stmt`, and
        `Generic.GStmt` carries an explicit unwind-edge statement
        `(onUnwind : Stmt := .panic)` alongside `| abort` (`UnwindTerminate`)
        and existing `| panic` (`UnwindResume` / `unwind_continue`).
    -   `PL.Compilation.compileStmt` lowers `.call` and `.abort` **1-to-1
        structurally** with zero compiler desugaring tricks, and defaulting
        `onUnwind : Stmt := .panic` keeps all `147` existing 3-argument
        `.call dest fn args` examples 100% syntax-compatible.
    -   `std::panic::catch_unwind` and `std::process::abort` are exposed in
        `LLBC` via external functions (`ExternFun`, `ExternFunNested`, and
        `GFunSig`, whose `PL.FunDecl` body uses `PL.Stmt.call`'s `onUnwind` edge
        directly).
2.  **Unrestricted Reference Crossing Across `catch_unwind` & Panic Edges
    (`A2`)**:
    -   Matching Rust's core borrow checker (`AssertUnwindSafe` is purely a
        library lint and does not restrict soundness/lifetimes), **all** borrow
        layers in `LLBC#` — Stage 1a flat (`&'a T`, `&'a mut T`, open ADTs
        `MutexGuard`, `RefMut`, `VecMutRef`), Stage 1b 2-level nested
        (`&'b mut &'a mut T`), Stage 2b general region-DAG (`outlives`,
        multi-outer, multi-inner, depth-3), Wave-2 first-class `'static`
        (`&'static T`, `&'static mut T`), and Stage 3/3b/4 generics
        (`BorrowChecksGen`) — run backward functions on panic edges and may
        cross `catch_unwind` unrestrictedly.
3.  **Three-Way `ITree` Failure Model (`UbE`, `AbortE`, `UnwindE`) (`A3`)**:
    -   `LeanDev/ITree/Effect.lean` defines atomic `UbE`, `AbortE`, and
        `UnwindE` and embeds them into flat 3-tag
        `BaseE.I = | unwind | abort | ub` (`BaseE.O _ = PEmpty`), preserving
        `ITree (BaseE ⊕ₑ E) R` depth-1 sum unification across the entire
        repository.
    -   `ITree.Iris.wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ` maps
        `.ub ↦ False`, `.abort ↦ Φ_abort`, and `.unwind ↦ Φ_unwind`, while
        coinductive `ITree.catchUnwind` intercepts `.unwind` into
        `.ret (.inr ())` and passes `.abort` and `.ub` through untouched.
4.  **Explicit Drop / Cleanup Code on Call Unwind Edges & Intra-Thread
    `catch_unwind` (`A4`)**:
    -   Just like rustc MIR and Charon LLBC (`desugar_drops` + `Call.on_unwind`
        cleanup blocks), `LLBC` places **real drop and cleanup statements**
        (`MutexGuard::drop`, `RefMut::drop`, `Vec::free`, or arbitrary user
        `Drop::drop(&mut self)` code with loops, branches, and `&'a mut`
        mutations) directly on a function call's `onUnwind` edge:
        -   For example, calling `work(&mut x)` while local
            `g: MutexGuard<'0, T>` is live has `onUnwind := .seq (.call u
            "guard_drop" [g.moved] (onUnwind := .abort)) .panic` (and on a local
            `if bad` panic path, `guard_drop(g)` runs sequentially right before
            `.panic`).
        -   When `work` unwinds, `dest` is untouched, `ReorgITree` ends active
            borrows from `work` (running `work`'s panic-edge backward closures
            to restore borrowed locals/guards), `guard_drop(g)` executes as real
            `LLBC` code, and trailing `.panic` (`UnwindResume`) continues
            unwinding out of the current function frame!
        -   Notice why double-panic during unwinding aborts with **zero**
            special runtime flags: just as in Rust MIR / Charon, every drop call
            inside an `onUnwind` cleanup block sets its own `onUnwind := .abort`
            (`UnwindTerminate(InCleanup)`), so a second panic inside `Drop`
            immediately follows that call's `onUnwind` edge to `.abort`!
        -   Any local *without* unwind drop glue (e.g., `ManuallyDrop<T>` or
            `std::mem::forget`) still leaks soundly at function exit via
            existing `StateRel.moveValue` + `ToAbs.symB` (`adtForgetBackVal` on
            `MutexGuardSound.lean`, `RefMutSound.lean`, `VecMutRef.lean`).
    -   Cross-thread panic catching in `JoinHandle::join` and `scope2`
        ([SpawnSound.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnSound.lean))
        remains out of scope for now: child panics continue to be caught at
        `threadRoot`, `threadRootAbortS` is added to `HeadStep` so child `abort`
        is never stuck/UB, and `joinExtern` / `scope2Extern` switch their
        panicked-child (`tag = -1`) handling to `PL.Stmt.abort` / `ITree.abort`
        (§5.4).

### 1.2 Scope Boundary & Explicit Non-Goals

-   **In scope**:
    -   Full `PL` / `PL.Iris` / `LLBC.Iris` operational semantics and adequacy
        for per-call unwind edges (`Stmt.call ... onUnwind`), `unwind` (`.panic`
        / `UnwindResume`), non-unwinding `.abort` (`UnwindTerminate`), and `.ub`
        (stuckness).
    -   Panic-edge symbolic finalization (`FinalSym*Panic`), backward-closure
        propagation across arbitrarily deep call chains, call `onUnwind` cleanup
        blocks (including LIFO multi-guard drops, loops/mutations inside drops,
        and `onUnwind := .abort` double-panic termination), and loops, plus
        `#compile_llbc_prog` extraction (with zero churn on non-panicking
        functions) and generic `BorrowChecksGen` lowering.
    -   Higher-order `catchUnwindExtern` (`ExternFunNested.WellFormedDag`)
        supporting arbitrary flat, nested, general DAG, `'static`, and generic
        borrows in the closure environment `τ_Env` (for any
        `!τ_R.hasMutBorrows`, plus Stage-1a flat mutable-borrow-bearing `τ_R`
        such as `Result<&'a mut U, ()>`), as well as `abortExtern` and
        polymorphic `gCatchUnwind*` signatures.
-   **Out of scope (explicit non-goals)**:
    -   Implicit type-directed `Drop` trait synthesis inside `LLBC` semantics
        (following Charon's `desugar_drops`, drop calls are placed explicitly on
        `Stmt.call`'s `onUnwind` edge; locals without unwind drop glue leak
        soundly like `ManuallyDrop` / `mem::forget`).
    -   Catching panics across thread boundaries in `JoinHandle::join`
        (deferred).
    -   Returning **non-flat nested** mutable borrows (`&'b mut &'a mut U`)
        *inside* the `Ok(τ_R)` sum payload of `Result<τ_R, ()>` from
        `catch_unwind` (governed by the existing global `!τ.flatMut` sum
        boundary in
        [LIMITATIONS.md](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/LIMITATIONS.md)
        §2.1; passing `&'b mut &'a mut U` in `τ_Env` *into* `catch_unwind` and
        mutating or reborrowing it before panicking is **fully supported**).

--------------------------------------------------------------------------------

## 2. Semantic Foundations Part A — `PL`, `PL.Iris`, & `LLBC.Iris`

### 2.1 `PL`, `LLBC`, & `PL.Iris` Syntax Extensions

1.  **Per-call `onUnwind` edges & `abort` across `PL`, `LLBC`, `LLBCSharp`, and
    `Generic`**
    ([PL/Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Syntax.lean#L66-L85),
    [LLBC/Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBC/Syntax.lean#L1313-L1326),
    [Basic/Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Syntax.lean#L705-L748),
    [Generic/Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/Syntax.lean#L1071-L1084)):

    -   Keep `| panic` as unwinding panic (`UnwindResume` / `unwind_continue`,
        with `@[match_pattern] abbrev Stmt.unwind := Stmt.panic`), add `| abort`
        (`UnwindTerminate`, plus `| abort` in `PL.Outcome`), and extend `call`
        with an explicit unwind-edge statement defaulting to `.panic`:

        ```lean
        | abort
        | call (dest : Place) (fnName : FunName) (args : List Operand) (onUnwind : Stmt := .panic)
        ```
    -   **[PL/Compilation.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Compilation.lean#L65-L79)**
        (and `toSymbolicStmt` / `ofSymbolicStmt` in
        [Translation/Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/Syntax.lean#L310-L343),
        `substGStmt` in `Generic/Syntax.lean`, and `Stmt.callsFun?` /
        `Stmt.calledFuns` in
        [Basic/CongrFnEnv.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/CongrFnEnv.lean#L14-L24))
        lowers `abort` and `call` **1-to-1 structurally**:

        ```lean
        | .abort => .abort
        | .call dest fnName args onUnwind =>
            .call (compilePlace dest) fnName (args.map compileOperand) (compileStmt onUnwind)
        ```

        Existing 3-argument `call` sites (`Examples/Utils/Ergonomics.lean:108`)
        keep `onUnwind := .panic` unchanged, while a 4-argument helper
        `callUnwind dest fn args onUnwind` constructs calls with cleanup edges!

2.  **[PL/Iris/Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Iris/Syntax.lean#L114-L260)**
    (`Effect`, `RtVal`, `Expr`, `EctxItem`, `toRuntimeStmt`):

    -   Extend `Effect`:

        ```lean
        inductive Effect where
          | panic   -- unwinding panic (intercepted by `Expr.onUnwind` and `threadRoot`)
          | abort   -- non-unwinding process/thread abort (never caught)
          | ret
          | brk (i : Nat)
          | cont (i : Nat)
          deriving DecidableEq, Repr, Inhabited
        ```

        with `@[match_pattern] abbrev Effect.unwind : Effect := .panic`,
        `@[match_pattern] abbrev RtVal.unwind : RtVal := .eff .panic`, and
        `@[match_pattern] abbrev RtVal.abort : RtVal := .eff .abort`.
    -   Because `Expr.toVal (.val (.eff eff)) = some (.eff eff)`
        ([PL/Iris/Language.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Iris/Language.lean#L16-L24)),
        both `.val (.eff .panic)` and `.val (.eff .abort)` are thread-local Iris
        language values at the top of a thread (terminating the executing thread
        cleanly without halting sibling threads): an uncaught top-level unwind
        or explicit `abort` is a clean effectful termination, **never**
        misclassified as stuckness/UB by `Iris.ProgramLogic.adequate .NotStuck`,
        whereas actual UB (dangling/racing memory access, invalid `free`,
        unbound variable `.stuck`, leaked `.brk`/`.cont` trapped under
        `callWrap`) has `toVal e = none ∧ Irreducible e σ`.
    -   Extend `Expr` and `EctxItem` with the runtime call-unwind handler
        `onUnwind`:

        ```lean
        -- In `Expr`:
        | onUnwind (e_call e_unwind : Expr)

        -- In `EctxItem`:
        | onUnwind (e_unwind : Expr)
        ```

        with `EctxItem.fillItem (.onUnwind e_unwind) e := .onUnwind e e_unwind`,
        updated `EctxItemLanguage` lemmas (`fillItem_inj`, `fillItem_val`,
        `fillItem_no_val_inj`, `fillItem_no_val_ne_fillItem_eff`,
        `HeadStep.val_stuck`, `HeadStep.base_ctx_step_val`) in
        [PL/Iris/Language.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Iris/Language.lean#L215-L260),
        and `PL.Iris.toRuntimeStmt`
        ([PL/Iris/Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Iris/Syntax.lean#L439-L471),
        plus `@[simp]` lemmas in
        [LLBC/Iris/Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBC/Iris/Syntax.lean#L97-L130))
        mapping:

        ```lean
        | .abort => .val (.eff .abort)
        | .call dest fnName args onUnwind =>
            let e_call := .store (toRuntimePlace env dest)
              (.call fnName (args.map (toRuntimeOperand env)))
            match onUnwind with
            | .panic => e_call
            | _      => .onUnwind e_call (toRuntimeStmt env onUnwind)
        ```

        Notice two key properties: (i) when `onUnwind = .panic` (all existing
        3-argument calls!), `toRuntimeStmt` reduces **definitionally (`rfl`)**
        to `e_call` with zero extra `HeadStep`; and (ii) because
        `toRuntimePlace` and `toRuntimeOperand` contain no `.call` or
        `.val (.eff _)`, `.eff .panic` inside `e_call` can arise **only** from
        `.call fnName ...` (`callWrapPanicS`), which `EctxItem.storeR` bubbles
        (without evaluating or writing `dest`) straight into `.onUnwind`!

### 2.2 Small-Step `HeadStep` Rules & Two Critical Operational Invariants

In
[PL/Iris/Semantics.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Iris/Semantics.lean#L31-L34),
update `EctxItem.isBubbleCtx` to exclude `.onUnwind _`:

```lean
def isBubbleCtx : EctxItem → Bool
  | .loop _ | .callWrap _ _ _ | .threadRootCtx _ | .onUnwind _ => false
  | _ => true
```

Add the following `HeadStep` constructors:

1.  **`onUnwind` call-edge dispatch**:

    ```lean
    | onUnwindValS {v : PLVal} {e_unwind : Expr} {σ : RtState} :
        HeadStep (.onUnwind (.val (.val v)) e_unwind) σ []
                 (.val (.val v)) σ []

    | onUnwindPanicS {e_unwind : Expr} {σ : RtState} :
        HeadStep (.onUnwind (.val (.eff .panic)) e_unwind) σ []
                 e_unwind σ []

    | onUnwindBubbleS {eff : Effect} {e_unwind : Expr} {σ : RtState}
        (hne : eff ≠ .panic) :
        HeadStep (.onUnwind (.val (.eff eff)) e_unwind) σ []
                 (.val (.eff eff)) σ []
    ```

    When `e_call` finishes storing into `dest` (`.val .unit`), `onUnwind`
    discards `e_unwind` and falls through; when the callee unwinds
    (`.val (.eff .panic)`), `EctxItem.storeR` skips `dest` and `onUnwindPanicS`
    steps in 1 pure step to the call's unwind block `e_unwind`; when the callee
    aborts (`.val (.eff .abort)`), `onUnwindBubbleS` bubbles
    `.val (.eff .abort)` untouched!

2.  **Non-bubbling `.abort` propagation across ALL 4 non-bubbling contexts**:

    > [!IMPORTANT] For every `Ki` with `Ki.isBubbleCtx = false`,
    > `Expr.toVal (Ki.fillItem (.val (.eff .abort))) = none`. If any of the four
    > non-bubbling contexts lacked a `HeadStep` rule for `.eff .abort`, an
    > `abort()` inside a loop, function call, `onUnwind` edge, or spawned
    > joinable child thread would become **irreducible with `toVal = none`
    > (stuck/UB!)**, falsifying abort-tolerant UB-freedom (`Φ_abort = True`).

    Therefore **all four** non-bubbling contexts bubble `.eff .abort`:

    -   `onUnwindBubbleS` (covers `eff = .abort` via `hne : .abort ≠ .panic`),
    -   `loopAbortS : HeadStep (.loop (.val (.eff .abort)) body) σ [] (.val
        (.eff .abort)) σ []`,
    -   `callWrapAbortS : HeadStep (.callWrap localBlocks retBlock retSz (.val
        (.eff .abort))) σ [] (.val (.eff .abort)) σ []`,
    -   `threadRootAbortS : HeadStep (.threadRoot a_chan (.val (.eff .abort))) σ
        [] (.val (.eff .abort)) σ []`.

    Notice `threadRootAbortS` intentionally does **not** store `-1` into
    `a_chan`: the child thread terminates immediately at the Iris value
    `.val (.eff .abort)` (not stuck!), and any parent spinning on `a_chan`
    simply diverges rather than falsely catching a process abort as a thread
    panic.

3.  **Why `callWrapPanicS` and `callWrapAbortS` MUST keep `σ' = σ` (no
    `popCallFrame`)**:

    > [!WARNING] `callWrapPanicS`
    > ([PL/Iris/Semantics.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Iris/Semantics.lean#L243-L245))
    > leaves `localBlocks` and `retBlock` allocated in `σ.heap` (`σ' = σ`)
    > rather than calling `popCallFrame`, and **must remain so** under
    > `panic=unwind`:
    >
    > -   `RtMem.deallocBlock` requires `allIdle blk = true` (requiring full
    >     `.own 1` `ownBlocks` in Iris). If an unwinding frame placed a stack
    >     cell under a shared invariant (`UnsafeCell`, `Mutex`, `RefCell`) or a
    >     scoped reader was mid-2-step `beginLoadS`, `popCallFrame` would return
    >     `none` and make `callWrap` **get stuck (UB)**!
    > -   `LLBCThread γt`
    >     ([LLBC/Iris/GhostState.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBC/Iris/GhostState.lean))
    >     indexes memory by globally fresh `RtLoc.block bi` (`RtMem.freshBlock`
    >     strictly exceeds `listMaxBlock σ.heap`) and enforces only
    >     `∀ loc v, Ω loc = some v → v.isLLBC = true`. Leaving unwound frame
    >     blocks allocated in `σ.heap` keeps `LLBCThread γt` 100% valid — even
    >     when the unwound frame created an un-ended local borrow of its own
    >     stack local (`let py = &mut y; panic!()`) — with zero `BlockId`
    >     collisions on subsequent calls after `catch_unwind`!

### 2.3 `PL.Iris` & `LLBC.Iris` Weakest-Precondition Rules

In
[PL/Iris/SemanticFacts.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Iris/SemanticFacts.lean),
[PL/Iris/WeakestPre.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Iris/WeakestPre.lean),
and
[LLBC/Iris/WeakestPre.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBC/Iris/WeakestPre.lean):

-   Prove `PureExec` / `WP` / `LWP` / `LTWP` rules for `Expr.onUnwind`:

    -   `lwp_onUnwind_bind`:

    ```lean
    LWP γt e_call st E (fun w =>
      match w with
      | .val v      => ▷ Φ (.val v)
      | .eff .panic => ▷ LWP γt e_unwind st E Φ
      | .eff eff    => ▷ Φ (.eff eff))
    ⊢ LWP γt (.onUnwind e_call e_unwind) st E Φ
    ```

    -   `wp_loop_abort`, `wp_callWrap_abort`, `wp_threadRoot_abort` (`1`-step
        pure reductions mirroring `wp_loop_panic` and `wp_callWrap_panic`).
    -   Update `lwp_call_invoke` in
        [LLBC/Iris/WeakestPre.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBC/Iris/WeakestPre.lean)
        so the post-body `callWrap` step handles `.eff .abort` identically to
        `.eff .panic` (1 pure `callWrapAbortS` step without deallocating frame
        blocks).

--------------------------------------------------------------------------------

## 3. Semantic Foundations Part B — `ITree` (`UbE`, `AbortE`, `UnwindE`), `wpWithAbort`, `ITree.catchUnwind`, & `FnOutcome`

### 3.1 Atomic Failure Effects & Flat 3-Tag `BaseE`

To satisfy `A3` cleanly without breaking `SumE.O` depth-1 unification across 90+
files of `ITree (BaseE ⊕ₑ E) R` goals, define the three atomic failure effects
and embed them into flat 3-tag `BaseE` in
[ITree/Effect.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/ITree/Effect.lean#L74-L91)
and
[ITree/ITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/ITree/ITree.lean):

```lean
/-- Atomic undefined-behavior effect (`O _ = PEmpty`). -/
def UbE : Effect.{u} where
  I := PUnit.{u + 1}
  O _ := PEmpty.{u + 1}

/-- Atomic non-unwinding abort effect (`O _ = PEmpty`). -/
def AbortE : Effect.{u} where
  I := PUnit.{u + 1}
  O _ := PEmpty.{u + 1}

/-- Atomic unwinding panic effect (`O _ = PEmpty`). -/
def UnwindE : Effect.{u} where
  I := PUnit.{u + 1}
  O _ := PEmpty.{u + 1}

/-- Flat 3-tag base failure coproduct (`UbE + AbortE + UnwindE`). -/
inductive BaseE.I : Type u where
  | unwind
  | abort
  | ub
  deriving DecidableEq, Repr

@[match_pattern] abbrev BaseE.I.panic : BaseE.I.{u} := .unwind

def BaseE : Effect.{u} where
  I := BaseE.I.{u}
  O _ := PEmpty.{u + 1}

instance : UbE.{u} -< BaseE.{u} where
  map _ := ⟨.ub, PEmpty.elim⟩

instance : AbortE.{u} -< BaseE.{u} where
  map _ := ⟨.abort, PEmpty.elim⟩

instance : UnwindE.{u} -< BaseE.{u} where
  map _ := ⟨.unwind, PEmpty.elim⟩
```

In
[ITree/ITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/ITree/ITree.lean),
provide triggers:

-   `ITree.unwind {E R} [BaseE -< E] : ITree E R` (for user-level `Stmt.panic` /
    unwinding externs),
-   `ITree.abort {E R} [BaseE -< E] : ITree E R`,
-   `ITree.ub {E R} [BaseE -< E] : ITree E R`, plus `[simp]` laws `bind_unwind`,
    `bind_abort`, `bind_ub`, `mrec_unwind`, `mrec_abort`, `mrec_ub`.
-   **Repository-wide internal malformed-state fallback sweep (`ITree.panic` →
    `ITree.ub`)**: Temporarily omit `abbrev ITree.panic := @ITree.unwind` during
    Wave W2 so Lean's typechecker **mechanically flags every `ITree.panic` call
    site across the repository**, migrating all internal decode, lookup, and
    invariant fallbacks across **all** line ranges of
    [Basic/RefinementITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/RefinementITree.lean)
    (`reconstructBorrowedValITree`, `extractBorrowsMutITree` inside
    `BackClosure E`, `ToAbsITree`, `MergeAbsITree`, `StateRelITree.toAbs`),
    [Basic/SemanticsITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean)
    (`wrapFnToSem*` argument decoding, `HoleOrValITree`, `EvalOperandITree`,
    `ReorgITree`, `buildLoopITree`, `applyCallSymbolic*ITree`,
    `finalCont*ITree`),
    [Generic/SubstStatic.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstStatic.lean#L234-L288),
    [Elab/CompileLLBC.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/CompileLLBC.lean#L25)
    (lines 25 and 4312), and `vecMutRefPushCore`'s backward closure
    ([VecMutRef.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/VecMutRef.lean#L695))
    to **`ITree.ub`**, while migrating user-level `Stmt.panic` / panicking
    externs explicitly to **`ITree.unwind`** (so unreachable internal branches
    always reduce to `|={M}=> False`, never catchable `.unwind`).

### 3.2 `wpWithAbort`, `FailPost`, & Backwards-Compatible `wpWith` / `wp`

In
[ITree/Iris/WeakestPre.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/ITree/Iris/WeakestPre.lean#L242-L350),
parameterize `wpPre` and the greatest fixpoint over **both** `Φ_unwind` and
`Φ_abort`, and bundle them into a 2-field `FailPost GF` structure so polymorphic
backward-closure wands in `IrisWP` preserve **1-to-1 binder arity**:

```lean
/-- Bundled failure postconditions for `BaseE` (`unwind` and `abort`; `ub` is always `False`). -/
structure FailPost (GF : BundledGFunctors) where
  onUnwind : IProp GF
  onAbort  : IProp GF

def FailPost.none {GF : BundledGFunctors} : FailPost GF :=
  ⟨iprop(False), iprop(False)⟩

def FailPost.unwindOnly {GF : BundledGFunctors} (Φ_unwind : IProp GF) : FailPost GF :=
  ⟨Φ_unwind, iprop(False)⟩

def wpPre {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_unwind Φ_abort : IProp GF) (Φ : R → IProp GF)
    (X : ITree (BaseE ⊕ₑ E) R → IProp GF) (t : ITree (BaseE ⊕ₑ E) R) : IProp GF :=
  match t.unfold with
  | .ret r => iprop(|={M}=> Φ r)
  | .later t' => iprop(|={M}=> ▷ X t')
  | .vis i k =>
    match i, k with
    | .inl .unwind, _ => iprop(|={M}=> Φ_unwind)
    | .inl .abort, _  => iprop(|={M}=> Φ_abort)
    | .inl .ub, _     => iprop(|={M}=> False)
    | .inr e, k       => iprop(|={M}=> MSpecs.run e M (fun o => X (k o)))

def wpWithAbort {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset)
    (Φ_unwind Φ_abort : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  bi_greatest_fixpoint (wpPre MSpecs M Φ_unwind Φ_abort Φ) t

abbrev wpWithFail {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_fail : FailPost GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWithAbort MSpecs M Φ_fail.onUnwind Φ_fail.onAbort t Φ

abbrev wpMWithFail {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} [HasMagicSpecs GF E] {R : Type}
    (M : CoPset) (Φ_fail : FailPost GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWithFail HasMagicSpecs.mspecs M Φ_fail t Φ

/-- Backwards-compatible alias disallowing non-unwinding abort (`Φ_abort := False`). -/
abbrev wpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset) (Φ_unwind : IProp GF)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWithAbort MSpecs M Φ_unwind iprop(False) t Φ

/-- Strict functional-correctness WP disallowing unwind, abort, and UB. -/
abbrev wp {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {E : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF E) (M : CoPset)
    (t : ITree (BaseE ⊕ₑ E) R) (Φ : R → IProp GF) : IProp GF :=
  wpWithAbort MSpecs M iprop(False) iprop(False) t Φ
```

> [!IMPORTANT] Mapping `.inl .abort` to `|={M}=> Φ_abort` (rather than
> unconditionally `True`) is essential for soundness: under `wp`
> (`Φ_unwind = False, Φ_abort = False`), `pl_adequate_lit_of_itree_wp`
> guarantees that `main` actually returns literal `l` (neither unwinding nor
> aborting). Conversely, instantiating `Φ_unwind := True` and/or
> `Φ_abort := True` yields unwind/abort-tolerant `.NotStuck` UB-freedom theorems
> (`pl_safe_allow_unwind_abort` for programs whose spawned child threads do not
> call `abort`, since `SpawnSpecs` child specs keep `wpWith` with
> `Φ_abort := False`).

All structural laws (`wpWithAbort_bind_eq`, `wpWithAbort_wand`,
`wpWithAbort_loop_invariant` via `iloeb`) extend from `wpWith` by adding a
1-line `.inl .abort` arm.

### 3.3 Coinductive `ITree.catchUnwind` Event Handler

In
[ITree/ITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/ITree/ITree.lean#L329-L390)
(using pure coiteration `CoInd.cofix` from
[ITree/CoInd.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/ITree/CoInd.lean#L219),
matching `ITree.translate` and `ITree.loopAux`), define the coinductive
`UnwindE` handler:

```lean
def ITree.catchUnwindStep {E : Effect.{u}} {R : Type u}
    (t : ITree (BaseE.{u} ⊕ₑ E) R) :
    ITreeF (BaseE.{u} ⊕ₑ E) (R ⊕ PUnit.{u + 1}) (ITree (BaseE.{u} ⊕ₑ E) R) :=
  match t.unfold with
  | .ret r => .ret (.inl r)
  | .later t' => .later t'
  | .vis (.inl .unwind) _ => .ret (.inr PUnit.unit)
  | .vis (.inl .abort) _ => .vis (.inl .abort) PEmpty.elim
  | .vis (.inl .ub) _ => .vis (.inl .ub) PEmpty.elim
  | .vis (.inr e) k => .vis (.inr e) k

def ITree.catchUnwind {E : Effect.{u}} {R : Type u} :
    ITree (BaseE.{u} ⊕ₑ E) R → ITree (BaseE.{u} ⊕ₑ E) (R ⊕ PUnit.{u + 1}) :=
  CoInd.cofix (ITreeF (BaseE.{u} ⊕ₑ E) (R ⊕ PUnit.{u + 1})) ITree.catchUnwindStep
```

Key equational and `WP` laws:

-   `catchUnwind_ret : (ITree.ret r).catchUnwind = .ret (.inl r)`
-   `catchUnwind_unwind : (ITree.unwind : ITree (BaseE ⊕ₑ E) R).catchUnwind =
    .ret (.inr ⟨⟩)`
-   `catchUnwind_abort : (ITree.abort : ITree (BaseE ⊕ₑ E) R).catchUnwind =
    ITree.abort`
-   `catchUnwind_ub : (ITree.ub : ITree (BaseE ⊕ₑ E) R).catchUnwind = ITree.ub`
-   `catchUnwind_later : (ITree.later t).catchUnwind = .later t.catchUnwind`
-   **Exact WP characterization** (at `Effect.{0}`, where `PUnit.{1} = Unit`,
    proved by symmetric `iloeb` / `wpWithAbort_coind` in
    [ITree/Iris/WeakestPre.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/ITree/Iris/WeakestPre.lean)):

    ```lean
    theorem wpWithAbort_catchUnwind_eq
        (t : ITree (BaseE ⊕ₑ E) R) (Φ : R ⊕ Unit → IProp GF) :
        wpWithAbort MSpecs M Φ_u_outer Φ_abort t.catchUnwind Φ =
          wpWithAbort MSpecs M (Φ (.inr ())) Φ_abort t (fun r => Φ (.inl r))
    ```

### 3.4 `FnOutcome E` in `FnSem E` & the Zero-Churn 3-Tier `FnLean` Bridge

Why cannot `FnSem E` rely on bare `ITree.unwind` (`BaseE.O .unwind = PEmpty`)
for mutable-borrow functions?

1.  **Payload requirement**: A panicking mutable-borrow callee
    `fn g<'a>(x: &'a mut Int) { *x = 42; panic!() }` must deliver its `'a`
    panic-edge `BackClosure E` (returning `42`) to its caller, whereas
    `BaseE.I.unwind` carries zero `DataVal` / `BackClosure E` payload (and
    putting `BackClosure E` inside `BaseE` would create a negative/cyclic type
    since `BackClosure E` runs in `ITree (BaseE ⊕ₑ E)`).
2.  **`ITree.mrec` compatibility**: Single-function self-recursion in
    `#compile_llbc_prog`
    ([CompileLLBC.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/CompileLLBC.lean#L106-L128),
    `CallE Unit`, while semantic `BorrowChecksSem*` supports arbitrary mutual
    recursion via `fnEnv`) interprets recursive calls via `CallE F Args Ret` and
    `ITree.mrec D`. Because `ITree.catchUnwind` cannot commute inside an
    uninterpreted `ITree.call fn x` node *before* `ITree.mrec D` unfolds it, any
    recursive function propagating panic-edge backward closures — or executing a
    non-trivial `onUnwind` continuation (`≠ ITree.unwind`, e.g., RAII drop
    cleanup or `.abort`) on a recursive call — must carry its unwind outcome in
    `Ret fn`.

We solve both cleanly while keeping `BackClosure E` non-cyclic and preserving
**zero proof churn** on existing functions:

1.  **Internal `FnSem E` (`Basic/SemanticsITree.lean`)**:

    -   `BackClosure E := List DataVal → ITree (BaseE ⊕ₑ E) (List DataVal)`
        stays **100% unchanged** (backward closures themselves are pure region
        projections/updates and never unwind).
    -   Define:

        ```lean
        abbrev FnRetData (E : Effect) := DataVal × List (BackClosure E)
        abbrev FnPanicData (E : Effect) := List (BackClosure E)
        abbrev FnOutcome (E : Effect) := FnRetData E ⊕ FnPanicData E
        abbrev FnSem (E : Effect) := List DataVal → ITree (BaseE ⊕ₑ E) (FnOutcome E)
        ```

        -   Normal return: `.ret (.inl (dv_ret, okBacks))`.
        -   Unwinding panic: `.ret (.inr panicBacks)` (`panicBacks = []` when
            `!fd.hasNonStaticMutSignature`).
        -   Non-unwinding abort: `ITree.abort` (short-circuits `ITree.bind`
            immediately without running caller continuations or backward
            closures).
        -   Undefined behavior: `ITree.ub` (`wpWithAbort` maps to `False`).

2.  **Ergonomic 3-Tier User-Facing `FnLean` (`#compile_llbc_prog`)**: Define a
    monotone syntactic conservative check `Prog.mayUnwind (prog : Prog)
    (externMayUnwind : FunName → Bool) (fn : FunName) : Bool` (least fixpoint
    over `Stmt.panic` and `Stmt.call _ fnName _ onUnwind` where `stmtMayUnwind
    fnMay (.call _ fnName _ onUnwind) = fnMay fnName && stmtMayUnwind fnMay
    onUnwind` and `stmtMayUnwind _ .abort = false`; note `catch_unwind` has
    `externMayUnwind = false`, and any call with `onUnwind := .abort` also has
    `stmtMayUnwind = false`!):

    -   **Tier 1 — Zero-backward functions (`!fd.hasNonStaticMutSignature`)**:
        Covers `main`, pure value functions, shared-borrow `&'a T` functions,
        and `'static`-only functions (`&'static T`, `&'static mut T`).

        -   User-facing `FnLean E fd` keeps its **exact current type**:
            `EraseTuple paramTys → ITree (BaseE ⊕ₑ E) (eraseTy fd.retTy)`!
        -   On panic, the generated Lean `ITree` emits `ITree.unwind` (across
            self-recursive `mrec` functions as well; if a Tier-1 self-recursive
            call has a non-trivial `onUnwind` continuation `≠ ITree.unwind`,
            `emitRecLLBC` uses `Ret = eraseTy fd.retTy ⊕ Unit` internally inside
            `ITree.mrec` and unwraps `.inr () ↦ ITree.unwind` at the exported
            Tier-1 boundary).
        -   `wrapFnToSem` applies `ITree.catchUnwind` *after* `ITree.mrec`
            closes `CallE`:

        ```lean
        ITree.bind (f_lean args).catchUnwind fun
          | .inl r  => .ret (.inl (toDataVal fd.retTy r, []))
          | .inr () => .ret (.inr [])
        ```

        And `wpWithAbort_catchUnwind_eq` bridges `wpWithAbort` on `wrapFnToSem`
        directly back to `wpWithAbort` on `f_lean args`! Updating the `hsem` /
        `hsem_eq` premise in
        [IrisWP/FnSound.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/FnSound.lean#L340-L429),
        [IrisWP/FnSoundStatic.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/FnSoundStatic.lean),
        [Adequacy.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Adequacy.lean#L92-L122),
        [AdequacyNested.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/AdequacyNested.lean#L149),
        [LinkedProgNestedAdequacy.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LinkedProgNestedAdequacy.lean#L139-L237),
        and
        [UnsafeAutomation.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/UnsafeAutomation.lean#L6250-L6462)
        to equate `f_sem []` against this exact `.catchUnwind` RHS (discharging
        `.catchUnwind` internally via `wpWithAbort_catchUnwind_eq`) preserves
        definitional `⟨_, prog_fnEnv_main, rfl⟩` witnesses across all `147`
        existing example adequacy theorems!
    -   **Tier 2 — Non-unwinding mutable-borrow functions
        (`fd.hasNonStaticMutSignature && !prog.mayUnwind ... fd.name`)**: Covers
        every non-unwinding existing mutable-borrow function (`choose`, `swap`,
        `reborrow`, loops, `Mutex`, `RefCell`, `Vec::push`/`pop`/`free`, etc.).

        -   User-facing `FnLean{,Nested,Dag} E fd` keeps its **exact current
            type**:
            `EraseTuple paramTys → ITree (BaseE ⊕ₑ E) (EraseReturn* E fd)`!
        -   `wrapFnToSem*` maps `r ↦ .ret (.inl (wrapReturn* r))`, so existing
            non-panicking WP proofs incur **zero** churn! (Only safe
            mutable-borrow callers of unwinding indexers — specifically
            `bump_at` calling `vec_index_mut` / `list_index_mut` in
            [UnsafeExternIntVec.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeExternIntVec.lean#L28)
            and
            [UnsafeExternIntList.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeExternIntList.lean#L1830-L1860),
            plus safe callers of `vec_mut_ref_get_mut` in
            [VecMutRefClients.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/VecMutRefClients.lean)
            — move into Tier 3; see §5.4 for the complete audit of existing
            panicking externs.)
    -   **Tier 3 — Unwinding mutable-borrow functions
        (`fd.hasNonStaticMutSignature && prog.mayUnwind ... fd.name`)**:

        -   User-facing `FnLeanPanic{,Nested,Dag} E fd` returns
            `ITree (BaseE ⊕ₑ E) (EraseReturn* E fd ⊕ ErasePanicReturn* E fd)`,
            where `ErasePanicReturn* E fd` is the typed tuple of panic-edge
            backward closures (`ErasePanicBackTuple* E fd fd.regions`). In Stage
            1a flat (`ErasePanicBackTuple`), each closure takes `()` and returns
            `fd.backOutDataTysAt ρ`; in Stage 1b / Stage 2b
            (`ErasePanicBackTuple{Nested,Dag}`), both inputs and outputs of
            `pipe_ρ` and outer/`main_ρ` closures are typed by dedicated
            panic-edge slot accessors (`pipeInDataTys{,Dag}PanicAt`,
            `pipeOutDataTys{,Dag}PanicAt := fd.remSlotTysPanicFor`,
            `outerBackOutDataTysPanicAt := fd.backOutDataTysAt`,
            `outlInDataTysPanicAt`, `mainInDataTys{,Dag}PanicAt`, and
            `mainOutDataTysDagPanicAt` in
            [SemanticsITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L467-L502),
            built from `remSlotTysPanicFor`, `remEdgeSlotTysPanicFor`, and
            `outerEdgeDataTysPanicAt = []`).

--------------------------------------------------------------------------------

## 4. `LLBCSharp` Panic-Edge Borrow Calculus & `IrisWP` Soundness

### 4.1 Topology-Preserving Panic-Edge Signature & `FinalSym{,Nested,Dag}Panic`

A central design choice governs how region abstractions are structured when a
function `fd` exits via `.panic` instead of `.ret`:

> [!TIP] **Topology-Preserving Panic Finalization**: Keep `fd`'s exact
> region-DAG topology (`isStage1aFlatSig`, `isStage1bNested2Sig`,
> `nestedInnerRegions{,Dag}`, `outerRegionsOfInner{,Dag}`, and
> `outlivesChildrenFor`) identical between `.ret` and `.panic`, while omitting
> the `ProjOutput*` return-projection premise and zeroing out `fd.retTy`'s value
> and borrow/projector contributions (`retVar ↦ .bot fd.retTy`, `A_out := ∅`,
> `P_out := ∅`, `outerEdgeDataTysPanicAt := []`) and computing residual slots at
> `retTy := .unit`!

Why is preserving `fd`'s `(nestedInner, outerOf, outlives)` topology strictly
superior to switching to `{ fd with retTy := .unit }`'s `nestedInner`?

1.  **Zero `waitsOn` conflict with `InitSym{,Dag}` (`Ω₀`)**: `Ω₀` is initialized
    **once** at function entry before knowing whether the body will `.ret` or
    `.panic`. Even if a region `'a` is nested under `'b` **only** in `fd.retTy`
    (e.g.,
    `fn wrap_leak<'b, 'a>(c: Bool, x: &'a mut Int) -> &'b mut &'a mut Int`),
    `Ω₀` allocates `pipe_'a` (`waitsOn = [id_main_'b]`) and `main_'a`
    (`waitsOn = [id_pipe_'a]`). Because no `StateRel` step edits `waitsOn`
    without merging, keeping `[main_'b, pipe_'a, main_'a]` in `Ω₁_panic` lets
    `FinalSym*Panic` and `FnSound{Nested,Dag}Top` reuse `mkDag_regions_extract`
    / `finalSym_mkNested_exit_to_funSpecPostNested` **without any `waitsOn`
    surgery**!
2.  **Zero artificial caller lifetime coupling**: At a call to
    `wrap_leak<'b, 'a>(true, x)`, the `.panic` branch pushes `main_'b` with
    `vals = [], projs = [], waitsOn = []`. Existing `Reorg.endAbstractionNested`
    ([SemanticsITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L2714-L2730))
    immediately ends `main_'b` (clearing `pipe_'a.waitsOn` via
    `removeWaitsOnAll`), then immediately ends `pipe_'a`
    (`vals = [], projs = [], waitsOn = []`, clearing `main_'a.waitsOn`), leaving
    `'a` completely decoupled from `'b`!
3.  **1-to-1 `Generic` lowering bijection**: `GInstSig` and `FinalSymGen`
    ([Generic/BorrowCheck.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean#L2620-L2965))
    keep the exact same `absIds`, `pipeIds`, and `mainImpIds` lengths across
    `.ret` and `.panic`.

#### Panic-Edge Residual Slot Formulas (`Basic/SemanticsDagBase.lean`)

To avoid any circular import (`Translation/Syntax.lean` imports
`Basic/SemanticsDagBase.lean` at line 12) and avoid adding new fields to
`LLBCSharp.FunDecl`, move the pure `DataTy`-level `peelOutlEdges` /
`outlReachableAux` helpers from
[Translation/Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/Syntax.lean#L491-L534)
into
[Basic/SemanticsDagBase.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean).
For `fd : FunDecl` with `paramTys := fd.params.map Prod.snd`:

-   **`outerEdgeDataTysPanicAt`** (`outer → pipe_in` child values from returned
    `&'outer mut ...`): `[]` (no `&'outer mut ...` is returned on `.panic`).
-   **`FunDecl.remSlotTysPanicFor`** (`pipe_r → main_r` residual nested-inner
    `DataTy` slots):

    ```lean
    def FunDecl.remSlotTysPanicFor (fd : FunDecl) (ρ : RegionVar) : List DataTy :=
      if fd.nestedInnerRegionsDag.contains ρ then
        (fd.params.map Prod.snd).flatMap (Ty.nestedMutInnerDataTysAtDag ρ)
      else []
    ```

    Since `subtractSlotDataTys (paramNest ρ) [] = paramNest ρ`, **all**
    parameter-nested inner borrows at `ρ` (e.g., `&'a mut Int` inside
    `pp: &'b mut &'a mut Int`) return along `pipe_'a → main_'a` once outer `'b`
    ends, keeping inner `'a` live in the caller after `catch_unwind`! (And if
    `ρ` was nested only in `fd.retTy`, `paramNest ρ = []` returns `[]`
    automatically, with no `dataTyToDummyLLBCTy` round-trip.)
-   **`FunDecl.remEdgeSlotTysPanicFor`** (`r_short → r_long` sibling `outlives`
    relay `DataTy` slots): Computed directly in `Basic/SemanticsDagBase.lean` by
    running `peelOutlEdges` over `fd`'s `outlChildren` (`outlivesChildrenFor
    fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives`)
    at **`retTy := .unit`**, querying `lookupEdgeSlots edgeAcc ρ_child ρ_parent`
    directly (defaulting to `[]` on absent edges, **omitting**
    `FunDecl.remEdgeSlotTysFor`'s single-parent fallback to
    `remSlotTysPanicFor ρ_child` so `0`-slot `outlives` edges never inherit
    `pipe → main` slots!), where:

    ```lean
    let hasLocalMutSinkPanic (r : RegionVar) : Bool :=
      !(paramTys.flatMap (Ty.nestedMutInnerDataTysAtDag r)).isEmpty
    ```

    This handles **both** `outlives` regimes exactingly:

    1.  *Return-only outlives sink* (`fn choose_outlives<'0, '1>(c: Bool, x: &'0
        mut Int, y: &'1 mut Int) -> &'1 mut Int where '0 : '1`):
        `hasLocalMutSinkPanic '1 = false`, so
        `remEdgeSlotTysPanicFor ('1, '0) = []`. Any local `'1` reborrow of `*x`
        inside `choose_outlives` is ended before `.panic`, returning `ℓ_x`
        directly to `main_'0`.
    2.  *Parameter-nested outlives sink* (`fn rebor_into_nested<'0, '1, '2>(x:
        &'0 mut Int, pp: &'2 mut &'1 mut Int) where '0 : '1 { *pp = &mut *x;
        **pp = 99; panic!() }`): `hasLocalMutSinkPanic '1 = true` (`pp` has
        nested inner `'1`), so `remEdgeSlotTysPanicFor ('1, '0) = [.int]`! When
        `catch_unwind` catches the panic and outer `'2` ends, the caller's `'1`
        reference now aliases `x` (`'0`), can be mutated further after
        `catch_unwind`, and relays its final `Int` back to `'0` along `('1, '0)`
        when `'1` ends!

#### `FinalSymPanic`, `FinalSymNestedPanic`, & `FinalSymDagPanic`

In
[Basic/SemanticsBase.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsBase.lean)
and
[Basic/SemanticsDagBase.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean),
define `FinalSymPanic` (with `.mk` for Stage 1a and `.mkNested` for Stage 1b)
and `FinalSymDagPanic`:

-   Target state `Ω₁_panic := fd.finalSymState (.bot fd.retTy) A_sig_panic`
    binds all `fd.params`, `fd.locals`, **and `fd.retVar`** to `.bot _` (`0`
    outer loans remain anywhere in `Ω₁_panic.env`), omitting `hret₀` / `hret'`
    (`ProjOutput*` on `fd.retTy` is skipped completely since `retVar` is
    `.bot`).
-   `A_sig_panic` fixes `A_out := fun _ => ([], [])`, `P_out := fun _ => []`,
    `mkStaticOutAbs := []` (any newly leaked `'static` borrows local to the
    unwound frame are dropped via `Reorg.dropStaticMut` / `dropStaticLoanMut` /
    `clearStaticAbs` before `FinalSym*Panic`), `links` typed by
    `fd.remSlotTysPanicFor`, and `outlLinks` typed by
    `fd.remEdgeSlotTysPanicFor`.
-   Un-dropped local open ADTs (`MutexGuard<'0, T>`, `RefMut<'0, T>`,
    `VecMutRef<'0, T>`) in `Ω'` clear to `.bot` via existing
    `StateRel.moveValue` + `StateRel.toAbs` (`ToAbs.symB`, invoking
    `adtForgetBackVal`) + `StateRel.mergeAbs` (`MergeAbs.projCancel`) without
    any new monomorphic `StateRel` constructors (note `Ty.staticShapeOk` in
    [Basic/Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/Syntax.lean#L459)
    excludes `'static` inside `.adt`, and locking `&'static Mutex<T>` coerces
    `'static ↦ '0` to produce finite `MutexGuard<'0, T>`).

### 4.2 `SymEvalStmtITree` & `BorrowChecksSem{,Nested,Dag}` Updates

In
[Basic/SemanticsITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L3475-L4299):

1.  **`SymEvalStmtITree.panic`** (line 3532): Change `(fun _ => ITree.panic)` to
    `k`:

    ```lean
    | panic (Ω : State) {R : Type} (k : ContITree E R) :
        SymEvalStmtITree prog fnEnv Ω .panic [(.panic, Ω)] [k] k
    ```

    Because `.panic ≠ .unit`, `SymEvalContITree.consNonUnit` (line 3635) already
    short-circuits `.panic` past sequential `s₁` while preserving `k`, and
    `SymEvalLoopContITree.consPanic` (line 3663) +
    `SymEvalStmtITree.loopFixpoint` (lines 3602–3613) already route
    `(.panic, Ω_exit)` out of `ITree.loop` into `K_exit[j]`!

    -   **Linear `O(N)` branch growth**: In `s₁; s₂; ...; s_N` with `N`
        sequential panicking calls, `consNonUnit` does **not** run `s_{i+1..N}`
        on call `i`'s `.panic` branch; only the single `.unit` branch continues,
        yielding `N + 1` total exit branches (`1` `.ret` + `N` `.panic`), never
        $2^N$!

2.  **`SymEvalStmtITree.abort` (`UnwindTerminate`) & Unwind-Edge `callSymbolic`
    / `callSymbolicDag` (+ 1-branch `NoPanic` fast-path)**:

    -   `SymEvalStmtITree.abort`:

        ```lean
        | abort (Ω : State) {R : Type} :
            SymEvalStmtITree prog fnEnv Ω .abort [] [] (fun _ => ITree.abort)
        ```

        (`S = []`, `K = []`: non-unwinding `UnwindTerminate` / `abort` emits
        zero fallthrough or `.panic` branches and short-circuits directly to
        `ITree.abort` / `|={E}=> Φ_fail.onAbort`!).
    -   `InstSigPanic` / `InstSigDagPanic`: identical to `InstSig` /
        `InstSigDag` on `fd` except that the `hout : ProjOutput*` premise is
        **omitted** (since `dest` is not written on `.panic` and `ProjOutput*`
        on `.unit` only produces `.sym σ .unit`, never `.lit .unit`), fixing
        `A_out := fun _ => ([], [])`, `P_out := fun _ => []`,
        `mkStaticOutAbs := []`, `pipeChildTys := fd.remSlotTysPanicFor`,
        `outerEdgeTys := fun _ _ => []`, and
        `outlEdgeTys := fd.remEdgeSlotTysPanicFor`.
    -   `callSymbolic` and `callSymbolicDag` evaluate the call's `onUnwind`
        statement directly from `Ω_n.pushAbsList As_panic`:

        ```lean
        (hunw : SymEvalStmtITree prog fnEnv (Ω_n.pushAbsList As_panic) onUnwind S_unw K_unw k_unw) :
        SymEvalStmtITree prog fnEnv Ω₀ (.call dest fnName args onUnwind)
          ((.unit, Ω'.set (.unnamed u) v_p) :: S_unw)
          (k_ok :: K_unw)
          (applyCallSymbolicWithPanicITree fnEnv Ω₀ dest fnName args fd
            As_ok As_panic v_out v_p u k_ok k_unw)
        ```

        introducing the mandatory single `ITree.later (f_sem argVals)` step tick
        (preserving `HeadStep.callS` `▷` alignment and `mrec_bind_call_later`
        definitional equality):

        ```lean
        def applyCallSymbolicWithPanicITree {E : Effect} {R : Type}
            (fnEnv : FnEnv E) (Ω₀ : State) (dest : Place) (fnName : FunName)
            (args : List Operand) (fd : FunDecl)
            (As_ok As_panic : List RegionAbs) (v_out v_p : Val) (u : Unnamed)
            (k_ok k_unw : ContITree E R) : ContITree E R :=
          fun ρ =>
            ITree.bind (EvalArgsListITree Ω₀ args ρ) fun argVals =>
              match fnEnv fnName with
              | none => ITree.ub
              | some f_sem =>
                ITree.bind (ITree.later (f_sem argVals)) fun
                  | .inl (dv_ret, okBacks) =>
                      let runOk (ρ_base : SemEnv E) :=
                        runCallOkBranch Ω₀ dest fd As_ok v_out dv_ret okBacks k_ok ρ_base
                      if v_p.isBot then runOk ρ
                      else ITree.bind (translatePlaceITree Ω₀ dest ρ) fun dv_p =>
                        runOk (ρ.setVar (.anon u) dv_p)
                  | .inr panicBacks =>
                      if fd.hasNonStaticMutSignature then
                        match bindCallPanicBacksFor fd As_panic panicBacks ρ with
                        | some ρ_p => k_unw ρ_p
                        | none => ITree.ub
                      else
                        k_unw (bindDefaultCallBacks As_panic ρ)
        ```

        Look how every Rust / Charon unwind regime falls out of this single
        rule:

        -   **Default `onUnwind = .panic` (no local drops)**:
            `hunw = .panic (Ω_n.pushAbsList As_panic) k_unw` yields
            `S_unw = [(.panic, Ω_n.pushAbsList As_panic)]`.
        -   **RAII cleanup edge
            `onUnwind = .seq (.call u "guard_drop" [g.moved] .abort) .panic`**:
            `hunw` first runs `ReorgITree` ending `As_panic` (executing
            `fnName`'s panic-edge backward closures to restore `&mut g`!),
            executes real `LLBC` code (`guard_drop(g)`, loops, or `&'a mut`
            mutations), maps any double-panic inside `guard_drop` via its own
            `onUnwind = .abort` (`SymEvalStmtITree.abort`, `S = []`,
            `k = fun _ => ITree.abort`), and finishes at `.panic`
            (`UnwindResume`) with `S_unw = [(.panic, Ω_after_drop)]`, which
            outer `SymEvalContITree.consNonUnit` short-circuits past normal-path
            code straight to `FinalSym*Panic`!
        -   **Purely syntactic non-panicking fast-path
            `callSymbolicNoPanic{,Dag}`**: carries **zero** semantic premise on
            `fnEnv` / `f_sem` (preserving 100% `fnEnv`-parametricity across
            `SymEvalStmtITree`, `Basic/CongrFnEnv.lean`, and
            `synthesizeFunSemWithCert*ITree?` even at `fnEnv := fun _ => none`),
            while `applyCallSymbolicNoPanic{,Dag}ITree` simply maps
            `| .inr _ => ITree.ub` (which sets
            `i_callee.Ψ_itree (.inr _) = |={E}=> False` in `IrisWP`!).
            `!prog.mayUnwind ... fnName` serves purely as the syntactic selector
            in `Elab/TranslateITree*.lean` and `Elab/CompileLLBC.lean` so
            non-panicking calls emit `1` `.unit` branch without evaluating
            `onUnwind`.

3.  **`BorrowChecksSem{,Nested,Dag}` panic-exit finalization**: Replace the old
    `(∃ Ω', S[i] = (.panic, Ω') ∧ K[i] = fun _ => ITree.panic)` clause in
    `BorrowChecksSem`, `BorrowChecksSemNested`, and `BorrowChecksSemDag`
    ([SemanticsITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L3841-L4293))
    with:

    ```lean
    (∃ Ω' Ω₁_p, S[i]'hi = (.panic, Ω') ∧
      FinalSym*Panic fd absIds A_ext Ω₀ Ω' Ω₁_p ∧
      StateRelITree Ω' Ω₁_p
        (finalCont*PanicITree fd ((Ω₀.abs.filter (!·.isStatic)).map RegionAbs.absId) Ω₁_p)
        (K[i]'(by omega)))
    ```

    where `bindCallPanicBacks{,Dag}For` (using
    `srcTys := fd.mainOutDataTysDagPanicAt r`) wires caller panic-edge closures,
    and `finalCont{,Nested,Dag}PanicITree` reads
    `lookupBacksITree ρ nonStaticAbsIds`, applies `permMainDagInPanic` +
    `adaptFinalBacks{,Nested,Dag}Panic` +
    `normalizeFinalBacks{,Nested,Dag}Panic` (with
    `nDirect = nProjMut = nNestedMut = 0`, `outerChildVals = []`, `nRem` /
    `nRemPipe` from `fd.remSlotTysPanicFor`, and normalization domains from
    `mainInDataTys{,Dag}PanicAt` / `pipeInDataTys{,Dag}PanicAt`), and returns
    `.ret (.inr panicBacks)` (or `.ret (.inr [])` when
    `!fd.hasNonStaticMutSignature`).

### 4.3 `IrisWP` Soundness & Modular Companion-File Architecture (`≤ 3,500` Lines)

To obey the modular fast-file rule (`≤ 3,500` lines per file, zero bloat in
existing `3.4k–7.1k`-line `IrisWP` modules), all new panic-edge call and exit
proofs live in dedicated companion files:

1.  **Generalizing backward-closure wands to `FailPost GF` (`wpMWithFail`)**:

    -   In
        [OwnState.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnState.lean),
        [OwnStateNested.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/OwnStateNested.lean#L972-L978),
        [StmtSoundProj.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundProj.lean#L1059-L1115),
        [StmtSoundNested.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNested.lean#L234-L321),
        and
        [StmtSoundDagContract.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundDagContract.lean),
        `InterpAbs`, `InterpAbsNested`, and all seven `ConcreteAbsInterp*`
        predicates currently quantify `(Φ_panic : IProp GF)` and require
        `wpMWith M Φ_panic (v_back ...) Ψ` (hardcoding `Φ_abort = False`, which
        would prevent `Reorg.endAbstraction` from firing under general
        `Φ_abort`, e.g., `Φ_abort = True` in `cs7`).
    -   Replace `(Φ_panic : IProp GF)` + `wpMWith M Φ_panic` with
        `(Φ_fail : FailPost GF)` + `wpMWithFail M Φ_fail` across
        `OwnState*.lean`, `ConcreteAbsInterp*`, `ReorgSound*.lean`, and
        `StateRelSound*.lean`. Because `FailPost GF` is a single structure
        binder, every positional `iintro %... %Φ_fail %Ψ` and
        `iapply ... $$ %...` across `IrisWP` keeps **1-to-1 binder arity**!

2.  **Statement-level branch postcondition (`BranchPost` /
    `BranchNestedInvPost`)**:

    -   In
        [StmtSound.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSound.lean)
        and
        [FnSoundNestedTop.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/FnSoundNestedTop.lean#L28-L60):
        -   Remove the special-case exclusion `(S[i]'hi).1 ≠ .panic` from the
            owned branch existential! Since
            `outcomeToRtVal .panic = .eff .panic`, `.panic` becomes a
            first-class symbolic exit branch in `S` carrying
            `OwnState* (S[i]).2 ρ'` and `wpMWithFail E Φ_fail (K[i] ρ') Ψ` —
            completely uniform with `.ret`, `.brk k`, and `.cont k`!
        -   Replace the old unowned `(⌜w = .eff .panic⌝ ∗ Φ_panic)` disjunct
            with `(⌜w = .eff .abort⌝ ∗ Φ_fail.onAbort)`, which handles
            non-unwinding `.eff .abort` bubbling directly out of external calls
            (`abortExtern`) without running continuations!

3.  **Function-level Iris specification (`FunSpecIdx{,Nested}` &
    `funSpecPost{,Nested}`)**:

    -   In
        [StmtSound.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSound.lean)
        and
        [StmtSoundNested.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/IrisWP/StmtSoundNested.lean#L361-L590):
        -   Upgrade `FunSpecIdx{,Nested}` with `Φ_fail : FailPost GF` and
            `Ψ_itree : FnOutcome Eff → IProp GF` (where `funSpecPre{,Nested}`
            requires `▷ wpMWithFail E i.Φ_fail (f_sem i.arg_hvs) i.Ψ_itree`).
        -   In `funSpecPostNested`:
        -   `| .val vs_ret =>` unchanged except
            `|={E}=> i.Ψ_itree (.inl (hv_ret, ...))`.
        -   `| .eff .panic =>` returns the **exact same 3-way Stage 1a / Stage
            1b / Stage 2b `[∗list] ConcreteAbsInterp*` separating conjunction**
            evaluated at `v_ret_llbc := .lit .unit`, `retTy_slots := .unit`,
            `shrRets := []`, `remSlotTysPanicFor`, `remEdgeSlotTysPanicFor`, and
            `outerEdgeDataTysPanicAt := []`, paired with
            `|={E}=> i.Ψ_itree (.inr (if hasMut then panicBacks else []))`!
        -   `| .eff .abort => iprop(|={E}=> i.Φ_fail.onAbort)`.
        -   `| _ => iprop(False)`.

4.  **Dedicated `< 2,500`-line companion proof modules**:

    -   `IrisWP/StmtSoundCallPanic.lean`: Stage 1a `Stmt.abort` (`3`-line
        `|={E}=> Φ_fail.onAbort` proof) and call unwind-edge soundness (reusing
        `StmtSoundProj.lean` input packing, skipping `dest` store on
        `.eff .panic` via `EctxItem.storeR` `bubbleEff`, assembling `As_panic`
        into `OwnState (Ω_n.pushAbsList As_panic) ρ_p`, and dispatching through
        `lwp_onUnwind_bind` + the induction hypothesis on `hunw` into `S_unw` /
        `K_unw`).
    -   `IrisWP/StmtSoundNestedCallPanic.lean` &
        `IrisWP/StmtSoundDagCallPanic.lean`: Stage 1b and Stage 2b DAG call
        unwind-edge assembly (`hunw` dispatch +
        `v_ret = .lit .unit, shrRets = []` specialization of
        `StmtSoundNestedCallFinal.lean` and `StmtSoundDagPost*.lean` without
        growing those existing files).
    -   `IrisWP/FnSoundPanic.lean`, `IrisWP/FnSoundNestedPanic.lean`, &
        `IrisWP/FnSoundDagPanic.lean`: Callee `.panic`-branch exit extraction
        from `FinalSym*Panic` + `StateRelITree` into `funSpecPost{,Nested}`
        (`.eff .panic`), reusing `mkDag_regions_extract` /
        `finalSym_mkNested_exit_to_funSpecPostNested` with `fd.retVar ↦ .bot`
        (skipping `retBlock` read and `popCallFrame` via `callWrapPanicS`).

--------------------------------------------------------------------------------

## 5. Executable Borrow Checker (`Elab/*`), Generics (`Generic/*`), & `catch_unwind` / `abort` Externs

### 5.1 Executable Borrow Checker & `#compile_llbc_prog` (`Elab/*`)

1.  **Exit `ReorgITree` (`postReorg`) pass & `retVar` / `outlives` handling on
    `.panic`
    ([TranslateITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITree.lean#L3972-L4012),
    [TranslateITreeDag.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITreeDag.lean#L103-L235),
    [ReorgAndStateRel.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/ReorgAndStateRel.lean))**:
    -   Unwinding `.call`s emit `(.panic, Ω_n.pushAbsList As_panic)` branches
        that `evalCont*` short-circuits directly to function exit `S` while
        still holding un-ended call abstractions `As_panic` and outer loans in
        locals (which `StateRelITree` cannot end because `endAbstraction*`,
        `endMutBorrow`, `endSharedLoan`, and `dropStatic*` live exclusively in
        `ReorgITree`). Therefore, **every** `(.panic, Ω')` exit branch (from
        both `Stmt.panic` and unwinding `.call`s) runs a function-exit
        `ReorgITree` cleanup loop (`SymEvalStmtITree.postReorg` via
        `symEvalStmtITree_postReorg_map`, including `expandSymSum` fallback when
        a symbolic sum blocks ending `As_panic`) *before* solving
        `StateRelITree` to `Ω₁_p`!
    -   Unlike `.ret` (where `tryReorgStmtITree?` passes
        `skipRetVar? := some retVar` and Stage 2b `prepOutlivesDagSteps` skips
        `fd.retVar` while querying `fd.missingOutlEdgesDag`), on `.panic`
        **`retVar` is dropped to `.bot`**, NOT returned: `.panic` `ReorgITree`
        passes `skipRetVar? := none`, and Stage 2b adds
        `prepOutlivesDagPanicSteps` (treating `fd.retVar` as droppable and
        solving missing outlives edges against `fd.missingOutlEdgesDagPanic` /
        `fd.remEdgeSlotTysPanicFor`).
2.  **Unwind-edge `stepCallITree?` & `collectFinalSteps{,Nested,Dag}?`**:
    -   Extend `evalStmt*` / `stepCallITree?` on
        `.call dest fnName args onUnwind`: when
        `prog.mayUnwind ... fnName = true`, produce normal branch
        `(.unit, Ω_ok)` and recursively evaluate `onUnwind` from
        `Ω_n.pushAbsList As_panic` (passing `skipRetVar? := none` inside
        `onUnwind` whenever `!stmtMayReturn onUnwind` so `tryReorgStmtITree?`
        ends `As_panic` and any borrows in `retVar` before drop/cleanup calls
        execute; falling back to 1-branch `stepCallNoPanicITree?` when
        `mayUnwind = false`). For `.abort`, emit `S = []` with continuation
        `fun _ => ITree.abort`.
    -   Update `collectFinalSteps{,Nested,Dag}?`
        ([TranslateITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITree.lean#L3920-L3959))
        on `(.panic, Ω')` from `none` to solving `StateRel` against
        `final{Flat,Nested,Dag}PanicStateAuto? fd Ω₀ Ω'` (with optional
        `traceJoinBranches` `JoinState` coalescing across sibling
        `(.panic, Ω_i)` exit branches in `JoinCollapse.lean`).
3.  **`#compile_llbc_prog`
    ([CompileLLBC.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/CompileLLBC.lean))**:
    -   Synthesize the 3-tier `FnLean` signature (§3.4), emit clean `match` /
        `do` unwinding binds on Tier-3 panicking mutable-borrow calls, and
        discharge `BorrowChecksITree*` via the updated certificate checkers.
    -   **Cross-tier call-site normalization (`unwrapWrapFnBody?`,
        [CompileLLBC.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/CompileLLBC.lean#L4629-L4721))**:
        -   *Caller → Tier-3 callee*: inside a Tier-1 caller
            (`!fd.hasNonStaticMutSignature`), match on the Tier-3 callee's
            `EraseReturn* ⊕ ErasePanicReturn*` result (`.inl okRet ↦ k_ok`,
            `.inr panicRet ↦ run onUnwind / local StateRel cleanup →
            ITree.unwind`); inside a Tier-3 caller, `.inr panicRet` runs
            `onUnwind` + `finalCont*PanicITree` into
            `.ret (.inr callerPanicBacks)`.
        -   *Caller → Tier-1 panicking callee*: retain
            `ITree.bind (g argsG).catchUnwind ...` whenever the caller's
            `.inr []` continuation does **not** normalize syntactically to bare
            `ITree.unwind` (covering Tier-3 callers assembling
            `.ret (.inr panicBacks)`, Tier-2/Tier-1 callers with
            `onUnwind := .abort` or local recovery, and Tier-1 callers running
            RAII drop calls on `onUnwind` before `ITree.unwind`; strip
            `.catchUnwind` only when `g` is non-unwinding or
            `k_unw == ITree.unwind`).
    -   **Self-recursion (`emitRecLLBC` / `ITree.mrec`, `CallE Unit`)**:
        `#compile_llbc_prog` compiles single-function self-recursion
        (`CallE Unit`). Whenever a self-recursive function is Tier-3 **or** is
        Tier-1 with any recursive call having a non-trivial `onUnwind`
        continuation `≠ ITree.unwind` (e.g., RAII cleanup or `.abort`),
        `emitRecLLBC` uses sum-outcome `CallE Unit`
        (`EraseReturn* ⊕ ErasePanicReturn*` for Tier 3;
        `eraseTy fd.retTy ⊕ Unit` for Tier 1, unwrapping
        `.inl r ↦ .ret r | .inr () ↦ ITree.unwind` at the exported Tier-1
        definition boundary) so `ITree.mrec` never bypasses `onUnwind` cleanup.

### 5.2 Generic Borrow Checking (`Generic/*`)

1.  **[Generic/BorrowCheck.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean#L2647-L2982)**:

    -   Extend `GStmt.call` with `(onUnwind : GStmt := .panic)` and add
        `GStmt.abort` in `Generic/Syntax.lean`, plus `SymEvalStmtGen.abort`
        (`S = []`) in `Generic/BorrowCheck.lean` (so polymorphic functions such
        as `with_lock_guarded<'0, T>(m: &'0 Mutex<T>, ...)` can run real generic
        cleanup/drop calls `guard_drop<T>(g) [onUnwind := .abort]; .panic` on
        call unwind edges!).
    -   Add `GFunSig.noUnwind : Bool := false` (defaulting to `false`, i.e., may
        unwind, with `true` available for total primitives like `mem::swap`,
        `guard_drop`, or `box_leak_val`).
    -   In `ToAbsGen.symB` and `StateRelGen.toAbsSymB`
        ([Generic/BorrowCheck.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/BorrowCheck.lean#L1616-L1704)),
        weaken `hnoStaticTy` specifically to
        `τ.mayContainStaticOf tps = false ∨ ∃ tp ∈ tps, τ = .tvar tp.id`
        (preserving `mayContainStaticOf = false` on compound types while
        allowing `.tvar tp.id` at `regions = [r_tp], r_tp ≠ staticRegion` under
        finite-region `ValidTySubst` in `SubstTop*.lean`; `SubstStatic.lean`
        under `ValidStaticTySubst` enforces `noToAbsSymBOnStaticTvar`).
    -   Also add `StateRelGen.dropStaticLoanShr` (mirroring monomorphic
        `StateRelCoreI.absEndSharedLoanDrop` on `A.isStatic = true`,
        `¬ Ω.containsBorrowShrRes ℓ`, `v.isShrDropVal tps = true`, plus
        `ReorgGen.dropStaticLoanShr`) and `StateRelGen.clearStaticAbs`
        (mirroring `ReorgGen.clearStaticAbs` / `StateRelITree.clearAbs` for
        empty `A_static`), lowered in `Generic/SubstStateRel.lean` to
        `.absEndSharedLoanDrop` and `.clearAbs` so generic functions with
        `'static` loans reach `mkStaticOutGAbs := []` on unwind!
    -   Define `GInstSigPanic` (identical to `GInstSig` on `sig`, keeping
        `sig`'s `outerOf` topology over `(paramTys, retTy)` while **omitting**
        the `ProjOutputGen` return-projection premise and fixing
        `A_out := fun _ => ([], [])`, `P_out := fun _ => []`,
        `M_out := fun _ => []`, and `mkStaticOutGAbs := []`).
    -   Update `SymEvalStmtGen.callSymbolic` with
        `(hunw : SymEvalStmtGen gprog gexterns tps Ω_panic_abs onUnwind S_unw)`
        emitting `((.unit, Ω'.setIdent (.unnamed u) v_p) :: S_unw)` (plus
        1-branch `callSymbolicNoUnwind` when `sig.noUnwind = true` or callee
        `gfd` is proved non-unwinding).
    -   Define `FinalSymGenPanic` (binding `gfd.params`, `gfd.locals`, and
        `gfd.retVar` to `.bot`, **omitting** `ProjOutputGen` on `gfd.retTy` with
        `A_out = ∅, P_out = ∅, M_out = ∅`, and keeping `impLinks` matching all
        parameter implicit-region nested slots) and update `GenDeriv.hexit`:

        ```lean
        (hexit : ∀ p ∈ S,
          (∃ Ω₁_p, p.1 = .panic ∧
            Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
          (∃ Ω₁, p.1 = .ret ∧
            Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)))
        ```
2.  **Lowering across `Generic/Subst*` companion modules**:

    -   Because `subtractSlotDataTys paramSlots []` on `.panic` **always**
        matches `eraseAllExact? paramSlots [] = some paramSlots`
        ([Translation/Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Translation/Syntax.lean#L423-L430)),
        whole-slot pair preservation for multi-borrow generic instantiations
        such as `T = (&'2 mut Int, &'3 mut Int)` and
        `T = (&'2 mut Int, &'2 mut Int)` holds **unconditionally** on `.panic`
        edges!
    -   Place the `.panic`-exit lowering lemmas (`substFinalSymPanic*`,
        `substGInstSigPanic*`) in small companion modules
        (`Generic/SubstPanicCore.lean`, `Generic/SubstPanicFanout.lean`,
        `< 1,200` lines each) and thread the `.panic` arm through
        `synthExitConts*` and `.callSymbolic` lowering in `SubstTop.lean`,
        `SubstTopExpand.lean`,
        [SubstTopExpandCall.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/SubstTopExpandCall.lean)
        (`expandRefMut = true` with `.callSymbolic`, `.endAbstraction`, and
        `.mergeAbs`), `SubstTopFanout.lean`, `SubstTopExpandFanout.lean`,
        `SubstNestedTvarTop.lean`, and `SubstStatic.lean` (`GenDeriv.hexit`
        updates on `idStatic` / `pairSwapStatic`).

### 5.3 Higher-Order `catch_unwind` & `abort` External Functions (`Examples/Lib/PanicUnwind.lean`)

1.  **`abortExtern` (`std::process::abort`)**:

    -   Signature: `fn abort<R>() -> R` (monomorphized per return type `τ_R`, or
        `fn abort() -> ()`, with `GFunSig` `gAbortSig` having `noUnwind := true`
        because `abort` **never unwinds** — its `.panic` branch is
        unreachable!).
    -   `plDecl.body := PL.Stmt.abort`, `fSem := fun _ => ITree.abort`.
    -   Soundness (`abortExtern_sound : ExternFnBodySoundNested .NotStuck MSpecs
        lp (abortExtern τ_R)`): 10-line proof stepping `PL.Stmt.abort` to
        `.val (.eff .abort)`, unfolding `wpMWithFail` on `ITree.abort` to
        `|={E}=> i.Φ_fail.onAbort`, and matching
        `funSpecPostNested ... (.eff .abort) = |={E}=> i.Φ_fail.onAbort`!

2.  **`catchUnwindExtern` (`std::panic::catch_unwind`)**: Modeled directly on
    the proven sequential higher-order callback pattern of `mutexWithLockExtern`
    ([MutexScope.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MutexScope.lean#L837-L870)),
    requiring **zero `SpecE` domain or Banach fixpoint** for stratified
    callbacks:

    -   **Callback signature**:
        `cbSig := fn cbName<regions>(env: τ_Env) -> τ_R where outlives`.
    -   **`catch_unwind` signature**: `catchUnwindSig := fn name<regions>(env:
        τ_Env) -> .sum τ_R .unit where outlives` (representing
        `Result<τ_R, ()>`: `.left v` = `Ok(v)`, `.right (.lit .unit)` =
        `Err(())`).
    -   **Low-level `PL.FunDecl` implementation (`catchUnwindPLDecl`)** (using
        `PL.Stmt.call`'s `onUnwind` edge directly!):

        ```lean
        -- call `_tmp := cbName(copy env)` with `onUnwind: { _ret := Right(()); return }`
        -- normal fallthrough: `_ret := Left(copy _tmp); return`
        -- Note: `LLBC.Ty.unit.sizeof = 1`, matching `PL.compileOperand (.left op .unit)`.
        PL.Stmt.seq
          (.call (.var "_tmp") cbName [.copy (.var "env") τ_Env.sizeof]
            (onUnwind := .seq (.assign (.var "_ret") (.op (.right (.lit .unit) τ_R.sizeof)))
                              .ret))
          (.seq (.assign (.var "_ret") (.op (.left (.copy (.var "_tmp") τ_R.sizeof) LLBC.Ty.unit.sizeof)))
                .ret)
        ```

    -   **Two supported return-type regimes (covering all `LLBC#` types)**:

        -   **Regime A — General Stage 2b DAG / Stage 1b Nested / `'static`
            `τ_Env` with `!τ_R.hasMutBorrows && !τ_R.containsRegion staticRegion
            && τ_R.noRefInRef && τ_R.flatMut && τ_R.noRawPtrRegions`** (`τ_R` is
            borrow-free like `()`, `Int`, `Option<Int>`, or carries flat finite
            shared borrows like `&'a Int`; note `Ty.staticShapeOk` forbids
            `staticRegion` inside `.sum τ_R .unit` and
            `ProjOutput{,Dag}.symProj` on `.sum τ_R .unit` requires
            `noRefInRef && flatMut && noRawPtrRegions` when
            `τ_R.hasBorrows = true`, while `'static` and nested borrows remain
            unrestricted in `τ_Env`!): Because
            `(.sum τ_R .unit).hasMutBorrows = false`, the region-DAG topology,
            residual slots (`remSlotTys`, `remEdgeSlotTys`), and
            backward-closure domains of `catchUnwindSig`, `cbSig` (normal
            return), and `cbSig` (panic edge) are **100% identical**! Thus
            `fSem` is simply:

            ```lean
            fSem := fun argVals =>
              ITree.bind (cb_sem argVals) fun
                | .inl (dv_ret, okBacks) => .ret (.inl (.inl dv_ret, okBacks))
                | .inr panicBacks        => .ret (.inl (.inr (.lit .unit), panicBacks))
            ```

            Satisfies `ExternFunNested.WellFormedDag` and
            `ExternFnBodySoundNested` for **arbitrary** flat, 2-level nested,
            multi-region `outlives` DAG, and `'static` borrows in `τ_Env` (with
            `catchUnwindExtern_sound` bridging `cb`'s `ConcreteAbsInterpG` to
            `catchUnwindSig`'s `ConcreteAbsInterpProjG` at `loanHVs = []`
            whenever `cbSig.isStage1aFlatSig && !cbSig.hasProjSig &&
            catchUnwindSig.hasProjSig`, e.g., `τ_Env = &'0 Int, τ_R = &'0 Int`)!

        -   **Regime B — Stage 1a Flat Mutable-Borrow-Bearing `τ_R`**
            (`nestedInner = []`, `outlives = []`, `τ_R.flatMut = true`,
            `τ_R.noRefInRef = true`, `τ_R.noRawPtrRegions = true`,
            `τ_R.isFlatSymForget = true`, `!τ_R.containsRegion staticRegion`,
            e.g., `Result<&'0 mut Int, ()>`,
            `Result<(&'0 mut Int, &'0 mut Int), ()>`, or mixed
            `Result<(Option<&'0 mut Int>, &'0 mut Int), ()>`):
            `(.sum τ_R .unit)` has `isSymProjHead = true`.
            `catchUnwindFlatRetExtern` adapts each region `ρ ∈ regions`
            conditionally on `giveBackDataTy? [ρ] τ_R`:

            -   When `giveBackDataTy? [ρ] τ_R = none` (`ρ` does not occur
                mutably in `τ_R`, so `ConcreteAbsInterpProjG` passes
                `loanHVs = []`): leave `okBack_ρ` and `panicBack_ρ` unadapted.
            -   When `giveBackDataTy? [ρ] τ_R = some dty` (`(.sum τ_R .unit)`
                has `1` symbolic return projector slot of type `.sum dty .unit`
                at `ρ`): adapt `panicBack_ρ` via
                `fun | [_] => panicBack_ρ [] | _ => ITree.ub` (ignoring the
                vacuous `.inr ()` projector input on `Err(())`) and adapt
                `okBack_ρ` by unwrapping `[.inl dv_in]` first and running a
                type-directed splitter `splitGiveBackDirectAndProj ρ τ_R`:

                ```lean
                fun
                  | [.inl dv_in] =>
                    match splitGiveBackDirectAndProj ρ τ_R dv_in with
                    | some (dirVals, projVals) => okBack_ρ (dirVals ++ projVals)
                    | none => ITree.ub
                  | _ => ITree.ub
                ```

                where `splitGiveBackDirectAndProj` recurses on `.pair τ₀ τ₁` via
                `(giveBackDataTy? [ρ] τ_i).isSome`, emits `([dv], [])` at
                `.refMut ρ _`, and emits `([], [dv])` at `.sum`/`.adt` so mixed
                product `τ_R` slots align 1-to-1 with `τ_R.mutBorrowDataTysAt
                ρ = τ_R.directMutDataTysAt ρ ++ τ_R.projMutDataTysAt ρ` in
                [SemanticsITree.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsITree.lean#L249-L250)!

    -   **Polymorphic `GFunSig` companions** (all with `noUnwind := true`,
        compatible out-of-the-box with `SubstTop.lean` and
        `SubstTopExpandCall.lean` under single-region-per-param `ValidTySubst` /
        `ValidTyInstGen`):

        -   `gCatchUnwindSig` (`regions = []`):
            `fn catch_unwind<Env, R: NoBorrows>(env: Env) -> Result<R, ()>` for
            open type-variable environments `env: T` (monomorphizing via
            `SubstTopExpandCall.lean` / `SubstTop.lean` to `Env = &'0 mut Int`,
            `&'0 Int`, `Int`, etc.);
        -   `gCatchUnwind2Sig` (`regions = []`): `fn catch_unwind2<E1, E2, R:
            NoBorrows>(env: (E1, E2)) -> Result<R, ()>` for multi-region pairs
            `E1 = &'0 mut Int, E2 = &'1 mut Int` under `ValidTySubst`;
        -   `gCatchUnwindMutSig` (`regions = [0]`, mirroring `gMemSwapSig` in
            [Generic/Decls.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Generic/Decls.lean#L67-L73)):
            `fn catch_unwind_mut<'0, T, R: NoBorrows>(env: &'0 mut T) ->
            Result<R, ()>` for generic callers passing `&'a mut T` with an
            explicit caller region `'a ∈ gfd.regions`!

### 5.4 Migration Strategy for Existing Panicking External Functions

Because `funSpecPost{,Nested}` on `.eff .panic` now requires returning
`[∗list] ConcreteAbsInterp*` and `|={E}=> i.Ψ_itree (.inr ...)`, every existing
panicking `ExternFun` / `ExternFunNested` across `Examples/Lib/*` and
`Examples/Unsafe*` is migrated explicitly across four clean categories:

1.  **Shared-Borrow Panicking Externs (`!hasNonStaticMutSignature`, Tier 1 —
    Catchable Unwind)**:
    -   `vec_index<'0>`
        ([UnsafeExternIntVec.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeExternIntVec.lean#L25))
        and `list_index<'0>`
        ([UnsafeExternIntList.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeExternIntList.lean#L1641-L1655)):
        keep `PL.Stmt.panic` and `ITree.unwind` (wrapped by Tier-1 `wrapFnToSem`
        into `.ret (.inr [])`); their `.eff .panic` branches (~`10` lines each)
        re-pack the untouched `'0` `rawShrTokBag` into `ConcreteAbsInterp*`
        (`shrRets = []`).
    -   3-state guard-based `refcell3BorrowMutExternOf`
        ([RefMutSpecs.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/RefMutSpecs.lean#L2231-L2244),
        [RefMutSound.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/RefMutSound.lean#L436-L655)):
        extend `refCell3MagicSpec`'s `"mut_enter"` (plus `refcell3_cas_step`,
        `wp_refcell_borrow_mut_pl_body`, and `refcell3BorrowMutCore`) with an
        active/leaked index arm (`flag ≠ 0`) returning `Post _ none` with the
        preserved `refCell3Model` token and `none ↦ ITree.unwind` (wrapped by
        Tier-1 `wrapFnToSem` into `.ret (.inr [])`, re-packing `'0`'s untouched
        `rawShrTokBag`), making `RefCell` double-borrow panics genuinely
        catchable by `catch_unwind`!
2.  **Mutable-Borrow Out-of-Bounds Indexing Externs (`hasNonStaticMutSignature`,
    Tier 3 — Catchable Unwind)**:
    -   `vec_index_mut<'0>`
        ([UnsafeExternIntVec.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeExternIntVec.lean#L26),
        plus its 4-line safe caller `bump_at`), `list_index_mut<'0>`
        ([UnsafeExternIntList.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeExternIntList.lean#L1830-L1860),
        plus its safe caller `bump_at`), and `vec_mut_ref_get_mut<'1, '0>`
        ([VecMutRef.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/VecMutRef.lean#L635-L734),
        plus safe callers in `VecMutRefClients.lean`): upgrade to Tier-3
        `FnLeanPanic{,Nested}` returning `.inr identityPanicBacks` on
        out-of-bounds `idx` and proving `ConcreteAbsInterp*` on `.eff .panic`
        (since the underlying slice/list is untouched when the bounds check
        fails).
3.  **2-State Callback Combinators `mutexWithLockExtern` &
    `refcellWithBorrow{,Mut}ExternOf` (`AtomicMutex.lean`, `MutexScope.lean`,
    `RefCellSound.lean` — Abort-on-Callback-Panic)**:
    -   Unlike 3-state guard-based `Mutex::lock() -> MutexGuard<'0, T>`
        ([MutexGuardSound.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MutexGuardSound.lean))
        and `RefCell::borrow_mut() -> RefMut<'0, T>` (`RefMutSound.lean`),
        2-state `mutexSyncInv` in
        [AtomicMutex.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/AtomicMutex.lean#L3030-L3048)
        /
        [MutexScope.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MutexScope.lean#L837-L1152)
        and 2-state callback `refcellWithBorrow{,Mut}ExternOf` in
        [RefCellSound.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/RefCellSound.lean#L1093-L1356)
        check out their invariant/cell token *before* invoking `cbName` and have
        no leaked state. Set `(onUnwind := .abort)` directly on their
        `PL.Stmt.call` to `cbName` and map `.inr _ ↦ ITree.abort` in `fSem`
        (`externMayUnwind = false`), discharging `.eff .abort` via
        `|={E}=> i.Φ_fail.onAbort` in ~`10` lines each with zero churn on
        existing `MutexScope`, `AtomicMutex`, or `RefCellSound` client proofs!
4.  **Cross-Thread Fork-Join Externs (`SpawnSpecs.lean`, `SpawnSound.lean` —
    `FnOutcome` Child Adaptation & Abort-on-Child-Panic)**:
    -   Adapt `spawnDetachedContSpec`, `spawnJoinableContSpec`, and
        `scopeBranchITree`
        ([SpawnSpecs.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnSpecs.lean#L701-L779))
        plus `wp_threadRoot_chan_child_with`
        ([SpawnSound.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnSound.lean#L710-L787))
        to `FnOutcome SpecE` (matching `.inl (r_hv, _) ↦ some ...` and
        `.inr _ ↦ none` on `.eff .panic`, plus `threadRootAbortS` on
        `.eff .abort`, with internal fallback `| _ => ITree.ub` in
        `scopeBranchITree`).
    -   Consistent with Pillar 4 (`A4`: cross-thread panic catching deferred),
        update **both** `joinExtern`
        ([SpawnSound.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnSound.lean#L1310-L1356))
        and `scope2Extern`
        ([SpawnSound.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/SpawnSound.lean#L2479-L2545))
        when a child thread panics (`tag = -1`) from `PL.Stmt.panic` /
        `ITree.unwind` to `PL.Stmt.abort` / `ITree.abort` (and malformed tag
        `| _ => ITree.ub`, `externMayUnwind = false`), keeping all existing
        `Spawn` client proofs (`Φ_fail = FailPost.none`) unchanged.

--------------------------------------------------------------------------------

## 6. Flagship Case Studies, Execution Waves, & Calibrated Effort Estimate

### 6.1 Flagship Case Studies & Negative Tests (`Examples/PanicUnwind.lean`)

Every positive case study below will be proved end-to-end to a closed
`Iris.ProgramLogic.adequate .NotStuck` theorem in
`LeanDev/Examples/PanicUnwind.lean` (and registered in `LeanDev/Examples.lean`
under standard axioms `[propext, Classical.choice, Quot.sound]`):

1.  **Multi-Frame `&'0 mut Int` Mutation Across Unwinding
    (`cs1_multi_frame_mut_unwind`)**: `main` allocates `x = 10`, calls
    `catch_unwind` on `mid(&mut x)` which calls `leaf(&mut *r)` where `leaf`
    writes `*p = 42` and panics. After `catch_unwind` returns `Err(())`, `main`
    mutates `x += 1` and returns `43` — proving `v = .val [.lit (.int 43)]`!
2.  **Stage 1b Nested `&'b mut &'a mut Int` Across `catch_unwind`
    (`cs2_nested_mut_unwind`)**: `a = 10`, `b = 20`,
    `let mut p: &'a mut Int = &mut a`. Inside `catch_unwind`, a short reborrow
    `pp: &'b mut &'a mut Int = &mut p` is passed to a helper that writes
    `**pp = 77` and panics. Outer `'b` ends at `catch_unwind`, while inner
    `p: &'a mut Int` remains live after `catch_unwind`, writes `*p += 3`, and
    `main` observes `a == 80`!
3.  **Stage 2b Region-DAG Retarget + Panic
    (`cs3_dag_outlives_retarget_unwind`)**: `a = 10`, `b = 20`,
    `let mut r: &'1 mut Int = &mut b`. Inside `catch_unwind`,
    `rebor_into_nested<'0, '1, '2>(&mut a, &mut r) where '0 : '1` sets
    `*pp = &mut *x; **pp = 99; panic!()`. After `catch_unwind` returns
    `Err(())`, `r` now points to `a`; `main` executes `*r += 1` and verifies
    `a == 100` and `b == 20`!
4.  **Conditional `Ok` vs. `Err` Mutable-Borrow Return
    (`cs4_catch_unwind_mut_ret`)**: Stage-1a `catch_unwind` returning
    `Result<&'0 mut Int, ()>`: on `c = false`, returns `Ok(&mut x)` and caller
    mutates through the returned borrow; on `c = true`, mutates `*x = 55` then
    panics (`Err(())`), and caller still recovers `x == 55`!
5.  **RAII Drops on Call Unwind Edges (`callUnwind`) & `ManuallyDrop` Leaks
    Across `Mutex` and `RefCell` (`cs5_raii_unwind_drops_and_leaks`)**:
    -   Subcase 5a (**Real `MutexGuard::drop` on call unwind edge**):
        `&'0 Mutex<Int>` and Wave-2 `&'static Mutex<Int>` (coerced
        `'static ↦ '0`) locked into `g: MutexGuard<'0, Int>`, mutated via
        `*p = 42`, and followed by `callUnwind tmp "might_panic" [p]
        (onUnwind := seq [callUnwind u "guard_drop" [g.moved] .abort, .panic])`
        (plus `&'static mut Int` mutated across `catch_unwind`): when
        `might_panic` unwinds, `ReorgITree` ends `p` and `&mut g` with `42` and
        the call's `onUnwind` edge executes the **real `guard_drop(g)` call**
        before `.panic` (`UnwindResume`), physically unlocking the `Mutex` so
        `main` re-locks it after `catch_unwind` and reads `42`!
    -   Subcase 5b (**Real `RefMut::drop` on call unwind edge vs. `ManuallyDrop`
        leak**): (i) with `refcell3DropMut(rm)` on `might_panic`'s `onUnwind`
        edge, unwinding restores the `RefCell` flag `-1 → 0` so `main` mutably
        borrows the `RefCell` again cleanly after `catch_unwind`; (ii) when the
        call uses default `onUnwind := .panic` (`ManuallyDrop`-style leak via
        `ToAbs.symB`), a second `refcell3BorrowMut` inside `catch_unwind`
        catches the `flag ≠ 0` double-borrow panic (`Err(())`) and
        `refcell3IntoInner` recovers the mutated value!
6.  **Polymorphic Generic `BorrowChecksGen` Over `catch_unwind` & Generic Call
    Unwind Edges (`cs6_generic_catch_unwind`)**: Generic functions
    `fn run_guarded<Env>(env: Env) -> Bool`,
    `fn run_guarded2<E1, E2>(env: (E1, E2)) -> Bool`,
    `fn run_guarded_mut<'0, T: NoBorrows>(env: &'0 mut T) -> Bool` +
    `fn with_cleanup_unwind<'0, T: NoBorrows>(x: &'0 mut T) -> ()` (exercising a
    generic `GStmt.call` with a cleanup `onUnwind` edge and nested
    `onUnwind := .abort`), and `fn run_guarded_nested_mut<'0, '1, T: NoBorrows,
    U>(r: &'1 mut T, ctx: &'0 mut U) -> Bool` (holding a Stage 1b/2b nested
    `ctx: &'0 mut U` parameter across `gCatchUnwindMutSig(r)`) checked once via
    `BorrowChecksGen` against `gCatchUnwindSig`, `gCatchUnwind2Sig`, and
    `gCatchUnwindMutSig`, lowered via `SubstTopExpandCall.lean` /
    `SubstTop.lean` / `SubstTopFanoutCall.lean` (`ValidTySubst`) at
    `Env = &'0 mut Int` (`cs6a`), `(E1 = &'0 mut Int, E2 = &'1 mut Int)`
    (`cs6b`), `T = Int` (`cs6c`), and
    `(T = Int, U = (&'2 mut Int, &'3 mut Int))` (`cs6d`), and verified to closed
    `.NotStuck` adequacy!
7.  **Non-Unwinding `abort()` Bypassing `catch_unwind`
    (`cs7_abort_bypasses_catch_unwind`)**: `catch_unwind` wraps a callback that
    invokes `abortExtern()` (or `Stmt.abort`). Verified:
    -   Under `Φ_abort = True` (`pl_safe_allow_unwind_abort`), the program
        satisfies `Iris.ProgramLogic.adequate .NotStuck` with postcondition
        `v = .val (.eff .abort)` (confirming `catch_unwind` did **not** catch
        `abort` and never got stuck!).
    -   Negative check: attempting to prove `wp` (`Φ_abort = False`) reduces to
        unprovable `False`.
8.  **Arbitrary Code on Call Unwind Edges (Loops + `&'a mut` Mutation) & Rust
    Double-Panic Abort (`cs8_custom_unwind_cleanup_and_double_panic`)**:
    -   Subcase 8a (**Custom `Drop` code mutating caller `&'0 mut Int` + loop on
        a call's `onUnwind` edge**): `s` writes `*log += 10`, allocates and
        pushes into a local `Vec<Int>`, and calls `might_panic(...)` whose
        `onUnwind` edge runs a loop popping/freeing the `Vec<Int>`, executes
        `*log += 100`, and ends in `.panic` (`UnwindResume`). After
        `catch_unwind`, `main` observes `*log == 110` (composing pre-panic and
        unwind-edge mutations in `'0`'s panic-edge backward closure) with all
        heap memory freed!
    -   Subcase 8b (**Double-panic during unwind cleanup → `.abort`**): a
        cleanup call `panicking_drop` inside an `onUnwind` block has its own
        `onUnwind := .abort` (`UnwindTerminate(InCleanup)`); when both the
        primary call and `panicking_drop` panic, verified under `Φ_abort = True`
        that execution terminates at `.val (.eff .abort)`, bypassing an outer
        `catch_unwind`!
9.  **Negative Borrow-Checker Rejection Tests**:
    -   Attempting to keep an outer borrow `'b` from inside `catch_unwind`
        aliased with direct access to its referent before `'b` ends, or using a
        moved local `g` after a call whose normal path and `onUnwind` edge fail
        to preserve typing/ownership, is rejected by `BorrowChecksSem*`.
    -   Attempting to store a short-lived `&'1 mut Int` into
        `&'2 mut &'0 mut Int` without `'1 : '0` before panicking is rejected by
        `InstSigDag` / `FinalSymDagPanic`.

### 6.2 Modular Execution Waves (`W1`–`W6`)

```mermaid
flowchart TD
  W1["W1: PL + LLBC Call Unwind Edges + PL.Iris + LLBC.Iris"] --> W3["W3: IrisWP Companion Proofs (StmtSound*CallPanic, FnSound*Panic)"]
  W2["W2: ITree + LLBC# Core (BaseE 3-tag, wpWithAbort, FnOutcome, Call onUnwind, FinalSym*Panic)"] --> W3
  W2 --> W4["W4: Elab + #compile_llbc_prog (TranslateITree*, Call onUnwind, 3-tier FnLean)"]
  W2 --> W5["W5: Generic BorrowChecksGen (GStmt.call onUnwind, GInstSigPanic, FinalSymGenPanic)"]
  W3 --> W6["W6: Externs & Case Studies (abortExtern, catchUnwindExtern, PanicUnwind.lean cs1-cs8)"]
  W4 --> W6
  W5 --> W6
```

-   **Wave W1 (`PL`, `LLBC` Call Unwind Edges, `PL.Iris`, `LLBC.Iris`)**:
    `PL/{Syntax,Compilation}.lean`, `LLBC/Syntax.lean`,
    `PL/Iris/{Syntax,Language,Semantics,SemanticFacts,WeakestPre}.lean`,
    `LLBC/Iris/{Syntax,WeakestPre}.lean`, and `UnsafeAutomation.lean` (`Effect`
    / `Expr.onUnwind` / `EctxItem.onUnwind` tactic updates in `twp_pl_loop`,
    `wp_pl_loop`, `decomposePLExpr?`, `pl_bind`, `pl_step`).
-   **Wave W2 (`ITree`, `LLBCSharp/Basic/*`, `Translation/*`, `StateWF/*`)**:
    `ITree/{Effect,ITree}.lean`, `ITree/Iris/{WeakestPre,Tactics}.lean`,
    `Translation/Syntax.lean`,
    `Basic/{Syntax,RefinementITree,SemanticsBase,SemanticsDagBase,SemanticsITree,CongrFnEnv}.lean`,
    `StateWF/{SemanticsBase,DagWF,NestedWF}.lean`.
-   **Wave W3 (`IrisWP` `FailPost` + Companion Modules + `Adequacy*` /
    `LinkedProg*` + `UnsafeAutomation` + Extern Migration)**: `FailPost` 1-to-1
    binder generalization in `OwnState{,Nested}.lean`,
    `StmtSound{,Proj,Nested,DagContract}.lean`, `ReorgSound*.lean`,
    `StateRelSound*.lean`, `FnSound{,Static,NestedTop}.lean`; new `≤ 2,500`-line
    companion files `IrisWP/StmtSound{,Nested,Dag}CallPanic.lean` and
    `IrisWP/FnSound{,Nested,Dag}Panic.lean`; `Adequacy{,Nested}.lean`,
    `LinkedProg{,Nested,NestedAdequacy}.lean`, `UnsafeAutomation.lean`
    (`externFnBodySound_*` & `pl_adequate_*_of_linkedProg_wp_gen{,'}`
    `.catchUnwind` `hsem_eq` updates); and §5.4 existing panicking extern
    updates (`RefCellSound.lean`, `RefMutSpecs.lean`, `RefMutSound.lean`,
    `VecMutRef.lean`, `VecMutRefClients.lean`, `UnsafeExternIntVec.lean`,
    `UnsafeExternIntList.lean`, `AtomicMutex.lean`, `MutexScope.lean`,
    `SpawnSpecs.lean`, `SpawnSound.lean`, `SpawnStaticSound.lean`).
-   **Wave W4 (`Elab/*` & `Examples/Utils/*` Executable Checker +
    `#compile_llbc_prog`)**:
    `Examples/Utils/{Ergonomics,EvalStmt,FormatLLBC,FormatPL,BorrowCheck,BorrowCheckDag,ReorgAndStateRel,JoinCollapse}.lean`,
    `Examples/UnsafeRawPtrAsMutFromMut.lean`, `UnsafeAutomationProj.lean`,
    `Examples/GenericSafeCallersMutex.lean`,
    `Elab/{TranslateITree,TranslateITreeDag,CompileLLBC}.lean`, plus regression
    verification across all `147` existing example adequacy theorems.
-   **Wave W5 (`Generic/*` Polymorphic Panic-Edge & Call `onUnwind` Lowering)**:
    `Generic/{Syntax,BorrowCheck,SubstStateRel,TaintFloor}.lean`, new companion
    files `Generic/SubstPanicCore.lean` and `Generic/SubstPanicFanout.lean`, and
    call-`onUnwind` / exit-arm threading in `SubstTop.lean`,
    `SubstTopExpand.lean`, `SubstTopExpandCall.lean`, `SubstTopFanout.lean`,
    `SubstTopExpandFanout.lean`, `SubstNestedTvarTop.lean`, `SubstStatic.lean`,
    and existing `GenDerivs.lean`.
-   **Wave W6 (`catch_unwind` / `abort` Externs & Flagship Case Studies)**:
    `Examples/Lib/PanicUnwind.lean`, `Examples/PanicUnwind.lean` (`cs1`–`cs8` +
    negative tests), `Examples.lean` registration, `Examples/LIMITATIONS.md`
    update, full `lake build`, and `#print axioms` gate.

### 6.3 Calibrated P50–P90 Effort Estimate

Following calibrated Lean 4 proof estimation (separating **mechanical
parameter/arm threading** from **first-time semantic/Iris soundness waves** with
a `3–5×` soundness multiplier and explicit upstream guard/spec round-trip
budgets):

Wave               | Regime                    | Provers | Active (P50–P90)
:----------------- | :------------------------ | :------ | :----------------
**W1** (`PL`)      | Mechanical + small steps  | 1–2     | **1.1 – 1.9 h**
**W2** (`Basic`)   | Mechanical + `StateWF`    | 2–3     | **2.2 – 3.8 h**
**W3** (`IrisWP`)  | Soundness + §5.4 externs  | 3–4     | **6.2 – 10.8 h**
**W4** (`Elab`)    | Checker + metaprogramming | 2       | **2.7 – 4.8 h**
**W5** (`Generic`) | Mechanical fan-out        | 3–4     | **2.7 – 4.8 h**
**W6** (Clients)   | `catch_unwind` + `cs1–8`  | 2–3     | **3.4 – 6.0 h**
**Total**          | Mechanical + Soundness    | Up to 4 | **18.3 – 32.1 h**

-   **Hidden tail & round-trip budgets (explicitly included above)**:
    -   *W1 (`PL` / `LLBC` call `onUnwind` / `LLBC.Iris`)*: exhaustive
        `cases eff` / `cases Ki` updates across `PL/Iris/SemanticFacts.lean` and
        `LLBC/Iris/WeakestPre.lean`, plus 1-to-1 `compileStmt` lowering of
        `call ... onUnwind` and `abort`.
    -   *W2 (`ITree` / `Basic` / `StateWF`)*: `ITree.panic → ITree.ub` internal
        fallback sweep plus `FnSem E` (`FnOutcome E`), `SymEvalStmtITree.abort`,
        and `hunw` call-unwind migration across `StateWF` and
        `Basic/CongrFnEnv.lean`.
    -   *W3 (`IrisWP` first-time soundness + §5.4 extern migration — highest
        tail risk)*: includes 1-to-1 `FailPost` binder generalization across
        `OwnState*`/`ReorgSound*`/`StateRelSound*`, unified `hunw` call-unwind
        soundness in `StmtSound{,Nested,Dag}CallPanic.lean`, §5.4 migration of
        the 4 existing panicking extern groups, and explicitly budgets `3–5`
        upstream invariant/side-condition round-trips (`~15–20 min` each) on
        Stage 2b DAG `outlives` and empty-`pipe_ρ` panic exits.
    -   *W4 (`Elab` / `#compile_llbc_prog`)*: budgets `2–3` tactic/delaborator
        adjustments (`~15 min` each) in `CompileLLBC.lean` for recursive
        `onUnwind` call lowering and 3-tier `FnLean` lowering so all
        non-panicking existing examples keep zero WP proof churn.
    -   *W5 (`Generic`)*: `subtractSlotDataTys paramSlots []` hits
        `eraseAllExact?`'s whole-slot fast path unconditionally; includes
        `GStmt.call ... onUnwind` + `GStmt.abort` lowering and updating
        hand-built `GenDeriv` witnesses in `GenDerivs.lean` and
        `PolyShowcaseGenDerivs.lean`.
    -   *W6 (`catchUnwindExtern` & case studies `cs1`–`cs8`)*: budgets `1–2`
        round-trips on `ConcreteAbsInterpProjG` sum-projector adaptation
        (`splitGiveBackDirectAndProj`) for Regime B (`Result<&'0 mut Int, ()>`)
        plus full `timeout 300 lake build`, `#print axioms` audit
        (`[propext, Classical.choice, Quot.sound]`), and final `review-agent`
        loop.
-   **Active vs. wall-clock summary**:
    -   *Mechanical waves (`W1, W2, W4, W5`)*: **P50 `8.7 h` – P90 `15.3 h`
        active**.
    -   *First-time soundness & extern waves (`W3, W6`)*: **P50 `9.6 h` – P90
        `16.8 h` active**.
    -   *Total*: **P50 `18.3 h` – P90 `32.1 h` active** (**`~22–40 h` /
        `2.0–3.5` focused sessions wall-clock** including `.olean` cache
        rebuilds, `4–8` upstream spec/tactic round-trips, and review/axiom
        gates).
