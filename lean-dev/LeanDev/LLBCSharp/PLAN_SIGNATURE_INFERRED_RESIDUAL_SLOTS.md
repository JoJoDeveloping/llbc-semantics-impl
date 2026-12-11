# Architectural & Implementation Plan: Signature-Only Inference of `remEdgeSlotTys` and `remSlotTys`

## 1. Goal, Modular Compilation Principle, & Zero-TCB / Zero-`IrisWP` Invariants

In modular functional translation of Rust/LLBC (as in Aeneas), the translated
Lean type of every function — including the exact domain and codomain types of
all of its backward closures — **must be determined solely by its function
signature** (`regions`, `params`, `retTy`, `outlives`), **never** by manual
residual-slot annotations on the input AST and **never** by inspecting the
function body:

-   Previously, `DagBorrows.lean` and `NestedMutSwap.lean` wrapped input
    declarations in `LLBCSharp.SafeFunDecl` with hand-written
    `remEdgeSlotTys := ...` / `remSlotTys := ...` annotations, and two functions
    with the **same** borrow/outlives signature (`choose_outlives` vs.
    `id_second_outlives` in
    [`Examples/DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean#L46-L200),
    both `(..., x: &'0 mut Int, y: &'1 mut Int) -> &'1 mut Int where '0 : '1`)
    compiled to **different** backward-closure types because `choose_outlives`
    annotated `remEdgeSlotTys := [((r1, r0), [.int])]` while
    `id_second_outlives` defaulted to `remEdgeSlotTys := []`.
-   **Goal of this plan**:
    1.  Infer **both** `remEdgeSlotTys` (sibling `outlives` edges
        `'long : 'short`) **and** `remSlotTys` (nested inner `pipe_ρ → main_ρ`
        residual slots) **100% deterministically from the signature
        `(regions, paramTys, retTy, outlives)` alone**.
    2.  Teach `#compile_llbc_prog` (and `#compile_llbc`) to accept plain
        **`LLBC.Prog` (`List LLBC.FunDecl`)** directly for Stage 1b Nested and
        Stage 2b General-DAG programs (not just Stage 1a flat programs),
        automatically populating signature-inferred residual slots without
        `SafeFunDecl` / `SafeProg` boilerplate.
    3.  Eliminate manual `remEdgeSlotTys` / `remSlotTys` annotations across
        [`Examples/DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean)
        (converting its declarations to plain `LLBC.FunDecl` / `LLBC.Prog` and
        aligning `id_second_outlives`'s backward closures with
        `choose_outlives`),
        [`Examples/NestedMutSwap.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwap.lean),
        [`Examples/SplitProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SplitProj.lean),
        generic `choose` instantiations
        ([`GenericSafeCallersMulti.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeCallersMulti.lean),
        [`GenericSafeRepeatedChooseMut.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeRepeatedChooseMut.lean),
        [`GenericSafeRepeatedMixedShr.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/GenericSafeRepeatedMixedShr.lean)),
        and extern helpers
        ([`MemSwapBorrow.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/MemSwapBorrow.lean),
        [`VecMutRef.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Lib/VecMutRef.lean),
        [`UnsafeVecMutRef.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/UnsafeVecMutRef.lean)).
-   **Zero TCB / `Basic` / `StateWF` Churn & Field-Free Input Declarations**:
    -   `LeanDev/LLBC/*`, `LeanDev/PL/*`, `LeanDev/ITree/*`,
        `LeanDev/LLBCSharp/Basic/*`, and `LeanDev/LLBCSharp/StateWF/*` remain
        **`0`-byte modified**.
    -   Manual `remSlotTys` and `remEdgeSlotTys` fields are **completely
        deleted** from `LLBCSharp.SafeFunDecl`
        (`LeanDev/Translation/Syntax.lean`), `ExternFunNested`
        (`LeanDev/LinkedProgNested.lean`), and `GFunDecl`
        (`LeanDev/LLBCSharp/Generic/Syntax.lean`), inferring residual slots
        directly inside `SafeFunDecl.toSymbolicFunDecl`,
        `ExternFunNested.stubOfSig`, and 2-argument `substGFunDecl θ gfd` (with
        a matching residual-slot proof update in
        `LeanDev/LLBCSharp/IrisWP/FnSoundNestedFinal.lean`).
    -   Every new `.lean` file is kept `≤ 1,500` lines, with zero `sorry`,
        `admit`, `bv_decide`, `native_decide`, `Lean.ofReduceBool`,
        `Lean.trustCompiler`, custom `axiom`, or `maxHeartbeats` /
        `maxRecDepth`.

--------------------------------------------------------------------------------

## 2. Exact Signature-Only Formulas (`LeanDev/Translation/Syntax.lean` & `LeanDev/Translation/InferRemSlots.lean`)

We place the pure signature-only slot-inference definitions directly in
`LeanDev/Translation/Syntax.lean` (so `SafeFunDecl.toSymbolicFunDecl` populates
`remSlotTys` and `remEdgeSlotTys` without extra struct fields), and introduce a
lightweight pure companion module `LeanDev/Translation/InferRemSlots.lean`
importing `LeanDev.Translation.Syntax`, `LeanDev.LLBC.Extern` (`48` LOC, pure
`LLBC.FunSig` with zero Iris imports), and
`LeanDev.LLBCSharp.Basic.SemanticsITree`.

### 2.1 Canonical `DataTy → LLBC.Ty` Representative & Multiset Slot Subtraction

1.  **`dataTyToDummyLLBCTy : LLBC.DataTy → LLBC.Ty`**:
    -   Maps `.bool ↦ .bool`, `.int ↦ .int`, `.unit ↦ .unit`,
        `.pair a b ↦ .pair ...`, `.sum a b ↦ .sum ...`, `.ptr ↦ .rawPtr .unit`,
        `.cellId ↦ .unsafeCell .unit`, and `.adt nm model ↦ .adt (.mk nm .nil 0
        model { isFreeze := true, isSend := true, isSync := true } [] [])`.
    -   Satisfies the exact round-trip theorem: `∀ dt, LLBCSharp.eraseTyData
        (LLBCSharp.toSymbolicTy (dataTyToDummyLLBCTy dt)) = dt` (so
        `FunDecl.remSlotTysFor` and `FunDecl.remEdgeSlotTysFor` in
        [`Basic/DataVal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/DataVal.lean#L450-L471)
        recover the exact inferred `List DataTy`).
2.  **`subtractSlotDataTys (paramSlots retSlots : List LLBC.DataTy) : List
    LLBC.DataTy`**:
    -   **Step 1 (Whole-slot-first exact multiset subtraction)**: Try removing
        each `d ∈ retSlots` left-to-right from `paramSlots` via `eraseFirstOpt`
        (`eraseAllExact? paramSlots retSlots : Option (List LLBC.DataTy)`). If
        every `d ∈ retSlots` matches a whole slot in `paramSlots`, return the
        remaining `paramSlots` in order.
        -   *Why whole-slot-first is essential*: On generic product
            instantiations such as `choose<'0, (&'2 mut Int, &'2 mut Int)>`
            (`paramSlots = [.pair .int .int, .pair .int .int]`,
            `retSlots = [.pair .int .int]`), whole-slot subtraction preserves
            the unsplit `[.pair .int .int]` slot required by `chooseGenDeriv`'s
            `.symProj 7 (.tvar 0)` link!
    -   **Step 2 (Fallback `.pair` leaf decomposition for sub-pair reborrows)**:
        Only when `eraseAllExact? paramSlots retSlots = none` (e.g.,
        `rebor_pair_swap` where `s : &'b mut (&'a mut Int, &'a mut Int)` gives
        `paramSlots = [.pair .int .int]` and `retTy = &'b mut (&'a mut Int)`
        gives `retSlots = [.int]`), decompose `.pair` nodes into leaf `DataTy`s
        (`flattenPairDataTy`, keeping `.adt` and `.sum` atomic) on both lists
        and remove `retLeaves` from `paramLeaves` via `eraseFirst`
        (`[.int, .int] \ [.int] = [.int]`).

### 2.2 Signature-Only `inferRemSlotTysSig` (Nested Inner `pipe_ρ → main_ρ` Slots)

Given `(regions : List LLBC.RegionVar)`, `(paramTys : List LLBCSharp.Ty)`, and
`(retTy : LLBCSharp.Ty)`:

-   Let
    `nestedInner := LLBCSharp.nestedInnerRegionsDagOf regions paramTys retTy`.
-   For each `ρ ∈ nestedInner`:
    -   `paramNest := paramTys.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag
        ρ)`
    -   `retNest := retTy.nestedMutInnerDataTysAtDag ρ`
    -   `rem := subtractSlotDataTys paramNest retNest`
    -   Emit `(ρ, rem.map dataTyToDummyLLBCTy)` whenever `!rem.isEmpty`.
-   **Exact agreement across 100% of existing nested/DAG/generic/extern
    signatures**:
    -   Flat Stage 1a & sibling-only outlives (`nestedInner = []`): `[]`
        (definitionally).
    -   `DagBorrows`: `f_mut2` → `[(2, [.int, .int])]`; `id_pair_mut` → `[]`;
        `set_mut3` → `[(1, [.int]), (2, [.int])]` (same erased `DataTy` as
        `[.refMut 2 .int]`); `id_mut3` → `[]`.
    -   `NestedMutSwap`: `swap_inner`, `rebor_pair_set`, `rebor_pair_swap`,
        `get`, `rebor_pair_swap_tuple` → `[(rA, [.int])]`; `id_nested`,
        `join_nested_mut_*` → `[]`.
    -   `MemSwapBorrow` (`(&'0 mut τ, &'1 mut τ) -> ()`): `[(c, [t, t])]` for
        each inner mutable region `c` in `τ`, `[]` for shared-only `τ`.
    -   `VecMutRef` (`vec_mut_ref_push`, `vec_mut_ref_get_mut`):
        `[(0, [dummyAdt "VecMutRef" ...])]`.
    -   `Generic`: `id`, `swap`, `f_mut2`, `pair_swap` → `[]`;
        `choose<'0, &'2 mut Int>` → `[(2, [.int])]`;
        `choose<'0, (&'2 mut Int, &'3 mut Int)>` → `[(2, [.int]), (3, [.int])]`;
        `choose<'0, (&'2 mut Int, &'2 mut Int)>` → `[(2, [.pair .int .int])]`;
        `choose<'0, (&'2 mut Int, &'2 Int)>` → `[(2, [.int])]`;
        `choose<'0, (&'2 Int, &'2 Int)>` → `[]`.

### 2.3 Signature-Only `inferRemEdgeSlotTysSig` (Sibling `outlives` Edges `'long : 'short`)

Given `(regions : List LLBC.RegionVar)`, `(paramTys : List LLBCSharp.Ty)`,
`(retTy : LLBCSharp.Ty)`, and
`(outlives : List (LLBC.RegionVar × LLBC.RegionVar))`:

1.  If `outlives.isEmpty`, return `[]` definitionally.
2.  Otherwise, let:
    -   `nestedInner := LLBCSharp.nestedInnerRegionsDagOf regions paramTys
        retTy`
    -   `outerOf := LLBCSharp.outerRegionsOfInnerDagTys paramTys retTy`
    -   `outlChildren := LLBCSharp.outlivesChildrenFor regions nestedInner
        outerOf outlives` (note: `outlivesChildrenFor` in
        [`SemanticsDagBase.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/SemanticsDagBase.lean#L406-L413)
        already excludes structural nesting edges `r_in : r_out` where
        `r_out ∈ outerOf r_in`, so generic `choose`/`swap`/`f_mut2` have
        `outlChildren r = []` and `inferRemEdgeSlotTysSig = []`!).
3.  Define flat/moveable direct mutable borrow slots on region `r`
    (`Ty.flatDirectMutDataTysAt r`):
    -   For `.pair τ₀ τ₁`: recurse on both components.
    -   For `.refMut ρ' τ_in`: if
        `ρ' == r && !(τ_in.hasBorrows && τ_in.nestedMutShapeOk)` then
        `[LLBCSharp.eraseTyData τ_in]` else `[]` (outer borrows of nested
        `&^r mut (&^ρ_in mut _)` carry `pendingProjBorrows` in `pipe_{ρ_in}` and
        end via `splitPendingMutBorrow`, never as sibling outlives links;
        top-level `.adt`/`.sum` symbolic-projector slots in `projMutDataTysAt r`
        are likewise excluded because `.projLoans σ τ [r]` cancels inside `A_r`
        or expands into branch `.loanMut`s rather than crossing `(r_short, r)`
        as `[r_short]`-tagged `InternalLink.symProj`).
4.  Determine active shorter sinks and propagate transitive multi-hop `outlives`
    chains (`'0 : '1, '1 : '2, ...`) via **Kahn-style in-degree-0 topological
    peeling** over `outlChildren` (analogous to `peelDagStep`/`peelDagLayers` in
    `SemanticsDagBase.lean:443-450`, bounded by `regions.length` fuel so
    evaluation is `fd.regions`-order-independent, evaluates each region at most
    once, and safely leaves cyclic regions at `[]` before `wellShapedDagSig`
    runs):
    -   Define `outlReachable (r_from r_to : LLBC.RegionVar) : Bool` via
        frontier- and `visited`-deduplicated BFS (`outlReachableBfs`, bounded by
        `regs.length` fuel) for **reflexive** transitive reachability
        (`r_from == r_to || ...`) strictly along **`outlChildren`** (never raw
        `outlives`, so structural nesting edges excluded by
        `outlivesChildrenFor` are never traversed).
    -   Define `hasLocalMutSink r : Bool := !(retTy.flatDirectMutDataTysAt
        r).isEmpty || !(paramTys.flatMap
        (LLBCSharp.Ty.nestedMutInnerDataTysAtDag r)).isEmpty` (matching
        `TranslateITreeDag.lean:162`'s flat-return-hole guard), and define
        `reachesLocalMutSink r : Bool := regs.any (fun r' => hasLocalMutSink r'
        && outlReachable r r')`.
    -   At each of `regions.length` Kahn peeling steps over remaining region set
        `rem` (initialized to `regions.eraseDups`), peel all `r_long ∈ rem`
        having no unpeeled ancestor `r_anc ∈ rem` with
        `r_long ∈ outlChildren r_anc`; for each peeled `r_long`:
        -   Let `activeShorts r_long := (outlChildren r_long).filter
            reachesLocalMutSink`, `ownIn r_long := paramTys.flatMap
            (Ty.flatDirectMutDataTysAt r_long)`, `relayedIn r_long :=`
            concatenation of already-computed `edgeSlots (r_long, r_anc)` across
            `r_anc ∈ regions` with `r_long ∈ outlChildren r_anc`, and `unretLong
            r_long := subtractSlotDataTys (ownIn r_long ++ relayedIn r_long)
            (retTy.flatDirectMutDataTysAt r_long)` (subtracting
            `retTy.flatDirectMutDataTysAt` — not `mutBorrowDataTysAt` — so a
            returned nested outer borrow `&'0 mut (&'2 mut Int)` never falsely
            cancels an unreturned flat `&'0 mut Int` parameter!).
        -   Select the immediate active hop `immediateActiveShorts r_long := let
            act := activeShorts r_long; act.filter (fun r_t => act.all (fun r_s
            => outlReachable r_t r_s))` (because `outlReachable` is reflexive on
            `r_s = r_t`, singleton `[r_1]` evaluates to `[r_1]`, transitively
            closed linear chains `outlives = [(0, 1), (1, 2), (0, 2)]` emitted
            by `rustc`/Charon uniquely select `r_target = 1` rather than
            colliding with the chord `(0, 2)`, and genuinely incomparable
            branching targets evaluate to `[]`). When
            `immediateActiveShorts r_long = [r_target]`, assign
            `edgeSlots (r_target, r_long) := unretLong r_long` (and `[]` to all
            other children).
5.  **Explicit Guard Against `FunDecl.remEdgeSlotTysFor`'s Fallback
    (`Basic/DataVal.lean:470`)**:
    -   In
        [`Basic/DataVal.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/LLBCSharp/Basic/DataVal.lean#L466-L471),
        when `(ρ_child, ρ_parent)` is absent from `fd.remEdgeSlotTys`,
        `fd.remEdgeSlotTysFor ρ_child ρ_parent` falls back to `if
        (fd.outerRegionsOfInner ρ_child).length ≤ 1 then fd.remSlotTysFor
        ρ_child else []`.
    -   Therefore, for every `r_long ∈ regions` and every
        `r_short ∈ outlChildren r_long`, `inferRemEdgeSlotTysSig` emits
        `((r_short, r_long), slots.map dataTyToDummyLLBCTy)` whenever
        `!slots.isEmpty` **OR** `r_short` has a non-empty entry in
        `inferRemSlotTysSig regions paramTys retTy` (preventing an empty
        outlives edge onto a nested inner region `r_short` from accidentally
        inheriting `r_short`'s `pipe → main` `remSlotTys`!).

--------------------------------------------------------------------------------

## 3. Body-Checker Hardening & `#compile_llbc_prog` Integration

### 3.1 Hardening `prepOutlivesDagSteps` for Unused / Overwritten Outlives Parameters (`Elab/TranslateITreeDag.lean`)

-   **Already working**: `id_second_outlives`
    (`*x = *x + 1; ret = move y; return`) with
    `remEdgeSlotTys = [((1, 0), [.int])]` **already succeeds** in
    `checkBranchDagITree?` via `satisfyOneOutlSlot?.fromNonRetVar?`
    ([`TranslateITreeDag.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/TranslateITreeDag.lean#L124-L154)),
    and untouched nested parameters (`noop_inner`) already split automatically
    at `.ret` via `pendingSplitStep?`
    ([`EvalStmt.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/Utils/EvalStmt.lean#L2980-L2986)).
-   **Gaps to close in `Elab/TranslateITreeDag.lean` (`~55` LOC)**:
    1.  **`.unnamed u` harvesting**: Currently `absorbReborrowChainStep?`
        (`#L98`) and `satisfyOneOutlSlot?.fromNonRetVar?` (`#L154`) ignore
        `.unnamed u` entries in `Ω.env` (`| .unnamed _ => none`). Because
        `stepAssignITree?` stores overwritten values in `.unnamed u` and
        `prepOutlivesDagSteps` runs before `clearVarsToTargetBotSteps`,
        overwriting an `&'0 mut` local before `return` leaves `.borrowMut ℓ`
        inside `.unnamed u` where `prepOutlivesDagSteps` misses it. Extend both
        helpers to handle `.unnamed u` entries: when `h == .id (.unnamed u)`,
        apply `StateRelStep.anonMutBorMutLoanToAbs u` /
        `StateRelStep.anonMutBorToAbs u` directly; when `h` projects inside a
        pair/sum stored at `.unnamed u`, apply
        `StateRelStep.moveHoleToAnon h v_hole.ty u_fresh` followed by
        `anonMutBor*ToAbs u_fresh`.
    2.  **`DataTy`-typed multi-hop relay reborrowing for un-reborrowed locals**:
        When `fromNonRetVar?` harvests an un-reborrowed borrow at hole `h` for
        edge `(r_short, r_long)` of type `dty` and `r_short` itself still has an
        unsatisfied outgoing outlives slot of that **same `dty`**
        (`(fd.missingOutlEdgesDag Ω).any (fun (_, rl, dtys) => rl == r_short &&
        dtys.contains dty)`), apply
        `StateRelStep.reborrowMutBorAbs h ℓ_fresh tmpId []` +
        `tryMergeAbsIntoShort?` (just like `fromRetVar` does), placing both
        `.borrowMut ℓ (.ignored τ)` and `.loanMut ℓ_fresh τ` into `A_{r_short}`
        while leaving `.borrowMut ℓ_fresh w` at `h` so subsequent iterations of
        `satisfyOutlEdgesLoop` relay the slot across `'0 : '1, '1 : '2, ...`!
    3.  **Nested-inner sink protection & multi-hop routing in
        `absorbReborrowChainStep?` & `satisfyOneOutlSlot?`**: When an outlives
        parameter `x : &'0 mut τ` is reborrowed into a nested-inner sink
        (`*w = &mut *x`), splitting `w` at `.ret` places
        `.borrowMut ℓ₁ (.ignored τ)` in `A_pipe` for some
        `(pid, ρ_pipe) ∈ fd.pipeIdsDag.zip fd.nestedInnerRegionsDag` while
        leaving `x = .borrowMut ℓ₀ (.loanMut ℓ₁ τ)` in `Ω.env`. Skip cancelling
        `.borrowMut ℓ₀ (.loanMut ℓ₁ τ)` into `A_long` in
        `absorbReborrowChainStep?` whenever `.borrowMut ℓ₁ (.ignored τ)` resides
        in a `pipe` abstraction (`pid ∈ fd.pipeIdsDag`), exclude
        `fd.pipeIdsDag.contains A_other.absId` in
        `satisfyOneOutlSlot?.fromOtherAbs?`, and in `satisfyOneOutlSlot?` branch
        on `ρ_pipe`:
        -   When `ρ_pipe == r_short`, move `.borrowMut ℓ₀ (.loanMut ℓ₁ τ)` via
            `anonMutBorMutLoanToAbs` + `tryMergeAbsIntoShort?` into
            `A_{r_short}` (`main_{r_short}`), simultaneously satisfying
            `pipe_{r_short} → main_{r_short}` (`ℓ₁`) and
            `main_{r_short} → main_{r_long}` (`ℓ₀`).
        -   When `ρ_pipe != r_short` and `ρ_pipe` is reachable from `r_short`
            along `outlChildren`, apply
            `StateRelStep.reborrowMutBorAbs h ℓ_fresh tmpId []` +
            `tryMergeAbsIntoShort?` (placing
            `[.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ_fresh τ]` into
            `main_{r_short}` and leaving `.borrowMut ℓ_fresh (.loanMut ℓ₁ τ)` at
            `h` so subsequent hops relay `.loanMut ℓ₁ τ` into `main_{ρ_pipe}`).

### 3.2 Automatic Inference in `#compile_llbc_prog` & `#compile_llbc` (`Elab/CompileLLBC.lean`)

1.  Keep `LeanDev/Translation/InferRemSlots.lean` **strictly pure** (importing
    only `LeanDev.Translation.Syntax`, `LeanDev.LLBC.Extern`, and
    `LeanDev.LLBCSharp.Basic.SemanticsITree`, with zero Iris /
    `LinkedProgNested` imports so `Elab/CompileLLBC.lean` and Stage 1a examples
    never pull in `IrisWP`), and export:
    -   `SafeFunDecl.inferOfDecl (decl : LLBC.FunDecl) : SafeFunDecl`
    -   `inferRemSlotTysFunSig (sig : LLBC.FunSig) : List (LLBC.RegionVar × List
        LLBC.Ty)`
    -   `SafeProg.inferOfProg (prog : LLBC.Prog) : SafeProg := prog.map
        SafeFunDecl.inferOfDecl`
    -   `@[simp] theorem SafeProg.toLLBCProg_inferOfProg (prog : LLBC.Prog) :
        (SafeProg.inferOfProg prog).toLLBCProg = prog`
    -   `progNeedsRemSlotInference (prog : LLBC.Prog) : Bool` (`true` iff any
        `fd ∈ prog` has non-empty `nestedInnerRegionsDag` or non-empty
        `outlives`).
2.  In `LeanDev/LinkedProgNested.lean`, factor
    `ExternFunNested.stubOfSig (sig : LLBC.FunSig) : LLBCSharp.FunDecl`
    (populating signature-inferred `remSlotTys` and `remEdgeSlotTys`
    automatically with zero manual fields on `ExternFunNested`), and in a
    separate small Iris adequacy companion module `LeanDev/AdequacyNested.lean`
    (`~250` LOC, importing `LeanDev.LinkedProgNested` and
    `LeanDev.Translation.InferRemSlots`), export `ExternFunNested.inferOf` /
    `ExternFunNested.inferOfFnLeanNested` (typed against
    `ExternFunNested.stubOfSig sig`) plus whole-program `LLBC.Prog` adequacy
    wrappers so callers prove adequacy directly on
    `initPLProgRtState (PL.compileProg prog)` / `initPLRtState prog` without
    mentioning `SafeFunDecl` or `SafeProg`:
    -   `pl_adequate_int_of_llbc_dag_itree_wp` (consuming `#compile_llbc_prog`'s
        `BorrowChecksSem ∨ BorrowChecksSemNested ∨ BorrowChecksSemDag` over
        `(SafeProg.inferOfProg prog).toSymbolicProg`, guarding
        `d.isStage1bNested2Sig = Bool.false` **per declaration on the
        `BorrowChecksSemDag` disjunct only** so a single `LLBC.Prog` can freely
        mix Stage 1a flat, Stage 1b Nested-2, and Stage 2b DAG functions!).
    -   `pl_adequate_int_of_llbc_nested_itree_wp` (consuming
        `BorrowChecksSemNested` over
        `(SafeProg.inferOfProg prog).toSymbolicProg`).
    -   `pl_adequate_int_boolArg_of_llbc_flat_itree_wp` (1-`Bool`-arg wrapper
        consuming `BorrowChecksSem (LLBCSharp.toSymbolicProg prog)`, matching
        `#compile_llbc_prog`'s `progNeedsRemSlotInference = false` branch on
        flat-signature programs such as `joinNestedMutProg` and `eitherMutProg`;
        0-arg flat `Int`-returning callers such as
        `main_split_proj_{true,false}_adequate` in `eitherMutProg` similarly
        consume `BorrowChecksSem (LLBCSharp.toSymbolicProg prog)`).
3.  In
    [`Elab/CompileLLBC.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Elab/CompileLLBC.lean#L5710-L5781)
    (`resolveSymProg`, `resolveSymFunDecl`, and `elabCompileLLBC`):
    -   When `progStx` elaborates to `LLBC.Prog`:
        -   If `progNeedsRemSlotInference` reduces to `false` (all 59 existing
            Stage 1a flat programs), keep
            `LeanDev.LLBCSharp.toSymbolicProg progRaw` so every existing Stage
            1a proof using `Adequacy.lean` stays 100% unchanged.
        -   If `progNeedsRemSlotInference` reduces to `true` (any Stage 1b
            Nested or Stage 2b DAG `LLBC.Prog`), elaborate `symProg` to
            `LeanDev.LLBCSharp.SafeProg.toSymbolicProg
            (LeanDev.LLBCSharp.SafeProg.inferOfProg progRaw)`!
    -   In single-function `elabCompileLLBC` (`#compile_llbc`, `#L5710-L5719`),
        replace the hardcoded `LLBCSharp.Prog` / `LLBCSharp.FunDecl` type
        expectations with `resolveSymProg` + a coordinated `resolveSymFunDecl`
        (accepting `LLBC.FunDecl`, `LLBCSharp.SafeFunDecl`, or
        `LLBCSharp.FunDecl`, mapping `fdRaw : LLBC.FunDecl` to
        `(SafeFunDecl.inferOfDecl fdRaw).toSymbolicFunDecl` whenever the
        companion `progStx` uses `SafeProg.inferOfProg` or `fdRaw` itself needs
        inference, and `toSymbolicFunDecl fdRaw` otherwise).
    -   Keep `LLBCSharp.SafeProg` and `LLBCSharp.Prog` accepted for backward
        compatibility with `LinkedProgNested` / `GenericSafe*` harnesses.

--------------------------------------------------------------------------------

## 4. Migration of Examples, Externs, Generics, & Documentation

1.  **[`Examples/DagBorrows.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/DagBorrows.lean)**:
    -   Convert `chooseOutlivesDecl`, `idSecondOutlivesDecl`, `fMut2Decl`,
        `idPairMutDecl`, `setMut3Decl`, and `idMut3Decl` from
        `LLBCSharp.SafeFunDecl` (deleting all `remEdgeSlotTys := ...` and
        `remSlotTys := ...` lines!) to plain **`LLBC.FunDecl`**s, and convert
        `chooseOutlivesProg`, `outlivesOkProg`, `fMut2Prog`, `idPairMutProg`,
        and `idMut3OnlyProg` to plain **`LLBC.Prog`**s.
    -   Update `wp_id_second_outlives` and `wp_main_id_second_outlives` to match
        the unified `'0 : '1` backward-closure signature
        `(Int → ITree _ Int) × (Int → ITree _ (Int × Int))` shared with
        `choose_outlives` (`main_id_second_outlives_adequate` still returns
        `110`).
    -   Add **2 new closed `.NotStuck` adequacy theorems** (wired into
        [`Examples.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples.lean),
        bringing total closed `.NotStuck` adequacy theorems from `137 → 139`):
        -   `main_overwritten_outlives_adequate`: tests an `'0 : '1` function
            that mutates `*x`, overwrites local `x` (exercising the new
            `.unnamed u` harvesting in `prepOutlivesDagSteps`), and returns `y`
            under signature-inferred `remEdgeSlotTys`.
        -   `main_noop_nested_inner_adequate`: tests
            `noop_inner<'0, '1>(x: &'0 mut (&'1 mut Int), y: &'1 mut Int) -> ()`
            where `x` is untouched in the body under signature-inferred
            `remSlotTys`.
2.  **[`Examples/NestedMutSwap.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwap.lean),
    [`Examples/NestedMutSwapAdequacy.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/NestedMutSwapAdequacy.lean),
    &
    [`Examples/SplitProj.lean`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/SplitProj.lean)**:
    -   Convert `swapInnerDecl`, `reborPairSetDecl`, `reborPairSwapDecl`,
        `getDecl`, `idNestedDecl`, `reborPairSwapTupleDecl` (and all 7 programs
        in `NestedMutSwap.lean`, plus `eitherMutProg` in `SplitProj.lean`) from
        `SafeFunDecl` / `SafeProg` with manual `remSlotTys` to plain
        **`LLBC.FunDecl`** / **`LLBC.Prog`**, migrating the 7 pure-safe
        `NestedMutSwapAdequacy` theorems directly to
        `PL.compileProg NestedMutSwap.*Prog` via `AdequacyNested` (retaining
        `boxLeakLinkedProg` for the extern `box_leak_mut` tests).
3.  **Generic & Extern Helpers**:
    -   Delete `remSlotTys` and `remEdgeSlotTys` from `GFunDecl` so 2-argument
        `substGFunDecl (θ : TySubst) (gfd : GFunDecl) : SafeFunDecl` produces a
        field-free `SafeFunDecl` directly, and add a tiny pure Stage 2 generic
        helper module `LeanDev/LLBCSharp/Generic/InferRemSlots.lean` (`~45` LOC,
        importing `LeanDev.LLBCSharp.Generic.Syntax` and
        `LeanDev.Translation.InferRemSlots`, zero Iris imports) exporting
        `inferSubstRemSlotTys θ gfd`, `inferSubstRemEdgeSlotTys θ gfd`, and
        `substGFunDeclAuto (θ : TySubst) (gfd : GFunDecl) : SafeFunDecl :=
        substGFunDecl θ gfd` (supplying `rem := inferSubstRemSlotTys θ gfd` to
        `SubstTopFanout` proof sites in `Examples/GenericSafeInstMulti.lean`,
        `GenericSafeRepeatedChooseMut.lean`, and
        `GenericSafeRepeatedMixedShr.lean`).
    -   Use `SafeFunDecl.inferOfDecl` directly in
        `Examples/GenericSafeCallersMulti.lean` (preserving its zero-`Generic/`
        import boundary), and use `ExternFunNested.stubOfSig` /
        `ExternFunNested.inferOf` across `MemSwapBorrow.lean`,
        `MemSwapShrBorrow.lean`, `MutexGuardSpecs.lean`, `RefMutSpecs.lean`,
        `VecMutRef.lean`, and `UnsafeVecMutRef.lean` (keeping
        `vecMutRefLinkedProg.toSymbolicProg = vecMutRefSymProg` definitional by
        `rfl`).
4.  **Documentation
    ([`Examples/LIMITATIONS.md`](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/Examples/LIMITATIONS.md))**:
    -   Document signature-only `remSlotTys` & `remEdgeSlotTys` inference and
        plain-`LLBC.Prog` `#compile_llbc_prog` support, along with the three
        remaining structural boundaries of the current `FinalSymDag` /
        `EraseBackRegion*` representation:
        1.  Bodies that internally overwrite/reborrow a returned nested borrow
            when `paramNest = retNest` (`dup_rebor` / `rebor_id_nested`, which
            would require fusing `(back_pipe_ρ, back_main_ρ)` into a single
            per-region backward closure in `EraseBackRegion*` / `IrisWP`),
        2.  Branching multi-target outlives (`'0 : '1, '0 : '2` where a single
            `'0` loan dynamically flows to `'1` on one branch and `'2` on
            another, requiring `Option`/tagged edge payloads in `FinalSymDag`),
            and
        3.  Field-splitting mutations on `s : &'b mut (&'a mut T, &'a mut U)`
            when `retNest = []` (where whole-slot `subtractSlotDataTys`
            preserves `[.pair T U]` for generic `T = (&'a mut T, &'a mut U)`
            lowering while concrete `expandSymPair` emits leaf `[T, U]`
            `InternalLink`s; raw `LLBCSharp.FunDecl` `#compile_llbc` retains
            explicit `remSlotTys` until `FinalSym*` / `EraseBackRegion*`
            normalizes `.pair` link types).

--------------------------------------------------------------------------------

## 5. Parallel Execution & Verification Gates

1.  **Stage 1 (Plan Review Loop)**: Format this plan with `mdformat`, commit,
    and iterate `review-agent` (`review_timeout_seconds=3600`) until `0`
    comments.
2.  **Stage 2 (Core Inference, Generic/Adequacy Companions, & Elaborator)**:
    Implement pure `LeanDev/Translation/InferRemSlots.lean`, pure
    `LeanDev/LLBCSharp/Generic/InferRemSlots.lean`, Iris companion
    `LeanDev/AdequacyNested.lean`, `.unnamed u` + relay hardening in
    `LeanDev/Elab/TranslateITreeDag.lean`, and `LLBC.Prog` inference dispatch in
    `LeanDev/Elab/CompileLLBC.lean`; lock `.olean`s with
    `timeout 300 lake build`.
3.  **Stage 3 (Parallel Example/Generic/Extern Migration via `hydrogen-lean-lsp`
    Subagents)**:
    -   **Lane 1**: `Examples/DagBorrows.lean` (+ 2 new adequacy theorems) &
        `Examples/SplitProj.lean`.
    -   **Lane 2**: `Examples/NestedMutSwap.lean` &
        `Examples/NestedMutSwapAdequacy.lean`.
    -   **Lane 3**: `Examples/GenericSafeCallersMulti.lean`,
        `Examples/GenericSafeInstMulti.lean` (ordered before its downstream
        importers), `Examples/GenericSafeRepeatedChooseMut.lean`,
        `Examples/GenericSafeRepeatedMixedShr.lean`, `MemSwapBorrow.lean`,
        `VecMutRef.lean`, & `UnsafeVecMutRef.lean`.
4.  **Stage 4 (Wiring, Full Build, Executable, & Axiom-Closure Gate)**: Wire the
    2 new `DagBorrows` adequacy theorems and update the migrated pure-safe
    program terms (`PL.compileProg NestedMutSwap.*Prog`, `DagBorrows.*Prog`, and
    `SplitProj.eitherMutProg`) in `Examples.lean` (`137 → 139`), update
    `LIMITATIONS.md` (`mdformat`-idempotent), and verify
    `lake build LeanDev LeanDev.Examples lean-dev` + `lake exe lean-dev` (`0`
    warnings, `exit 0`, `[propext, Classical.choice, Quot.sound]`, `0`
    TCB/`IrisWP` edits).
